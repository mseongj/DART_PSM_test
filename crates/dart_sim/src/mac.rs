//! Event-driven IEEE 802.11 MAC + AP Buffer Discrete-Event Simulator.
//!
//! Guarantees:
//! - Deterministic min-heap priority: `(timestamp_us, priority, seq_id)`
//!   where `0 = RadioPhaseDone`, `1 = Packet/SessionArrival`, `2 = PreTbtt/Tbtt`, `3 = TailTimerExpire`.
//! - Exact microsecond time conservation: `t_tx + t_rx + t_idle + t_sleep + t_tr == t_horizon_us`.
//! - Strict IEEE 802.11 Static PSM (`PS-Poll` loop until `More Data == 0`, UL with `PM = 1`).
//! - Commercial A-PSM (`Null(PM = 0)` on `TIM = 1` / UL, fixed Tail Time, `Null(PM = 1)`).
//! - Direct `dart_kernel` calls for DART-PSM and all Ablation variants.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};

use dart_kernel::{
    compute_tail_time_us, compute_tail_time_with_weight_us, next_phase_on_ul,
    should_defer_sleep_to_beacon, update_beta_miad, W_GEOM_Q16,
};

use crate::metrics::{compute_energy_and_edp, percentile_ms, BetaSample, RunResult};
use crate::policy::{
    DartRuntimeState, MacState, PolicyConfig, PolicyKind, TrafficPhase, UlAction,
};
use crate::power::{
    data_frame_airtime_us, PowerProfile, ACK_TX_US, BEACON_RX_US, BI_US, CONTENTION_US,
    NULL_TX_US, PS_POLL_TX_US, SIFS_US,
};
use crate::workload::WorkloadBlueprint;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum RadioMode {
    Tx,
    Rx,
    Idle,
    Sleep,
    Transition,
}

#[derive(Clone, Debug)]
enum DlFlowTag {
    Web {
        session_id: usize,
        round_idx: usize,
        seg_idx: usize,
        total_segs: usize,
        send_tcp_ack: bool,
    },
    BgPush,
    ServerBurst {
        seg_idx: usize,
        total_segs: usize,
    },
}

#[derive(Clone, Debug)]
struct DlPacket {
    len_bytes: u64,
    /// Origin timestamp (server start or client UL completion for closed-loop RTT).
    origin_us: u64,
    /// Arrival timestamp at AP buffer.
    ap_arr_us: u64,
    tag: DlFlowTag,
}

#[derive(Clone, Debug)]
enum UlFlowTag {
    WebRequest {
        session_id: usize,
        round_idx: usize,
    },
    PureTcpAck,
}

#[derive(Clone, Debug)]
struct UlPacket {
    len_bytes: u64,
    gen_us: u64,
    tag: UlFlowTag,
}

#[derive(Clone, Debug)]
enum EventKind {
    RadioPhaseDone,
    WebRoundTrigger { session_id: usize, round_idx: usize },
    UlArrivedAtSta(UlPacket),
    DlArrivedAtAp(DlPacket),
    PreTbtt { beacon_idx: usize },
    Tbtt { beacon_idx: usize },
    TailTimerExpire { gen: u64 },
}

#[derive(Clone, Debug)]
struct SimEvent {
    time_us: u64,
    priority: u8,
    seq: u64,
    kind: EventKind,
}

impl PartialEq for SimEvent {
    fn eq(&self, other: &Self) -> bool {
        (self.time_us, self.priority, self.seq) == (other.time_us, other.priority, other.seq)
    }
}
impl Eq for SimEvent {}
impl PartialOrd for SimEvent {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for SimEvent {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.time_us, self.priority, self.seq).cmp(&(other.time_us, other.priority, other.seq))
    }
}

#[derive(Clone, Debug)]
enum WakeReason {
    Uplink,
    Beacon { beacon_idx: usize },
}

#[derive(Clone, Debug)]
enum OpKind {
    WakeToActive { reason: WakeReason },
    SleepToDoze,
    ReceiveBeacon { was_doze_wake: bool },
    SendUlData { pkt: UlPacket, pm_bit: bool, ul_action: UlAction },
    ReceiveDlCam { pkt: DlPacket },
    PsPollExchange { pkt: DlPacket, more_data: bool },
    SendNull { pm_bit: bool, is_early_sleep: bool },
}

#[derive(Clone, Debug)]
struct ActiveOp {
    remaining: VecDeque<(RadioMode, u64)>,
    kind: OpKind,
}

pub fn run_simulation(
    bp: &WorkloadBlueprint,
    policy: &PolicyConfig,
    profile: PowerProfile,
) -> RunResult {
    let t_be_us = profile.break_even_us();
    let sim = Simulator::new(bp, policy, profile, t_be_us);
    sim.run()
}

struct Simulator<'a> {
    bp: &'a WorkloadBlueprint,
    policy: &'a PolicyConfig,
    profile: PowerProfile,
    t_be_us: u64,

    // Event queue
    heap: BinaryHeap<Reverse<SimEvent>>,
    seq_counter: u64,

    // Exact microsecond time tracking
    clock_us: u64,
    radio_mode: RadioMode,
    t_tx_us: u64,
    t_rx_us: u64,
    t_idle_us: u64,
    t_sleep_us: u64,
    t_tr_us: u64,

    // Physical radio vs logical MAC state
    radio_awake: bool,
    mac_state: MacState,
    ap_thinks_sta_in_psm: bool,
    active_op: Option<ActiveOp>,

    // Queues and pending actions
    ap_buffer: VecDeque<DlPacket>,
    sta_ul_queue: VecDeque<UlPacket>,
    pending_beacon: Option<usize>,
    last_tbtt_fired: usize,
    pending_ps_poll: bool,
    pending_null_pm0: bool,
    pending_null_pm1: Option<bool>, // Some(is_early_sleep)
    pending_sleep: bool,

    // Active Tail Timer generation counter (for O(1) cancellation)
    tail_timer_gen: u64,
    tail_timer_active: bool,

    // DART-PSM runtime estimator & adaptive state
    dart: DartRuntimeState,

    // Metrics
    e2e_delays_us: Vec<u64>,
    mac_psm_delays_us: Vec<u64>,
    session_end_us: Vec<Option<u64>>,
    dl_pkts: u64,
    ul_pkts: u64,
    total_data_bytes: u64,
    web_bytes: u64,
    null_frames: u64,
    ps_polls: u64,
    early_sleeps: u64,
    false_sleeps: u64,
    srv_burst_splits: u64,
    beta_trace: Vec<BetaSample>,
}

impl<'a> Simulator<'a> {
    fn new(
        bp: &'a WorkloadBlueprint,
        policy: &'a PolicyConfig,
        profile: PowerProfile,
        t_be_us: u64,
    ) -> Self {
        let is_cam = policy.kind == PolicyKind::Cam;
        let mut sim = Self {
            bp,
            policy,
            profile,
            t_be_us,
            heap: BinaryHeap::new(),
            seq_counter: 0,
            clock_us: 0,
            radio_mode: if is_cam { RadioMode::Idle } else { RadioMode::Sleep },
            t_tx_us: 0,
            t_rx_us: 0,
            t_idle_us: 0,
            t_sleep_us: 0,
            t_tr_us: 0,
            radio_awake: is_cam,
            mac_state: if is_cam { MacState::CamDlBurst } else { MacState::Doze },
            ap_thinks_sta_in_psm: !is_cam,
            active_op: None,
            ap_buffer: VecDeque::new(),
            sta_ul_queue: VecDeque::new(),
            pending_beacon: None,
            last_tbtt_fired: 0,
            pending_ps_poll: false,
            pending_null_pm0: false,
            pending_null_pm1: None,
            pending_sleep: false,
            tail_timer_gen: 0,
            tail_timer_active: false,
            dart: DartRuntimeState::default(),
            e2e_delays_us: Vec::with_capacity((bp.expected_dl_pkts + bp.expected_ul_pkts) as usize),
            mac_psm_delays_us: Vec::with_capacity(bp.expected_dl_pkts as usize),
            session_end_us: vec![None; bp.web_sessions.len()],
            dl_pkts: 0,
            ul_pkts: 0,
            total_data_bytes: 0,
            web_bytes: 0,
            null_frames: 0,
            ps_polls: 0,
            early_sleeps: 0,
            false_sleeps: 0,
            srv_burst_splits: 0,
            beta_trace: Vec::new(),
        };

        // Schedule all periodic Beacons (PreTbtt and Tbtt) up to t_horizon_us
        let mut bcn_idx = 1usize;
        while (bcn_idx as u64) * BI_US <= bp.t_horizon_us {
            let tbtt_us = (bcn_idx as u64) * BI_US;
            if tbtt_us > profile.t_d2a_us {
                sim.push_event(
                    tbtt_us - profile.t_d2a_us,
                    2,
                    EventKind::PreTbtt { beacon_idx: bcn_idx },
                );
            }
            sim.push_event(tbtt_us, 2, EventKind::Tbtt { beacon_idx: bcn_idx });
            bcn_idx += 1;
        }

        // Schedule Round 0 of every Web Session at its exact Scheduled Start time
        for sess in &bp.web_sessions {
            sim.push_event(
                sess.start_us,
                1,
                EventKind::WebRoundTrigger {
                    session_id: sess.session_id,
                    round_idx: 0,
                },
            );
        }

        // Schedule open-loop sporadic background pushes
        for push in &bp.bg_pushes {
            sim.push_event(
                push.ap_arrival_us,
                1,
                EventKind::DlArrivedAtAp(DlPacket {
                    len_bytes: push.len_bytes,
                    origin_us: push.ap_arrival_us.saturating_sub(push.wan_owd_us),
                    ap_arr_us: push.ap_arrival_us,
                    tag: DlFlowTag::BgPush,
                }),
            );
        }

        // Schedule open-loop server-initiated multi-packet bursts with jitter
        for burst in &bp.server_bursts {
            let total_segs = burst.segments.len();
            let mut ap_t = burst.first_ap_arrival_us;
            for (j, seg) in burst.segments.iter().enumerate() {
                ap_t += seg.iat_us;
                sim.push_event(
                    ap_t,
                    1,
                    EventKind::DlArrivedAtAp(DlPacket {
                        len_bytes: seg.len_bytes,
                        origin_us: ap_t.saturating_sub(burst.wan_owd_us),
                        ap_arr_us: ap_t,
                        tag: DlFlowTag::ServerBurst {
                            seg_idx: j,
                            total_segs,
                        },
                    }),
                );
            }
        }

        sim
    }

    fn push_event(&mut self, time_us: u64, priority: u8, kind: EventKind) {
        let seq = self.seq_counter;
        self.seq_counter += 1;
        self.heap.push(Reverse(SimEvent {
            time_us,
            priority,
            seq,
            kind,
        }));
    }

    /// Advances global simulation clock to `target_us`, crediting exact microseconds
    /// to the active radio power mode bucket.
    fn advance_to(&mut self, target_us: u64) {
        debug_assert!(target_us >= self.clock_us);
        let dt = target_us - self.clock_us;
        match self.radio_mode {
            RadioMode::Tx => self.t_tx_us += dt,
            RadioMode::Rx => self.t_rx_us += dt,
            RadioMode::Idle => self.t_idle_us += dt,
            RadioMode::Sleep => self.t_sleep_us += dt,
            RadioMode::Transition => self.t_tr_us += dt,
        }
        self.clock_us = target_us;
    }

    fn cancel_tail_timer(&mut self) {
        self.tail_timer_gen += 1;
        self.tail_timer_active = false;
    }

    fn arm_tail_timer(&mut self, now: u64, duration_us: u64) {
        self.tail_timer_gen += 1;
        self.tail_timer_active = true;
        let gen = self.tail_timer_gen;
        self.push_event(now + duration_us, 3, EventKind::TailTimerExpire { gen });
    }

    fn arm_dart_tail_timer(&mut self, phase: TrafficPhase, now: u64) {
        let (mu_us, sigma_us) = match phase {
            TrafficPhase::UlWait => (self.dart.mu_ul_us, self.dart.sigma_ul_us),
            TrafficPhase::DlBurst => (self.dart.mu_dl_us, self.dart.sigma_dl_us),
        };
        let tail_us = if self.policy.uses_tbtt_risk() {
            compute_tail_time_us(
                phase.is_ul_wait(),
                self.policy.baseline_shift.is_one_sigma(),
                now,
                mu_us,
                sigma_us,
                self.dart.beta_q10,
                self.policy.kappa_us,
                BI_US,
                self.policy.t_min_us,
                self.policy.t_max_us,
            )
        } else {
            // Ablation 2 (Jensen-unbiased): fix w_q16 = W_GEOM_Q16 = exp(E[ln(w_tbtt)]) = 38271/65536
            compute_tail_time_with_weight_us(
                phase.is_ul_wait(),
                self.policy.baseline_shift.is_one_sigma(),
                mu_us,
                sigma_us,
                self.dart.beta_q10,
                self.policy.kappa_us,
                W_GEOM_Q16,
                self.policy.t_min_us,
                self.policy.t_max_us,
            )
        };
        self.arm_tail_timer(now, tail_us);
    }

    fn start_op(&mut self, now: u64, mut segments: VecDeque<(RadioMode, u64)>, kind: OpKind) {
        debug_assert!(self.active_op.is_none());
        let (first_mode, first_dur) = segments
            .pop_front()
            .expect("radio operation must have at least one phase");
        self.radio_mode = first_mode;
        self.active_op = Some(ActiveOp {
            remaining: segments,
            kind,
        });
        self.push_event(now + first_dur, 0, EventKind::RadioPhaseDone);
    }

    fn run(mut self) -> RunResult {
        let horizon = self.bp.t_horizon_us;
        while let Some(Reverse(ev)) = self.heap.pop() {
            if ev.time_us > horizon {
                break;
            }
            let now = ev.time_us;
            self.advance_to(now);

            match ev.kind {
                EventKind::RadioPhaseDone => self.handle_radio_phase_done(now),
                EventKind::WebRoundTrigger {
                    session_id,
                    round_idx,
                } => {
                    let round = &self.bp.web_sessions[session_id].rounds[round_idx];
                    self.sta_ul_queue.push_back(UlPacket {
                        len_bytes: round.ul_len_bytes,
                        gen_us: now,
                        tag: UlFlowTag::WebRequest {
                            session_id,
                            round_idx,
                        },
                    });
                    self.dispatch(now);
                }
                EventKind::UlArrivedAtSta(pkt) => {
                    self.sta_ul_queue.push_back(pkt);
                    self.dispatch(now);
                }
                EventKind::DlArrivedAtAp(pkt) => {
                    self.ap_buffer.push_back(pkt);
                    if !self.ap_thinks_sta_in_psm {
                        // Any DL arrival in CAM cancels pending deferred sleep
                        self.dart.defer_sleep_until_bcn = false;
                        self.pending_null_pm1 = None;
                    }
                    self.dispatch(now);
                }
                EventKind::PreTbtt { beacon_idx } => {
                    // Wake up `t_d2a_us` before TBTT if sleeping so RF is ready right at TBTT
                    if !self.radio_awake && self.active_op.is_none() {
                        let mut segs = VecDeque::new();
                        segs.push_back((RadioMode::Transition, self.profile.t_d2a_us));
                        self.start_op(
                            now,
                            segs,
                            OpKind::WakeToActive {
                                reason: WakeReason::Beacon { beacon_idx },
                            },
                        );
                    }
                }
                EventKind::Tbtt { beacon_idx } => {
                    self.last_tbtt_fired = beacon_idx;
                    self.pending_beacon = Some(beacon_idx);
                    self.dispatch(now);
                }
                EventKind::TailTimerExpire { gen } => {
                    if self.tail_timer_active && gen == self.tail_timer_gen {
                        self.tail_timer_active = false;
                        self.handle_tail_timer_expire(now);
                    }
                }
            }
        }

        // Advance cleanly to exact t_horizon_us
        self.advance_to(horizon);
        self.finalize()
    }

    fn handle_radio_phase_done(&mut self, now: u64) {
        let next_phase = self
            .active_op
            .as_mut()
            .and_then(|op| op.remaining.pop_front());
        if let Some((mode, dur)) = next_phase {
            self.radio_mode = mode;
            self.push_event(now + dur, 0, EventKind::RadioPhaseDone);
            return;
        }

        let op = self.active_op.take().expect("active_op missing");
        match op.kind {
            OpKind::WakeToActive { reason } => {
                self.radio_awake = true;
                self.radio_mode = RadioMode::Idle;
                if let WakeReason::Beacon { beacon_idx } = reason {
                    self.mac_state = MacState::BeaconPoll;
                    // Only restore pending_beacon if Tbtt(beacon_idx) already fired while asleep
                    if beacon_idx <= self.last_tbtt_fired {
                        self.pending_beacon = Some(beacon_idx);
                    }
                }
            }
            OpKind::SleepToDoze => {
                self.radio_awake = false;
                self.radio_mode = RadioMode::Sleep;
                self.mac_state = MacState::Doze;
                self.cancel_tail_timer();
            }
            OpKind::ReceiveBeacon { was_doze_wake } => {
                self.radio_mode = RadioMode::Idle;
                let tim_set = !self.ap_buffer.is_empty();

                if was_doze_wake {
                    // Beacon reception from DOZE (BeaconPoll)
                    if self.policy.is_dart_family() && self.dart.early_sleep_flag {
                        self.early_sleeps += 1;
                        if tim_set {
                            self.false_sleeps += 1;
                        }
                        if self.policy.uses_miad() {
                            self.dart.beta_q10 = update_beta_miad(
                                self.dart.beta_q10,
                                tim_set,
                                self.policy.beta_min_q10,
                                self.policy.beta_max_q10,
                            );
                        }
                        if self.policy.record_beta_trace {
                            self.beta_trace.push(BetaSample {
                                time_s: (now as f64) * 1e-6,
                                beta: (self.dart.beta_q10 as f64) / 1024.0,
                                tim_set,
                            });
                        }
                        self.dart.early_sleep_flag = false;
                    }

                    if !tim_set {
                        // TIM = 0 -> return directly to DOZE
                        self.pending_sleep = true;
                    } else {
                        match self.policy.kind {
                            PolicyKind::StaticPsm => {
                                self.pending_ps_poll = true;
                            }
                            PolicyKind::ApsmFixed { .. } | PolicyKind::DartNoEntryGate => {
                                // Standard A-PSM / Ablation 1: immediately send Null(PM=0)
                                self.pending_null_pm0 = true;
                            }
                            PolicyKind::DartFull
                            | PolicyKind::DartNoTbttRisk
                            | PolicyKind::DartNoMiad => {
                                // Option B Entry Gate: fetch 1st frame via PS-Poll to inspect More Data
                                self.pending_ps_poll = true;
                            }
                            PolicyKind::Cam => {}
                        }
                    }
                } else {
                    // Heard Beacon while already awake in CAM
                    if self.policy.is_dart_family() && self.dart.defer_sleep_until_bcn {
                        self.dart.defer_sleep_until_bcn = false;
                        if self.ap_buffer.is_empty() && self.sta_ul_queue.is_empty() {
                            // Clean Beacon-aligned sleep (not an early sleep)
                            self.pending_null_pm1 = Some(false);
                        }
                    }
                }
            }
            OpKind::PsPollExchange { pkt, more_data } => {
                self.radio_mode = RadioMode::Idle;
                self.ps_polls += 1;
                self.on_dl_packet_received(now, &pkt, true);

                // Detect Option B ServerBurst jitter split edge case:
                // Packet 0 of a multi-packet ServerBurst received with More Data == 0!
                if !more_data {
                    if let DlFlowTag::ServerBurst {
                        seg_idx: 0,
                        total_segs,
                        ..
                    } = pkt.tag
                    {
                        if total_segs > 1 {
                            self.srv_burst_splits += 1;
                        }
                    }
                }

                match self.policy.kind {
                    PolicyKind::StaticPsm => {
                        // IEEE 802.11 standard: keep polling while More Data == 1
                        if more_data {
                            self.pending_ps_poll = true;
                        } else {
                            self.pending_sleep = true;
                        }
                    }
                    PolicyKind::DartFull
                    | PolicyKind::DartNoTbttRisk
                    | PolicyKind::DartNoMiad => {
                        self.dart.has_last_dl = true;
                        self.dart.t_last_dl_us = now;
                        if more_data {
                            // Multi-packet burst detected -> transition to CAM via Null(PM=0)
                            self.pending_null_pm0 = true;
                        } else {
                            // Single sporadic packet -> bypass CAM entirely and return to DOZE
                            self.pending_sleep = true;
                        }
                    }
                    _ => {}
                }
            }
            OpKind::SendNull {
                pm_bit,
                is_early_sleep,
            } => {
                self.radio_mode = RadioMode::Idle;
                self.null_frames += 1;
                if pm_bit {
                    // Null(PM=1) ACKed by AP -> AP now buffers future DL frames
                    self.ap_thinks_sta_in_psm = true;
                    if self.policy.is_dart_family() {
                        self.dart.early_sleep_flag = is_early_sleep;
                        self.dart.t_ul_sent_us = None;
                    }
                    self.pending_sleep = true;
                } else {
                    // Null(PM=0) ACKed by AP -> AP now delivers buffered/future frames in CAM
                    self.ap_thinks_sta_in_psm = false;
                    self.mac_state = MacState::CamDlBurst;
                    match self.policy.kind {
                        PolicyKind::ApsmFixed { tail_us } => self.arm_tail_timer(now, tail_us),
                        k if matches!(
                            k,
                            PolicyKind::DartFull
                                | PolicyKind::DartNoEntryGate
                                | PolicyKind::DartNoTbttRisk
                                | PolicyKind::DartNoMiad
                        ) =>
                        {
                            self.arm_dart_tail_timer(TrafficPhase::DlBurst, now);
                        }
                        _ => {}
                    }
                }
            }
            OpKind::SendUlData {
                pkt,
                pm_bit,
                ul_action,
            } => {
                self.radio_mode = RadioMode::Idle;
                self.on_ul_packet_sent(now, &pkt);
                self.ap_thinks_sta_in_psm = pm_bit;

                match self.policy.kind {
                    PolicyKind::Cam => {}
                    PolicyKind::StaticPsm => {
                        if !self.pending_ps_poll && self.sta_ul_queue.is_empty() {
                            self.pending_sleep = true;
                        }
                    }
                    PolicyKind::ApsmFixed { tail_us } => {
                        self.mac_state = MacState::CamUlWait;
                        self.arm_tail_timer(now, tail_us);
                    }
                    _ if self.policy.is_dart_family() => match ul_action {
                        UlAction::StayDozePm1 => {
                            if !self.pending_ps_poll && self.sta_ul_queue.is_empty() {
                                self.pending_sleep = true;
                            }
                        }
                        UlAction::EnterCamUlWait => {
                            self.dart.defer_sleep_until_bcn = false;
                            self.mac_state = MacState::CamUlWait;
                            self.dart.t_ul_sent_us = Some(now);
                            self.arm_dart_tail_timer(TrafficPhase::UlWait, now);
                        }
                        UlAction::KeepCamState => {
                            // In-CAM Pure TCP ACK: do NOT change phase or reset Tail Timer
                        }
                    },
                    _ => {}
                }
            }
            OpKind::ReceiveDlCam { pkt } => {
                self.radio_mode = RadioMode::Idle;
                self.on_dl_packet_received(now, &pkt, false);

                match self.policy.kind {
                    PolicyKind::Cam => {}
                    PolicyKind::ApsmFixed { tail_us } => {
                        self.mac_state = MacState::CamDlBurst;
                        self.arm_tail_timer(now, tail_us);
                    }
                    _ if self.policy.is_dart_family() => {
                        self.dart.defer_sleep_until_bcn = false;
                        if self.mac_state == MacState::CamUlWait {
                            if let Some(t_ul) = self.dart.t_ul_sent_us.take() {
                                if now >= t_ul {
                                    self.dart.update_ul_rtt(now - t_ul);
                                }
                            }
                        } else if self.dart.has_last_dl && now >= self.dart.t_last_dl_us {
                            self.dart.update_dl_iat(now - self.dart.t_last_dl_us);
                        }
                        self.dart.has_last_dl = true;
                        self.dart.t_last_dl_us = now;
                        self.mac_state = MacState::CamDlBurst;
                        self.arm_dart_tail_timer(TrafficPhase::DlBurst, now);
                    }
                    _ => {}
                }
            }
        }

        self.dispatch(now);
    }

    fn handle_tail_timer_expire(&mut self, now: u64) {
        if self.ap_thinks_sta_in_psm || self.policy.kind == PolicyKind::Cam {
            return;
        }
        // Race safety: if AP already has buffered DL or STA has queued UL, abort sleep
        if !self.ap_buffer.is_empty() || !self.sta_ul_queue.is_empty() {
            return;
        }

        match self.policy.kind {
            PolicyKind::ApsmFixed { .. } => {
                self.pending_null_pm1 = Some(true);
            }
            _ if self.policy.is_dart_family() => {
                let defer = self.policy.uses_tbtt_risk()
                    && should_defer_sleep_to_beacon(now, BI_US, self.t_be_us);
                if defer {
                    self.dart.defer_sleep_until_bcn = true;
                } else {
                    self.pending_null_pm1 = Some(true);
                }
            }
            _ => {}
        }
        self.dispatch(now);
    }

    fn dispatch(&mut self, now: u64) {
        if self.active_op.is_some() {
            return;
        }

        // Case A: Radio is physically asleep (Doze)
        if !self.radio_awake {
            if !self.sta_ul_queue.is_empty() {
                let mut segs = VecDeque::new();
                segs.push_back((RadioMode::Transition, self.profile.t_d2a_us));
                self.start_op(
                    now,
                    segs,
                    OpKind::WakeToActive {
                        reason: WakeReason::Uplink,
                    },
                );
            } else if let Some(bcn_idx) = self.pending_beacon.take() {
                let mut segs = VecDeque::new();
                segs.push_back((RadioMode::Transition, self.profile.t_d2a_us));
                self.start_op(
                    now,
                    segs,
                    OpKind::WakeToActive {
                        reason: WakeReason::Beacon {
                            beacon_idx: bcn_idx,
                        },
                    },
                );
            }
            return;
        }

        // Case B: Radio is physically awake (Idle)

        // 1. Pending Beacon reception
        if let Some(bcn_idx) = self.pending_beacon.take() {
            let jitter = self
                .bp
                .beacon_jitters_us
                .get(bcn_idx)
                .copied()
                .unwrap_or(0);
            let mut segs = VecDeque::new();
            if jitter > 0 {
                segs.push_back((RadioMode::Idle, jitter));
            }
            segs.push_back((RadioMode::Rx, BEACON_RX_US));
            let was_doze_wake = self.ap_thinks_sta_in_psm && self.policy.kind != PolicyKind::Cam;
            self.start_op(now, segs, OpKind::ReceiveBeacon { was_doze_wake });
            return;
        }

        // 2. Pending PS-Poll (Static PSM loop or Option B Entry Gate)
        if self.pending_ps_poll {
            self.pending_ps_poll = false;
            if let Some(pkt) = self.ap_buffer.pop_front() {
                let more_data = !self.ap_buffer.is_empty();
                let air = data_frame_airtime_us(pkt.len_bytes);
                let mut segs = VecDeque::new();
                segs.push_back((RadioMode::Idle, CONTENTION_US));
                segs.push_back((RadioMode::Tx, PS_POLL_TX_US));
                segs.push_back((RadioMode::Idle, SIFS_US));
                segs.push_back((RadioMode::Rx, air));
                segs.push_back((RadioMode::Idle, SIFS_US));
                segs.push_back((RadioMode::Tx, ACK_TX_US));
                self.start_op(now, segs, OpKind::PsPollExchange { pkt, more_data });
                return;
            } else {
                self.pending_sleep = true;
            }
        }

        // 3. Pending Null(PM = 0) to enter CAM
        if self.pending_null_pm0 {
            self.pending_null_pm0 = false;
            let mut segs = VecDeque::new();
            segs.push_back((RadioMode::Idle, CONTENTION_US));
            segs.push_back((RadioMode::Tx, NULL_TX_US));
            segs.push_back((RadioMode::Idle, SIFS_US));
            segs.push_back((RadioMode::Rx, ACK_TX_US));
            self.start_op(
                now,
                segs,
                OpKind::SendNull {
                    pm_bit: false,
                    is_early_sleep: false,
                },
            );
            return;
        }

        // 4. Immediate Downlink delivery in CAM (preempts pending Null(PM=1) for race safety)
        if !self.ap_thinks_sta_in_psm && !self.ap_buffer.is_empty() {
            self.pending_null_pm1 = None;
            self.dart.defer_sleep_until_bcn = false;
            let pkt = self.ap_buffer.pop_front().unwrap();
            let air = data_frame_airtime_us(pkt.len_bytes);
            let mut segs = VecDeque::new();
            segs.push_back((RadioMode::Idle, CONTENTION_US));
            segs.push_back((RadioMode::Rx, air));
            segs.push_back((RadioMode::Idle, SIFS_US));
            segs.push_back((RadioMode::Tx, ACK_TX_US));
            self.start_op(now, segs, OpKind::ReceiveDlCam { pkt });
            return;
        }

        // 5. Pending Local Uplink transmission
        if let Some(pkt) = self.sta_ul_queue.pop_front() {
            self.pending_null_pm1 = None;
            self.pending_sleep = false;

            let (pm_bit, ul_action) = match self.policy.kind {
                PolicyKind::Cam => (false, UlAction::EnterCamUlWait),
                PolicyKind::StaticPsm => (true, UlAction::StayDozePm1),
                PolicyKind::ApsmFixed { .. } => (false, UlAction::EnterCamUlWait),
                _ if self.policy.is_dart_family() => {
                    let act = UlAction::from_tag(next_phase_on_ul(
                        self.mac_state.to_tag(),
                        pkt.len_bytes,
                        now,
                        self.dart.has_last_dl,
                        self.dart.t_last_dl_us,
                        self.policy.l_th_bytes,
                        self.policy.w_ack_us,
                    ));
                    let pm = matches!(act, UlAction::StayDozePm1);
                    (pm, act)
                }
                _ => (false, UlAction::EnterCamUlWait),
            };

            let air = data_frame_airtime_us(pkt.len_bytes);
            let mut segs = VecDeque::new();
            segs.push_back((RadioMode::Idle, CONTENTION_US));
            segs.push_back((RadioMode::Tx, air));
            segs.push_back((RadioMode::Idle, SIFS_US));
            segs.push_back((RadioMode::Rx, ACK_TX_US));
            self.start_op(
                now,
                segs,
                OpKind::SendUlData {
                    pkt,
                    pm_bit,
                    ul_action,
                },
            );
            return;
        }

        // 6. Pending Null(PM = 1) to exit CAM
        if let Some(is_early_sleep) = self.pending_null_pm1.take() {
            if !self.ap_thinks_sta_in_psm {
                let mut segs = VecDeque::new();
                segs.push_back((RadioMode::Idle, CONTENTION_US));
                segs.push_back((RadioMode::Tx, NULL_TX_US));
                segs.push_back((RadioMode::Idle, SIFS_US));
                segs.push_back((RadioMode::Rx, ACK_TX_US));
                self.start_op(
                    now,
                    segs,
                    OpKind::SendNull {
                        pm_bit: true,
                        is_early_sleep,
                    },
                );
                return;
            }
        }

        // 7. Pending transition to Doze (only when AP knows PM = 1)
        if self.pending_sleep && self.ap_thinks_sta_in_psm && self.policy.kind != PolicyKind::Cam {
            self.pending_sleep = false;
            self.cancel_tail_timer();
            let mut segs = VecDeque::new();
            segs.push_back((RadioMode::Transition, self.profile.t_s2d_us));
            self.start_op(now, segs, OpKind::SleepToDoze);
        }
    }

    fn on_ul_packet_sent(&mut self, now: u64, pkt: &UlPacket) {
        self.ul_pkts += 1;
        self.total_data_bytes += pkt.len_bytes;
        self.e2e_delays_us.push(now.saturating_sub(pkt.gen_us));

        if let UlFlowTag::WebRequest {
            session_id,
            round_idx,
        } = pkt.tag
        {
            self.web_bytes += pkt.len_bytes;
            let round = &self.bp.web_sessions[session_id].rounds[round_idx];
            let total_segs = round.dl_segments.len();
            let mut cum_iat = 0u64;
            for (j, seg) in round.dl_segments.iter().enumerate() {
                cum_iat += seg.iat_us;
                let ap_arr = now + round.server_rtt_us + cum_iat;
                let origin = now + cum_iat;
                self.push_event(
                    ap_arr,
                    1,
                    EventKind::DlArrivedAtAp(DlPacket {
                        len_bytes: seg.len_bytes,
                        origin_us: origin,
                        ap_arr_us: ap_arr,
                        tag: DlFlowTag::Web {
                            session_id,
                            round_idx,
                            seg_idx: j,
                            total_segs,
                            send_tcp_ack: round.send_tcp_ack,
                        },
                    }),
                );
            }
        }
    }

    fn on_dl_packet_received(&mut self, now: u64, pkt: &DlPacket, _via_ps_poll: bool) {
        self.dl_pkts += 1;
        self.total_data_bytes += pkt.len_bytes;
        self.e2e_delays_us.push(now.saturating_sub(pkt.origin_us));
        self.mac_psm_delays_us.push(now.saturating_sub(pkt.ap_arr_us));

        match pkt.tag {
            DlFlowTag::Web {
                session_id,
                round_idx,
                seg_idx,
                total_segs,
                send_tcp_ack,
            } => {
                self.web_bytes += pkt.len_bytes;
                let is_last = seg_idx + 1 == total_segs;
                if send_tcp_ack && ((seg_idx % 2 == 1) || is_last) {
                    let ack_t = now + self.bp.config.normal_ack_delay_us;
                    self.push_event(
                        ack_t,
                        1,
                        EventKind::UlArrivedAtSta(UlPacket {
                            len_bytes: 52,
                            gen_us: ack_t,
                            tag: UlFlowTag::PureTcpAck,
                        }),
                    );
                }
                if is_last {
                    let sess = &self.bp.web_sessions[session_id];
                    let round = &sess.rounds[round_idx];
                    if round_idx + 1 < sess.rounds.len() {
                        self.push_event(
                            now + round.think_after_us,
                            1,
                            EventKind::WebRoundTrigger {
                                session_id,
                                round_idx: round_idx + 1,
                            },
                        );
                    } else {
                        self.session_end_us[session_id] = Some(now);
                    }
                }
            }
            DlFlowTag::BgPush => {
                // Dynamically schedule 52B Pure TCP ACK after actual STA reception
                let ack_t = now + self.bp.config.bg_ack_delay_us;
                self.push_event(
                    ack_t,
                    1,
                    EventKind::UlArrivedAtSta(UlPacket {
                        len_bytes: 52,
                        gen_us: ack_t,
                        tag: UlFlowTag::PureTcpAck,
                    }),
                );
            }
            DlFlowTag::ServerBurst {
                seg_idx,
                total_segs,
            } => {
                let is_last = seg_idx + 1 == total_segs;
                if (seg_idx % 2 == 1) || is_last {
                    let ack_t = now + self.bp.config.normal_ack_delay_us;
                    self.push_event(
                        ack_t,
                        1,
                        EventKind::UlArrivedAtSta(UlPacket {
                            len_bytes: 52,
                            gen_us: ack_t,
                            tag: UlFlowTag::PureTcpAck,
                        }),
                    );
                }
            }
        }
    }

    fn finalize(mut self) -> RunResult {
        self.e2e_delays_us.sort_unstable();
        let avg_e2e_delay_ms = if self.e2e_delays_us.is_empty() {
            0.0
        } else {
            let sum: u128 = self.e2e_delays_us.iter().map(|&v| v as u128).sum();
            (sum as f64) / (self.e2e_delays_us.len() as f64) * 1e-3
        };
        let p95_e2e_delay_ms = percentile_ms(&self.e2e_delays_us, 95.0);
        let p99_e2e_delay_ms = percentile_ms(&self.e2e_delays_us, 99.0);

        let avg_mac_psm_delay_ms = if self.mac_psm_delays_us.is_empty() {
            0.0
        } else {
            let sum: u128 = self.mac_psm_delays_us.iter().map(|&v| v as u128).sum();
            (sum as f64) / (self.mac_psm_delays_us.len() as f64) * 1e-3
        };

        // Session completion, PLT, and strict non-overlap check
        let mut completed = 0usize;
        let mut non_overlap_ok = true;
        let mut plts_us = Vec::with_capacity(self.bp.web_sessions.len());
        let mut total_plt_us = 0u128;

        for (i, sess) in self.bp.web_sessions.iter().enumerate() {
            if let Some(end_us) = self.session_end_us[i] {
                completed += 1;
                let plt = end_us.saturating_sub(sess.start_us);
                plts_us.push(plt);
                total_plt_us += plt as u128;
                if i + 1 < self.bp.web_sessions.len() {
                    if end_us >= self.bp.web_sessions[i + 1].start_us {
                        non_overlap_ok = false;
                    }
                }
            } else {
                non_overlap_ok = false;
            }
        }
        plts_us.sort_unstable();
        let avg_plt_ms = if plts_us.is_empty() {
            0.0
        } else {
            (total_plt_us as f64) / (plts_us.len() as f64) * 1e-3
        };
        let p95_plt_ms = percentile_ms(&plts_us, 95.0);
        let goodput_kbps = if total_plt_us > 0 {
            // bits / seconds / 1000 = kbps
            ((self.web_bytes as f64) * 8.0) / ((total_plt_us as f64) * 1e-6) / 1000.0
        } else {
            0.0
        };

        let (energy, avg_power_mw, edp_e2e_js, edp_plt_js) = compute_energy_and_edp(
            self.profile,
            self.t_tx_us,
            self.t_rx_us,
            self.t_idle_us,
            self.t_sleep_us,
            self.t_tr_us,
            self.bp.t_horizon_us,
            avg_e2e_delay_ms,
            avg_plt_ms,
        );

        let false_sleep_rate = if self.early_sleeps > 0 {
            (self.false_sleeps as f64) / (self.early_sleeps as f64)
        } else {
            0.0
        };

        RunResult {
            seed: self.bp.seed,
            policy_label: self.policy.label.clone(),
            profile_name: self.profile.name.to_string(),
            t_horizon_us: self.bp.t_horizon_us,
            t_tx_us: self.t_tx_us,
            t_rx_us: self.t_rx_us,
            t_idle_us: self.t_idle_us,
            t_sleep_us: self.t_sleep_us,
            t_tr_us: self.t_tr_us,
            energy,
            avg_power_mw,
            completed_web_sessions: completed,
            dl_pkts: self.dl_pkts,
            ul_pkts: self.ul_pkts,
            total_data_bytes: self.total_data_bytes,
            web_bytes: self.web_bytes,
            non_overlap_ok,
            avg_e2e_delay_ms,
            p95_e2e_delay_ms,
            p99_e2e_delay_ms,
            avg_mac_psm_delay_ms,
            avg_plt_ms,
            p95_plt_ms,
            goodput_kbps,
            edp_e2e_js,
            edp_plt_js,
            null_frames: self.null_frames,
            ps_polls: self.ps_polls,
            early_sleeps: self.early_sleeps,
            false_sleeps: self.false_sleeps,
            false_sleep_rate,
            srv_burst_splits: self.srv_burst_splits,
            final_beta: (self.dart.beta_q10 as f64) / 1024.0,
            beta_trace: self.beta_trace,
        }
    }
}
