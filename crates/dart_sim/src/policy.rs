//! Power-saving policy definitions (Baselines, DART-PSM, and Ablation variants).
//!
//! All DART-PSM and Ablation variants directly invoke `dart_kernel` scalar functions
//! so the formally verified kernel and the simulated MAC logic are 100% identical.

use dart_kernel::{
    ACTION_ENTER_CAM_UL_WAIT, ACTION_KEEP_CAM_STATE, ACTION_STAY_DOZE_PM1, BETA_MAX_Q10_DEFAULT,
    BETA_MIN_Q10_DEFAULT, Q10_ONE, SIGMA_MAX_US, SIGMA_MIN_US, STATE_BEACON_POLL,
    STATE_CAM_DL_BURST, STATE_CAM_UL_WAIT, STATE_DOZE,
};

/// Simulator-side typed wrapper around `dart_kernel::STATE_*` Profile v1 scalar tags.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum MacState {
    Doze,
    BeaconPoll,
    CamUlWait,
    CamDlBurst,
}

impl MacState {
    pub const fn to_tag(self) -> u8 {
        match self {
            MacState::Doze => STATE_DOZE,
            MacState::BeaconPoll => STATE_BEACON_POLL,
            MacState::CamUlWait => STATE_CAM_UL_WAIT,
            MacState::CamDlBurst => STATE_CAM_DL_BURST,
        }
    }
}

/// Simulator-side typed wrapper for CAM traffic phase (`is_ul_wait: bool`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TrafficPhase {
    UlWait,
    DlBurst,
}

impl TrafficPhase {
    pub const fn is_ul_wait(self) -> bool {
        matches!(self, TrafficPhase::UlWait)
    }
}

/// Simulator-side typed wrapper for baseline shift (`is_one_sigma: bool`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum BaselineShift {
    HalfSigma,
    OneSigma,
}

impl BaselineShift {
    pub const fn is_one_sigma(self) -> bool {
        matches!(self, BaselineShift::OneSigma)
    }
}

/// Simulator-side typed wrapper around `dart_kernel::ACTION_*` Profile v1 scalar tags.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum UlAction {
    StayDozePm1,
    EnterCamUlWait,
    KeepCamState,
}

impl UlAction {
    pub const fn from_tag(tag: u8) -> Self {
        match tag {
            ACTION_STAY_DOZE_PM1 => UlAction::StayDozePm1,
            ACTION_ENTER_CAM_UL_WAIT => UlAction::EnterCamUlWait,
            ACTION_KEEP_CAM_STATE => UlAction::KeepCamState,
            _ => UlAction::KeepCamState,
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum PolicyKind {
    /// Always-awake baseline (CAM).
    Cam,
    /// Standard IEEE 802.11 Static PSM (Beacon/TIM/PS-Poll loop until More Data = 0).
    StaticPsm,
    /// Commercial Adaptive PSM with fixed Tail Time in microseconds.
    ApsmFixed { tail_us: u64 },
    /// Full proposed DART-PSM (Option B Entry Gate + Direction/EWMA + TBTT-Risk + T_be + MIAD).
    DartFull,
    /// Ablation 1: DART-PSM without Option B Entry Gate (always enter CAM on TIM = 1).
    DartNoEntryGate,
    /// Ablation 2: DART-PSM without TBTT-Risk (`T_rem_proj / BI = 0.5`) and without `T_be` guard.
    DartNoTbttRisk,
    /// Ablation 3: DART-PSM without MIAD online feedback (`beta = 1.0` fixed).
    DartNoMiad,
}

#[derive(Clone, Debug)]
pub struct PolicyConfig {
    pub label: String,
    pub kind: PolicyKind,
    /// Core single tunable trade-off knob kappa (in us). v1.2 default: 150_000 us (150 ms).
    pub kappa_us: u64,
    /// Shifted baseline mode (`HalfSigma` or `OneSigma`).
    pub baseline_shift: BaselineShift,
    /// Pure TCP ACK payload threshold L_th (bytes). Default: 56 B.
    pub l_th_bytes: u64,
    /// Immediate post-DL ACK window W_ack (us). Default: 5_000 us (5 ms).
    pub w_ack_us: u64,
    /// Tail time safety envelope [T_min, T_max] (us). Default: [5_000, 150_000] us.
    pub t_min_us: u64,
    pub t_max_us: u64,
    /// MIAD beta bounds in Q10. Default: [256, 4096] (0.25..4.0).
    pub beta_min_q10: u64,
    pub beta_max_q10: u64,
    /// Whether to record `(time_us, beta_q10, tim_set)` samples on early-sleep Beacons.
    pub record_beta_trace: bool,
}

impl PolicyConfig {
    pub fn new(label: impl Into<String>, kind: PolicyKind) -> Self {
        Self {
            label: label.into(),
            kind,
            kappa_us: 150_000, // v1.2 default: 150 ms
            baseline_shift: BaselineShift::OneSigma,
            l_th_bytes: 56, // Tight IPv4 Pure TCP ACK envelope (<= 52B), preserves 60B SYN & 70B DNS
            w_ack_us: 5_000,
            t_min_us: 5_000,
            t_max_us: 150_000,
            beta_min_q10: BETA_MIN_Q10_DEFAULT,
            beta_max_q10: BETA_MAX_Q10_DEFAULT,
            record_beta_trace: false,
        }
    }

    pub fn with_baseline_shift(mut self, shift: BaselineShift) -> Self {
        self.baseline_shift = shift;
        self
    }

    pub fn with_l_th_bytes(mut self, l_th_bytes: u64) -> Self {
        self.l_th_bytes = l_th_bytes;
        self
    }

    pub fn with_kappa_ms(mut self, kappa_ms: u64) -> Self {
        self.kappa_us = kappa_ms * 1_000;
        self
    }

    pub fn with_w_ack_ms(mut self, w_ack_ms: u64) -> Self {
        self.w_ack_us = w_ack_ms * 1_000;
        self
    }

    pub fn with_beta_trace(mut self, enabled: bool) -> Self {
        self.record_beta_trace = enabled;
        self
    }

    pub fn is_dart_family(&self) -> bool {
        matches!(
            self.kind,
            PolicyKind::DartFull
                | PolicyKind::DartNoEntryGate
                | PolicyKind::DartNoTbttRisk
                | PolicyKind::DartNoMiad
        )
    }

    pub fn uses_tbtt_risk(&self) -> bool {
        matches!(
            self.kind,
            PolicyKind::DartFull | PolicyKind::DartNoEntryGate | PolicyKind::DartNoMiad
        )
    }

    pub fn uses_miad(&self) -> bool {
        matches!(
            self.kind,
            PolicyKind::DartFull | PolicyKind::DartNoEntryGate | PolicyKind::DartNoTbttRisk
        )
    }
}

/// RFC 6298 EWMA state for UL RTT and DL IAT (integer microseconds, alpha = 1/8, gamma = 1/4).
#[derive(Clone, Debug)]
pub struct DartRuntimeState {
    pub mu_ul_us: u64,
    pub sigma_ul_us: u64,
    pub mu_dl_us: u64,
    pub sigma_dl_us: u64,
    pub beta_q10: u64,
    pub t_ul_sent_us: Option<u64>,
    pub has_last_dl: bool,
    pub t_last_dl_us: u64,
    pub early_sleep_flag: bool,
    pub defer_sleep_until_bcn: bool,
}

impl Default for DartRuntimeState {
    fn default() -> Self {
        Self {
            mu_ul_us: 40_000,    // 40 ms initial RTT estimate
            sigma_ul_us: 15_000, // 15 ms initial RTTVAR
            mu_dl_us: 10_000,    // 10 ms initial intra-burst IAT
            sigma_dl_us: 5_000,  // 5 ms initial IATVAR
            beta_q10: Q10_ONE,   // 1.0 in Q10
            t_ul_sent_us: None,
            has_last_dl: false,
            t_last_dl_us: 0,
            early_sleep_flag: false,
            defer_sleep_until_bcn: false,
        }
    }
}

impl DartRuntimeState {
    /// RFC 6298 integer EWMA update (`alpha = 1/8`, `gamma = 1/4`).
    pub fn update_ul_rtt(&mut self, sample_us: u64) {
        if sample_us > 500_000 {
            return; // Ignore non-response outliers (> 500 ms)
        }
        let diff = sample_us.abs_diff(self.mu_ul_us);
        self.sigma_ul_us = ((3 * self.sigma_ul_us + diff + 2) / 4).clamp(SIGMA_MIN_US, SIGMA_MAX_US);
        self.mu_ul_us = (7 * self.mu_ul_us + sample_us + 4) / 8;
    }

    /// RFC 6298 integer EWMA update for intra-burst DL IAT (`alpha = 1/8`, `gamma = 1/4`).
    pub fn update_dl_iat(&mut self, sample_us: u64) {
        if sample_us > 100_000 {
            return; // Only update within the same burst (<= 100 ms)
        }
        let diff = sample_us.abs_diff(self.mu_dl_us);
        self.sigma_dl_us = ((3 * self.sigma_dl_us + diff + 2) / 4).clamp(SIGMA_MIN_US, SIGMA_MAX_US);
        self.mu_dl_us = (7 * self.mu_dl_us + sample_us + 4) / 8;
    }
}
