//! Deterministic same-condition mixed smartphone traffic blueprint generator.
//!
//! Generates:
//! 1. 50 closed-loop interactive web browsing sessions with scheduled non-overlapping
//!    start times (>= 12 s spacing) so all protocols process the exact same workload
//!    over the exact same `t_horizon_us`.
//! 2. Open-loop sporadic single-packet background messenger pushes / keep-alives.
//! 3. Open-loop server-initiated multi-packet bursts with inter-packet jitter
//!    (explicitly stress-testing Option B `More Data = 0` TBTT boundary splits).
//! 4. Pre-generated per-Beacon CSMA/CA deferral jitter shared identically across models.

use crate::power::{BEACON_JITTER_MAX_US, BI_US};

/// Deterministic SplitMix64 + Xoshiro256++ PRNG (zero external crate dependencies).
#[derive(Clone, Debug)]
pub struct Rng {
    s: [u64; 4],
}

impl Rng {
    pub fn from_seed(mut seed: u64) -> Self {
        let mut next_sm = || {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        Self {
            s: [next_sm(), next_sm(), next_sm(), next_sm()],
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let result = self.s[0]
            .wrapping_add(self.s[3])
            .rotate_left(23)
            .wrapping_add(self.s[0]);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }

    /// Uniform float in `(0, 1)`.
    pub fn next_f64_open(&mut self) -> f64 {
        // 53-bit mantissa precision, strictly in (0, 1)
        let v = (self.next_u64() >> 11) as f64;
        (v + 0.5) / ((1u64 << 53) as f64)
    }

    pub fn gen_range_u64(&mut self, lo: u64, hi_inclusive: u64) -> u64 {
        if hi_inclusive <= lo {
            return lo;
        }
        let span = hi_inclusive - lo + 1;
        lo + (self.next_u64() % span)
    }

    pub fn exp_us(&mut self, mean_us: f64) -> u64 {
        let u = self.next_f64_open();
        ((-u.ln()) * mean_us).max(1.0) as u64
    }

    pub fn std_normal(&mut self) -> f64 {
        let u1 = self.next_f64_open();
        let u2 = self.next_f64_open();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }

    /// Log-normal sample parameterized by exact `median_us` and coefficient of variation `cv`.
    pub fn lognormal_us(&mut self, median_us: f64, cv: f64, min_us: u64, max_us: u64) -> u64 {
        let sigma = (1.0 + cv * cv).ln().sqrt();
        let mu = median_us.ln();
        let val = (mu + sigma * self.std_normal()).exp();
        (val.round() as u64).clamp(min_us, max_us)
    }
}

/// Configuration for generating a mixed smartphone traffic workload blueprint.
#[derive(Clone, Debug)]
pub struct WorkloadConfig {
    pub num_web_sessions: usize,
    pub min_session_gap_us: u64,
    pub max_session_gap_us: u64,
    pub end_drain_us: u64,
    pub rtt_median_us: f64,
    pub rtt_cv: f64,
    pub bg_push_mean_interval_us: f64,
    pub srv_burst_mean_interval_us: f64,
    /// Delay from STA DL RX completion until Pure TCP ACK generation (in-burst / normal).
    pub normal_ack_delay_us: u64,
    /// Delay from STA DL RX completion until Pure TCP ACK generation after single-packet BG push.
    pub bg_ack_delay_us: u64,
}

impl Default for WorkloadConfig {
    fn default() -> Self {
        Self {
            num_web_sessions: 50,
            min_session_gap_us: 12_000_000, // 12.0 s minimum (prevents overlap even at CV=0.60 + Static PSM)
            max_session_gap_us: 20_000_000, // 20.0 s maximum (~16 s mean)
            end_drain_us: 25_000_000,       // 25.0 s drain tail after 50th session start
            rtt_median_us: 35_000.0,        // 35 ms median server RTT
            rtt_cv: 0.25,                   // Baseline moderate RTT jitter
            bg_push_mean_interval_us: 8_000_000.0,   // Mean 8 s sporadic messenger push
            srv_burst_mean_interval_us: 30_000_000.0, // Mean 30 s server-initiated multi-packet burst
            normal_ack_delay_us: 1_500,     // 1.5 ms QuickACK
            bg_ack_delay_us: 1_500,         // 1.5 ms QuickACK (40_000 us in Delayed ACK sub-test)
        }
    }
}

#[derive(Clone, Debug)]
pub struct DlSegmentSpec {
    pub len_bytes: u64,
    /// Offset from the previous DL segment's AP arrival time (0 for first segment in burst).
    pub iat_us: u64,
}

#[derive(Clone, Debug)]
pub struct WebRoundSpec {
    pub ul_len_bytes: u64,
    /// Server + WAN turnaround delay from AP receiving the UL request to 1st DL reaching AP.
    pub server_rtt_us: u64,
    pub dl_segments: Vec<DlSegmentSpec>,
    /// Local client parse/processing pause after receiving final DL segment before next round.
    pub think_after_us: u64,
    /// Whether STA generates 52B Pure TCP ACK(s) upon receiving DL segments (false for UDP DNS).
    pub send_tcp_ack: bool,
}

#[derive(Clone, Debug)]
pub struct WebSessionSpec {
    pub session_id: usize,
    pub start_us: u64,
    pub rounds: Vec<WebRoundSpec>,
}

#[derive(Clone, Debug)]
pub struct BgPushSpec {
    pub ap_arrival_us: u64,
    pub wan_owd_us: u64,
    pub len_bytes: u64,
}

#[derive(Clone, Debug)]
pub struct ServerBurstSpec {
    pub first_ap_arrival_us: u64,
    pub wan_owd_us: u64,
    pub segments: Vec<DlSegmentSpec>,
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct WorkloadBlueprint {
    pub seed: u64,
    pub config: WorkloadConfig,
    pub t_horizon_us: u64,
    pub web_sessions: Vec<WebSessionSpec>,
    pub bg_pushes: Vec<BgPushSpec>,
    pub server_bursts: Vec<ServerBurstSpec>,
    pub beacon_jitters_us: Vec<u64>,
    /// Pre-computed expected workload totals for automatic 100% Sanity Check.
    pub expected_web_sessions: usize,
    pub expected_dl_pkts: u64,
    pub expected_ul_pkts: u64,
    pub expected_data_bytes: u64,
    pub expected_web_bytes: u64,
}

impl WorkloadBlueprint {
    pub fn generate(seed: u64, config: WorkloadConfig) -> Self {
        let mut rng = Rng::from_seed(seed ^ 0xD4A7_51A1_2026_0001);

        let mut web_sessions = Vec::with_capacity(config.num_web_sessions);
        let mut t_cursor = 2_000_000u64; // First session starts at 2.0 s

        let mut expected_dl_pkts = 0u64;
        let mut expected_ul_pkts = 0u64;
        let mut expected_data_bytes = 0u64;
        let mut expected_web_bytes = 0u64;

        for sid in 0..config.num_web_sessions {
            let mut rounds = Vec::with_capacity(7);

            // Round 0: DNS Query (70 B UL) -> DNS Response (180 B DL), UDP (no TCP ACK)
            let dns_rtt = rng.lognormal_us(22_000.0, config.rtt_cv, 5_000, 250_000);
            rounds.push(WebRoundSpec {
                ul_len_bytes: 70,
                server_rtt_us: dns_rtt,
                dl_segments: vec![DlSegmentSpec {
                    len_bytes: 180,
                    iat_us: 0,
                }],
                think_after_us: 1_500,
                send_tcp_ack: false,
            });

            // Round 1: TCP SYN (60 B UL) -> SYN-ACK (60 B DL) + 52 B ACK
            let syn_rtt = rng.lognormal_us(config.rtt_median_us, config.rtt_cv, 6_000, 350_000);
            rounds.push(WebRoundSpec {
                ul_len_bytes: 60,
                server_rtt_us: syn_rtt,
                dl_segments: vec![DlSegmentSpec {
                    len_bytes: 60,
                    iat_us: 0,
                }],
                think_after_us: 1_000,
                send_tcp_ack: true,
            });

            // Round 2: Main HTTP/QUIC GET (350 B) -> HTML burst (4..=10 segments)
            let html_rtt = rng.lognormal_us(config.rtt_median_us, config.rtt_cv, 6_000, 350_000);
            let n_html = rng.gen_range_u64(4, 10) as usize;
            let mut html_segs = Vec::with_capacity(n_html);
            for j in 0..n_html {
                let len = if j + 1 == n_html {
                    rng.gen_range_u64(400, 1400)
                } else {
                    1400
                };
                let iat = if j == 0 {
                    0
                } else {
                    rng.gen_range_u64(1_000, 7_000)
                };
                html_segs.push(DlSegmentSpec {
                    len_bytes: len,
                    iat_us: iat,
                });
            }
            let parse_pause = rng.gen_range_u64(8_000, 18_000);
            rounds.push(WebRoundSpec {
                ul_len_bytes: 350,
                server_rtt_us: html_rtt,
                dl_segments: html_segs,
                think_after_us: parse_pause,
                send_tcp_ack: true,
            });

            // Rounds 3..: 2..=4 Embedded resource request-response rounds (JS/CSS/Images)
            let n_emb = rng.gen_range_u64(2, 4) as usize;
            for e in 0..n_emb {
                let obj_rtt = rng.lognormal_us(config.rtt_median_us, config.rtt_cv, 6_000, 350_000);
                let ul_len = rng.gen_range_u64(220, 480);
                let n_seg = rng.gen_range_u64(3, 10) as usize;
                let mut segs = Vec::with_capacity(n_seg);
                for j in 0..n_seg {
                    let len = if j + 1 == n_seg {
                        rng.gen_range_u64(350, 1400)
                    } else {
                        1400
                    };
                    let iat = if j == 0 {
                        0
                    } else {
                        rng.gen_range_u64(1_000, 8_000)
                    };
                    segs.push(DlSegmentSpec {
                        len_bytes: len,
                        iat_us: iat,
                    });
                }
                let think = if e + 1 == n_emb {
                    0
                } else {
                    rng.gen_range_u64(4_000, 12_000)
                };
                rounds.push(WebRoundSpec {
                    ul_len_bytes: ul_len,
                    server_rtt_us: obj_rtt,
                    dl_segments: segs,
                    think_after_us: think,
                    send_tcp_ack: true,
                });
            }

            // Tally exact expected web packets & bytes
            for r in &rounds {
                expected_ul_pkts += 1;
                expected_data_bytes += r.ul_len_bytes;
                expected_web_bytes += r.ul_len_bytes;
                let n_dl = r.dl_segments.len() as u64;
                expected_dl_pkts += n_dl;
                for seg in &r.dl_segments {
                    expected_data_bytes += seg.len_bytes;
                    expected_web_bytes += seg.len_bytes;
                }
                if r.send_tcp_ack {
                    // 1 Pure TCP ACK per 2 DL segments (plus trailing odd segment)
                    let n_acks = (n_dl + 1) / 2;
                    expected_ul_pkts += n_acks;
                    expected_data_bytes += n_acks * 52;
                }
            }

            web_sessions.push(WebSessionSpec {
                session_id: sid,
                start_us: t_cursor,
                rounds,
            });

            if sid + 1 < config.num_web_sessions {
                let gap = rng.gen_range_u64(config.min_session_gap_us, config.max_session_gap_us);
                t_cursor += gap;
            }
        }

        let t_horizon_us = t_cursor + config.end_drain_us;
        let open_loop_end_us = t_horizon_us.saturating_sub(15_000_000);

        // Stream 2: Sporadic single-packet background messenger pushes / keep-alives
        let mut bg_pushes = Vec::new();
        let mut t_bg = 1_000_000u64 + rng.exp_us(config.bg_push_mean_interval_us);
        while t_bg < open_loop_end_us {
            let len = rng.gen_range_u64(180, 320);
            let owd = rng.gen_range_u64(15_000, 25_000);
            bg_pushes.push(BgPushSpec {
                ap_arrival_us: t_bg,
                wan_owd_us: owd,
                len_bytes: len,
            });
            expected_dl_pkts += 1;
            expected_ul_pkts += 1; // 1 dynamic 52B Pure TCP ACK after STA RX
            expected_data_bytes += len + 52;
            t_bg += rng.exp_us(config.bg_push_mean_interval_us).max(200_000);
        }

        // Stream 3: Server-initiated multi-packet bursts with jitter (Option B edge-case stress)
        let mut server_bursts = Vec::new();
        let mut t_srv = 3_000_000u64 + rng.exp_us(config.srv_burst_mean_interval_us);
        while t_srv < open_loop_end_us {
            let n_seg = rng.gen_range_u64(3, 6) as usize;
            let owd = rng.gen_range_u64(15_000, 25_000);
            let mut segs = Vec::with_capacity(n_seg);
            for j in 0..n_seg {
                let iat = if j == 0 {
                    0
                } else {
                    rng.gen_range_u64(1_000, 10_000)
                };
                segs.push(DlSegmentSpec {
                    len_bytes: 1200,
                    iat_us: iat,
                });
            }
            let n_dl = segs.len() as u64;
            let n_acks = (n_dl + 1) / 2;
            expected_dl_pkts += n_dl;
            expected_ul_pkts += n_acks;
            expected_data_bytes += n_dl * 1200 + n_acks * 52;

            server_bursts.push(ServerBurstSpec {
                first_ap_arrival_us: t_srv,
                wan_owd_us: owd,
                segments: segs,
            });
            t_srv += rng.exp_us(config.srv_burst_mean_interval_us).max(500_000);
        }

        // Pre-generated per-Beacon CSMA/CA jitter shared identically across all policies
        let n_beacons = (t_horizon_us / BI_US) as usize + 10;
        let mut beacon_jitters_us = Vec::with_capacity(n_beacons);
        for _ in 0..n_beacons {
            beacon_jitters_us.push(rng.gen_range_u64(0, BEACON_JITTER_MAX_US));
        }

        Self {
            seed,
            config: config.clone(),
            t_horizon_us,
            web_sessions,
            bg_pushes,
            server_bursts,
            beacon_jitters_us,
            expected_web_sessions: config.num_web_sessions,
            expected_dl_pkts,
            expected_ul_pkts,
            expected_data_bytes,
            expected_web_bytes,
        }
    }
}
