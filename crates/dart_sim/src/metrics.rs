//! Per-run simulation output, Sanity Check assertions, multi-seed 95% CI aggregation,
//! and CSV serialization.

use crate::power::{EnergyBreakdownMj, PowerProfile};

#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct BetaSample {
    pub time_s: f64,
    pub beta: f64,
    pub tim_set: bool,
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct RunResult {
    pub seed: u64,
    pub policy_label: String,
    pub profile_name: String,
    pub t_horizon_us: u64,

    // Exact microsecond time buckets (must sum to t_horizon_us with 0 us error)
    pub t_tx_us: u64,
    pub t_rx_us: u64,
    pub t_idle_us: u64,
    pub t_sleep_us: u64,
    pub t_tr_us: u64,

    // Energy breakdown (mJ) & average power (mW)
    pub energy: EnergyBreakdownMj,
    pub avg_power_mw: f64,

    // Workload counters for exact Sanity Checks
    pub completed_web_sessions: usize,
    pub dl_pkts: u64,
    pub ul_pkts: u64,
    pub total_data_bytes: u64,
    pub web_bytes: u64,
    pub non_overlap_ok: bool,

    // Delay & throughput metrics
    pub avg_e2e_delay_ms: f64,
    pub p95_e2e_delay_ms: f64,
    pub p99_e2e_delay_ms: f64,
    pub avg_mac_psm_delay_ms: f64,
    pub avg_plt_ms: f64,
    pub p95_plt_ms: f64,
    pub goodput_kbps: f64,

    // Energy-Delay Products
    /// Total Energy (J) * Avg End-to-End Delay (s)
    pub edp_e2e_js: f64,
    /// Total Energy (J) * Avg Page Load Time (s)
    pub edp_plt_js: f64,

    // Protocol signaling & adaptive feedback stats
    pub null_frames: u64,
    pub ps_polls: u64,
    pub early_sleeps: u64,
    pub false_sleeps: u64,
    pub false_sleep_rate: f64,
    pub srv_burst_splits: u64,
    pub final_beta: f64,
    pub beta_trace: Vec<BetaSample>,
}

/// Computes percentile using nearest-rank interpolation on a sorted slice (in ms).
pub fn percentile_ms(sorted_us: &[u64], pct: f64) -> f64 {
    if sorted_us.is_empty() {
        return 0.0;
    }
    let n = sorted_us.len();
    let idx = ((pct / 100.0) * ((n - 1) as f64)).round() as usize;
    (sorted_us[idx.min(n - 1)] as f64) * 1e-3
}

/// Re-evaluates a run's energy & EDP under another power profile (or validates directly).
pub fn compute_energy_and_edp(
    profile: PowerProfile,
    t_tx_us: u64,
    t_rx_us: u64,
    t_idle_us: u64,
    t_sleep_us: u64,
    t_tr_us: u64,
    t_horizon_us: u64,
    avg_e2e_delay_ms: f64,
    avg_plt_ms: f64,
) -> (EnergyBreakdownMj, f64, f64, f64) {
    let energy = profile.energy_mj(t_tx_us, t_rx_us, t_idle_us, t_sleep_us, t_tr_us);
    let duration_s = (t_horizon_us as f64) * 1e-6;
    let avg_power_mw = energy.total / duration_s; // mJ / s = mW
    let total_j = energy.total * 1e-3;
    let edp_e2e_js = total_j * (avg_e2e_delay_ms * 1e-3);
    let edp_plt_js = total_j * (avg_plt_ms * 1e-3);
    (energy, avg_power_mw, edp_e2e_js, edp_plt_js)
}

#[derive(Copy, Clone, Debug, Default)]
pub struct MeanCi {
    pub mean: f64,
    pub ci95: f64,
}

pub fn mean_and_ci95(values: &[f64]) -> MeanCi {
    let n = values.len();
    if n == 0 {
        return MeanCi::default();
    }
    let mean = values.iter().sum::<f64>() / (n as f64);
    if n < 2 {
        return MeanCi { mean, ci95: 0.0 };
    }
    let var = values
        .iter()
        .map(|v| {
            let d = v - mean;
            d * d
        })
        .sum::<f64>()
        / ((n - 1) as f64);
    let se = (var / (n as f64)).sqrt();
    // Student-t 95% critical value (two-tailed, df = n - 1)
    let t_crit = match n - 1 {
        1 => 12.706,
        2 => 4.303,
        3 => 3.182,
        4 => 2.776,
        5 => 2.571,
        9 => 2.262,
        14 => 2.145,
        19 => 2.093,
        29 => 2.045,
        df if df >= 30 => 1.960,
        _ => 2.093,
    };
    MeanCi {
        mean,
        ci95: t_crit * se,
    }
}

/// Exact log-gamma via Lanczos approximation (double precision ~15 digits).
fn ln_gamma(z: f64) -> f64 {
    const COEFFS: [f64; 9] = [
        0.99999999999980993,
        676.5203681218851,
        -1259.1392167224028,
        771.32342877765313,
        -176.61502916214059,
        12.507343278686905,
        -0.13857109526572012,
        9.9843695780195716e-6,
        1.5056327351493116e-7,
    ];
    if z < 0.5 {
        let pi = std::f64::consts::PI;
        pi.ln() - (pi * z).sin().ln() - ln_gamma(1.0 - z)
    } else {
        let z = z - 1.0;
        let mut x = COEFFS[0];
        for (i, &c) in COEFFS.iter().enumerate().skip(1) {
            x += c / (z + i as f64);
        }
        let t = z + 7.5;
        0.5 * (2.0 * std::f64::consts::PI).ln() + (z + 0.5) * t.ln() - t + x.ln()
    }
}

/// Lentz continued fraction for regularized incomplete beta `I_x(a, b)`.
fn betacf(a: f64, b: f64, x: f64) -> f64 {
    const MAX_IT: usize = 200;
    const EPS: f64 = 3.0e-12;
    const FPMIN: f64 = 1.0e-30;
    let qab = a + b;
    let qap = a + 1.0;
    let qam = a - 1.0;
    let mut c = 1.0;
    let mut d = 1.0 - qab * x / qap;
    if d.abs() < FPMIN {
        d = FPMIN;
    }
    d = 1.0 / d;
    let mut h = d;
    for m in 1..=MAX_IT {
        let m_f = m as f64;
        let m2 = 2.0 * m_f;
        let aa = m_f * (b - m_f) * x / ((qam + m2) * (a + m2));
        d = 1.0 + aa * d;
        if d.abs() < FPMIN {
            d = FPMIN;
        }
        c = 1.0 + aa / c;
        if c.abs() < FPMIN {
            c = FPMIN;
        }
        d = 1.0 / d;
        h *= d * c;
        let aa = -(a + m_f) * (qab + m_f) * x / ((a + m2) * (qap + m2));
        d = 1.0 + aa * d;
        if d.abs() < FPMIN {
            d = FPMIN;
        }
        c = 1.0 + aa / c;
        if c.abs() < FPMIN {
            c = FPMIN;
        }
        d = 1.0 / d;
        let del = d * c;
        h *= del;
        if (del - 1.0).abs() < EPS {
            break;
        }
    }
    h
}

/// Regularized incomplete beta function `I_x(a, b)`.
fn betai(a: f64, b: f64, x: f64) -> f64 {
    if x <= 0.0 {
        return 0.0;
    }
    if x >= 1.0 {
        return 1.0;
    }
    let bt = (ln_gamma(a + b) - ln_gamma(a) - ln_gamma(b) + a * x.ln() + b * (1.0 - x).ln()).exp();
    if x < (a + 1.0) / (a + b + 2.0) {
        bt * betacf(a, b, x) / a
    } else {
        1.0 - bt * betacf(b, a, 1.0 - x) / b
    }
}

/// Exact two-tailed p-value for Student's t-distribution with `df` degrees of freedom.
pub fn student_t_two_tailed_p(t_abs: f64, df: usize) -> f64 {
    if df == 0 || !t_abs.is_finite() {
        return 1.0;
    }
    let df_f = df as f64;
    let x = df_f / (df_f + t_abs * t_abs);
    betai(0.5 * df_f, 0.5, x).clamp(0.0, 1.0)
}

#[derive(Clone, Debug)]
pub struct PairedTestRow {
    pub scenario: String,
    pub comparison: String,
    pub metric: String,
    pub n_pairs: usize,
    pub mean_a: f64,
    pub mean_b: f64,
    pub diff_mean: f64,
    pub diff_ci95: f64,
    pub pct_change: f64,
    pub t_stat: f64,
    pub p_value: f64,
}

impl PairedTestRow {
    /// Computes paired t-test for `diff_i = a_i - b_i` across matched seeds.
    pub fn compute(
        scenario: impl Into<String>,
        comparison: impl Into<String>,
        metric: impl Into<String>,
        a_runs: &[RunResult],
        b_runs: &[RunResult],
        extractor: fn(&RunResult) -> f64,
    ) -> Self {
        assert_eq!(a_runs.len(), b_runs.len());
        let n = a_runs.len();
        let mut diffs = Vec::with_capacity(n);
        let mut sum_a = 0.0;
        let mut sum_b = 0.0;
        for (ra, rb) in a_runs.iter().zip(b_runs.iter()) {
            assert_eq!(ra.seed, rb.seed, "Paired test seed mismatch");
            let va = extractor(ra);
            let vb = extractor(rb);
            sum_a += va;
            sum_b += vb;
            diffs.push(va - vb);
        }
        let mean_a = sum_a / (n as f64);
        let mean_b = sum_b / (n as f64);
        let mc = mean_and_ci95(&diffs);
        let var = diffs
            .iter()
            .map(|d| {
                let x = d - mc.mean;
                x * x
            })
            .sum::<f64>()
            / ((n - 1).max(1) as f64);
        let se = (var / (n as f64)).sqrt();
        let t_stat = if se > 1e-15 { mc.mean / se } else { 0.0 };
        let p_value = if se > 1e-15 {
            student_t_two_tailed_p(t_stat.abs(), n - 1)
        } else {
            1.0
        };
        let pct_change = if mean_b.abs() > 1e-15 {
            100.0 * (mean_a - mean_b) / mean_b
        } else {
            0.0
        };
        Self {
            scenario: scenario.into(),
            comparison: comparison.into(),
            metric: metric.into(),
            n_pairs: n,
            mean_a,
            mean_b,
            diff_mean: mc.mean,
            diff_ci95: mc.ci95,
            pct_change,
            t_stat,
            p_value,
        }
    }

    pub fn csv_header() -> &'static str {
        "scenario,comparison,metric,n_pairs,mean_a,mean_b,diff_mean,diff_ci95,pct_change,t_stat,p_value"
    }

    pub fn to_csv_line(&self) -> String {
        format!(
            "{},{},{},{},{:.6},{:.6},{:.6},{:.6},{:.4},{:.4},{:.6e}",
            self.scenario,
            self.comparison,
            self.metric,
            self.n_pairs,
            self.mean_a,
            self.mean_b,
            self.diff_mean,
            self.diff_ci95,
            self.pct_change,
            self.t_stat,
            self.p_value,
        )
    }
}

#[derive(Clone, Debug)]
pub struct AggregatedRow {
    pub group: String,
    pub policy: String,
    pub param_val: String,
    pub seeds: usize,
    pub avg_power_mw: MeanCi,
    pub total_energy_j: MeanCi,
    pub e_tx_j: MeanCi,
    pub e_rx_j: MeanCi,
    pub e_idle_j: MeanCi,
    pub e_sleep_j: MeanCi,
    pub e_tr_j: MeanCi,
    pub avg_e2e_ms: MeanCi,
    pub p95_e2e_ms: MeanCi,
    pub p99_e2e_ms: MeanCi,
    pub avg_mac_psm_ms: MeanCi,
    pub avg_plt_ms: MeanCi,
    pub goodput_kbps: MeanCi,
    pub edp_e2e_js: MeanCi,
    pub edp_plt_js: MeanCi,
    pub null_frames: MeanCi,
    pub ps_polls: MeanCi,
    pub false_sleep_rate: MeanCi,
    pub srv_burst_splits: MeanCi,
    pub final_beta: MeanCi,
}

impl AggregatedRow {
    pub fn from_runs(
        group: impl Into<String>,
        policy: impl Into<String>,
        param_val: impl Into<String>,
        runs: &[RunResult],
    ) -> Self {
        let collect = |f: fn(&RunResult) -> f64| -> MeanCi {
            let vals: Vec<f64> = runs.iter().map(f).collect();
            mean_and_ci95(&vals)
        };
        Self {
            group: group.into(),
            policy: policy.into(),
            param_val: param_val.into(),
            seeds: runs.len(),
            avg_power_mw: collect(|r| r.avg_power_mw),
            total_energy_j: collect(|r| r.energy.total * 1e-3),
            e_tx_j: collect(|r| r.energy.tx * 1e-3),
            e_rx_j: collect(|r| r.energy.rx * 1e-3),
            e_idle_j: collect(|r| r.energy.idle * 1e-3),
            e_sleep_j: collect(|r| r.energy.sleep * 1e-3),
            e_tr_j: collect(|r| r.energy.tr * 1e-3),
            avg_e2e_ms: collect(|r| r.avg_e2e_delay_ms),
            p95_e2e_ms: collect(|r| r.p95_e2e_delay_ms),
            p99_e2e_ms: collect(|r| r.p99_e2e_delay_ms),
            avg_mac_psm_ms: collect(|r| r.avg_mac_psm_delay_ms),
            avg_plt_ms: collect(|r| r.avg_plt_ms),
            goodput_kbps: collect(|r| r.goodput_kbps),
            edp_e2e_js: collect(|r| r.edp_e2e_js),
            edp_plt_js: collect(|r| r.edp_plt_js),
            null_frames: collect(|r| r.null_frames as f64),
            ps_polls: collect(|r| r.ps_polls as f64),
            false_sleep_rate: collect(|r| r.false_sleep_rate),
            srv_burst_splits: collect(|r| r.srv_burst_splits as f64),
            final_beta: collect(|r| r.final_beta),
        }
    }

    pub fn csv_header() -> &'static str {
        "group,policy,param_val,seeds,\
avg_power_mw,avg_power_ci95,total_energy_j,total_energy_ci95,\
e_tx_j,e_rx_j,e_idle_j,e_sleep_j,e_tr_j,\
avg_e2e_ms,avg_e2e_ci95,p95_e2e_ms,p95_e2e_ci95,p99_e2e_ms,p99_e2e_ci95,\
avg_mac_psm_ms,avg_plt_ms,avg_plt_ci95,goodput_kbps,\
edp_e2e_js,edp_e2e_ci95,edp_plt_js,edp_plt_ci95,\
null_frames,null_frames_ci95,ps_polls,false_sleep_rate,srv_burst_splits,final_beta"
    }

    pub fn to_csv_line(&self) -> String {
        format!(
            "{},{},{},{},\
{:.4},{:.4},{:.4},{:.4},\
{:.4},{:.4},{:.4},{:.4},{:.4},\
{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},\
{:.4},{:.4},{:.4},{:.4},\
{:.4},{:.4},{:.4},{:.4},\
{:.2},{:.2},{:.2},{:.4},{:.2},{:.4}",
            self.group,
            self.policy,
            self.param_val,
            self.seeds,
            self.avg_power_mw.mean,
            self.avg_power_mw.ci95,
            self.total_energy_j.mean,
            self.total_energy_j.ci95,
            self.e_tx_j.mean,
            self.e_rx_j.mean,
            self.e_idle_j.mean,
            self.e_sleep_j.mean,
            self.e_tr_j.mean,
            self.avg_e2e_ms.mean,
            self.avg_e2e_ms.ci95,
            self.p95_e2e_ms.mean,
            self.p95_e2e_ms.ci95,
            self.p99_e2e_ms.mean,
            self.p99_e2e_ms.ci95,
            self.avg_mac_psm_ms.mean,
            self.avg_plt_ms.mean,
            self.avg_plt_ms.ci95,
            self.goodput_kbps.mean,
            self.edp_e2e_js.mean,
            self.edp_e2e_js.ci95,
            self.edp_plt_js.mean,
            self.edp_plt_js.ci95,
            self.null_frames.mean,
            self.null_frames.ci95,
            self.ps_polls.mean,
            self.false_sleep_rate.mean,
            self.srv_burst_splits.mean,
            self.final_beta.mean,
        )
    }
}

/// Verifies that a single run satisfies exact microsecond conservation and non-overlap.
pub fn assert_run_sanity(run: &RunResult, expected_sessions: usize, expected_dl: u64, expected_ul: u64, expected_bytes: u64) {
    let sum_us = run.t_tx_us + run.t_rx_us + run.t_idle_us + run.t_sleep_us + run.t_tr_us;
    assert_eq!(
        sum_us, run.t_horizon_us,
        "Time conservation violated for {} (seed {}): sum={} != horizon={}",
        run.policy_label, run.seed, sum_us, run.t_horizon_us
    );
    assert_eq!(
        run.completed_web_sessions, expected_sessions,
        "Session count mismatch for {} (seed {})",
        run.policy_label, run.seed
    );
    assert!(
        run.non_overlap_ok,
        "Web session overlap detected for {} (seed {})",
        run.policy_label, run.seed
    );
    assert_eq!(
        run.dl_pkts, expected_dl,
        "DL packet count mismatch for {} (seed {}): got {} != {}",
        run.policy_label, run.seed, run.dl_pkts, expected_dl
    );
    assert_eq!(
        run.ul_pkts, expected_ul,
        "UL packet count mismatch for {} (seed {}): got {} != {}",
        run.policy_label, run.seed, run.ul_pkts, expected_ul
    );
    assert_eq!(
        run.total_data_bytes, expected_bytes,
        "Total data bytes mismatch for {} (seed {}): got {} != {}",
        run.policy_label, run.seed, run.total_data_bytes, expected_bytes
    );
}

/// Verifies 100% workload & horizon equality across all compared models on the same seed.
pub fn assert_cross_model_equality(runs_for_same_seed: &[RunResult]) {
    if runs_for_same_seed.len() < 2 {
        return;
    }
    let r0 = &runs_for_same_seed[0];
    for r in &runs_for_same_seed[1..] {
        assert_eq!(r.seed, r0.seed);
        assert_eq!(r.t_horizon_us, r0.t_horizon_us, "Horizon mismatch between {} and {}", r0.policy_label, r.policy_label);
        assert_eq!(r.completed_web_sessions, r0.completed_web_sessions);
        assert_eq!(r.dl_pkts, r0.dl_pkts, "DL pkts mismatch between {} and {}", r0.policy_label, r.policy_label);
        assert_eq!(r.ul_pkts, r0.ul_pkts, "UL pkts mismatch between {} and {}", r0.policy_label, r.policy_label);
        assert_eq!(r.total_data_bytes, r0.total_data_bytes, "Bytes mismatch between {} and {}", r0.policy_label, r.policy_label);
    }
}
