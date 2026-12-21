mod mac;
mod metrics;
mod policy;
mod power;
mod workload;

use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::time::Instant;

use mac::run_simulation;
use metrics::{
    assert_cross_model_equality, assert_run_sanity, mean_and_ci95, AggregatedRow, BetaSample,
    PairedTestRow, RunResult,
};
use policy::{BaselineShift, PolicyConfig, PolicyKind};
use power::PowerProfile;
use workload::{WorkloadBlueprint, WorkloadConfig};

const NUM_SEEDS: usize = 20;
const BASE_SEED: u64 = 2026_0001;

fn all_8_policies() -> Vec<PolicyConfig> {
    vec![
        PolicyConfig::new("CAM", PolicyKind::Cam),
        PolicyConfig::new("Static_PSM", PolicyKind::StaticPsm),
        PolicyConfig::new("APSM_100ms", PolicyKind::ApsmFixed { tail_us: 100_000 }),
        PolicyConfig::new("APSM_200ms", PolicyKind::ApsmFixed { tail_us: 200_000 }),
        PolicyConfig::new("DART_PSM", PolicyKind::DartFull),
        PolicyConfig::new("DART_no_EntryGate", PolicyKind::DartNoEntryGate),
        PolicyConfig::new("DART_no_TBTT", PolicyKind::DartNoTbttRisk),
        PolicyConfig::new("DART_no_MIAD", PolicyKind::DartNoMiad),
    ]
}

/// Runs all `policies` on the exact same `NUM_SEEDS` workload blueprints in parallel,
/// enforces per-run & cross-model Sanity Checks, and returns runs grouped by policy index.
fn run_suite_parallel(
    workload_cfg: &WorkloadConfig,
    policies: &[PolicyConfig],
    profile: PowerProfile,
    num_seeds: usize,
) -> Vec<Vec<RunResult>> {
    let blueprints: Vec<WorkloadBlueprint> = (0..num_seeds)
        .map(|i| WorkloadBlueprint::generate(BASE_SEED + (i as u64), workload_cfg.clone()))
        .collect();

    // Parallelize across seeds using std::thread::scope (zero external dependencies)
    let seed_results: Vec<Vec<RunResult>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(num_seeds);
        for bp in &blueprints {
            handles.push(scope.spawn(move || {
                let mut per_policy = Vec::with_capacity(policies.len());
                for pol in policies {
                    let res = run_simulation(bp, pol, profile);
                    assert_run_sanity(
                        &res,
                        bp.expected_web_sessions,
                        bp.expected_dl_pkts,
                        bp.expected_ul_pkts,
                        bp.expected_data_bytes,
                    );
                    per_policy.push(res);
                }
                assert_cross_model_equality(&per_policy);
                per_policy
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("worker thread panicked"))
            .collect()
    });

    let mut by_policy: Vec<Vec<RunResult>> = vec![Vec::with_capacity(num_seeds); policies.len()];
    for per_pol in seed_results {
        for (p_idx, run) in per_pol.into_iter().enumerate() {
            by_policy[p_idx].push(run);
        }
    }
    by_policy
}

fn sample_step_beta(trace: &[BetaSample], t_s: f64) -> f64 {
    // Beta starts at 1.0 at t=0 and updates as a right-continuous step function
    let mut val = 1.0;
    for s in trace {
        if s.time_s <= t_s {
            val = s.beta;
        } else {
            break;
        }
    }
    val
}

fn write_paired_csv(path: &Path, rows: &[PairedTestRow]) {
    let file = File::create(path).expect("failed to create paired stats CSV");
    let mut w = BufWriter::new(file);
    writeln!(w, "{}", PairedTestRow::csv_header()).unwrap();
    for r in rows {
        writeln!(w, "{}", r.to_csv_line()).unwrap();
    }
}

fn collect_paired_metrics(
    scenario: &str,
    comparison: &str,
    a_runs: &[RunResult],
    b_runs: &[RunResult],
    out: &mut Vec<PairedTestRow>,
) {
    let metrics_list: [(&str, fn(&RunResult) -> f64); 8] = [
        ("avg_power_mw", |r| r.avg_power_mw),
        ("e_idle_j", |r| r.energy.idle * 1e-3),
        ("avg_e2e_ms", |r| r.avg_e2e_delay_ms),
        ("p95_e2e_ms", |r| r.p95_e2e_delay_ms),
        ("p99_e2e_ms", |r| r.p99_e2e_delay_ms),
        ("avg_plt_ms", |r| r.avg_plt_ms),
        ("edp_e2e_js", |r| r.edp_e2e_js),
        ("edp_plt_js", |r| r.edp_plt_js),
    ];
    for (m_name, ext) in metrics_list {
        out.push(PairedTestRow::compute(
            scenario, comparison, m_name, a_runs, b_runs, ext,
        ));
    }
    out.push(PairedTestRow::compute(
        scenario,
        comparison,
        "null_frames",
        a_runs,
        b_runs,
        |r| r.null_frames as f64,
    ));
}

fn write_aggregated_csv(path: &Path, rows: &[AggregatedRow]) {
    let file = File::create(path).expect("failed to create CSV file");
    let mut w = BufWriter::new(file);
    writeln!(w, "{}", AggregatedRow::csv_header()).unwrap();
    for r in rows {
        writeln!(w, "{}", r.to_csv_line()).unwrap();
    }
}

fn print_summary_table(title: &str, rows: &[AggregatedRow]) {
    println!("\n=== {} ===", title);
    println!(
        "{:<20} {:>9} {:>9} {:>9} {:>9} {:>9} {:>9} {:>9} {:>8} {:>7}",
        "Policy",
        "Pwr(mW)",
        "IL(J)",
        "E2E(ms)",
        "p95(ms)",
        "p99(ms)",
        "PLT(ms)",
        "EDP_E2E",
        "Nulls",
        "FS_rate"
    );
    println!("{}", "-".repeat(110));
    for r in rows {
        println!(
            "{:<20} {:>9.2} {:>9.2} {:>9.2} {:>9.2} {:>9.2} {:>9.1} {:>9.3} {:>8.1} {:>7.3}",
            r.policy,
            r.avg_power_mw.mean,
            r.e_idle_j.mean,
            r.avg_e2e_ms.mean,
            r.p95_e2e_ms.mean,
            r.p99_e2e_ms.mean,
            r.avg_plt_ms.mean,
            r.edp_e2e_js.mean,
            r.null_frames.mean,
            r.false_sleep_rate.mean,
        );
    }
}

fn main() {
    let t0 = Instant::now();
    let results_dir = Path::new("results");
    fs::create_dir_all(results_dir).expect("failed to create results directory");

    let saha = PowerProfile::saha_2015();
    let halperin = PowerProfile::halperin_2010();
    println!(
        "DART-PSM Discrete-Event Simulator (20 seeds x 50 scheduled web sessions + mixed BG/ServerBurst)"
    );
    println!(
        "Derived break-even T_be: Saha 2015 = {} us ({:.2} ms), Halperin 2010 = {} us ({:.2} ms)",
        saha.break_even_us(),
        (saha.break_even_us() as f64) * 1e-3,
        halperin.break_even_us(),
        (halperin.break_even_us() as f64) * 1e-3,
    );

    // -------------------------------------------------------------------------
    // Pre-check: Baseline Shift Candidate Comparison (HalfSigma vs OneSigma)
    // -------------------------------------------------------------------------
    let base_cfg = WorkloadConfig::default();
    let shift_policies = vec![
        PolicyConfig::new("DART_HalfSigma", PolicyKind::DartFull)
            .with_baseline_shift(BaselineShift::HalfSigma),
        PolicyConfig::new("NoTBTT_HalfSigma", PolicyKind::DartNoTbttRisk)
            .with_baseline_shift(BaselineShift::HalfSigma),
        PolicyConfig::new("DART_OneSigma", PolicyKind::DartFull)
            .with_baseline_shift(BaselineShift::OneSigma),
        PolicyConfig::new("NoTBTT_OneSigma", PolicyKind::DartNoTbttRisk)
            .with_baseline_shift(BaselineShift::OneSigma),
    ];
    let shift_runs = run_suite_parallel(&base_cfg, &shift_policies, saha, NUM_SEEDS);
    let shift_rows: Vec<AggregatedRow> = shift_policies
        .iter()
        .enumerate()
        .map(|(i, p)| AggregatedRow::from_runs("shift_ab", &p.label, "saha", &shift_runs[i]))
        .collect();
    print_summary_table("v1.2 Candidate Check: HalfSigma vs OneSigma (Saha 2015)", &shift_rows);
    for r in &shift_rows {
        println!(
            "  {:<18}: final_beta = {:.3} +/- {:.3}",
            r.policy, r.final_beta.mean, r.final_beta.ci95
        );
    }

    // -------------------------------------------------------------------------
    // Experiment 1 & 2: Main 5 Models + 3 Ablations (Saha 2015 & Halperin 2010)
    // -------------------------------------------------------------------------
    let policies_8 = all_8_policies();

    let saha_runs = run_suite_parallel(&base_cfg, &policies_8, saha, NUM_SEEDS);
    let saha_rows: Vec<AggregatedRow> = policies_8
        .iter()
        .enumerate()
        .map(|(i, p)| AggregatedRow::from_runs("exp1_saha2015", &p.label, "default", &saha_runs[i]))
        .collect();
    write_aggregated_csv(&results_dir.join("exp1_main_saha2015.csv"), &saha_rows);
    print_summary_table("Exp 1 & 2: Main + Ablations (Saha 2015, 20-seed mean)", &saha_rows);

    let halperin_runs = run_suite_parallel(&base_cfg, &policies_8, halperin, NUM_SEEDS);
    let halperin_rows: Vec<AggregatedRow> = policies_8
        .iter()
        .enumerate()
        .map(|(i, p)| {
            AggregatedRow::from_runs("exp1_halperin2010", &p.label, "default", &halperin_runs[i])
        })
        .collect();
    write_aggregated_csv(
        &results_dir.join("exp1_main_halperin2010.csv"),
        &halperin_rows,
    );
    print_summary_table(
        "Exp 1 Cross-Validation: Main + Ablations (Halperin 2010 / ns-3, 20-seed mean)",
        &halperin_rows,
    );

    // Collect matched 20-seed paired t-tests (indices in policies_8:
    // 2=APSM_100ms, 3=APSM_200ms, 4=DART_PSM, 5=DART_no_EntryGate, 6=DART_no_TBTT, 7=DART_no_MIAD)
    let mut paired_rows: Vec<PairedTestRow> = Vec::new();
    collect_paired_metrics("saha2015_cv025", "DART_vs_APSM100", &saha_runs[4], &saha_runs[2], &mut paired_rows);
    collect_paired_metrics("saha2015_cv025", "DART_vs_APSM200", &saha_runs[4], &saha_runs[3], &mut paired_rows);
    collect_paired_metrics("saha2015_cv025", "DART_vs_noEntryGate", &saha_runs[4], &saha_runs[5], &mut paired_rows);
    collect_paired_metrics("saha2015_cv025", "DART_vs_noTBTT", &saha_runs[4], &saha_runs[6], &mut paired_rows);
    collect_paired_metrics("saha2015_cv025", "DART_vs_noMIAD", &saha_runs[4], &saha_runs[7], &mut paired_rows);
    collect_paired_metrics("halperin2010_cv025", "DART_vs_APSM100", &halperin_runs[4], &halperin_runs[2], &mut paired_rows);
    collect_paired_metrics("halperin2010_cv025", "DART_vs_noTBTT", &halperin_runs[4], &halperin_runs[6], &mut paired_rows);

    // -------------------------------------------------------------------------
    // Experiment 3: Kappa Pareto Sweep vs Fixed A-PSM Tail Sweep (Saha 2015)
    // -------------------------------------------------------------------------
    let mut pareto_policies = vec![
        PolicyConfig::new("CAM", PolicyKind::Cam),
        PolicyConfig::new("Static_PSM", PolicyKind::StaticPsm),
    ];
    for tail_ms in [20u64, 50, 100, 150, 200] {
        pareto_policies.push(PolicyConfig::new(
            format!("APSM_{}ms", tail_ms),
            PolicyKind::ApsmFixed {
                tail_us: tail_ms * 1_000,
            },
        ));
    }
    for kappa_ms in [10u64, 20, 40, 60, 100, 150, 250] {
        pareto_policies.push(
            PolicyConfig::new(format!("DART_k{}ms", kappa_ms), PolicyKind::DartFull)
                .with_kappa_ms(kappa_ms),
        );
    }
    let pareto_runs = run_suite_parallel(&base_cfg, &pareto_policies, saha, NUM_SEEDS);
    let pareto_rows: Vec<AggregatedRow> = pareto_policies
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let group = if p.label.starts_with("DART_") {
                "DART_kappa_sweep"
            } else if p.label.starts_with("APSM_") {
                "APSM_tail_sweep"
            } else {
                "Reference"
            };
            let param = match p.kind {
                PolicyKind::ApsmFixed { tail_us } => format!("{}", tail_us / 1_000),
                PolicyKind::DartFull => format!("{}", p.kappa_us / 1_000),
                _ => "ref".to_string(),
            };
            AggregatedRow::from_runs(group, &p.label, param, &pareto_runs[i])
        })
        .collect();
    write_aggregated_csv(&results_dir.join("exp3_kappa_pareto.csv"), &pareto_rows);
    print_summary_table("Exp 3: Kappa Pareto Sweep vs Fixed A-PSM (Saha 2015)", &pareto_rows);

    // -------------------------------------------------------------------------
    // Experiment 4A: High-Jitter Stress Test (CV = 0.15, 0.35, 0.60)
    // -------------------------------------------------------------------------
    let jitter_policies = vec![
        PolicyConfig::new("Static_PSM", PolicyKind::StaticPsm),
        PolicyConfig::new("APSM_100ms", PolicyKind::ApsmFixed { tail_us: 100_000 }),
        PolicyConfig::new("APSM_200ms", PolicyKind::ApsmFixed { tail_us: 200_000 }),
        PolicyConfig::new("DART_PSM", PolicyKind::DartFull),
        PolicyConfig::new("DART_no_MIAD", PolicyKind::DartNoMiad),
        PolicyConfig::new("DART_no_TBTT", PolicyKind::DartNoTbttRisk),
    ];
    let mut jitter_rows = Vec::new();
    for &cv in &[0.15f64, 0.35, 0.60] {
        let mut cfg = WorkloadConfig::default();
        cfg.rtt_cv = cv;
        let runs = run_suite_parallel(&cfg, &jitter_policies, saha, NUM_SEEDS);
        if (cv - 0.60).abs() < 1e-6 {
            // jitter_policies indices: 1=APSM_100ms, 3=DART_PSM, 4=DART_no_MIAD, 5=DART_no_TBTT
            collect_paired_metrics("saha2015_cv060", "DART_vs_APSM100", &runs[3], &runs[1], &mut paired_rows);
            collect_paired_metrics("saha2015_cv060", "DART_vs_noTBTT", &runs[3], &runs[5], &mut paired_rows);
            collect_paired_metrics("saha2015_cv060", "DART_vs_noMIAD", &runs[3], &runs[4], &mut paired_rows);
        }
        for (i, p) in jitter_policies.iter().enumerate() {
            jitter_rows.push(AggregatedRow::from_runs(
                format!("cv_{:.2}", cv),
                &p.label,
                format!("{:.2}", cv),
                &runs[i],
            ));
        }
    }
    write_aggregated_csv(&results_dir.join("exp4_jitter_stress.csv"), &jitter_rows);
    print_summary_table("Exp 4A: High-Jitter Stress Test (CV=0.15, 0.35, 0.60)", &jitter_rows);

    write_paired_csv(&results_dir.join("exp2_paired_stats.csv"), &paired_rows);
    println!("\n=== Paired t-test Summary (Matched 20 Seeds, df = 19) ===");
    println!(
        "{:<18} {:<20} {:<12} {:>10} {:>10} {:>9} {:>11}",
        "Scenario", "Comparison", "Metric", "DiffMean", "+/-CI95", "Pct(%)", "p-value"
    );
    println!("{}", "-".repeat(96));
    for r in &paired_rows {
        if matches!(
            r.metric.as_str(),
            "edp_e2e_js" | "edp_plt_js" | "p95_e2e_ms" | "p99_e2e_ms" | "null_frames"
        ) {
            println!(
                "{:<18} {:<20} {:<12} {:>10.4} {:>10.4} {:>8.2}% {:>11.3e}",
                r.scenario,
                r.comparison,
                r.metric,
                r.diff_mean,
                r.diff_ci95,
                r.pct_change,
                r.p_value
            );
        }
    }

    // -------------------------------------------------------------------------
    // Experiment 4B: TCP Delayed ACK (40 ms) & L_th (56B vs 100B) Sensitivity
    // -------------------------------------------------------------------------
    let lth_policies = vec![
        PolicyConfig::new("DART_Lth_56B", PolicyKind::DartFull).with_l_th_bytes(56),
        PolicyConfig::new("DART_Lth_100B", PolicyKind::DartFull).with_l_th_bytes(100),
    ];
    let lth_runs = run_suite_parallel(&base_cfg, &lth_policies, saha, NUM_SEEDS);
    let lth_rows: Vec<AggregatedRow> = lth_policies
        .iter()
        .enumerate()
        .map(|(i, p)| AggregatedRow::from_runs("lth_sensitivity", &p.label, "base", &lth_runs[i]))
        .collect();
    print_summary_table("Aux Check: L_th Sensitivity (56B vs 100B on DNS->SYN)", &lth_rows);

    let mut delayed_cfg = WorkloadConfig::default();
    delayed_cfg.bg_ack_delay_us = 40_000; // 40 ms TCP Delayed ACK after BG push
    let delayed_policies = vec![
        PolicyConfig::new("Static_PSM", PolicyKind::StaticPsm),
        PolicyConfig::new("APSM_100ms", PolicyKind::ApsmFixed { tail_us: 100_000 }),
        PolicyConfig::new("DART_Wack_5ms", PolicyKind::DartFull).with_w_ack_ms(5),
        PolicyConfig::new("DART_Wack_45ms", PolicyKind::DartFull).with_w_ack_ms(45),
    ];
    let delayed_runs = run_suite_parallel(&delayed_cfg, &delayed_policies, saha, NUM_SEEDS);
    let mut delayed_rows: Vec<AggregatedRow> = delayed_policies
        .iter()
        .enumerate()
        .map(|(i, p)| {
            AggregatedRow::from_runs("delayed_ack_40ms", &p.label, "40ms", &delayed_runs[i])
        })
        .collect();
    delayed_rows.extend(lth_rows);
    write_aggregated_csv(&results_dir.join("exp4_delayed_ack.csv"), &delayed_rows);
    print_summary_table("Exp 4B: TCP Delayed ACK (40 ms) Auxiliary Test", &delayed_rows[..4]);

    // -------------------------------------------------------------------------
    // Experiment 4C: MIAD beta(t) Stability Trajectory (Normal, Heavy BG, High Jitter)
    // -------------------------------------------------------------------------
    let mut heavy_bg_cfg = WorkloadConfig::default();
    heavy_bg_cfg.bg_push_mean_interval_us = 2_000_000.0; // Heavy push every 2 s
    let mut high_jitter_cfg = WorkloadConfig::default();
    high_jitter_cfg.rtt_cv = 0.60;

    let regimes: [(&str, WorkloadConfig); 3] = [
        ("normal_mixed_bg8s", WorkloadConfig::default()),
        ("heavy_bg_push_2s", heavy_bg_cfg),
        ("high_jitter_cv060", high_jitter_cfg),
    ];

    let trace_file = File::create(results_dir.join("exp4_beta_trajectory.csv"))
        .expect("failed to create beta trajectory CSV");
    let mut tw = BufWriter::new(trace_file);
    writeln!(tw, "regime,time_s,beta_mean,beta_ci95,seed0_beta").unwrap();

    println!("\n=== Exp 4C: MIAD beta(t) Convergence & Stability (20-seed mean +/- 95% CI grid) ===");
    let dart_trace_pol = vec![PolicyConfig::new("DART_PSM", PolicyKind::DartFull).with_beta_trace(true)];
    for (regime_name, cfg) in &regimes {
        let runs = run_suite_parallel(cfg, &dart_trace_pol, saha, NUM_SEEDS);
        let agg = AggregatedRow::from_runs(*regime_name, "DART_PSM", *regime_name, &runs[0]);
        println!(
            "Regime {:<20}: final_beta = {:.3} +/- {:.3}, false_sleep_rate = {:.3}, avg_power = {:.2} mW, p99 = {:.2} ms",
            regime_name,
            agg.final_beta.mean,
            agg.final_beta.ci95,
            agg.false_sleep_rate.mean,
            agg.avg_power_mw.mean,
            agg.p99_e2e_ms.mean,
        );
        // Evaluate exact 20-seed mean +/- 95% CI on a uniform 5 s grid (0..=800 s)
        for step in 0..=160 {
            let t_s = (step as f64) * 5.0;
            let vals: Vec<f64> = runs[0]
                .iter()
                .map(|r| sample_step_beta(&r.beta_trace, t_s))
                .collect();
            let mc = mean_and_ci95(&vals);
            let s0 = vals[0];
            writeln!(
                tw,
                "{},{:.1},{:.4},{:.4},{:.4}",
                regime_name, t_s, mc.mean, mc.ci95, s0
            )
            .unwrap();
        }
    }

    println!(
        "\nALL SANITY CHECKS PASSED (100% workload equality, 50 non-overlapping sessions, 0 us time conservation error)."
    );
    println!("Total elapsed wall time: {:.2} s", t0.elapsed().as_secs_f64());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::workload::{BgPushSpec, DlSegmentSpec, ServerBurstSpec, WebRoundSpec, WebSessionSpec};

    #[test]
    fn test_static_psm_drains_multiple_packets_in_single_beacon_interval() {
        // Construct a minimal blueprint with 1 server burst of 4 packets arriving simultaneously before Beacon 1
        let cfg = WorkloadConfig {
            num_web_sessions: 0,
            ..WorkloadConfig::default()
        };
        let bp = WorkloadBlueprint {
            seed: 1,
            config: cfg,
            t_horizon_us: 500_000, // 500 ms
            web_sessions: vec![],
            bg_pushes: vec![],
            server_bursts: vec![ServerBurstSpec {
                first_ap_arrival_us: 50_000, // 50 ms (before Beacon 1 at 102.4 ms)
                wan_owd_us: 15_000,
                segments: vec![
                    DlSegmentSpec { len_bytes: 1200, iat_us: 0 },
                    DlSegmentSpec { len_bytes: 1200, iat_us: 0 },
                    DlSegmentSpec { len_bytes: 1200, iat_us: 0 },
                    DlSegmentSpec { len_bytes: 1200, iat_us: 0 },
                ],
            }],
            beacon_jitters_us: vec![0; 10],
            expected_web_sessions: 0,
            expected_dl_pkts: 4,
            expected_ul_pkts: 2, // 2 Pure TCP ACKs for 4 DL packets
            expected_data_bytes: 4 * 1200 + 2 * 52,
            expected_web_bytes: 0,
        };

        let static_pol = PolicyConfig::new("Static_PSM", PolicyKind::StaticPsm);
        let res = run_simulation(&bp, &static_pol, PowerProfile::saha_2015());
        assert_run_sanity(&res, 0, 4, 2, 4 * 1200 + 2 * 52);
        // Must have sent 4 PS-Polls (one per buffered packet) and ZERO Null frames
        assert_eq!(res.ps_polls, 4);
        assert_eq!(res.null_frames, 0);
        // All 4 packets must be drained inside Beacon 1 (~52.4 ms MAC delay, NOT 150-350 ms!)
        assert!(
            res.avg_mac_psm_delay_ms < 65.0,
            "Static PSM failed to drain More Data=1 in same BI: avg_mac_delay={} ms",
            res.avg_mac_psm_delay_ms
        );
    }

    #[test]
    fn test_dart_option_b_bypasses_cam_and_filters_immediate_bg_ack() {
        let cfg = WorkloadConfig {
            num_web_sessions: 0,
            bg_ack_delay_us: 1_500, // 1.5 ms QuickACK
            ..WorkloadConfig::default()
        };
        let bp = WorkloadBlueprint {
            seed: 2,
            config: cfg,
            t_horizon_us: 500_000,
            web_sessions: vec![],
            bg_pushes: vec![BgPushSpec {
                ap_arrival_us: 50_000,
                wan_owd_us: 20_000,
                len_bytes: 220,
            }],
            server_bursts: vec![],
            beacon_jitters_us: vec![0; 10],
            expected_web_sessions: 0,
            expected_dl_pkts: 1,
            expected_ul_pkts: 1, // Dynamic 52B Pure TCP ACK 1.5ms after RX
            expected_data_bytes: 220 + 52,
            expected_web_bytes: 0,
        };

        let dart_pol = PolicyConfig::new("DART_PSM", PolicyKind::DartFull);
        let res = run_simulation(&bp, &dart_pol, PowerProfile::saha_2015());
        assert_run_sanity(&res, 0, 1, 1, 272);
        // Option B: 1 PS-Poll, More Data == 0 -> ZERO Null frames, immediate ACK sent with PM=1!
        assert_eq!(res.ps_polls, 1);
        assert_eq!(res.null_frames, 0, "Single BG push + immediate ACK should never trigger CAM");
    }

    #[test]
    fn test_dart_revised_event2_dns_and_syn_enter_cam_immediately() {
        // Verify 70B DNS Query + 60B TCP SYN from DOZE enter CAM_UL_WAIT (no ~100ms Beacon trap!)
        let cfg = WorkloadConfig {
            num_web_sessions: 1,
            ..WorkloadConfig::default()
        };
        let bp = WorkloadBlueprint {
            seed: 3,
            config: cfg,
            t_horizon_us: 1_000_000,
            web_sessions: vec![WebSessionSpec {
                session_id: 0,
                start_us: 110_000, // Right after Beacon 1 (worst case if slept!)
                rounds: vec![
                    WebRoundSpec {
                        ul_len_bytes: 70, // DNS Query (< 100B)
                        server_rtt_us: 20_000,
                        dl_segments: vec![DlSegmentSpec { len_bytes: 180, iat_us: 0 }],
                        think_after_us: 1_500,
                        send_tcp_ack: false,
                    },
                    WebRoundSpec {
                        ul_len_bytes: 60, // TCP SYN (< 100B)
                        server_rtt_us: 30_000,
                        dl_segments: vec![DlSegmentSpec { len_bytes: 60, iat_us: 0 }],
                        think_after_us: 0,
                        send_tcp_ack: true,
                    },
                ],
            }],
            bg_pushes: vec![],
            server_bursts: vec![],
            beacon_jitters_us: vec![0; 15],
            expected_web_sessions: 1,
            expected_dl_pkts: 2,
            expected_ul_pkts: 3, // DNS + SYN + 52B ACK
            expected_data_bytes: 70 + 180 + 60 + 60 + 52,
            expected_web_bytes: 70 + 180 + 60 + 60,
        };

        let dart_56 = PolicyConfig::new("DART_PSM", PolicyKind::DartFull).with_l_th_bytes(56);
        let dart_100 = PolicyConfig::new("DART_Lth100", PolicyKind::DartFull).with_l_th_bytes(100);
        let static_pol = PolicyConfig::new("Static_PSM", PolicyKind::StaticPsm);
        let res_dart_56 = run_simulation(&bp, &dart_56, PowerProfile::saha_2015());
        let res_dart_100 = run_simulation(&bp, &dart_100, PowerProfile::saha_2015());
        let res_static = run_simulation(&bp, &static_pol, PowerProfile::saha_2015());

        assert_run_sanity(&res_dart_56, 1, 2, 3, 422);
        assert_run_sanity(&res_dart_100, 1, 2, 3, 422);
        assert_run_sanity(&res_static, 1, 2, 3, 422);

        // With L_th = 56 B, both DNS (70 B from DOZE) and SYN (60 B in CamDlBurst) enter CAM_UL_WAIT -> PLT ~56 ms!
        assert!(
            res_dart_56.avg_plt_ms < 65.0,
            "DART L_th=56B failed: PLT={} ms",
            res_dart_56.avg_plt_ms
        );
        // With L_th = 100 B, DNS (from DOZE) succeeds, while SYN (60 B in CamDlBurst) is misclassified as ACK -> PLT ~96 ms
        assert!(
            res_dart_100.avg_plt_ms > res_dart_56.avg_plt_ms + 20.0,
            "Expected L_th=100B in-CAM SYN misclassification gap: 100B={} vs 56B={}",
            res_dart_100.avg_plt_ms,
            res_dart_56.avg_plt_ms
        );
        // Under Static PSM, both DNS and SYN wait for Beacons => PLT > 150 ms
        assert!(
            res_static.avg_plt_ms > 150.0,
            "Static PSM expected high PLT, got {} ms",
            res_static.avg_plt_ms
        );
    }

    #[test]
    fn test_student_t_two_tailed_p_accuracy() {
        // Known exact critical values: df=19, t=2.093024 -> p=0.05; t=2.860935 -> p=0.01
        let p05 = crate::metrics::student_t_two_tailed_p(2.093024, 19);
        assert!((p05 - 0.05).abs() < 1e-4, "p05={p05}");
        let p01 = crate::metrics::student_t_two_tailed_p(2.860935, 19);
        assert!((p01 - 0.01).abs() < 1e-4, "p01={p01}");
    }

    #[test]
    fn test_all_8_models_same_condition_sanity_and_time_conservation() {
        let cfg = WorkloadConfig::default();
        let bp = WorkloadBlueprint::generate(999, cfg);
        let pols = all_8_policies();
        let mut runs = Vec::new();
        for p in &pols {
            let r = run_simulation(&bp, p, PowerProfile::saha_2015());
            assert_run_sanity(
                &r,
                bp.expected_web_sessions,
                bp.expected_dl_pkts,
                bp.expected_ul_pkts,
                bp.expected_data_bytes,
            );
            runs.push(r);
        }
        assert_cross_model_equality(&runs);
    }
}
