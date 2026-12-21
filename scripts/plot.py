#!/usr/bin/env python3
"""
IEEE publication-grade figure generator for DART-PSM v1.2 evaluation.
Reads CSV outputs from `results/` and writes 300 DPI PNG and vector PDF figures to `figures/`.

Figures generated:
  1. fig1_main_comparison    - Energy breakdown (broken y-axis) + Saha/Halperin normalized EDP
  2. fig2_pareto_kappa       - Power vs. Avg E2E Delay & Power vs. Web PLT + MIAD zoom-in inset
  3. fig3_ablation           - Ablation p95/p99 tail latency + Null frames & final beta synergy
  4. fig4_stress_and_beta    - High-jitter CV stress test + 20-seed mean +/- 95% CI beta(t)
  5. fig5_protocol_timeline  - Conceptual 2-row timeline comparing Standard A-PSM vs. DART-PSM v1.2
"""

from __future__ import annotations

import csv
from pathlib import Path
from typing import Dict, List

import matplotlib as mpl
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.gridspec import GridSpec

# ---------------------------------------------------------------------------
# IEEE Publication Styling & Okabe-Ito Colorblind-Safe Palette
# ---------------------------------------------------------------------------
mpl.rcParams.update(
    {
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
        "mathtext.fontset": "stixsans",  # Crisp Greek glyphs across all PDF viewers
        "font.size": 9.2,
        "axes.titlesize": 10.0,
        "axes.titleweight": "bold",
        "axes.labelsize": 9.2,
        "xtick.labelsize": 8.4,
        "ytick.labelsize": 8.4,
        "legend.fontsize": 7.9,
        "axes.linewidth": 0.8,
        "grid.linewidth": 0.5,
        "grid.alpha": 0.35,
        "savefig.dpi": 300,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    }
)

C_BLUE = "#0072B2"       # DART-PSM primary
C_VERMILION = "#D55E00"  # Idle Listening / A-PSM / High Jitter
C_TEAL = "#009E73"       # Static PSM / Sleep
C_ORANGE = "#E69F00"     # Transition / MIAD / Accent
C_PURPLE = "#CC79A7"     # RX / Heavy BG Push
C_SKY = "#56B4E9"        # Secondary / Ablation
C_GRAY = "#595959"       # Reference / Neutral

ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "results"
FIGURES_DIR = ROOT / "figures"


def load_csv(filename: str) -> List[Dict[str, str]]:
    with open(RESULTS_DIR / filename, "r", encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def index_by_policy(rows: List[Dict[str, str]]) -> Dict[str, Dict[str, str]]:
    return {r["policy"]: r for r in rows}


def save_figure(fig: plt.Figure, stem: str) -> None:
    FIGURES_DIR.mkdir(parents=True, exist_ok=True)
    png_path = FIGURES_DIR / f"{stem}.png"
    pdf_path = FIGURES_DIR / f"{stem}.pdf"
    fig.savefig(png_path, dpi=300, bbox_inches="tight", pad_inches=0.07)
    fig.savefig(pdf_path, bbox_inches="tight", pad_inches=0.07)
    plt.close(fig)
    print(f"Saved {png_path.name} and {pdf_path.name}")


# ---------------------------------------------------------------------------
# Figure 1: Main Energy Breakdown (Broken Y-Axis) + Cross-Validation EDP
# ---------------------------------------------------------------------------
def plot_fig1_main_comparison() -> None:
    saha = index_by_policy(load_csv("exp1_main_saha2015.csv"))
    halp = index_by_policy(load_csv("exp1_main_halperin2010.csv"))

    fig = plt.figure(figsize=(11.8, 4.9))
    outer = GridSpec(1, 2, width_ratios=[1.08, 1.0], wspace=0.26, figure=fig)

    # --- Left Panel (a): Broken Y-Axis Stacked Bar Chart ---
    left_gs = outer[0].subgridspec(2, 1, height_ratios=[1.0, 3.4], hspace=0.09)
    ax_top = fig.add_subplot(left_gs[0])
    ax_bot = fig.add_subplot(left_gs[1], sharex=ax_top)

    models = ["CAM", "Static_PSM", "APSM_100ms", "APSM_200ms", "DART_PSM"]
    labels = ["CAM", "Static\nPSM", "A-PSM\n(100 ms)", "A-PSM\n(200 ms)", "DART-PSM\n(Proposed)"]
    x = np.arange(len(models))
    width = 0.56

    e_sleep = np.array([float(saha[m]["e_sleep_j"]) for m in models])
    e_tr = np.array([float(saha[m]["e_tr_j"]) for m in models])
    e_rx = np.array([float(saha[m]["e_rx_j"]) for m in models])
    e_tx = np.array([float(saha[m]["e_tx_j"]) for m in models])
    e_idle = np.array([float(saha[m]["e_idle_j"]) for m in models])
    e_tot = np.array([float(saha[m]["total_energy_j"]) for m in models])

    components = [
        ("Sleep (Doze)", e_sleep, C_TEAL, None),
        ("Transition", e_tr, C_ORANGE, None),
        ("RX + TX Active", e_rx + e_tx, C_PURPLE, None),
        ("Idle Listening (IL)", e_idle, C_VERMILION, "///"),
    ]

    for ax in (ax_top, ax_bot):
        bottom = np.zeros(len(models))
        for name, vals, color, hatch in components:
            ax.bar(
                x, vals, width, bottom=bottom, label=name, color=color,
                edgecolor="white", linewidth=0.6, hatch=hatch, alpha=0.92, zorder=3,
            )
            bottom += vals
        ax.grid(axis="y", linestyle="--", zorder=0)
        ax.spines["right"].set_visible(False)

    ax_top.set_ylim(218, 268)
    ax_bot.set_ylim(0, 49.0)
    ax_bot.set_xlim(-0.55, 4.68)
    ax_top.spines["bottom"].set_visible(False)
    ax_top.spines["top"].set_visible(False)
    ax_bot.spines["top"].set_visible(False)
    ax_top.tick_params(axis="x", which="both", bottom=False, labelbottom=False)
    ax_top.set_yticks([225, 250])

    # Diagonal break marks
    d = 0.012
    kwargs = dict(transform=ax_top.transAxes, color="black", clip_on=False, linewidth=0.9)
    ax_top.plot((-d, +d), (-d * 3.2, +d * 3.2), **kwargs)
    kwargs.update(transform=ax_bot.transAxes)
    ax_bot.plot((-d, +d), (1 - d, 1 + d), **kwargs)

    # Total energy labels (completely unobstructed)
    ax_top.text(0, e_tot[0] + 3.0, f"{e_tot[0]:.1f} J", ha="center", va="bottom", fontsize=8.3, fontweight="bold")
    for i in range(1, len(models)):
        weight = "bold" if models[i] == "DART_PSM" else "normal"
        col = C_BLUE if models[i] == "DART_PSM" else "#222222"
        ax_bot.text(x[i], e_tot[i] + 0.9, f"{e_tot[i]:.1f} J", ha="center", va="bottom", fontsize=8.3, fontweight=weight, color=col)

    # Callout box placed above bars 2..4; arrow curves cleanly around right edge of "24.3 J" to IL slice!
    il_dart = e_idle[4]
    red_100 = (1.0 - il_dart / e_idle[2]) * 100.0
    red_200 = (1.0 - il_dart / e_idle[3]) * 100.0
    ax_bot.annotate(
        f"DART-PSM IL Energy:\n-{red_100:.1f}% vs. 100 ms  |  -{red_200:.1f}% vs. 200 ms",
        xy=(4.28, 19.6),
        xytext=(3.05, 43.2),
        ha="center", va="center",
        fontsize=7.8, fontweight="bold", color="#7A2E00",
        bbox=dict(boxstyle="round,pad=0.32", facecolor="#FFF4EB", edgecolor=C_VERMILION, linewidth=0.9),
        arrowprops=dict(arrowstyle="->", color=C_VERMILION, lw=1.15, connectionstyle="arc3,rad=-0.42"),
        zorder=5,
    )

    ax_bot.set_xticks(x)
    ax_bot.set_xticklabels(labels)
    ax_bot.set_ylabel("Total Energy over 50 Sessions (J)")
    ax_bot.yaxis.set_label_coords(-0.11, 0.62)
    ax_top.set_title("(a) Radio-State Energy Breakdown (Saha 2015, 20 Seeds)", pad=32)

    handles, leg_labels = ax_bot.get_legend_handles_labels()
    ax_top.legend(
        handles, leg_labels, loc="upper center", bbox_to_anchor=(0.5, 1.48),
        ncol=4, frameon=False, columnspacing=0.85, handletextpad=0.4, fontsize=7.7,
    )

    # --- Right Panel (b): Normalized EDP Cross-Validation ---
    ax_r = fig.add_subplot(outer[1])

    clusters = [
        ("Saha 2015\nEDP (E2E)", saha, "edp_e2e_js", "edp_e2e_ci95"),
        ("Saha 2015\nEDP (PLT)", saha, "edp_plt_js", "edp_plt_ci95"),
        ("Halperin 2010\nEDP (E2E)", halp, "edp_e2e_js", "edp_e2e_ci95"),
        ("Halperin 2010\nEDP (PLT)", halp, "edp_plt_js", "edp_plt_ci95"),
    ]
    bar_specs = [
        ("Static_PSM", "Static PSM", C_TEAL),
        ("APSM_200ms", "A-PSM (200 ms)", C_ORANGE),
        ("APSM_100ms", "A-PSM (100 ms)", C_VERMILION),
        ("DART_PSM", "DART-PSM (Proposed)", C_BLUE),
    ]

    cx = np.arange(len(clusters))
    bw = 0.19
    offsets = np.array([-1.5, -0.5, 0.5, 1.5]) * bw

    for bi, (pol_key, pol_name, color) in enumerate(bar_specs):
        norm_vals = []
        norm_cis = []
        for _, data, col_m, col_ci in clusters:
            ref = float(data["APSM_100ms"][col_m])
            val = float(data[pol_key][col_m])
            ci = float(data[pol_key][col_ci])
            norm_vals.append(100.0 * val / ref)
            norm_cis.append(100.0 * ci / ref)

        bars = ax_r.bar(
            cx + offsets[bi], norm_vals, bw, yerr=norm_cis, capsize=2.5,
            error_kw=dict(elinewidth=0.9, ecolor="#222222"),
            label=pol_name, color=color, edgecolor="white", linewidth=0.5, alpha=0.94, zorder=3,
        )

        if pol_key == "DART_PSM":
            for ci_idx, bar in enumerate(bars):
                pct_diff = norm_vals[ci_idx] - 100.0
                y_pos = bar.get_height() + norm_cis[ci_idx] + 3.2
                if abs(y_pos - 100.0) < 6.0:
                    y_pos = 104.5
                ax_r.text(
                    bar.get_x() + bar.get_width() / 2.0, y_pos,
                    f"{pct_diff:.1f}%",
                    ha="center", va="bottom", fontsize=7.7, fontweight="bold", color=C_BLUE,
                    bbox=dict(boxstyle="round,pad=0.10", facecolor="white", edgecolor="none", alpha=0.88),
                    zorder=6,
                )

    ax_r.axhline(100.0, color=C_GRAY, linestyle="--", linewidth=0.9, zorder=2)
    ax_r.set_xticks(cx)
    ax_r.set_xticklabels([c[0] for c in clusters])
    ax_r.set_ylim(0, 186)
    ax_r.set_ylabel("Normalized EDP (% of A-PSM 100 ms, Lower is Better)")
    ax_r.set_title("(b) EDP Cross-Validation: Saha 2015 vs. Halperin 2010", pad=32)
    ax_r.grid(axis="y", linestyle="--", zorder=0)
    ax_r.spines["top"].set_visible(False)
    ax_r.spines["right"].set_visible(False)
    ax_r.legend(
        loc="upper center", bbox_to_anchor=(0.5, 1.11),
        ncol=2, frameon=False, columnspacing=1.2, handletextpad=0.5, fontsize=7.9,
    )

    save_figure(fig, "fig1_main_comparison")


# ---------------------------------------------------------------------------
# Figure 2: Pareto Curves (Power vs. Avg E2E Delay & Web PLT + Zoom-In Inset)
# ---------------------------------------------------------------------------
def plot_fig2_pareto_kappa() -> None:
    rows = load_csv("exp3_kappa_pareto.csv")
    apsm = [r for r in rows if r["group"] == "APSM_tail_sweep"]
    dart = [r for r in rows if r["group"] == "DART_kappa_sweep"]
    static_row = next(r for r in rows if r["policy"] == "Static_PSM")
    cam_row = next(r for r in rows if r["policy"] == "CAM")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.7))
    fig.subplots_adjust(wspace=0.25)

    def draw_panel(ax: plt.Axes, y_col: str, y_ci_col: str, y_label: str, title: str, is_plt: bool) -> None:
        sx = float(static_row["avg_power_mw"])
        sy = float(static_row[y_col])
        ax.errorbar(
            [sx], [sy],
            xerr=[float(static_row["avg_power_ci95"])],
            yerr=[float(static_row[y_ci_col])],
            fmt="^", color=C_TEAL, markersize=8, capsize=2.5,
            label="Static PSM", zorder=5,
        )
        ax.annotate(
            "Static PSM", xy=(sx, sy),
            xytext=(sx + 0.65, sy + (10 if is_plt else 0.7)),
            fontsize=8.0, fontweight="bold", color=C_TEAL,
        )

        # Fixed A-PSM sweep
        ax_p = [float(r["avg_power_mw"]) for r in apsm]
        ax_p_ci = [float(r["avg_power_ci95"]) for r in apsm]
        ax_y = [float(r[y_col]) for r in apsm]
        ax_y_ci = [float(r[y_ci_col]) for r in apsm]
        ax.errorbar(
            ax_p, ax_y, xerr=ax_p_ci, yerr=ax_y_ci,
            fmt="s--", color=C_VERMILION, linewidth=1.6, markersize=5.8,
            capsize=2.2, label="Fixed A-PSM (Tail 20–200 ms)", zorder=4,
        )
        apsm_offsets = {
            "20": (1.45, 2.0 if is_plt else 0.35),
            "50": (0.85, 11.0 if is_plt else 1.2),
            "100": (0.0, 12.0 if is_plt else 1.3),
            "150": (0.0, 12.0 if is_plt else 1.3),
            "200": (-0.4, 12.0 if is_plt else 1.3),
        }
        for r, px, py in zip(apsm, ax_p, ax_y):
            p = r["param_val"]
            dx, dy = apsm_offsets.get(p, (0.3, 1.0))
            ax.text(px + dx, py + dy, f"{p}ms", fontsize=7.6, color="#8C3800", ha="center")

        # DART-PSM kappa sweep
        dx_p = [float(r["avg_power_mw"]) for r in dart]
        dx_p_ci = [float(r["avg_power_ci95"]) for r in dart]
        dx_y = [float(r[y_col]) for r in dart]
        dx_y_ci = [float(r[y_ci_col]) for r in dart]
        ax.errorbar(
            dx_p, dx_y, xerr=dx_p_ci, yerr=dx_y_ci,
            fmt="o-", color=C_BLUE, linewidth=1.9, markersize=5.4,
            capsize=2.0, label=r"DART-PSM ($\kappa$ = 10–250 ms)", zorder=5,
        )

        # Default kappa = 150 ms star
        def_row = next(r for r in dart if r["param_val"] == "150")
        kx = float(def_row["avg_power_mw"])
        ky = float(def_row[y_col])
        ax.plot(
            kx, ky, marker="*", markersize=13.5, color="#FFD700",
            markeredgecolor=C_BLUE, markeredgewidth=1.1, zorder=7,
            label=r"DART-PSM Default ($\kappa$ = 150 ms)",
        )
        ax.annotate(
            r"Default ($\kappa$=150 ms)",
            xy=(kx, ky),
            xytext=(kx + 1.85, ky - (32.0 if is_plt else 2.85)),
            fontsize=7.6, color=C_BLUE, ha="center",
            arrowprops=dict(arrowstyle="-", color=C_BLUE, lw=0.8, alpha=0.85),
        )

        # Pareto Better directional arrow in open lower-left space, completely clear of A-PSM line!
        if not is_plt:
            ax.annotate(
                "Pareto Better\n(Lower Power & Delay)",
                xy=(24.8, 22.8),
                xytext=(26.5, 33.2),
                ha="center", va="center",
                fontsize=7.5, fontweight="bold", color="#1A4D7C",
                bbox=dict(boxstyle="round,pad=0.24", facecolor="#EEF6FC", edgecolor=C_BLUE, lw=0.8),
                arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.45),
            )
            ax.set_ylim(19.5, 49.5)
        else:
            ax.annotate(
                "Pareto Better\n(Lower Power & PLT)",
                xy=(24.8, 338.0),
                xytext=(26.5, 450.0),
                ha="center", va="center",
                fontsize=7.5, fontweight="bold", color="#1A4D7C",
                bbox=dict(boxstyle="round,pad=0.24", facecolor="#EEF6FC", edgecolor=C_BLUE, lw=0.8),
                arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.45),
            )
            ax.set_ylim(295, 635)

        # Zoom-in inset in upper-right empty space demonstrating low kappa sensitivity via MIAD!
        ax_in = ax.inset_axes([0.52, 0.44, 0.45, 0.42])
        ax_in.plot(dx_p, dx_y, "o-", color=C_BLUE, linewidth=1.5, markersize=4.6, zorder=4)
        ax_in.plot(kx, ky, marker="*", markersize=10.5, color="#FFD700", markeredgecolor=C_BLUE, markeredgewidth=0.9, zorder=6)

        in_offsets = {
            "10": (0.11, -0.05 if not is_plt else -0.5),
            "20": (0.11, 0.18 if not is_plt else 2.2),
            "40": (-0.11, -0.28 if not is_plt else -3.0),
            "60": (0.12, 0.48 if not is_plt else 5.8),
            "100": (-0.13, -0.30 if not is_plt else -3.8),
            "150": (0.14, 0.08 if not is_plt else 1.2),
            "250": (-0.08, -0.46 if not is_plt else -5.8),
        }
        for r, px, py in zip(dart, dx_p, dx_y):
            p = r["param_val"]
            ox, oy = in_offsets[p]
            lbl = f"{p}*" if p == "150" else f"{p}"
            ax_in.text(
                px + ox, py + oy, lbl,
                fontsize=6.8, color="#003E6B" if p == "150" else "#222222",
                fontweight="bold" if p == "150" else "normal",
                ha="center", va="center",
            )
        ax_in.set_xlim(29.36, 30.22)
        if not is_plt:
            ax_in.set_ylim(23.1, 28.0)
            ax_in.set_yticks([24, 26, 28])
        else:
            ax_in.set_ylim(336, 388)
            ax_in.set_yticks([340, 360, 380])
        ax_in.set_xticks([29.5, 29.8, 30.1])
        ax_in.tick_params(labelsize=6.8, pad=1.5)
        ax_in.set_title(r"Zoom: Low $\kappa$ sensitivity via MIAD", fontsize=7.3, fontweight="bold", color="#1A4D7C", pad=3)
        ax_in.set_facecolor("#FAFCFF")
        ax_in.grid(True, linestyle=":", alpha=0.5)
        for sp in ax_in.spines.values():
            sp.set_edgecolor(C_BLUE)
            sp.set_linewidth(0.8)

        # Off-scale CAM note above zoom inset
        cam_p = float(cam_row["avg_power_mw"])
        cam_y = float(cam_row[y_col])
        ax.text(
            0.98, 0.97,
            f"CAM (off-scale): {cam_p:.1f} mW, {cam_y:.1f} ms",
            transform=ax.transAxes, ha="right", va="top",
            fontsize=7.3, color=C_GRAY,
            bbox=dict(boxstyle="round,pad=0.20", facecolor="#F5F5F5", edgecolor="#CCCCCC", lw=0.6),
        )

        ax.set_xlim(23.5, 43.2)
        ax.set_xlabel("Average Radio Power (mW)")
        ax.set_ylabel(y_label)
        ax.set_title(title)
        ax.grid(True, linestyle="--", zorder=0)
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)

    draw_panel(ax1, "avg_e2e_ms", "avg_e2e_ci95", "Average End-to-End Delay (ms)", "(a) Power vs. Average E2E Packet Delay", is_plt=False)
    draw_panel(ax2, "avg_plt_ms", "avg_plt_ci95", "Average Web Page Load Time (ms)", "(b) Power vs. Average Web PLT", is_plt=True)

    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(
        handles, labels, loc="upper center", bbox_to_anchor=(0.5, 1.03),
        ncol=4, frameon=False, columnspacing=1.2, handletextpad=0.5, fontsize=8.1,
    )
    save_figure(fig, "fig2_pareto_kappa")


# ---------------------------------------------------------------------------
# Figure 3: Ablation Study (Tail Latency p95/p99 + Null Frames & Final Beta)
# ---------------------------------------------------------------------------
def plot_fig3_ablation() -> None:
    saha = index_by_policy(load_csv("exp1_main_saha2015.csv"))
    variants = [
        ("DART_PSM", "DART-PSM\n(Full v1.2)"),
        ("DART_no_EntryGate", "w/o Entry Gate\n(No Option B)"),
        ("DART_no_TBTT", "w/o TBTT-Risk\n(Geom-Matched)"),
        ("DART_no_MIAD", "w/o MIAD\n" + r"(Fixed $\beta$=1.0)"),
    ]
    x = np.arange(len(variants))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.5))
    fig.subplots_adjust(wspace=0.28)

    # --- Panel (a): p95 & p99 E2E Tail Latency ---
    p95 = [float(saha[k]["p95_e2e_ms"]) for k, _ in variants]
    p95_ci = [float(saha[k]["p95_e2e_ci95"]) for k, _ in variants]
    p99 = [float(saha[k]["p99_e2e_ms"]) for k, _ in variants]
    p99_ci = [float(saha[k]["p99_e2e_ci95"]) for k, _ in variants]

    bw = 0.34
    b1 = ax1.bar(
        x - bw / 2, p95, bw, yerr=p95_ci, capsize=3,
        color=C_BLUE, edgecolor="white", alpha=0.92,
        error_kw=dict(elinewidth=0.9, ecolor="#222222"),
        label="p95 E2E Delay", zorder=3,
    )
    b2 = ax1.bar(
        x + bw / 2, p99, bw, yerr=p99_ci, capsize=3,
        color=C_VERMILION, edgecolor="white", alpha=0.90,
        error_kw=dict(elinewidth=0.9, ecolor="#222222"),
        label="p99 E2E Delay", zorder=3,
    )

    for i, bar in enumerate(b1):
        ax1.text(bar.get_x() + bar.get_width() / 2, bar.get_height() + p95_ci[i] + 1.5, f"{p95[i]:.1f}", ha="center", va="bottom", fontsize=7.9, fontweight="bold" if i == 0 else "normal", color=C_BLUE)
    for i, bar in enumerate(b2):
        ax1.text(bar.get_x() + bar.get_width() / 2, bar.get_height() + p99_ci[i] + 1.5, f"{p99[i]:.1f}", ha="center", va="bottom", fontsize=7.9, fontweight="bold" if i == 0 else "normal", color="#9C3F00")

    ax1.annotate(
        "+12.7 ms p95 (p < 1e-10)\n(BG pushes pollute MIAD)",
        xy=(1 - bw / 2, p95[1] + p95_ci[1] + 7.5),
        xytext=(0.52, 139.0),
        ha="center", va="center", fontsize=7.5, fontweight="bold", color="#7A2E00",
        bbox=dict(boxstyle="round,pad=0.28", facecolor="#FFF4EB", edgecolor=C_VERMILION, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=C_VERMILION, lw=1.05, connectionstyle="arc3,rad=-0.10"),
        zorder=6,
    )

    ax1.set_xticks(x)
    ax1.set_xticklabels([lbl for _, lbl in variants])
    ax1.set_ylim(0, 156)
    ax1.set_ylabel("End-to-End Tail Latency (ms)")
    ax1.set_title("(a) Ablation Impact on p95 & p99 Tail Latency")
    ax1.grid(axis="y", linestyle="--", zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92)

    # --- Panel (b): Null Frame Overhead (Consistent Bar Colors) + Standalone Beta Markers ---
    nulls = [float(saha[k]["null_frames"]) for k, _ in variants]
    nulls_ci = [float(saha[k]["null_frames_ci95"]) for k, _ in variants]
    betas = [float(saha[k]["final_beta"]) for k, _ in variants]

    # Consistent color semantics: DART-PSM in deep blue, ablations in soft slate-blue (w/o Entry Gate highlighted via hatch)
    bn = ax2.bar(
        x[0:1], nulls[0:1], 0.50, yerr=nulls_ci[0:1], capsize=3,
        color=C_BLUE, edgecolor="white", alpha=0.94,
        error_kw=dict(elinewidth=0.9, ecolor="#222222"),
        label="Null Frames (DART-PSM Full)", zorder=3,
    )
    bn_ab = ax2.bar(
        x[1:], nulls[1:], 0.50, yerr=nulls_ci[1:], capsize=3,
        color=C_SKY, edgecolor="#2B5B84", linewidth=0.7, alpha=0.82,
        error_kw=dict(elinewidth=0.9, ecolor="#222222"),
        label="Null Frames (Ablation Variants)", zorder=3,
    )
    # Subtle hatching on w/o Entry Gate bar to highlight signaling surge
    bn_ab[0].set_hatch("//")

    for i, val in enumerate(nulls):
        ax2.text(
            x[i], val + nulls_ci[i] + 8.0, f"{val:.1f}",
            ha="center", va="bottom", fontsize=8.2,
            fontweight="bold" if i in (0, 1) else "normal",
        )

    ax2.annotate(
        "-62.8% Nulls\n(Option B Gate)",
        xy=(0.0, nulls[0] + nulls_ci[0] + 24),
        xytext=(0.02, 428),
        ha="center", va="center", fontsize=7.6, fontweight="bold", color="#1A4D7C",
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#EEF6FC", edgecolor=C_BLUE, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.0, connectionstyle="arc3,rad=0.24"),
        zorder=7,
    )

    ax2.set_xticks(x)
    ax2.set_xticklabels([lbl for _, lbl in variants])
    ax2.set_ylim(0, 485)
    ax2.set_ylabel("Total Null Frame Transmissions (per 50 Sessions)")
    ax2.set_title(r"(b) Null Frame Overhead & MIAD Final $\beta$ Synergy")
    ax2.grid(axis="y", linestyle="--", zorder=0)
    ax2.spines["top"].set_visible(False)

    # Secondary axis: standalone diamond markers (NO misleading categorical connecting line!)
    ax2_r = ax2.twinx()
    ax2_r.plot(
        x, betas, linestyle="None", marker="D", color="#222222", markerfacecolor="#FFD700",
        markersize=7.6, markeredgewidth=1.1, label=r"Final Safety Weight $\beta$", zorder=6,
    )

    beta_pos = [
        (0.05, betas[0] + 0.16, "bottom", rf"$\beta$={betas[0]:.2f}"),
        (1.00, betas[1] + 0.18, "bottom", rf"$\beta$={betas[1]:.2f} (collapsed)"),
        (2.00, betas[2] + 0.16, "bottom", rf"$\beta$={betas[2]:.2f}"),
        (3.00, betas[3] - 0.22, "top", rf"$\beta$={betas[3]:.2f} (fixed)"),
    ]
    for i, (bx, by, va, txt) in enumerate(beta_pos):
        ax2_r.text(
            bx, by, txt,
            ha="center", va=va, fontsize=7.6,
            color="#8C0000" if i == 1 else "#111111",
            bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="#CCCCCC" if i == 1 else "none", lw=0.5, alpha=0.92),
            zorder=8,
        )
    ax2_r.set_ylim(0, 3.5)
    ax2_r.set_ylabel(r"Converged MIAD Safety Weight $\beta$")
    ax2_r.spines["top"].set_visible(False)

    h1, l1 = ax2.get_legend_handles_labels()
    h2, l2 = ax2_r.get_legend_handles_labels()
    ax2.legend(h1 + h2, l1 + l2, loc="upper right", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.4)

    save_figure(fig, "fig3_ablation")


# ---------------------------------------------------------------------------
# Figure 4: High-Jitter Stress Test + 20-Seed Mean +/- 95% CI beta(t)
# ---------------------------------------------------------------------------
def plot_fig4_stress_and_beta() -> None:
    jitter_rows = load_csv("exp4_jitter_stress.csv")
    beta_rows = load_csv("exp4_beta_trajectory.csv")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.8))
    fig.subplots_adjust(wspace=0.25)

    # --- Panel (a): High-Jitter Stress Test (p95 solid, p99 dashed) ---
    cvs = ["0.15", "0.35", "0.60"]
    x_cv = np.array([0.15, 0.35, 0.60])
    models = [
        ("APSM_100ms", "A-PSM (100 ms)", C_GRAY, "s"),
        ("DART_PSM", "DART-PSM (Full)", C_BLUE, "o"),
        ("DART_no_TBTT", "DART w/o TBTT", C_TEAL, "^"),
        ("DART_no_MIAD", "DART w/o MIAD", C_VERMILION, "D"),
    ]

    for key, name, color, marker in models:
        p95 = [float(next(r for r in jitter_rows if r["param_val"] == c and r["policy"] == key)["p95_e2e_ms"]) for c in cvs]
        p95_ci = [float(next(r for r in jitter_rows if r["param_val"] == c and r["policy"] == key)["p95_e2e_ci95"]) for c in cvs]
        p99 = [float(next(r for r in jitter_rows if r["param_val"] == c and r["policy"] == key)["p99_e2e_ms"]) for c in cvs]
        p99_ci = [float(next(r for r in jitter_rows if r["param_val"] == c and r["policy"] == key)["p99_e2e_ci95"]) for c in cvs]

        lw = 2.0 if key == "DART_PSM" else 1.4
        ax1.errorbar(
            x_cv, p95, yerr=p95_ci, fmt=f"{marker}-", color=color, linewidth=lw,
            markersize=5.6, capsize=2.2, label=name, zorder=5 if key == "DART_PSM" else 4,
        )
        ax1.errorbar(
            x_cv, p99, yerr=p99_ci, fmt=f"{marker}--", color=color, linewidth=lw,
            markersize=5.6, markerfacecolor="white", markeredgewidth=1.3,
            capsize=2.2, zorder=5 if key == "DART_PSM" else 4,
        )

    ax1.text(0.135, 134.0, "p99 E2E Delay\n(dashed, open markers)", fontsize=7.6, fontweight="bold", color="#333333", va="bottom")
    ax1.text(0.135, 43.0, "p95 E2E Delay (solid, filled markers)", fontsize=7.6, fontweight="bold", color="#333333", va="bottom")

    ax1.annotate(
        "At CV = 0.60 (paired t-test):\nvs. w/o MIAD: -15.3 ms p95 (p<1e-9), -11.3 ms p99\nvs. w/o TBTT: -3.9 ms p99 (p=0.020)",
        xy=(0.60, 157.9),
        xytext=(0.33, 171.0),
        ha="center", va="center", fontsize=7.2, fontweight="bold", color="#1A4D7C",
        bbox=dict(boxstyle="round,pad=0.28", facecolor="#EEF6FC", edgecolor=C_BLUE, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.0),
        zorder=7,
    )

    ax1.set_xticks(x_cv)
    ax1.set_xticklabels(["0.15\n(Low)", "0.35\n(Moderate)", "0.60\n(High Jitter)"])
    ax1.set_xlim(0.11, 0.65)
    ax1.set_ylim(39, 194)
    ax1.set_xlabel("Server RTT Coefficient of Variation (CV)")
    ax1.set_ylabel("Tail End-to-End Delay (ms)")
    ax1.set_title("(a) Tail Latency Robustness Under High RTT Jitter", pad=32)
    ax1.grid(True, linestyle="--", zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(
        loc="upper center", bbox_to_anchor=(0.5, 1.125),
        ncol=2, frameon=False, fontsize=7.9, columnspacing=1.0,
    )

    # --- Panel (b): 20-Seed Mean +/- 95% CI MIAD beta(t) Trajectories ---
    regimes = [
        ("normal_mixed_bg8s", "Normal Mixed (BG 8s, CV=0.25): 1.93±0.38", C_BLUE, "-"),
        ("heavy_bg_push_2s", "Heavy BG Push (BG 2s, CV=0.25): 3.29±0.36", C_PURPLE, "-."),
        ("high_jitter_cv060", "High Jitter (BG 8s, CV=0.60): 3.86±0.07", C_VERMILION, "-"),
    ]

    for r_key, r_label, color, ls in regimes:
        sub = [r for r in beta_rows if r["regime"] == r_key]
        ts = np.array([float(r["time_s"]) for r in sub])
        b_mean = np.array([float(r["beta_mean"]) for r in sub])
        b_ci = np.array([float(r["beta_ci95"]) for r in sub])
        lo = np.clip(b_mean - b_ci, 0.25, 4.0)
        hi = np.clip(b_mean + b_ci, 0.25, 4.0)

        ax2.fill_between(ts, lo, hi, color=color, alpha=0.16, linewidth=0, zorder=2)
        ax2.plot(ts, b_mean, color=color, linestyle=ls, linewidth=2.0, label=r_label, zorder=4)

    ax2.axhline(4.0, color=C_GRAY, linestyle=":", linewidth=1.0, zorder=2)
    ax2.text(15, 4.06, r"Upper bound $\beta_{\max} = 4.0$", fontsize=7.6, color=C_GRAY)
    ax2.axhline(1.0, color=C_GRAY, linestyle=":", linewidth=0.8, alpha=0.75, zorder=2)
    ax2.text(15, 0.80, r"Initial $\beta_0 = 1.0$", fontsize=7.5, color=C_GRAY)

    # Clean double-headed contrast annotation between Normal (1.93) and High Jitter (3.86)
    ax2.annotate(
        "", xy=(785, 3.86), xytext=(785, 1.93),
        arrowprops=dict(arrowstyle="<->", color="#7A2E00", lw=1.2),
        zorder=6,
    )
    ax2.text(
        768, 2.86, "+100.5%\nadaptive\ncontrast",
        ha="right", va="center", fontsize=7.4, fontweight="bold", color="#7A2E00",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFF4EB", edgecolor=C_VERMILION, lw=0.8),
        zorder=7,
    )

    ax2.set_xlim(0, 815)
    ax2.set_ylim(0.55, 4.35)
    ax2.set_xlabel("Simulation Time (s)  [20-Seed Mean ± 95% CI Band]")
    ax2.set_ylabel(r"MIAD Safety Weight $\beta(t)$")
    ax2.set_title(r"(b) Online MIAD $\beta(t)$ Convergence (20-Seed Mean ± 95% CI)", pad=44)
    ax2.grid(True, linestyle="--", zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    # Legend placed cleanly ABOVE plot area (zero curve overlap!)
    ax2.legend(
        loc="upper center", bbox_to_anchor=(0.5, 1.175),
        ncol=1, frameon=False, fontsize=7.5, labelspacing=0.25,
    )

    save_figure(fig, "fig4_stress_and_beta")


# ---------------------------------------------------------------------------
# Figure 5: Conceptual 2-Row Protocol Timeline (Standard A-PSM vs. DART-PSM)
# ---------------------------------------------------------------------------
def plot_fig5_protocol_timeline() -> None:
    fig, (ax_top, ax_bot) = plt.subplots(2, 1, figsize=(11.4, 6.2), sharex=True)
    fig.subplots_adjust(hspace=0.44)

    tbtts = [20.0, 122.4, 224.8, 327.2, 429.6]

    def draw_rect(
        ax: plt.Axes,
        x0: float,
        w: float,
        y0: float,
        h: float,
        color: str,
        label: str = "",
        hatch: str | None = None,
        text_color: str = "white",
        fontsize: float = 7.4,
        bold: bool = True,
    ) -> None:
        rect = mpatches.Rectangle(
            (x0, y0), w, h,
            facecolor=color, edgecolor="#222222", linewidth=0.75,
            hatch=hatch, alpha=0.93, zorder=3,
        )
        ax.add_patch(rect)
        if label:
            ax.text(
                x0 + w / 2.0, y0 + h / 2.0, label,
                ha="center", va="center", fontsize=fontsize,
                fontweight="bold" if bold else "normal",
                color=text_color, zorder=4,
            )

    for ax in (ax_top, ax_bot):
        # Stop TBTT vertical dashed lines cleanly below TBTT labels so they never slice text!
        for idx, tb in enumerate(tbtts):
            ax.plot([tb, tb], [0.0, 1.07], color="#777777", linestyle="--", linewidth=0.85, zorder=1)
            ax.text(
                tb, 1.09, f"TBTT {idx + 1}",
                ha="center", va="bottom", fontsize=7.9, color="#333333", fontweight="bold",
                bbox=dict(boxstyle="round,pad=0.08", facecolor="white", edgecolor="none", alpha=0.85),
                zorder=5,
            )
        ax.axhline(0.18, color=C_TEAL, linewidth=1.6, alpha=0.40, zorder=1)
        ax.set_ylim(0.0, 1.42)
        ax.set_yticks([0.18, 0.58])
        ax.set_yticklabels(["Doze\n(Sleep)", "Awake\n(CAM/Rx/Tx)"], fontsize=8.4, fontweight="bold")
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)

        ax.text(90, 1.26, "Episode 1: Sporadic Single-Packet BG Push", ha="center", va="bottom", fontsize=8.4, fontweight="bold", color="#1A4D7C")
        ax.text(318, 1.26, "Episode 2: Interactive Web Request–Response Burst", ha="center", va="bottom", fontsize=8.4, fontweight="bold", color="#1A4D7C")

    # =========================================================================
    # Top Row: Standard A-PSM (Fixed Tail Time = 100 ms)
    # =========================================================================
    ax_top.set_title("(a) Standard A-PSM (Fixed 100 ms Tail Time)", loc="left", pad=12, fontsize=10.0)

    # Episode 1
    draw_rect(ax_top, 0.0, 18.0, 0.07, 0.22, C_TEAL, "Doze", fontsize=7.2)
    draw_rect(ax_top, 18.0, 9.0, 0.40, 0.34, C_PURPLE, "Bcn", fontsize=6.7)
    draw_rect(ax_top, 27.0, 13.0, 0.40, 0.34, C_SKY, "DL", text_color="#111111", fontsize=7.1)
    ax_top.annotate(
        "TIM=1 → Null(PM=0) + Push DL",
        xy=(30.0, 0.75), xytext=(72.0, 0.92),
        ha="center", va="center", fontsize=7.2, color="#222222",
        arrowprops=dict(arrowstyle="->", color="#444444", lw=0.85),
    )
    draw_rect(ax_top, 40.0, 100.0, 0.40, 0.34, C_VERMILION, "Fixed 100 ms Tail Time\n(Idle Listening Waste)", hatch="///", fontsize=7.7)
    draw_rect(ax_top, 140.0, 12.0, 0.40, 0.34, C_ORANGE, "N(1)", text_color="#111111", fontsize=6.7)
    ax_top.text(146.0, 0.79, "Null(PM=1)", ha="center", va="bottom", fontsize=7.0, color="#7A4F00", fontweight="bold")
    draw_rect(ax_top, 152.0, 46.0, 0.07, 0.22, C_TEAL, "Doze", fontsize=7.2)

    # Episode 2
    draw_rect(ax_top, 198.0, 16.0, 0.40, 0.34, C_BLUE, "UL", fontsize=7.2)
    ax_top.text(206.0, 0.79, "UL(PM=0)", ha="center", va="bottom", fontsize=7.0, color=C_BLUE, fontweight="bold")
    draw_rect(ax_top, 214.0, 36.0, 0.40, 0.34, "#F4B183", "Wait RTT\n(~35 ms)", text_color="#222222", fontsize=7.0)
    draw_rect(ax_top, 250.0, 24.0, 0.40, 0.34, C_PURPLE, "DL\nBurst", fontsize=6.9)
    draw_rect(ax_top, 274.0, 100.0, 0.40, 0.34, C_VERMILION, "Fixed 100 ms Tail Time\n(Idle Listening Waste)", hatch="///", fontsize=7.7)
    draw_rect(ax_top, 374.0, 12.0, 0.40, 0.34, C_ORANGE, "N(1)", text_color="#111111", fontsize=6.7)
    ax_top.text(380.0, 0.79, "Null(PM=1)", ha="center", va="bottom", fontsize=7.0, color="#7A4F00", fontweight="bold")
    draw_rect(ax_top, 386.0, 69.0, 0.07, 0.22, C_TEAL, "Doze", fontsize=7.2)

    # =========================================================================
    # Bottom Row: Proposed DART-PSM v1.2
    # =========================================================================
    ax_bot.set_title("(b) Proposed DART-PSM v1.2 (Option B Gate + 2-Step TBTT-Aligned Tail)", loc="left", pad=12, fontsize=10.0, color=C_BLUE)

    # Episode 1
    draw_rect(ax_bot, 0.0, 18.0, 0.07, 0.22, C_TEAL, "Doze", fontsize=7.2)
    draw_rect(ax_bot, 18.0, 16.0, 0.40, 0.34, C_BLUE, "Poll\nMD=0", fontsize=6.5)
    draw_rect(ax_bot, 34.0, 164.0, 0.07, 0.22, C_TEAL, "Doze Saved (~100 ms IL Eliminated; 0 Null Frames)", fontsize=7.5)
    draw_rect(ax_bot, 41.0, 11.0, 0.40, 0.26, C_SKY, "ACK", text_color="#111111", fontsize=6.4)
    ax_bot.annotate(
        "Option B: PS-Poll (MD=0) bypasses CAM;\n" + r"52 B ACK within $W_{\mathrm{ack}}$ keeps PM=1",
        xy=(46.5, 0.67),
        xytext=(112.0, 0.91),
        ha="center", va="center", fontsize=7.2, color="#005A40",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#EAF8F2", edgecolor=C_TEAL, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=1.0),
    )

    # Episode 2: clean staggered above/below annotations (no cramped boxes!)
    draw_rect(ax_bot, 198.0, 16.0, 0.40, 0.34, C_BLUE, "UL", fontsize=7.2)
    ax_bot.text(204.0, 0.78, "UL(PM=0)", ha="center", va="bottom", fontsize=7.0, color=C_BLUE, fontweight="bold")

    draw_rect(ax_bot, 214.0, 36.0, 0.40, 0.34, "#9CC3E5", "UL_WAIT", text_color="#111111", fontsize=6.8)
    ax_bot.text(232.0, 0.35, r"RTT+$\sigma$+m*", ha="center", va="top", fontsize=6.9, color="#1A4D7C")

    draw_rect(ax_bot, 250.0, 24.0, 0.40, 0.34, C_PURPLE, "DL\nBurst", fontsize=6.8)
    ax_bot.text(262.0, 0.78, "ACK ign.", ha="center", va="bottom", fontsize=6.7, color="#6B2C59")

    draw_rect(ax_bot, 274.0, 16.0, 0.40, 0.34, C_ORANGE, "Tail", text_color="#111111", fontsize=6.9)
    draw_rect(ax_bot, 290.0, 12.0, 0.40, 0.34, C_BLUE, "N(1)", fontsize=6.6)
    ax_bot.annotate(
        "Null(PM=1)", xy=(296.0, 0.39), xytext=(284.0, 0.25),
        ha="center", va="center", fontsize=6.8, color=C_BLUE, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=0.75),
    )

    draw_rect(ax_bot, 302.0, 153.0, 0.07, 0.22, C_TEAL, "Doze Saved (~84 ms IL Eliminated)", fontsize=7.5)

    # Placed cleanly between TBTT 4 and TBTT 5 (well below TBTT 4 label at y=1.09!)
    ax_bot.annotate(
        r"2-Step $T_{\mathrm{rem}}^{\mathrm{proj}}$ Dynamic Tail" + "\n" + r"(defer if $T_{\mathrm{rem}} \leq T_{\mathrm{be}}$)",
        xy=(282.0, 0.75),
        xytext=(368.0, 0.89),
        ha="center", va="center", fontsize=7.2, color="#1A4D7C",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#EEF6FC", edgecolor=C_BLUE, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.0),
        zorder=6,
    )
    ax_bot.annotate(
        r"MIAD $\beta$ update" + "\n(TIM=0: clean)",
        xy=(327.2, 0.30),
        xytext=(398.0, 0.54),
        ha="center", va="center", fontsize=7.2, color="#5A2A82",
        bbox=dict(boxstyle="round,pad=0.20", facecolor="#F8EEF9", edgecolor=C_PURPLE, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=C_PURPLE, lw=0.95),
        zorder=6,
    )

    ax_bot.set_xlim(0, 455)
    ax_bot.set_xlabel("Time (ms)  —  Beacon Interval (BI) = 102.4 ms")

    save_figure(fig, "fig5_protocol_timeline")


def main() -> None:
    plot_fig1_main_comparison()
    plot_fig2_pareto_kappa()
    plot_fig3_ablation()
    plot_fig4_stress_and_beta()
    plot_fig5_protocol_timeline()
    print(f"All 5 final figures generated successfully in: {FIGURES_DIR}")


if __name__ == "__main__":
    main()
