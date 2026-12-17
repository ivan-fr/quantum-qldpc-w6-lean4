#!/usr/bin/env python3
"""
Generate 3 publication-grade quantitative vector PDF figures (v1.1.0) for:
  "Pure-Kernel Lean 4 Certification and Exact-Distance Strict Weight-6
   CSS Quantum LDPC Codes"

Reads verified code parameters directly from data/manifest.json and data/*.json
plus the live December 17, 2026 unitaryfoundation/qldpc-challenge (ddfbca85fb8b)
CSS w<=6 Pareto frontier WITH accurate certs/*.json exact-distance status
(81/103 exact-certified, 22/103 upper-bound only).
"""

import json
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(REPO, "data")
OUT_DIR = os.path.join(REPO, "paper")

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman", "CMU Serif"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10.0,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "legend.fontsize": 7.8,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "grid.linewidth": 0.6,
})

# Live December 17, 2026 unitaryfoundation/qldpc-challenge (commit ddfbca85fb8b)
# CSS w<=6, d>=4, 36<=n<=216 Pareto frontier (103 distinct (n,k,d) triples):
# Tuples: (n, k, d, min_w, has_exact_cert_in_certs_dir) -> 81 exact, 22 upper-bound only.
PRIOR_PARETO_DEC2026 = [
    (36, 4, 6, 5, True), (36, 14, 4, 6, True), (37, 1, 7, 6, True), (40, 2, 8, 6, True),
    (40, 6, 5, 6, True), (42, 6, 6, 6, True), (44, 4, 7, 6, True), (45, 8, 5, 6, False),
    (48, 4, 8, 6, True), (48, 8, 6, 6, True), (50, 2, 9, 6, True), (50, 16, 4, 6, True),
    (53, 9, 5, 6, True), (54, 6, 7, 6, True), (54, 20, 4, 6, True), (56, 2, 10, 6, True),
    (56, 6, 8, 6, True), (59, 10, 5, 6, False), (60, 4, 9, 6, True), (60, 22, 4, 6, True),
    (62, 10, 6, 6, True), (66, 4, 10, 6, True), (68, 2, 11, 6, True), (69, 12, 5, 6, False),
    (70, 8, 7, 6, True), (72, 6, 9, 6, True), (72, 8, 8, 6, True), (72, 12, 6, 6, True),
    (76, 2, 12, 6, True), (80, 6, 10, 6, True), (80, 18, 5, 5, True), (84, 4, 11, 6, True),
    (88, 4, 12, 6, True), (88, 8, 9, 6, False), (90, 8, 10, 6, True), (90, 10, 7, 6, True),
    (92, 2, 13, 6, True), (96, 6, 11, 6, False), (96, 17, 6, 6, True), (96, 34, 4, 6, True),
    (98, 6, 12, 6, True), (100, 2, 14, 6, True), (100, 20, 7, 6, True), (112, 4, 13, 6, True),
    (112, 12, 8, 6, True), (114, 4, 14, 6, True), (116, 2, 15, 6, True), (119, 34, 5, 6, True),
    (119, 37, 4, 6, True), (120, 8, 12, 6, True), (120, 24, 8, 6, True), (122, 10, 11, 6, False),
    (124, 6, 13, 6, False), (124, 10, 12, 6, True), (124, 12, 9, 6, False), (126, 6, 14, 6, True),
    (126, 12, 10, 6, True), (128, 2, 16, 6, True), (142, 2, 17, 6, True), (143, 4, 15, 6, False),
    (143, 12, 11, 6, False), (144, 4, 16, 6, True), (144, 12, 12, 6, True), (150, 30, 8, 6, True),
    (150, 32, 6, 5, True), (152, 6, 15, 6, False), (154, 6, 16, 6, True), (156, 39, 4, 6, False),
    (158, 38, 5, 6, True), (160, 8, 14, 6, True), (160, 36, 6, 6, True), (160, 40, 4, 6, True),
    (166, 2, 18, 6, True), (166, 10, 13, 6, False), (167, 14, 10, 6, False), (167, 16, 9, 6, False),
    (168, 4, 18, 6, False), (168, 10, 14, 6, True), (168, 16, 10, 6, True), (176, 44, 4, 6, True),
    (178, 2, 19, 6, True), (179, 8, 15, 6, False), (179, 66, 4, 6, False), (180, 6, 17, 6, False),
    (180, 8, 16, 6, True), (180, 40, 5, 6, True), (182, 6, 18, 6, True), (184, 64, 5, 6, True),
    (185, 65, 5, 6, True), (186, 64, 6, 6, True), (191, 12, 13, 6, False), (191, 16, 11, 6, False),
    (191, 33, 7, 6, True), (192, 2, 20, 6, True), (192, 12, 14, 6, True), (192, 16, 12, 6, True),
    (192, 33, 8, 6, True), (196, 28, 10, 6, True), (202, 2, 21, 6, True), (204, 4, 20, 6, True),
    (209, 10, 15, 6, True), (210, 10, 16, 6, True), (216, 8, 18, 6, False),
]

# IBM Nature 2024 Bivariate Bicycle strict w=6 benchmarks (Bravyi et al., Nature 627, 2024)
IBM_BB_2024 = [
    (72, 12, 6, "IBM [[72,12,6]]"),
    (90, 8, 10, "IBM [[90,8,10]]"),
    (108, 8, 10, "IBM [[108,8,10]]"),
    (144, 12, 12, "IBM Gross [[144,12,12]]"),
]

# Exact verified timings (ms) and DFS proof-tree node counts (X + Z)
BENCHMARK_TIMINGS = {
    "01_pp_210_30_10":       {"nodes_orb": 103665 + 120147,     "c99_orb": 9.0,    "c99_nosym": 157.0,  "julia": 10.0,   "python": 341.0, "milp": None,   "lean_exact": False},
    "02_pp_154_22_9":        {"nodes_orb": 30723 + 34397,       "c99_orb": 4.0,    "c99_nosym": 40.0,   "julia": 2.0,    "python": 88.0,  "milp": None,   "lean_exact": False},
    "03_pp_182_26_9":        {"nodes_orb": 30268 + 34126,       "c99_orb": 3.0,    "c99_nosym": 43.0,   "julia": 3.0,    "python": 201.0, "milp": None,   "lean_exact": False},
    "04_pp_168_24_9":        {"nodes_orb": 30089 + 34222,       "c99_orb": 4.0,    "c99_nosym": 43.0,   "julia": 4.0,    "python": 130.0, "milp": None,   "lean_exact": False},
    "05_pp_180_31_8":        {"nodes_orb": 10024 + 8768,        "c99_orb": 0.5,    "c99_nosym": 12.0,   "julia": 1.0,    "python": 32.0,  "milp": None,   "lean_exact": True},
    "06_pp_204_35_8":        {"nodes_orb": 9564 + 8671,         "c99_orb": 0.5,    "c99_nosym": 13.0,   "julia": 1.0,    "python": 22.0,  "milp": None,   "lean_exact": True},
    "07_pp_216_37_8":        {"nodes_orb": 9583 + 8642,         "c99_orb": 0.5,    "c99_nosym": 17.0,   "julia": 0.8,    "python": 26.0,  "milp": None,   "lean_exact": True},
    "08_pp_112_16_8":        {"nodes_orb": 8960 + 9827,         "c99_orb": 0.5,    "c99_nosym": 9.0,    "julia": 1.0,    "python": 26.0,  "milp": 5559.0, "lean_exact": True},
    "09_pp_130_26_6":        {"nodes_orb": 949 + 688,           "c99_orb": 0.2,    "c99_nosym": 1.0,    "julia": 0.3,    "python": 1.4,   "milp": 680.0,  "lean_exact": True},
    "10_pp_110_22_6":        {"nodes_orb": 999 + 721,           "c99_orb": 0.2,    "c99_nosym": 0.9,    "julia": 0.3,    "python": 3.0,   "milp": 824.0,  "lean_exact": True},
    "11_pp_140_28_6":        {"nodes_orb": 993 + 687,           "c99_orb": 0.2,    "c99_nosym": 2.0,    "julia": 0.3,    "python": 10.0,  "milp": 871.0,  "lean_exact": True},
    "12_pp_80_16_6":         {"nodes_orb": 1048 + 757,          "c99_orb": 0.2,    "c99_nosym": 0.8,    "julia": 0.3,    "python": 1.2,   "milp": 658.0,  "lean_exact": True},
    "13_pp_84_12_7":         {"nodes_orb": 2744 + 2893,         "c99_orb": 0.3,    "c99_nosym": 2.0,    "julia": 0.4,    "python": 5.0,   "milp": 2547.0, "lean_exact": True},
    "14_pp_98_14_7":         {"nodes_orb": 2667 + 2859,         "c99_orb": 0.3,    "c99_nosym": 2.0,    "julia": 0.4,    "python": 12.0,  "milp": 1923.0, "lean_exact": True},
    "15_pp_70_14_5":         {"nodes_orb": 315 + 240,           "c99_orb": 0.15,   "c99_nosym": 0.4,    "julia": 0.2,    "python": 1.0,   "milp": 218.0,  "lean_exact": True},
    "16_bga_90_24_4":        {"nodes_orb": 9 + 9,               "c99_orb": 0.1,    "c99_nosym": 0.2,    "julia": 0.15,   "python": 0.3,   "milp": 8.0,    "lean_exact": True},
    "17_bga_150_40_4":       {"nodes_orb": 9 + 9,               "c99_orb": 0.1,    "c99_nosym": 0.2,    "julia": 0.15,   "python": 0.3,   "milp": 9.0,    "lean_exact": True},
    "18_pp_196_28_10":       {"nodes_orb": 104910 + 121598,     "c99_orb": 12.0,   "c99_nosym": 150.0,  "julia": 10.0,   "python": 470.0, "milp": None,   "lean_exact": False},
    "19_lp22_192_12_14":     {"nodes_orb": 4404220 + 5516224,   "c99_orb": 689.0,  "c99_nosym": None,   "julia": 428.0,  "python": None,  "milp": None,   "lean_exact": False},
    "20_bga_210_10_16":      {"nodes_orb": 25139825 + 24680816, "c99_orb": 3286.0, "c99_nosym": None,   "julia": 4116.0, "python": None,  "milp": None,   "lean_exact": False},
    "21_lp22_192_16_12":     {"nodes_orb": 183480 + 172527,     "c99_orb": 21.0,   "c99_nosym": 405.0,  "julia": 88.0,   "python": None,  "milp": None,   "lean_exact": False},
    "22_lp22_168_10_14":     {"nodes_orb": 20021625 + 21589393, "c99_orb": 3002.0, "c99_nosym": 3673.0, "julia": 3372.0, "python": None,  "milp": None,   "lean_exact": False},
    "23_lp22_124_10_12":     {"nodes_orb": 214401 + 198410,     "c99_orb": 27.0,   "c99_nosym": 350.0,  "julia": 24.0,   "python": None,  "milp": None,   "lean_exact": False},
    "24_bga_180_8_16":       {"nodes_orb": 25515048 + 25602487, "c99_orb": 3676.0, "c99_nosym": None,   "julia": 6517.0, "python": None,  "milp": None,   "lean_exact": False},
    "25_bb_gross_144_12_12": {"nodes_orb": 205398 + 207546,     "c99_orb": 32.0,   "c99_nosym": 418.0,  "julia": 20.0,   "python": None,  "milp": None,   "lean_exact": False},
}


def load_records():
    with open(os.path.join(DATA_DIR, "manifest.json")) as f:
        man = json.load(f)
    recs = []
    for entry in man["codes"]:
        with open(os.path.join(DATA_DIR, entry["json_file"])) as f:
            recs.append(json.load(f))
    return recs


def make_fig1_pareto(recs):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 5.25), gridspec_kw={"width_ratios": [1.24, 1.0]})

    prior_ub = [p for p in PRIOR_PARETO_DEC2026 if not p[4]]
    prior_ex = [p for p in PRIOR_PARETO_DEC2026 if p[4]]

    ax1.scatter(
        [p[0] for p in prior_ub], [p[1] * p[2]**2 / p[0] for p in prior_ub],
        c="#B0BAC5", s=24, alpha=0.72, marker="o", edgecolors="#636E7B", linewidths=0.45,
        label=f"Dec 2026 frontier: upper bound only ({len(prior_ub)})", zorder=2,
    )
    ax1.scatter(
        [p[0] for p in prior_ex], [p[1] * p[2]**2 / p[0] for p in prior_ex],
        c="#56B4E9", s=30, alpha=0.82, marker="s", edgecolors="#1F5F8B", linewidths=0.55,
        label=f"Dec 2026 frontier: prior certs/ exact ({len(prior_ex)})", zorder=3,
    )

    env_pts = sorted([(p[0], p[1] * p[2]**2 / p[0]) for p in PRIOR_PARETO_DEC2026], key=lambda x: (x[0], -x[1]))
    env_x, env_y = [], []
    best_y = -1.0
    for nx, ny in env_pts:
        if ny > best_y + 1e-6:
            env_x.append(nx)
            env_y.append(ny)
            best_y = ny
    ax1.step(env_x + [218], env_y + [env_y[-1]], where="post", color="#8B96A3", lw=1.05, ls=":", alpha=0.85, zorder=1)

    ax1.scatter(
        [p[0] for p in IBM_BB_2024], [p[1] * p[2]**2 / p[0] for p in IBM_BB_2024],
        c="#003E74", s=68, marker="D", edgecolors="white", linewidths=0.7,
        label="IBM Nature 2024 BB codes (w = 6)", zorder=5,
    )

    frontier_recs = [r for r in recs if r["category"] == "connected_frontier_code"]
    decomp_recs = [r for r in recs if r["category"] == "decomposable_benchmark"]
    landmarks = [r for r in recs if r["category"] == "landmark_recertified"]

    ax1.scatter(
        [r["n"] for r in decomp_recs], [r["k"] * r["d"]**2 / r["n"] for r in decomp_recs],
        facecolors="none", edgecolors="#555E68", s=62, marker="d", linewidths=1.2,
        label="Decomposable Lean 4 benchmarks (2, non-Pareto)", zorder=5,
    )
    ax1.scatter(
        [r["n"] for r in landmarks], [r["k"] * r["d"]**2 / r["n"] for r in landmarks],
        c="#009E73", s=74, marker="^", edgecolors="#004D38", linewidths=0.7,
        label="Re-certified landmarks & novel LP2x2 (7)", zorder=6,
    )
    ax1.scatter(
        [r["n"] for r in frontier_recs], [r["k"] * r["d"]**2 / r["n"] for r in frontier_recs],
        c="#D55E00", s=120, marker="*", edgecolors="#6E2C00", linewidths=0.6,
        label="Connected direct-sum non-dom. frontier (15)", zorder=7,
    )

    callouts_a = [
        (210, 14.2857, "[[210,30,10]] (kd²/n=14.29)", (219, 15.52), "right", "#B84700", True),
        (196, 14.2857, "[[196,28,10]]", (166, 15.10), "right", "#007A59", False),
        (192, 12.2500, "[[192,12,14]] (girth 8!)", (183, 13.78), "right", "#007A59", True),
        (144, 12.0000, "IBM Gross\n[[144,12,12]]", (134, 12.70), "right", "#003E74", False),
        (154, 11.5714, "[[154,22,9]]", (145, 10.35), "right", "#B84700", True),
        (182, 11.5714, "[[168,24,9]], [[182,26,9]]", (184, 9.55), "center", "#B84700", True),
        (216, 10.9630, "[[216,37,8]]", (221, 8.65), "right", "#B84700", True),
        (112, 9.1429,  "[[112,16,8]]", (102, 10.45), "right", "#B84700", True),
        (84,  7.0000,  "[[84,12,7]]", (68, 8.35), "right", "#B84700", True),
        (80,  7.2000,  "[[80,16,6]]", (62, 7.10), "right", "#B84700", True),
        (130, 7.2000,  "[[110..140, n/5, 6]]", (134, 5.75), "center", "#B84700", True),
        (70,  5.0000,  "[[70,14,5]]", (57, 4.90), "right", "#B84700", True),
        (150, 4.2667,  "[[90,24,4]], [[150,40,4]] (bench.)", (152, 3.05), "center", "#555E68", False),
    ]
    for x, y, txt, (tx, ty), ha, col, bold in callouts_a:
        ax1.annotate(
            txt, xy=(x, y), xytext=(tx, ty), ha=ha, va="center",
            fontsize=7.3, fontweight="bold" if bold else "normal", color=col,
            arrowprops=dict(arrowstyle="-", color=col, lw=0.65, alpha=0.75, shrinkA=1, shrinkB=3),
            zorder=8,
        )

    ax1.set_xlim(30, 226)
    ax1.set_ylim(2.2, 16.5)
    ax1.set_xlabel("Physical qubits $n$")
    ax1.set_ylabel("Encoding efficiency $k d^2 / n$")
    ax1.set_title("(a) Live Dec 2026 Strict $w \\leq 6$ CSS Frontier ($n \\leq 216$)", pad=8, fontweight="bold")
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.93, edgecolor="#CBD2D9", fontsize=7.1)

    # Panel (b)
    ax2.scatter(
        [p[1] for p in prior_ub], [p[2] for p in prior_ub],
        c="#B0BAC5", s=22, alpha=0.65, marker="o", edgecolors="#636E7B", linewidths=0.4, zorder=2,
    )
    ax2.scatter(
        [p[1] for p in prior_ex], [p[2] for p in prior_ex],
        c="#56B4E9", s=28, alpha=0.80, marker="s", edgecolors="#1F5F8B", linewidths=0.5, zorder=3,
    )
    ax2.scatter(
        [p[1] for p in IBM_BB_2024], [p[2] for p in IBM_BB_2024],
        c="#003E74", s=64, marker="D", edgecolors="white", linewidths=0.7, zorder=5,
    )
    ax2.scatter(
        [r["k"] for r in decomp_recs], [r["d"] for r in decomp_recs],
        facecolors="none", edgecolors="#555E68", s=58, marker="d", linewidths=1.15, zorder=5,
    )
    ax2.scatter(
        [r["k"] for r in landmarks], [r["d"] for r in landmarks],
        c="#009E73", s=70, marker="^", edgecolors="#004D38", linewidths=0.7, zorder=6,
    )
    ax2.scatter(
        [r["k"] for r in frontier_recs], [r["d"] for r in frontier_recs],
        c="#D55E00", s=116, marker="*", edgecolors="#6E2C00", linewidths=0.6, zorder=7,
    )

    callouts_b = [
        (30, 10, "[[210,30,10]]", (34, 11.4), "left", "#B84700", True),
        (26, 9,  "k=22,24,26 (d=9)", (31, 9.6), "left", "#B84700", True),
        (37, 8,  "[[216,37,8]]", (40, 8.2), "left", "#B84700", True),
        (16, 8,  "[[112,16,8]]", (18.5, 7.1), "left", "#B84700", True),
        (10, 16, "[[210,10,16]]", (15.5, 16.5), "left", "#007A59", False),
        (12, 14, "[[192,12,14]] (g=8)", (17.5, 14.4), "left", "#007A59", True),
        (16, 12, "[[192,16,12]]", (21.5, 12.7), "left", "#007A59", False),
        (12, 12, "IBM Gross", (2.0, 11.5), "left", "#003E74", False),
    ]
    for x, y, txt, (tx, ty), ha, col, bold in callouts_b:
        ax2.annotate(
            txt, xy=(x, y), xytext=(tx, ty), ha=ha, va="center",
            fontsize=7.4, fontweight="bold" if bold else "normal", color=col,
            arrowprops=dict(arrowstyle="-", color=col, lw=0.65, alpha=0.75, shrinkA=1, shrinkB=3),
            zorder=8,
        )

    ax2.set_xlim(0, 56)
    ax2.set_ylim(3.0, 19.2)
    ax2.set_xlabel("Logical qubits $k$")
    ax2.set_ylabel("Minimum distance $d$")
    ax2.set_title("(b) Logical Capacity $k$ vs. Minimum Distance $d$ ($n \\leq 216$)", pad=8, fontweight="bold")

    fig.tight_layout(w_pad=2.2)
    out_path = os.path.join(OUT_DIR, "fig_qldpc_w6_pareto.pdf")
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out_path)


def make_fig2_scaling(recs):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.95))

    lean_recs = [r for r in recs if BENCHMARK_TIMINGS[r["id"]]["lean_exact"]]
    ext_recs  = [r for r in recs if not BENCHMARK_TIMINGS[r["id"]]["lean_exact"]]

    ax1.axhspan(1e1, 2.5e4, color="#E8F5E9", alpha=0.55, zorder=0)
    ax1.axhline(2.5e4, color="#2E7D32", ls="--", lw=0.9, alpha=0.8, zorder=1)
    ax1.text(16.1, 1.55e4, "Pure-kernel Lean 4.37.0\ndefault 200k-heartbeat zone",
             ha="right", va="top", fontsize=7.5, color="#1B5E20", fontweight="bold")

    def jitter_d(r):
        same = [x["id"] for x in recs if x["d"] == r["d"]]
        pos = same.index(r["id"])
        return r["d"] + (pos - (len(same) - 1) / 2.0) * 0.14

    ax1.scatter(
        [jitter_d(r) for r in lean_recs],
        [BENCHMARK_TIMINGS[r["id"]]["nodes_orb"] for r in lean_recs],
        c="#D55E00", s=86, marker="*", edgecolors="#6E2C00", linewidths=0.55,
        label="Exact-proved in Lean 4 kernel + C99 + Julia (13: 11 conn.+2 bench.)", zorder=5,
    )
    ax1.scatter(
        [jitter_d(r) for r in ext_recs],
        [BENCHMARK_TIMINGS[r["id"]]["nodes_orb"] for r in ext_recs],
        c="#0072B2", s=56, marker="o", edgecolors="#003E63", linewidths=0.65,
        label="Exact-proved in C99 + Julia (Lean struct/dim/girth/wit, 12)", zorder=5,
    )

    ds = np.array([r["d"] for r in recs], dtype=float)
    ys = np.array([math.log10(BENCHMARK_TIMINGS[r["id"]]["nodes_orb"]) for r in recs])
    coef = np.polyfit(ds, ys, 1)
    d_grid = np.linspace(3.8, 16.2, 50)
    ax1.plot(d_grid, 10**(coef[0] * d_grid + coef[1]), color="#555555", ls=":", lw=1.1,
             label=f"Empirical trend ($\\propto 10^{{{coef[0]:.2f} d}}$)", zorder=2)

    rec_by_id = {r["id"]: r for r in recs}
    ann_a = [
        ("16_bga_90_24_4",       "[[90,24,4]] / [[150,40,4]]\n(bench., 18 nodes)", (5.0, 24), "left"),
        ("08_pp_112_16_8",       "[[112,16,8]]\n(18.8k)", (6.2, 7.5e4), "center"),
        ("01_pp_210_30_10",      "[[210,30,10]]\n(224k)", (10.1, 1.4e6), "center"),
        ("25_bb_gross_144_12_12","IBM Gross [[144,12,12]]\n(413k)", (12.4, 1.3e5), "left"),
        ("22_lp22_168_10_14",    "[[168,10,14]]\n(168 orbs, 41.6M)", (12.8, 3.6e6), "right"),
        ("20_bga_210_10_16",     "[[210,10,16]]\n(49.8M)", (15.7, 4.5e6), "center"),
    ]
    for rid, txt, (tx, ty), ha in ann_a:
        r = rec_by_id[rid]
        ax1.annotate(
            txt, xy=(jitter_d(r), BENCHMARK_TIMINGS[rid]["nodes_orb"]),
            xytext=(tx, ty), ha=ha, va="center", fontsize=7.3, color="#222222",
            arrowprops=dict(arrowstyle="-", color="#555555", lw=0.6, shrinkA=1, shrinkB=3),
            zorder=7,
        )

    ax1.set_yscale("log")
    ax1.set_xlim(3.3, 16.7)
    ax1.set_ylim(10, 1.4e8)
    ax1.set_xticks(range(4, 17, 2))
    ax1.set_xlabel("Certified minimum distance $d$")
    ax1.set_ylabel("Total Connected-DFS proof nodes ($X + Z$)")
    ax1.set_title("(a) Connected-Codeword Proof-Tree Size vs. Distance $d$", pad=8, fontweight="bold")
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#CBD2D9", fontsize=7.2)

    ordered = sorted(recs, key=lambda r: (r["d"], r["n"], r["k"]))
    xs = np.arange(len(ordered))

    c99_orb = [BENCHMARK_TIMINGS[r["id"]]["c99_orb"] for r in ordered]
    c99_ns_x, c99_ns_y = [], []
    jul_y = [BENCHMARK_TIMINGS[r["id"]]["julia"] for r in ordered]
    py_x, py_y = [], []
    milp_x, milp_y = [], []
    for i, r in enumerate(ordered):
        t = BENCHMARK_TIMINGS[r["id"]]
        if t["c99_nosym"] is not None:
            c99_ns_x.append(i); c99_ns_y.append(t["c99_nosym"])
        if t["python"] is not None:
            py_x.append(i); py_y.append(t["python"])
        if t["milp"] is not None:
            milp_x.append(i); milp_y.append(t["milp"])

    ax2.plot(xs, c99_orb, "-o", color="#009E73", ms=4.5, lw=1.35, label="C99 exact (verified orbits, 25/25)", zorder=5)
    ax2.plot(c99_ns_x, c99_ns_y, "--s", color="#0072B2", ms=4.0, lw=1.1, label="C99 exact (zero-symmetry, 22/25)", zorder=4)
    ax2.plot(xs, jul_y, ":^", color="#CC79A7", ms=4.2, lw=1.1, label="Julia direct-Lean exact (25/25)", zorder=3)
    ax2.plot(py_x, py_y, "-.v", color="#E69F00", ms=4.0, lw=1.0, label="Python stdlib exact (18/25)", zorder=3)
    ax2.scatter(milp_x, milp_y, c="#D55E00", s=54, marker="X", edgecolors="#6E2C00", linewidths=0.5,
                label="HiGHS binary MILP baseline (10 codes)", zorder=6)

    idx_112 = [r["id"] for r in ordered].index("08_pp_112_16_8")
    ax2.annotate(
        "~$10^4\\times$ faster\nthan MILP\n([[112,16,8]])",
        xy=(idx_112, 5559.0), xytext=(idx_112 - 4.0, 2900.0),
        ha="center", va="center", fontsize=7.3, fontweight="bold", color="#B84700",
        arrowprops=dict(arrowstyle="->", color="#B84700", lw=0.8),
        zorder=7,
    )

    ax2.set_yscale("log")
    ax2.set_xlim(-0.7, len(ordered) - 0.3)
    ax2.set_ylim(0.06, 2.0e4)
    tick_idx = [0, 3, 7, 10, 14, 18, 21, 24]
    ax2.set_xticks(tick_idx)
    ax2.set_xticklabels([f"[[{ordered[i]['n']},{ordered[i]['k']},{ordered[i]['d']}]]" for i in tick_idx],
                        rotation=28, ha="right", fontsize=7.6)
    ax2.set_ylabel("Exact certification wall time (ms)")
    ax2.set_xlabel("Certified $w = 6$ codes (ordered by increasing distance $d$)")
    ax2.set_title("(b) Decoupled Exact Verifier & MILP Runtime Scaling", pad=8, fontweight="bold")
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#CBD2D9", fontsize=7.5)

    fig.tight_layout(w_pad=2.2)
    out_path = os.path.join(OUT_DIR, "fig_connected_prover_scaling.pdf")
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out_path)


def make_fig3_structure(recs):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 5.05), gridspec_kw={"width_ratios": [1.1, 1.05]})

    fam_styles = {
        "PairPart": ("#D55E00", "Pair-Partition lifts ($\\mathbb{Z}_P$)"),
        "2BGA":     ("#0072B2", "Two-Block Group Algebra (2BGA)"),
        "LP_2x2":   ("#009E73", "Lifted Product $\\mathrm{LP}_{2\\times 2}$"),
        "IBM_BB":   ("#003E74", "IBM Gross benchmark (BB)"),
    }

    d_rel = np.linspace(0.022, 0.105, 120)
    for kd2n, n_ref in [(7.2, 130), (12.0, 144), (14.29, 210)]:
        r_curve = (kd2n / n_ref) / (d_rel**2)
        mask = (r_curve >= 0.03) & (r_curve <= 0.30)
        ax1.plot(d_rel[mask], r_curve[mask], ls=":", lw=0.85, color="#9AA5B1", alpha=0.8, zorder=1)

    for r in recs:
        fam_key = "IBM_BB" if r["id"] == "25_bb_gross_144_12_12" else r["family"]
        col, _ = fam_styles[fam_key]
        g_min = min(r["girth_X"], r["girth_Z"])
        if g_min >= 8:
            mk = "*"; sz = 165; col = "#6A1B9A"
        elif fam_key == "IBM_BB":
            mk = "D"; sz = 78
        elif g_min >= 6:
            mk = "o"; sz = 72
        else:
            mk = "X"; sz = 84
        ax1.scatter(
            r["d"] / r["n"], r["k"] / r["n"],
            c=col, s=sz, marker=mk, edgecolors="#1A1A1A", linewidths=0.65, alpha=0.94, zorder=6 if g_min >= 8 else 5,
        )

    handles = [
        plt.Line2D([0], [0], marker="*", color="w", markerfacecolor="#6A1B9A", markeredgecolor="#1A1A1A", markersize=10.5, label="$\\mathrm{LP}_{2\\times 2}$ exact girth 8 ([[192,12,14]], Lean)"),
        plt.Line2D([0], [0], marker="o", color="w", markerfacecolor="#D55E00", markeredgecolor="#1A1A1A", markersize=7, label="Pair-Partition $\\mathbb{Z}_P$ (girth 6)"),
        plt.Line2D([0], [0], marker="o", color="w", markerfacecolor="#0072B2", markeredgecolor="#1A1A1A", markersize=7, label="2BGA (girth 6)"),
        plt.Line2D([0], [0], marker="o", color="w", markerfacecolor="#009E73", markeredgecolor="#1A1A1A", markersize=7, label="$\\mathrm{LP}_{2\\times 2}$ (girth 6)"),
        plt.Line2D([0], [0], marker="D", color="w", markerfacecolor="#003E74", markeredgecolor="#1A1A1A", markersize=6.8, label="IBM Gross BB (girth 6)"),
        plt.Line2D([0], [0], marker="X", color="w", markerfacecolor="#666666", markeredgecolor="#1A1A1A", markersize=7.5, label="Girth 4 ($c_4 > 0$, 3 codes)"),
    ]

    rec_by_id = {r["id"]: r for r in recs}
    ann_s = [
        ("16_bga_90_24_4",        "[[90,24,4]] (3x bench.)", (0.049, 0.282), "left", "#444444", False),
        ("17_bga_150_40_4",       "[[150,40,4]] (5x)", (0.036, 0.252), "left", "#444444", False),
        ("12_pp_80_16_6",         "[[80,16,6]]", (0.081, 0.214), "left", "#222222", False),
        ("09_pp_130_26_6",        "R=1/5 girth-6\n[[110..140]]", (0.045, 0.218), "center", "#222222", False),
        ("05_pp_180_31_8",        "[[180..216, d=8]]", (0.042, 0.157), "center", "#222222", False),
        ("01_pp_210_30_10",       "[[210,30,10]]", (0.053, 0.125), "left", "#B84700", True),
        ("08_pp_112_16_8",        "[[112,16,8]]", (0.077, 0.158), "left", "#222222", False),
        ("13_pp_84_12_7",         "[[84,12,7]]", (0.088, 0.136), "left", "#222222", False),
        ("25_bb_gross_144_12_12", "IBM Gross", (0.085, 0.098), "left", "#003E74", False),
        ("19_lp22_192_12_14",     "[[192,12,14]]\n(girth 8!)", (0.060, 0.082), "right", "#6A1B9A", True),
        ("23_lp22_124_10_12",     "[[124,10,12]]", (0.097, 0.068), "right", "#222222", False),
        ("24_bga_180_8_16",       "[[180,8,16]]", (0.086, 0.036), "center", "#222222", False),
    ]
    for rid, txt, (tx, ty), ha, col, bold in ann_s:
        r = rec_by_id[rid]
        ax1.annotate(
            txt, xy=(r["d"] / r["n"], r["k"] / r["n"]), xytext=(tx, ty),
            ha=ha, va="center", fontsize=7.2, color=col, fontweight="bold" if bold else "normal",
            arrowprops=dict(arrowstyle="-", color=col, lw=0.6, shrinkA=1, shrinkB=3),
            zorder=7,
        )

    ax1.set_xlim(0.022, 0.106)
    ax1.set_ylim(0.025, 0.295)
    ax1.set_xlabel("Relative distance $\\delta = d / n$")
    ax1.set_ylabel("Encoding rate $R = k / n$")
    ax1.set_title("(a) Rate $R$ vs. Relative Distance $\\delta$ & Exact BFS Girth", pad=8, fontweight="bold")
    ax1.legend(handles=handles, loc="upper right", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#CBD2D9", fontsize=6.9)

    ordered = sorted(recs, key=lambda r: (r["family"], r["n"]))
    ratios, colors, labels, g_tags, g_cols, g_bolds = [], [], [], [], [], []
    for r in ordered:
        n = r["n"]
        m_tot = len(r["H_X"]) + len(r["H_Z"])
        V = n + m_tot
        E = 6 * m_tot
        E_bip = 2 * (2 * V - 4)
        ratios.append(E / E_bip)
        fam_key = "IBM_BB" if r["id"] == "25_bb_gross_144_12_12" else r["family"]
        g_min = min(r["girth_X"], r["girth_Z"])
        if g_min >= 8:
            colors.append("#6A1B9A")
            g_tags.append("g=8 (Lean)")
            g_cols.append("#6A1B9A")
            g_bolds.append(True)
        elif r["c4_X"] + r["c4_Z"] == 0:
            colors.append(fam_styles[fam_key][0])
            tag = "g=6" if r["num_components"] == 1 else f"g=6 ({r['num_components']}x)"
            g_tags.append(tag)
            g_cols.append("#1B5E20" if r["num_components"] == 1 else "#555E68")
            g_bolds.append(False)
        else:
            colors.append(fam_styles[fam_key][0])
            g_tags.append(f"c4={r['c4_X'] + r['c4_Z']}")
            g_cols.append("#B84700")
            g_bolds.append(True)
        labels.append(f"[[{n},{r['k']},{r['d']}]]")

    y_pos = np.arange(len(ordered))
    ax2.barh(y_pos, ratios, color=colors, alpha=0.86, edgecolor="#222222", linewidth=0.45, height=0.74, zorder=4)
    ax2.axvline(1.0, color="#B00020", ls="--", lw=1.4, zorder=5)
    ax2.text(0.985, 24.1, "Euler biplanarity\nthreshold ($=1.0$)", color="#B00020",
             ha="right", va="top", fontsize=7.4, fontweight="bold")
    ax2.axvspan(1.0, 1.11, color="#FFEBEE", alpha=0.65, zorder=1)
    ax2.text(1.055, 12.0, "$w=8$ codes\n($>1.0$, non-biplanar)", color="#8B0000",
             ha="center", va="center", rotation=90, fontsize=7.4)

    for i, (rat, tag, col, bld) in enumerate(zip(ratios, g_tags, g_cols, g_bolds)):
        ax2.text(rat + 0.012, i, tag, va="center", ha="left", fontsize=6.4,
                 color=col, fontweight="bold" if bld else "normal")

    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=7.0)
    ax2.set_xlim(0.0, 1.11)
    ax2.set_ylim(-0.7, len(ordered) - 0.1)
    ax2.set_xlabel("Euler biplanarity edge ratio $|E| / [2(2|V| - 4)]$")
    ax2.set_title("(b) Tanner Biplanarity Slack ([0.672, 0.75843]) & Exact Girth", pad=8, fontweight="bold")

    fig.tight_layout(w_pad=2.2)
    out_path = os.path.join(OUT_DIR, "fig_tanner_girth_efficiency.pdf")
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out_path)


def main():
    recs = load_records()
    assert len(recs) == 25, f"Expected 25 records, got {len(recs)}"
    make_fig1_pareto(recs)
    make_fig2_scaling(recs)
    make_fig3_structure(recs)


if __name__ == "__main__":
    main()
