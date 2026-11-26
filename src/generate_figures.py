"""
Generate 3 publication-grade 300-DPI figures for Paper 97:
  fig1_phase_boundary_r9_jump.png
  fig2_second_regime_bifurcation.png
  fig3_blaschke_dual_sharpening.png
Author: Lluis Eriksson (CC-BY-4.0)
"""

from __future__ import annotations

import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT_DIR = Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.28,
})


def solve_dcrit(r: int) -> float:
    if r == 0:
        return 0.0
    if r == 1:
        return 1.0
    # Bisection on f(x) = (x+1)^{r+1} - (x-1)^{r+1} - 2 x^{r+1} = 0 for x = d+1 > r+1
    lo, hi = float(r + 1), 1.3 * (r + 1) + 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        val = (mid + 1.0) ** (r + 1) - (mid - 1.0) ** (r + 1) - 2.0 * (mid ** (r + 1))
        if val > 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi) - 1.0


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    rs = np.arange(1, 15)
    dcrits = np.array([solve_dcrit(int(r)) for r in rs])
    slope = 1.0 / math.asinh(1.0)
    asymp = (rs + 1.0) * slope - 1.0 - 1.0 / (2.0 * math.sqrt(2.0))

    # Panel (a): Phase diagram (r, d) showing consecutive regime, d_crit(r), and the line d = r+1!
    ax1.fill_between(rs, dcrits, 18.0, color="#d4efdf", alpha=0.55,
                     label=r"Consecutive regime $\gamma_r(d) = \frac{2}{(d+2)^{r+1}+d^{r+1}}$")
    ax1.fill_between(rs, 1.0, dcrits, color="#fadbd8", alpha=0.45,
                     label=r"Bifurcated regime ($\{1,\dots,r+1\}$ infeasible)")
    ax1.plot(rs, dcrits, "o-", color="#1f618d", lw=2.2, ms=5.0, label=r"Exact boundary $d_{\mathrm{crit}}(r)$")
    ax1.plot(rs, rs + 1, "s--", color="#c0392b", lw=1.6, ms=4.5, label=r"Integer line $d = r + 1$")
    ax1.plot(rs, asymp, ":", color="#145a32", lw=1.8, label=r"Asymptote $\frac{r+1}{\mathrm{arsinh}(1)} - 1 - \frac{1}{2\sqrt{2}}$")
    ax1.scatter([9], [10], color="#7b241c", s=90, marker="*", zorder=6)
    ax1.annotate(r"First jump at $r=9, d=10$" + "\n" + r"$d_{\mathrm{crit}}(9) \approx 10.0076 > 10$",
                 xy=(9, 10), xytext=(4.2, 13.8),
                 arrowprops=dict(arrowstyle="->", color="#7b241c", lw=1.2),
                 fontsize=8.1, color="#7b241c", fontweight="bold")
    ax1.set_xlabel(r"Polynomial degree $r$")
    ax1.set_ylabel(r"Local qudit dimension $d$")
    ax1.set_title(r"(a) Exact Consecutive-Node Phase Diagram")
    ax1.set_xlim(1, 14)
    ax1.set_ylim(1, 17.5)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.93)

    # Panel (b): Excess d_crit(r) - (r+1) vs r, highlighting exact sign flip between r=8 and r=9!
    diff = dcrits - (rs + 1)
    colors = ["#1e8449" if v <= 0 else "#c0392b" for v in diff]
    ax2.bar(rs, diff, color=colors, alpha=0.82, edgecolor="#2c3e50", lw=0.7)
    ax2.axhline(0.0, color="black", lw=1.2)
    ax2.annotate(r"$r=8$: $-0.125$ ($d=9$ OK)", xy=(8, diff[7]), xytext=(8.5, -0.62),
                 arrowprops=dict(arrowstyle="->", color="#1e8449", lw=1.2),
                 fontsize=8.0, color="#145a32", fontweight="bold")
    ax2.annotate(r"$r=9$: $+0.0076$ ($d=10$ FAILS!)", xy=(9, diff[8]), xytext=(5.2, 0.38),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.1),
                 fontsize=8.0, color="#7b241c", fontweight="bold")
    ax2.set_xlabel(r"Polynomial degree $r$")
    ax2.set_ylabel(r"Boundary margin $d_{\mathrm{crit}}(r) - (r+1)$")
    ax2.set_title(r"(b) Sign Flip of $d_{\mathrm{crit}}(r) - (r+1)$ at $r = 9$")
    ax2.set_xticks(rs)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig1_phase_boundary_r9_jump.png", dpi=300)
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    # Panel (a): At r=2, compare G_consec(w) vs G_second(w) at d=2 (Cao & Bai anomaly!)
    ws = np.arange(1, 9)
    # Consecutive r=2, d=2: h = -1, G(1)=1, G(2)=-1, G(3)=1 -> R(1)=6, R(2)=0, R(3)=54
    # Lagrange at 1,2,3: R(w) = 6*(w-2)(w-3)/2 + 54*(w-1)(w-2)/2 = 3(w-2)(w-3) + 27(w-1)(w-2)
    R_con = 3.0 * (ws - 2) * (ws - 3) + 27.0 * (ws - 1) * (ws - 2)
    G_con = -1.0 + R_con / (3.0 ** ws)
    # Second regime {1, 2, 4} at r=2, d=2: G(1)=1, G(2)=-1, G(4)=1 -> R(1)=6, R(2)=0, R(4)=162
    R_sec = 6.0 * (ws - 2) * (ws - 4) / 3.0 + 162.0 * (ws - 1) * (ws - 2) / 6.0
    G_sec = -1.0 + R_sec / (3.0 ** ws)

    ax1.axhline(1.0, color="black", ls="--", lw=1.1, label=r"Feasibility band $|G(w)| \leq 1$")
    ax1.axhline(-1.0, color="black", ls="--", lw=1.1)
    ax1.plot(ws, G_con, "o--", color="#c0392b", lw=1.9, ms=5.5, label=r"Consecutive $\{1,2,3\}$: $G(4)=29/27 > 1$")
    ax1.plot(ws, G_sec, "s-", color="#1f618d", lw=2.2, ms=5.5, label=r"Second regime $\{1,2,4\}$: exact $\gamma_2(2)=1/35$")
    ax1.scatter([4], [29.0 / 27.0], color="#c0392b", s=85, zorder=6)
    ax1.annotate(r"Overshoot $29/27 \approx 1.074$", xy=(4, 29.0 / 27.0), xytext=(4.5, 1.13),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.1),
                 fontsize=8.2, color="#7b241c", fontweight="bold")
    ax1.set_xlabel(r"Integer node $w \in \mathbb{N}_{\geq 1}$")
    ax1.set_ylabel(r"Extremal function $G(w)$")
    ax1.set_title(r"(a) Bifurcation Mechanism at $r=2, d=2$ (Qubits)")
    ax1.set_ylim(-1.25, 1.32)
    ax1.set_xticks(ws)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): Exact ratio gamma_r^(2)(d) / gamma_r^(1)(d) across d near d_crit(r) for r=2, 3, 4
    for r, col, ls in [(2, "#1f618d", "-"), (3, "#1e8449", "--"), (4, "#d68910", "-.")]:
        dc = solve_dcrit(r)
        ds = np.linspace(max(1.5, dc - 1.3), dc, 200)
        denom1 = (ds + 2) ** (r + 1) + ds ** (r + 1)
        denom2 = (2 * (ds + 1) ** (r + 2) + (r - ds) * (ds + 2) ** (r + 1) + (ds + r + 2) * ds ** (r + 1)) / (r + 1)
        ratio = denom1 / denom2  # = gamma^(2) / gamma^(1) >= 1
        ax2.plot(ds - dc, ratio, color=col, lw=2.1, ls=ls, label=rf"$r={r}$ ($d_{{\mathrm{{crit}}}}={dc:.2f}$)")
    ax2.axhline(1.0, color="black", ls=":", lw=1.2)
    ax2.axvline(0.0, color="#7b241c", ls="--", lw=1.1, label=r"Crossover $d = d_{\mathrm{crit}}(r)$")
    ax2.set_xlabel(r"Distance below phase boundary $d - d_{\mathrm{crit}}(r)$")
    ax2.set_ylabel(r"Step-point ratio $\gamma_r^{(2)}(d) / \gamma_r^{\mathrm{consec}}(d)$")
    ax2.set_title(r"(b) Exact Crossover Identity at $d = d_{\mathrm{crit}}(r)$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig2_second_regime_bifurcation.png", dpi=300)
    plt.close(fig)


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    # Panel (a): Bound on (1/sqrt(s)) sum |c_w| vs s = r+1 for d=2 and d=3
    ss = np.arange(1, 31)
    for d_val, col, ls in [(2, "#1f618d", "-"), (3, "#1e8449", "--")]:
        a = 1.0 / (d_val + 1)
        cb_const = math.sqrt((2.0 + math.pi) / (1.0 - a * a))
        ours = np.sqrt(2.0 / ss + math.pi * math.sqrt((1.0 + a * a) / (1.0 - a * a)))
        ax1.axhline(cb_const, color=col, ls=":", lw=1.5, label=rf"Cao & Bai $D_{d_val} = {cb_const:.3f}$")
        ax1.plot(ss, ours, color=col, ls=ls, lw=2.2, label=rf"Theorem C ($d={d_val}$, $\to {math.sqrt(math.pi * math.sqrt((1+a*a)/(1-a*a))):.3f}$)")
    ax1.set_xlabel(r"Blaschke multiplicity $s = r + 1$")
    ax1.set_ylabel(r"Normalized $\ell_1$ dual constant $(\sum |c_w|)/\sqrt{s}$")
    ax1.set_title(r"(a) Strict Dominance of $\lambda^* = (1-\alpha^2)/(1+\alpha^2)$")
    ax1.set_xlim(1, 30)
    ax1.set_ylim(1.72, 2.48)
    ax1.legend(loc="center right", frameon=True, framealpha=0.92)

    # Panel (b): Asymptotic reduction percentage across local dimensions d = 2..15
    ds = np.arange(2, 16)
    a = 1.0 / (ds + 1.0)
    cb = np.sqrt((2.0 + math.pi) / (1.0 - a * a))
    ours_inf = np.sqrt(math.pi * np.sqrt((1.0 + a * a) / (1.0 - a * a)))
    pct = 100.0 * (1.0 - ours_inf / cb)

    ax2.plot(ds, pct, "o-", color="#1f618d", lw=2.2, ms=5.5, label=r"Asymptotic reduction $1 - D_d^{\mathrm{opt}} / D_d^{\mathrm{CB}}$")
    ax2.axhline(100.0 * (1.0 - math.sqrt(math.pi / (2.0 + math.pi))), color="#c0392b", ls="--", lw=1.4,
                label=rf"Large-$d$ limit $1 - \sqrt{{\pi/(2+\pi)}} \approx {100*(1-math.sqrt(math.pi/(2+math.pi))):.2f}\%$")
    ax2.set_xlabel(r"Local qudit dimension $d$")
    ax2.set_ylabel(r"Reduction in Prop. S25 constant $D_d$ (%)")
    ax2.set_title(r"(b) Uniform $>21.8\%$ Sharpening Across All $d \geq 2$")
    ax2.set_ylim(21.4, 22.5)
    ax2.set_xticks(ds)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig3_blaschke_dual_sharpening.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 publication-grade figures in", OUT_DIR)
