#!/usr/bin/env python3
"""Generate 3 publication-grade reproducible vector PDF & 300-DPI PNG figures
for Wavetime Paper 1 (Draft.md / Draft.pdf):
  1. strong_field.{pdf,png}         — Branch L vs. Branch G strong-field clocks
  2. birefringence.{pdf,png}        — Primitive-winding beta(alpha_0) = alpha_0/2 vs. CMB data
  3. expansion_backreaction.{pdf,png} — Weave scale factor a(t), w_eff(delta), and 2-region backreaction
"""
from __future__ import annotations
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec

PAPER_DIR = Path(__file__).resolve().parent.parent
FIG_DIR = PAPER_DIR / "FIGURES"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Clean academic styling matching RXIV-HOWTO.md §8 (Liberation Sans + STIX math, TrueType PDF)
plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans", "Arimo", "DejaVu Sans"],
    "mathtext.fontset": "custom",
    "mathtext.rm": "Liberation Sans",
    "mathtext.cal": "STIXGeneral:italic",
    "mathtext.sf": "Liberation Sans",
    "mathtext.tt": "Liberation Sans",
    "mathtext.it": "Liberation Sans:italic",
    "mathtext.bf": "Liberation Sans:bold",
    "mathtext.fallback": "stix",
    "axes.unicode_minus": True,
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.5,
    "axes.linewidth": 0.85,
    "xtick.direction": "in",
    "ytick.direction": "in",
    "xtick.top": True,
    "ytick.right": True,
    "axes.grid": True,
    "grid.color": "#d8dce0",
    "grid.linewidth": 0.5,
    "grid.alpha": 0.75,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.08,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

NAVY = "#1d3557"
BLUE = "#2a6f97"
TEAL = "#2a9d8f"
AMBER = "#c97b1e"
RUST = "#b83a2d"
SLATE = "#5c6773"


def make_strong_field():
    """Figure 1: Branch L vs. Branch G strong-field clock rates and exact gap."""
    x = np.linspace(0.0, 0.4995, 800)
    tau_L = 1.0 / (1.0 + x)
    tau_G = np.sqrt(np.maximum(0.0, 1.0 - 2.0 * x))
    gap = tau_L - tau_G

    fig = plt.figure(figsize=(7.1, 3.25))
    gs = GridSpec(1, 2, width_ratios=[1.22, 1.0], wspace=0.28)

    # Panel (a): clock factor tau(x)
    ax1 = fig.add_subplot(gs[0])
    ax1.plot(x, tau_G, color=NAVY, lw=2.0, label=r"Branch G: $\sqrt{1-2x} = \tau(m_{\mathrm{iso}}(u))$")
    ax1.plot(x, tau_L, color=RUST, lw=2.0, ls="--", label=r"Branch L: $\tau(x) = (1+x)^{-1}$")
    ax1.axvline(0.5, color=SLATE, lw=0.8, ls=":")
    ax1.axvline(0.1, color=AMBER, lw=0.9, ls=":")
    # Highlight horizon endpoint (Branch L = 2/3, Branch G = 0)
    ax1.scatter([0.5], [2.0 / 3.0], color=RUST, s=36, zorder=5, edgecolor="white", linewidth=0.6)
    ax1.scatter([0.5], [0.0], color=NAVY, s=36, zorder=5, edgecolor="white", linewidth=0.6)
    ax1.annotate(r"$\tau_L(\frac{1}{2}) = \frac{2}{3}$" + "\n(no echo, finite core)",
                 xy=(0.5, 2.0 / 3.0), xytext=(0.245, 0.84),
                 fontsize=7.8, color=RUST,
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.8))
    ax1.annotate(r"$x = 0.1$ split" + "\n" + r"($>1\%$)",
                 xy=(0.1, (tau_L[np.argmin(np.abs(x - 0.1))] + tau_G[np.argmin(np.abs(x - 0.1))]) / 2),
                 xytext=(0.12, 0.34), fontsize=7.8, color=AMBER,
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.8))
    ax1.set_xlim(0.0, 0.53)
    ax1.set_ylim(-0.04, 1.06)
    ax1.set_xlabel(r"Areal compactness $x = GM/(rc^2)$")
    ax1.set_ylabel(r"Local tick rate $\tau$")
    ax1.set_title(r"(a) Strong-field clock calibrations")
    ax1.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cccccc")

    # Panel (b): exact rational gap vs. isotropic compactness u = M/(2 rho)
    u = np.linspace(0.0, 0.98, 500)
    gap_u = (2.0 * u**2 * (3.0 + u)) / ((1.0 + u) * (u**2 + 4.0 * u + 1.0))
    u_01 = (1.0 - math.sqrt(0.8)) / (1.0 + math.sqrt(0.8))
    g_01 = 1.0 / 1.1 - math.sqrt(0.8)

    ax2 = fig.add_subplot(gs[1])
    ax2.plot(u, gap_u, color=TEAL, lw=2.0, label=r"$\tau(x) - \tau(m_{\mathrm{iso}}(u))$")
    ax2.axhline(0.01, color=AMBER, lw=0.9, ls="--", label=r"$1\%$ threshold ($0.01$)")
    ax2.scatter([u_01], [g_01], color=AMBER, s=36, zorder=5, edgecolor="white", linewidth=0.6)
    ax2.annotate(f"$x = 0.10$\n($\\Delta\\tau = {g_01:.4f}$)",
                 xy=(u_01, g_01), xytext=(0.04, 0.27),
                 fontsize=7.8, color=AMBER,
                 bbox=dict(facecolor="white", edgecolor="none", pad=1.0, alpha=0.85),
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.8))
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.0, 0.70)
    ax2.set_xlabel(r"Isotropic compactness $u = M/(2\rho)$")
    ax2.set_ylabel(r"Tick excess $\tau_L - \tau_G$")
    ax2.set_title(r"(b) Exact gap ($G = c = 1$)")
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cccccc")

    fig.savefig(FIG_DIR / "strong_field.pdf")
    fig.savefig(FIG_DIR / "strong_field.png", dpi=300)
    plt.close(fig)


def make_birefringence():
    """Figure 2: Primitive-winding cosmic birefringence vs. CMB measurements."""
    alpha0 = 1.0 / 137.035999084
    beta1 = (alpha0 / 2.0) * (180.0 / math.pi)  # 0.209055... deg
    beta2 = 2.0 * beta1

    labels = [
        "WMAP + Planck\n(Eskilt & Komatsu 2022)",
        "Eight Planck maps\n(Lonappan et al. 2026)",
        "Joint ACT + Planck\n(Eskilt 2026)",
        "ACT DR6\n(Diego-Palazuelos &\nKomatsu 2025)",
    ]
    vals = np.array([0.342, 0.37, 0.277, 0.215])
    err_lo = np.array([0.091, 0.12, 0.057, 0.074])
    err_hi = np.array([0.094, 0.12, 0.057, 0.074])
    pulls = [
        f"pull $+{(0.342 - beta1)/0.091:.2f}\\sigma$",
        f"pull $+{(0.37 - beta1)/0.12:.2f}\\sigma$",
        f"pull $+{(0.277 - beta1)/0.057:.2f}\\sigma$",
        f"pull $+{(0.215 - beta1)/0.074:.2f}\\sigma$",
    ]
    y = np.arange(len(labels))

    fig, ax = plt.subplots(figsize=(6.8, 3.35))
    ax.axvline(0.0, color=SLATE, lw=1.1, ls=":", label=r"Zero quanta ($\beta = 0^\circ$)")
    ax.axvline(beta1, color=RUST, lw=2.1, label=rf"1 primitive winding: $\beta = \alpha_0/2 \approx 0.20906^\circ$")
    ax.axvline(beta2, color=BLUE, lw=1.4, ls="--", label=rf"2 quanta: $\beta = \alpha_0 \approx {beta2:.4f}^\circ$")

    ax.errorbar(vals, y, xerr=[err_lo, err_hi], fmt="o", color=NAVY,
                ecolor=NAVY, elinewidth=1.6, capsize=4, markersize=6, zorder=5,
                label=r"Reported CMB $\beta \pm 1\sigma$")
    for yi, v, ehi, ptxt in zip(y, vals, err_hi, pulls):
        ax.text(v + ehi + 0.015, yi, ptxt, va="center", ha="left", fontsize=8.0, color=SLATE,
                bbox=dict(facecolor="white", edgecolor="none", pad=1.4, alpha=0.92), zorder=6)

    ax.set_yticks(y)
    ax.set_yticklabels(labels, fontsize=8.6)
    ax.set_xlim(-0.04, 0.65)
    ax.set_ylim(-0.65, 3.75)
    ax.set_xlabel(r"Isotropic CMB polarization rotation $\beta$ (deg)")
    ax.set_title(r"Cosmic birefringence: primitive weave winding vs. reported CMB measurements")
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.22), ncol=2,
              frameon=True, facecolor="white", edgecolor="#cccccc", fontsize=8.1)

    fig.savefig(FIG_DIR / "birefringence.pdf")
    fig.savefig(FIG_DIR / "birefringence.png", dpi=300)
    plt.close(fig)


def make_expansion_backreaction():
    """Figure 3: Monopole-cell scale factor a(t) and two-region backreaction ceiling."""
    om = 0.315
    oc = 1.0 - om
    # Dimensionless cosmic time tau_H = H_0 * t
    t_h = np.linspace(0.02, 1.45, 500)
    a = (om / oc) ** (1.0 / 3.0) * np.sinh(1.5 * math.sqrt(oc) * t_h) ** (2.0 / 3.0)
    z_tr = (2.0 * oc / om) ** (1.0 / 3.0) - 1.0
    a_tr = 1.0 / (1.0 + z_tr)
    t_tr = (2.0 / (3.0 * math.sqrt(oc))) * math.asinh(math.sqrt(0.5))
    t_now = (2.0 / (3.0 * math.sqrt(oc))) * math.asinh(math.sqrt(oc / om))

    # Pure matter (Omega_m = 1, Einstein-de Sitter) comparison
    a_eds = (1.5 * t_h) ** (2.0 / 3.0)

    fig = plt.figure(figsize=(7.65, 3.45))
    gs = GridSpec(1, 2, width_ratios=[1.12, 1.0], wspace=0.38)

    # Panel (a): closed-form weave scale factor a(t) + transition
    ax1 = fig.add_subplot(gs[0])
    ax1.plot(t_h, a, color=NAVY, lw=2.0, label=r"Weave ($\Omega_m=0.315,\ \Omega_{\mathrm{cell}}=0.685$)")
    ax1.plot(t_h, a_eds, color=SLATE, lw=1.3, ls=":", label=r"Decelerating matter ($\Omega_{\mathrm{cell}}=0$)")
    ax1.scatter([t_tr], [a_tr], color=RUST, s=38, zorder=5, edgecolor="white", linewidth=0.6)
    ax1.scatter([t_now], [1.0], color=TEAL, s=38, zorder=5, edgecolor="white", linewidth=0.6)
    ax1.annotate(rf"$z_{{\mathrm{{tr}}}} \approx {z_tr:.3f}$" + "\n" + r"($\ddot{a}=0$)",
                 xy=(t_tr, a_tr), xytext=(0.14, 0.90), fontsize=7.8, color=RUST,
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.8))
    ax1.annotate(r"$a = 1$ (today)",
                 xy=(t_now, 1.0), xytext=(0.98, 0.62), fontsize=7.8, color=TEAL,
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.8))
    # Small text box with w_eff = -1 + delta/3
    ax1.text(0.05, 1.48, r"$w_{\mathrm{eff}} = -1 + \delta/3$" + "\n" + r"($\delta=0 \Rightarrow \Lambda$CDM bg.)",
             fontsize=7.6, color=NAVY, va="top",
             bbox=dict(boxstyle="round,pad=0.25", facecolor="#f4f6f8", edgecolor="#c8ced4", lw=0.6))
    ax1.set_xlim(0.0, 1.45)
    ax1.set_ylim(0.0, 1.62)
    ax1.set_xlabel(r"Dimensionless time $H_0 t$")
    ax1.set_ylabel(r"Scale factor $a(t)$")
    ax1.set_title(r"(a) Closed-form monopole-cell expansion")
    ax1.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cccccc", fontsize=7.6)

    # Panel (b): two-region variance backreaction & sharp ceiling
    fv = np.linspace(0.0, 1.0, 300)
    br_norm = 2.0 * fv * (1.0 - fv)  # 2 Var / (H_v - H_f)^2
    ax2 = fig.add_subplot(gs[1])
    ax2.plot(fv, br_norm, color=AMBER, lw=2.1, label=r"$2\,\mathrm{Var}_{\mathrm{2R}} / (H_v - H_f)^2 = 2 f_v(1-f_v)$")
    ax2.fill_between(fv, 0, br_norm, color=AMBER, alpha=0.14)
    ax2.axhline(0.5, color=RUST, lw=1.0, ls="--", label=r"Sharp ceiling $1/2$ at $f_v = 1/2$")
    ax2.scatter([0.5], [0.5], color=RUST, s=38, zorder=5, edgecolor="white", linewidth=0.6)
    ax2.annotate(r"max $= \frac{1}{2}$" + "\n" + r"($\Lambda_{\mathrm{eff}} = \frac{3}{2}(H_v-H_f)^2$)",
                 xy=(0.5, 0.5), xytext=(0.18, 0.57), fontsize=7.6, color=RUST,
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.8))
    ax2.text(0.50, 0.09, r"Void clock / filament clock:" + "\n" + r"$\tau(m_v)/\tau(m_f) = (1+m_f)/(1+m_v) > 1$",
             ha="center", va="bottom", fontsize=7.5, color=NAVY,
             bbox=dict(boxstyle="round,pad=0.25", facecolor="#f4f6f8", edgecolor="#c8ced4", lw=0.6))
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.0, 0.72)
    ax2.set_xlabel(r"Void volume fraction $f_v$")
    ax2.set_ylabel(r"$2\,\mathrm{Var}_{\mathrm{2R}} / (H_v - H_f)^2$")
    ax2.set_title(r"(b) Two-region kinematic backreaction")
    ax2.legend(loc="lower center", bbox_to_anchor=(0.5, -0.30), frameon=True,
               facecolor="white", edgecolor="#cccccc", fontsize=7.5)

    fig.savefig(FIG_DIR / "expansion_backreaction.pdf")
    fig.savefig(FIG_DIR / "expansion_backreaction.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_strong_field()
    make_birefringence()
    make_expansion_backreaction()
    for name in ["strong_field", "birefringence", "expansion_backreaction"]:
        p_pdf = FIG_DIR / f"{name}.pdf"
        p_png = FIG_DIR / f"{name}.png"
        print(f"generated {p_pdf.name} ({p_pdf.stat().st_size} B), {p_png.name} ({p_png.stat().st_size} B)")
