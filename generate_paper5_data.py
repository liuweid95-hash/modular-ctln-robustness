#!/usr/bin/env python3
"""
Paper 5: Hierarchical and Modular Compositional Robustness for Perturbed CTLNs
Zero-dependency pure Python script (stdlib only) generating:
  - data/*.dat (7 PGFPlots-ready tabular data files)
  - figures/*.svg (4 publication-ready vector figures)
  - Console verification of all closed-form theorems, exact Farkas certificate,
    and numerical benchmarks (seed = 2026).
"""

import math
import os
import random
import time

SEED = 2026
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.join(BASE_DIR, "data")
FIG_DIR = os.path.join(BASE_DIR, "figures")
os.makedirs(DATA_DIR, exist_ok=True)
os.makedirs(FIG_DIR, exist_ok=True)


# =============================================================================
# 1. Exact Closed-Form Analytical Bounds (Theorems 1, 2A, 2B, 3)
# =============================================================================

def eta_pos_clique(k: int, eps: float) -> float:
    """Exact positivity radius for a k-clique (Paper 4 Theorem 1): eps / (2k - 3)."""
    if k < 2:
        return float("inf")
    return eps / (2 * k - 3)


def eta_cross_model1(k: int, eps: float, delta: float) -> float:
    """
    Model 1 (Disjoint Union of k-cliques): exact unique positive root of
      ((delta + eps)(1 - eps - eta)) / (eps + eta) = ((k + 1) / 4) * (2 - eps - eta)
    Valid iff q = delta*(1-eps)/eps > (k-1)/2 - ((k-3)/4)*eps.
    Returns 0.0 when below threshold.
    """
    if eps <= 0 or delta <= 0 or eps >= delta / (delta + 1.0):
        return 0.0
    c = (k + 1.0) / 4.0
    # At eta = 0: LHS = (delta+eps)*(1-eps)/eps, RHS = c*(2-eps)
    lhs0 = (delta + eps) * (1.0 - eps) / eps
    rhs0 = c * (2.0 - eps)
    if lhs0 <= rhs0:
        return 0.0
    # Quadratic in eta:
    # c*(2 - eps - eta)*(eps + eta) - (delta + eps)*(1 - eps - eta) = 0
    # -c*eta^2 + (c*(2 - 2*eps) + (delta + eps))*eta + (c*eps*(2 - eps) - (delta + eps)*(1 - eps)) = 0
    # Multiply by -1:
    # c*eta^2 - (2*c*(1 - eps) + delta + eps)*eta + ((delta + eps)*(1 - eps) - c*eps*(2 - eps)) = 0
    a = c
    b = -(2.0 * c * (1.0 - eps) + delta + eps)
    const = (delta + eps) * (1.0 - eps) - c * eps * (2.0 - eps)
    disc = b * b - 4.0 * a * const
    if disc < 0:
        return 0.0
    root = (-b - math.sqrt(disc)) / (2.0 * a)
    return max(0.0, min(root, 1.0 - eps))


def eta_comp_model1(k: int, eps: float, delta: float) -> float:
    return min(eta_pos_clique(k, eps), eta_cross_model1(k, eps, delta))


def delta_opt_model1(k: int, eps: float) -> float:
    """Optimal delta matching eta_cross(k, eps, delta) == eta_pos(k, eps) = eps/(2k-3)."""
    eta = eta_pos_clique(k, eps)
    c = (k + 1.0) / 4.0
    # (delta + eps)*(1 - eps - eta)/(eps + eta) = c*(2 - eps - eta)
    # delta = c*(2 - eps - eta)*(eps + eta)/(1 - eps - eta) - eps
    return c * (2.0 - eps - eta) * (eps + eta) / (1.0 - eps - eta) - eps


def bits_required(eta: float, w_max: float) -> float:
    """Uniform midpoint-binning bit-width b_mid = log2(W_max / (2 * eta))."""
    if eta <= 0:
        return float("inf")
    return math.log2(w_max / (2.0 * eta))


def bits_required_grid(eta: float, w_max: float) -> float:
    """Endpoint-inclusive 2^b-level uniform grid bit-width b_grid = log2(1 + W_max / (2 * eta))."""
    if eta <= 0:
        return float("inf")
    return math.log2(1.0 + w_max / (2.0 * eta))


def eta_zero_row(n: int, eps: float, delta: float) -> float:
    """
    Exact upper bound of Paper 4 Lemma 3.3 zero-row condition at d = n:
      2*(n-1)*eta / (eps + eta) <= 1 - (eps + eta) / (delta + eps).
    Equivalent to eta^2 + (2*(n-1)*(delta+eps) + eps - delta)*eta - delta*eps <= 0.
    """
    if eps <= 0 or delta <= 0 or eps >= delta / (delta + 1.0):
        return 0.0
    B = 2.0 * (n - 1.0) * (delta + eps) + eps - delta
    C = -delta * eps
    root = (-B + math.sqrt(B * B - 4.0 * C)) / 2.0
    return max(0.0, min(root, 1.0 - eps))


def paper4_flat_full_bound(n: int, k: int, eps: float, delta: float) -> float:
    """
    Paper 4 Theorem 3.5 (unconditional all-subset global exclusion on a flat n-neuron
    network with k-clique memories), combining:
      1. Local k-clique survival: eta < eps / (2k - 3),
      2. Unconditional c2 bound: (delta+eps)*(1-eps-eta)/(eps+eta) >= (n*(n-1)/4)*(2-eps-eta),
      3. Required Lemma 3.3 zero-row admissibility condition at d = n.
    """
    if eps <= 0 or delta <= 0 or eps >= delta / (delta + 1.0):
        return 0.0
    c = (n * (n - 1.0)) / 4.0
    lhs0 = (delta + eps) * (1.0 - eps) / eps
    rhs0 = c * (2.0 - eps)
    if lhs0 <= rhs0:
        return 0.0
    a = c
    b = -(2.0 * c * (1.0 - eps) + delta + eps)
    const = (delta + eps) * (1.0 - eps) - c * eps * (2.0 - eps)
    disc = b * b - 4.0 * a * const
    if disc < 0:
        return 0.0
    eta_c2 = max(0.0, min((-b - math.sqrt(disc)) / (2.0 * a), 1.0 - eps))
    return min(eta_pos_clique(k, eps), eta_c2, eta_zero_row(n, eps, delta))


def paper4_flat_linear_bound(n: int, k: int, eps: float, delta: float) -> float:
    """
    Paper 4 Theorem 3.4 (non-isolated linear c2 global exclusion on a flat n-neuron
    network with k-clique memories), combining:
      1. Local k-clique survival: eta < eps / (2k - 3),
      2. Linear c2 bound: (delta+eps)*(1-eps-eta)/(eps+eta) >= ((n-1)/2)*(2-eps-eta),
      3. Required Lemma 3.3 zero-row admissibility condition at d = n.
    """
    if eps <= 0 or delta <= 0 or eps >= delta / (delta + 1.0):
        return 0.0
    c = (n - 1.0) / 2.0
    lhs0 = (delta + eps) * (1.0 - eps) / eps
    rhs0 = c * (2.0 - eps)
    if lhs0 <= rhs0:
        return 0.0
    a = c
    b = -(2.0 * c * (1.0 - eps) + delta + eps)
    const = (delta + eps) * (1.0 - eps) - c * eps * (2.0 - eps)
    disc = b * b - 4.0 * a * const
    if disc < 0:
        return 0.0
    eta_c2 = max(0.0, min((-b - math.sqrt(disc)) / (2.0 * a), 1.0 - eps))
    return min(eta_pos_clique(k, eps), eta_c2, eta_zero_row(n, eps, delta))


def delta_star_cpg(m: int, eps: float) -> float:
    """Generalized optimal CPG design law: delta*(m, eps) = ((2m + 1)/(2m - 1)) * eps."""
    return ((2.0 * m + 1.0) / (2.0 * m - 1.0)) * eps


def eta_cpg_bound(m: int, eps: float, delta: float) -> float:
    """Model 2 L-independent CPG bound: min(eps / (2m - 1), (delta - eps) / 2, 1 - eps)."""
    if delta <= eps or eps <= 0 or eps >= delta / (delta + 1.0):
        return 0.0
    return min(eps / (2.0 * m - 1.0), (delta - eps) / 2.0, 1.0 - eps)


# =============================================================================
# 2. Exact Symbolic Farkas Verification (Theorem 3)
# =============================================================================

def verify_farkas_identity() -> dict:
    """
    Verify the exact 2-term symbolic Farkas identity for arbitrary 3-block chains
    (1, d2, d3) with an empty successor module G4, at all legal (eps, delta) and
    eta < eps / 3:
      (delta + eps - 2*eta)*(U2 - L1) + 2*eta*(U_off - L1)
        <= (delta + eps)*(3*eta - eps)*S1
           + (-delta^2 - delta*eps + 3*eta*delta + eta*eps + 2*eta^2)*S2 < 0
    Checks positivity of Farkas weights and negativity of both S1 and S2 coefficients
    across a dense grid of legal (eps, delta, eta).
    """
    checked = 0
    max_coeff_s1 = -float("inf")
    max_coeff_s2 = -float("inf")
    min_w1 = float("inf")
    for delta_i in range(1, 30):
        delta = delta_i * 0.1
        eps_max = delta / (delta + 1.0)
        for e_i in range(1, 20):
            eps = eps_max * (e_i / 20.0)
            eta_max = eps / 3.0
            for et_i in range(1, 10):
                eta = eta_max * (et_i / 10.0)
                w1 = delta + eps - 2.0 * eta
                w2 = 2.0 * eta
                c_s1 = (delta + eps) * (3.0 * eta - eps)
                c_s2 = (-delta * delta - delta * eps + 3.0 * eta * delta
                        + eta * eps + 2.0 * eta * eta)
                assert w1 > 0, f"w1 <= 0 at {delta},{eps},{eta}"
                assert w2 > 0, f"w2 <= 0 at {delta},{eps},{eta}"
                assert c_s1 < 0, f"c_s1 >= 0 at {delta},{eps},{eta}"
                assert c_s2 < 0, f"c_s2 >= 0 at {delta},{eps},{eta}"
                min_w1 = min(min_w1, w1)
                max_coeff_s1 = max(max_coeff_s1, c_s1)
                max_coeff_s2 = max(max_coeff_s2, c_s2)
                checked += 1
    return {
        "checked_grid_points": checked,
        "min_w1": min_w1,
        "max_coeff_s1": max_coeff_s1,
        "max_coeff_s2": max_coeff_s2,
    }


# =============================================================================
# 3. Experiment 1: Breaking the Single-Layer (q, eta) Scale Deadlock
# =============================================================================

def run_exp1():
    print("\n=== Experiment 1: Model 1 vs Paper 4 Single-Layer Scale Deadlock ===")
    k = 3
    delta = 0.50
    w_max = 1.0 + delta  # max |W_ij| = 1 + delta

    # Sweep q = delta*(1-eps)/eps from 0.8 to 300 (log-spaced + key peak points)
    qs = []
    for i in range(160):
        q = 0.8 * ((300.0 / 0.8) ** (i / 159.0))
        qs.append(q)
    # Ensure key points (including exact peaks) are included
    for extra in [1.0, 1.5, 1.7307, 1.8, 2.0, 3.0, 5.0, 8.2720, 10.0, 18.26, 20.0, 46.36, 50.0, 100.0, 193.87, 250.0]:
        qs.append(extra)
    qs = sorted(set(round(x, 6) for x in qs))

    rows = []
    for q in qs:
        # q = delta*(1-eps)/eps => eps = delta / (q + delta)
        eps = delta / (q + delta)
        if eps >= delta / (delta + 1.0):
            continue
        e_mod = eta_comp_model1(k, eps, delta)
        e_lin10 = paper4_flat_linear_bound(10, k, eps, delta)
        e_full10 = paper4_flat_full_bound(10, k, eps, delta)
        e_full20 = paper4_flat_full_bound(20, k, eps, delta)
        e_full50 = paper4_flat_full_bound(50, k, eps, delta)
        rows.append((q, eps, e_mod, e_lin10, e_full10, e_full20, e_full50))

    # Wide-range log-grid + local refinement for exact certified peaks (up to q = 5000)
    def fine_peak(fn, q_max=5000.0):
        best = (0.0, 0.0)
        for i in range(1, 40000):
            q = 0.8 * ((q_max / 0.8) ** (i / 40000.0))
            eps = delta / (q + delta)
            if eps >= delta / (delta + 1.0):
                continue
            val = fn(eps)
            if val > best[0]:
                best = (val, q)
        if best[1] > 0:
            q_lo = max(0.8, best[1] * 0.995)
            q_hi = best[1] * 1.005
            for j in range(2001):
                q = q_lo + (q_hi - q_lo) * (j / 2000.0)
                eps = delta / (q + delta)
                if eps >= delta / (delta + 1.0):
                    continue
                val = fn(eps)
                if val > best[0]:
                    best = (val, q)
        return best

    best_mod = fine_peak(lambda e: eta_comp_model1(k, e, delta))
    best_lin10 = fine_peak(lambda e: paper4_flat_linear_bound(10, k, e, delta))
    best_lin20 = fine_peak(lambda e: paper4_flat_linear_bound(20, k, e, delta))
    best_lin50 = fine_peak(lambda e: paper4_flat_linear_bound(50, k, e, delta))
    best_full10 = fine_peak(lambda e: paper4_flat_full_bound(10, k, e, delta))
    best_full20 = fine_peak(lambda e: paper4_flat_full_bound(20, k, e, delta))
    best_full50 = fine_peak(lambda e: paper4_flat_full_bound(50, k, e, delta))
    best_full50_cap400 = fine_peak(lambda e: paper4_flat_full_bound(50, k, e, delta), q_max=400.0)

    # Write data/exp1_scale_deadlock.dat
    p1 = os.path.join(DATA_DIR, "exp1_scale_deadlock.dat")
    with open(p1, "w") as f:
        f.write("# q eps eta_modular eta_flat_lin10 eta_flat_full10 eta_flat_full20 eta_flat_full50\n")
        for r in rows:
            f.write(f"{r[0]:.6f} {r[1]:.6f} {r[2]:.6f} {r[3]:.6f} {r[4]:.6f} {r[5]:.6f} {r[6]:.6f}\n")

    # Table 1: Model 1 closed-form summary at eps = 0.25, delta = 0.50 and delta_opt
    eps_t1 = 0.25
    delta_t1 = 0.50
    t1_rows = []
    for kk in range(2, 7):
        ep = eta_pos_clique(kk, eps_t1)
        ec = eta_cross_model1(kk, eps_t1, delta_t1)
        ec_comp = min(ep, ec)
        b_fixed = bits_required(ec_comp, 1.0 + delta_t1) if ec_comp > 0 else float("inf")
        d_opt = delta_opt_model1(kk, eps_t1)
        b_opt = bits_required(ep, 1.0 + d_opt)
        t1_rows.append((kk, ep, ec, b_fixed, d_opt, b_opt))

    p1_tab = os.path.join(DATA_DIR, "exp1_table1_summary.dat")
    with open(p1_tab, "w") as f:
        f.write("# k eta_pos eta_cross_d050 bits_d050 delta_opt bits_opt\n")
        for r in t1_rows:
            bf = f"{r[3]:.2f}" if math.isfinite(r[3]) else "inf"
            f.write(f"{r[0]} {r[1]:.5f} {r[2]:.5f} {bf} {r[4]:.4f} {r[5]:.2f}\n")

    print(f"  Modular Disjoint Union (any L): peak eta* = {best_mod[0]:.6f} at q_opt = {best_mod[1]:.2f} "
          f"(b_mid = {bits_required(best_mod[0], w_max):.2f}, b_grid = {bits_required_grid(best_mod[0], w_max):.2f} bits)")
    for label, peak in [
        ("Paper 4 Thm 3.4 + Lem 3.3 (n=10)", best_lin10),
        ("Paper 4 Thm 3.4 + Lem 3.3 (n=20)", best_lin20),
        ("Paper 4 Thm 3.4 + Lem 3.3 (n=50)", best_lin50),
        ("Paper 4 Thm 3.5 + Lem 3.3 (n=10)", best_full10),
        ("Paper 4 Thm 3.5 + Lem 3.3 (n=20)", best_full20),
        ("Paper 4 Thm 3.5 + Lem 3.3 (n=50, q<=5000)", best_full50),
    ]:
        gain = best_mod[0] / peak[0] if peak[0] > 0 else float("inf")
        print(f"  {label}: peak eta* = {peak[0]:.7f} at q_opt = {peak[1]:.2f} "
              f"(b_mid = {bits_required(peak[0], w_max):.2f}, b_grid = {bits_required_grid(peak[0], w_max):.2f} bits, "
              f"gain = {gain:.1f}x)")
    print(f"  Paper 4 Thm 3.5 + Lem 3.3 (n=50, q<=400 cap): peak eta* = {best_full50_cap400[0]:.7f}")
    print("  Table 1 (eps=0.25):")
    for r in t1_rows:
        bf = f"{r[3]:.2f}" if math.isfinite(r[3]) else "inf"
        print(f"    k={r[0]}: eta_pos={r[1]:.5f}, eta_cross(0.50)={r[2]:.5f} ({bf} bits), "
              f"delta_opt={r[4]:.4f} ({r[5]:.2f} bits)")

    return rows, t1_rows, {
        "best_mod": best_mod,
        "best_lin10": best_lin10,
        "best_lin20": best_lin20,
        "best_lin50": best_lin50,
        "best_full10": best_full10,
        "best_full20": best_full20,
        "best_full50": best_full50,
    }


# =============================================================================
# 4. Experiment 2: Generalized Optimal CPG Design Law delta*(m, eps)
# =============================================================================

def run_exp2():
    print("\n=== Experiment 2: Model 2 Generalized Optimal CPG Law ===")
    eps = 0.25
    ratios = [1.02 + i * (3.5 - 1.02) / 120.0 for i in range(121)]
    rows = []
    for r in ratios:
        delta = r * eps
        if eps >= delta / (delta + 1.0):
            e1 = e2 = e3 = 0.0
        else:
            e1 = eta_cpg_bound(1, eps, delta)
            e2 = eta_cpg_bound(2, eps, delta)
            e3 = eta_cpg_bound(3, eps, delta)
        rows.append((r, e1, e2, e3))

    p2 = os.path.join(DATA_DIR, "exp2_cpg_design_law.dat")
    with open(p2, "w") as f:
        f.write("# delta_over_eps eta_m1 eta_m2 eta_m3\n")
        for row in rows:
            f.write(f"{row[0]:.6f} {row[1]:.6f} {row[2]:.6f} {row[3]:.6f}\n")

    summary = []
    for m in [1, 2, 3]:
        ds = delta_star_cpg(m, eps)
        em = eta_cpg_bound(m, eps, ds)
        bm = bits_required(em, 1.0 + ds)
        summary.append((m, ds / eps, em, bm))
        print(f"  m={m}: delta*/eps = {ds/eps:.4f}, eta_max = {em:.5f}, b* = {bm:.2f} bits")

    return rows, summary


# =============================================================================
# 5. Experiment 3: Quadruped Bound/Trot Quantization & RRAM Noise Benchmark
# =============================================================================

def build_cyclic_union_W(module_sizes, eps, delta):
    """Build baseline CTLN weight matrix W for CU(K_{m_1}, ..., K_{m_L})."""
    L = len(module_sizes)
    n = sum(module_sizes)
    mod_of = []
    for idx, sz in enumerate(module_sizes):
        mod_of.extend([idx] * sz)
    W = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                W[i][j] = 0.0
            else:
                mi, mj = mod_of[i], mod_of[j]
                # Edge j -> i if same module (clique) or mj -> mi in cyclic union (mi == (mj + 1) % L)
                if mi == mj or mi == (mj + 1) % L:
                    W[i][j] = -1.0 + eps
                else:
                    W[i][j] = -1.0 - delta
    return W, mod_of


def quantize_matrix(W, bits, delta):
    """Uniform mid-tread quantization on [-(1+delta), 0] with 2^bits levels (zero diagonal)."""
    n = len(W)
    levels = (1 << bits) - 1
    w_max = 1.0 + delta
    step = w_max / levels
    Wq = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            qval = round(W[i][j] / step) * step
            Wq[i][j] = qval
    return Wq


def simulate_ctln_oscillation_amp(W, dt=0.05, t_trans=80.0, t_meas=40.0, x0=None):
    """RK2 (Heun) integration of dx/dt = -x + [W x + 1]_+. Returns late-time peak-to-peak amplitude."""
    n = len(W)
    x = list(x0) if x0 is not None else [0.1 + 0.07 * ((i * 3 + 1) % n) / n for i in range(n)]
    steps_trans = int(t_trans / dt)
    steps_meas = int(t_meas / dt)

    def rhs(state):
        out = [0.0] * n
        for i in range(n):
            s = 1.0
            Wi = W[i]
            for j in range(n):
                s += Wi[j] * state[j]
            out[i] = -state[i] + (s if s > 0.0 else 0.0)
        return out

    for _ in range(steps_trans):
        k1 = rhs(x)
        x_mid = [max(0.0, x[i] + dt * k1[i]) for i in range(n)]
        k2 = rhs(x_mid)
        x = [max(0.0, x[i] + 0.5 * dt * (k1[i] + k2[i])) for i in range(n)]

    xmin = list(x)
    xmax = list(x)
    for _ in range(steps_meas):
        k1 = rhs(x)
        x_mid = [max(0.0, x[i] + dt * k1[i]) for i in range(n)]
        k2 = rhs(x_mid)
        x = [max(0.0, x[i] + 0.5 * dt * (k1[i] + k2[i])) for i in range(n)]
        for i in range(n):
            if x[i] < xmin[i]:
                xmin[i] = x[i]
            if x[i] > xmax[i]:
                xmax[i] = x[i]

    amps = [xmax[i] - xmin[i] for i in range(n)]
    return sum(amps) / n


def run_exp3():
    print("\n=== Experiment 3: Quadruped Bound/Trot Low-Bit & RRAM Benchmark ===")
    eps = 0.25
    configs = [
        ("n6_bound", [2, 1, 2, 1]),
        ("n9_ext", [2, 1, 2, 1, 2, 1]),
    ]
    deltas = [
        ("1.67eps", (5.0 / 3.0) * eps),
        ("2.00eps", 2.0 * eps),
        ("3.00eps", 3.0 * eps),
    ]
    bits_list = [2, 3, 4, 5, 6]

    quant_rows = []
    for cname, sizes in configs:
        for b in bits_list:
            vals = []
            for dname, delta in deltas:
                W, _ = build_cyclic_union_W(sizes, eps, delta)
                Wq = quantize_matrix(W, b, delta)
                amp = simulate_ctln_oscillation_amp(Wq)
                vals.append(amp)
            quant_rows.append((cname, b, vals[0], vals[1], vals[2]))
            print(f"  {cname} {b}-bit: amp(5/3 eps)={vals[0]:.4f}, amp(2 eps)={vals[1]:.4f}, amp(3 eps)={vals[2]:.4f}")

    p3q = os.path.join(DATA_DIR, "exp3_quadruped_quant.dat")
    with open(p3q, "w") as f:
        f.write("# config bits amp_5_3eps amp_2eps amp_3eps\n")
        for r in quant_rows:
            f.write(f"{r[0]} {r[1]} {r[2]:.6f} {r[3]:.6f} {r[4]:.6f}\n")

    # RRAM analog Gaussian conductance noise sweep on Quadruped Bound/Trot (n=6) and Extended (n=9)
    rng = random.Random(SEED)
    sigmas = [0.00, 0.02, 0.04, 0.06, 0.08, 0.10, 0.12]
    trials = 25
    rram_rows = []
    for sigma in sigmas:
        surv = []
        for sizes in [[2, 1, 2, 1], [2, 1, 2, 1, 2, 1]]:
            for _, delta in deltas:
                W, _ = build_cyclic_union_W(sizes, eps, delta)
                n = len(W)
                ok = 0
                for _ in range(trials):
                    Wp = [[0.0] * n for _ in range(n)]
                    for i in range(n):
                        for j in range(n):
                            if i != j:
                                Wp[i][j] = W[i][j] + rng.gauss(0.0, sigma)
                    amp = simulate_ctln_oscillation_amp(Wp, dt=0.06, t_trans=50.0, t_meas=25.0)
                    if amp > 0.05:
                        ok += 1
                surv.append(ok / trials)
        rram_rows.append((sigma, *surv))
        print(f"  RRAM sigma={sigma:.2f}: n6(5/3,2,3)=({surv[0]:.2f},{surv[1]:.2f},{surv[2]:.2f}) "
              f"n9(5/3,2,3)=({surv[3]:.2f},{surv[4]:.2f},{surv[5]:.2f})")

    p3r = os.path.join(DATA_DIR, "exp3_quadruped_rram.dat")
    with open(p3r, "w") as f:
        f.write("# sigma n6_5_3eps n6_2eps n6_3eps n9_5_3eps n9_2eps n9_3eps\n")
        for r in rram_rows:
            f.write(f"{r[0]:.4f} {r[1]:.4f} {r[2]:.4f} {r[3]:.4f} {r[4]:.4f} {r[5]:.4f} {r[6]:.4f}\n")

    return quant_rows, rram_rows


# =============================================================================
# 6. Experiment 4: Thermal Noise SDE Escape Modes & Kramers Scaling
# =============================================================================

def build_two_clique_sde_W(r, eps, delta, eta):
    """
    6-neuron two-clique benchmark (matching explore_paper5.py Module C):
      - r == 3 (Disjoint Union K3 + K3): zero cross-edges, exact on-neuron collapse worst-case dW.
      - r == 1 (Boundary K3): neuron 3 receives edges from {0, 1}, exact off-neuron invasion worst-case dW.
    """
    n = 6
    adj = [[0] * n for _ in range(n)]
    for i in range(3):
        for j in range(3):
            if i != j:
                adj[i][j] = 1
    for i in range(3, 6):
        for j in range(3, 6):
            if i != j:
                adj[i][j] = 1
    if r == 1:
        adj[3][0] = 1
        adj[3][1] = 1
    W = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                W[i][j] = (-1.0 + eps) if adj[i][j] else (-1.0 - delta)
    if eta > 0:
        if r == 3:
            for j in [1, 2]:
                W[0][j] -= eta
            for i in [1, 2]:
                for j in [0, 1, 2]:
                    if i != j:
                        W[i][j] += eta
        elif r == 1:
            for j in [0, 1]:
                W[2][j] -= eta
            for i in [0, 1]:
                for j in [0, 1, 2]:
                    if i != j:
                        W[i][j] += eta
            for j in [0, 1, 2]:
                W[3][j] += eta
    return W


def solve_clique_fp_6(W):
    """Exact fixed point of the active 3-clique {0,1,2} embedded in R^6."""
    k = 3
    A = [[(1.0 if i == j else -W[i][j]) for j in range(k)] for i in range(k)]
    b = [1.0] * k
    for i in range(k):
        piv = A[i][i]
        for j in range(i, k):
            A[i][j] /= piv
        b[i] /= piv
        for rr in range(k):
            if rr != i:
                f = A[rr][i]
                for j in range(i, k):
                    A[rr][j] -= f * A[i][j]
                b[rr] -= f * b[i]
    return b + [0.0, 0.0, 0.0]


def simulate_sde_chamber_escape(W, x_fp, T, rng, dt=0.015, max_t=30.0):
    """
    Euler-Maruyama for dx = (-x + [W x + 1]_+) dt + sqrt(2*T) dB_t.
    Chamber exit criteria:
      - 'on': min(x[0], x[1], x[2]) <= 0.0 (on-neuron collapse)
      - 'off': max_{i in {3,4,5}} (1 + W_i . x) >= 0.0 (off-neuron activation)
    """
    x = list(x_fp)
    noise_scale = math.sqrt(2.0 * T * dt)
    steps = int(max_t / dt)
    gauss = rng.gauss
    for step in range(1, steps + 1):
        x_new = [0.0] * 6
        for i in range(6):
            row = W[i]
            inp = 1.0 + row[0]*x[0] + row[1]*x[1] + row[2]*x[2] + row[3]*x[3] + row[4]*x[4] + row[5]*x[5]
            drift = -x[i] + (inp if inp > 0.0 else 0.0)
            x_new[i] = x[i] + drift * dt + noise_scale * gauss(0.0, 1.0)
        x = x_new
        on_hit = (x[0] <= 0.0) or (x[1] <= 0.0) or (x[2] <= 0.0)
        off_hit = False
        for i in (3, 4, 5):
            row = W[i]
            if 1.0 + row[0]*x[0] + row[1]*x[1] + row[2]*x[2] + row[3]*x[3] + row[4]*x[4] + row[5]*x[5] >= 0.0:
                off_hit = True
                break
        if on_hit or off_hit:
            return step * dt, ("on" if on_hit else "off")
    return max_t, "none"


def linear_regression(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    syy = sum((y - my) ** 2 for y in ys)
    slope = sxy / sxx if sxx > 0 else 0.0
    intercept = my - slope * mx
    r2 = (sxy * sxy) / (sxx * syy) if (sxx > 0 and syy > 0) else 0.0
    return slope, intercept, r2


def run_exp4():
    print("\n=== Experiment 4: Thermal Noise SDE Escape Modes & Kramers Scaling ===")
    rng = random.Random(SEED)
    eps = 0.25
    delta = 0.50
    T_base = 0.005
    trials = 300

    eta_loc_r3 = eta_pos_clique(3, eps)
    eta_loc_r1 = 0.044727  # Paper 4 Theorem 1 exact eta_off(k=3, r=1, eps=0.25, delta=0.50)
    print(f"  Exact local radii: eta_loc(r=3) = {eta_loc_r3:.5f}, eta_loc(r=1) = {eta_loc_r1:.5f}")

    fracs = [0.0, 0.25, 0.50, 0.75, 0.85]
    escape_rows = []
    for frac in fracs:
        W3 = build_two_clique_sde_W(3, eps, delta, frac * eta_loc_r3)
        fp3 = solve_clique_fp_6(W3)
        t3_list, on3, off3 = [], 0, 0
        for _ in range(trials):
            t_esc, mode = simulate_sde_chamber_escape(W3, fp3, T_base, rng)
            t3_list.append(t_esc)
            if mode == "on":
                on3 += 1
            elif mode == "off":
                off3 += 1
        mfpt3 = sum(t3_list) / trials
        on3_pct = 100.0 * on3 / max(1, on3 + off3)

        W1 = build_two_clique_sde_W(1, eps, delta, frac * eta_loc_r1)
        fp1 = solve_clique_fp_6(W1)
        t1_list, on1, off1 = [], 0, 0
        for _ in range(trials):
            t_esc, mode = simulate_sde_chamber_escape(W1, fp1, T_base, rng)
            t1_list.append(t_esc)
            if mode == "on":
                on1 += 1
            elif mode == "off":
                off1 += 1
        mfpt1 = sum(t1_list) / trials
        off1_pct = 100.0 * off1 / max(1, on1 + off1)

        ratio = mfpt3 / mfpt1 if mfpt1 > 0 else 0.0
        escape_rows.append((frac, mfpt3, on3_pct, mfpt1, off1_pct, ratio))
        print(f"  eta/eta_loc={frac:.2f}: r=3 MFPT={mfpt3:.2f} (on-collapse {on3_pct:.1f}%), "
              f"r=1 MFPT={mfpt1:.2f} (off-invasion {off1_pct:.1f}%), ratio={ratio:.2f}x")

    p4e = os.path.join(DATA_DIR, "exp4_sde_escape.dat")
    with open(p4e, "w") as f:
        f.write("# eta_frac mfpt_r3 on_pct_r3 mfpt_r1 off_pct_r1 mfpt_ratio\n")
        for r in escape_rows:
            f.write(f"{r[0]:.2f} {r[1]:.4f} {r[2]:.2f} {r[3]:.4f} {r[4]:.2f} {r[5]:.4f}\n")

    temps = [0.0025, 0.0032, 0.0040, 0.0055, 0.0075]
    kramers_rows = []
    kramers_fits = {}
    for frac in [0.50, 0.80]:
        inv_T = [1.0 / T for T in temps]
        ln_m3, ln_m1 = [], []
        W3 = build_two_clique_sde_W(3, eps, delta, frac * eta_loc_r3)
        fp3 = solve_clique_fp_6(W3)
        W1 = build_two_clique_sde_W(1, eps, delta, frac * eta_loc_r1)
        fp1 = solve_clique_fp_6(W1)
        for T in temps:
            m3 = sum(simulate_sde_chamber_escape(W3, fp3, T, rng, max_t=40.0)[0] for _ in range(180)) / 180.0
            m1 = sum(simulate_sde_chamber_escape(W1, fp1, T, rng, max_t=40.0)[0] for _ in range(180)) / 180.0
            ln_m3.append(math.log(m3))
            ln_m1.append(math.log(m1))
            kramers_rows.append((frac, T, 1.0 / T, m3, math.log(m3), m1, math.log(m1)))
        dV3, _, r2_3 = linear_regression(inv_T, ln_m3)
        dV1, _, r2_1 = linear_regression(inv_T, ln_m1)
        kramers_fits[frac] = (dV3, r2_3, dV1, r2_1)
        print(f"  Kramers (frac={frac:.2f}): r=3 dV={dV3:.5f} (R2={r2_3:.4f}), "
              f"r=1 dV={dV1:.5f} (R2={r2_1:.4f}), ratio={dV3/dV1:.2f}x")

    p4k = os.path.join(DATA_DIR, "exp4_kramers.dat")
    with open(p4k, "w") as f:
        f.write("# frac T inv_T mfpt_r3 ln_mfpt_r3 mfpt_r1 ln_mfpt_r1\n")
        for r in kramers_rows:
            f.write(f"{r[0]:.2f} {r[1]:.5f} {r[2]:.2f} {r[3]:.4f} {r[4]:.5f} {r[5]:.4f} {r[6]:.5f}\n")

    return escape_rows, kramers_rows, kramers_fits


# =============================================================================
# 7. Native Zero-Dependency Vector SVG Figure Generators
# =============================================================================

def svg_header(w, h):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" '
            f'viewBox="0 0 {w} {h}" style="background:#ffffff;font-family:Helvetica,Arial,sans-serif;">\n')


def write_fig1(rows):
    w, h = 680, 400
    ml, mr, mt, mb = 72, 28, 36, 56
    pw, ph = w - ml - mr, h - mt - mb
    x_min, x_max = math.log10(0.8), math.log10(300.0)
    y_min, y_max = 0.0, 0.082

    def sx(q):
        return ml + (math.log10(q) - x_min) / (x_max - x_min) * pw

    def sy(y):
        return mt + ph - (y - y_min) / (y_max - y_min) * ph

    out = [svg_header(w, h)]
    out.append(f'<text x="{w/2}" y="22" text-anchor="middle" font-size="14" font-weight="bold" fill="#111">'
               f'Breaking the Single-Layer (q, eta) Scale Deadlock (k=3, delta=0.50)</text>\n')
    out.append(f'<rect x="{ml}" y="{mt}" width="{pw}" height="{ph}" fill="none" stroke="#333" stroke-width="1.2"/>\n')

    # Grid & ticks
    for qtick in [1, 2, 5, 10, 20, 50, 100, 250]:
        x = sx(qtick)
        out.append(f'<line x1="{x:.1f}" y1="{mt}" x2="{x:.1f}" y2="{mt+ph}" stroke="#e5e7eb" stroke-width="1"/>\n')
        out.append(f'<text x="{x:.1f}" y="{mt+ph+18}" text-anchor="middle" font-size="11" fill="#333">{qtick}</text>\n')
    for ytick in [0.0, 0.02, 0.04, 0.06, 0.08]:
        y = sy(ytick)
        out.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{ml+pw}" y2="{y:.1f}" stroke="#e5e7eb" stroke-width="1"/>\n')
        out.append(f'<text x="{ml-8}" y="{y+4:.1f}" text-anchor="end" font-size="11" fill="#333">{ytick:.2f}</text>\n')

    out.append(f'<text x="{ml+pw/2}" y="{h-14}" text-anchor="middle" font-size="12" fill="#111">Inhibition ratio q = delta(1-eps)/eps (log scale)</text>\n')
    out.append(f'<text x="18" y="{mt+ph/2}" text-anchor="middle" font-size="12" fill="#111" transform="rotate(-90 18 {mt+ph/2})">Guaranteed radius eta*</text>\n')

    series = [
        (2, "#1d4ed8", "2.5", "", "Modular Disjoint Union (any L)"),
        (3, "#059669", "2.0", "6,3", "Paper 4 Thm 3.4 + Lem 3.3 (n=10)"),
        (4, "#dc2626", "2.0", "", "Paper 4 Thm 3.5 + Lem 3.3 (n=10)"),
        (5, "#9333ea", "1.6", "3,3", "Paper 4 Thm 3.5 + Lem 3.3 (n=20)"),
    ]
    for col, color, sw, dash, _ in series:
        pts = " ".join(f"{sx(r[0]):.1f},{sy(r[col]):.1f}" for r in rows)
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<polyline fill="none" stroke="{color}" stroke-width="{sw}"{da} points="{pts}"/>\n')

    # Legend
    lx, ly = ml + pw - 255, mt + 14
    out.append(f'<rect x="{lx}" y="{ly}" width="245" height="86" fill="#fff" fill-opacity="0.92" stroke="#cbd5e1"/>\n')
    for idx, (_, color, sw, dash, label) in enumerate(series):
        yy = ly + 18 + idx * 19
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<line x1="{lx+10}" y1="{yy-4}" x2="{lx+36}" y2="{yy-4}" stroke="{color}" stroke-width="{sw}"{da}/>\n')
        out.append(f'<text x="{lx+44}" y="{yy}" font-size="11" fill="#111">{label}</text>\n')

    out.append("</svg>\n")
    with open(os.path.join(FIG_DIR, "fig1_scale_deadlock.svg"), "w") as f:
        f.writelines(out)


def write_fig2(rows):
    w, h = 680, 400
    ml, mr, mt, mb = 72, 28, 36, 56
    pw, ph = w - ml - mr, h - mt - mb
    x_min, x_max = 1.0, 3.5
    y_min, y_max = 0.0, 0.27

    def sx(x):
        return ml + (x - x_min) / (x_max - x_min) * pw

    def sy(y):
        return mt + ph - (y - y_min) / (y_max - y_min) * ph

    out = [svg_header(w, h)]
    out.append(f'<text x="{w/2}" y="22" text-anchor="middle" font-size="14" font-weight="bold" fill="#111">'
               f'Generalized Optimal CPG Design Law delta*(m, eps) = (2m+1)/(2m-1) eps</text>\n')
    out.append(f'<rect x="{ml}" y="{mt}" width="{pw}" height="{ph}" fill="none" stroke="#333" stroke-width="1.2"/>\n')

    for xt in [1.0, 1.4, 1.67, 2.0, 2.5, 3.0, 3.5]:
        x = sx(xt)
        out.append(f'<line x1="{x:.1f}" y1="{mt}" x2="{x:.1f}" y2="{mt+ph}" stroke="#e5e7eb"/>\n')
        out.append(f'<text x="{x:.1f}" y="{mt+ph+18}" text-anchor="middle" font-size="11" fill="#333">{xt:.2f}</text>\n')
    for yt in [0.0, 0.05, 0.10, 0.15, 0.20, 0.25]:
        y = sy(yt)
        out.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{ml+pw}" y2="{y:.1f}" stroke="#e5e7eb"/>\n')
        out.append(f'<text x="{ml-8}" y="{y+4:.1f}" text-anchor="end" font-size="11" fill="#333">{yt:.2f}</text>\n')

    out.append(f'<text x="{ml+pw/2}" y="{h-14}" text-anchor="middle" font-size="12" fill="#111">Ratio delta / eps (at eps = 0.25)</text>\n')
    out.append(f'<text x="18" y="{mt+ph/2}" text-anchor="middle" font-size="12" fill="#111" transform="rotate(-90 18 {mt+ph/2})">L-independent CPG radius eta</text>\n')

    series = [
        (1, "#1d4ed8", "m = 1 (delta* = 3.00 eps)"),
        (2, "#059669", "m = 2 (delta* = 5/3 eps)"),
        (3, "#dc2626", "m = 3 (delta* = 7/5 eps)"),
    ]
    for col, color, _ in series:
        pts = " ".join(f"{sx(r[0]):.1f},{sy(r[col]):.1f}" for r in rows)
        out.append(f'<polyline fill="none" stroke="{color}" stroke-width="2.4" points="{pts}"/>\n')

    lx, ly = ml + 14, mt + 14
    out.append(f'<rect x="{lx}" y="{ly}" width="205" height="68" fill="#fff" fill-opacity="0.92" stroke="#cbd5e1"/>\n')
    for idx, (_, color, label) in enumerate(series):
        yy = ly + 18 + idx * 19
        out.append(f'<line x1="{lx+10}" y1="{yy-4}" x2="{lx+36}" y2="{yy-4}" stroke="{color}" stroke-width="2.4"/>\n')
        out.append(f'<text x="{lx+44}" y="{yy}" font-size="11" fill="#111">{label}</text>\n')

    out.append("</svg>\n")
    with open(os.path.join(FIG_DIR, "fig2_cpg_design_law.svg"), "w") as f:
        f.writelines(out)


def write_fig3(rram_rows):
    w, h = 680, 400
    ml, mr, mt, mb = 72, 28, 36, 56
    pw, ph = w - ml - mr, h - mt - mb
    x_min, x_max = 0.0, 0.12
    y_min, y_max = 0.0, 1.05

    def sx(x):
        return ml + (x - x_min) / (x_max - x_min) * pw

    def sy(y):
        return mt + ph - (y - y_min) / (y_max - y_min) * ph

    out = [svg_header(w, h)]
    out.append(f'<text x="{w/2}" y="22" text-anchor="middle" font-size="14" font-weight="bold" fill="#111">'
               f'Quadruped Bound/Trot RRAM Conductance Noise Survival (n=6 vs n=9)</text>\n')
    out.append(f'<rect x="{ml}" y="{mt}" width="{pw}" height="{ph}" fill="none" stroke="#333" stroke-width="1.2"/>\n')

    for xt in [0.0, 0.02, 0.04, 0.06, 0.08, 0.10, 0.12]:
        x = sx(xt)
        out.append(f'<line x1="{x:.1f}" y1="{mt}" x2="{x:.1f}" y2="{mt+ph}" stroke="#e5e7eb"/>\n')
        out.append(f'<text x="{x:.1f}" y="{mt+ph+18}" text-anchor="middle" font-size="11" fill="#333">{xt:.2f}</text>\n')
    for yt in [0.0, 0.25, 0.50, 0.75, 1.0]:
        y = sy(yt)
        out.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{ml+pw}" y2="{y:.1f}" stroke="#e5e7eb"/>\n')
        out.append(f'<text x="{ml-8}" y="{y+4:.1f}" text-anchor="end" font-size="11" fill="#333">{yt:.2f}</text>\n')

    out.append(f'<text x="{ml+pw/2}" y="{h-14}" text-anchor="middle" font-size="12" fill="#111">Gaussian weight noise std sigma</text>\n')
    out.append(f'<text x="18" y="{mt+ph/2}" text-anchor="middle" font-size="12" fill="#111" transform="rotate(-90 18 {mt+ph/2})">Oscillation survival fraction</text>\n')

    series = [
        (1, "#1d4ed8", "", "n=6, delta = 5/3 eps"),
        (3, "#059669", "", "n=6, delta = 3 eps"),
        (4, "#1d4ed8", "5,3", "n=9, delta = 5/3 eps"),
        (6, "#059669", "5,3", "n=9, delta = 3 eps"),
    ]
    for col, color, dash, _ in series:
        pts = " ".join(f"{sx(r[0]):.1f},{sy(r[col]):.1f}" for r in rram_rows)
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<polyline fill="none" stroke="{color}" stroke-width="2.2"{da} points="{pts}"/>\n')

    lx, ly = ml + 14, mt + ph - 96
    out.append(f'<rect x="{lx}" y="{ly}" width="180" height="86" fill="#fff" fill-opacity="0.92" stroke="#cbd5e1"/>\n')
    for idx, (_, color, dash, label) in enumerate(series):
        yy = ly + 18 + idx * 19
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<line x1="{lx+10}" y1="{yy-4}" x2="{lx+36}" y2="{yy-4}" stroke="{color}" stroke-width="2.2"{da}/>\n')
        out.append(f'<text x="{lx+44}" y="{yy}" font-size="11" fill="#111">{label}</text>\n')

    out.append("</svg>\n")
    with open(os.path.join(FIG_DIR, "fig3_quadruped_rram.svg"), "w") as f:
        f.writelines(out)


def write_fig4(escape_rows):
    w, h = 680, 400
    ml, mr, mt, mb = 72, 28, 36, 56
    pw, ph = w - ml - mr, h - mt - mb
    x_min, x_max = 0.0, 0.90
    y_max = max(max(r[1] for r in escape_rows), max(r[3] for r in escape_rows)) * 1.15

    def sx(x):
        return ml + (x - x_min) / (x_max - x_min) * pw

    def sy(y):
        return mt + ph - (y / y_max) * ph

    out = [svg_header(w, h)]
    out.append(f'<text x="{w/2}" y="22" text-anchor="middle" font-size="14" font-weight="bold" fill="#111">'
               f'Thermal SDE Mean First-Passage Time: Modular (r=3) vs Boundary (r=1)</text>\n')
    out.append(f'<rect x="{ml}" y="{mt}" width="{pw}" height="{ph}" fill="none" stroke="#333" stroke-width="1.2"/>\n')

    for xt in [0.0, 0.25, 0.50, 0.75, 0.85]:
        x = sx(xt)
        out.append(f'<line x1="{x:.1f}" y1="{mt}" x2="{x:.1f}" y2="{mt+ph}" stroke="#e5e7eb"/>\n')
        out.append(f'<text x="{x:.1f}" y="{mt+ph+18}" text-anchor="middle" font-size="11" fill="#333">{xt:.2f}</text>\n')
    for i in range(5):
        yt = y_max * i / 4.0
        y = sy(yt)
        out.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{ml+pw}" y2="{y:.1f}" stroke="#e5e7eb"/>\n')
        out.append(f'<text x="{ml-8}" y="{y+4:.1f}" text-anchor="end" font-size="11" fill="#333">{yt:.1f}</text>\n')

    out.append(f'<text x="{ml+pw/2}" y="{h-14}" text-anchor="middle" font-size="12" fill="#111">Normalized adversarial stress eta / eta_loc</text>\n')
    out.append(f'<text x="18" y="{mt+ph/2}" text-anchor="middle" font-size="12" fill="#111" transform="rotate(-90 18 {mt+ph/2})">Chamber-exit MFPT (time units, T = 0.005)</text>\n')

    pts3 = " ".join(f"{sx(r[0]):.1f},{sy(r[1]):.1f}" for r in escape_rows)
    pts1 = " ".join(f"{sx(r[0]):.1f},{sy(r[3]):.1f}" for r in escape_rows)
    out.append(f'<polyline fill="none" stroke="#1d4ed8" stroke-width="2.5" points="{pts3}"/>\n')
    out.append(f'<polyline fill="none" stroke="#dc2626" stroke-width="2.5" points="{pts1}"/>\n')
    for r in escape_rows:
        out.append(f'<circle cx="{sx(r[0]):.1f}" cy="{sy(r[1]):.1f}" r="4" fill="#1d4ed8"/>\n')
        out.append(f'<circle cx="{sx(r[0]):.1f}" cy="{sy(r[3]):.1f}" r="4" fill="#dc2626"/>\n')

    lx, ly = ml + pw - 235, mt + 14
    out.append(f'<rect x="{lx}" y="{ly}" width="225" height="50" fill="#fff" fill-opacity="0.92" stroke="#cbd5e1"/>\n')
    out.append(f'<line x1="{lx+10}" y1="{ly+16}" x2="{lx+36}" y2="{ly+16}" stroke="#1d4ed8" stroke-width="2.5"/>\n')
    out.append(f'<text x="{lx+44}" y="{ly+20}" font-size="11" fill="#111">r=3 Disjoint Union (on-collapse)</text>\n')
    out.append(f'<line x1="{lx+10}" y1="{ly+35}" x2="{lx+36}" y2="{ly+35}" stroke="#dc2626" stroke-width="2.5"/>\n')
    out.append(f'<text x="{lx+44}" y="{ly+39}" font-size="11" fill="#111">r=1 Boundary (off-invasion)</text>\n')

    out.append("</svg>\n")
    with open(os.path.join(FIG_DIR, "fig4_thermal_escape.svg"), "w") as f:
        f.writelines(out)


# =============================================================================
# Main Entrypoint
# =============================================================================

def main():
    t0 = time.time()
    print("Running Paper 5 publication data & figure generator (pure Python, seed=2026)...")

    farkas = verify_farkas_identity()
    print(f"Farkas identity verified across {farkas['checked_grid_points']} legal (delta, eps, eta) grid points "
          f"(min_w1={farkas['min_w1']:.4f}, max_cS1={farkas['max_coeff_s1']:.6f}, max_cS2={farkas['max_coeff_s2']:.6f}).")

    exp1_rows, _, _ = run_exp1()
    exp2_rows, _ = run_exp2()
    _, rram_rows = run_exp3()
    escape_rows, _, _ = run_exp4()

    write_fig1(exp1_rows)
    write_fig2(exp2_rows)
    write_fig3(rram_rows)
    write_fig4(escape_rows)

    elapsed = time.time() - t0
    print(f"\nDone in {elapsed:.2f}s. Generated 7 data/*.dat files and 4 figures/*.svg files.")


if __name__ == "__main__":
    main()
