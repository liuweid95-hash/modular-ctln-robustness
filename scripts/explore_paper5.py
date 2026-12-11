"""
Paper 5 Pure-Python Numerical Exploration Script (stdlib only, zero external deps):
- Module A: Modular Disjoint Union (Model 1) - tightness of c2 bound vs adversarial eta_emp,
            plus asymmetric cross-module bias check for spurious limit cycles.
- Module B: Modular Cyclic Union (Model 2) - L-independence on CU(K_2,...,K_2) and
            Quadruped Bound/Trot CU(K_2,K_1,K_2,K_1), plus optimal delta/eps ratio.
- Module C: Thermal Noise SDE Escape Benchmark - verifying whether deterministic two-phase
            boundaries (on-neuron collapse at r=3 vs off-neuron invasion at r=1) dominate
            stochastic escape exits and MFPT scaling.
"""

import math
import random
import time
from itertools import combinations

random.seed(42)


# =============================================================================
# Pure-Python Linear Algebra (Gaussian elimination + Hessenberg + Francis QR)
# =============================================================================

def solve_linear(A_in, b_in):
    """Solve Ax = b using Gaussian elimination with partial pivoting. Returns x or None."""
    n = len(b_in)
    A = [row[:] for row in A_in]
    b = b_in[:]
    for col in range(n):
        piv = col
        max_val = abs(A[col][col])
        for r in range(col + 1, n):
            v = abs(A[r][col])
            if v > max_val:
                max_val = v
                piv = r
        if max_val < 1e-14:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            b[col], b[piv] = b[piv], b[col]
        diag = A[col][col]
        for r in range(col + 1, n):
            f = A[r][col] / diag
            if f != 0.0:
                A[r][col] = 0.0
                row_c = A[col]
                row_r = A[r]
                for c in range(col + 1, n):
                    row_r[c] -= f * row_c[c]
                b[r] -= f * b[col]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = b[r]
        row_r = A[r]
        for c in range(r + 1, n):
            s -= row_r[c] * x[c]
        x[r] = s / row_r[r]
    return x


def to_hessenberg(A_in):
    """Reduce real square matrix to upper Hessenberg form via Householder reflections."""
    n = len(A_in)
    H = [row[:] for row in A_in]
    for k in range(n - 2):
        # Compute Householder vector for H[k+1:n, k]
        norm_sq = 0.0
        for i in range(k + 1, n):
            norm_sq += H[i][k] * H[i][k]
        if norm_sq < 1e-30:
            continue
        norm = math.sqrt(norm_sq)
        alpha = -norm if H[k + 1][k] >= 0.0 else norm
        v = [0.0] * (n - k - 1)
        v[0] = H[k + 1][k] - alpha
        for i in range(1, n - k - 1):
            v[i] = H[k + 1 + i][k]
        v_norm_sq = sum(x * x for x in v)
        if v_norm_sq < 1e-30:
            continue
        beta = 2.0 / v_norm_sq
        # Left multiply: H[k+1:n, k:n] -= beta * v * (v^T H[k+1:n, k:n])
        for j in range(k, n):
            dot = 0.0
            for i in range(n - k - 1):
                dot += v[i] * H[k + 1 + i][j]
            s = beta * dot
            for i in range(n - k - 1):
                H[k + 1 + i][j] -= s * v[i]
        # Right multiply: H[0:n, k+1:n] -= beta * (H[0:n, k+1:n] v) * v^T
        for i in range(n):
            row_i = H[i]
            dot = 0.0
            for j in range(n - k - 1):
                dot += row_i[k + 1 + j] * v[j]
            s = beta * dot
            for j in range(n - k - 1):
                row_i[k + 1 + j] -= s * v[j]
    return H


def eig_real_parts(A_in, max_iter=60):
    """
    Compute real parts of all eigenvalues of a real square matrix via
    Hessenberg reduction + Francis double-shift QR algorithm.
    """
    n = len(A_in)
    if n == 1:
        return [A_in[0][0]]
    if n == 2:
        a, b = A_in[0][0], A_in[0][1]
        c, d = A_in[1][0], A_in[1][1]
        tr = a + d
        det = a * d - b * c
        disc = tr * tr - 4.0 * det
        if disc >= 0.0:
            sq = math.sqrt(disc)
            return [0.5 * (tr + sq), 0.5 * (tr - sq)]
        else:
            return [0.5 * tr, 0.5 * tr]

    H = to_hessenberg(A_in)
    re_parts = []
    eps_tol = 1e-12
    m = n  # active submatrix size [0..m-1]
    iters = 0

    while m > 0:
        if m == 1:
            re_parts.append(H[0][0])
            break
        if m == 2:
            a, b = H[0][0], H[0][1]
            c, d = H[1][0], H[1][1]
            tr = a + d
            det = a * d - b * c
            disc = tr * tr - 4.0 * det
            if disc >= 0.0:
                sq = math.sqrt(disc)
                re_parts.extend([0.5 * (tr + sq), 0.5 * (tr - sq)])
            else:
                re_parts.extend([0.5 * tr, 0.5 * tr])
            break

        # Check deflation at bottom
        if abs(H[m - 1][m - 2]) <= eps_tol * (abs(H[m - 2][m - 2]) + abs(H[m - 1][m - 1]) + 1e-15):
            re_parts.append(H[m - 1][m - 1])
            m -= 1
            iters = 0
            continue

        if m >= 3 and abs(H[m - 2][m - 3]) <= eps_tol * (abs(H[m - 3][m - 3]) + abs(H[m - 2][m - 2]) + 1e-15):
            a, b = H[m - 2][m - 2], H[m - 2][m - 1]
            c, d = H[m - 1][m - 2], H[m - 1][m - 1]
            tr = a + d
            det = a * d - b * c
            disc = tr * tr - 4.0 * det
            if disc >= 0.0:
                sq = math.sqrt(disc)
                re_parts.extend([0.5 * (tr + sq), 0.5 * (tr - sq)])
            else:
                re_parts.extend([0.5 * tr, 0.5 * tr])
            m -= 2
            iters = 0
            continue

        iters += 1
        if iters > max_iter * n:
            # Fallback: extract diagonal / 2x2 blocks
            for idx in range(m):
                re_parts.append(H[idx][idx])
            break

        # Find active top l
        l = m - 1
        while l > 0:
            if abs(H[l][l - 1]) <= eps_tol * (abs(H[l - 1][l - 1]) + abs(H[l][l]) + 1e-15):
                H[l][l - 1] = 0.0
                break
            l -= 1

        # Francis double shift from bottom 2x2
        if iters % 15 == 0:
            # Exceptional shift to break symmetry/cycling
            s = abs(H[m - 1][m - 2]) + abs(H[m - 2][m - 3])
            t = 0.5625 * s * s
            s = 1.5 * s
        else:
            s = H[m - 2][m - 2] + H[m - 1][m - 1]
            t = H[m - 2][m - 2] * H[m - 1][m - 1] - H[m - 2][m - 1] * H[m - 1][m - 2]

        # First column of (H - sI)*H + tI in active block [l..m-1]
        x = H[l][l] * H[l][l] + H[l][l + 1] * H[l + 1][l] - s * H[l][l] + t
        y = H[l + 1][l] * (H[l][l] + H[l + 1][l + 1] - s)
        z = H[l + 1][l] * H[l + 2][l + 1] if l + 2 < m else 0.0

        for k in range(l, m - 1):
            # Apply Householder of size 3 (or 2 at k = m-2) to [k, k+1, k+2]
            if k < m - 2:
                vec = [x, y, z]
                sz = 3
            else:
                vec = [x, y]
                sz = 2
            norm = math.sqrt(sum(v * v for v in vec))
            if norm > 1e-30:
                if vec[0] >= 0.0:
                    vec[0] += norm
                else:
                    vec[0] -= norm
                v2 = sum(v * v for v in vec)
                if v2 > 1e-30:
                    beta = 2.0 / v2
                    # Left multiply rows k..k+sz-1, cols max(l, k-1)..m-1
                    c_start = max(l, k - 1)
                    for j in range(c_start, m):
                        dot = sum(vec[r] * H[k + r][j] for r in range(sz))
                        fac = beta * dot
                        for r in range(sz):
                            H[k + r][j] -= fac * vec[r]
                    # Right multiply rows 0..min(m-1, k+sz), cols k..k+sz-1
                    r_end = min(m, k + sz + 1)
                    for i in range(0, r_end):
                        row_i = H[i]
                        dot = sum(row_i[k + c] * vec[c] for c in range(sz))
                        fac = beta * dot
                        for c in range(sz):
                            row_i[k + c] -= fac * vec[c]
            # Next bulge column
            if k + 1 < m - 1:
                x = H[k + 1][k]
                y = H[k + 2][k]
                z = H[k + 3][k] if k + 3 < m else 0.0
    return re_parts


def self_test_eig():
    """Verify eig_real_parts against known C_3 circulant eigenvalues from Paper 4."""
    eps, delta, eta = 0.25, 0.50, 0.10
    # C_3 with uniform +eta: Re(lambda_2,3) = eta - (delta - eps)/2 = 0.10 - 0.125 = -0.025
    A = [
        [1.0, 1.0 + delta - eta, 1.0 - eps - eta],
        [1.0 - eps - eta, 1.0, 1.0 + delta - eta],
        [1.0 + delta - eta, 1.0 - eps - eta, 1.0],
    ]
    re = sorted(eig_real_parts(A))
    assert abs(re[0] - (-0.025)) < 1e-9, f"Eig test failed: {re}"
    assert abs(re[1] - (-0.025)) < 1e-9, f"Eig test failed: {re}"


# =============================================================================
# Core CTLN utilities
# =============================================================================

def build_W(adj, eps, delta):
    n = len(adj)
    W = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                W[i][j] = (-1.0 + eps) if adj[i][j] else (-1.0 - delta)
    return W


def build_disjoint_union_cliques(L, k):
    n = L * k
    adj = [[0] * n for _ in range(n)]
    for a in range(L):
        s, e = a * k, (a + 1) * k
        for i in range(s, e):
            for j in range(s, e):
                if i != j:
                    adj[i][j] = 1
    return adj


def build_cyclic_union_cliques(sizes):
    L = len(sizes)
    offsets = [0]
    for sz in sizes:
        offsets.append(offsets[-1] + sz)
    n = offsets[-1]
    adj = [[0] * n for _ in range(n)]
    for a in range(L):
        sa, ea = offsets[a], offsets[a + 1]
        for i in range(sa, ea):
            for j in range(sa, ea):
                if i != j:
                    adj[i][j] = 1
        b = (a + 1) % L
        sb, eb = offsets[b], offsets[b + 1]
        for i in range(sb, eb):
            for j in range(sa, ea):
                adj[i][j] = 1
    return adj


def eta_cross_theory(k, eps, delta):
    c = (k + 1) / 4.0
    P0 = (delta + eps) * (1.0 - eps) - c * eps * (2.0 - eps)
    if P0 <= 0.0:
        return 0.0
    B = 2.0 * c * (1.0 - eps) + delta + eps
    disc = B * B - 4.0 * c * P0
    return (B - math.sqrt(max(0.0, disc))) / (2.0 * c)


def eta_pos_theory(k, eps):
    return eps / (2.0 * k - 3.0)


def check_stable_fp(W_tilde, sigma, tol=1e-9):
    n = len(W_tilde)
    d = len(sigma)
    A_sub = [[(1.0 if r == c else 0.0) - W_tilde[sigma[r]][sigma[c]] for c in range(d)] for r in range(d)]
    re_eigs = eig_real_parts(A_sub)
    min_re = min(re_eigs)
    if min_re <= tol:
        return False, False, min_re, -1e9, 1e9
    x_sub = solve_linear(A_sub, [1.0] * d)
    if x_sub is None:
        return False, False, min_re, -1e9, 1e9
    min_x = min(x_sub)
    if min_x <= tol:
        return False, True, min_re, min_x, 1e9
    sig_set = set(sigma)
    max_h = -1e9
    for i in range(n):
        if i not in sig_set:
            h = 1.0 + sum(W_tilde[i][sigma[c]] * x_sub[c] for c in range(d))
            if h > max_h:
                max_h = h
    return (max_h < -tol), True, min_re, min_x, max_h


# =============================================================================
# Module A: Model 1 (Disjoint Union) Tightness & Spurious Limit Cycle Check
# =============================================================================

def adversarial_stabilize_subset(W_sub, eta, n_restarts=35, n_steps=90):
    d = len(W_sub)
    A0 = [[(1.0 if i == j else 0.0) - W_sub[i][j] for j in range(d)] for i in range(d)]

    def eval_dW(dW):
        A = [[A0[i][j] - dW[i][j] for j in range(d)] for i in range(d)]
        min_re = min(eig_real_parts(A))
        min_x = -1.0
        if min_re > 1e-8:
            x = solve_linear(A, [1.0] * d)
            if x is not None:
                min_x = min(x)
        return min_re, min_x

    seeds = []
    # 1. Uniform +eta
    seeds.append([[0.0 if i == j else eta for j in range(d)] for i in range(d)])
    # 2. Cross-block +eta, intra-block -eta
    seeds.append([
        [0.0 if i == j else (eta if W_sub[i][j] < -1.0 else -eta) for j in range(d)]
        for i in range(d)
    ])
    # 3. Skew-symmetric on cross-block (+eta upper, -eta lower)
    seeds.append([
        [0.0 if i == j else ((eta if i < j else -eta) if W_sub[i][j] < -1.0 else 0.0) for j in range(d)]
        for i in range(d)
    ])
    # 4. Skew-symmetric on cross-block + uniform +eta on intra-block
    seeds.append([
        [0.0 if i == j else ((eta if i < j else -eta) if W_sub[i][j] < -1.0 else eta) for j in range(d)]
        for i in range(d)
    ])
    # 5. Random corner & uniform seeds
    for _ in range(n_restarts):
        if random.random() < 0.5:
            seeds.append([[0.0 if i == j else random.choice([-eta, eta]) for j in range(d)] for i in range(d)])
        else:
            seeds.append([[0.0 if i == j else random.uniform(-eta, eta) for j in range(d)] for i in range(d)])

    best_re = -1e9
    best_dW = None
    best_mx = -1.0
    for dW in seeds:
        re, mx = eval_dW(dW)
        if re > best_re:
            best_re, best_mx, best_dW = re, mx, dW
        if re > 1e-7 and mx > 1e-7:
            return True, re, mx

    cur = [row[:] for row in best_dW]
    cur_re = best_re
    step = eta
    for it in range(n_steps):
        if it > 0 and it % 30 == 0:
            step *= 0.5
        cand = [row[:] for row in cur]
        if random.random() < 0.5:
            i = random.randrange(d)
            j = random.randrange(d)
            if i == j:
                continue
            val = cand[i][j] + random.choice([-1.0, 1.0]) * step
            cand[i][j] = max(-eta, min(eta, val))
        else:
            for i in range(d):
                for j in range(d):
                    if i != j:
                        val = cand[i][j] + random.gauss(0.0, step * 0.25)
                        cand[i][j] = max(-eta, min(eta, val))
        re, mx = eval_dW(cand)
        if re > cur_re:
            cur, cur_re = cand, re
            if re > best_re:
                best_re, best_mx = re, mx
            if re > 1e-7 and mx > 1e-7:
                return True, re, mx

    return (best_re > 1e-7 and best_mx > 1e-7), best_re, best_mx


def find_emp_eta(W_sub, eta_hi=0.55, tol=0.004):
    ok_hi, _, _ = adversarial_stabilize_subset(W_sub, eta_hi, n_restarts=45, n_steps=100)
    if not ok_hi:
        return float("inf")
    lo, hi = 0.0, eta_hi
    for _ in range(9):
        mid = 0.5 * (lo + hi)
        ok, _, _ = adversarial_stabilize_subset(W_sub, mid, n_restarts=30, n_steps=70)
        if ok:
            hi = mid
        else:
            lo = mid
        if hi - lo < tol:
            break
    return hi


def rk4_ctln(W_tilde, x0, T_end=90.0, dt=0.05):
    n = len(x0)
    steps = int(T_end / dt)
    x = x0[:]
    tail_start = int(0.75 * steps)
    min_tail = [1e9] * n
    max_tail = [-1e9] * n

    def f(v):
        out = [0.0] * n
        for i in range(n):
            row = W_tilde[i]
            s = 1.0
            for j in range(n):
                s += row[j] * v[j]
            out[i] = -v[i] + (s if s > 0.0 else 0.0)
        return out

    for s in range(steps):
        k1 = f(x)
        x1 = [x[i] + 0.5 * dt * k1[i] for i in range(n)]
        k2 = f(x1)
        x2 = [x[i] + 0.5 * dt * k2[i] for i in range(n)]
        k3 = f(x2)
        x3 = [x[i] + dt * k3[i] for i in range(n)]
        k4 = f(x3)
        x = [x[i] + (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]) for i in range(n)]
        if s >= tail_start:
            for i in range(n):
                if x[i] < min_tail[i]:
                    min_tail[i] = x[i]
                if x[i] > max_tail[i]:
                    max_tail[i] = x[i]
    amp = max(max_tail[i] - min_tail[i] for i in range(n))
    return x, amp


def run_module_A():
    print("=" * 80)
    print("MODULE A: Model 1 (Disjoint Union) Tightness (Trap 1) & Spurious Cycles (Trap 3)")
    print("=" * 80)
    delta = 0.50
    print(f"Fixed delta = {delta:.2f}, eps = delta / (q + delta)\n")
    print(f"{'k':>2} {'q':>4} {'eps':>6} | {'eta_pos':>8} {'eta_c2':>8} | "
          f"{'K_k+v':>8} {'K_k+K_k':>8} {'3xK_k':>8} | {'gap_ratio':>9}")
    print("-" * 80)

    for k in [3, 4, 5]:
        for q in [1.5, 2.0, 3.0]:
            eps = delta / (q + delta)
            epos = eta_pos_theory(k, eps)
            ec2 = eta_cross_theory(k, eps, delta)

            adj1 = [[0] * (k + 1) for _ in range(k + 1)]
            for i in range(k):
                for j in range(k):
                    if i != j:
                        adj1[i][j] = 1
            W1 = build_W(adj1, eps, delta)
            W2 = build_W(build_disjoint_union_cliques(2, k), eps, delta)
            W3 = build_W(build_disjoint_union_cliques(3, k), eps, delta)

            e1 = find_emp_eta(W1, eta_hi=0.55)
            e2 = find_emp_eta(W2, eta_hi=0.55)
            e3 = find_emp_eta(W3, eta_hi=0.55)
            emin = min(e1, e2, e3)
            ratio_str = f"{emin/ec2:8.2f}x" if ec2 > 1e-6 else "   c2=0  "
            print(f"{k:2d} {q:4.1f} {eps:6.4f} | {epos:8.4f} {ec2:8.4f} | "
                  f"{e1:8.4f} {e2:8.4f} {e3:8.4f} | {ratio_str}")

    print("\n--- Trap 3: Asymmetric Cyclic Cross-Module Bias on G = K_3 + K_3 + K_3 (n=9) ---")
    eps, delta = 0.25, 0.50
    W0 = build_W(build_disjoint_union_cliques(3, 3), eps, delta)
    bias = [[0.0] * 9 for _ in range(9)]
    for a in range(3):
        b = (a + 1) % 3
        for i in range(b * 3, (b + 1) * 3):
            for j in range(a * 3, (a + 1) * 3):
                bias[i][j] = +1.0
        for i in range(a * 3, (a + 1) * 3):
            for j in range(b * 3, (b + 1) * 3):
                bias[i][j] = -1.0

    print(f"Theory: eta_pos(3) = {eta_pos_theory(3, eps):.4f}, eta_cross(3) = {eta_cross_theory(3, eps, delta):.4f}")
    print(f"{'eta':>6} | {'conv_clique':>12} {'spurious_osc':>13} {'other_fp':>10} {'max_tail_amp':>13}")
    for eta in [0.04, 0.06, 0.08, 0.12, 0.18, 0.25, 0.35]:
        W_t = [[W0[i][j] + eta * bias[i][j] for j in range(9)] for i in range(9)]
        n_trials = 25
        conv_clique, spurious_osc, other_fp = 0, 0, 0
        max_amp_all = 0.0
        for _ in range(n_trials):
            x0 = [random.random() for _ in range(9)]
            xf, amp = rk4_ctln(W_t, x0, T_end=90.0, dt=0.05)
            if amp > max_amp_all:
                max_amp_all = amp
            if amp > 0.02:
                spurious_osc += 1
            else:
                supp = tuple(i for i in range(9) if xf[i] > 1e-3)
                if supp in [(0, 1, 2), (3, 4, 5), (6, 7, 8)]:
                    conv_clique += 1
                else:
                    other_fp += 1
        print(f"{eta:6.2f} | {conv_clique:12d} {spurious_osc:13d} {other_fp:10d} {max_amp_all:13.4f}")


# =============================================================================
# Module B: Model 2 (Cyclic Union) L-Independence & Optimal delta/eps Ratio
# =============================================================================

def cyclic_union_lockup_eta(sizes, eps, delta, mode="uniform_plus"):
    adj = build_cyclic_union_cliques(sizes)
    n = len(adj)
    W0 = build_W(adj, eps, delta)

    def has_any_stable_fp(eta):
        if mode == "uniform_plus":
            W_t = [[W0[i][j] + (0.0 if i == j else eta) for j in range(n)] for i in range(n)]
            for d in range(1, n + 1):
                for sigma in combinations(range(n), d):
                    ok, _, _, _, _ = check_stable_fp(W_t, sigma)
                    if ok:
                        return True, sigma
            return False, None
        elif mode == "targeted":
            for d in range(1, n + 1):
                for sigma in combinations(range(n), d):
                    sig_set = set(sigma)
                    W_t = [row[:] for row in W0]
                    for i in sigma:
                        for j in sigma:
                            if i != j:
                                W_t[i][j] += eta
                    for i in range(n):
                        if i not in sig_set:
                            for j in sigma:
                                W_t[i][j] -= eta
                    ok, _, _, _, _ = check_stable_fp(W_t, sigma)
                    if ok:
                        return True, sigma
            return False, None

    lo, hi = 0.0, min(0.80, 1.0 - eps + 0.1)
    ok_hi, witness = has_any_stable_fp(hi)
    if not ok_hi:
        return float("inf"), None
    for _ in range(10):
        mid = 0.5 * (lo + hi)
        ok, w = has_any_stable_fp(mid)
        if ok:
            hi, witness = mid, w
        else:
            lo = mid
    return hi, witness


def run_module_B():
    print("\n" + "=" * 80)
    print("MODULE B: Model 2 (Cyclic Union) L-Independence & Optimal delta/eps for m=2")
    print("=" * 80)
    eps = 0.25

    print("\n--- B1: L-independence across CU(K_2, ..., K_2) and Bound/Trot CU(2,1,2,1) ---")
    print(f"Fixed eps = {eps:.2f}; comparing delta = 2*eps (0.50), 3*eps (0.75), 4*eps (1.00)")
    configs = [
        ("Bound(2,1,2,1)", [2, 1, 2, 1]),
        ("CU(K2) L=3 (n=6)", [2, 2, 2]),
        ("CU(K2) L=4 (n=8)", [2, 2, 2, 2]),
        ("CU(K2) L=5 (n=10)", [2, 2, 2, 2, 2]),
    ]
    print(f"{'Architecture':<18} | {'d=2e (unif)':>11} {'d=2e (targ)':>11} | "
          f"{'d=3e (unif)':>11} {'d=3e (targ)':>11} | {'d=4e (targ)':>11} {'witness (d=3e targ)'}")
    print("-" * 96)
    for name, sizes in configs:
        u2, _ = cyclic_union_lockup_eta(sizes, eps, 2 * eps, "uniform_plus")
        t2, _ = cyclic_union_lockup_eta(sizes, eps, 2 * eps, "targeted")
        u3, _ = cyclic_union_lockup_eta(sizes, eps, 3 * eps, "uniform_plus")
        t3, w3 = cyclic_union_lockup_eta(sizes, eps, 3 * eps, "targeted")
        t4, _ = cyclic_union_lockup_eta(sizes, eps, 4 * eps, "targeted")
        print(f"{name:<18} | {u2:11.4f} {t2:11.4f} | {u3:11.4f} {t3:11.4f} | {t4:11.4f}  {w3}")

    print("\n--- B2: Optimal delta/eps Scan for m=2 on CU(2,2,2) and Bound(2,1,2,1) ---")
    print(f"Note: Single-module target bound for m=2 is eps/(2m-1) = eps/3 = {eps/3:.4f}")
    print(f"{'delta/eps':>9} {'delta':>6} | {'CU(2,2,2) unif':>14} {'CU(2,2,2) targ':>14} {'witness':<16} | "
          f"{'Bound targ':>10} {'witness_B':<14}")
    print("-" * 96)
    for ratio in [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0]:
        delta = ratio * eps
        u_cu, _ = cyclic_union_lockup_eta([2, 2, 2], eps, delta, "uniform_plus")
        t_cu, w_cu = cyclic_union_lockup_eta([2, 2, 2], eps, delta, "targeted")
        t_bd, w_bd = cyclic_union_lockup_eta([2, 1, 2, 1], eps, delta, "targeted")
        print(f"{ratio:9.1f} {delta:6.3f} | {u_cu:14.4f} {t_cu:14.4f} {str(w_cu):<16} | {t_bd:10.4f} {str(w_bd):<14}")


# =============================================================================
# Module C: Thermal Noise SDE Escape Benchmark (r=3 vs r=1)
# =============================================================================

def build_r1_graph():
    adj = [[0] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            if i != j:
                adj[i][j] = 1
    for i in range(3, 6):
        for j in range(3, 6):
            if i != j:
                adj[i][j] = 1
    adj[3][0] = 1
    adj[3][1] = 1
    return adj


def exact_adv_perturb_k3(r, eta):
    dW = [[0.0] * 6 for _ in range(6)]
    if r == 3:
        for j in [1, 2]:
            dW[0][j] = -eta
        for i in [1, 2]:
            for j in [0, 1, 2]:
                if i != j:
                    dW[i][j] = +eta
    elif r == 1:
        for j in [0, 1]:
            dW[2][j] = -eta
        for i in [0, 1]:
            for j in [0, 1, 2]:
                if i != j:
                    dW[i][j] = +eta
        for j in [0, 1, 2]:
            dW[3][j] = +eta
    return dW


def run_sde_escape(W_tilde, sigma, T_temp, n_trials=250, dt=0.015, max_time=25.0):
    n = len(W_tilde)
    d = len(sigma)
    off = [i for i in range(n) if i not in sigma]
    A_sub = [[(1.0 if r == c else 0.0) - W_tilde[sigma[r]][sigma[c]] for c in range(d)] for r in range(d)]
    x_sub = solve_linear(A_sub, [1.0] * d)
    x_star = [0.0] * n
    for idx, s_i in enumerate(sigma):
        x_star[s_i] = x_sub[idx]

    steps = int(max_time / dt)
    noise_scale = math.sqrt(2.0 * T_temp * dt)
    gauss = random.gauss

    n_on, n_off, n_cens = 0, 0, 0
    total_time = 0.0

    for _ in range(n_trials):
        x = x_star[:]
        escaped = False
        for s in range(1, steps + 1):
            # Compute drift and step
            x_new = [0.0] * n
            for i in range(n):
                row = W_tilde[i]
                inp = 1.0 + row[0]*x[0] + row[1]*x[1] + row[2]*x[2] + row[3]*x[3] + row[4]*x[4] + row[5]*x[5]
                drift = -x[i] + (inp if inp > 0.0 else 0.0)
                x_new[i] = x[i] + drift * dt + noise_scale * gauss(0.0, 1.0)
            x = x_new

            # Check on-neuron collapse
            on_hit = (x[0] <= 0.0) or (x[1] <= 0.0) or (x[2] <= 0.0)
            # Check off-neuron invasion
            off_hit = False
            for i in off:
                row = W_tilde[i]
                inp = 1.0 + row[0]*x[0] + row[1]*x[1] + row[2]*x[2] + row[3]*x[3] + row[4]*x[4] + row[5]*x[5]
                if inp >= 0.0:
                    off_hit = True
                    break
            if on_hit or off_hit:
                if on_hit and not off_hit:
                    n_on += 1
                elif off_hit and not on_hit:
                    n_off += 1
                else:
                    n_on += 1
                total_time += s * dt
                escaped = True
                break
        if not escaped:
            n_cens += 1
            total_time += max_time

    return n_on, n_off, n_cens, total_time / n_trials


def run_module_C():
    print("\n" + "=" * 80)
    print("MODULE C: Thermal Noise SDE Escape Exits (r=3 Disjoint Union vs r=1 Single-Layer)")
    print("=" * 80)
    eps, delta = 0.25, 0.50
    eta_loc_r3 = eta_pos_theory(3, eps)
    eta_loc_r1 = 0.044727

    W_r3 = build_W(build_disjoint_union_cliques(2, 3), eps, delta)
    W_r1 = build_W(build_r1_graph(), eps, delta)

    print(f"Parameters: eps={eps}, delta={delta}, k=3, n=6")
    print(f"  r=3 (Disjoint Union K3+K3): eta_loc = eta_pos = {eta_loc_r3:.4f} (Theory: ON-NEURON COLLAPSE)")
    print(f"  r=1 (Boundary Clique K3):   eta_loc = eta_off = {eta_loc_r1:.4f} (Theory: OFF-NEURON INVASION)\n")

    print(f"{'Case':<22} {'eta/eta_loc':>11} {'T':>7} | {'on_coll%':>9} {'off_inv%':>9} {'cens%':>7} | {'MFPT':>8}")
    print("-" * 82)
    for label, W0, r, eta_loc in [
        ("r=3 (Disjoint K3+K3)", W_r3, 3, eta_loc_r3),
        ("r=1 (Boundary K3)", W_r1, 1, eta_loc_r1),
    ]:
        for frac in [0.0, 0.5, 0.8]:
            eta = frac * eta_loc
            dW = exact_adv_perturb_k3(r, eta)
            W_t = [[W0[i][j] + dW[i][j] for j in range(6)] for i in range(6)]
            for T_temp in [0.002, 0.005, 0.010]:
                n_on, n_off, n_cens, mfpt = run_sde_escape(W_t, [0, 1, 2], T_temp, n_trials=250, dt=0.015, max_time=25.0)
                tot = n_on + n_off + n_cens
                print(f"{label:<22} {frac:11.1f} {T_temp:7.3f} | "
                      f"{100*n_on/tot:8.1f}% {100*n_off/tot:8.1f}% {100*n_cens/tot:6.1f}% | {mfpt:8.3f}")


if __name__ == "__main__":
    t0 = time.time()
    self_test_eig()
    run_module_A()
    run_module_B()
    run_module_C()
    print(f"\nTotal runtime: {time.time() - t0:.2f}s")
