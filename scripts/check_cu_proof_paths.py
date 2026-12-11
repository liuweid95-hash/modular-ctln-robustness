"""
Diagnostic script checking which algebraic proof path covers EVERY subset sigma
spanning s >= 3 modules with 3 <= d <= 4m-2 in CU(K_{m_1}, ..., K_{m_L}) for m=2
at the generalized optimal point delta = (5/3)*eps, eta = eps/3 (eps = 0.25).
"""
import math
from itertools import combinations, product
from explore_paper5 import build_cyclic_union_cliques, build_W, eig_real_parts


def eval_full_c2_bound(adj, sigma, eps, delta, eta):
    """
    Exact upper bound on c2(A_tilde_sigma / eps_hat) keeping BOTH the linear term
    and the quadratic bidirectional non-edge term -(delta+eps)^2 / eps_hat^2.
    If <= 0, then A_tilde_sigma is GUARANTEED not positive-stable!
    """
    eh = eps + eta
    th = (1.0 - eh) / eh
    d = len(sigma)
    total = 0.0
    for a in range(d):
        for b in range(a + 1, d):
            i, j = sigma[a], sigma[b]
            nij = 0 if adj[i][j] else 1
            nji = 0 if adj[j][i] else 1
            eij_min = (delta + eps) if nij else 0.0
            eji_min = (delta + eps) if nji else 0.0
            minor_ub = (1.0 + 2.0 * th) - (th / eh) * (eij_min + eji_min) - (eij_min * eji_min) / (eh * eh)
            total += minor_ub
    return total


def eval_cw_margin(adj, sigma, eps, delta, eta):
    """
    Collatz-Wielandt lower bound on min_i R_i(A_tilde_sigma) - d.
    If > 0, then rho(A_tilde_sigma) > tr(A_tilde_sigma), so GUARANTEED not positive-stable!
    """
    d = len(sigma)
    min_margin = 1e9
    for i in sigma:
        in_deg = sum(1 for j in sigma if j != i and adj[i][j])
        non_deg = (d - 1) - in_deg
        margin = non_deg * delta - in_deg * eps - (d - 1) * eta
        if margin < min_margin:
            min_margin = margin
    return min_margin


def run_diagnostic():
    eps = 0.25
    delta = (5.0 / 3.0) * eps  # Exact generalized optimal point delta*(2, eps) = (5/3)*eps
    eta = eps / 3.0 - 1e-9     # Just below the exact ceiling eps/3 = 0.083333

    print("=" * 88)
    print(f"ALGEBRAIC COVERAGE DIAGNOSTIC FOR m=2 AT EXACT OPTIMAL POINT:")
    print(f"eps = {eps:.4f}, delta = (5/3)*eps = {delta:.4f}, eta = eps/3 = {eta:.4f}")
    print("Note: For ALL d >= 7 (any L), Collatz-Wielandt already proves margin >= 0.")
    print("=" * 88)

    for L in [3, 4, 5, 6]:
        sizes = [2] * L
        adj = build_cyclic_union_cliques(sizes)
        n = 2 * L
        uncovered = []
        covered_by_cw = 0
        covered_by_c2 = 0
        total_s3 = 0

        # Canonical deduplication by module-count tuple (mod cyclic rotation)
        seen_patterns = set()
        for d in range(3, min(n, 6) + 1):
            for sigma in combinations(range(n), d):
                counts = tuple(sum(1 for x in sigma if 2 * a <= x < 2 * a + 2) for a in range(L))
                active_mods = sum(1 for c in counts if c > 0)
                if active_mods < 3:
                    continue
                # Canonical rotation
                canon = min(counts[r:] + counts[:r] for r in range(L))
                if canon in seen_patterns:
                    continue
                seen_patterns.add(canon)
                total_s3 += 1

                cw = eval_cw_margin(adj, sigma, eps, delta, eta)
                c2 = eval_full_c2_bound(adj, sigma, eps, delta, eta)
                if cw > 0:
                    covered_by_cw += 1
                elif c2 <= 0:
                    covered_by_c2 += 1
                else:
                    uncovered.append((canon, d, cw, c2))

        print(f"\n[L = {L}, n = {n}] Unique s>=3 patterns (3<=d<=6): {total_s3} | "
              f"CW: {covered_by_cw}, Full-c2: {covered_by_c2}, Remaining: {len(uncovered)}")
        for canon, d, cw, c2 in uncovered:
            print(f"   REMAINING pattern {canon} (d={d}): CW_margin={cw:+.4f}, full_c2={c2:+.4f}")


if __name__ == "__main__":
    run_diagnostic()
