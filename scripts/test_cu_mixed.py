"""
Focused probe on mixed subsets of CU(2,2,2) and CU(2,2,2,2) across delta/eps in [1.5, 2.0]
to identify whether ANY mixed subset binds before min(eps/(2m-1), (delta-eps)/2).
"""
import math
import random
from explore_paper5 import (
    build_cyclic_union_cliques,
    build_W,
    eig_real_parts,
    solve_linear,
    adversarial_stabilize_subset,
    find_emp_eta,
)

random.seed(123)

def extract_submatrix(W, idx):
    return [[W[i][j] for j in idx] for i in idx]

def run_mixed_probe():
    eps = 0.25
    print("=" * 84)
    print("MIXED SUBSET ADVERSARIAL PROBE ON CU(2,2,2) AND CU(2,2,2,2) (eps = 0.25)")
    print("Compare against: eps/(2m-1) = 0.0833, (delta-eps)/2")
    print("=" * 84)

    # CU(2,2,2): modules are {0,1}, {2,3}, {4,5}
    adj3 = build_cyclic_union_cliques([2, 2, 2])
    subsets_L3 = [
        ("(1,1,1) = C_3", [0, 2, 4]),
        ("(2,1,1)",       [0, 1, 2, 4]),
        ("(2,2,1)",       [0, 1, 2, 3, 4]),
        ("(2,2,2) full",  [0, 1, 2, 3, 4, 5]),
    ]

    # CU(2,2,2,2): modules are {0,1}, {2,3}, {4,5}, {6,7}
    adj4 = build_cyclic_union_cliques([2, 2, 2, 2])
    subsets_L4 = [
        ("(2,0,2,0) non-adj", [0, 1, 4, 5]),
        ("(2,1,0,1) gap",     [0, 1, 2, 6]),
        ("(2,1,1,1)",         [0, 1, 2, 4, 6]),
        ("(2,2,1,1)",         [0, 1, 2, 3, 4, 6]),
        ("(2,2,2,2) full",    [0, 1, 2, 3, 4, 5, 6, 7]),
    ]

    for ratio in [1.5, 5.0/3.0, 2.0]:
        delta = ratio * eps
        c3_bound = (delta - eps) / 2.0
        mod_bound = eps / 3.0
        print(f"\n--- delta/eps = {ratio:.4f} (delta = {delta:.4f}) | "
              f"eps/3 = {mod_bound:.4f}, (delta-eps)/2 = {c3_bound:.4f} ---")
        W3 = build_W(adj3, eps, delta)
        print("  [L=3: CU(2,2,2)]")
        for name, idx in subsets_L3:
            W_sub = extract_submatrix(W3, idx)
            # Also check uniform +eta analytically/numerically
            e_emp = find_emp_eta(W_sub, eta_hi=0.50, tol=0.002)
            # Check uniform +eta threshold specifically
            d = len(idx)
            lo, hi = 0.0, 0.70
            for _ in range(12):
                mid = 0.5 * (lo + hi)
                A = [[(1.0 if i == j else 0.0) - (W_sub[i][j] + (0.0 if i == j else mid)) for j in range(d)] for i in range(d)]
                if min(eig_real_parts(A)) > 1e-8:
                    hi = mid
                else:
                    lo = mid
            print(f"    {name:<20}: adv eta_emp = {e_emp:6.4f} | unif(+eta) = {hi:6.4f}")

        W4 = build_W(adj4, eps, delta)
        print("  [L=4: CU(2,2,2,2)]")
        for name, idx in subsets_L4:
            W_sub = extract_submatrix(W4, idx)
            e_emp = find_emp_eta(W_sub, eta_hi=0.50, tol=0.002)
            print(f"    {name:<20}: adv eta_emp = {e_emp:6.4f}")

if __name__ == "__main__":
    run_mixed_probe()
