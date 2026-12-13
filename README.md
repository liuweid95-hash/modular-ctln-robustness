# Modular CTLN: Hierarchical and Modular Compositional Robustness

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25159803.svg)](https://doi.org/10.5281/zenodo.25159803)

Companion Lean 4 (`v4.33.1` + Mathlib `v4.33.1`) formalization, pure-Python reproducible numerical benchmarks, datasets, standalone vector figures, and LaTeX manuscript for:

> **Weida Liu**, *Hierarchical and Modular Compositional Robustness for Perturbed Combinatorial Threshold-Linear Networks* (v1.1, December 2026).

- **Manuscript (LaTeX source, current)**: [`Paper5_Modular_CTLN_v1.1.tex`](Paper5_Modular_CTLN_v1.1.tex)
- **Manuscript (compiled PDF, current)**: [`Paper5_Modular_CTLN_v1.1.pdf`](Paper5_Modular_CTLN_v1.1.pdf) (9 pages; previous archive: [`v1.0.tex`](Paper5_Modular_CTLN_v1.0.tex) / [`v1.0.pdf`](Paper5_Modular_CTLN_v1.0.pdf))
- **GitHub Repository**: [`https://github.com/liuweid95-hash/modular-ctln-robustness`](https://github.com/liuweid95-hash/modular-ctln-robustness) (Latest Release [`v1.1.0`](https://github.com/liuweid95-hash/modular-ctln-robustness/releases/tag/v1.1.0))
- **Zenodo Archive**: Version DOI (`v1.1.0`) [`10.5281/zenodo.25159803`](https://doi.org/10.5281/zenodo.25159803) | Concept DOI (all versions) [`10.5281/zenodo.25098630`](https://doi.org/10.5281/zenodo.25098630) | `v1.0.0` DOI [`10.5281/zenodo.25098631`](https://doi.org/10.5281/zenodo.25098631)

---

## Imported Foundations vs. New Results & Formalization Scope

This repository maintains an explicit boundary between imported mathematical/library foundations, new theorems formally verified in Lean 4, and finite numerical corroboration in Python:

- **Imported Foundations**:
  - CTLN weight-matrix model, legal parameter regime, and modular Disjoint Union / Cyclic Union architectures from Curto, Geneson, and Morrison (2019, 2024), Parmelee et al. (2022), and Londoño Álvarez, Morrison, and Curto (2026).
  - Four verified Lean 4 foundation files reused from Paper 4 ([`ctln-perturbed-robustness`](https://github.com/liuweid95-hash/ctln-perturbed-robustness), DOI [`10.5281/zenodo.25159806`](https://doi.org/10.5281/zenodo.25159806), Concept DOI [`10.5281/zenodo.25090478`](https://doi.org/10.5281/zenodo.25090478)) under [`ModularCTLN/PerturbedCTLN/`](ModularCTLN/PerturbedCTLN/) (3,346 lines): positive-stability algebra (`PosStable`), local clique survival radii (`clique_hurwitz_bound`, `clique_positivity_bound`, `clique_off_neuron_negativity`), Geneson's perturbed $c_2 > 0$ bridge, Wielandt's compact-simplex Collatz–Wielandt lower bound, and exact $C_3$ spectral-crossing witnesses.
  - Lean `v4.33.1` and Mathlib `v4.33.1` infrastructure (commit `0df444a360eaa60ab8c11dca51a86af692955474`).
- **New Results Machine-Checked in Lean 4 ([`ModularCTLN/ModularCTLN/`](ModularCTLN/ModularCTLN/), 4,746 lines)**:
  - **Model 1 (Disjoint Union Memories)**: Tight cross-module non-edge bound $L_{\mathrm{ne}} \ge \frac{4}{k+1}\binom{d}{2}$ with complete equality classification (`cross_module_nonedge_lower_bound`, `cross_module_nonedge_eq_iff`), $L$-independent global exact-support robustness radius $\eta_{\mathrm{comp}}(k;\varepsilon,\delta)$ (`disjoint_union_global_robustness`), and closed-form optimal inhibition law $\delta_{\mathrm{opt}}(k,\varepsilon)$ (`disjoint_union_optimal_delta_eq`).
  - **Model 3 (Perturbed Feedforward Exclusion & Exact Farkas Certificate)**: 2-block perturbed feedforward exclusion (`two_block_feedforward_excl`) and exact 2-term symbolic Farkas identity for all 3-block feedforward chains $(1,d_2,d_3)$ with an empty successor (`three_block_chain_farkas_excl`).
  - **Model 2A & 2B (Modular Cyclic Union CPGs & Quadruped Tight Closure)**: Single-module exclusion (`cu_single_module_excl`), zero-square-root $2\times 2$ quotient singular-value/homotopy exclusion of non-adjacent disjoint cliques (`two_disjoint_cliques_not_posStable`), 2-module exclusion (`cu_two_module_excl`), automatic Collatz–Wielandt closure for $d \ge 4m-1$ (`cu_large_support_cw_excl`), generalized optimal CPG design law $\delta^*(m,\varepsilon) = \frac{2m+1}{2m-1}\varepsilon$ with exactness witnesses (`generalized_cpg_optimal_law`), and zero-leftover elementary tight closure for Quadruped Bound/Trot $\mathrm{CU}(K_2,K_1,K_2,K_1)$ and arbitrary alternating rings $L \ge 4$ (`quadruped_bound_trot_global_cpg`, `quadruped_bound_trot_n6_global_cpg`).
  - **Proposition 4.3 (Normal Circle-Resolvent for Uniform $\mathrm{CU}(K_m,K_m,K_m)$)**: Exact complex-conjugate eigenvalue real part $\operatorname{Re}(\lambda_{2,3}(I-W)) = -\frac{m\delta+(m-2)\varepsilon}{2}$ (`uniformCU3Eig2_re`), 3-point DFT Parseval resolvent lower bound (`uniformCU3_circle_resolvent_lb`), dominance over $\frac{\varepsilon}{2m-1}$ with exactness at $m=2$ (`uniformCU3_resolvent_dominates_mod_bound`, `uniformCU3_resolvent_exact_m2`), and contour-free maximum-modulus + connectedness root homotopy exclusion (`uniformCU3_normal_resolvent_excl`).
  - Verified with `lake build --no-ansi` (**3,405 jobs, 0 errors, 0 warnings, 0 `sorry`**) and `#print axioms` audit (**standard axioms `[propext, Classical.choice, Quot.sound]` only**, zero `admit`/`axiom`/`maxHeartbeats` overrides).
- **Pure-Python Numerical Corroboration (Not Formalized in Lean 4)**:
  - [`generate_paper5_data.py`](generate_paper5_data.py) (zero external dependencies, deterministic seed `2026`) corroborates the deterministic scaling laws (Exps 1–3) and simulates the overdamped Langevin SDE escape modes and Kramers barrier scaling (Exp 4), writing all 7 datasets under [`data/`](data/) and 4 vector plots under [`figures/`](figures/).

---

## Theorem-to-Lean Module Mapping

All Lean 4 sources live under [`ModularCTLN/`](ModularCTLN/) and are re-exported and audited in [`ModularCTLN/ModularCTLN.lean`](ModularCTLN/ModularCTLN.lean).

| Module | Lines | Paper Results | Key Machine-Checked Theorems |
| :--- | ---: | :--- | :--- |
| [`ModularCTLN/ModularBasic.lean`](ModularCTLN/ModularCTLN/ModularBasic.lean) | 638 | Graph ops ($\bigsqcup$, $\mathrm{CU}$), strengthened $c_2$ | `ModularGraph`, `disjointUnionNonEdge`, `cyclicUnionNonEdge`, `full_c2_bound` |
| [`ModularCTLN/DisjointUnionMemory.lean`](ModularCTLN/ModularCTLN/DisjointUnionMemory.lean) | 749 | Lemma 2.1 (incl. eq. classif.), Thm 2.2 (Model 1) | `cross_module_nonedge_lower_bound`, `cross_module_nonedge_eq_iff`, `disjoint_union_global_robustness`, `disjoint_union_optimal_delta_eq` |
| [`ModularCTLN/FeedforwardExclusion.lean`](ModularCTLN/ModularCTLN/FeedforwardExclusion.lean) | 471 | Theorem 3.1 (Model 3 & Farkas) | `two_block_feedforward_excl`, `three_block_chain_farkas_excl` |
| [`ModularCTLN/CyclicUnionCPG.lean`](ModularCTLN/ModularCTLN/CyclicUnionCPG.lean) | 985 | Theorem 4.1 (Model 2A) | `cu_single_module_excl`, `two_disjoint_cliques_not_posStable`, `cu_two_module_excl`, `cu_large_support_cw_excl` |
| [`ModularCTLN/QuadrupedTightClosure.lean`](ModularCTLN/ModularCTLN/QuadrupedTightClosure.lean) | 855 | Theorem 4.2 (Model 2B & $\delta^*$) | `generalized_cpg_optimal_law`, `quadruped_bound_trot_global_cpg`, `quadruped_bound_trot_n6_global_cpg` |
| [`ModularCTLN/NormalResolvent.lean`](ModularCTLN/ModularCTLN/NormalResolvent.lean) | 1,010 | Proposition 4.3 | `uniformCU3Eig2_re`, `uniformCU3_resolvent_dominates_mod_bound`, `uniformCU3_resolvent_exact_m2`, `uniformCU3_circle_resolvent_lb`, `uniformCU3_normal_resolvent_excl` |
| [`ModularCTLN.lean`](ModularCTLN/ModularCTLN.lean) | 38 | Root export & axiom audit | Imports all 6 modules and runs `#print axioms` on all 19 headline theorems |
| **Paper 5 Subtotal (`ModularCTLN`)** | **4,746** | **All Paper 5 theorems** | **0 `sorry`, 0 warnings, standard axioms only** |
| [`PerturbedCTLN/`](ModularCTLN/PerturbedCTLN/) (Paper 4 reuse) | 3,346 | Foundation library (Paper 4) | 4 modules + root (`Basic`, `CliqueRobustness`, `GlobalPerturbedTFC`, `CycleCPGRobustness`) |
| **Total Verified Codebase** | **8,092** | **12 Lean files, 3,405 jobs** | **0 errors, 0 warnings, 0 `sorry`, `[propext, Classical.choice, Quot.sound]`** |

---

## Reproducibility Guide

### Requirements
- **Lean 4 Formalization**: `elan` with toolchain pinned via [`ModularCTLN/lean-toolchain`](ModularCTLN/lean-toolchain) (`leanprover/lean4:v4.33.1`) and [`ModularCTLN/lake-manifest.json`](ModularCTLN/lake-manifest.json) (Mathlib `v4.33.1`).
- **Numerical Benchmarks**: Python 3.8+ (standard library only, zero external packages).
- **Manuscript Compilation**: `pdflatex` (TeX Live) or `tectonic`.

### 1. One-Command Lean 4.33.1 Build & Axiom Audit

```bash
cd ModularCTLN

# Optional: fetch precompiled Mathlib oleans to skip rebuilding Mathlib from source
lake exe cache get

# Build all 6 Paper 5 modules + 4 Paper 4 foundation modules and print #print axioms (3,405 jobs)
lake build --no-ansi

# Optional: re-run the standalone 19-theorem axiom audit script
lake env lean scripts/check_axioms.lean
```

Every audited theorem prints strictly:
`depends on axioms: [propext, Classical.choice, Quot.sound]`.

### 2. Reproducing All Numerical Tables & Vector Figures

From the repository root:

```bash
python3 generate_paper5_data.py
```

This pure-Python script (seed `2026`, runtime ~20 s) regenerates all 7 datasets in [`data/`](data/) (`exp1_scale_deadlock.dat`, `exp1_table1_summary.dat`, `exp2_cpg_design_law.dat`, `exp3_quadruped_quant.dat`, `exp3_quadruped_rram.dat`, `exp4_sde_escape.dat`, `exp4_kramers.dat`) and 4 vector plots in [`figures/`](figures/) (`fig1_scale_deadlock.svg` through `fig4_thermal_escape.svg`).

Preliminary exploratory and proof-search scripts used during theorem discovery are archived under [`scripts/`](scripts/) (`explore_paper5.py`, `check_cu_proof_paths.py`, `test_cu_mixed.py`).

### 3. Compiling the Manuscript

```bash
# Standard TeX Live workflow (two passes for cross-references)
pdflatex Paper5_Modular_CTLN_v1.1.tex
pdflatex Paper5_Modular_CTLN_v1.1.tex

# Alternative single-command build with Tectonic
tectonic Paper5_Modular_CTLN_v1.1.tex
```

---

## Repository Structure

```text
.
├── ModularCTLN/
│   ├── ModularCTLN.lean                   # Root export & 19-theorem #print axioms audit
│   ├── ModularCTLN/
│   │   ├── ModularBasic.lean              # Modular graph ops & strengthened bidirectional c2 bound
│   │   ├── DisjointUnionMemory.lean       # Lemma 2.1 (incl. eq. classif.) & Theorem 2.2 (Model 1)
│   │   ├── FeedforwardExclusion.lean      # Theorem 3.1 (2-block & 3-block symbolic Farkas)
│   │   ├── CyclicUnionCPG.lean            # Theorem 4.1 (2-clique spectral & CW d >= 4m-1)
│   │   ├── QuadrupedTightClosure.lean     # Theorem 4.2 (delta*(m,eps) & Quadruped Bound/Trot)
│   │   └── NormalResolvent.lean           # Proposition 4.3 (DFT resolvent & max-modulus homotopy)
│   ├── PerturbedCTLN.lean                 # Paper 4 reused foundation root
│   ├── PerturbedCTLN/                     # Paper 4 reused foundation modules (4 files, 3,346 lines)
│   ├── scripts/check_axioms.lean          # Standalone 19-theorem #print axioms audit
│   ├── lean-toolchain                     # leanprover/lean4:v4.33.1
│   ├── lakefile.toml                      # Lake package config
│   └── lake-manifest.json                 # Pinned Mathlib v4.33.1 manifest
├── generate_paper5_data.py                # Pure-Python publication data & figure generator (seed=2026)
├── data/                                  # 7 PGFPlots / numerical benchmark .dat files
├── figures/                               # 4 standalone SVG vector figures (Figures 1–4)
├── scripts/                               # Preliminary exploration & proof-search scripts
│   ├── explore_paper5.py
│   ├── check_cu_proof_paths.py
│   └── test_cu_mixed.py
├── Paper5_Modular_CTLN_v1.1.tex           # Revised manuscript LaTeX source (v1.1)
├── Paper5_Modular_CTLN_v1.1.pdf           # Revised compiled manuscript PDF (v1.1, 9 pages)
├── Paper5_Modular_CTLN_v1.0.tex           # Archived v1.0 manuscript LaTeX source
├── Paper5_Modular_CTLN_v1.0.pdf           # Archived v1.0 compiled manuscript PDF (9 pages)
├── .zenodo.json                           # Zenodo archive metadata
├── .gitignore
├── LICENSE                                # MIT License
└── README.md
```

---

## License

The Lean 4 formalization, Python scripts, datasets, figures, and repository documentation are released under the **MIT License** (see [`LICENSE`](LICENSE)). Reused foundational Lean definitions follow Paper 4 (MIT License); cited mathematical constructions and biological CPG motifs belong to their respective referenced publications.
