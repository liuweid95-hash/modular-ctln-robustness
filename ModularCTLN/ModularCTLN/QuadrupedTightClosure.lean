import ModularCTLN.CyclicUnionCPG

/-!
# Model 2B: Generalized Optimal CPG Design Law & Zero-Leftover Tight Closure for Quadruped Bound/Trot (Paper 5, Theorem 2B)

This module formalizes Section 4 (Theorem 2B) of Paper 5:

1. `generalized_cpg_optimal_law`: Shows that `min(ε / (2m - 1), (δ - ε) / 2)` is maximized over
   `δ` at the unique minimal threshold `δ*(m, ε) = ((2m + 1) / (2m - 1)) * ε` (attaining
   `ε / (2m - 1)`), together with exact sharpness witnesses for both branches:
   - Single-module `K_m` off-neuron boundary at exact `η = ε / (2m - 1)`;
   - Induced directed 3-cycle `C_3` Hopf boundary at exact `η = (δ - ε) / 2` (reusing Paper 4's
     `c3_hopf_exactness`).
2. `quadruped_bound_trot_global_cpg` (**Theorem 2B Headline Result**): Zero-leftover, purely
   elementary global CPG exclusion for ALL `2^n - 1` nonempty subsets of any alternating cyclic
   union `CU(K_{m₁}, ..., K_{m_L})` with `L ≥ 4`, `m_a ∈ {1, 2}`, and no two adjacent `K_2`
   modules, at `δ ≥ (5/3) ε` and `0 ≤ η < min(ε / 3, 1 - ε)`:
   - `d = 1` and single-module `d = 2`: `cu_single_module_excl`;
   - All 2-module supports (`d = 2, 3, 4`): `cu_two_module_excl`;
   - All supports with `∀ a, c_a ≤ 1` (`d = 3, 4`): Paper 4 `low_indegree_exclusion` (`Δ_in = 1`);
   - All `d ≥ 5`: `alt_cu_indegree_le_two` + Paper 4 `low_indegree_exclusion` (`Δ_in = 2`);
   - `d = 4` non-chain 3-module supports (`B ≥ 2, L_ne ≥ 7`): `full_c2_bound`;
   - `d = 4` consecutive `(1, 2, 1)` chain: `three_block_chain_farkas_excl_matrix`!
3. `quadruped_bound_trot_n6_global_cpg`: Direct instantiation to the canonical 6-neuron quadruped
   Bound/Trot architecture `CU(K_2, K_1, K_2, K_1)`.
-/

open Matrix BigOperators PerturbedCTLN

namespace ModularCTLN

/-! ### Part 1: Generalized Optimal CPG Design Law `δ*(m, ε) = ((2m + 1) / (2m - 1)) ε` -/

/-- Two-branch modular CPG robustness envelope `min(ε / (2m - 1), (δ - ε) / 2)`. -/
noncomputable def etaCPGMod (m : ℕ) (p : LegalParams) : ℝ :=
  min (p.ε / (2 * (m : ℝ) - 1)) ((p.δ - p.ε) / 2)

/-- Generalized optimal CPG inhibition law `δ*(m, ε) = ((2m + 1) / (2m - 1)) * ε`. -/
noncomputable def deltaStarMod (m : ℕ) (ε : ℝ) : ℝ :=
  (2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1) * ε

/-- Legal parameter constructor at the generalized optimal point `δ = δ*(m, ε)`
for any `m ≥ 1` and `0 < ε < 2 / (2m + 1)`. -/
noncomputable def optimalModCPGParams (m : ℕ) (hm : 1 ≤ m) (ε : ℝ)
    (hε0 : 0 < ε) (hε_ub : ε < 2 / (2 * (m : ℝ) + 1)) : LegalParams where
  ε := ε
  δ := deltaStarMod m ε
  hε_pos := hε0
  hε_lt_one := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hden : (3 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
    have hle : 2 / (2 * (m : ℝ) + 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  hδ_pos := by
    unfold deltaStarMod
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
    have h2 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    exact mul_pos (div_pos h1 h2) hε0
  hq_gt_one := by
    unfold deltaStarMod
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2m1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    have h2m_p1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
    have hmul : ε * (2 * (m : ℝ) + 1) < 2 := by
      rwa [lt_div_iff₀ h2m_p1] at hε_ub
    have hnum : (2 * (m : ℝ) - 1) * ε < (2 * (m : ℝ) + 1) * ε * (1 - ε) := by
      have hdiff : (2 * (m : ℝ) + 1) * ε * (1 - ε) - (2 * (m : ℝ) - 1) * ε =
          ε * (2 - ε * (2 * (m : ℝ) + 1)) := by ring
      have hpos : 0 < ε * (2 - ε * (2 * (m : ℝ) + 1)) := mul_pos hε0 (by linarith)
      linarith
    have hrw : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1) * ε * (1 - ε) =
        ((2 * (m : ℝ) + 1) * ε * (1 - ε)) / (2 * (m : ℝ) - 1) := by ring
    rw [hrw, lt_div_iff₀ h2m1]
    linarith

/-- **Theorem 2B (Generalized Optimal CPG Design Law & Dual-Branch Sharpness):**
For any `m ≥ 1` and `0 < ε < 2 / (2m + 1)`:
1. Every legal parameter pair `(ε, δ)` satisfies `etaCPGMod m p ≤ ε / (2m - 1)`.
2. At `δ = δ*(m, ε)`, `etaCPGMod m` attains the global maximum `ε / (2m - 1)`, and any strictly
   smaller `δ < δ*(m, ε)` strictly loses robustness (`etaCPGMod m p < ε / (2m - 1)`).
3. Exact sharpness witness for branch 1 (`η = ε / (2m - 1)`): on a single module `K_m` with
   uniform intra-module perturbation `+η` and successor off-neuron perturbation `-η`, the
   positive fixed point `x > 0` makes the successor off-neuron net input vanish identically (`h = 0`).
4. Exact sharpness witness for branch 2 (`η = (δ - ε) / 2`): Paper 4's `c3_hopf_exactness`
   yields `Re(μ) = 0` at `η = (δ - ε) / 2`. -/
theorem generalized_cpg_optimal_law (m : ℕ) (hm : 1 ≤ m) (ε : ℝ)
    (hε0 : 0 < ε) (hε_ub : ε < 2 / (2 * (m : ℝ) + 1)) :
    let pOpt := optimalModCPGParams m hm ε hε0 hε_ub
    let ηStar := ε / (2 * (m : ℝ) - 1)
    (∀ p : LegalParams, p.ε = ε → etaCPGMod m p ≤ ηStar) ∧
    etaCPGMod m pOpt = ηStar ∧
    (∀ p : LegalParams, p.ε = ε → p.δ < deltaStarMod m ε → etaCPGMod m p < ηStar) ∧
    (ValidPerturb (unifPerturb m ηStar) ηStar ∧
     ∃ x : Fin m → ℝ,
       (∀ j, 0 < x j) ∧
       (perturbedA pOpt 0 (unifPerturb m ηStar)).mulVec x = (fun _ => 1) ∧
       1 + ∑ j : Fin m, ((-1 + pOpt.ε) + (-ηStar)) * x j = 0) ∧
    (∀ p : LegalParams,
      let ηC3 := (p.δ - p.ε) / 2
      let A := perturbedA p (cycleNonEdge 3) (unifPerturb 3 ηC3)
      let μ : ℂ := 1 + ((1 + p.δ - ηC3 : ℝ) : ℂ) * omega3 + ((1 - p.ε - ηC3 : ℝ) : ℂ) * omega3 ^ 2
      let v : Fin 3 → ℂ := ![1, omega3, omega3 ^ 2]
      v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)).mulVec v = μ • v ∧ μ.re = 0) := by
  dsimp only
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have h2m_p1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  let pOpt := optimalModCPGParams m hm ε hε0 hε_ub
  let ηStar := ε / (2 * (m : ℝ) - 1)
  have hηStar_pos : 0 < ηStar := div_pos hε0 h2m1_pos
  have hηStar_eq : (2 * (m : ℝ) - 1) * ηStar = ε := by
    dsimp only [ηStar]; field_simp [ne_of_gt h2m1_pos]
  have hmatch : (deltaStarMod m ε - ε) / 2 = ηStar := by
    dsimp only [deltaStarMod, ηStar]
    field_simp [ne_of_gt h2m1_pos]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    unfold etaCPGMod
    rw [hp]
    exact min_le_left _ _
  · unfold etaCPGMod
    change min ηStar ((deltaStarMod m ε - ε) / 2) = ηStar
    rw [hmatch, min_self]
  · intro p hp hlt
    unfold etaCPGMod
    rw [hp]
    apply min_lt_iff.mpr
    right
    have : (p.δ - ε) / 2 < (deltaStarMod m ε - ε) / 2 := by linarith
    linarith [hmatch]
  · refine ⟨?_, ?_⟩
    · refine ⟨fun i => by simp [unifPerturb], fun i j hij => ?_⟩
      simp only [unifPerturb, hij, ↓reduceIte]
      rw [abs_of_pos hηStar_pos]
    · -- Uniform fixed point x_j = 1 / D where D = m - (m - 1)(ε + ηStar) > 0 for all m ≥ 1.
      let D : ℝ := (m : ℝ) - ((m : ℝ) - 1) * (ε + ηStar)
      have hD_pos : 0 < D := by
        by_cases hm1 : m = 1
        · subst hm1; dsimp only [D]; norm_num
        · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
          have hmul : ε * (2 * (m : ℝ) + 1) < 2 := by rwa [lt_div_iff₀ h2m_p1_pos] at hε_ub
          have h2m_sum : (2 * (m : ℝ) - 1) * (ε + ηStar) = 2 * (m : ℝ) * ε := by
            linarith [hηStar_eq]
          have hlt1 : ε + ηStar < 1 := by
            have h1 : 2 * (m : ℝ) * ε * (2 * (m : ℝ) + 1) < 4 * (m : ℝ) := by nlinarith
            have h2 : 4 * (m : ℝ) < (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) := by nlinarith
            have h3 : 2 * (m : ℝ) * ε < 2 * (m : ℝ) - 1 := by nlinarith
            nlinarith
          dsimp only [D]; nlinarith
      let u : ℝ := 1 / D
      refine ⟨fun _ => u, fun _ => div_pos one_pos hD_pos, ?_, ?_⟩
      · funext i
        simp only [Matrix.mulVec, dotProduct]
        have hterm : ∀ j : Fin m, perturbedA pOpt 0 (unifPerturb m ηStar) i j * u =
            (1 - ε - ηStar) * u + if i = j then (ε + ηStar) * u else 0 := by
          intro j
          by_cases hij : i = j
          · subst hij; rw [perturbedA_diag]; simp only [one_mul, ↓reduceIte]; ring
          · rw [perturbedA_off pOpt 0 (unifPerturb m ηStar) hij]
            simp only [Matrix.zero_apply, mul_zero, add_zero, unifPerturb, hij, ↓reduceIte]
            rfl
        rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hcalc : (m : ℝ) * ((1 - ε - ηStar) * u) + (ε + ηStar) * u = D * u := by
          dsimp only [D]; ring
        rw [hcalc]
        dsimp only [u]
        exact mul_one_div_cancel (ne_of_gt hD_pos)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnum : D + (m : ℝ) * ((-1 + ε) + (-ηStar)) = 0 := by
          dsimp only [D]; linarith [hηStar_eq]
        have hcalc : 1 + (m : ℝ) * (((-1 + pOpt.ε) + (-ηStar)) * u) =
            (D + (m : ℝ) * ((-1 + ε) + (-ηStar))) * u := by
          have h1 : D * u = 1 := mul_one_div_cancel (ne_of_gt hD_pos)
          change 1 + (m : ℝ) * (((-1 + ε) + (-ηStar)) * u) = _
          linear_combination -h1
        rw [hcalc, hnum, zero_mul]
  · intro p
    have hc3 := (c3_hopf_exactness p ((p.δ - p.ε) / 2)).1
    refine ⟨hc3.1, hc3.2.1, ?_⟩
    linarith [hc3.2.2]

/-! ### Part 2: Helper Lemmas for Alternating Quadruped Rings (`L ≥ 4`, `m_a ∈ {1, 2}`, no adj `K_2`) -/

/-- In an alternating ring (`m_a ≤ 2`, no two adjacent `K_2`), every vertex has total in-degree `≤ 2`. -/
private lemma alt_cu_indegree_le_two
    {n L : ℕ} (hL : 4 ≤ L) (modOf : Fin n → Fin L)
    (h_sz : ∀ a : Fin L, (modVertices modOf a).card ≤ 2)
    (h_alt : ∀ a : Fin L, (modVertices modOf a).card = 2 →
      (modVertices modOf (modNext (by omega : 1 ≤ L) a)).card = 1)
    (σ : Finset (Fin n)) (i : Fin n) :
    ((σ.erase i).filter (fun j => cyclicUnionNonEdge (by omega : 3 ≤ L) modOf i j = 0)).card ≤ 2 := by
  let a := modOf i
  let ap := modPrev (by omega : 1 ≤ L) a
  have hsub : (σ.erase i).filter (fun j => cyclicUnionNonEdge (by omega : 3 ≤ L) modOf i j = 0) ⊆
      (modVertices modOf a).erase i ∪ modVertices modOf ap := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_erase] at hj
    have hij : i ≠ j := hj.1.1.symm
    have hN0 : cyclicUnionNonEdge (by omega : 3 ≤ L) modOf i j = 0 := hj.2
    unfold cyclicUnionNonEdge at hN0
    simp only [hij, ↓reduceIte] at hN0
    have hadj : modOf i = modOf j ∨ ((modOf j).val + 1) % L = (modOf i).val := by
      by_contra hnot; rw [if_neg hnot] at hN0; norm_num at hN0
    rw [Finset.mem_union, Finset.mem_erase, mem_modVertices, mem_modVertices]
    rcases hadj with hsame | hprev
    · exact Or.inl ⟨hj.1.1, hsame.symm⟩
    · refine Or.inr ?_
      exact (modPrev_eq_iff (by omega : 1 ≤ L) (modOf j) a).mpr (Fin.ext hprev)
  have hle_union := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hi_in : i ∈ modVertices modOf a := (mem_modVertices modOf a i).mpr rfl
  have hcard_er : ((modVertices modOf a).erase i).card = (modVertices modOf a).card - 1 :=
    Finset.card_erase_of_mem hi_in
  have hpos_a : 1 ≤ (modVertices modOf a).card := Finset.card_pos.mpr ⟨i, hi_in⟩
  have hsz_a := h_sz a
  have hsz_ap := h_sz ap
  by_cases hap2 : (modVertices modOf ap).card = 2
  · have ha1 : (modVertices modOf a).card = 1 := by
      have h := h_alt ap hap2
      rwa [modNext_modPrev (by omega : 1 ≤ L) a] at h
    omega
  · omega

/-- If every module has at most 1 vertex in `σ`, then every vertex in `σ` has in-degree `≤ 1`
within `σ`. -/
private lemma single_per_mod_indegree_le_one
    {n L : ℕ} (hL : 3 ≤ L) (modOf : Fin n → Fin L) (σ : Finset (Fin n))
    (h_one : ∀ a : Fin L, (σ.filter (fun z => modOf z = a)).card ≤ 1)
    (i : Fin n) (hi : i ∈ σ) :
    ((σ.erase i).filter (fun j => cyclicUnionNonEdge hL modOf i j = 0)).card ≤ 1 := by
  let a := modOf i
  let ap := modPrev (by omega : 1 ≤ L) a
  have hsub : (σ.erase i).filter (fun j => cyclicUnionNonEdge hL modOf i j = 0) ⊆
      σ.filter (fun z => modOf z = ap) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_erase] at hj
    have hij : i ≠ j := hj.1.1.symm
    have hN0 : cyclicUnionNonEdge hL modOf i j = 0 := hj.2
    unfold cyclicUnionNonEdge at hN0
    simp only [hij, ↓reduceIte] at hN0
    have hadj : modOf i = modOf j ∨ ((modOf j).val + 1) % L = (modOf i).val := by
      by_contra hnot; rw [if_neg hnot] at hN0; norm_num at hN0
    rcases hadj with hsame | hprev
    · exfalso
      have hle1 := h_one a
      rw [Finset.card_le_one] at hle1
      have hi_f : i ∈ σ.filter (fun z => modOf z = a) := Finset.mem_filter.mpr ⟨hi, rfl⟩
      have hj_f : j ∈ σ.filter (fun z => modOf z = a) := Finset.mem_filter.mpr ⟨hj.1.2, hsame.symm⟩
      exact hij (hle1 i hi_f j hj_f)
    · rw [Finset.mem_filter]
      exact ⟨hj.1.2, (modPrev_eq_iff (by omega : 1 ≤ L) (modOf j) a).mpr (Fin.ext hprev)⟩
  exact le_trans (Finset.card_le_card hsub) (h_one ap)

/-- For any two distinct modules `x ≠ y` in `CU` (`L ≥ 3`), at least one directed non-edge exists
between any vertex `u` in `x` and any vertex `v` in `y`. -/
private lemma cu_diff_mod_nonedge_sum_ge_one
    {n L : ℕ} (hL : 3 ≤ L) (modOf : Fin n → Fin L) {u v : Fin n} (hmod : modOf u ≠ modOf v) :
    (1 : ℝ) ≤ cyclicUnionNonEdge hL modOf u v + cyclicUnionNonEdge hL modOf v u := by
  have huv : u ≠ v := fun h => hmod (congr_arg modOf h)
  have hN := cyclicUnionNonEdge_isNonEdgeMatrix hL modOf
  have h1_nn : 0 ≤ cyclicUnionNonEdge hL modOf u v := by rcases hN.2 u v with h | h <;> linarith
  have h2_nn : 0 ≤ cyclicUnionNonEdge hL modOf v u := by rcases hN.2 v u with h | h <;> linarith
  by_cases h1 : cyclicUnionNonEdge hL modOf u v = 1
  · linarith
  · have h10 : cyclicUnionNonEdge hL modOf u v = 0 := (hN.2 u v).resolve_right h1
    unfold cyclicUnionNonEdge at h10
    simp only [huv, ↓reduceIte] at h10
    have hadj : ((modOf v).val + 1) % L = (modOf u).val := by
      by_contra hnot
      have : ¬ (modOf u = modOf v ∨ ((modOf v).val + 1) % L = (modOf u).val) :=
        not_or.mpr ⟨hmod, hnot⟩
      rw [if_neg this] at h10
      norm_num at h10
    have hnext_vu : modNext (by omega : 1 ≤ L) (modOf v) = modOf u := Fin.ext hadj
    have hno_uv : ¬ ((modOf u).val + 1) % L = (modOf v).val := fun hval =>
      modNext_no_mutual hL hnext_vu (Fin.ext hval)
    have h21 : cyclicUnionNonEdge hL modOf v u = 1 := by
      unfold cyclicUnionNonEdge
      simp [huv.symm, hmod.symm, hno_uv]
    linarith

/-- Full-`c₂` exclusion for any 4-vertex support `{u₁, u₂, w₁, w₂}` where `u₁, u₂` share module `a`,
`w₁` lies in a non-adjacent module `b` (`b ∉ {a, a⁻, a⁺}`), and `w₂` lies in a third module `c`
(`c ≠ a`, `c ≠ b`): we have `L_ne ≥ 7 ≥ 6` and `B ≥ 2`, contradicting `full_c2_bound` at
`δ ≥ (5/3) ε`, `0 ≤ η < min(ε / 3, 1 - ε)`. -/
private lemma d4_non_chain_c2_excl
    {n L : ℕ} (hL : 4 ≤ L) (modOf : Fin n → Fin L)
    (p : LegalParams) (η : ℝ) (hη0 : 0 ≤ η)
    (h_delta : (5 : ℝ) / 3 * p.ε ≤ p.δ)
    (hη_eps : η < p.ε / 3) (hη_1e : η < 1 - p.ε)
    (ΔW : Matrix (Fin n) (Fin n) ℝ) (hΔ : ValidPerturb ΔW η)
    (σ : Finset (Fin n)) (u₁ u₂ w₁ w₂ : Fin n)
    (hu_ne : u₁ ≠ u₂)
    (a b c : Fin L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu1_m : modOf u₁ = a) (hu2_m : modOf u₂ = a)
    (hw1_m : modOf w₁ = b) (hw2_m : modOf w₂ = c)
    (hba_no : modNext (by omega : 1 ≤ L) b ≠ a)
    (hab_no : modNext (by omega : 1 ≤ L) a ≠ b)
    (hσ_eq : σ = {u₁, u₂, w₁, w₂}) :
    ¬ SupportsStableFP p (cyclicUnionNonEdge (by omega : 3 ≤ L) modOf) ΔW σ := by
  intro hFP
  dsimp only [SupportsStableFP] at hFP
  set d := σ.card
  set e : Fin d ≃ σ := (Fintype.equivFinOfCardEq (Fintype.card_coe σ)).symm
  set Nσ : Matrix (Fin d) (Fin d) ℝ :=
    fun u v => cyclicUnionNonEdge (by omega : 3 ≤ L) modOf (e u).1 (e v).1
  set ΔWσ : Matrix (Fin d) (Fin d) ℝ := fun u v => ΔW (e u).1 (e v).1
  obtain ⟨_, _, _, _, hPos⟩ := hFP
  -- Pairwise distinctness of u₁, u₂, w₁, w₂:
  have hu1_w1 : u₁ ≠ w₁ := fun h => hab (by rw [← hu1_m, ← hw1_m, h])
  have hu1_w2 : u₁ ≠ w₂ := fun h => hac (by rw [← hu1_m, ← hw2_m, h])
  have hu2_w1 : u₂ ≠ w₁ := fun h => hab (by rw [← hu2_m, ← hw1_m, h])
  have hu2_w2 : u₂ ≠ w₂ := fun h => hac (by rw [← hu2_m, ← hw2_m, h])
  have hw1_w2 : w₁ ≠ w₂ := fun h => hbc (by rw [← hw1_m, ← hw2_m, h])
  have hmem0 : u₁ ∈ σ := by rw [hσ_eq]; simp
  have hmem1 : u₂ ∈ σ := by rw [hσ_eq]; simp
  have hmem2 : w₁ ∈ σ := by rw [hσ_eq]; simp
  have hmem3 : w₂ ∈ σ := by rw [hσ_eq]; simp
  let pts : Fin 4 → σ :=
    ![⟨u₁, hmem0⟩, ⟨u₂, hmem1⟩, ⟨w₁, hmem2⟩, ⟨w₂, hmem3⟩]
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    have hv := congr_arg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [pts] at hv
    · rfl
    · exact absurd hv hu_ne
    · exact absurd hv hu1_w1
    · exact absurd hv hu1_w2
    · exact absurd hv.symm hu_ne
    · rfl
    · exact absurd hv hu2_w1
    · exact absurd hv hu2_w2
    · exact absurd hv.symm hu1_w1
    · exact absurd hv.symm hu2_w1
    · rfl
    · exact absurd hv hw1_w2
    · exact absurd hv.symm hu1_w2
    · exact absurd hv.symm hu2_w2
    · exact absurd hv.symm hw1_w2
    · rfl
  have hpts_surj : Function.Surjective pts := by
    intro ⟨z, hz⟩
    rw [hσ_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  let e4 : Fin 4 ≃ σ := Equiv.ofBijective pts ⟨hpts_inj, hpts_surj⟩
  let φ : Fin 4 ≃ Fin d := e4.trans e.symm
  have hφ_val : ∀ k : Fin 4, (e (φ k)).1 = (pts k).1 := fun k => by
    simp only [φ, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  let N4 : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => cyclicUnionNonEdge (by omega : 3 ≤ L) modOf (pts i).1 (pts j).1
  let ΔW4 : Matrix (Fin 4) (Fin 4) ℝ := fun i j => ΔW (pts i).1 (pts j).1
  have hA4_eq : ∀ i j : Fin 4,
      perturbedA p N4 ΔW4 i j = perturbedA p Nσ ΔWσ (φ i) (φ j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hφij : φ i ≠ φ j := fun h => hij (φ.injective h)
      rw [perturbedA_off p N4 ΔW4 hij, perturbedA_off p Nσ ΔWσ hφij]
      dsimp only [N4, ΔW4, Nσ, ΔWσ]
      rw [hφ_val i, hφ_val j]
  have hPos4 : PosStable (perturbedA p N4 ΔW4) := PosStable.of_equiv φ hA4_eq hPos
  have hN4 : IsNonEdgeMatrix N4 :=
    ⟨fun i => (cyclicUnionNonEdge_isNonEdgeMatrix (by omega : 3 ≤ L) modOf).1 (pts i).1,
     fun i j => (cyclicUnionNonEdge_isNonEdgeMatrix (by omega : 3 ≤ L) modOf).2 (pts i).1 (pts j).1⟩
  have hΔ4 : ValidPerturb ΔW4 η :=
    ⟨fun i => hΔ.1 (pts i).1,
     fun i j hij => hΔ.2 (pts i).1 (pts j).1 fun heq => hij (hpts_inj (Subtype.ext heq))⟩
  -- Explicit non-edge entries for the non-adjacent pairs (0, 2) and (1, 2):
  have hno_ab : ¬ (a.val + 1) % L = b.val := fun hval => hab_no (Fin.ext hval)
  have hno_ba : ¬ (b.val + 1) % L = a.val := fun hval => hba_no (Fin.ext hval)
  have hN02 : N4 0 2 = 1 := by
    dsimp only [N4, pts, cyclicUnionNonEdge]
    simp [hu1_w1, hu1_m, hw1_m, hab, hno_ba]
  have hN20 : N4 2 0 = 1 := by
    dsimp only [N4, pts, cyclicUnionNonEdge]
    simp [hu1_w1.symm, hu1_m, hw1_m, hab.symm, hno_ab]
  have hN12 : N4 1 2 = 1 := by
    dsimp only [N4, pts, cyclicUnionNonEdge]
    simp [hu2_w1, hu2_m, hw1_m, hab, hno_ba]
  have hN21 : N4 2 1 = 1 := by
    dsimp only [N4, pts, cyclicUnionNonEdge]
    simp [hu2_w1.symm, hu2_m, hw1_m, hab.symm, hno_ab]
  have hN03 : 1 ≤ N4 0 3 + N4 3 0 :=
    cu_diff_mod_nonedge_sum_ge_one (by omega : 3 ≤ L) modOf (by dsimp [pts]; rw [hu1_m, hw2_m]; exact hac)
  have hN13 : 1 ≤ N4 1 3 + N4 3 1 :=
    cu_diff_mod_nonedge_sum_ge_one (by omega : 3 ≤ L) modOf (by dsimp [pts]; rw [hu2_m, hw2_m]; exact hac)
  have hN23 : 1 ≤ N4 2 3 + N4 3 2 :=
    cu_diff_mod_nonedge_sum_ge_one (by omega : 3 ≤ L) modOf (by dsimp [pts]; rw [hw1_m, hw2_m]; exact hbc)
  have hN4_nn : ∀ i j : Fin 4, 0 ≤ N4 i j := fun i j => by rcases hN4.2 i j with h | h <;> linarith
  -- Lower bound L_ne = nonEdgeCount N4 ≥ 7 (in particular ≥ 6):
  have hLne_ge : (6 : ℝ) ≤ nonEdgeCount N4 := by
    unfold nonEdgeCount
    simp only [Fin.sum_univ_four]
    linarith [hN4_nn 0 0, hN4_nn 0 1, hN4_nn 1 0, hN4_nn 1 1, hN4_nn 2 2, hN4_nn 3 3]
  -- Lower bound B = bidirNonEdgeCount N4 ≥ 2 (from pairs (0, 2) and (1, 2)):
  have hB_ge : (2 : ℝ) ≤ bidirNonEdgeCount N4 := by
    unfold bidirNonEdgeCount
    have hsub : ({((0 : Fin 4), (2 : Fin 4)), ((1 : Fin 4), (2 : Fin 4))} : Finset (Fin 4 × Fin 4)) ⊆
        Finset.univ.filter (fun q : Fin 4 × Fin 4 => q.1 < q.2) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun q : Fin 4 × Fin 4 => N4 q.1 q.2 * N4 q.2 q.1)
      (fun q _ _ => mul_nonneg (hN4_nn q.1 q.2) (hN4_nn q.2 q.1))
    rw [Finset.sum_pair (by decide : ((0 : Fin 4), (2 : Fin 4)) ≠ ((1 : Fin 4), (2 : Fin 4)))] at hsum_le
    rw [hN02, hN20, hN12, hN21] at hsum_le
    linarith
  -- Apply full_c2_bound on Fin 4:
  have hc2 := full_c2_bound (by omega : 2 ≤ 4) p N4 ΔW4 η hN4 hΔ4 hη0 hη_1e hPos4
  dsimp only at hc2
  set εh : ℝ := epsHat p η
  set th : ℝ := (1 - εh) / εh
  set r : ℝ := (p.δ + p.ε) / εh
  have hεh_pos : 0 < εh := by dsimp [εh, epsHat]; linarith [p.hε_pos]
  have hth_pos : 0 < th := div_pos (by dsimp [εh, epsHat]; linarith) hεh_pos
  have hr_gt2 : 2 < r := by
    dsimp [r, εh, epsHat]
    rw [lt_div_iff₀ (by linarith [p.hε_pos] : 0 < p.ε + η)]
    linarith
  have h1 : 6 * (1 + 2 * th) - th * r * nonEdgeCount N4 - r ^ 2 * bidirNonEdgeCount N4 ≤
      6 + (12 - 6 * r) * th - 2 * r ^ 2 := by
    have hthr_nn : 0 ≤ th * r := mul_nonneg (le_of_lt hth_pos) (by linarith)
    have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    nlinarith
  have h2 : 6 + (12 - 6 * r) * th - 2 * r ^ 2 < 0 := by
    have ht1 : (12 - 6 * r) * th < 0 := mul_neg_of_neg_of_pos (by linarith) hth_pos
    have ht2 : 6 - 2 * r ^ 2 < 0 := by nlinarith
    linarith
  norm_num at hc2
  linarith

/-! ### Part 3: Headline Zero-Leftover Theorem for Quadruped Bound/Trot & Alternating Rings -/

/-- **Theorem 2B (Zero-Leftover Elementary Tight Closure for Quadruped Bound/Trot):**
Let `G = CU(K_{m₁}, ..., K_{m_L})` with `L ≥ 4`, `m_a ∈ {1, 2}`, and no two adjacent `K_2`
modules (`m_a = 2 → m_{a+1} = 1`). For every legal `(ε, δ)` with `δ ≥ (5/3) ε`, every
`0 ≤ η < min(ε / 3, 1 - ε)`, and every valid perturbation `ΔW` of radius `η`:
**NO** nonempty subset `σ ⊆ Fin n` among all `2^n - 1` subsets supports a linearly stable fixed
point (`¬ SupportsStableFP`). Zero leftover configurations, 100% elementary algebra. -/
theorem quadruped_bound_trot_global_cpg
    {n L : ℕ} (hL : 4 ≤ L)
    (modOf : Fin n → Fin L)
    (h_ne : ∀ a : Fin L, (modVertices modOf a).Nonempty)
    (h_sz : ∀ a : Fin L, (modVertices modOf a).card ≤ 2)
    (h_alt : ∀ a : Fin L,
        (modVertices modOf a).card = 2 →
        (modVertices modOf (modNext (by omega : 1 ≤ L) a)).card = 1)
    (p : LegalParams) (η : ℝ) (hη0 : 0 ≤ η)
    (h_delta : (5 : ℝ) / 3 * p.ε ≤ p.δ)
    (hη_eps : η < p.ε / 3)
    (hη_1e : η < 1 - p.ε)
    (ΔW : Matrix (Fin n) (Fin n) ℝ) (hΔ : ValidPerturb ΔW η) :
    ∀ σ : Finset (Fin n), σ.Nonempty →
      ¬ SupportsStableFP p (cyclicUnionNonEdge (by omega : 3 ≤ L) modOf) ΔW σ := by
  have hL3 : 3 ≤ L := by omega
  have hη_m2 : η < p.ε / (2 * ((2 : ℕ) : ℝ) - 1) := by norm_num; exact hη_eps
  intro σ hσ_ne
  set d := σ.card
  have hd_ge1 : 1 ≤ d := Finset.card_pos.mpr hσ_ne
  -- Case 1: d = 1 (single-module exclusion).
  by_cases hd1 : d = 1
  · obtain ⟨i0, hσ_eq⟩ := Finset.card_eq_one.mp hd1
    intro hFP
    exact cu_single_module_excl hL3 (by omega : 1 ≤ 2) modOf h_ne h_sz p η hη0 hη_m2 hη_1e
      σ hσ_ne (modOf i0) (fun i hi => by rw [hσ_eq, Finset.mem_singleton] at hi; rw [hi])
      ΔW hΔ (supportsStableFP_to_hasInvasionFreePosFP hFP)
  -- Case 2: d ≥ 5 (Collatz–Wielandt with Δ_in ≤ 2 from alternating topology).
  · by_cases hd5 : 5 ≤ d
    · intro hFP
      dsimp only [SupportsStableFP] at hFP
      set e : Fin d ≃ σ := (Fintype.equivFinOfCardEq (Fintype.card_coe σ)).symm
      set Nσ : Matrix (Fin d) (Fin d) ℝ :=
        fun u v => cyclicUnionNonEdge hL3 modOf (e u).1 (e v).1
      set ΔWσ : Matrix (Fin d) (Fin d) ℝ := fun u v => ΔW (e u).1 (e v).1
      obtain ⟨_, _, _, _, hPos⟩ := hFP
      have hNσ : IsNonEdgeMatrix Nσ :=
        ⟨fun u => (cyclicUnionNonEdge_isNonEdgeMatrix hL3 modOf).1 (e u).1,
         fun u v => (cyclicUnionNonEdge_isNonEdgeMatrix hL3 modOf).2 (e u).1 (e v).1⟩
      have hΔσ : ValidPerturb ΔWσ η :=
        ⟨fun u => hΔ.1 (e u).1,
         fun u v huv => hΔ.2 (e u).1 (e v).1 fun heq => huv (e.injective (Subtype.ext heq))⟩
      have hindeg2 : ∀ u : Fin d, ((Finset.univ.erase u).filter (fun v => Nσ u v = 0)).card ≤ 2 := by
        intro u
        have hcard_eq :
            ((Finset.univ.erase u).filter (fun v => Nσ u v = 0)).card =
            ((σ.erase (e u).1).filter (fun j => cyclicUnionNonEdge hL3 modOf (e u).1 j = 0)).card := by
          refine Finset.card_bij (fun v _ => (e v).1) ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_filter, Finset.mem_erase] at hv ⊢
            refine ⟨⟨?_, (e v).2⟩, hv.2⟩
            intro heq; exact hv.1.1 (e.injective (Subtype.ext heq))
          · intro v₁ _ v₂ _ heq; exact e.injective (Subtype.ext heq)
          · intro j hj
            rw [Finset.mem_filter, Finset.mem_erase] at hj
            let v := e.symm ⟨j, hj.1.2⟩
            refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩, ?_⟩,
              by simp [v]⟩
            · intro hvu
              have : (e v).1 = (e u).1 := congr_arg (fun z => (e z).1) hvu
              simp [v] at this; exact hj.1.1 this
            · dsimp only [Nσ]; simpa [v] using hj.2
        rw [hcard_eq]
        exact alt_cu_indegree_le_two hL modOf h_sz h_alt σ (e u).1
      have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
      have hη_cw : η < (((d : ℝ) - 1 - ((2 : ℕ) : ℝ)) * p.δ - ((2 : ℕ) : ℝ) * p.ε) / ((d : ℝ) - 1) := by
        have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
        rw [lt_div_iff₀ hd1_pos]
        norm_num
        nlinarith [p.hε_pos]
      exact low_indegree_exclusion (by omega : 1 ≤ 2) (by omega : 2 + 2 ≤ d)
        p Nσ ΔWσ η hNσ hindeg2 hΔσ hη_1e hη_cw hPos
    -- Remaining cases: d ∈ {2, 3, 4}.
    · by_cases hd2 : d = 2
      · -- Case 3: d = 2 (either 1-module or 2-module).
        obtain ⟨u, v, huv, hσ_eq⟩ := Finset.card_eq_two.mp hd2
        by_cases hmod : modOf u = modOf v
        · intro hFP
          exact cu_single_module_excl hL3 (by omega : 1 ≤ 2) modOf h_ne h_sz p η hη0 hη_m2 hη_1e
            σ hσ_ne (modOf u)
            (fun i hi => by
              rw [hσ_eq, Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> simp [hmod])
            ΔW hΔ (supportsStableFP_to_hasInvasionFreePosFP hFP)
        · refine cu_two_module_excl hL3 (by omega : 1 ≤ 2) modOf h_sz p η hη0 hη_m2
            σ (modOf u) (modOf v) hmod ?_ ?_ ?_ ΔW hΔ
          · exact ⟨u, Finset.mem_filter.mpr ⟨by rw [hσ_eq]; simp, rfl⟩⟩
          · exact ⟨v, Finset.mem_filter.mpr ⟨by rw [hσ_eq]; simp, rfl⟩⟩
          · intro i hi
            rw [hσ_eq, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> simp
      · -- Now d ∈ {3, 4}. First check if all module slices have size ≤ 1 (Δ_in ≤ 1 CW).
        have hd34 : d = 3 ∨ d = 4 := by omega
        by_cases hall1 : ∀ a : Fin L, (σ.filter (fun z => modOf z = a)).card ≤ 1
        · intro hFP
          dsimp only [SupportsStableFP] at hFP
          set e : Fin d ≃ σ := (Fintype.equivFinOfCardEq (Fintype.card_coe σ)).symm
          set Nσ : Matrix (Fin d) (Fin d) ℝ :=
            fun u v => cyclicUnionNonEdge hL3 modOf (e u).1 (e v).1
          set ΔWσ : Matrix (Fin d) (Fin d) ℝ := fun u v => ΔW (e u).1 (e v).1
          obtain ⟨_, _, _, _, hPos⟩ := hFP
          have hNσ : IsNonEdgeMatrix Nσ :=
            ⟨fun u => (cyclicUnionNonEdge_isNonEdgeMatrix hL3 modOf).1 (e u).1,
             fun u v => (cyclicUnionNonEdge_isNonEdgeMatrix hL3 modOf).2 (e u).1 (e v).1⟩
          have hΔσ : ValidPerturb ΔWσ η :=
            ⟨fun u => hΔ.1 (e u).1,
             fun u v huv => hΔ.2 (e u).1 (e v).1 fun heq => huv (e.injective (Subtype.ext heq))⟩
          have hindeg1 : ∀ u : Fin d, ((Finset.univ.erase u).filter (fun v => Nσ u v = 0)).card ≤ 1 := by
            intro u
            have hcard_eq :
                ((Finset.univ.erase u).filter (fun v => Nσ u v = 0)).card =
                ((σ.erase (e u).1).filter (fun j => cyclicUnionNonEdge hL3 modOf (e u).1 j = 0)).card := by
              refine Finset.card_bij (fun v _ => (e v).1) ?_ ?_ ?_
              · intro v hv
                rw [Finset.mem_filter, Finset.mem_erase] at hv ⊢
                refine ⟨⟨?_, (e v).2⟩, hv.2⟩
                intro heq; exact hv.1.1 (e.injective (Subtype.ext heq))
              · intro v₁ _ v₂ _ heq; exact e.injective (Subtype.ext heq)
              · intro j hj
                rw [Finset.mem_filter, Finset.mem_erase] at hj
                let v := e.symm ⟨j, hj.1.2⟩
                refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩, ?_⟩,
                  by simp [v]⟩
                · intro hvu
                  have : (e v).1 = (e u).1 := congr_arg (fun z => (e z).1) hvu
                  simp [v] at this; exact hj.1.1 this
                · dsimp only [Nσ]; simpa [v] using hj.2
            rw [hcard_eq]
            exact single_per_mod_indegree_le_one hL3 modOf σ hall1 (e u).1 (e u).2
          have hmono := low_indegree_threshold_mono (Δ_in := 1) (by omega : 1 + 2 ≤ d) p
          have hη_cw : η < (((d : ℝ) - 1 - ((1 : ℕ) : ℝ)) * p.δ - ((1 : ℕ) : ℝ) * p.ε) / ((d : ℝ) - 1) := by
            have hbase : (p.δ - ((1 : ℕ) : ℝ) * p.ε) / (((1 : ℕ) : ℝ) + 1) = (p.δ - p.ε) / 2 := by
              norm_num
            linarith
          exact low_indegree_exclusion (le_refl 1) (by omega : 1 + 2 ≤ d)
            p Nσ ΔWσ η hNσ hindeg1 hΔσ hη_1e hη_cw hPos
        · -- Otherwise, some module a has slice size = 2 in σ.
          push Not at hall1
          obtain ⟨a, ha_gt1⟩ := hall1
          set σa := σ.filter (fun z => modOf z = a) with hσa_def
          have hσa_le2 : σa.card ≤ 2 :=
            le_trans (Finset.card_le_card fun z hz =>
              (mem_modVertices modOf a z).mpr (Finset.mem_filter.mp hz).2) (h_sz a)
          have hσa_eq2 : σa.card = 2 := by omega
          obtain ⟨u₁, u₂, hu_ne, hσa_pair⟩ := Finset.card_eq_two.mp hσa_eq2
          have hu1_in : u₁ ∈ σ.filter (fun z => modOf z = a) := by rw [← hσa_def, hσa_pair]; simp
          have hu2_in : u₂ ∈ σ.filter (fun z => modOf z = a) := by rw [← hσa_def, hσa_pair]; simp
          have hu1_mem : u₁ ∈ σ := (Finset.mem_filter.mp hu1_in).1
          have hu1_m : modOf u₁ = a := (Finset.mem_filter.mp hu1_in).2
          have hu2_mem : u₂ ∈ σ := (Finset.mem_filter.mp hu2_in).1
          have hu2_m : modOf u₂ = a := (Finset.mem_filter.mp hu2_in).2
          let σrest := σ \ σa
          have hσa_sub : σa ⊆ σ := Finset.filter_subset _ _
          have hrest_card : σrest.card = d - 2 := by
            rw [Finset.card_sdiff_of_subset hσa_sub, hσa_eq2]
          rcases hd34 with hd3 | hd4
          · -- Subcase d = 3: σrest has size 1, so σ spans exactly 2 modules!
            have hrest1 : σrest.card = 1 := by omega
            obtain ⟨w, hrest_eq⟩ := Finset.card_eq_one.mp hrest1
            have hw_mem_rest : w ∈ σrest := by rw [hrest_eq]; simp
            have hw_mem : w ∈ σ := (Finset.mem_sdiff.mp hw_mem_rest).1
            have hw_not_a : modOf w ≠ a := by
              intro hwa
              exact (Finset.mem_sdiff.mp hw_mem_rest).2 (Finset.mem_filter.mpr ⟨hw_mem, hwa⟩)
            refine cu_two_module_excl hL3 (by omega : 1 ≤ 2) modOf h_sz p η hη0 hη_m2
              σ a (modOf w) hw_not_a.symm ?_ ?_ ?_ ΔW hΔ
            · exact ⟨u₁, Finset.mem_filter.mpr ⟨hu1_mem, hu1_m⟩⟩
            · exact ⟨w, Finset.mem_filter.mpr ⟨hw_mem, rfl⟩⟩
            · intro i hi
              by_cases hia : modOf i = a
              · exact Or.inl hia
              · right
                have hi_rest : i ∈ σrest :=
                  Finset.mem_sdiff.mpr ⟨hi, fun hf => hia (Finset.mem_filter.mp hf).2⟩
                rw [hrest_eq, Finset.mem_singleton] at hi_rest
                rw [hi_rest]
          · -- Subcase d = 4: σrest has size 2, say {w₁, w₂}.
            have hrest2 : σrest.card = 2 := by omega
            obtain ⟨w₁, w₂, hw_ne, hrest_pair⟩ := Finset.card_eq_two.mp hrest2
            have hw1_rest : w₁ ∈ σrest := by rw [hrest_pair]; simp
            have hw2_rest : w₂ ∈ σrest := by rw [hrest_pair]; simp
            have hw1_mem : w₁ ∈ σ := (Finset.mem_sdiff.mp hw1_rest).1
            have hw2_mem : w₂ ∈ σ := (Finset.mem_sdiff.mp hw2_rest).1
            have hw1_not_a : modOf w₁ ≠ a := fun h =>
              (Finset.mem_sdiff.mp hw1_rest).2 (Finset.mem_filter.mpr ⟨hw1_mem, h⟩)
            have hw2_not_a : modOf w₂ ≠ a := fun h =>
              (Finset.mem_sdiff.mp hw2_rest).2 (Finset.mem_filter.mpr ⟨hw2_mem, h⟩)
            have hσ_four : σ = {u₁, u₂, w₁, w₂} := by
              have hu := Finset.union_sdiff_of_subset hσa_sub
              change σa ∪ σrest = σ at hu
              rw [← hu, hσa_pair, hrest_pair]
              ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            let b := modOf w₁
            let c := modOf w₂
            by_cases hbc : b = c
            · -- Both w₁, w₂ lie in the same module b ≠ a ⇒ σ spans 2 modules ⇒ cu_two_module_excl!
              refine cu_two_module_excl hL3 (by omega : 1 ≤ 2) modOf h_sz p η hη0 hη_m2
                σ a b hw1_not_a.symm ?_ ?_ ?_ ΔW hΔ
              · exact ⟨u₁, Finset.mem_filter.mpr ⟨hu1_mem, hu1_m⟩⟩
              · exact ⟨w₁, Finset.mem_filter.mpr ⟨hw1_mem, rfl⟩⟩
              · intro i hi
                rw [hσ_four] at hi
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with rfl | rfl | rfl | rfl
                · exact Or.inl hu1_m
                · exact Or.inl hu2_m
                · exact Or.inr rfl
                · exact Or.inr hbc.symm
            · -- Three distinct modules a, b, c with block sizes (2, 1, 1).
              have hab : a ≠ b := hw1_not_a.symm
              have hac : a ≠ c := hw2_not_a.symm
              -- Check whether b is non-adjacent to a, or c is non-adjacent to a, or {b, c} = {a⁻, a⁺}.
              by_cases hb_adj : modNext (by omega : 1 ≤ L) b = a ∨ modNext (by omega : 1 ≤ L) a = b
              · by_cases hc_adj : modNext (by omega : 1 ≤ L) c = a ∨ modNext (by omega : 1 ≤ L) a = c
                · -- Both b and c are adjacent to a, so {b, c} = {a⁻, a⁺}: 3-block chain (1, 2, 1) ⇒ Farkas!
                  let aPrev := modPrev (by omega : 1 ≤ L) a
                  let aNext := modNext (by omega : 1 ≤ L) a
                  let aNext2 := modNext (by omega : 1 ≤ L) aNext
                  -- Helper: build the Farkas exclusion given (w_prev, w_next) in (aPrev, aNext).
                  have hfarkas : ∀ (wp wn : Fin n),
                      modOf wp = aPrev → modOf wn = aNext →
                      σ = {wp} ∪ σa ∪ {wn} →
                      ¬ SupportsStableFP p (cyclicUnionNonEdge hL3 modOf) ΔW σ := by
                    intro wp wn hwp hwn hσ_chain hFP
                    have hinv := supportsStableFP_to_hasInvasionFreePosFP hFP
                    rw [hσ_chain] at hinv
                    obtain ⟨v, hv_mem⟩ := h_ne aNext2
                    have hv_m : modOf v = aNext2 := (mem_modVertices modOf aNext2 v).mp hv_mem
                    -- Distinctness of the 4 consecutive modules aPrev, a, aNext, aNext2 (since L ≥ 4):
                    have h_aP_a : aPrev ≠ a := modPrev_ne_self (by omega : 2 ≤ L) a
                    have h_a_aN : a ≠ aNext := (modNext_ne_self (by omega : 2 ≤ L) a).symm
                    have h_aP_aN : aPrev ≠ aNext := (modNext_ne_modPrev hL3 a).symm
                    have h_aN2_aP : aNext2 ≠ aPrev := by
                      intro heq
                      have hstep : modNext (by omega : 1 ≤ L) aNext2 = a := by
                        rw [heq]; exact modNext_modPrev (by omega : 1 ≤ L) a
                      exact modNext_three_ne_self hL a hstep
                    have h_aN2_a : aNext2 ≠ a := modNext_two_ne_self hL3 a
                    have h_aN2_aN : aNext2 ≠ aNext := modNext_ne_self (by omega : 2 ≤ L) aNext
                    have h_disj12 : Disjoint ({wp} : Finset (Fin n)) σa := by
                      rw [Finset.disjoint_singleton_left]
                      intro hmem
                      exact h_aP_a (hwp.symm.trans (Finset.mem_filter.mp hmem).2)
                    have h_disj13 : Disjoint ({wp} : Finset (Fin n)) ({wn} : Finset (Fin n)) := by
                      rw [Finset.disjoint_singleton]
                      intro h; exact h_aP_aN (hwp.symm.trans ((congr_arg modOf h).trans hwn))
                    have h_disj23 : Disjoint σa ({wn} : Finset (Fin n)) := by
                      rw [Finset.disjoint_singleton_right]
                      intro hmem
                      exact h_a_aN ((Finset.mem_filter.mp hmem).2.symm.trans hwn)
                    have hv_out : v ∉ ({wp} : Finset (Fin n)) ∧ v ∉ σa ∧ v ∉ ({wn} : Finset (Fin n)) := by
                      refine ⟨?_, ?_, ?_⟩
                      · simp only [Finset.mem_singleton]
                        intro h; exact h_aN2_aP (hv_m.symm.trans ((congr_arg modOf h).trans hwp))
                      · intro h
                        exact h_aN2_a (hv_m.symm.trans (Finset.mem_filter.mp h).2)
                      · simp only [Finset.mem_singleton]
                        intro h; exact h_aN2_aN (hv_m.symm.trans ((congr_arg modOf h).trans hwn))
                    have hσa_ne : σa.Nonempty := ⟨u₁, by rw [hσa_pair]; simp⟩
                    refine three_block_chain_farkas_excl_matrix p η hη0 hη_eps
                      (cyclicUnionNonEdge hL3 modOf) {wp} σa {wn} v
                      (Finset.card_singleton wp) hσa_ne (Finset.singleton_nonempty wn)
                      h_disj12 h_disj13 h_disj23 hv_out ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ΔW hΔ hinv
                    · -- clq₂: σa is a clique
                      intro i hi j hj hij
                      unfold cyclicUnionNonEdge
                      simp [hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
                    · -- fwd₁₂: {wp} → σa
                      intro i hi j hj
                      have hj_eq : j = wp := Finset.mem_singleton.mp hj
                      rw [hj_eq]
                      have hij : i ≠ wp := fun h => by
                        subst h; exact Finset.disjoint_left.mp h_disj12 (Finset.mem_singleton_self i) hi
                      unfold cyclicUnionNonEdge
                      have hstep : ((modOf wp).val + 1) % L = (modOf i).val := by
                        rw [hwp, (Finset.mem_filter.mp hi).2]
                        exact congr_arg Fin.val (modNext_modPrev (by omega : 1 ≤ L) a)
                      simp [hij, hstep]
                    · -- noback₂₁: σa ↛ {wp}
                      intro i hi j hj
                      have hi_eq : i = wp := Finset.mem_singleton.mp hi
                      rw [hi_eq]
                      have hij : wp ≠ j := fun h => by
                        subst h; exact Finset.disjoint_left.mp h_disj12 (Finset.mem_singleton_self wp) hj
                      have hmj : modOf j = a := (Finset.mem_filter.mp hj).2
                      have hno : ¬ (a.val + 1) % L = aPrev.val := fun hval =>
                        h_aP_aN ((Fin.ext hval : aNext = aPrev).symm)
                      unfold cyclicUnionNonEdge
                      simp [hij, hwp, hmj, h_aP_a, hno]
                    · -- noback₃₁: {wn} ↛ {wp}
                      intro i hi j hj
                      have hi_eq : i = wp := Finset.mem_singleton.mp hi
                      have hj_eq : j = wn := Finset.mem_singleton.mp hj
                      rw [hi_eq, hj_eq]
                      have hij : wp ≠ wn := fun h =>
                        h_aP_aN (hwp.symm.trans ((congr_arg modOf h).trans hwn))
                      have hno : ¬ (aNext.val + 1) % L = aPrev.val := fun hval =>
                        h_aN2_aP (Fin.ext hval)
                      unfold cyclicUnionNonEdge
                      simp [hij, hwp, hwn, h_aP_aN, hno]
                    · -- noback₃₂: {wn} ↛ σa
                      intro i hi j hj
                      have hj_eq : j = wn := Finset.mem_singleton.mp hj
                      rw [hj_eq]
                      have hij : i ≠ wn := fun h => by
                        subst h; exact Finset.disjoint_left.mp h_disj23 hi (Finset.mem_singleton_self i)
                      have hmi : modOf i = a := (Finset.mem_filter.mp hi).2
                      have hno : ¬ (aNext.val + 1) % L = a.val := fun hval =>
                        h_aN2_a (Fin.ext hval)
                      unfold cyclicUnionNonEdge
                      simp [hij, hmi, hwn, h_a_aN, hno]
                    · -- off₃: {wn} → v
                      intro j hj
                      have hj_eq : j = wn := Finset.mem_singleton.mp hj
                      rw [hj_eq]
                      have hvj : v ≠ wn := fun h =>
                        h_aN2_aN (hv_m.symm.trans ((congr_arg modOf h).trans hwn))
                      unfold cyclicUnionNonEdge
                      have hstep : ((modOf wn).val + 1) % L = (modOf v).val := by
                        rw [hwn, hv_m]; rfl
                      simp [hvj, hstep]
                    · -- off₁: {wp} ↛ v
                      intro j hj
                      have hj_eq : j = wp := Finset.mem_singleton.mp hj
                      rw [hj_eq]
                      have hvj : v ≠ wp := fun h =>
                        h_aN2_aP (hv_m.symm.trans ((congr_arg modOf h).trans hwp))
                      have hno : ¬ (aPrev.val + 1) % L = aNext2.val := fun hval => by
                        have h1 : a = aNext2 :=
                          (modNext_modPrev (by omega : 1 ≤ L) a).symm.trans (Fin.ext hval)
                        exact h_aN2_a h1.symm
                      unfold cyclicUnionNonEdge
                      simp [hvj, hv_m, hwp, h_aN2_aP, hno]
                    · -- off₂: σa ↛ v
                      intro j hj
                      have hvj : v ≠ j := fun h => by subst h; exact hv_out.2.1 hj
                      have hmj : modOf j = a := (Finset.mem_filter.mp hj).2
                      have hno : ¬ (a.val + 1) % L = aNext2.val := fun hval =>
                        h_aN2_aN (Fin.ext hval).symm
                      unfold cyclicUnionNonEdge
                      simp [hvj, hv_m, hmj, h_aN2_a, hno]
                  -- Match (b, c) to (aPrev, aNext) or (aNext, aPrev).
                  rcases hb_adj with hbP | hbN <;> rcases hc_adj with hcP | hcN
                  · exfalso
                    have hb_eq : b = aPrev := (modPrev_eq_iff (by omega : 1 ≤ L) b a).mpr hbP
                    have hc_eq : c = aPrev := (modPrev_eq_iff (by omega : 1 ≤ L) c a).mpr hcP
                    exact hbc (hb_eq.trans hc_eq.symm)
                  · refine hfarkas w₁ w₂
                      ((modPrev_eq_iff (by omega : 1 ≤ L) b a).mpr hbP) hcN.symm ?_
                    rw [hσ_four, hσa_pair]
                    ext z
                    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro (rfl | rfl | rfl | rfl) <;> simp
                    · rintro ((rfl | rfl | rfl) | rfl) <;> simp
                  · refine hfarkas w₂ w₁
                      ((modPrev_eq_iff (by omega : 1 ≤ L) c a).mpr hcP) hbN.symm ?_
                    rw [hσ_four, hσa_pair]
                    ext z
                    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro (rfl | rfl | rfl | rfl) <;> simp
                    · rintro ((rfl | rfl | rfl) | rfl) <;> simp
                  · exfalso
                    exact hbc (hbN.symm.trans hcN)
                · -- c is non-adjacent to a: swap (w₁, w₂) and apply d4_non_chain_c2_excl.
                  push Not at hc_adj
                  refine d4_non_chain_c2_excl hL modOf p η hη0 h_delta hη_eps hη_1e ΔW hΔ
                    σ u₁ u₂ w₂ w₁ hu_ne a c b hac hab (Ne.symm hbc) hu1_m hu2_m rfl rfl
                    hc_adj.1 hc_adj.2 ?_
                  rw [hσ_four]
                  ext z
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro (rfl | rfl | rfl | rfl) <;> simp
                  · rintro (rfl | rfl | rfl | rfl) <;> simp
              · -- b is non-adjacent to a: directly apply d4_non_chain_c2_excl.
                push Not at hb_adj
                exact d4_non_chain_c2_excl hL modOf p η hη0 h_delta hη_eps hη_1e ΔW hΔ
                  σ u₁ u₂ w₁ w₂ hu_ne a b c hab hac hbc hu1_m hu2_m rfl rfl
                  hb_adj.1 hb_adj.2 hσ_four

/-! ### Part 4: Direct Instantiation to 6-Neuron Quadruped Bound/Trot `CU(K_2, K_1, K_2, K_1)` -/

/-- Canonical module assignment for the 6-neuron quadruped Bound/Trot CPG `CU(K_2, K_1, K_2, K_1)`:
vertices `{0, 1}` in `K_2^(0)`, `{2}` in `K_1^(1)`, `{3, 4}` in `K_2^(2)`, `{5}` in `K_1^(3)`. -/
def quadrupedBoundTrotModOf : Fin 6 → Fin 4 := ![0, 0, 1, 2, 2, 3]

/-- **Corollary (Canonical 6-Neuron Quadruped Bound/Trot Global CPG Robustness):**
For `CU(K_2, K_1, K_2, K_1)` on `n = 6` neurons at `δ ≥ (5/3) ε` and `0 ≤ η < min(ε / 3, 1 - ε)`,
none of the `2^6 - 1 = 63` nonempty subsets admits a linearly stable fixed point. -/
theorem quadruped_bound_trot_n6_global_cpg
    (p : LegalParams) (η : ℝ) (hη0 : 0 ≤ η)
    (h_delta : (5 : ℝ) / 3 * p.ε ≤ p.δ)
    (hη_eps : η < p.ε / 3) (hη_1e : η < 1 - p.ε)
    (ΔW : Matrix (Fin 6) (Fin 6) ℝ) (hΔ : ValidPerturb ΔW η) :
    ∀ σ : Finset (Fin 6), σ.Nonempty →
      ¬ SupportsStableFP p (cyclicUnionNonEdge (by omega : 3 ≤ 4) quadrupedBoundTrotModOf) ΔW σ := by
  refine quadruped_bound_trot_global_cpg (by omega : 4 ≤ 4) quadrupedBoundTrotModOf ?_ ?_ ?_
    p η hη0 h_delta hη_eps hη_1e ΔW hΔ
  · intro a; fin_cases a <;> decide
  · intro a; fin_cases a <;> decide
  · intro a; fin_cases a <;> decide

end ModularCTLN
