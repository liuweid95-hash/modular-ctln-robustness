import ModularCTLN.ModularBasic
import ModularCTLN.FeedforwardExclusion
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Matrix

/-!
# Model 2A: Modular Cyclic Union CPGs & Automatic Collatz–Wielandt Closure (Paper 5, Theorem 2A)

This module formalizes Section 4 (Theorem 2A) of Paper 5 for modular cyclic unions of cliques
`G = CU(K_{m₁}, ..., K_{m_L})` (`L ≥ 3`, `1 ≤ m_a ≤ m`):

1. `cu_single_module_excl`: Every nonempty support `σ` contained in a single module `K_{m_a}` is
   excluded via off-neuron invasion from the nonempty successor module `K_{m_{a+1}}` whenever
   `0 ≤ η < ε / (2m - 1)` and `η < 1 - ε`.
2. `two_disjoint_cliques_not_posStable`: Exact zero-sqrt singular-value + homotopy proof that
   any disjoint union of two cliques `K_{d₁} ⊔ K_{d₂}` (`1 ≤ d₁, d₂ ≤ m`) has `det(Ã) < 0`
   (hence `¬ PosStable Ã`) for ALL legal `(ε, δ)` and `0 ≤ η < ε / (2m - 1)`.
3. `cu_two_module_excl`: Every support spanning exactly two modules `a ≠ b` is excluded under
   `0 ≤ η < ε / (2m - 1)` — adjacent pairs via `FeedforwardExclusion.two_block_feedforward_excl_matrix`
   and non-adjacent pairs via `two_disjoint_cliques_not_posStable`.
4. `cu_large_support_cw_excl`: Every vertex of `CU(K_{m₁}, ..., K_{m_L})` has in-degree at most
   `2m - 1`, so Paper 4's `low_indegree_exclusion` (Collatz–Wielandt) automatically excludes every
   support of cardinality `d ≥ 4m - 1` whenever `δ ≥ ((2m + 1) / (2m - 1)) * ε` and
   `0 ≤ η < min(ε / (2m - 1), 1 - ε)`.
-/

open Matrix BigOperators PerturbedCTLN

namespace ModularCTLN

/-! ### Part 1: Single-Module Exclusion via Successor Off-Neuron Invasion -/

/-- **Theorem 2A (Single-Module Exclusion):**
In `CU(K_{m₁}, ..., K_{m_L})` (`L ≥ 3`, `1 ≤ m`, module sizes `≤ m` and nonempty successor module),
no nonempty subset `σ` contained in a single module `a` admits an invasion-free positive fixed point
(in particular `¬ SupportsStableFP`) whenever `0 ≤ η < ε / (2m - 1)` and `η < 1 - ε`. -/
theorem cu_single_module_excl
    {n L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m)
    (modOf : Fin n → Fin L)
    (h_nonempty : ∀ a : Fin L, (modVertices modOf a).Nonempty)
    (h_bound : ∀ a : Fin L, (modVertices modOf a).card ≤ m)
    (p : LegalParams) (η : ℝ) (hη0 : 0 ≤ η)
    (hη_eps : η < p.ε / (2 * (m : ℝ) - 1))
    (hη_1e : η < 1 - p.ε)
    (σ : Finset (Fin n)) (hσ_ne : σ.Nonempty)
    (a : Fin L) (hσ_in : ∀ i ∈ σ, modOf i = a)
    (ΔW : Matrix (Fin n) (Fin n) ℝ) (hΔ : ValidPerturb ΔW η) :
    ¬ HasInvasionFreePosFP p (cyclicUnionNonEdge hL modOf) ΔW σ := by
  rintro ⟨x, hx_pos, hx_eq, hoff⟩
  let d : ℝ := (σ.card : ℝ)
  have hd_ge1_nat : 1 ≤ σ.card := Finset.card_pos.mpr hσ_ne
  have hd_le_m_nat : σ.card ≤ m := by
    have hsub : σ ⊆ modVertices modOf a := fun i hi => (mem_modVertices modOf a i).mpr (hσ_in i hi)
    exact le_trans (Finset.card_le_card hsub) (h_bound a)
  have hd_ge1 : (1 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hd_ge1_nat
  have hd_le_m : d ≤ (m : ℝ) := by dsimp only [d]; exact_mod_cast hd_le_m_nat
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hη_mul_m : (2 * (m : ℝ) - 1) * η < p.ε := by
    rwa [lt_div_iff₀ h2m1_pos, mul_comm] at hη_eps
  have hη_mul_d : (2 * d - 1) * η < p.ε := by nlinarith
  let S : ℝ := ∑ j ∈ σ, x j
  have hS_pos : 0 < S := Finset.sum_pos hx_pos hσ_ne
  let b : Fin L := modNext (by omega : 1 ≤ L) a
  have hba : b ≠ a := modNext_ne_self (by omega : 2 ≤ L) a
  obtain ⟨v, hv_mem⟩ := h_nonempty b
  have hv_mod : modOf v = b := (mem_modVertices modOf b v).mp hv_mem
  have hv_not : v ∉ σ := by
    intro hvσ
    exact hba (hv_mod.symm.trans (hσ_in v hvσ))
  have hrow : ∀ i ∈ σ, (1 - p.ε - η) * S + (p.ε + η) * x i ≤ 1 := by
    intro i hi
    have h1 := hx_eq i hi
    have hsum_er : ∑ j ∈ σ.erase i, x j = S - x i := by
      have hsp := Finset.add_sum_erase σ x hi
      linarith
    have hge : (1 - p.ε - η) * (S - x i) ≤
        ∑ j ∈ σ.erase i, perturbedA p (cyclicUnionNonEdge hL modOf) ΔW i j * x j := by
      rw [← hsum_er, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_erase] at hj
      have hij : i ≠ j := hj.1.symm
      have hNij : cyclicUnionNonEdge hL modOf i j = 0 := by
        unfold cyclicUnionNonEdge
        simp [hij, hσ_in i hi, hσ_in j hj.2]
      rw [perturbedA_off p _ ΔW hij, hNij, mul_zero, add_zero]
      have hhi : ΔW i j ≤ η := (abs_le.mp (hΔ.2 i j hij)).2
      nlinarith [hx_pos j hj.2]
    linarith
  have hS_ub : (d - (d - 1) * (p.ε + η)) * S ≤ d := by
    have hsum := Finset.sum_le_sum hrow
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum] at hsum
    have hSeq : ∑ i ∈ σ, x i = S := rfl
    change d * ((1 - p.ε - η) * S) + (p.ε + η) * (∑ i ∈ σ, x i) ≤ d at hsum
    rw [hSeq] at hsum
    linarith
  have hS_lb : 1 < (1 - p.ε + η) * S := by
    have hneg := hoff v hv_not
    have hge : -(1 - p.ε + η) * S ≤
        ∑ j ∈ σ, ((-1 + p.ε - (p.δ + p.ε) * cyclicUnionNonEdge hL modOf v j) + ΔW v j) * x j := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hvj : v ≠ j := by intro heq; subst heq; exact hv_not hj
      have hNvj : cyclicUnionNonEdge hL modOf v j = 0 := by
        unfold cyclicUnionNonEdge
        have hstep : ((modOf j).val + 1) % L = (modOf v).val := by
          rw [hσ_in j hj, hv_mod]; rfl
        simp [hvj, hstep]
      rw [hNvj, mul_zero, sub_zero]
      have hlo : -η ≤ ΔW v j := (abs_le.mp (hΔ.2 v j hvj)).1
      nlinarith [hx_pos j hj]
    linarith
  have hd_pos : 0 < d := by linarith
  have h1e_pos : 0 < 1 - p.ε + η := by linarith [p.h_one_sub_ε_pos]
  have hcoef_pos : 0 < d - (d - 1) * (p.ε + η) := by nlinarith
  have hprod1 : (d - (d - 1) * (p.ε + η)) * 1 < (d - (d - 1) * (p.ε + η)) * ((1 - p.ε + η) * S) :=
    mul_lt_mul_of_pos_left hS_lb hcoef_pos
  have hprod2 : (1 - p.ε + η) * ((d - (d - 1) * (p.ε + η)) * S) ≤ (1 - p.ε + η) * d :=
    mul_le_mul_of_nonneg_left hS_ub (le_of_lt h1e_pos)
  linarith

/-! ### Part 2: Non-Adjacent Two-Clique Exclusion (`det(Ã) < 0` via Singular Value & Homotopy) -/

private abbrev TwoBlkIdx (r₁ r₂ : ℕ) := Fin 2 ⊕ (Fin r₁ ⊕ Fin r₂)

private def twoBlkSide {r₁ r₂ : ℕ} : TwoBlkIdx r₁ r₂ → Bool
  | Sum.inl 0 => false
  | Sum.inl 1 => true
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr _) => true

private def twoBlkNonEdge {r₁ r₂ : ℕ} : Matrix (TwoBlkIdx r₁ r₂) (TwoBlkIdx r₁ r₂) ℝ :=
  fun u v => if twoBlkSide u = twoBlkSide v then 0 else 1

private def twoBlkA0 {r₁ r₂ : ℕ} (p : LegalParams) :
    Matrix (TwoBlkIdx r₁ r₂) (TwoBlkIdx r₁ r₂) ℝ :=
  fun u v =>
    if u = v then 1
    else (1 - p.ε) + (p.δ + p.ε) * twoBlkNonEdge u v

private def twoBlkBasis {r₁ r₂ : ℕ} : Matrix (TwoBlkIdx r₁ r₂) (TwoBlkIdx r₁ r₂) ℝ :=
  fun u v =>
    match v with
    | Sum.inl 0 => if twoBlkSide u = false then 1 else 0
    | Sum.inl 1 => if twoBlkSide u = true then 1 else 0
    | Sum.inr (Sum.inl i) =>
        match u with
        | Sum.inl 0 => -1
        | Sum.inr (Sum.inl i') => if i' = i then 1 else 0
        | _ => 0
    | Sum.inr (Sum.inr j) =>
        match u with
        | Sum.inl 1 => -1
        | Sum.inr (Sum.inr j') => if j' = j then 1 else 0
        | _ => 0

private def twoBlkQuotient (r₁ r₂ : ℕ) (p : LegalParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d₁ : ℝ := (r₁ : ℝ) + 1
  let d₂ : ℝ := (r₂ : ℝ) + 1
  !![d₁ - (r₁ : ℝ) * p.ε, d₂ * (1 + p.δ);
     d₁ * (1 + p.δ), d₂ - (r₂ : ℝ) * p.ε]

private lemma twoBlkBasis_det_ne_zero (r₁ r₂ : ℕ) :
    (twoBlkBasis (r₁ := r₁) (r₂ := r₂)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv_ne
  have h1_i : ∀ i : Fin r₁, v (Sum.inr (Sum.inl i)) = -v (Sum.inl 0) := by
    intro i
    have hi := congr_fun hv_zero (Sum.inr (Sum.inl i))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      twoBlkBasis, twoBlkSide, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul, add_zero,
      ite_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero, Pi.zero_apply] at hi
    linarith
  have h2_j : ∀ j : Fin r₂, v (Sum.inr (Sum.inr j)) = -v (Sum.inl 1) := by
    intro j
    have hj := congr_fun hv_zero (Sum.inr (Sum.inr j))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      twoBlkBasis, twoBlkSide, ↓reduceIte, Bool.true_eq_false, one_mul, zero_mul, zero_add,
      ite_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero, Pi.zero_apply] at hj
    linarith
  have hv0 : v (Sum.inl 0) = 0 := by
    have h0 := congr_fun hv_zero (Sum.inl 0)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      twoBlkBasis, twoBlkSide, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul, add_zero,
      neg_mul, Finset.sum_const_zero, Pi.zero_apply] at h0
    have hsum1 : ∑ i : Fin r₁, -v (Sum.inr (Sum.inl i)) = (r₁ : ℝ) * v (Sum.inl 0) := by
      simp_rw [h1_i, neg_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum1] at h0
    have hpos : (0 : ℝ) < (r₁ : ℝ) + 1 := by positivity
    nlinarith
  have hv1 : v (Sum.inl 1) = 0 := by
    have h1 := congr_fun hv_zero (Sum.inl 1)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      twoBlkBasis, twoBlkSide, ↓reduceIte, Bool.true_eq_false, one_mul, zero_mul, zero_add,
      neg_mul, Finset.sum_const_zero, Pi.zero_apply] at h1
    have hsum2 : ∑ j : Fin r₂, -v (Sum.inr (Sum.inr j)) = (r₂ : ℝ) * v (Sum.inl 1) := by
      simp_rw [h2_j, neg_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum2] at h1
    have hpos : (0 : ℝ) < (r₂ : ℝ) + 1 := by positivity
    nlinarith
  funext u
  rcases u with k | (i | j)
  · fin_cases k <;> simp [hv0, hv1]
  · simp [h1_i i, hv0]
  · simp [h2_j j, hv1]

private lemma sum_ite_one_sub_eps {r : ℕ} (p : LegalParams) (u : Fin r) :
    ∑ x : Fin r, (if u = x then (1 : ℝ) else 1 - p.ε) =
    1 + ((r : ℝ) - 1) * (1 - p.ε) := by
  have hrew : ∀ x : Fin r, (if u = x then (1 : ℝ) else 1 - p.ε) =
      (1 - p.ε) + if u = x then p.ε else 0 := by
    intro x; split_ifs <;> ring
  simp only [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma twoBlkA0_mul_basis (r₁ r₂ : ℕ) (p : LegalParams) :
    twoBlkA0 (r₁ := r₁) (r₂ := r₂) p * twoBlkBasis =
    twoBlkBasis * Matrix.fromBlocks (twoBlkQuotient r₁ r₂ p) 0 0
      (p.ε • (1 : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℝ)) := by
  ext u v
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases v with k | (i | j)
  · fin_cases k
    · rcases u with u0 | (ui | uj)
      · fin_cases u0
        · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide, twoBlkQuotient]; ring
        · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide, twoBlkQuotient]; ring
      · simp only [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide, twoBlkQuotient,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          reduceCtorEq, ↓reduceIte, Bool.false_eq_true, Sum.inr.injEq,
          Sum.inl.injEq, mul_one, mul_zero, zero_mul, add_zero,
          Finset.sum_const_zero]
        rw [sum_ite_one_sub_eps p ui]
        simp
        ring
      · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide, twoBlkQuotient]; ring
    · rcases u with u0 | (ui | uj)
      · fin_cases u0
        · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide, twoBlkQuotient]; ring
        · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide, twoBlkQuotient]; ring
      · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide, twoBlkQuotient]; ring
      · simp only [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide, twoBlkQuotient,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          reduceCtorEq, ↓reduceIte, Bool.true_eq_false, Sum.inr.injEq,
          mul_one, mul_zero, zero_mul, add_zero, zero_add,
          Finset.sum_const_zero]
        rw [sum_ite_one_sub_eps p uj]
        simp
        ring
  · rcases u with u0 | (ui | uj)
    · fin_cases u0
      · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide, Matrix.one_apply]; ring
      · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide]
    · simp only [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const_zero, add_zero]
      by_cases h : ui = i <;> simp [h]
    · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide]
  · rcases u with u0 | (ui | uj)
    · fin_cases u0
      · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide]
      · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide, Matrix.one_apply]; ring
    · simp [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide]
    · simp only [twoBlkA0, twoBlkNonEdge, twoBlkBasis, twoBlkSide,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, Sum.inr.injEq,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const_zero, add_zero, zero_add]
      by_cases h : uj = j <;> simp [h]

private lemma twoBlkA0_det_neg (r₁ r₂ : ℕ) (p : LegalParams) :
    (twoBlkA0 (r₁ := r₁) (r₂ := r₂) p).det < 0 := by
  let M := Matrix.fromBlocks (twoBlkQuotient r₁ r₂ p) (0 : Matrix (Fin 2) (Fin r₁ ⊕ Fin r₂) ℝ)
    (0 : Matrix (Fin r₁ ⊕ Fin r₂) (Fin 2) ℝ)
    (p.ε • (1 : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℝ))
  have hmul : (twoBlkA0 (r₁ := r₁) (r₂ := r₂) p * twoBlkBasis).det = (twoBlkBasis * M).det :=
    congr_arg Matrix.det (twoBlkA0_mul_basis r₁ r₂ p)
  rw [Matrix.det_mul, Matrix.det_mul] at hmul
  have hdet_eq : (twoBlkA0 (r₁ := r₁) (r₂ := r₂) p).det = M.det :=
    mul_right_cancel₀ (twoBlkBasis_det_ne_zero r₁ r₂) (by linarith)
  rw [hdet_eq]
  dsimp only [M]
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_fin_two]
  simp only [twoBlkQuotient, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hd1_pos : (0 : ℝ) < (r₁ : ℝ) + 1 := by positivity
  have hd2_pos : (0 : ℝ) < (r₂ : ℝ) + 1 := by positivity
  have hα_pos : (0 : ℝ) < ((r₁ : ℝ) + 1) - (r₁ : ℝ) * p.ε := by nlinarith [p.hε_lt_one]
  have hα_lt : ((r₁ : ℝ) + 1) - (r₁ : ℝ) * p.ε < ((r₁ : ℝ) + 1) * (1 + p.δ) := by
    nlinarith [p.hδ_pos, p.hε_pos]
  have hβ_pos : (0 : ℝ) < ((r₂ : ℝ) + 1) - (r₂ : ℝ) * p.ε := by nlinarith [p.hε_lt_one]
  have hβ_lt : ((r₂ : ℝ) + 1) - (r₂ : ℝ) * p.ε < ((r₂ : ℝ) + 1) * (1 + p.δ) := by
    nlinarith [p.hδ_pos, p.hε_pos]
  have hM2_neg :
      (((r₁ : ℝ) + 1) - (r₁ : ℝ) * p.ε) * (((r₂ : ℝ) + 1) - (r₂ : ℝ) * p.ε) -
        ((r₂ : ℝ) + 1) * (1 + p.δ) * (((r₁ : ℝ) + 1) * (1 + p.δ)) < 0 := by
    have hprod := mul_lt_mul'' hα_lt hβ_lt (le_of_lt hα_pos) (le_of_lt hβ_pos)
    linarith
  have hpow_pos : 0 < p.ε ^ Fintype.card (Fin r₁ ⊕ Fin r₂) := pow_pos p.hε_pos _
  exact mul_neg_of_neg_of_pos hM2_neg hpow_pos

/-- Pure real 2×2 quadratic-form positivity used by the two-disjoint-cliques singular-value bound. -/
private lemma two_by_two_quotient_quad_nonneg
    {d₁ d₂ ε δ u₁ u₂ : ℝ} (hd1 : 1 ≤ d₁) (hd2 : 1 ≤ d₂)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hεδ : ε < δ) :
    let α := d₁ - (d₁ - 1) * ε
    let β := d₂ - (d₂ - 1) * ε
    let c₁ := α * u₁ + d₂ * (1 + δ) * u₂
    let c₂ := d₁ * (1 + δ) * u₁ + β * u₂
    0 ≤ d₁ * c₁ ^ 2 + d₂ * c₂ ^ 2 - ε ^ 2 * (d₁ * u₁ ^ 2 + d₂ * u₂ ^ 2) := by
  intro α β c₁ c₂
  have hd1_pos : 0 < d₁ := by linarith
  have hd2_pos : 0 < d₂ := by linarith
  have hα_ge1 : 1 ≤ α := by dsimp only [α]; nlinarith
  have hβ_ge1 : 1 ≤ β := by dsimp only [β]; nlinarith
  let Aq : ℝ := d₁ * (α ^ 2 + d₁ * d₂ * (1 + δ) ^ 2 - ε ^ 2)
  let Bq : ℝ := d₁ * d₂ * (1 + δ) * (α + β)
  let Cq : ℝ := d₂ * (β ^ 2 + d₁ * d₂ * (1 + δ) ^ 2 - ε ^ 2)
  have hAq_pos : 0 < Aq := by
    have h1 : 0 < α ^ 2 - ε ^ 2 := by nlinarith
    have h1d : 0 < 1 + δ := by linarith
    have h2 : 0 < d₁ * d₂ * (1 + δ) ^ 2 := by positivity
    dsimp only [Aq]; nlinarith
  have hα_add : α + ε < d₁ * (1 + δ) := by dsimp only [α]; nlinarith
  have hβ_add : β + ε < d₂ * (1 + δ) := by dsimp only [β]; nlinarith
  have hfac1 : 0 < d₁ * d₂ * (1 + δ) ^ 2 - (α + ε) * (β + ε) := by
    have hmul := mul_lt_mul'' hα_add hβ_add (by linarith) (by linarith)
    linarith
  have hfac2 : 0 < d₁ * d₂ * (1 + δ) ^ 2 - (α - ε) * (β - ε) := by
    have h1 : α - ε < α + ε := by linarith
    have h2 : β - ε < β + ε := by linarith
    have hmul := mul_lt_mul'' h1 h2 (by linarith) (by linarith)
    linarith
  have hdisc : 0 < Aq * Cq - Bq ^ 2 := by
    have hid : Aq * Cq - Bq ^ 2 =
        (d₁ * d₂) * (d₁ * d₂ * (1 + δ) ^ 2 - (α + ε) * (β + ε)) *
          (d₁ * d₂ * (1 + δ) ^ 2 - (α - ε) * (β - ε)) := by
      dsimp only [Aq, Bq, Cq]; ring
    rw [hid]
    exact mul_pos (mul_pos (mul_pos hd1_pos hd2_pos) hfac1) hfac2
  have hcomp :
      Aq * (d₁ * c₁ ^ 2 + d₂ * c₂ ^ 2 - ε ^ 2 * (d₁ * u₁ ^ 2 + d₂ * u₂ ^ 2)) =
      (Aq * u₁ + Bq * u₂) ^ 2 + (Aq * Cq - Bq ^ 2) * u₂ ^ 2 := by
    dsimp only [Aq, Bq, Cq, c₁, c₂]; ring
  have hrhs_nn : 0 ≤ (Aq * u₁ + Bq * u₂) ^ 2 + (Aq * Cq - Bq ^ 2) * u₂ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hdisc) (sq_nonneg _))
  have hprod_nn : 0 ≤ Aq * (d₁ * c₁ ^ 2 + d₂ * c₂ ^ 2 - ε ^ 2 * (d₁ * u₁ ^ 2 + d₂ * u₂ ^ 2)) := by
    rw [hcomp]; exact hrhs_nn
  exact nonneg_of_mul_nonneg_right hprod_nn hAq_pos

private lemma two_disjoint_cliques_sq_norm_lb {d : ℕ} (p : LegalParams)
    (side : Fin d → Bool)
    (h1_ne : (Finset.univ.filter (fun u : Fin d => side u = false)).Nonempty)
    (h2_ne : (Finset.univ.filter (fun u : Fin d => side u = true)).Nonempty)
    (N : Matrix (Fin d) (Fin d) ℝ)
    (hN_eq : ∀ u v : Fin d, N u v = if side u = side v then 0 else 1)
    (v : Fin d → ℝ) :
    p.ε ^ 2 * ∑ u : Fin d, (v u) ^ 2 ≤ ∑ u : Fin d, ((perturbedA p N 0).mulVec v u) ^ 2 := by
  let S1set := Finset.univ.filter (fun u : Fin d => side u = false)
  let S2set := Finset.univ.filter (fun u : Fin d => side u = true)
  have hdisj : Disjoint S1set S2set := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2
  have hunion : S1set ∪ S2set = Finset.univ := by
    ext u; simp [S1set, S2set]
  let d₁ : ℝ := (S1set.card : ℝ)
  let d₂ : ℝ := (S2set.card : ℝ)
  have hd1_ge1 : (1 : ℝ) ≤ d₁ := by
    dsimp only [d₁]; exact_mod_cast (Finset.card_pos.mpr h1_ne)
  have hd2_ge1 : (1 : ℝ) ≤ d₂ := by
    dsimp only [d₂]; exact_mod_cast (Finset.card_pos.mpr h2_ne)
  have hd1_pos : 0 < d₁ := by linarith
  have hd2_pos : 0 < d₂ := by linarith
  let S₁ : ℝ := ∑ u ∈ S1set, v u
  let S₂ : ℝ := ∑ u ∈ S2set, v u
  let u₁ : ℝ := S₁ / d₁
  let u₂ : ℝ := S₂ / d₂
  have hS1_eq : S₁ = d₁ * u₁ := (mul_div_cancel₀ S₁ (ne_of_gt hd1_pos)).symm
  have hS2_eq : S₂ = d₂ * u₂ := (mul_div_cancel₀ S₂ (ne_of_gt hd2_pos)).symm
  let α : ℝ := d₁ - (d₁ - 1) * p.ε
  let β : ℝ := d₂ - (d₂ - 1) * p.ε
  let c₁ : ℝ := α * u₁ + d₂ * (1 + p.δ) * u₂
  let c₂ : ℝ := d₁ * (1 + p.δ) * u₁ + β * u₂
  have hrow1 : ∀ u ∈ S1set, (perturbedA p N 0).mulVec v u = p.ε * (v u - u₁) + c₁ := by
    intro u hu
    have hsu : side u = false := (Finset.mem_filter.mp hu).2
    simp only [Matrix.mulVec, dotProduct]
    rw [← hunion, Finset.sum_union hdisj]
    have hsum1 : ∑ w ∈ S1set, perturbedA p N 0 u w * v w =
        (1 - p.ε) * S₁ + p.ε * v u := by
      have hterm : ∀ w ∈ S1set, perturbedA p N 0 u w * v w =
          (1 - p.ε) * v w + if u = w then p.ε * v u else 0 := by
        intro w hw
        have hsw : side w = false := (Finset.mem_filter.mp hw).2
        by_cases huw : u = w
        · subst huw; simp [perturbedA]; ring
        · rw [perturbedA_off p N 0 huw, hN_eq u w, hsu, hsw]; simp [huw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq, if_pos hu]
    have hsum2 : ∑ w ∈ S2set, perturbedA p N 0 u w * v w = (1 + p.δ) * S₂ := by
      have hterm : ∀ w ∈ S2set, perturbedA p N 0 u w * v w = (1 + p.δ) * v w := by
        intro w hw
        have hsw : side w = true := (Finset.mem_filter.mp hw).2
        have huw : u ≠ w := by intro h; subst h; rw [hsu] at hsw; exact Bool.false_ne_true hsw
        rw [perturbedA_off p N 0 huw, hN_eq u w, hsu, hsw]; simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [hsum1, hsum2, hS1_eq, hS2_eq]
    dsimp only [c₁, α]
    ring
  have hrow2 : ∀ u ∈ S2set, (perturbedA p N 0).mulVec v u = p.ε * (v u - u₂) + c₂ := by
    intro u hu
    have hsu : side u = true := (Finset.mem_filter.mp hu).2
    simp only [Matrix.mulVec, dotProduct]
    rw [← hunion, Finset.sum_union hdisj]
    have hsum1 : ∑ w ∈ S1set, perturbedA p N 0 u w * v w = (1 + p.δ) * S₁ := by
      have hterm : ∀ w ∈ S1set, perturbedA p N 0 u w * v w = (1 + p.δ) * v w := by
        intro w hw
        have hsw : side w = false := (Finset.mem_filter.mp hw).2
        have huw : u ≠ w := by intro h; subst h; rw [hsu] at hsw; exact Bool.false_ne_true hsw.symm
        rw [perturbedA_off p N 0 huw, hN_eq u w, hsu, hsw]; simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum2 : ∑ w ∈ S2set, perturbedA p N 0 u w * v w =
        (1 - p.ε) * S₂ + p.ε * v u := by
      have hterm : ∀ w ∈ S2set, perturbedA p N 0 u w * v w =
          (1 - p.ε) * v w + if u = w then p.ε * v u else 0 := by
        intro w hw
        have hsw : side w = true := (Finset.mem_filter.mp hw).2
        by_cases huw : u = w
        · subst huw; simp [perturbedA]; ring
        · rw [perturbedA_off p N 0 huw, hN_eq u w, hsu, hsw]; simp [huw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq, if_pos hu]
    rw [hsum1, hsum2, hS1_eq, hS2_eq]
    dsimp only [c₂, β]
    ring
  have horth1 : ∑ u ∈ S1set, (v u - u₁) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change S₁ - d₁ * u₁ = 0; linarith [hS1_eq]
  have horth2 : ∑ u ∈ S2set, (v u - u₂) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change S₂ - d₂ * u₂ = 0; linarith [hS2_eq]
  let W₁ : ℝ := ∑ u ∈ S1set, (v u - u₁) ^ 2
  let W₂ : ℝ := ∑ u ∈ S2set, (v u - u₂) ^ 2
  have hv_sq : ∑ u : Fin d, (v u) ^ 2 = W₁ + W₂ + d₁ * u₁ ^ 2 + d₂ * u₂ ^ 2 := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ u ∈ S1set, (v u) ^ 2 = W₁ + d₁ * u₁ ^ 2 := by
      have hid : ∀ u ∈ S1set, (v u) ^ 2 = (v u - u₁) ^ 2 + 2 * u₁ * (v u - u₁) + u₁ ^ 2 :=
        fun u _ => by ring
      rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, horth1, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ u ∈ S2set, (v u) ^ 2 = W₂ + d₂ * u₂ ^ 2 := by
      have hid : ∀ u ∈ S2set, (v u) ^ 2 = (v u - u₂) ^ 2 + 2 * u₂ * (v u - u₂) + u₂ ^ 2 :=
        fun u _ => by ring
      rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, horth2, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hAv_sq : ∑ u : Fin d, ((perturbedA p N 0).mulVec v u) ^ 2 =
      p.ε ^ 2 * (W₁ + W₂) + d₁ * c₁ ^ 2 + d₂ * c₂ ^ 2 := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ u ∈ S1set, ((perturbedA p N 0).mulVec v u) ^ 2 = p.ε ^ 2 * W₁ + d₁ * c₁ ^ 2 := by
      have hid : ∀ u ∈ S1set, ((perturbedA p N 0).mulVec v u) ^ 2 =
          p.ε ^ 2 * (v u - u₁) ^ 2 + 2 * p.ε * c₁ * (v u - u₁) + c₁ ^ 2 := by
        intro u hu; rw [hrow1 u hu]; ring
      rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, horth1, mul_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
    have h2 : ∑ u ∈ S2set, ((perturbedA p N 0).mulVec v u) ^ 2 = p.ε ^ 2 * W₂ + d₂ * c₂ ^ 2 := by
      have hid : ∀ u ∈ S2set, ((perturbedA p N 0).mulVec v u) ^ 2 =
          p.ε ^ 2 * (v u - u₂) ^ 2 + 2 * p.ε * c₂ * (v u - u₂) + c₂ ^ 2 := by
        intro u hu; rw [hrow2 u hu]; ring
      rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, horth2, mul_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
    linarith
  rw [hv_sq, hAv_sq]
  have hquad := two_by_two_quotient_quad_nonneg (u₁ := u₁) (u₂ := u₂)
    hd1_ge1 hd2_ge1 p.hε_pos p.hε_lt_one p.hε_lt_δ
  dsimp only at hquad
  linarith

/-- Self-contained Cauchy–Schwarz inequality `(∑_{x ∈ s} f x)² ≤ s.card * ∑_{x ∈ s} (f x)²`. -/
private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hid : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have hexp : ∀ x y : ι, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 :=
      fun x y => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
    ring
  linarith

/-- Elementary L² operator-norm bound for a zero-diagonal bounded perturbation:
`‖ΔW *ᵥ v‖₂² ≤ ((d - 1) * η)² * ‖v‖₂²`. -/
lemma validPerturb_sq_norm_ub {d : ℕ} (hd : 1 ≤ d)
    {ΔW : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hΔ : ValidPerturb ΔW η) (hη0 : 0 ≤ η) (v : Fin d → ℝ) :
    ∑ u : Fin d, (ΔW.mulVec v u) ^ 2 ≤ (((d : ℝ) - 1) * η) ^ 2 * ∑ u : Fin d, (v u) ^ 2 := by
  have hrow : ∀ u : Fin d, (ΔW.mulVec v u) ^ 2 ≤
      ((d : ℝ) - 1) * η ^ 2 * ∑ w ∈ Finset.univ.erase u, (v w) ^ 2 := by
    intro u
    have hsplit : ΔW.mulVec v u = ∑ w ∈ Finset.univ.erase u, ΔW u w * v w := by
      simp only [Matrix.mulVec, dotProduct]
      have hsp := Finset.add_sum_erase Finset.univ (fun w => ΔW u w * v w) (Finset.mem_univ u)
      rw [hΔ.1 u, zero_mul, zero_add] at hsp
      exact hsp.symm
    rw [hsplit]
    have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ.erase u) (fun w => ΔW u w * v w)
    have hcard : ((Finset.univ.erase u).card : ℝ) = (d : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hd, Nat.cast_one]
    rw [hcard] at hcs
    have hterm : ∑ w ∈ Finset.univ.erase u, (ΔW u w * v w) ^ 2 ≤
        η ^ 2 * ∑ w ∈ Finset.univ.erase u, (v w) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      have huw : u ≠ w := (Finset.ne_of_mem_erase hw).symm
      have habs : |ΔW u w| ≤ η := hΔ.2 u w huw
      have hsq : (ΔW u w) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs (ΔW u w)]
        exact sq_le_sq' (by linarith [abs_nonneg (ΔW u w)]) habs
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (v w))
    have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hmul := mul_le_mul_of_nonneg_left hterm hd1_nn
    linarith
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hrow u
  rw [← Finset.mul_sum] at hsum
  have hdouble : ∑ u : Fin d, ∑ w ∈ Finset.univ.erase u, (v w) ^ 2 =
      ((d : ℝ) - 1) * ∑ w : Fin d, (v w) ^ 2 := by
    have hinner : ∀ u : Fin d, ∑ w ∈ Finset.univ.erase u, (v w) ^ 2 =
        (∑ w : Fin d, (v w) ^ 2) - (v u) ^ 2 := by
      intro u
      have hsp := Finset.add_sum_erase Finset.univ (fun w => (v w) ^ 2) (Finset.mem_univ u)
      linarith
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hdouble] at hsum
  linarith

/-- **Two-Disjoint-Cliques Non-Stability Theorem:**
For any disjoint union of two nonempty cliques `K_{d₁} ⊔ K_{d₂}` (`d = d₁ + d₂`), any legal
`(ε, δ)`, and any `0 ≤ η < ε / (d - 1)`, the perturbed matrix `perturbedA p N ΔW` has negative
determinant and is NOT positive-stable (`¬ PosStable`). -/
theorem two_disjoint_cliques_not_posStable {d : ℕ} (p : LegalParams)
    (side : Fin d → Bool)
    (h1_ne : (Finset.univ.filter (fun u : Fin d => side u = false)).Nonempty)
    (h2_ne : (Finset.univ.filter (fun u : Fin d => side u = true)).Nonempty)
    (N ΔW : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (hN_eq : ∀ u v : Fin d, N u v = if side u = side v then 0 else 1)
    (hΔ : ValidPerturb ΔW η) (hη0 : 0 ≤ η)
    (hη : η < p.ε / ((d : ℝ) - 1)) :
    ¬ PosStable (perturbedA p N ΔW) := by
  let S1set := Finset.univ.filter (fun u : Fin d => side u = false)
  let S2set := Finset.univ.filter (fun u : Fin d => side u = true)
  have hdisj : Disjoint S1set S2set := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2
  have hunion : S1set ∪ S2set = Finset.univ := by
    ext u; simp [S1set, S2set]
  have hcard_sum : S1set.card + S2set.card = d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hd1_ge1 : 1 ≤ S1set.card := Finset.card_pos.mpr h1_ne
  have hd2_ge1 : 1 ≤ S2set.card := Finset.card_pos.mpr h2_ne
  have hd_ge2 : 2 ≤ d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
    linarith
  have hη_mul : ((d : ℝ) - 1) * η < p.ε := by
    rwa [lt_div_iff₀ hd1_pos, mul_comm] at hη
  have hdet0_neg : (perturbedA p N 0).det < 0 := by
    obtain ⟨u0, hu0⟩ := h1_ne
    obtain ⟨u1, hu1⟩ := h2_ne
    let R1 := S1set.erase u0
    let R2 := S2set.erase u1
    let r₁ := S1set.card - 1
    let r₂ := S2set.card - 1
    have hR1_card : Fintype.card R1 = r₁ := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem hu0]
    have hR2_card : Fintype.card R2 = r₂ := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem hu1]
    let e1 : Fin r₁ ≃ R1 := (Fintype.equivFinOfCardEq hR1_card).symm
    let e2 : Fin r₂ ≃ R2 := (Fintype.equivFinOfCardEq hR2_card).symm
    have hu0_ne_u1 : u0 ≠ u1 := by
      intro h; subst h; exact Finset.disjoint_left.mp hdisj hu0 hu1
    let toF : TwoBlkIdx r₁ r₂ → Fin d := fun idx =>
      match idx with
      | Sum.inl 0 => u0
      | Sum.inl 1 => u1
      | Sum.inr (Sum.inl i) => (e1 i).1
      | Sum.inr (Sum.inr j) => (e2 j).1
    have htoF_side : ∀ idx : TwoBlkIdx r₁ r₂, side (toF idx) = twoBlkSide idx := by
      intro idx
      rcases idx with k | (i | j)
      · fin_cases k
        · exact (Finset.mem_filter.mp hu0).2
        · exact (Finset.mem_filter.mp hu1).2
      · have hmem : (e1 i).1 ∈ S1set := Finset.erase_subset u0 S1set (e1 i).2
        exact (Finset.mem_filter.mp hmem).2
      · have hmem : (e2 j).1 ∈ S2set := Finset.erase_subset u1 S2set (e2 j).2
        exact (Finset.mem_filter.mp hmem).2
    have htoF_inj : Function.Injective toF := by
      intro a b hab
      have hside := congr_arg side hab
      rw [htoF_side a, htoF_side b] at hside
      rcases a with ka | (ia | ja) <;> rcases b with kb | (ib | jb)
      · fin_cases ka <;> fin_cases kb
        · rfl
        · exact absurd hab hu0_ne_u1
        · exact absurd hab.symm hu0_ne_u1
        · rfl
      · fin_cases ka
        · exfalso; exact (Finset.mem_erase.mp (e1 ib).2).1 hab.symm
        · exfalso; simp [twoBlkSide] at hside
      · fin_cases ka
        · exfalso; simp [twoBlkSide] at hside
        · exfalso; exact (Finset.mem_erase.mp (e2 jb).2).1 hab.symm
      · fin_cases kb
        · exfalso; exact (Finset.mem_erase.mp (e1 ia).2).1 hab
        · exfalso; simp [twoBlkSide] at hside
      · congr 2; exact e1.injective (Subtype.ext hab)
      · exfalso; simp [twoBlkSide] at hside
      · fin_cases kb
        · exfalso; simp [twoBlkSide] at hside
        · exfalso; exact (Finset.mem_erase.mp (e2 ja).2).1 hab
      · exfalso; simp [twoBlkSide] at hside
      · congr 2; exact e2.injective (Subtype.ext hab)
    have hcard_eq : Fintype.card (TwoBlkIdx r₁ r₂) = Fintype.card (Fin d) := by
      simp only [TwoBlkIdx, Fintype.card_sum, Fintype.card_fin]
      omega
    let eqv : TwoBlkIdx r₁ r₂ ≃ Fin d :=
      Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, hcard_eq⟩)
    have hsub_eq : (perturbedA p N 0).submatrix eqv eqv = twoBlkA0 (r₁ := r₁) (r₂ := r₂) p := by
      ext a b
      simp only [Matrix.submatrix_apply, eqv, Equiv.ofBijective_apply]
      by_cases hab : a = b
      · subst hab; simp [twoBlkA0]
      · have hne : toF a ≠ toF b := fun h => hab (htoF_inj h)
        rw [perturbedA_off p N 0 hne, hN_eq (toF a) (toF b), htoF_side a, htoF_side b]
        simp [twoBlkA0, twoBlkNonEdge, hab]
    have hdet_eq : (perturbedA p N 0).det = (twoBlkA0 (r₁ := r₁) (r₂ := r₂) p).det := by
      rw [← hsub_eq, Matrix.det_submatrix_equiv_self eqv]
    rw [hdet_eq]
    exact twoBlkA0_det_neg r₁ r₂ p
  have hdet_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (perturbedA p N (t • ΔW)).det ≠ 0 := by
    intro t ht hdet0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hΔt : ValidPerturb (t • ΔW) η := hΔ.smul_unit hη0 ht.1 ht.2
    have hsplit_mat : perturbedA p N (t • ΔW) = perturbedA p N 0 - (t • ΔW) := by
      ext u w
      by_cases huw : u = w
      · subst huw; simp [perturbedA, hΔt.1 u]
      · simp [perturbedA, huw]
    have hA0_eq : (perturbedA p N 0).mulVec v = (t • ΔW).mulVec v := by
      rw [hsplit_mat, Matrix.sub_mulVec] at hv_zero
      exact sub_eq_zero.mp hv_zero
    have hlb := two_disjoint_cliques_sq_norm_lb p side h1_ne h2_ne N hN_eq v
    have hub := validPerturb_sq_norm_ub (by omega : 1 ≤ d) hΔt hη0 v
    rw [hA0_eq] at hlb
    have hv_sq_pos : 0 < ∑ u : Fin d, (v u) ^ 2 := by
      have hex : ∃ u0 : Fin d, v u0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      obtain ⟨u0, hu0⟩ := hex
      exact Finset.sum_pos' (fun u _ => sq_nonneg (v u))
        ⟨u0, Finset.mem_univ u0, sq_pos_of_ne_zero hu0⟩
    have hsq_lt : (((d : ℝ) - 1) * η) ^ 2 < p.ε ^ 2 := by
      have hnn : 0 ≤ ((d : ℝ) - 1) * η := mul_nonneg (le_of_lt hd1_pos) hη0
      nlinarith
    nlinarith
  intro hPos
  have hdet1_pos : 0 < (perturbedA p N ΔW).det := hPos.det_pos
  let f : ℝ → ℝ := fun t => (perturbedA p N (t • ΔW)).det
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hmat : Continuous (fun t : ℝ => perturbedA p N (t • ΔW)) := by
      refine continuous_matrix fun u w => ?_
      by_cases huw : u = w
      · subst huw; simpa [perturbedA] using continuous_const
      · simp only [perturbedA, huw, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
        exact continuous_const.sub (continuous_id.mul continuous_const)
    exact hmat.matrix_det.continuousOn
  have hf0 : f 0 < 0 := by simpa [f] using hdet0_neg
  have hf1 : 0 < f 1 := by simpa [f] using hdet1_pos
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨le_of_lt hf0, le_of_lt hf1⟩
  obtain ⟨t0, ht0_Icc, ht0_zero⟩ := intermediate_value_Icc zero_le_one hf_cont h0_mem
  exact hdet_ne t0 ht0_Icc ht0_zero

/-! ### Part 3: Two-Module Exclusion on `CU(K_{m₁}, ..., K_{m_L})` -/

/-- **Theorem 2A (Two-Module Exclusion):**
In `CU(K_{m₁}, ..., K_{m_L})` (`L ≥ 3`, `1 ≤ m`, module sizes `≤ m`), any support `σ` spanning
exactly two distinct modules `a ≠ b` admits no linearly stable fixed point (`¬ SupportsStableFP`)
whenever `0 ≤ η < ε / (2m - 1)`. -/
theorem cu_two_module_excl
    {n L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m)
    (modOf : Fin n → Fin L)
    (h_bound : ∀ c : Fin L, (modVertices modOf c).card ≤ m)
    (p : LegalParams) (η : ℝ) (hη0 : 0 ≤ η)
    (hη_eps : η < p.ε / (2 * (m : ℝ) - 1))
    (σ : Finset (Fin n)) (a b : Fin L) (hab : a ≠ b)
    (ha_ne : (σ.filter (fun i => modOf i = a)).Nonempty)
    (hb_ne : (σ.filter (fun i => modOf i = b)).Nonempty)
    (hσ_two : ∀ i ∈ σ, modOf i = a ∨ modOf i = b)
    (ΔW : Matrix (Fin n) (Fin n) ℝ) (hΔ : ValidPerturb ΔW η) :
    ¬ SupportsStableFP p (cyclicUnionNonEdge hL modOf) ΔW σ := by
  let σa := σ.filter (fun i => modOf i = a)
  let σb := σ.filter (fun i => modOf i = b)
  have hdisj_ab : Disjoint σa σb := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_filter] at hi1 hi2
    exact hab (hi1.2.symm.trans hi2.2)
  have hunion_ab : σa ∪ σb = σ := by
    ext i
    simp only [σa, σb, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi; rcases hσ_two i hi with h | h <;> [exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, h⟩]
  have hca_le : σa.card ≤ m := by
    have hsub : σa ⊆ modVertices modOf a := fun i hi =>
      (mem_modVertices modOf a i).mpr (Finset.mem_filter.mp hi).2
    exact le_trans (Finset.card_le_card hsub) (h_bound a)
  have hcb_le : σb.card ≤ m := by
    have hsub : σb ⊆ modVertices modOf b := fun i hi =>
      (mem_modVertices modOf b i).mpr (Finset.mem_filter.mp hi).2
    exact le_trans (Finset.card_le_card hsub) (h_bound b)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hη_lt_ε : η < p.ε := by
    have hle : p.ε / (2 * (m : ℝ) - 1) ≤ p.ε := div_le_self (le_of_lt p.hε_pos) (by linarith)
    exact lt_of_lt_of_le hη_eps hle
  have hη_lt_δ : η < p.δ := lt_trans hη_lt_ε p.hε_lt_δ
  by_cases hab_adj : modNext (by omega : 1 ≤ L) a = b
  · intro hFP
    have hpos := supportsStableFP_to_hasPosFixedPointOn hFP
    rw [← hunion_ab] at hpos
    have hno_ba : ¬ (b.val + 1) % L = a.val := fun hval =>
      modNext_no_mutual hL hab_adj (Fin.ext hval)
    have hη_a : η < p.ε / (2 * (σa.card : ℝ) - 1) := by
      have ha1 : (1 : ℝ) ≤ σa.card := by exact_mod_cast (Finset.card_pos.mpr ha_ne)
      have ham : (σa.card : ℝ) ≤ m := by exact_mod_cast hca_le
      exact lt_of_lt_of_le hη_eps
        (div_le_div_of_nonneg_left (le_of_lt p.hε_pos) (by linarith) (by linarith))
    refine two_block_feedforward_excl_matrix p η hη0 (cyclicUnionNonEdge hL modOf)
      (cyclicUnionNonEdge_isNonEdgeMatrix hL modOf) σa σb hdisj_ab ha_ne hb_ne ?_ ?_ ?_
      hη_a hη_lt_δ ΔW hΔ hpos
    · intro i hi j hj hij
      unfold cyclicUnionNonEdge
      simp [hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    · intro i hi j hj
      have hij : i ≠ j := by intro h; subst h; exact Finset.disjoint_left.mp hdisj_ab hj hi
      unfold cyclicUnionNonEdge
      have hstep : ((modOf j).val + 1) % L = (modOf i).val := by
        rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hi).2]
        exact congr_arg Fin.val hab_adj
      simp [hij, hstep]
    · intro i hi j hj
      have hij : i ≠ j := by intro h; subst h; exact Finset.disjoint_left.mp hdisj_ab hi hj
      unfold cyclicUnionNonEdge
      have hmi : modOf i = a := (Finset.mem_filter.mp hi).2
      have hmj : modOf j = b := (Finset.mem_filter.mp hj).2
      simp [hij, hmi, hmj, hab, hno_ba]
  · by_cases hba_adj : modNext (by omega : 1 ≤ L) b = a
    · intro hFP
      have hpos := supportsStableFP_to_hasPosFixedPointOn hFP
      rw [← hunion_ab, Finset.union_comm] at hpos
      have hno_ab : ¬ (a.val + 1) % L = b.val := fun hval => hab_adj (Fin.ext hval)
      have hη_b : η < p.ε / (2 * (σb.card : ℝ) - 1) := by
        have hb1 : (1 : ℝ) ≤ σb.card := by exact_mod_cast (Finset.card_pos.mpr hb_ne)
        have hbm : (σb.card : ℝ) ≤ m := by exact_mod_cast hcb_le
        exact lt_of_lt_of_le hη_eps
          (div_le_div_of_nonneg_left (le_of_lt p.hε_pos) (by linarith) (by linarith))
      refine two_block_feedforward_excl_matrix p η hη0 (cyclicUnionNonEdge hL modOf)
        (cyclicUnionNonEdge_isNonEdgeMatrix hL modOf) σb σa hdisj_ab.symm hb_ne ha_ne ?_ ?_ ?_
        hη_b hη_lt_δ ΔW hΔ hpos
      · intro i hi j hj hij
        unfold cyclicUnionNonEdge
        simp [hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
      · intro i hi j hj
        have hij : i ≠ j := by intro h; subst h; exact Finset.disjoint_left.mp hdisj_ab hi hj
        unfold cyclicUnionNonEdge
        have hstep : ((modOf j).val + 1) % L = (modOf i).val := by
          rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hi).2]
          exact congr_arg Fin.val hba_adj
        simp [hij, hstep]
      · intro i hi j hj
        have hij : i ≠ j := by intro h; subst h; exact Finset.disjoint_left.mp hdisj_ab hj hi
        unfold cyclicUnionNonEdge
        have hmi : modOf i = b := (Finset.mem_filter.mp hi).2
        have hmj : modOf j = a := (Finset.mem_filter.mp hj).2
        simp [hij, hmi, hmj, hab.symm, hno_ab]
    · intro hFP
      dsimp only [SupportsStableFP] at hFP
      set d := σ.card
      set e : Fin d ≃ σ := (Fintype.equivFinOfCardEq (Fintype.card_coe σ)).symm
      set Nσ : Matrix (Fin d) (Fin d) ℝ := fun u v => cyclicUnionNonEdge hL modOf (e u).1 (e v).1
      set ΔWσ : Matrix (Fin d) (Fin d) ℝ := fun u v => ΔW (e u).1 (e v).1
      obtain ⟨_, _, _, _, hPos⟩ := hFP
      have hno_ab : ¬ (a.val + 1) % L = b.val := fun hval => hab_adj (Fin.ext hval)
      have hno_ba : ¬ (b.val + 1) % L = a.val := fun hval => hba_adj (Fin.ext hval)
      let side : Fin d → Bool := fun u => decide (modOf (e u).1 = b)
      have h1_ne : (Finset.univ.filter (fun u : Fin d => side u = false)).Nonempty := by
        obtain ⟨i, hi⟩ := ha_ne
        have hiσ : i ∈ σ := (Finset.mem_filter.mp hi).1
        have hia : modOf i = a := (Finset.mem_filter.mp hi).2
        refine ⟨e.symm ⟨i, hiσ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simp [side, hia, hab]
      have h2_ne : (Finset.univ.filter (fun u : Fin d => side u = true)).Nonempty := by
        obtain ⟨j, hj⟩ := hb_ne
        have hjσ : j ∈ σ := (Finset.mem_filter.mp hj).1
        have hjb : modOf j = b := (Finset.mem_filter.mp hj).2
        refine ⟨e.symm ⟨j, hjσ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simp [side, hjb]
      have hNσ_eq : ∀ u v : Fin d, Nσ u v = if side u = side v then 0 else 1 := by
        intro u v
        have hmu := hσ_two (e u).1 (e u).2
        have hmv := hσ_two (e v).1 (e v).2
        dsimp only [Nσ, cyclicUnionNonEdge, side]
        rcases hmu with hua | hub <;> rcases hmv with hva | hvb
        · by_cases huv : (e u).1 = (e v).1
          · simp [huv]
          · simp [huv, hua, hva]
        · have huv : (e u).1 ≠ (e v).1 := by
            intro h; rw [h, hvb] at hua; exact hab hua.symm
          simp [huv, hua, hvb, hab, hno_ba]
        · have huv : (e u).1 ≠ (e v).1 := by
            intro h; rw [h, hva] at hub; exact hab hub
          simp [huv, hub, hva, hab, hab.symm, hno_ab]
        · by_cases huv : (e u).1 = (e v).1
          · simp [huv]
          · simp [huv, hub, hvb]
      have hΔσ : ValidPerturb ΔWσ η :=
        ⟨fun u => hΔ.1 (e u).1,
         fun u v huv => hΔ.2 (e u).1 (e v).1 fun heq => huv (e.injective (Subtype.ext heq))⟩
      have hd_le_2m : d ≤ 2 * m := by
        have hsum : σ.card = σa.card + σb.card := by
          rw [← hunion_ab, Finset.card_union_of_disjoint hdisj_ab]
        omega
      have hd_ge2 : 2 ≤ d := by
        have h1 : 1 ≤ σa.card := Finset.card_pos.mpr ha_ne
        have h2 : 1 ≤ σb.card := Finset.card_pos.mpr hb_ne
        have hsum : σ.card = σa.card + σb.card := by
          rw [← hunion_ab, Finset.card_union_of_disjoint hdisj_ab]
        omega
      have hη_d : η < p.ε / ((d : ℝ) - 1) := by
        have hdR2 : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
        have hdR_le : (d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hd_le_2m
        exact lt_of_lt_of_le hη_eps
          (div_le_div_of_nonneg_left (le_of_lt p.hε_pos) (by linarith) (by linarith))
      exact two_disjoint_cliques_not_posStable p side h1_ne h2_ne Nσ ΔWσ η hNσ_eq hΔσ hη0 hη_d hPos

/-! ### Part 4: Automatic Collatz–Wielandt Closure for All Supports `d ≥ 4m - 1` -/

/-- Every vertex `i` in `CU(K_{m₁}, ..., K_{m_L})` with `max m_a ≤ m` has at most `2m - 1`
incoming neighbors in any subset `σ`. -/
lemma cu_indegree_le {n L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m)
    (modOf : Fin n → Fin L)
    (h_bound : ∀ a : Fin L, (modVertices modOf a).card ≤ m)
    (σ : Finset (Fin n)) (i : Fin n) (_hi : i ∈ σ) :
    ((σ.erase i).filter (fun j => cyclicUnionNonEdge hL modOf i j = 0)).card ≤ 2 * m - 1 := by
  let a := modOf i
  let ap := modPrev (by omega : 1 ≤ L) a
  have hsub : (σ.erase i).filter (fun j => cyclicUnionNonEdge hL modOf i j = 0) ⊆
      (modVertices modOf a).erase i ∪ modVertices modOf ap := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_erase] at hj
    have hij : i ≠ j := hj.1.1.symm
    have hN0 : cyclicUnionNonEdge hL modOf i j = 0 := hj.2
    unfold cyclicUnionNonEdge at hN0
    simp only [hij, ↓reduceIte] at hN0
    have hadj : modOf i = modOf j ∨ ((modOf j).val + 1) % L = (modOf i).val := by
      by_contra hnot
      rw [if_neg hnot] at hN0
      norm_num at hN0
    rw [Finset.mem_union, Finset.mem_erase, mem_modVertices, mem_modVertices]
    rcases hadj with hsame | hprev
    · exact Or.inl ⟨hj.1.1, hsame.symm⟩
    · refine Or.inr ?_
      have hnext : modNext (by omega : 1 ≤ L) (modOf j) = a := Fin.ext hprev
      exact (modPrev_eq_iff (by omega : 1 ≤ L) (modOf j) a).mpr hnext
  have hle_union := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hi_in_Va : i ∈ modVertices modOf a := (mem_modVertices modOf a i).mpr rfl
  have hcard1 : ((modVertices modOf a).erase i).card = (modVertices modOf a).card - 1 :=
    Finset.card_erase_of_mem hi_in_Va
  have hpos1 : 1 ≤ (modVertices modOf a).card := Finset.card_pos.mpr ⟨i, hi_in_Va⟩
  have h1 := h_bound a
  have h2 := h_bound ap
  omega

/-- **Theorem 2A (Automatic Collatz–Wielandt Closure for `d ≥ 4m - 1`):**
In `CU(K_{m₁}, ..., K_{m_L})` (`L ≥ 3`, `1 ≤ m`, `max m_a ≤ m`), whenever
`δ ≥ ((2m + 1) / (2m - 1)) * ε` and `0 ≤ η < min(ε / (2m - 1), 1 - ε)`, every subset `σ` of
cardinality `d ≥ 4m - 1` fails to be positive-stable (hence `¬ SupportsStableFP`). -/
theorem cu_large_support_cw_excl
    {n L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m)
    (modOf : Fin n → Fin L)
    (h_bound : ∀ a : Fin L, (modVertices modOf a).card ≤ m)
    (p : LegalParams) (η : ℝ) (_hη0 : 0 ≤ η)
    (h_delta : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1) * p.ε ≤ p.δ)
    (hη_eps : η < p.ε / (2 * (m : ℝ) - 1))
    (hη_1e : η < 1 - p.ε)
    (σ : Finset (Fin n)) (hd : 4 * m - 1 ≤ σ.card)
    (ΔW : Matrix (Fin n) (Fin n) ℝ) (hΔ : ValidPerturb ΔW η) :
    ¬ SupportsStableFP p (cyclicUnionNonEdge hL modOf) ΔW σ := by
  intro hFP
  dsimp only [SupportsStableFP] at hFP
  set d := σ.card
  set e : Fin d ≃ σ := (Fintype.equivFinOfCardEq (Fintype.card_coe σ)).symm
  set Nσ : Matrix (Fin d) (Fin d) ℝ := fun u v => cyclicUnionNonEdge hL modOf (e u).1 (e v).1
  set ΔWσ : Matrix (Fin d) (Fin d) ℝ := fun u v => ΔW (e u).1 (e v).1
  obtain ⟨_, _, _, _, hPos⟩ := hFP
  have hNσ : IsNonEdgeMatrix Nσ :=
    ⟨fun u => (cyclicUnionNonEdge_isNonEdgeMatrix hL modOf).1 (e u).1,
     fun u v => (cyclicUnionNonEdge_isNonEdgeMatrix hL modOf).2 (e u).1 (e v).1⟩
  have hΔσ : ValidPerturb ΔWσ η :=
    ⟨fun u => hΔ.1 (e u).1,
     fun u v huv => hΔ.2 (e u).1 (e v).1 fun heq => huv (e.injective (Subtype.ext heq))⟩
  let Δin : ℕ := 2 * m - 1
  have hΔin_ge1 : 1 ≤ Δin := by omega
  have hd_ge : Δin + 2 ≤ d := by omega
  have hindeg : ∀ u : Fin d, ((Finset.univ.erase u).filter (fun v => Nσ u v = 0)).card ≤ Δin := by
    intro u
    have hcard_eq :
        ((Finset.univ.erase u).filter (fun v => Nσ u v = 0)).card =
        ((σ.erase (e u).1).filter (fun j => cyclicUnionNonEdge hL modOf (e u).1 j = 0)).card := by
      refine Finset.card_bij (fun v _ => (e v).1) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter, Finset.mem_erase] at hv ⊢
        refine ⟨⟨?_, (e v).2⟩, hv.2⟩
        intro heq; exact hv.1.1 (e.injective (Subtype.ext heq))
      · intro v₁ _ v₂ _ heq; exact e.injective (Subtype.ext heq)
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_erase] at hj
        let v := e.symm ⟨j, hj.1.2⟩
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩, ?_⟩, by simp [v]⟩
        · intro hvu
          have : (e v).1 = (e u).1 := congr_arg (fun z => (e z).1) hvu
          simp [v] at this; exact hj.1.1 this
        · dsimp only [Nσ]; simpa [v] using hj.2
    rw [hcard_eq]
    exact cu_indegree_le hL hm modOf h_bound σ (e u).1 (e u).2
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hΔinR : (Δin : ℝ) = 2 * (m : ℝ) - 1 := by
    dsimp only [Δin]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  have hdR_ge : 4 * (m : ℝ) - 1 ≤ (d : ℝ) := by
    have hcast : ((4 * m - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * m), Nat.cast_mul] at hcast
    norm_num at hcast
    linarith
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hδ_mul : (2 * (m : ℝ) + 1) * p.ε ≤ (2 * (m : ℝ) - 1) * p.δ := by
    have h1 : (2 * (m : ℝ) + 1) * p.ε / (2 * (m : ℝ) - 1) ≤ p.δ := by
      rwa [div_mul_eq_mul_div] at h_delta
    exact (div_le_iff₀ h2m1_pos).mp h1 |> fun h => by linarith
  have hthresh : p.ε / (2 * (m : ℝ) - 1) ≤
      (((d : ℝ) - 1 - (Δin : ℝ)) * p.δ - (Δin : ℝ) * p.ε) / ((d : ℝ) - 1) := by
    rw [div_le_div_iff₀ h2m1_pos hd1_pos, hΔinR]
    have hcoeff_nn : 0 ≤ (d : ℝ) - 1 - (2 * (m : ℝ) - 1) := by linarith
    have hmul_δ := mul_le_mul_of_nonneg_left hδ_mul hcoeff_nn
    have hdiff_nn : 0 ≤ 2 * (m : ℝ) * ((d : ℝ) - (4 * (m : ℝ) - 1)) * p.ε := by
      have h1 : 0 ≤ 2 * (m : ℝ) * ((d : ℝ) - (4 * (m : ℝ) - 1)) := by nlinarith
      exact mul_nonneg h1 (le_of_lt p.hε_pos)
    linarith
  have hη_bound : η < (((d : ℝ) - 1 - (Δin : ℝ)) * p.δ - (Δin : ℝ) * p.ε) / ((d : ℝ) - 1) :=
    lt_of_lt_of_le hη_eps hthresh
  exact low_indegree_exclusion hΔin_ge1 hd_ge p Nσ ΔWσ η hNσ hindeg hΔσ hη_1e hη_bound hPos

end ModularCTLN
