import ModularCTLN.CyclicUnionCPG
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Normal Circle-Resolvent Bound for Uniform `CU(K_m, K_m, K_m)` (Paper 5, Proposition 4.3 — Module 6)

This optional, self-contained module formalizes **Proposition 4.3** (`prop:resolvent`) of Paper 5,
kept isolated from `QuadrupedTightClosure.lean` so that Theorem 2B remains 100% elementary without
complex-analytic dependencies:

1. `uniformCU3Eig2_re`: For the uniform 3-module cyclic union `CU(K_m, K_m, K_m)` on full support
   `d = 3m` (`m ≥ 1`), the unperturbed block-circulant matrix `A₀ = I - W` has non-principal
   complex conjugate eigenvalues `λ₂, λ₃ = conj(λ₂)` with exact real part
   `Re(λ₂) = Re(λ₃) = -(m δ + (m - 2) ε) / 2 < 0` (so `|Re(λ₂)| = (m δ + (m - 2) ε) / 2`).
2. `uniformCU3_circle_resolvent_lb`: Exact block-DFT orthogonal Pythagoras decomposition proving
   that on any circle `‖z - λ₂‖ = R'` with `0 < R' < (m δ + (m - 2) ε) / 2`, the unperturbed
   resolvent satisfies `R'² ‖w‖₂² ≤ ‖(z I - A₀) w‖₂²` for all `w ∈ ℂ^{3m}`.
3. `poly_root_ball_homotopy`: Maximum-modulus + connectedness homotopy lemma (zero contour
   integrals): if a continuous family of complex monic polynomials `P t` (`t ∈ [0, 1]`) has a root
   at the center `c` for `t = 0` and never vanishes on the boundary sphere `‖z - c‖ = R'`, then
   `P 1` has a root inside the open ball `‖z - c‖ < R'`.
4. `uniformCU3_normal_resolvent_excl` (**Proposition 4.3**): For every `m ≥ 1` and
   `0 ≤ η < (m δ + (m - 2) ε) / (2 (3m - 1))`, `perturbedA p N ΔW` has an eigenvalue with strictly
   negative real part (hence `¬ PosStable`, and `¬ SupportsStableFP` on full support).
5. `uniformCU3_resolvent_dominates_mod_bound`: For all `m ≥ 2` and `δ ≥ δ*(m, ε)`,
   `ε / (2m - 1) ≤ (m δ + (m - 2) ε) / (2 (3m - 1))`, with exact equality at `m = 2, δ = (5/3) ε`.
-/

open Matrix BigOperators Polynomial PerturbedCTLN

namespace ModularCTLN

/-! ### Part 1: Uniform `CU(K_m, K_m, K_m)` Definition & Eigenvalue Formula -/

/-- Block assignment for uniform 3-module cyclic union `CU(K_m, K_m, K_m)` on `3m` neurons:
vertex `i` belongs to module `i / m ∈ Fin 3`. -/
def uniformCU3ModOf {m : ℕ} (_hm : 1 ≤ m) : Fin (3 * m) → Fin 3 :=
  fun i => ⟨i.val / m, by have := i.isLt; exact Nat.div_lt_of_lt_mul (by omega)⟩

/-- Non-principal eigenvalue `λ₂` of the unperturbed matrix `A₀ = I - W` on `CU(K_m, K_m, K_m)`. -/
noncomputable def uniformCU3Eig2 (m : ℕ) (p : LegalParams) : ℂ :=
  (p.ε : ℂ) + (m : ℂ) * ((1 - p.ε : ℝ) : ℂ) +
    (m : ℂ) * ((1 + p.δ : ℝ) : ℂ) * omega3 +
    (m : ℂ) * ((1 - p.ε : ℝ) : ℂ) * omega3 ^ 2

/-- Principal eigenvalue `λ₁` of `A₀ = I - W` on `CU(K_m, K_m, K_m)`. -/
noncomputable def uniformCU3Eig1 (m : ℕ) (p : LegalParams) : ℂ :=
  (p.ε : ℂ) + (m : ℂ) * ((3 + p.δ - 2 * p.ε : ℝ) : ℂ)

private lemma omega3_sq_eq : omega3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, omega3]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [pow_two, Complex.mul_im, omega3]
    ring

private lemma omega3_cube_eq : omega3 ^ 3 = 1 := by
  rw [pow_succ, omega3_sq_eq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.one_re, omega3]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [Complex.mul_im, Complex.one_im, omega3]
    ring

private lemma omega3_sum_zero : 1 + omega3 + omega3 ^ 2 = 0 := by
  rw [omega3_sq_eq]
  apply Complex.ext
  · simp [omega3]; ring
  · simp [omega3]

private lemma omega3_conj : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  rw [omega3_sq_eq]
  apply Complex.ext <;> simp [omega3]

private lemma omega3_normSq : Complex.normSq omega3 = 1 := by
  simp only [Complex.normSq_apply, omega3]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private lemma omega3_sq_normSq : Complex.normSq (omega3 ^ 2) = 1 := by
  rw [map_pow, omega3_normSq, one_pow]

/-- Exact real part of the non-principal eigenvalue `λ₂` of `I - W` on `CU(K_m, K_m, K_m)`. -/
theorem uniformCU3Eig2_re (m : ℕ) (p : LegalParams) :
    (uniformCU3Eig2 m p).re = -((m : ℝ) * p.δ + ((m : ℝ) - 2) * p.ε) / 2 := by
  unfold uniformCU3Eig2
  rw [omega3_sq_eq]
  simp [omega3]
  ring

private lemma uniformCU3Eig2_im (m : ℕ) (p : LegalParams) :
    (uniformCU3Eig2 m p).im = (Real.sqrt 3 / 2) * (m : ℝ) * (p.δ + p.ε) := by
  unfold uniformCU3Eig2
  rw [omega3_sq_eq]
  simp [omega3]
  ring

private lemma uniformCU3Eig2_margin_pos {m : ℕ} (hm : 1 ≤ m) (p : LegalParams) :
    0 < ((m : ℝ) * p.δ + ((m : ℝ) - 2) * p.ε) / 2 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hεδ : p.ε < p.δ := p.hε_lt_δ
  nlinarith [p.hε_pos]

/-- Algebraic dominance: for all `m ≥ 2` and `δ ≥ δ*(m, ε) = ((2m + 1) / (2m - 1)) ε`,
the normal circle-resolvent threshold `(m δ + (m - 2) ε) / (2 (3m - 1))` is at least `ε / (2m - 1)`,
with exact equality at `m = 2, δ = (5/3) ε`. -/
theorem uniformCU3_resolvent_dominates_mod_bound {m : ℕ} (hm : 2 ≤ m) (p : LegalParams)
    (h_delta : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1) * p.ε ≤ p.δ) :
    p.ε / (2 * (m : ℝ) - 1) ≤ ((m : ℝ) * p.δ + ((m : ℝ) - 2) * p.ε) / (2 * (3 * (m : ℝ) - 1)) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hden2 : (0 : ℝ) < 2 * (3 * (m : ℝ) - 1) := by linarith
  have hδ_mul : (2 * (m : ℝ) + 1) * p.ε ≤ (2 * (m : ℝ) - 1) * p.δ := by
    have h1 : (2 * (m : ℝ) + 1) * p.ε / (2 * (m : ℝ) - 1) ≤ p.δ := by
      rwa [div_mul_eq_mul_div] at h_delta
    have h2 := (div_le_iff₀ h2m1).mp h1
    linarith
  rw [div_le_div_iff₀ h2m1 hden2]
  have hdiff : 0 ≤ ((m : ℝ) - 2) * (2 * (m : ℝ) - 1) * p.ε := by
    have h1 : 0 ≤ ((m : ℝ) - 2) * (2 * (m : ℝ) - 1) := by nlinarith
    exact mul_nonneg h1 (le_of_lt p.hε_pos)
  nlinarith

theorem uniformCU3_resolvent_exact_m2 (p : LegalParams) (h_delta : p.δ = (5 : ℝ) / 3 * p.ε) :
    ((2 : ℝ) * p.δ + ((2 : ℝ) - 2) * p.ε) / (2 * (3 * (2 : ℝ) - 1)) = p.ε / 3 := by
  rw [h_delta]; ring

/-! ### Part 2: Block-Circulant Orthogonal Spectrum & Circle-Resolvent Lower Bound -/

/-- Explicit bijection `Fin 3 × Fin m ≃ Fin (3 * m)` sending `(a, k)` to `a * m + k`. -/
private def prod3Equiv {m : ℕ} (hm : 1 ≤ m) : Fin 3 × Fin m ≃ Fin (3 * m) where
  toFun ak := ⟨ak.1.val * m + ak.2.val, by
    have ha : ak.1.val < 3 := ak.1.isLt
    have hk : ak.2.val < m := ak.2.isLt
    have h1 : ak.1.val * m + m ≤ 3 * m := by
      have : ak.1.val + 1 ≤ 3 := ha
      calc ak.1.val * m + m = (ak.1.val + 1) * m := by ring
        _ ≤ 3 * m := Nat.mul_le_mul_right m this
    omega⟩
  invFun i := (⟨i.val / m, by have := i.isLt; exact Nat.div_lt_of_lt_mul (by omega)⟩,
               ⟨i.val % m, Nat.mod_lt _ (by omega)⟩)
  left_inv ak := by
    have hm0 : 0 < m := by omega
    have hk : ak.2.val < m := ak.2.isLt
    apply Prod.ext <;> apply Fin.ext
    · change (ak.1.val * m + ak.2.val) / m = ak.1.val
      rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt hk, add_zero]
    · change (ak.1.val * m + ak.2.val) % m = ak.2.val
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  right_inv i := by
    apply Fin.ext
    change (i.val / m) * m + i.val % m = i.val
    rw [Nat.mul_comm, Nat.div_add_mod]

private lemma uniformCU3ModOf_prod3 {m : ℕ} (hm : 1 ≤ m) (a : Fin 3) (k : Fin m) :
    uniformCU3ModOf hm (prod3Equiv hm (a, k)) = a := by
  apply Fin.ext
  change (a.val * m + k.val) / m = a.val
  have hk : k.val < m := k.isLt
  have hm0 : 0 < m := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt hk, add_zero]

private lemma normSq_add_orth_sum {ι : Type*} (s : Finset ι) (u : ι → ℂ) (c : ℂ)
    (horth : ∑ k ∈ s, u k = 0) :
    ∑ k ∈ s, Complex.normSq (u k + c) =
    (∑ k ∈ s, Complex.normSq (u k)) + (s.card : ℝ) * Complex.normSq c := by
  have hexp : ∀ k ∈ s, Complex.normSq (u k + c) =
      Complex.normSq (u k) + 2 * (u k * starRingEnd ℂ c).re + Complex.normSq c := by
    intro k _
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  have hcross : ∑ k ∈ s, 2 * (u k * starRingEnd ℂ c).re = 0 := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, horth, zero_mul, Complex.zero_re,
      mul_zero]
  rw [hcross, add_zero]

/-- 3-point DFT Parseval identity: for any `c₀, c₁, c₂ : ℂ`, setting
`b₀ = c₀ + c₁ + c₂`, `b₁ = c₀ + ω c₁ + ω² c₂`, `b₂ = c₀ + ω² c₁ + ω c₂`, we have
`|b₀|² + |b₁|² + |b₂|² = 3 (|c₀|² + |c₁|² + |c₂|²)`. -/
private lemma dft3_parseval (c₀ c₁ c₂ : ℂ) :
    Complex.normSq (c₀ + c₁ + c₂) +
      Complex.normSq (c₀ + omega3 * c₁ + omega3 ^ 2 * c₂) +
      Complex.normSq (c₀ + omega3 ^ 2 * c₁ + omega3 * c₂) =
    3 * (Complex.normSq c₀ + Complex.normSq c₁ + Complex.normSq c₂) := by
  rw [omega3_sq_eq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    omega3]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- Explicit eigenvector verification: `λ₂ = uniformCU3Eig2 m p` is an exact eigenvalue of
the unperturbed matrix `A₀ = perturbedA p N 0` on `CU(K_m, K_m, K_m)`. -/
private lemma uniformCU3_eig2_isRoot {m : ℕ} (hm : 1 ≤ m) (p : LegalParams) :
    let N := cyclicUnionNonEdge (by omega : 3 ≤ 3) (uniformCU3ModOf hm)
    let A0 := perturbedA p N 0
    ((A0.map (algebraMap ℝ ℂ)).charpoly).IsRoot (uniformCU3Eig2 m p) := by
  dsimp only
  set N := cyclicUnionNonEdge (by omega : 3 ≤ 3) (uniformCU3ModOf hm)
  set A0 := perturbedA p N 0
  set lam2 := uniformCU3Eig2 m p
  let v : Fin (3 * m) → ℂ := fun i => omega3 ^ (uniformCU3ModOf hm i).val
  have hv_ne : v ≠ 0 := by
    intro h0
    have hi := congr_fun h0 ⟨0, by omega⟩
    have hm0 : (uniformCU3ModOf hm ⟨0, by omega⟩).val = 0 := by
      simp [uniformCU3ModOf]
    simp [v, hm0] at hi
  have hmul : (A0.map (algebraMap ℝ ℂ)).mulVec v = lam2 • v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp (prod3Equiv hm)]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    set a := uniformCU3ModOf hm i
    -- Evaluate A0 i (prod3Equiv hm (b, k)) using module equality.
    have hentry : ∀ (b : Fin 3) (k : Fin m),
        (A0 i (prod3Equiv hm (b, k)) : ℂ) * v (prod3Equiv hm (b, k)) =
        (if i = prod3Equiv hm (b, k) then (p.ε : ℂ) * omega3 ^ a.val else 0) +
        ((if a = b ∨ (b.val + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) *
          omega3 ^ b.val) := by
      intro b k
      have hmb : uniformCU3ModOf hm (prod3Equiv hm (b, k)) = b := uniformCU3ModOf_prod3 hm b k
      have hv_eq : v (prod3Equiv hm (b, k)) = omega3 ^ b.val := by simp [v, hmb]
      rw [hv_eq]
      by_cases hiq : i = prod3Equiv hm (b, k)
      · have hab : a = b := by dsimp only [a]; rw [hiq, hmb]
        subst hab
        simp only [hiq, ↓reduceIte, true_or, A0, perturbedA_diag, Complex.ofReal_one, one_mul]
        push_cast; ring
      · simp only [hiq, ↓reduceIte, zero_add]
        dsimp only [A0]
        rw [perturbedA_off p N 0 hiq]
        simp only [Matrix.zero_apply, sub_zero, N, cyclicUnionNonEdge, hiq, ↓reduceIte, hmb]
        change ((1 - p.ε + (p.δ + p.ε) *
            if a = b ∨ (b.val + 1) % 3 = a.val then (0 : ℝ) else 1 : ℝ) : ℂ) * omega3 ^ b.val = _
        by_cases hadj : a = b ∨ (b.val + 1) % 3 = a.val
        · simp [hadj]
        · simp only [hadj, ↓reduceIte, mul_one]; push_cast; ring
    simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hdiag_tot :
        (∑ k : Fin m, if i = prod3Equiv hm (0, k) then (p.ε : ℂ) * omega3 ^ a.val else 0) +
        (∑ k : Fin m, if i = prod3Equiv hm (1, k) then (p.ε : ℂ) * omega3 ^ a.val else 0) +
        (∑ k : Fin m, if i = prod3Equiv hm (2, k) then (p.ε : ℂ) * omega3 ^ a.val else 0) =
        (p.ε : ℂ) * omega3 ^ a.val := by
      have h1 :
          (∑ k : Fin m, if i = prod3Equiv hm (0, k) then (p.ε : ℂ) * omega3 ^ a.val else 0) +
          (∑ k : Fin m, if i = prod3Equiv hm (1, k) then (p.ε : ℂ) * omega3 ^ a.val else 0) +
          (∑ k : Fin m, if i = prod3Equiv hm (2, k) then (p.ε : ℂ) * omega3 ^ a.val else 0) =
          ∑ p_idx : Fin 3 × Fin m,
            if i = prod3Equiv hm p_idx then (p.ε : ℂ) * omega3 ^ a.val else 0 := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_three]
      rw [h1, Equiv.sum_comp (prod3Equiv hm)
        (fun j : Fin (3 * m) => if i = j then (p.ε : ℂ) * omega3 ^ a.val else 0)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hrearr :
        ((∑ k : Fin m, if i = prod3Equiv hm (0, k) then (p.ε : ℂ) * omega3 ^ a.val else 0) +
          (m : ℂ) * ((if a = 0 ∨ (0 + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * omega3 ^ 0)) +
        ((∑ k : Fin m, if i = prod3Equiv hm (1, k) then (p.ε : ℂ) * omega3 ^ a.val else 0) +
          (m : ℂ) * ((if a = 1 ∨ (1 + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * omega3 ^ 1)) +
        ((∑ k : Fin m, if i = prod3Equiv hm (2, k) then (p.ε : ℂ) * omega3 ^ a.val else 0) +
          (m : ℂ) * ((if a = 2 ∨ (2 + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * omega3 ^ 2)) =
        (p.ε : ℂ) * omega3 ^ a.val +
          (m : ℂ) * ((if a = 0 ∨ (0 + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * omega3 ^ 0) +
          (m : ℂ) * ((if a = 1 ∨ (1 + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * omega3 ^ 1) +
          (m : ℂ) * ((if a = 2 ∨ (2 + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * omega3 ^ 2) := by
      linear_combination hdiag_tot
    change _ = lam2 * omega3 ^ a.val
    rw [show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl]
    rw [hrearr]
    have h3 : omega3 ^ 3 = 1 := omega3_cube_eq
    have h4 : omega3 ^ 4 = omega3 := by rw [pow_succ, h3, one_mul]
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by
      rcases a with ⟨av, hav⟩
      interval_cases av
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases ha_cases with ha0 | ha1 | ha2
    · rw [ha0]
      simp only [Fin.val_zero, true_or, or_true, ↓reduceIte, pow_zero, pow_one, mul_one,
        show ¬ ((0 : Fin 3) = 1 ∨ (1 + 1) % 3 = 0) by decide, lam2, uniformCU3Eig2]
      ring
    · rw [ha1]
      simp only [Fin.val_one, true_or, or_true, ↓reduceIte, pow_zero, pow_one, mul_one,
        show ¬ ((1 : Fin 3) = 2 ∨ (2 + 1) % 3 = 1) by decide, lam2, uniformCU3Eig2]
      linear_combination -(m : ℂ) * ((1 - p.ε : ℝ) : ℂ) * h3
    · rw [ha2]
      simp only [show (2 : Fin 3).val = 2 from rfl, true_or, or_true, ↓reduceIte, pow_zero,
        pow_one, mul_one, show ¬ ((2 : Fin 3) = 0 ∨ (0 + 1) % 3 = 2) by decide,
        lam2, uniformCU3Eig2]
      linear_combination -(m : ℂ) * ((1 + p.δ : ℝ) : ℂ) * h3 - (m : ℂ) * ((1 - p.ε : ℝ) : ℂ) * h4
  -- Convert eigenvector into charpoly.IsRoot:
  change ((A0.map (algebraMap ℝ ℂ)).charpoly).eval lam2 = 0
  rw [Matrix.eval_charpoly]
  have hzero : (Matrix.scalar (Fin (3 * m)) lam2 - A0.map (algebraMap ℝ ℂ)).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, hmul]
    funext i
    simp [Matrix.scalar_apply]
  have hdet0 : (Matrix.scalar (Fin (3 * m)) lam2 - A0.map (algebraMap ℝ ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hzero⟩
  simpa [Matrix.charmatrix, Matrix.map_sub, Matrix.scalar_apply] using hdet0

/-- All four distinct eigenvalues `{ε, lam1, lam2, conj(lam2)}` of `CU(K_m, K_m, K_m)` lie at
distance at least `R'` from any `z` on the circle `‖z - lam2‖ = R'` with
`0 < R' < (m * δ + (m - 2) * ε) / 2`. -/
private lemma uniformCU3_eig_dist_lb {m : ℕ} (hm : 1 ≤ m) (p : LegalParams)
    {z : ℂ} {R' : ℝ} (hR'_pos : 0 < R')
    (hR'_lt : R' < ((m : ℝ) * p.δ + ((m : ℝ) - 2) * p.ε) / 2)
    (hz_sphere : ‖z - uniformCU3Eig2 m p‖ = R') :
    R' ^ 2 ≤ Complex.normSq (z - (p.ε : ℂ)) ∧
    R' ^ 2 ≤ Complex.normSq (z - uniformCU3Eig1 m p) ∧
    R' ^ 2 ≤ Complex.normSq (z - uniformCU3Eig2 m p) ∧
    R' ^ 2 ≤ Complex.normSq (z - starRingEnd ℂ (uniformCU3Eig2 m p)) := by
  let lam1 : ℂ := uniformCU3Eig1 m p
  let lam2 : ℂ := uniformCU3Eig2 m p
  let lam3 : ℂ := starRingEnd ℂ lam2
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_eq : ∀ ζ : ℂ, Complex.normSq ζ = ‖ζ‖ ^ 2 := fun ζ => (Complex.sq_norm ζ).symm
  have hlam2_re : lam2.re = -((m : ℝ) * p.δ + ((m : ℝ) - 2) * p.ε) / 2 := uniformCU3Eig2_re m p
  have hlam2_im : lam2.im = (Real.sqrt 3 / 2) * (m : ℝ) * (p.δ + p.ε) := uniformCU3Eig2_im m p
  have hd_lam2 : R' ^ 2 ≤ Complex.normSq (z - lam2) := by
    rw [hnorm_eq, hz_sphere]
  have hdist_eps : 2 * R' < ‖lam2 - (p.ε : ℂ)‖ := by
    have hsq : Complex.normSq (lam2 - (p.ε : ℂ)) = ((m : ℝ) * (p.δ + p.ε)) ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, hlam2_re, hlam2_im]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    have hnorm : ‖lam2 - (p.ε : ℂ)‖ = (m : ℝ) * (p.δ + p.ε) := by
      have hnn : 0 ≤ (m : ℝ) * (p.δ + p.ε) := mul_nonneg (le_of_lt hmR_pos) (le_of_lt p.hδ_add_ε_pos)
      have hsq' : ‖lam2 - (p.ε : ℂ)‖ ^ 2 = ((m : ℝ) * (p.δ + p.ε)) ^ 2 := by rw [← hnorm_eq, hsq]
      nlinarith [norm_nonneg (lam2 - (p.ε : ℂ))]
    rw [hnorm]
    nlinarith [p.hε_pos]
  have hd_eps : R' ^ 2 ≤ Complex.normSq (z - (p.ε : ℂ)) := by
    rw [hnorm_eq]
    have htri : ‖lam2 - (p.ε : ℂ)‖ ≤ ‖z - lam2‖ + ‖z - (p.ε : ℂ)‖ := by
      have hid : lam2 - (p.ε : ℂ) = (z - (p.ε : ℂ)) - (z - lam2) := by ring
      rw [hid]
      have := norm_sub_le (z - (p.ε : ℂ)) (z - lam2)
      linarith
    have hge : R' ≤ ‖z - (p.ε : ℂ)‖ := by linarith
    nlinarith
  have hd_lam1 : R' ^ 2 ≤ Complex.normSq (z - lam1) := by
    have hdist1 : 2 * R' < ‖lam2 - lam1‖ := by
      have hsq_ge : Complex.normSq (lam2 - (p.ε : ℂ)) ≤ Complex.normSq (lam2 - lam1) := by
        have hre_diff : (lam2 - lam1).re = (lam2 - (p.ε : ℂ)).re - (m : ℝ) * (3 + p.δ - 2 * p.ε) := by
          dsimp only [lam1, uniformCU3Eig1]; simp; ring
        have him_eq : (lam2 - lam1).im = (lam2 - (p.ε : ℂ)).im := by
          dsimp only [lam1, uniformCU3Eig1]; simp
        have hre_neg : (lam2 - (p.ε : ℂ)).re < 0 := by
          simp only [Complex.sub_re, Complex.ofReal_re, hlam2_re]
          nlinarith [p.hδ_add_ε_pos]
        have hshift_pos : 0 < (m : ℝ) * (3 + p.δ - 2 * p.ε) := by
          nlinarith [p.hδ_pos, p.hε_lt_one]
        simp only [Complex.normSq_apply, hre_diff, him_eq]
        nlinarith
      rw [hnorm_eq, hnorm_eq] at hsq_ge
      have hle : ‖lam2 - (p.ε : ℂ)‖ ≤ ‖lam2 - lam1‖ := by
        nlinarith [norm_nonneg (lam2 - (p.ε : ℂ)), norm_nonneg (lam2 - lam1)]
      linarith
    rw [hnorm_eq]
    have htri : ‖lam2 - lam1‖ ≤ ‖z - lam2‖ + ‖z - lam1‖ := by
      have hid : lam2 - lam1 = (z - lam1) - (z - lam2) := by ring
      rw [hid]
      have := norm_sub_le (z - lam1) (z - lam2)
      linarith
    have hge : R' ≤ ‖z - lam1‖ := by linarith
    nlinarith
  have hd_lam3 : R' ^ 2 ≤ Complex.normSq (z - lam3) := by
    have hdist3 : 2 * R' < ‖lam2 - lam3‖ := by
      have hsq : Complex.normSq (lam2 - lam3) = 3 * ((m : ℝ) * (p.δ + p.ε)) ^ 2 := by
        simp only [lam3, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.conj_re, Complex.conj_im, sub_self, zero_mul, zero_add, sub_neg_eq_add,
          hlam2_im]
        ring_nf
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      have hsq_ge : ((m : ℝ) * (p.δ + p.ε)) ^ 2 ≤ ‖lam2 - lam3‖ ^ 2 := by
        rw [← hnorm_eq, hsq]; nlinarith [sq_nonneg ((m : ℝ) * (p.δ + p.ε))]
      have hge : (m : ℝ) * (p.δ + p.ε) ≤ ‖lam2 - lam3‖ := by
        nlinarith [norm_nonneg (lam2 - lam3), mul_nonneg (le_of_lt hmR_pos) (le_of_lt p.hδ_add_ε_pos)]
      nlinarith [p.hε_pos]
    rw [hnorm_eq]
    have htri : ‖lam2 - lam3‖ ≤ ‖z - lam2‖ + ‖z - lam3‖ := by
      have hid : lam2 - lam3 = (z - lam3) - (z - lam2) := by ring
      rw [hid]
      have := norm_sub_le (z - lam3) (z - lam2)
      linarith
    have hge : R' ≤ ‖z - lam3‖ := by linarith
    nlinarith
  exact ⟨hd_eps, hd_lam1, hd_lam2, hd_lam3⟩

/-- **Circle-Resolvent Lower Bound for Uniform `CU(K_m, K_m, K_m)`:**
For any `z : ℂ` on the circle `‖z - λ₂‖ = R'` with `0 < R' < (m δ + (m - 2) ε) / 2` and any
complex vector `w : Fin (3 * m) → ℂ`,
`R'² * ∑ i, ‖w i‖² ≤ ∑ i, ‖((z I - A₀) *ᵥ w) i‖²`. -/
theorem uniformCU3_circle_resolvent_lb {m : ℕ} (hm : 1 ≤ m) (p : LegalParams)
    {z : ℂ} {R' : ℝ} (hR'_pos : 0 < R')
    (hR'_lt : R' < ((m : ℝ) * p.δ + ((m : ℝ) - 2) * p.ε) / 2)
    (hz_sphere : ‖z - uniformCU3Eig2 m p‖ = R')
    (w : Fin (3 * m) → ℂ) :
    let N := cyclicUnionNonEdge (by omega : 3 ≤ 3) (uniformCU3ModOf hm)
    let A0 := perturbedA p N 0
    R' ^ 2 * ∑ i : Fin (3 * m), Complex.normSq (w i) ≤
    ∑ i : Fin (3 * m), Complex.normSq (((Matrix.scalar (Fin (3 * m)) z - A0.map (algebraMap ℝ ℂ)).mulVec w) i) := by
  dsimp only
  set N := cyclicUnionNonEdge (by omega : 3 ≤ 3) (uniformCU3ModOf hm)
  set A0 := perturbedA p N 0
  set lam1 := uniformCU3Eig1 m p
  set lam2 := uniformCU3Eig2 m p
  set lam3 := starRingEnd ℂ lam2
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Block means b_a and block zero-sum residuals u(a, k):
  let wp : Fin 3 × Fin m → ℂ := fun pk => w (prod3Equiv hm pk)
  let b : Fin 3 → ℂ := fun a => (∑ k : Fin m, wp (a, k)) / (m : ℂ)
  let u : Fin 3 × Fin m → ℂ := fun pk => wp pk - b pk.1
  have hu_orth : ∀ a : Fin 3, ∑ k : Fin m, u (a, k) = 0 := by
    intro a
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, b]
    rw [mul_div_cancel₀ _ hmC_ne, sub_self]
  -- 3-point DFT coefficients of (b 0, b 1, b 2):
  let c₀ : ℂ := (b 0 + b 1 + b 2) / 3
  let c₁ : ℂ := (b 0 + omega3 ^ 2 * b 1 + omega3 * b 2) / 3
  let c₂ : ℂ := (b 0 + omega3 * b 1 + omega3 ^ 2 * b 2) / 3
  have h3 : omega3 ^ 3 = 1 := omega3_cube_eq
  have h4 : omega3 ^ 4 = omega3 := by rw [pow_succ, h3, one_mul]
  have hsum_w : 1 + omega3 + omega3 ^ 2 = 0 := omega3_sum_zero
  have hb0 : b 0 = c₀ + c₁ + c₂ := by
    dsimp only [c₀, c₁, c₂]; linear_combination -((b 1 + b 2) / 3) * hsum_w
  have hb1 : b 1 = c₀ + omega3 * c₁ + omega3 ^ 2 * c₂ := by
    dsimp only [c₀, c₁, c₂]
    linear_combination -((b 0 + b 2) / 3) * hsum_w - (b 2 / 3) * h4 - (2 * b 1 / 3) * h3
  have hb2 : b 2 = c₀ + omega3 ^ 2 * c₁ + omega3 * c₂ := by
    dsimp only [c₀, c₁, c₂]
    linear_combination -((b 0 + b 1) / 3) * hsum_w - (b 1 / 3) * h4 - (2 * b 2 / 3) * h3
  -- Express lam3 in terms of omega3:
  have hlam3_eq : lam3 = (p.ε : ℂ) + (m : ℂ) * ((1 - p.ε : ℝ) : ℂ) +
      (m : ℂ) * ((1 + p.δ : ℝ) : ℂ) * omega3 ^ 2 +
      (m : ℂ) * ((1 - p.ε : ℝ) : ℂ) * omega3 := by
    dsimp only [lam3, lam2, uniformCU3Eig2]
    rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, map_natCast, omega3_conj]
    have hconj2 : (omega3 ^ 2) ^ 2 = omega3 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, h3, one_mul, pow_one]
    rw [hconj2]
  -- Evaluate ((z I - A0_C) *ᵥ w) at prod3Equiv hm (a, k):
  let d₀ : ℂ := (z - lam1) * c₀
  let d₁ : ℂ := (z - lam2) * c₁
  let d₂ : ℂ := (z - lam3) * c₂
  let q : Fin 3 → ℂ := ![d₀ + d₁ + d₂, d₀ + omega3 * d₁ + omega3 ^ 2 * d₂, d₀ + omega3 ^ 2 * d₁ + omega3 * d₂]
  have haction : ∀ (a : Fin 3) (k : Fin m),
      ((Matrix.scalar (Fin (3 * m)) z - A0.map (algebraMap ℝ ℂ)).mulVec w) (prod3Equiv hm (a, k)) =
      (z - (p.ε : ℂ)) * u (a, k) + q a := by
    intro a k
    set idx := prod3Equiv hm (a, k)
    have hma : uniformCU3ModOf hm idx = a := uniformCU3ModOf_prod3 hm a k
    have hsub_eval :
        ((Matrix.scalar (Fin (3 * m)) z - A0.map (algebraMap ℝ ℂ)).mulVec w) idx =
        z * wp (a, k) - ∑ j : Fin (3 * m), (A0 idx j : ℂ) * w j := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rfl
    rw [hsub_eval, ← Equiv.sum_comp (prod3Equiv hm), Fintype.sum_prod_type, Fin.sum_univ_three]
    have hentry : ∀ (b' : Fin 3) (k' : Fin m),
        (A0 idx (prod3Equiv hm (b', k')) : ℂ) * wp (b', k') =
        (if idx = prod3Equiv hm (b', k') then (p.ε : ℂ) * wp (a, k) else 0) +
        ((if a = b' ∨ (b'.val + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) *
          wp (b', k')) := by
      intro b' k'
      have hmb : uniformCU3ModOf hm (prod3Equiv hm (b', k')) = b' :=
        uniformCU3ModOf_prod3 hm b' k'
      by_cases hiq : idx = prod3Equiv hm (b', k')
      · have hpair : (a, k) = (b', k') := (prod3Equiv hm).injective hiq
        have hab : a = b' := congr_arg Prod.fst hpair
        have hkk : k = k' := congr_arg Prod.snd hpair
        subst hab; subst hkk
        simp only [hiq, ↓reduceIte, true_or, A0, perturbedA_diag, Complex.ofReal_one, one_mul]
        push_cast; ring
      · simp only [hiq, ↓reduceIte, zero_add]
        dsimp only [A0]
        rw [perturbedA_off p N 0 hiq]
        simp only [Matrix.zero_apply, sub_zero, N, cyclicUnionNonEdge, hiq, ↓reduceIte, hma, hmb]
        by_cases hadj : a = b' ∨ (b'.val + 1) % 3 = a.val
        · simp [hadj]
        · simp only [hadj, ↓reduceIte, mul_one]; push_cast; ring
    have hsum_wp : ∀ b' : Fin 3, ∑ k' : Fin m, wp (b', k') = (m : ℂ) * b b' := fun b' => by
      dsimp only [b]; rw [mul_div_cancel₀ _ hmC_ne]
    have hblock : ∀ b' : Fin 3,
        ∑ k' : Fin m, (A0 idx (prod3Equiv hm (b', k')) : ℂ) * wp (b', k') =
        (∑ k' : Fin m, if idx = prod3Equiv hm (b', k') then (p.ε : ℂ) * wp (a, k) else 0) +
        (if a = b' ∨ (b'.val + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) *
          ((m : ℂ) * b b') := by
      intro b'
      simp_rw [hentry b', Finset.sum_add_distrib, ← Finset.mul_sum, hsum_wp b']
    change z * wp (a, k) -
      ((∑ k' : Fin m, (A0 idx (prod3Equiv hm (0, k')) : ℂ) * wp (0, k')) +
       (∑ k' : Fin m, (A0 idx (prod3Equiv hm (1, k')) : ℂ) * wp (1, k')) +
       (∑ k' : Fin m, (A0 idx (prod3Equiv hm (2, k')) : ℂ) * wp (2, k'))) = _
    rw [hblock 0, hblock 1, hblock 2]
    have hdiag_tot :
        (∑ k' : Fin m, if idx = prod3Equiv hm (0, k') then (p.ε : ℂ) * wp (a, k) else 0) +
        (∑ k' : Fin m, if idx = prod3Equiv hm (1, k') then (p.ε : ℂ) * wp (a, k) else 0) +
        (∑ k' : Fin m, if idx = prod3Equiv hm (2, k') then (p.ε : ℂ) * wp (a, k) else 0) =
        (p.ε : ℂ) * wp (a, k) := by
      have h1 :
          (∑ k' : Fin m, if idx = prod3Equiv hm (0, k') then (p.ε : ℂ) * wp (a, k) else 0) +
          (∑ k' : Fin m, if idx = prod3Equiv hm (1, k') then (p.ε : ℂ) * wp (a, k) else 0) +
          (∑ k' : Fin m, if idx = prod3Equiv hm (2, k') then (p.ε : ℂ) * wp (a, k) else 0) =
          ∑ p_idx : Fin 3 × Fin m,
            if idx = prod3Equiv hm p_idx then (p.ε : ℂ) * wp (a, k) else 0 := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_three]
      rw [h1, Equiv.sum_comp (prod3Equiv hm)
        (fun j : Fin (3 * m) => if idx = j then (p.ε : ℂ) * wp (a, k) else 0)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hrearr :
        z * wp (a, k) -
          (((∑ k' : Fin m, if idx = prod3Equiv hm (0, k') then (p.ε : ℂ) * wp (a, k) else 0) +
            (if a = 0 ∨ ((0 : Fin 3).val + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * ((m : ℂ) * b 0)) +
           ((∑ k' : Fin m, if idx = prod3Equiv hm (1, k') then (p.ε : ℂ) * wp (a, k) else 0) +
            (if a = 1 ∨ ((1 : Fin 3).val + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * ((m : ℂ) * b 1)) +
           ((∑ k' : Fin m, if idx = prod3Equiv hm (2, k') then (p.ε : ℂ) * wp (a, k) else 0) +
            (if a = 2 ∨ ((2 : Fin 3).val + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * ((m : ℂ) * b 2))) =
        z * wp (a, k) - ((p.ε : ℂ) * wp (a, k) +
          (if a = 0 ∨ (0 + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * ((m : ℂ) * b 0) +
          (if a = 1 ∨ (1 + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * ((m : ℂ) * b 1) +
          (if a = 2 ∨ (2 + 1) % 3 = a.val then ((1 - p.ε : ℝ) : ℂ) else ((1 + p.δ : ℝ) : ℂ)) * ((m : ℂ) * b 2)) := by
      rw [show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
        show (2 : Fin 3).val = 2 from rfl]
      linear_combination -hdiag_tot
    rw [hrearr]
    have hwp_split : ∀ a' : Fin 3, wp (a', k) = u (a', k) + b a' := fun a' => by dsimp [u]; ring
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by
      have hall : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      exact hall a
    rcases ha_cases with rfl | rfl | rfl
    · simp only [Fin.val_zero, true_or, or_true, ↓reduceIte, q, Matrix.cons_val_zero,
        show ¬ ((0 : Fin 3) = 1 ∨ (1 + 1) % 3 = 0) by decide]
      rw [hwp_split 0, hb0, hb1, hb2]
      dsimp only [d₀, d₁, d₂, lam1, lam2, uniformCU3Eig1, uniformCU3Eig2]
      rw [hlam3_eq]
      push_cast
      ring
    · simp only [Fin.val_one, true_or, or_true, ↓reduceIte, q, Matrix.cons_val_one,
        Matrix.cons_val_zero, show ¬ ((1 : Fin 3) = 2 ∨ (2 + 1) % 3 = 1) by decide]
      rw [hwp_split 1, hb0, hb1, hb2]
      dsimp only [d₀, d₁, d₂, lam1, lam2, uniformCU3Eig1, uniformCU3Eig2]
      rw [hlam3_eq]
      push_cast
      linear_combination
        (m : ℂ) * (1 - (p.ε : ℂ)) * c₁ * h3 +
        (m : ℂ) * (1 + (p.δ : ℂ)) * c₂ * h4 +
        (m : ℂ) * (1 - (p.ε : ℂ)) * c₂ * h3
    · simp only [show (2 : Fin 3).val = 2 from rfl, true_or, or_true, ↓reduceIte, q,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        show ¬ ((2 : Fin 3) = 0 ∨ (0 + 1) % 3 = 2) by decide]
      rw [hwp_split 2, hb0, hb1, hb2]
      dsimp only [d₀, d₁, d₂, lam1, lam2, uniformCU3Eig1, uniformCU3Eig2]
      rw [hlam3_eq]
      push_cast
      linear_combination
        (m : ℂ) * (1 + (p.δ : ℂ)) * c₁ * h3 +
        (m : ℂ) * (1 - (p.ε : ℂ)) * c₁ * h4 +
        (m : ℂ) * (1 + (p.δ : ℂ)) * c₂ * h3
  -- Pythagoras for ‖w‖₂² and ‖(z I - A0_C) w‖₂²:
  let U2 : ℝ := ∑ pk : Fin 3 × Fin m, Complex.normSq (u pk)
  have hw_pyth : ∑ i : Fin (3 * m), Complex.normSq (w i) =
      U2 + 3 * (m : ℝ) * (Complex.normSq c₀ + Complex.normSq c₁ + Complex.normSq c₂) := by
    rw [← Equiv.sum_comp (prod3Equiv hm), Fintype.sum_prod_type]
    change ∑ a : Fin 3, ∑ k : Fin m, Complex.normSq (wp (a, k)) = _
    have hblk : ∀ a : Fin 3, ∑ k : Fin m, Complex.normSq (wp (a, k)) =
        (∑ k : Fin m, Complex.normSq (u (a, k))) + (m : ℝ) * Complex.normSq (b a) := by
      intro a
      have hrw : ∀ k : Fin m, wp (a, k) = u (a, k) + b a := fun k => by dsimp [u]; ring
      simp_rw [hrw]
      have h1 := normSq_add_orth_sum Finset.univ (fun k : Fin m => u (a, k)) (b a) (hu_orth a)
      simpa [Finset.card_univ, Fintype.card_fin] using h1
    simp_rw [hblk, Finset.sum_add_distrib]
    have hU2 : ∑ a : Fin 3, ∑ k : Fin m, Complex.normSq (u (a, k)) = U2 :=
      (Fintype.sum_prod_type (fun pk : Fin 3 × Fin m => Complex.normSq (u pk))).symm
    rw [hU2, Fin.sum_univ_three, hb0, hb1, hb2]
    have hp := dft3_parseval c₀ c₁ c₂
    linear_combination (m : ℝ) * hp
  have hres_pyth :
      ∑ i : Fin (3 * m),
        Complex.normSq (((Matrix.scalar (Fin (3 * m)) z - A0.map (algebraMap ℝ ℂ)).mulVec w) i) =
      Complex.normSq (z - (p.ε : ℂ)) * U2 +
      3 * (m : ℝ) * (Complex.normSq (z - lam1) * Complex.normSq c₀ +
        Complex.normSq (z - lam2) * Complex.normSq c₁ +
        Complex.normSq (z - lam3) * Complex.normSq c₂) := by
    rw [← Equiv.sum_comp (prod3Equiv hm), Fintype.sum_prod_type]
    have hblk : ∀ a : Fin 3,
        ∑ k : Fin m, Complex.normSq
          (((Matrix.scalar (Fin (3 * m)) z - A0.map (algebraMap ℝ ℂ)).mulVec w) (prod3Equiv hm (a, k))) =
        Complex.normSq (z - (p.ε : ℂ)) * (∑ k : Fin m, Complex.normSq (u (a, k))) +
        (m : ℝ) * Complex.normSq (q a) := by
      intro a
      simp_rw [haction a]
      have horth_scaled : ∑ k : Fin m, (z - (p.ε : ℂ)) * u (a, k) = 0 := by
        rw [← Finset.mul_sum, hu_orth a, mul_zero]
      have h1 := normSq_add_orth_sum Finset.univ (fun k : Fin m => (z - (p.ε : ℂ)) * u (a, k))
        (q a) horth_scaled
      simp only [Finset.card_univ, Fintype.card_fin, map_mul, ← Finset.mul_sum] at h1
      exact h1
    simp_rw [hblk, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hU2 : ∑ a : Fin 3, ∑ k : Fin m, Complex.normSq (u (a, k)) = U2 :=
      (Fintype.sum_prod_type (fun pk : Fin 3 × Fin m => Complex.normSq (u pk))).symm
    rw [hU2, Fin.sum_univ_three]
    have hp := dft3_parseval d₀ d₁ d₂
    have hq0 : q 0 = d₀ + d₁ + d₂ := rfl
    have hq1 : q 1 = d₀ + omega3 * d₁ + omega3 ^ 2 * d₂ := rfl
    have hq2 : q 2 = d₀ + omega3 ^ 2 * d₁ + omega3 * d₂ := rfl
    rw [hq0, hq1, hq2]
    have hp_mul : Complex.normSq (d₀ + d₁ + d₂) +
        Complex.normSq (d₀ + omega3 * d₁ + omega3 ^ 2 * d₂) +
        Complex.normSq (d₀ + omega3 ^ 2 * d₁ + omega3 * d₂) =
        3 * (Complex.normSq (z - lam1) * Complex.normSq c₀ +
          Complex.normSq (z - lam2) * Complex.normSq c₁ +
          Complex.normSq (z - lam3) * Complex.normSq c₂) := by
      simpa only [d₀, d₁, d₂, map_mul] using hp
    linear_combination (m : ℝ) * hp_mul
  -- Apply separated eigenvalue distance lower bounds:
  obtain ⟨hd_eps, hd_lam1, hd_lam2, hd_lam3⟩ :=
    uniformCU3_eig_dist_lb hm p hR'_pos hR'_lt hz_sphere
  -- Combine into Pythagoras lower bound without nonlinear search:
  rw [hw_pyth, hres_pyth]
  have hU2_nn : 0 ≤ U2 := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h1 : R' ^ 2 * U2 ≤ Complex.normSq (z - (p.ε : ℂ)) * U2 :=
    mul_le_mul_of_nonneg_right hd_eps hU2_nn
  have h2 : R' ^ 2 * Complex.normSq c₀ ≤ Complex.normSq (z - lam1) * Complex.normSq c₀ :=
    mul_le_mul_of_nonneg_right hd_lam1 (Complex.normSq_nonneg _)
  have h3' : R' ^ 2 * Complex.normSq c₁ ≤ Complex.normSq (z - lam2) * Complex.normSq c₁ :=
    mul_le_mul_of_nonneg_right hd_lam2 (Complex.normSq_nonneg _)
  have h4' : R' ^ 2 * Complex.normSq c₂ ≤ Complex.normSq (z - lam3) * Complex.normSq c₂ :=
    mul_le_mul_of_nonneg_right hd_lam3 (Complex.normSq_nonneg _)
  have hsum_c : R' ^ 2 * (Complex.normSq c₀ + Complex.normSq c₁ + Complex.normSq c₂) ≤
      Complex.normSq (z - lam1) * Complex.normSq c₀ +
        Complex.normSq (z - lam2) * Complex.normSq c₁ +
        Complex.normSq (z - lam3) * Complex.normSq c₂ := by
    linarith
  have h3m_nn : (0 : ℝ) ≤ 3 * (m : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsum_c h3m_nn
  linarith

/-- Complex `L²` operator-norm bound for a real zero-diagonal perturbation matrix `ΔW`
(derived in 5 lines from `validPerturb_sq_norm_ub` on real and imaginary parts). -/
private lemma validPerturb_complex_sq_norm_ub {d : ℕ} (hd : 1 ≤ d)
    {ΔW : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hΔ : ValidPerturb ΔW η) (hη0 : 0 ≤ η) (w : Fin d → ℂ) :
    ∑ i : Fin d, Complex.normSq (((ΔW.map (algebraMap ℝ ℂ)).mulVec w) i) ≤
    (((d : ℝ) - 1) * η) ^ 2 * ∑ i : Fin d, Complex.normSq (w i) := by
  let wr : Fin d → ℝ := fun i => (w i).re
  let wi : Fin d → ℝ := fun i => (w i).im
  have hre : ∀ i : Fin d, (((ΔW.map (algebraMap ℝ ℂ)).mulVec w) i).re = ΔW.mulVec wr i := by
    intro i
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, wr]
  have him : ∀ i : Fin d, (((ΔW.map (algebraMap ℝ ℂ)).mulVec w) i).im = ΔW.mulVec wi i := by
    intro i
    simp [Matrix.mulVec, dotProduct, Complex.im_sum, wi]
  have hlhs : ∑ i : Fin d, Complex.normSq (((ΔW.map (algebraMap ℝ ℂ)).mulVec w) i) =
      (∑ i : Fin d, (ΔW.mulVec wr i) ^ 2) + (∑ i : Fin d, (ΔW.mulVec wi i) ^ 2) := by
    simp_rw [Complex.normSq_apply, hre, him, pow_two, Finset.sum_add_distrib]
  have hrhs : ∑ i : Fin d, Complex.normSq (w i) =
      (∑ i : Fin d, (wr i) ^ 2) + (∑ i : Fin d, (wi i) ^ 2) := by
    simp_rw [Complex.normSq_apply, pow_two, Finset.sum_add_distrib]
    rfl
  rw [hlhs, hrhs]
  have h1 := validPerturb_sq_norm_ub hd hΔ hη0 wr
  have h2 := validPerturb_sq_norm_ub hd hΔ hη0 wi
  linarith

/-! ### Part 3: Maximum-Modulus + Connectedness Root Homotopy Lemma -/

/-- Continuous matrix-homotopy root persistence in an open complex ball (using the maximum modulus
principle and connectedness of `[0, 1]`, with zero contour integrals):
if `A : ℝ → Matrix (Fin d) (Fin d) ℂ` is continuous on `[0, 1]`, `(A 0).charpoly` vanishes at `c`,
and `(A t).charpoly` never vanishes on the boundary sphere `‖z - c‖ = R'` for any `t ∈ [0, 1]`,
then `(A 1).charpoly` has a root inside the open ball `‖z - c‖ < R'`. -/
private theorem charpoly_root_ball_homotopy {d : ℕ}
    (A : ℝ → Matrix (Fin d) (Fin d) ℂ) (hA_cont : Continuous A)
    (c : ℂ) (R' : ℝ) (hR' : 0 < R')
    (h0_root : (A 0).charpoly.IsRoot c)
    (hsphere_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere c R', (A t).charpoly.eval z ≠ 0) :
    ∃ μ ∈ Metric.ball c R', (A 1).charpoly.IsRoot μ := by
  let eval2 : ℝ × ℂ → ℂ := fun tz => (A tz.1).charpoly.eval tz.2
  have heval_det : ∀ tz : ℝ × ℂ, eval2 tz = (Matrix.scalar (Fin d) tz.2 - A tz.1).det := by
    intro tz
    exact Matrix.eval_charpoly (A tz.1) tz.2
  have heval_cont : Continuous eval2 := by
    have hmat : Continuous (fun tz : ℝ × ℂ => Matrix.scalar (Fin d) tz.2 - A tz.1) := by
      refine continuous_matrix fun i j => ?_
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        exact continuous_snd.sub (((continuous_apply i).comp ((continuous_apply i).comp hA_cont)).comp continuous_fst)
      · simp only [hij, ↓reduceIte]
        exact continuous_const.sub (((continuous_apply j).comp ((continuous_apply i).comp hA_cont)).comp continuous_fst)
    have hdet_cont : Continuous (fun tz : ℝ × ℂ => (Matrix.scalar (Fin d) tz.2 - A tz.1).det) :=
      hmat.matrix_det
    exact hdet_cont.congr fun tz => (heval_det tz).symm
  -- E = {t ∈ [0, 1] | (A t).charpoly has a root in open ball B(c, R')}.
  let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∃ μ ∈ Metric.ball c R', (A t).charpoly.eval μ = 0}
  let F : Set ℝ := Set.Icc (0 : ℝ) 1 \ E
  have h0_mem : (0 : ℝ) ∈ E := ⟨⟨le_rfl, zero_le_one⟩, c, Metric.mem_ball_self hR', h0_root.eq_zero⟩
  -- Step 1: E is closed (compactness of closedBall + boundary sphere root-free).
  have hE_closed : IsClosed E := by
    apply IsSeqClosed.isClosed
    intro tseq t ht_mem ht_lim
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto ht_lim (Filter.Eventually.of_forall fun n => (ht_mem n).1)
    choose μseq hμ_ball hμ_root using fun n => (ht_mem n).2
    have hμ_cb : ∀ n, μseq n ∈ Metric.closedBall c R' := fun n =>
      Metric.ball_subset_closedBall (hμ_ball n)
    obtain ⟨μ, hμ_mem_cb, φ, hφ_mono, hμ_lim⟩ := (isCompact_closedBall c R').tendsto_subseq hμ_cb
    have hpair_lim : Filter.Tendsto (fun n => (tseq (φ n), μseq (φ n))) Filter.atTop (nhds (t, μ)) :=
      (ht_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hμ_lim
    have hev_lim : Filter.Tendsto (fun n => eval2 (tseq (φ n), μseq (φ n))) Filter.atTop
        (nhds (eval2 (t, μ))) :=
      (heval_cont.tendsto (t, μ)).comp hpair_lim
    have hev_zero : ∀ n, eval2 (tseq (φ n), μseq (φ n)) = 0 := fun n => hμ_root (φ n)
    have hroot_t : (A t).charpoly.eval μ = 0 := by
      have h0_lim : Filter.Tendsto (fun n => eval2 (tseq (φ n), μseq (φ n))) Filter.atTop (nhds 0) := by
        simp_rw [hev_zero]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hev_lim h0_lim
    have hdist_le : dist μ c ≤ R' := Metric.mem_closedBall.mp hμ_mem_cb
    have hdist_ne : dist μ c ≠ R' := fun heq =>
      hsphere_ne t ht_Icc μ (Metric.mem_sphere.mpr heq) hroot_t
    have hμ_in_ball : μ ∈ Metric.ball c R' := Metric.mem_ball.mpr (lt_of_le_of_ne hdist_le hdist_ne)
    exact ⟨ht_Icc, μ, hμ_in_ball, hroot_t⟩
  -- Step 2: E is relatively open in [0, 1] (maximum modulus principle on 1 / charpoly).
  have hE_relopen : ∀ t₀ ∈ E, ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist t t₀ < δ → t ∈ E := by
    intro t₀ ht₀
    obtain ⟨ht₀_Icc, μ₀, hμ₀_ball, hμ₀_root⟩ := ht₀
    have hr₁_pos : 0 < R' - dist μ₀ c := by
      have := Metric.mem_ball.mp hμ₀_ball; linarith
    let r₁ : ℝ := R' - dist μ₀ c
    -- Choose radius r ∈ (0, r₁) avoiding all finitely many other roots of (A t₀).charpoly.
    let Sdist : Finset ℝ := ((A t₀).charpoly.roots.toFinset.image (fun z => dist z μ₀)).erase 0
    have hr_exists : ∃ r : ℝ, 0 < r ∧ r < r₁ ∧
        ∀ z ∈ Metric.sphere μ₀ r, (A t₀).charpoly.eval z ≠ 0 := by
      by_cases hSne : Sdist.Nonempty
      · let mdist : ℝ := Sdist.min' hSne
        have hmdist_pos : 0 < mdist := by
          have hmem : mdist ∈ Sdist := Finset.min'_mem Sdist hSne
          rw [Finset.mem_erase, Finset.mem_image] at hmem
          obtain ⟨hne0, z, _, hdz⟩ := hmem
          have hnn : 0 ≤ mdist := by rw [← hdz]; exact dist_nonneg
          exact lt_of_le_of_ne hnn (Ne.symm hne0)
        refine ⟨min (r₁ / 2) (mdist / 2), lt_min (by linarith) (by linarith),
          lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
        intro z hz hev0
        have hroot_z : z ∈ (A t₀).charpoly.roots :=
          (Polynomial.mem_roots (A t₀).charpoly_monic.ne_zero).mpr hev0
        have hdz_eq : dist z μ₀ = min (r₁ / 2) (mdist / 2) := Metric.mem_sphere.mp hz
        have hdz_pos : 0 < dist z μ₀ := by rw [hdz_eq]; exact lt_min (by linarith) (by linarith)
        have hdz_mem : dist z μ₀ ∈ Sdist := by
          rw [Finset.mem_erase, Finset.mem_image]
          exact ⟨ne_of_gt hdz_pos, z, Multiset.mem_toFinset.mpr hroot_z, rfl⟩
        have hle : mdist ≤ dist z μ₀ := Finset.min'_le Sdist _ hdz_mem
        have hle2 : dist z μ₀ ≤ mdist / 2 := by rw [hdz_eq]; exact min_le_right _ _
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        refine ⟨r₁ / 2, by linarith, by linarith, ?_⟩
        intro z hz hev0
        have hroot_z : z ∈ (A t₀).charpoly.roots :=
          (Polynomial.mem_roots (A t₀).charpoly_monic.ne_zero).mpr hev0
        have hdz_eq : dist z μ₀ = r₁ / 2 := Metric.mem_sphere.mp hz
        have hdz_mem : dist z μ₀ ∈ Sdist := by
          rw [Finset.mem_erase, Finset.mem_image]
          exact ⟨by linarith, z, Multiset.mem_toFinset.mpr hroot_z, rfl⟩
        rw [hSne] at hdz_mem
        exact Finset.notMem_empty _ hdz_mem
    obtain ⟨r, hr_pos, hr_lt, hsph_ne⟩ := hr_exists
    have hcb_sub : Metric.closedBall μ₀ r ⊆ Metric.ball c R' := by
      intro z hz
      rw [Metric.mem_ball]
      have h1 : dist z μ₀ ≤ r := Metric.mem_closedBall.mp hz
      have h2 : dist z c ≤ dist z μ₀ + dist μ₀ c := dist_triangle z μ₀ c
      dsimp only [r₁] at hr_lt
      linarith
    -- Positive minimum m₀ of ‖(A t₀).charpoly.eval z‖ on the compact nonempty sphere S(μ₀, r).
    have hsph_ne_set : (Metric.sphere μ₀ r).Nonempty := by
      refine ⟨μ₀ + (r : ℂ), ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr_pos)]
    have hnorm_cont : ContinuousOn (fun z : ℂ => ‖(A t₀).charpoly.eval z‖) (Metric.sphere μ₀ r) :=
      ((A t₀).charpoly.continuous.norm).continuousOn
    obtain ⟨zmin, hzmin_mem, hzmin_le⟩ := (isCompact_sphere μ₀ r).exists_isMinOn hsph_ne_set hnorm_cont
    let m₀ : ℝ := ‖(A t₀).charpoly.eval zmin‖
    have hm₀_pos : 0 < m₀ := norm_pos_iff.mpr (hsph_ne zmin hzmin_mem)
    -- Uniform continuity of eval2 on compact [0, 1] × closedBall μ₀ r.
    let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall μ₀ r
    have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall μ₀ r)
    have hunif := hK_compact.uniformContinuousOn_of_continuous heval_cont.continuousOn
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp hunif (m₀ / 2) (by linarith)
    refine ⟨δ, hδ_pos, fun t ht_Icc ht_dist => ?_⟩
    have hclose : ∀ z ∈ Metric.closedBall μ₀ r,
        ‖(A t).charpoly.eval z - (A t₀).charpoly.eval z‖ < m₀ / 2 := by
      intro z hz
      have htz_K : (t, z) ∈ K := ⟨ht_Icc, hz⟩
      have ht0z_K : (t₀, z) ∈ K := ⟨ht₀_Icc, hz⟩
      have hdist_pair : dist (t, z) (t₀, z) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact ht_dist
      have hres := hδ_bound (t, z) htz_K (t₀, z) ht0z_K hdist_pair
      simpa [eval2, dist_eq_norm] using hres
    -- Suppose for contradiction that (A t).charpoly has no root in closedBall μ₀ r.
    have hex_root : ∃ μ ∈ Metric.closedBall μ₀ r, (A t).charpoly.eval μ = 0 := by
      by_contra hno
      push Not at hno
      let f : ℂ → ℂ := fun z => ((A t).charpoly.eval z)⁻¹
      have hf_diff_cb : DifferentiableOn ℂ f (Metric.closedBall μ₀ r) := by
        intro z hz
        exact ((A t).charpoly.differentiable.differentiableAt.differentiableWithinAt).inv (hno z hz)
      have hf_dc : DiffContOnCl ℂ f (Metric.ball μ₀ r) := by
        refine ⟨hf_diff_cb.mono Metric.ball_subset_closedBall, ?_⟩
        exact hf_diff_cb.continuousOn.mono Metric.closure_ball_subset_closedBall
      have hbound_fr : ∀ z ∈ frontier (Metric.ball μ₀ r), ‖f z‖ ≤ (m₀ / 2)⁻¹ := by
        intro z hz
        have hz_sph : z ∈ Metric.sphere μ₀ r := Metric.frontier_ball_subset_sphere hz
        have hz_cb : z ∈ Metric.closedBall μ₀ r := Metric.sphere_subset_closedBall hz_sph
        have h1 : m₀ ≤ ‖(A t₀).charpoly.eval z‖ := hzmin_le hz_sph
        have h2 : ‖(A t).charpoly.eval z - (A t₀).charpoly.eval z‖ < m₀ / 2 := hclose z hz_cb
        have htri : ‖(A t₀).charpoly.eval z‖ ≤
            ‖(A t).charpoly.eval z‖ + ‖(A t).charpoly.eval z - (A t₀).charpoly.eval z‖ := by
          have hid : (A t₀).charpoly.eval z =
              (A t).charpoly.eval z - ((A t).charpoly.eval z - (A t₀).charpoly.eval z) := by ring
          calc
            ‖(A t₀).charpoly.eval z‖
                = ‖(A t).charpoly.eval z - ((A t).charpoly.eval z - (A t₀).charpoly.eval z)‖ :=
                  congrArg norm hid
            _ ≤ ‖(A t).charpoly.eval z‖ + ‖(A t).charpoly.eval z - (A t₀).charpoly.eval z‖ :=
                  norm_sub_le _ _
        have hgt : m₀ / 2 < ‖(A t).charpoly.eval z‖ := by linarith
        dsimp only [f]
        rw [norm_inv]
        exact inv_anti₀ (by linarith) (le_of_lt hgt)
      have hμ₀_cl : μ₀ ∈ closure (Metric.ball μ₀ r) := subset_closure (Metric.mem_ball_self hr_pos)
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf_dc
        hbound_fr hμ₀_cl
      dsimp only [f] at hmax
      rw [norm_inv] at hmax
      have hμ₀_ne : (A t).charpoly.eval μ₀ ≠ 0 := hno μ₀ (Metric.mem_closedBall_self (le_of_lt hr_pos))
      have hμ₀_pos : 0 < ‖(A t).charpoly.eval μ₀‖ := norm_pos_iff.mpr hμ₀_ne
      have hle_m : m₀ / 2 ≤ ‖(A t).charpoly.eval μ₀‖ := by
        rwa [inv_le_inv₀ hμ₀_pos (by linarith)] at hmax
      have hlt_m : ‖(A t).charpoly.eval μ₀‖ < m₀ / 2 := by
        have := hclose μ₀ (Metric.mem_closedBall_self (le_of_lt hr_pos))
        simpa [hμ₀_root] using this
      linarith
    obtain ⟨μ, hμ_cb, hμ_r⟩ := hex_root
    exact ⟨ht_Icc, μ, hcb_sub hμ_cb, hμ_r⟩
  -- Step 3: F = [0, 1] \ E is closed; connectedness of [0, 1] yields 1 ∈ E.
  have hF_closed : IsClosed F := by
    apply IsSeqClosed.isClosed
    intro tseq t ht_mem ht_lim
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto ht_lim (Filter.Eventually.of_forall fun n => (ht_mem n).1)
    refine ⟨ht_Icc, ?_⟩
    intro ht_E
    obtain ⟨δ, hδ_pos, hball⟩ := hE_relopen t ht_E
    have hev := (Metric.tendsto_atTop.mp ht_lim) δ hδ_pos
    obtain ⟨N, hN⟩ := hev
    exact (ht_mem N).2 (hball (tseq N) (ht_mem N).1 (hN N (le_refl N)))
  have h1_in_E : (1 : ℝ) ∈ E := by
    have hconn := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    have hdisj : Set.Icc (0 : ℝ) 1 ∩ (E ∩ F) = ∅ := by
      ext t; simp [F]
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ E ∪ F := by
      intro t ht
      by_cases h : t ∈ E
      · exact Or.inl h
      · exact Or.inr ⟨ht, h⟩
    rcases hconn E F hE_closed hF_closed hsub hdisj with hIcc_E | hIcc_F
    · exact hIcc_E ⟨zero_le_one, le_rfl⟩
    · exfalso
      exact (hIcc_F ⟨le_rfl, zero_le_one⟩).2 h0_mem
  obtain ⟨_, μ, hμ_ball, hμ_root⟩ := h1_in_E
  exact ⟨μ, hμ_ball, hμ_root⟩

/-! ### Part 4: Proposition 4.3 (Normal Circle-Resolvent Exclusion for `CU(K_m, K_m, K_m)`) -/

/-- **Proposition 4.3 (Normal Circle-Resolvent Exclusion for Uniform `CU(K_m, K_m, K_m)`):**
For the uniform 3-module cyclic union `CU(K_m, K_m, K_m)` (`m ≥ 1`) on full support `d = 3m`,
whenever `0 ≤ η < (m δ + (m - 2) ε) / (2 (3m - 1))`, every admissible perturbation `ΔW` leaves at
least one complex eigenvalue of `perturbedA p N ΔW` in the open left half-plane `Re(μ) < 0`.
Hence `perturbedA p N ΔW` is NOT positive-stable (`¬ PosStable`), and the full support `univ`
admits no linearly stable fixed point (`¬ SupportsStableFP`). -/
theorem uniformCU3_normal_resolvent_excl {m : ℕ} (hm : 1 ≤ m) (p : LegalParams)
    (ΔW : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ) (η : ℝ)
    (hΔ : ValidPerturb ΔW η) (hη0 : 0 ≤ η)
    (hη : η < ((m : ℝ) * p.δ + ((m : ℝ) - 2) * p.ε) / (2 * (3 * (m : ℝ) - 1))) :
    let N := cyclicUnionNonEdge (by omega : 3 ≤ 3) (uniformCU3ModOf hm)
    ¬ PosStable (perturbedA p N ΔW) := by
  dsimp only
  set N := cyclicUnionNonEdge (by omega : 3 ≤ 3) (uniformCU3ModOf hm)
  set A0 := perturbedA p N 0
  set lam2 := uniformCU3Eig2 m p
  let M : ℝ := ((m : ℝ) * p.δ + ((m : ℝ) - 2) * p.ε) / 2
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h3m1_pos : (0 : ℝ) < 3 * (m : ℝ) - 1 := by linarith
  have hM_pos : 0 < M := uniformCU3Eig2_margin_pos hm p
  have hη_mul : (3 * (m : ℝ) - 1) * η < M := by
    have hden : (0 : ℝ) < 2 * (3 * (m : ℝ) - 1) := by linarith
    have h1 := (lt_div_iff₀ hden).mp hη
    dsimp only [M]; linarith
  -- Choose circle radius R' strictly between (3m - 1)η and M = |Re(lam2)|.
  let R' : ℝ := ((3 * (m : ℝ) - 1) * η + M) / 2
  have hR'_gt : (3 * (m : ℝ) - 1) * η < R' := by dsimp [R']; linarith
  have hR'_lt : R' < M := by dsimp [R']; linarith
  have hR'_pos : 0 < R' := by
    have hnn : 0 ≤ (3 * (m : ℝ) - 1) * η := mul_nonneg (le_of_lt h3m1_pos) hη0
    linarith
  -- Homotopy family A(t) = (perturbedA p N (t • ΔW))_ℂ for t ∈ [0, 1].
  let AC : ℝ → Matrix (Fin (3 * m)) (Fin (3 * m)) ℂ :=
    fun t => (perturbedA p N (t • ΔW)).map (algebraMap ℝ ℂ)
  have hAC_cont : Continuous AC := by
    refine continuous_matrix fun i j => ?_
    simp only [AC, Matrix.map_apply, Complex.coe_algebraMap]
    apply Complex.continuous_ofReal.comp
    by_cases hij : i = j
    · subst hij; simpa [perturbedA] using continuous_const
    · simp only [perturbedA, hij, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.sub (continuous_id.mul continuous_const)
  have h0_root : (AC 0).charpoly.IsRoot lam2 := by
    simpa [AC, A0, lam2] using uniformCU3_eig2_isRoot hm p
  -- On the circle sphere lam2 R', z I - A(t) is nonsingular for every t ∈ [0, 1].
  have hsphere_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere lam2 R',
      (AC t).charpoly.eval z ≠ 0 := by
    intro t ht z hz hev0
    have hdet0 : (Matrix.scalar (Fin (3 * m)) z - AC t).det = 0 := by
      rw [Matrix.eval_charpoly] at hev0
      simpa [Matrix.charmatrix, Matrix.map_sub, Matrix.scalar_apply] using hev0
    obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hΔt : ValidPerturb (t • ΔW) η := hΔ.smul_unit hη0 ht.1 ht.2
    have hsplit_mat : perturbedA p N (t • ΔW) = A0 - (t • ΔW) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [A0, perturbedA, hΔt.1 i]
      · simp [A0, perturbedA, hij]
    have hsplit_C : Matrix.scalar (Fin (3 * m)) z - AC t =
        (Matrix.scalar (Fin (3 * m)) z - A0.map (algebraMap ℝ ℂ)) +
          (t • ΔW).map (algebraMap ℝ ℂ) := by
      ext i j
      simp only [AC, hsplit_mat, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
        Complex.coe_algebraMap, Matrix.scalar_apply, Matrix.diagonal_apply]
      push_cast; ring
    have heq_vec : (Matrix.scalar (Fin (3 * m)) z - A0.map (algebraMap ℝ ℂ)).mulVec w =
        -(((t • ΔW).map (algebraMap ℝ ℂ)).mulVec w) := by
      rw [hsplit_C, Matrix.add_mulVec] at hw_zero
      exact eq_neg_of_add_eq_zero_left hw_zero
    have hz_norm : ‖z - uniformCU3Eig2 m p‖ = R' := by
      simpa [lam2, dist_eq_norm] using Metric.mem_sphere.mp hz
    have hlb : R' ^ 2 * ∑ i : Fin (3 * m), Complex.normSq (w i) ≤
        ∑ i : Fin (3 * m),
          Complex.normSq (((Matrix.scalar (Fin (3 * m)) z - A0.map (algebraMap ℝ ℂ)).mulVec w) i) :=
      uniformCU3_circle_resolvent_lb hm p hR'_pos hR'_lt hz_norm w
    have hub := validPerturb_complex_sq_norm_ub (by omega : 1 ≤ 3 * m) hΔt hη0 w
    have hcast_3m : ((3 * m : ℕ) : ℝ) - 1 = 3 * (m : ℝ) - 1 := by push_cast; ring
    rw [hcast_3m] at hub
    have hnorm_neg : ∀ i : Fin (3 * m),
        Complex.normSq (((Matrix.scalar (Fin (3 * m)) z - A0.map (algebraMap ℝ ℂ)).mulVec w) i) =
        Complex.normSq ((((t • ΔW).map (algebraMap ℝ ℂ)).mulVec w) i) := by
      intro i
      rw [heq_vec, Pi.neg_apply, Complex.normSq_neg]
    simp_rw [hnorm_neg] at hlb
    have hw_sq_pos : 0 < ∑ i : Fin (3 * m), Complex.normSq (w i) := by
      have hex : ∃ i0 : Fin (3 * m), w i0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hw_ne (funext hall)
      obtain ⟨i0, hi0⟩ := hex
      exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
        ⟨i0, Finset.mem_univ i0, Complex.normSq_pos.mpr hi0⟩
    have hsq_lt : ((3 * (m : ℝ) - 1) * η) ^ 2 < R' ^ 2 := by
      have hnn : 0 ≤ (3 * (m : ℝ) - 1) * η := mul_nonneg (le_of_lt h3m1_pos) hη0
      nlinarith
    nlinarith
  -- Apply homotopy theorem to obtain an eigenvalue μ ∈ ball lam2 R' of AC 1 = (perturbedA p N ΔW)_ℂ.
  obtain ⟨μ, hμ_ball, hμ_root⟩ := charpoly_root_ball_homotopy AC hAC_cont lam2 R' hR'_pos h0_root hsphere_ne
  intro hPos
  have hμ_re_pos : 0 < μ.re := by
    have hroot1 : ((perturbedA p N ΔW).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
      simpa [AC] using hμ_root
    exact hPos.charpoly_root_re_pos hroot1
  -- Yet every point in ball lam2 R' has Re(μ) < lam2.re + R' = -M + R' < 0!
  have hre_diff : |μ.re - lam2.re| ≤ ‖μ - lam2‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (μ - lam2)
  have hdist_lt : ‖μ - lam2‖ < R' := by simpa [dist_eq_norm] using Metric.mem_ball.mp hμ_ball
  have hre_lt : μ.re < lam2.re + R' := by linarith [(abs_le.mp hre_diff).2]
  have hlam2_re : lam2.re = -M := by
    dsimp only [lam2, M]
    rw [uniformCU3Eig2_re]
    ring
  linarith

end ModularCTLN

