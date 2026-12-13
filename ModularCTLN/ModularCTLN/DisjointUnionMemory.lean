import ModularCTLN.ModularBasic
import PerturbedCTLN.CliqueRobustness

/-!
# Model 1: Modular Disjoint Union Memories (Paper 5, Section 2 — Theorem 1)

This module formalizes Section 2 of Paper 5:

1. `cross_module_nonedge_lower_bound` and `cross_module_nonedge_eq_iff` (**Lemma 2.1**): Elementary
   zero-calculus proof that for any subset spanning `s ≥ 2` modules with block sizes `d_a ≤ k`
   (`k ≥ 2`) and total size `D = ∑ d_a`, the ordered cross-module non-edge count
   `L_ne = D² - ∑ d_a²` satisfies `(k + 1) * L_ne ≥ 2 * D * (D - 1)`, with exact equality if and
   only if the nonzero block sizes are `(k, 1)` (`D = k + 1`) or `k = 2` with `(2, 2)` (`D = 4`).
2. `disjoint_union_global_robustness` (**Theorem 2.2 / Theorem 1**): For `G = ⊔_{a=1}^L K_k^(a)`
   (`k ≥ 2`, arbitrary `L ≥ 1`) under `0 ≤ η < ε / (2k - 3)` and the `L`-independent cross-module
   condition `((k + 1) / 4) * (2 - ε - η) ≤ (δ + ε)(1 - ε - η) / (ε + η)`:
   - Every module clique `K_k^(a)` survives as a linearly stable fixed point (`SupportsStableFP`).
   - No cross-module subset `σ` spanning `≥ 2` modules admits a positive-stable fixed point.
3. `disjoint_union_optimal_delta_eq`: Exact matching identity for the optimal inhibition law
   `δ_opt(k, ε)` at `η = ε / (2k - 3)`.
-/

open Matrix BigOperators PerturbedCTLN

namespace ModularCTLN

/-! ### Lemma 2.1: Cross-Module Non-Edge Density Bound -/

/-- **Lemma 2.1 (Cross-Module Non-Edge Density):**
For any block-size tuple `d : Fin L → ℕ` with `d a ≤ k` (`k ≥ 2`) and at least two nonzero blocks,
letting `D = ∑ a, d a` and `Lne = D * D - ∑ a, (d a) * (d a)`, we have
`2 * D * (D - 1) ≤ (k + 1) * Lne`. -/
theorem cross_module_nonedge_lower_bound
    {L k : ℕ} (hk : 2 ≤ k) (d : Fin L → ℕ)
    (h_le : ∀ a, d a ≤ k)
    (h_multi : ∃ a b, a ≠ b ∧ 0 < d a ∧ 0 < d b) :
    let D := ∑ a : Fin L, d a
    let Lne := D * D - ∑ a : Fin L, (d a) * (d a)
    2 * D * (D - 1) ≤ (k + 1) * Lne := by
  dsimp only
  set D : ℕ := ∑ a : Fin L, d a
  set S2 : ℕ := ∑ a : Fin L, d a * d a
  obtain ⟨a0, b0, hab, ha0, hb0⟩ := h_multi
  -- Basic bounds: 2 ≤ D and S2 ≤ D * D.
  have hD_ge2 : 2 ≤ D := by
    have hsub : ({a0, b0} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset hsub (f := d)
    rw [Finset.sum_pair hab] at hsum_le
    omega
  have hda_le_D : ∀ a : Fin L, d a ≤ D := fun a =>
    Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hS2_le_D2 : S2 ≤ D * D := by
    calc
      S2 = ∑ a : Fin L, d a * d a := rfl
      _ ≤ ∑ a : Fin L, d a * D := Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left (d a) (hda_le_D a)
      _ = (∑ a : Fin L, d a) * D := (Finset.sum_mul Finset.univ d D).symm
      _ = D * D := rfl
  -- Case split on D ≤ k + 1 vs k + 2 ≤ D.
  by_cases hsmall : D ≤ k + 1
  · -- Case 1: D ≤ k + 1. Pick a_max maximizing d a; since s ≥ 2, 1 ≤ M ≤ D - 1.
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨a0, Finset.mem_univ a0⟩
    obtain ⟨amax, _, hmax_eq⟩ := Finset.exists_mem_eq_sup' hne d
    set M : ℕ := d amax
    have hM_ge1 : 1 ≤ M := by
      have h1 : d a0 ≤ Finset.univ.sup' hne d := Finset.le_sup' d (Finset.mem_univ a0)
      omega
    have hM_le_Dm1 : M ≤ D - 1 := by
      by_cases hama : amax = a0
      · have hsub : ({amax, b0} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset hsub (f := d)
        have hne_ab : amax ≠ b0 := by rwa [hama]
        rw [Finset.sum_pair hne_ab] at hsum_le
        omega
      · have hsub : ({amax, a0} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset hsub (f := d)
        rw [Finset.sum_pair hama] at hsum_le
        omega
    -- Split S2 = M² + ∑_{a ≠ amax} (d a)² ≤ M² + (D - M)².
    have hrest_sum : ∑ a ∈ Finset.univ.erase amax, d a = D - M := by
      have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ amax)
      omega
    have hrest_sq : ∑ a ∈ Finset.univ.erase amax, d a * d a ≤ (D - M) * (D - M) := by
      calc
        ∑ a ∈ Finset.univ.erase amax, d a * d a
            ≤ ∑ a ∈ Finset.univ.erase amax, d a * (D - M) := by
              refine Finset.sum_le_sum fun a ha => Nat.mul_le_mul_left (d a) ?_
              rw [← hrest_sum]
              exact Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) ha
        _ = (∑ a ∈ Finset.univ.erase amax, d a) * (D - M) :=
              (Finset.sum_mul _ d (D - M)).symm
        _ = (D - M) * (D - M) := by rw [hrest_sum]
    have hS2_le_quad : S2 ≤ M * M + (D - M) * (D - M) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun a => d a * d a) (Finset.mem_univ amax)
      change M * M + ∑ a ∈ Finset.univ.erase amax, d a * d a = S2 at hsplit
      omega
    -- Since 1 ≤ M ≤ D - 1, M² + (D - M)² ≤ (D - 1)² + 1 = D² - 2(D - 1), so Lne ≥ 2(D - 1).
    have hLne_ge : 2 * (D - 1) ≤ D * D - S2 := by
      have hquad : M * M + (D - M) * (D - M) + 2 * (D - 1) ≤ D * D := by
        zify [show M ≤ D by omega, show 1 ≤ D by omega]
        have hM1 : (1 : ℤ) ≤ M := by omega
        have hMD : (M : ℤ) ≤ (D : ℤ) - 1 := by omega
        nlinarith
      omega
    calc
      2 * D * (D - 1) = D * (2 * (D - 1)) := by ring
      _ ≤ (k + 1) * (2 * (D - 1)) := Nat.mul_le_mul_right _ hsmall
      _ ≤ (k + 1) * (D * D - S2) := Nat.mul_le_mul_left _ hLne_ge
  · -- Case 2: k + 2 ≤ D. Since d a ≤ k, S2 ≤ k * D, so Lne ≥ D * (D - k).
    have hD_ge : k + 2 ≤ D := by omega
    have hS2_le_kD : S2 ≤ k * D := by
      calc
        S2 = ∑ a : Fin L, d a * d a := rfl
        _ ≤ ∑ a : Fin L, k * d a :=
              Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right (d a) (h_le a)
        _ = k * ∑ a : Fin L, d a := (Finset.mul_sum Finset.univ d k).symm
        _ = k * D := rfl
    have hLne_ge : D * D - k * D ≤ D * D - S2 := Nat.sub_le_sub_left hS2_le_kD (D * D)
    have hstep : 2 * D * (D - 1) ≤ (k + 1) * (D * D - k * D) := by
      have hkD_le : k * D ≤ D * D := Nat.mul_le_mul_right D (by omega)
      zify [hkD_le, show 1 ≤ D by omega]
      have hfac : 0 ≤ ((k : ℤ) - 1) * ((D : ℤ) - (k : ℤ) - 2) :=
        mul_nonneg (by omega) (by omega)
      have hprod : 0 ≤ (D : ℤ) * (((k : ℤ) - 1) * ((D : ℤ) - (k : ℤ) - 2)) :=
        mul_nonneg (by omega) hfac
      linarith
    exact le_trans hstep (Nat.mul_le_mul_left (k + 1) hLne_ge)

private lemma cross_module_nonedge_eq_small
    {L k : ℕ} (hk : 2 ≤ k) (d : Fin L → ℕ)
    (h_multi : ∃ a b, a ≠ b ∧ 0 < d a ∧ 0 < d b)
    (hsmall : ∑ a : Fin L, d a ≤ k + 1)
    (h_eq : 2 * (∑ a : Fin L, d a) * ((∑ a : Fin L, d a) - 1) =
            (k + 1) * ((∑ a : Fin L, d a) * (∑ a : Fin L, d a) - ∑ a : Fin L, d a * d a)) :
    ∃ a b : Fin L, a ≠ b ∧ d a = k ∧ d b = 1 ∧ ∀ c, c ≠ a → c ≠ b → d c = 0 := by
  set D : ℕ := ∑ a : Fin L, d a
  set S2 : ℕ := ∑ a : Fin L, d a * d a
  obtain ⟨a0, b0, hab, ha0, hb0⟩ := h_multi
  have hD_ge2 : 2 ≤ D := by
    have hsub : ({a0, b0} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset hsub (f := d)
    rw [Finset.sum_pair hab] at hsum_le
    omega
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨a0, Finset.mem_univ a0⟩
  obtain ⟨amax, _, hmax_eq⟩ := Finset.exists_mem_eq_sup' hne d
  set M : ℕ := d amax
  have hM_ge1 : 1 ≤ M := by
    have h1 : d a0 ≤ Finset.univ.sup' hne d := Finset.le_sup' d (Finset.mem_univ a0)
    omega
  have hM_le_Dm1 : M ≤ D - 1 := by
    by_cases hama : amax = a0
    · have hsub : ({amax, b0} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset hsub (f := d)
      have hne_ab : amax ≠ b0 := by rwa [hama]
      rw [Finset.sum_pair hne_ab] at hsum_le
      omega
    · have hsub : ({amax, a0} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset hsub (f := d)
      rw [Finset.sum_pair hama] at hsum_le
      omega
  have hrest_sum : ∑ a ∈ Finset.univ.erase amax, d a = D - M := by
    have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ amax)
    omega
  have hrest_sq : ∑ a ∈ Finset.univ.erase amax, d a * d a ≤ (D - M) * (D - M) := by
    calc
      ∑ a ∈ Finset.univ.erase amax, d a * d a
          ≤ ∑ a ∈ Finset.univ.erase amax, d a * (D - M) := by
            refine Finset.sum_le_sum fun a ha => Nat.mul_le_mul_left (d a) ?_
            rw [← hrest_sum]
            exact Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) ha
      _ = (∑ a ∈ Finset.univ.erase amax, d a) * (D - M) :=
            (Finset.sum_mul _ d (D - M)).symm
      _ = (D - M) * (D - M) := by rw [hrest_sum]
  have hS2_le_quad : S2 ≤ M * M + (D - M) * (D - M) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun a => d a * d a) (Finset.mem_univ amax)
    change M * M + ∑ a ∈ Finset.univ.erase amax, d a * d a = S2 at hsplit
    omega
  have hquad : M * M + (D - M) * (D - M) + 2 * (D - 1) ≤ D * D := by
    zify [show M ≤ D by omega, show 1 ≤ D by omega]
    have hM1 : (1 : ℤ) ≤ M := by omega
    have hMD : (M : ℤ) ≤ (D : ℤ) - 1 := by omega
    nlinarith
  have hLne_ge : 2 * (D - 1) ≤ D * D - S2 := by omega
  have hstep1 : D * (2 * (D - 1)) ≤ (k + 1) * (2 * (D - 1)) :=
    Nat.mul_le_mul_right _ hsmall
  have hstep2 : (k + 1) * (2 * (D - 1)) ≤ (k + 1) * (D * D - S2) :=
    Nat.mul_le_mul_left _ hLne_ge
  have hchain_eq : D * (2 * (D - 1)) = (k + 1) * (D * D - S2) := by
    calc
      D * (2 * (D - 1)) = 2 * D * (D - 1) := by ring
      _ = (k + 1) * (D * D - S2) := h_eq
  have hD_eq : D = k + 1 := by
    have h1 : D * (2 * (D - 1)) = (k + 1) * (2 * (D - 1)) := le_antisymm hstep1 (hchain_eq ▸ hstep2)
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * (D - 1)) h1
  have hLne_eq : D * D - S2 = 2 * (D - 1) := by
    have h2 : (k + 1) * (2 * (D - 1)) = (k + 1) * (D * D - S2) :=
      le_antisymm hstep2 (hchain_eq ▸ hstep1)
    exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) h2).symm
  have hquad_eq : M * M + (D - M) * (D - M) + 2 * (D - 1) = D * D := by omega
  have hM_cases : M = 1 ∨ M = D - 1 := by
    have hz : ((M : ℤ) - 1) * ((D : ℤ) - 1 - M) = 0 := by
      zify [show M ≤ D by omega, show 1 ≤ D by omega] at hquad_eq
      linarith
    rcases mul_eq_zero.mp hz with h1 | h2 <;> omega
  have hM_eq_k : M = k := by
    rcases hM_cases with hM1 | hMD
    · have hS2_eq_D : S2 = D := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hc_le : d c ≤ M := by
          have hle := Finset.le_sup' d (Finset.mem_univ c)
          omega
        have hc1 : d c ≤ 1 := by omega
        interval_cases (d c) <;> simp
      have hD2 : D * D - D = 2 * (D - 1) := by
        have h := hLne_eq
        rw [hS2_eq_D] at h
        exact h
      have hD_ge3 : 3 ≤ D := by omega
      zify [show D ≤ D * D by nlinarith, show 1 ≤ D by omega] at hD2
      nlinarith
    · omega
  have hrest_one : ∑ c ∈ Finset.univ.erase amax, d c = 1 := by omega
  have hex_b : ∃ b ∈ Finset.univ.erase amax, d b ≠ 0 := by
    by_contra hall
    have hall' : ∀ b ∈ Finset.univ.erase amax, d b = 0 := fun b hb => by
      by_contra hne0; exact hall ⟨b, hb, hne0⟩
    have hzero : ∑ c ∈ Finset.univ.erase amax, d c = 0 := Finset.sum_eq_zero hall'
    omega
  obtain ⟨b, hb_mem, hb_ne0⟩ := hex_b
  have hba : amax ≠ b := (Finset.mem_erase.mp hb_mem).1.symm
  have hsplit_b := Finset.add_sum_erase (Finset.univ.erase amax) d hb_mem
  have hdb_eq1 : d b = 1 := by omega
  have hrest0 : ∑ c ∈ (Finset.univ.erase amax).erase b, d c = 0 := by omega
  refine ⟨amax, b, hba, hM_eq_k, hdb_eq1, fun c hca hcb => ?_⟩
  have hc_mem : c ∈ (Finset.univ.erase amax).erase b :=
    Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩
  exact (Finset.sum_eq_zero_iff.mp hrest0) c hc_mem

private lemma cross_module_nonedge_eq_large
    {L k : ℕ} (hk : 2 ≤ k) (d : Fin L → ℕ)
    (h_le : ∀ a, d a ≤ k)
    (h_multi : ∃ a b, a ≠ b ∧ 0 < d a ∧ 0 < d b)
    (hlarge : k + 2 ≤ ∑ a : Fin L, d a)
    (h_eq : 2 * (∑ a : Fin L, d a) * ((∑ a : Fin L, d a) - 1) =
            (k + 1) * ((∑ a : Fin L, d a) * (∑ a : Fin L, d a) - ∑ a : Fin L, d a * d a)) :
    k = 2 ∧ ∃ a b : Fin L, a ≠ b ∧ d a = 2 ∧ d b = 2 ∧ ∀ c, c ≠ a → c ≠ b → d c = 0 := by
  set D : ℕ := ∑ a : Fin L, d a
  set S2 : ℕ := ∑ a : Fin L, d a * d a
  obtain ⟨a0, b0, hab, ha0, hb0⟩ := h_multi
  have hS2_le_kD : S2 ≤ k * D := by
    calc
      S2 = ∑ a : Fin L, d a * d a := rfl
      _ ≤ ∑ a : Fin L, k * d a :=
            Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right (d a) (h_le a)
      _ = k * ∑ a : Fin L, d a := (Finset.mul_sum Finset.univ d k).symm
      _ = k * D := rfl
  have hkD_le : k * D ≤ D * D := Nat.mul_le_mul_right D (by omega)
  have hLne_ge : D * D - k * D ≤ D * D - S2 := Nat.sub_le_sub_left hS2_le_kD (D * D)
  have hstep1 : 2 * D * (D - 1) ≤ (k + 1) * (D * D - k * D) := by
    zify [hkD_le, show 1 ≤ D by omega]
    have hfac : 0 ≤ ((k : ℤ) - 1) * ((D : ℤ) - (k : ℤ) - 2) :=
      mul_nonneg (by omega) (by omega)
    have hprod : 0 ≤ (D : ℤ) * (((k : ℤ) - 1) * ((D : ℤ) - (k : ℤ) - 2)) :=
      mul_nonneg (by omega) hfac
    linarith
  have hstep2 : (k + 1) * (D * D - k * D) ≤ (k + 1) * (D * D - S2) :=
    Nat.mul_le_mul_left (k + 1) hLne_ge
  have h1_eq : 2 * D * (D - 1) = (k + 1) * (D * D - k * D) :=
    le_antisymm hstep1 (h_eq ▸ hstep2)
  have h2_eq : (k + 1) * (D * D - k * D) = (k + 1) * (D * D - S2) :=
    le_antisymm hstep2 (h_eq ▸ hstep1)
  have hD_eq : D = k + 2 := by
    have h1z : (2 * (D : ℤ) * ((D : ℤ) - 1)) = ((k : ℤ) + 1) * ((D : ℤ) * (D : ℤ) - (k : ℤ) * (D : ℤ)) := by
      zify [hkD_le, show 1 ≤ D by omega] at h1_eq
      exact_mod_cast h1_eq
    have hzero : (D : ℤ) * ((k : ℤ) - 1) * ((D : ℤ) - (k : ℤ) - 2) = 0 := by
      calc
        (D : ℤ) * ((k : ℤ) - 1) * ((D : ℤ) - (k : ℤ) - 2)
            = ((k : ℤ) + 1) * ((D : ℤ) * (D : ℤ) - (k : ℤ) * (D : ℤ)) -
                2 * (D : ℤ) * ((D : ℤ) - 1) := by ring
        _ = 0 := sub_eq_zero.mpr h1z.symm
    rcases mul_eq_zero.mp hzero with hDK | hDk2
    · rcases mul_eq_zero.mp hDK with hD0 | hk1 <;> omega
    · omega
  have hS2_eq : S2 = k * D := by
    have hsub_eq : D * D - k * D = D * D - S2 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) h2_eq
    omega
  have hzero_sum : ∑ a : Fin L, (k * d a - d a * d a) = 0 := by
    have hsum_add : ∑ a : Fin L, (k * d a - d a * d a) + S2 = k * D := by
      calc
        ∑ a : Fin L, (k * d a - d a * d a) + S2
            = ∑ a : Fin L, ((k * d a - d a * d a) + d a * d a) :=
              (Finset.sum_add_distrib).symm
        _ = ∑ a : Fin L, k * d a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              exact Nat.sub_add_cancel (Nat.mul_le_mul_right (d a) (h_le a))
        _ = k * D := (Finset.mul_sum Finset.univ d k).symm
    omega
  have h_each : ∀ a : Fin L, d a = 0 ∨ d a = k := by
    intro a
    have ha0 : k * d a - d a * d a = 0 :=
      (Finset.sum_eq_zero_iff.mp hzero_sum) a (Finset.mem_univ a)
    have hmul_le : d a * d a ≤ k * d a := Nat.mul_le_mul_right (d a) (h_le a)
    have heq : d a * d a = k * d a := by omega
    by_cases hda0 : d a = 0
    · left; exact hda0
    · right; exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hda0) heq
  set T : Finset (Fin L) := Finset.univ.filter (fun a => d a ≠ 0)
  have hD_T : D = T.card * k := by
    have hsum_T : D = ∑ a ∈ T, d a := by
      dsimp only [D, T]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h0 : d a = 0 <;> simp [h0]
    rw [hsum_T]
    have hconst : ∑ a ∈ T, d a = ∑ _a ∈ T, k := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne0 : d a ≠ 0 := (Finset.mem_filter.mp ha).2
      rcases h_each a with h0 | hk_eq
      · exact absurd h0 hne0
      · exact hk_eq
    rw [hconst, Finset.sum_const, smul_eq_mul]
  have hT_ge2 : 2 ≤ T.card := by
    have hsub : ({a0, b0} : Finset (Fin L)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | rfl <;> omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at hc
    exact hc
  have hk_eq2 : k = 2 := by nlinarith
  have hT_eq2 : T.card = 2 := by nlinarith
  obtain ⟨a, b, hab', hTab⟩ := Finset.card_eq_two.mp hT_eq2
  have hda_eq2 : d a = 2 := by
    have haT : a ∈ T := by rw [hTab]; simp
    have hne0 : d a ≠ 0 := (Finset.mem_filter.mp haT).2
    rcases h_each a with h0 | hk_eq
    · exact absurd h0 hne0
    · omega
  have hdb_eq2 : d b = 2 := by
    have hbT : b ∈ T := by rw [hTab]; simp
    have hne0 : d b ≠ 0 := (Finset.mem_filter.mp hbT).2
    rcases h_each b with h0 | hk_eq
    · exact absurd h0 hne0
    · omega
  refine ⟨hk_eq2, a, b, hab', hda_eq2, hdb_eq2, fun c hca hcb => ?_⟩
  by_contra hc_ne0
  have hcT : c ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_ne0⟩
  rw [hTab] at hcT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcT
  rcases hcT with rfl | rfl
  · exact hca rfl
  · exact hcb rfl

/-- **Lemma 2.1 (Exact Equality Classification):**
Under the hypotheses of `cross_module_nonedge_lower_bound` (`k ≥ 2`, `d a ≤ k`, at least two
nonzero blocks), equality `2 * D * (D - 1) = (k + 1) * Lne` holds if and only if either:
1. `D = k + 1` with exactly two nonzero blocks of sizes `(k, 1)`, or
2. `k = 2`, `D = 4` with exactly two nonzero blocks of sizes `(2, 2)`. -/
theorem cross_module_nonedge_eq_iff
    {L k : ℕ} (hk : 2 ≤ k) (d : Fin L → ℕ)
    (h_le : ∀ a, d a ≤ k)
    (h_multi : ∃ a b, a ≠ b ∧ 0 < d a ∧ 0 < d b) :
    let D := ∑ a : Fin L, d a
    let Lne := D * D - ∑ a : Fin L, (d a) * (d a)
    2 * D * (D - 1) = (k + 1) * Lne ↔
      (∃ a b : Fin L, a ≠ b ∧ d a = k ∧ d b = 1 ∧ ∀ c, c ≠ a → c ≠ b → d c = 0) ∨
      (k = 2 ∧ ∃ a b : Fin L, a ≠ b ∧ d a = 2 ∧ d b = 2 ∧ ∀ c, c ≠ a → c ≠ b → d c = 0) := by
  dsimp only
  constructor
  · intro h_eq
    by_cases hsmall : ∑ a : Fin L, d a ≤ k + 1
    · exact Or.inl (cross_module_nonedge_eq_small hk d h_multi hsmall h_eq)
    · exact Or.inr (cross_module_nonedge_eq_large hk d h_le h_multi (by omega) h_eq)
  · rintro (⟨a, b, hab, hda, hdb, hrest⟩ | ⟨hk2, a, b, hab, hda, hdb, hrest⟩)
    · have hD_eq : ∑ c : Fin L, d c = k + 1 := by
        have h1 : ∑ c : Fin L, d c = ∑ c ∈ ({a, b} : Finset (Fin L)), d c := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          exact hrest c hc.1 hc.2
        rw [h1, Finset.sum_pair hab, hda, hdb]
      have hS2_eq : ∑ c : Fin L, d c * d c = k * k + 1 := by
        have h1 : ∑ c : Fin L, d c * d c = ∑ c ∈ ({a, b} : Finset (Fin L)), d c * d c := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          rw [hrest c hc.1 hc.2]; simp
        rw [h1, Finset.sum_pair hab, hda, hdb]
      rw [hD_eq, hS2_eq]
      have hsub : (k + 1) * (k + 1) - (k * k + 1) = 2 * k := by
        zify [show k * k + 1 ≤ (k + 1) * (k + 1) by nlinarith]
        ring
      rw [hsub, Nat.add_sub_cancel]
      ring
    · subst hk2
      have hD_eq : ∑ c : Fin L, d c = 4 := by
        have h1 : ∑ c : Fin L, d c = ∑ c ∈ ({a, b} : Finset (Fin L)), d c := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          exact hrest c hc.1 hc.2
        rw [h1, Finset.sum_pair hab, hda, hdb]
      have hS2_eq : ∑ c : Fin L, d c * d c = 8 := by
        have h1 : ∑ c : Fin L, d c * d c = ∑ c ∈ ({a, b} : Finset (Fin L)), d c * d c := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          rw [hrest c hc.1 hc.2]; simp
        rw [h1, Finset.sum_pair hab, hda, hdb]
      rw [hD_eq, hS2_eq]

/-! ### Non-Edge Count Identity on Disjoint Unions -/

private lemma disjointUnion_submatrix_nonEdgeCount
    {n L D : ℕ} (modOf : Fin n → Fin L) (σ : Finset (Fin n)) (e : Fin D ≃ σ) :
    let Nσ : Matrix (Fin D) (Fin D) ℝ := fun u v => disjointUnionNonEdge modOf (e u).1 (e v).1
    let d : Fin L → ℕ := fun a => (σ.filter (fun i => modOf i = a)).card
    nonEdgeCount Nσ = ((D * D - ∑ a : Fin L, d a * d a : ℕ) : ℝ) ∧
    ∑ a : Fin L, d a = D := by
  dsimp only
  set Nσ : Matrix (Fin D) (Fin D) ℝ := fun u v => disjointUnionNonEdge modOf (e u).1 (e v).1
  set d : Fin L → ℕ := fun a => (σ.filter (fun i => modOf i = a)).card
  have hD_eq : D = σ.card := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    exact h1
  have hsum_d : ∑ a : Fin L, d a = D := by
    have hpart : ∑ a : Fin L, (σ.filter (fun i => modOf i = a)).card = σ.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨modOf i, hi, rfl⟩⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hia hib
        rw [Finset.mem_filter] at hia hib
        exact hab (hia.2.symm.trans hib.2)
    rw [hD_eq]
    exact hpart
  have hsame_card : ∀ a : Fin L,
      (Finset.univ.filter (fun v : Fin D => modOf (e v).1 = a)).card = d a := by
    intro a
    refine Finset.card_bij (fun v _ => (e v).1) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨(e v).2, hv.2⟩
    · intro v₁ _ v₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨e.symm ⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi.2⟩,
        by simp⟩
  have hrow_sum : ∀ u : Fin D,
      ∑ v : Fin D, Nσ u v = (D : ℝ) - (d (modOf (e u).1) : ℝ) := by
    intro u
    have hentry : ∀ v : Fin D,
        Nσ u v = if modOf (e v).1 = modOf (e u).1 then (0 : ℝ) else 1 := by
      intro v
      dsimp only [Nσ, disjointUnionNonEdge]
      by_cases huv : (e u).1 = (e v).1
      · simp [huv]
      · simp only [huv, ↓reduceIte]
        by_cases hm : modOf (e u).1 = modOf (e v).1
        · simp [hm]
        · have hm' : modOf (e v).1 ≠ modOf (e u).1 := fun h => hm h.symm
          simp [hm, hm']
    simp_rw [hentry]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcompl :
        (Finset.univ.filter (fun v : Fin D => ¬ modOf (e v).1 = modOf (e u).1)).card +
        (Finset.univ.filter (fun v : Fin D => modOf (e v).1 = modOf (e u).1)).card = D := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun v : Fin D => ¬ modOf (e v).1 = modOf (e u).1))
          (Finset.univ.filter (fun v : Fin D => modOf (e v).1 = modOf (e u).1)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
      have hunion :
          Finset.univ.filter (fun v : Fin D => ¬ modOf (e v).1 = modOf (e u).1) ∪
          Finset.univ.filter (fun v : Fin D => modOf (e v).1 = modOf (e u).1) = Finset.univ := by
        ext v; simp [or_comm, em]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rw [hsame_card] at hcompl
    have hd_le_D : d (modOf (e u).1) ≤ D := by omega
    have hcard_eq : (Finset.univ.filter (fun v : Fin D => ¬ modOf (e v).1 = modOf (e u).1)).card =
        D - d (modOf (e u).1) := by omega
    rw [hcard_eq, Nat.cast_sub hd_le_D]
  have hsq_sum : ∑ u : Fin D, (d (modOf (e u).1) : ℝ) = ∑ a : Fin L, ((d a * d a : ℕ) : ℝ) := by
    have hfiber :
        ∑ u : Fin D, (d (modOf (e u).1) : ℝ) =
        ∑ a : Fin L, ∑ _u ∈ Finset.univ.filter (fun u : Fin D => modOf (e u).1 = a), (d a : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin D => modOf (e u).1)
        (t := (Finset.univ : Finset (Fin L))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u hu => ?_
      rw [(Finset.mem_filter.mp hu).2]
    rw [hfiber]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, hsame_card a, nsmul_eq_mul]
    push_cast
    ring
  have hS2_le : ∑ a : Fin L, d a * d a ≤ D * D := by
    calc
      ∑ a : Fin L, d a * d a
          ≤ ∑ a : Fin L, d a * D := by
            refine Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left (d a) ?_
            rw [← hsum_d]
            exact Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      _ = (∑ a : Fin L, d a) * D := (Finset.sum_mul _ _ _).symm
      _ = D * D := by rw [hsum_d]
  refine ⟨?_, hsum_d⟩
  unfold nonEdgeCount
  simp_rw [hrow_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hsq_sum, Nat.cast_sub hS2_le]
  push_cast
  rfl

/-! ### Theorem 2.2 / Theorem 1: `L`-Independent Global Memory Robustness -/

/-- **Theorem 1 (Model 1: `L`-Independent Global Compositional Memory Robustness):**
For the modular disjoint union `G = ⊔_{a=1}^L K_k^(a)` (`k ≥ 2`, arbitrary `L ≥ 1`) with every
module of size `k`, under any valid perturbation `ΔW` of radius `0 ≤ η < ε / (2k - 3)` satisfying
the `L`-independent cross-module exclusion inequality
`((k + 1) / 4) * (2 - ε - η) ≤ (δ + ε)(1 - ε - η) / (ε + η)`:
1. Every module clique `K_k^(a)` (`a : Fin L`) survives as a linearly stable fixed point
   (`SupportsStableFP`).
2. No subset `σ` intersecting two or more distinct modules admits a positive-stable fixed point
   (in particular `¬ SupportsStableFP`). -/
theorem disjoint_union_global_robustness
    {n L k : ℕ} (hk : 2 ≤ k) (_hL : 1 ≤ L)
    (modOf : Fin n → Fin L)
    (h_sz : ∀ a : Fin L, (modVertices modOf a).card = k)
    (p : LegalParams) (η : ℝ) (hη0 : 0 ≤ η)
    (h_pos : η < p.ε / (2 * (k : ℝ) - 3))
    (h_cross : ((k : ℝ) + 1) / 4 * (2 - p.ε - η) ≤
               (p.δ + p.ε) * (1 - p.ε - η) / (p.ε + η))
    (ΔW : Matrix (Fin n) (Fin n) ℝ) (hΔ : ValidPerturb ΔW η) :
    (∀ a : Fin L, SupportsStableFP p (disjointUnionNonEdge modOf) ΔW (modVertices modOf a)) ∧
    (∀ σ : Finset (Fin n),
        (∃ a b : Fin L, a ≠ b ∧ (∃ i ∈ σ, modOf i = a) ∧ (∃ j ∈ σ, modOf j = b)) →
        ¬ SupportsStableFP p (disjointUnionNonEdge modOf) ΔW σ) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hη_lt_ε : η < p.ε := by
    have h2k3 : (1 : ℝ) ≤ 2 * (k : ℝ) - 3 := by linarith
    have hle : p.ε / (2 * (k : ℝ) - 3) ≤ p.ε :=
      div_le_self (le_of_lt p.hε_pos) h2k3
    exact lt_of_lt_of_le h_pos hle
  have hη_lt_1e : η < 1 - p.ε := by
    -- Since η < ε < 1, 2 - ε - η > 0, so LHS of h_cross > 0, forcing 1 - ε - η > 0.
    have h2e : 0 < 2 - p.ε - η := by linarith [p.hε_lt_one]
    have hlhs_pos : 0 < ((k : ℝ) + 1) / 4 * (2 - p.ε - η) := by nlinarith
    have hrhs_pos : 0 < (p.δ + p.ε) * (1 - p.ε - η) / (p.ε + η) := lt_of_lt_of_le hlhs_pos h_cross
    have hεh_pos : 0 < p.ε + η := by linarith [p.hε_pos]
    have hnum_pos : 0 < (p.δ + p.ε) * (1 - p.ε - η) := (div_pos_iff_of_pos_right hεh_pos).mp hrhs_pos
    have h1e_pos : 0 < 1 - p.ε - η := by nlinarith [p.hδ_add_ε_pos]
    linarith
  constructor
  · -- Part 1: Survival of every module clique K_k^(a).
    intro a
    let Va := modVertices modOf a
    have hcard : Fintype.card Va = k := by
      rw [Fintype.card_coe]; exact h_sz a
    let e : Fin k ≃ Va := (Fintype.equivFinOfCardEq hcard).symm
    apply supportsStableFP_of_equiv p (disjointUnionNonEdge modOf) ΔW Va e
    dsimp only
    let N' : Matrix (Fin k) (Fin k) ℝ := fun u v => disjointUnionNonEdge modOf (e u).1 (e v).1
    let ΔW' : Matrix (Fin k) (Fin k) ℝ := fun u v => ΔW (e u).1 (e v).1
    have hN'_zero : N' = 0 := by
      ext u v
      have hu : modOf (e u).1 = a := (mem_modVertices modOf a _).mp (e u).2
      have hv : modOf (e v).1 = a := (mem_modVertices modOf a _).mp (e v).2
      dsimp only [N', disjointUnionNonEdge]
      by_cases huv : (e u).1 = (e v).1
      · simp [huv]
      · simp [huv, hu, hv]
    have hΔ' : ValidPerturb ΔW' η := by
      refine ⟨fun u => hΔ.1 (e u).1, fun u v huv => ?_⟩
      apply hΔ.2 (e u).1 (e v).1
      intro heq
      exact huv (e.injective (Subtype.ext heq))
    have hη_hurw : η < p.ε / ((k : ℝ) - 1) :=
      lt_of_lt_of_le h_pos (etaPos_le_etaHurw hk p)
    have hhurw := clique_hurwitz_bound hk p ΔW' η hΔ' hη0 hη_hurw
    have hPos : PosStable (perturbedA p N' ΔW') := by rw [hN'_zero]; exact hhurw.1
    have hUnit : IsUnit (perturbedA p 0 ΔW').det := hhurw.2
    let x : Fin k → ℝ := (perturbedA p 0 ΔW')⁻¹.mulVec (fun _ => 1)
    have hx_eq0 : (perturbedA p 0 ΔW').mulVec x = fun _ => 1 := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mulVec]
    have hx_pos : ∀ u, 0 < x u :=
      clique_positivity_bound hk p ΔW' η x hΔ' hη0 h_pos hx_eq0
    have hx_eq : (perturbedA p N' ΔW').mulVec x = fun _ => 1 := by
      rw [hN'_zero]; exact hx_eq0
    -- Off-neuron suppression for any i ∉ Va (all k vertices in Va are non-neighbors of i).
    have hoff : ∀ i : Fin n, i ∉ Va →
        1 + ∑ u : Fin k,
          ((-1 + p.ε - (p.δ + p.ε) * disjointUnionNonEdge modOf i (e u).1) + ΔW i (e u).1) * x u < 0 := by
      intro i hi
      have hmod_ne : modOf i ≠ a := by
        intro hm; exact hi ((mem_modVertices modOf a i).mpr hm)
      have hne_i : ∀ u : Fin k, i ≠ (e u).1 := by
        intro u heq; subst heq; exact hi (e u).2
      have hN_one : ∀ u : Fin k, disjointUnionNonEdge modOf i (e u).1 = 1 := by
        intro u
        have hu : modOf (e u).1 = a := (mem_modVertices modOf a _).mp (e u).2
        unfold disjointUnionNonEdge
        simp [hne_i u, hu, hmod_ne]
      have hΔ_off : ∀ u : Fin k, |ΔW i (e u).1| ≤ η := fun u => hΔ.2 i (e u).1 (hne_i u)
      have hhier := (clique_two_phase_hierarchy p).2.2 k hk
      have hη_off_val : η < ((k : ℝ) * p.δ + ((k : ℝ) - 1) * p.ε) / (2 * (k : ℝ) - 1) := by
        unfold etaPos etaOff at hhier
        rw [if_pos rfl] at hhier
        exact lt_trans h_pos hhier
      have hneg := clique_off_neuron_negativity hk p ΔW' (fun u => ΔW i (e u).1) η x
        (Finset.univ : Finset (Fin k))
        (by rw [Finset.card_univ, Fintype.card_fin]; omega)
        hΔ' hΔ_off hη0 h_pos hx_pos hx_eq0
        (by
          rw [if_pos (by rw [Finset.card_univ, Fintype.card_fin])]
          exact hη_off_val)
      have hsum_congr :
          ∑ u : Fin k, ((-1 + p.ε - (p.δ + p.ε) * disjointUnionNonEdge modOf i (e u).1) + ΔW i (e u).1) * x u =
          ∑ u : Fin k, ((if u ∈ (Finset.univ : Finset (Fin k)) then -1 - p.δ else -1 + p.ε) + ΔW i (e u).1) * x u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hN_one u]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      rw [hsum_congr]
      exact hneg
    exact ⟨x, hx_pos, hx_eq, hoff, hPos⟩
  · -- Part 2: Exclusion of all cross-module supports σ (s ≥ 2).
    intro σ ⟨a, b, hab, ⟨i, hiσ, hia⟩, ⟨j, hjσ, hjb⟩⟩ hFP
    dsimp only [SupportsStableFP] at hFP
    set D := σ.card
    set e : Fin D ≃ σ := (Fintype.equivFinOfCardEq (Fintype.card_coe σ)).symm
    set Nσ : Matrix (Fin D) (Fin D) ℝ := fun u v => disjointUnionNonEdge modOf (e u).1 (e v).1
    set ΔWσ : Matrix (Fin D) (Fin D) ℝ := fun u v => ΔW (e u).1 (e v).1
    obtain ⟨_, _, _, _, hPos⟩ := hFP
    have hij : i ≠ j := by intro heq; subst heq; exact hab (hia.symm.trans hjb)
    have hD_ge2 : 2 ≤ D := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ σ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hij] at hcard
      exact hcard
    have hNσ : IsNonEdgeMatrix Nσ :=
      ⟨fun u => (disjointUnionNonEdge_isNonEdgeMatrix modOf).1 (e u).1,
       fun u v => (disjointUnionNonEdge_isNonEdgeMatrix modOf).2 (e u).1 (e v).1⟩
    have hΔσ : ValidPerturb ΔWσ η :=
      ⟨fun u => hΔ.1 (e u).1,
       fun u v huv => hΔ.2 (e u).1 (e v).1 fun heq => huv (e.injective (Subtype.ext heq))⟩
    -- Apply Paper 4's perturbed c₂ inequality on Nσ.
    have hc2 := c2_nonEdgeCount_bound hD_ge2 p Nσ ΔWσ η hNσ hΔσ hη0 hη_lt_1e hPos
    -- Relate nonEdgeCount Nσ to Lemma 2.1.
    let d : Fin L → ℕ := fun c => (σ.filter (fun z => modOf z = c)).card
    have hcount := disjointUnion_submatrix_nonEdgeCount modOf σ e
    have hLne_eq : nonEdgeCount Nσ = ((D * D - ∑ c : Fin L, d c * d c : ℕ) : ℝ) := hcount.1
    have hsum_d : ∑ c : Fin L, d c = D := hcount.2
    have h_le : ∀ c : Fin L, d c ≤ k := by
      intro c
      have hsub : σ.filter (fun z => modOf z = c) ⊆ modVertices modOf c := by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact (mem_modVertices modOf c z).mpr hz.2
      calc
        d c ≤ (modVertices modOf c).card := Finset.card_le_card hsub
        _ = k := h_sz c
    have h_multi : ∃ c₁ c₂ : Fin L, c₁ ≠ c₂ ∧ 0 < d c₁ ∧ 0 < d c₂ := by
      refine ⟨a, b, hab, ?_, ?_⟩
      · exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiσ, hia⟩⟩
      · exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjσ, hjb⟩⟩
    have hcomb_nat := cross_module_nonedge_lower_bound hk d h_le h_multi
    dsimp only at hcomb_nat
    rw [hsum_d] at hcomb_nat
    have hcomb_R : 2 * (D : ℝ) * ((D : ℝ) - 1) ≤ ((k : ℝ) + 1) * nonEdgeCount Nσ := by
      rw [hLne_eq]
      have hcast : ((2 * D * (D - 1) : ℕ) : ℝ) ≤ (((k + 1) * (D * D - ∑ c : Fin L, d c * d c) : ℕ) : ℝ) := by
        exact_mod_cast hcomb_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ D),
        Nat.cast_add, Nat.cast_one] at hcast
      norm_num at hcast
      linarith
    -- Substitute L_ne ≥ 2 D (D - 1) / (k + 1) into hc2 to contradict h_cross.
    have hεh_pos : 0 < p.ε + η := by linarith [p.hε_pos]
    have hD_pos : (0 : ℝ) < (D : ℝ) * ((D : ℝ) - 1) := by
      have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD_ge2
      nlinarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hLne_lb : 2 * (D : ℝ) * ((D : ℝ) - 1) / ((k : ℝ) + 1) ≤ nonEdgeCount Nσ :=
      (div_le_iff₀ hk1_pos).mpr (by linarith)
    have hcoef_nn : 0 ≤ ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * (p.δ + p.ε) :=
      mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (le_of_lt p.hδ_add_ε_pos)
    unfold epsHat at hc2
    have hstrict :
        ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * (2 * (D : ℝ) * ((D : ℝ) - 1) / ((k : ℝ) + 1))) <
        ((D : ℝ) * ((D : ℝ) - 1) / 2) * ((2 - (p.ε + η)) / (p.ε + η)) := by
      have hmul := mul_le_mul_of_nonneg_left hLne_lb hcoef_nn
      linarith
    have hfactor : 0 < 2 * (D : ℝ) * ((D : ℝ) - 1) / (((k : ℝ) + 1) * (p.ε + η)) :=
      div_pos (by linarith) (mul_pos hk1_pos hεh_pos)
    have hlhs :
        ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * (2 * (D : ℝ) * ((D : ℝ) - 1) / ((k : ℝ) + 1))) =
        (2 * (D : ℝ) * ((D : ℝ) - 1) / (((k : ℝ) + 1) * (p.ε + η))) *
          ((p.δ + p.ε) * (1 - p.ε - η) / (p.ε + η)) := by
      field_simp [ne_of_gt hεh_pos, ne_of_gt hk1_pos]
      ring
    have hrhs :
        ((D : ℝ) * ((D : ℝ) - 1) / 2) * ((2 - (p.ε + η)) / (p.ε + η)) =
        (2 * (D : ℝ) * ((D : ℝ) - 1) / (((k : ℝ) + 1) * (p.ε + η))) *
          (((k : ℝ) + 1) / 4 * (2 - p.ε - η)) := by
      field_simp [ne_of_gt hεh_pos, ne_of_gt hk1_pos]
      ring
    rw [hlhs, hrhs] at hstrict
    have hlt := lt_of_mul_lt_mul_left hstrict (le_of_lt hfactor)
    linarith

/-! ### Optimal Inhibition Law `δ_opt(k, ε)` -/

/-- Closed-form optimal inhibition parameter `δ_opt(k, ε)` matching `η_cross = ε / (2k - 3)`. -/
noncomputable def deltaOptDisjoint (k : ℕ) (ε : ℝ) : ℝ :=
  let ηp := ε / (2 * (k : ℝ) - 3)
  ((k : ℝ) + 1) / 4 * ((2 - ε - ηp) * (ε + ηp) / (1 - ε - ηp)) - ε

/-- Exact matching identity: at `δ = δ_opt(k, ε)` and `η = ε / (2k - 3) < 1 - ε`, the cross-module
boundary equation holds with exact equality. -/
theorem disjoint_union_optimal_delta_eq {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (h_comp : ε / (2 * (k : ℝ) - 3) < 1 - ε) :
    let ηp := ε / (2 * (k : ℝ) - 3)
    let δ := deltaOptDisjoint k ε
    (δ + ε) * (1 - ε - ηp) / (ε + ηp) = ((k : ℝ) + 1) / 4 * (2 - ε - ηp) := by
  dsimp only [deltaOptDisjoint]
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k3 : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
  have hηp_pos : 0 < ε / (2 * (k : ℝ) - 3) := div_pos hε0 h2k3
  have h1e_pos : 0 < 1 - ε - ε / (2 * (k : ℝ) - 3) := by linarith
  have hεh_pos : 0 < ε + ε / (2 * (k : ℝ) - 3) := by linarith
  set ηp : ℝ := ε / (2 * (k : ℝ) - 3)
  have h1e_ne : 1 - ε - ηp ≠ 0 := ne_of_gt h1e_pos
  have hεh_ne : ε + ηp ≠ 0 := ne_of_gt hεh_pos
  field_simp [h1e_ne, hεh_ne]
  ring

end ModularCTLN
