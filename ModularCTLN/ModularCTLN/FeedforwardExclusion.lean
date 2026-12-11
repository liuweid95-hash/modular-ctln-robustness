import ModularCTLN.ModularBasic

/-!
# Model 3: Perturbed Feedforward Exclusion & Exact Symbolic Farkas Certificate (Paper 5, Theorem 3)

This module formalizes Section 3 (Theorem 3) of Paper 5:

1. `two_block_feedforward_excl` (**Theorem 3.1**): Pure elementary 4-line exclusion of any
   2-block feedforward support `σ = σ₁ ⊔ σ₂` where `σ₂` is a clique receiving all edges from `σ₁`
   and sending zero back-edges to `σ₁`, under `0 ≤ η < ε / (2 |σ₁| - 1)` (and `η < δ`).
2. `IsThreeBlockChainWithOff` and `three_block_chain_farkas_excl` (**Theorem 3.2**): Exact 2-term
   symbolic Farkas certificate
   `0 ≤ (δ + ε - 2η)(U₂ - L₁) + 2η(U_off - L₁) = (δ + ε)(3η - ε) S₁ + (-δ² - δε + 3ηδ + ηε + 2η²) S₂`
   (with exact cancellation of `S₃`) excluding every 3-block feedforward chain `(1, d₂, d₃)` with
   an inactive successor off-neuron `v` for ALL legal `(ε, δ)` and `0 ≤ η < ε / 3`.
-/

open Matrix BigOperators PerturbedCTLN

namespace ModularCTLN

/-! ### Theorem 3.1: 2-Block Perturbed Feedforward Exclusion -/

/-- **Theorem 3.1 (2-Block Perturbed Feedforward Exclusion — Matrix Form):**
If `σ = σ₁ ⊔ σ₂` with `σ₁, σ₂` nonempty, `σ₂` a clique (`N i j = 0` for `i, j ∈ σ₂`), all
forward edges `σ₁ → σ₂` present (`N i j = 0` for `i ∈ σ₂, j ∈ σ₁`), and zero back-edges
`σ₂ → σ₁` (`N i j = 1` for `i ∈ σ₁, j ∈ σ₂`), then under `0 ≤ η < ε / (2 |σ₁| - 1)` and `η < δ`,
`σ₁ ∪ σ₂` admits no strictly positive fixed point (`¬ HasPosFixedPointOn`). -/
theorem two_block_feedforward_excl_matrix
    {n : ℕ} (p : LegalParams) (η : ℝ) (hη0 : 0 ≤ η)
    (N : Matrix (Fin n) (Fin n) ℝ) (hN : IsNonEdgeMatrix N)
    (σ₁ σ₂ : Finset (Fin n))
    (h_disj : Disjoint σ₁ σ₂) (h₁ : σ₁.Nonempty) (h₂ : σ₂.Nonempty)
    (h_clq₂ : ∀ i ∈ σ₂, ∀ j ∈ σ₂, i ≠ j → N i j = 0)
    (h_fwd : ∀ i ∈ σ₂, ∀ j ∈ σ₁, N i j = 0)
    (h_noback : ∀ i ∈ σ₁, ∀ j ∈ σ₂, N i j = 1)
    (hη_eps : η < p.ε / (2 * (σ₁.card : ℝ) - 1))
    (hη_del : η < p.δ)
    (ΔW : Matrix (Fin n) (Fin n) ℝ) (hΔ : ValidPerturb ΔW η) :
    ¬ HasPosFixedPointOn p N ΔW (σ₁ ∪ σ₂) := by
  rintro ⟨x, hx_pos, hx_eq⟩
  let d₁ : ℝ := (σ₁.card : ℝ)
  let d₂ : ℝ := (σ₂.card : ℝ)
  have hd₁_ge1 : (1 : ℝ) ≤ d₁ := by
    dsimp only [d₁]
    have : 1 ≤ σ₁.card := Finset.card_pos.mpr h₁
    exact_mod_cast this
  have hd₂_ge1 : (1 : ℝ) ≤ d₂ := by
    dsimp only [d₂]
    have : 1 ≤ σ₂.card := Finset.card_pos.mpr h₂
    exact_mod_cast this
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have h2d1_pos : 0 < 2 * d₁ - 1 := by linarith
  have hη_mul : (2 * d₁ - 1) * η < p.ε := by
    have h' : η < p.ε / (2 * d₁ - 1) := hη_eps
    rwa [lt_div_iff₀ h2d1_pos, mul_comm] at h'
  have hη_lt_ε : η < p.ε := by nlinarith
  let S₁ : ℝ := ∑ j ∈ σ₁, x j
  let S₂ : ℝ := ∑ j ∈ σ₂, x j
  let S : ℝ := S₁ + S₂
  have hS₁_pos : 0 < S₁ :=
    Finset.sum_pos (fun j hj => hx_pos j (Finset.mem_union_left σ₂ hj)) h₁
  have hS₂_pos : 0 < S₂ :=
    Finset.sum_pos (fun j hj => hx_pos j (Finset.mem_union_right σ₁ hj)) h₂
  have hS_union : ∑ j ∈ σ₁ ∪ σ₂, x j = S := Finset.sum_union h_disj
  -- Upper bound on every row i ∈ σ₂:
  -- 1 ≤ S - (ε - η) * (S - x i).
  have hrow₂ : ∀ i ∈ σ₂, 1 ≤ S - (p.ε - η) * (S - x i) := by
    intro i hi
    have hiU : i ∈ σ₁ ∪ σ₂ := Finset.mem_union_right σ₁ hi
    have hrow := hx_eq i hiU
    have hsum_erase : ∑ j ∈ (σ₁ ∪ σ₂).erase i, x j = S - x i := by
      have hsp := Finset.add_sum_erase (σ₁ ∪ σ₂) x hiU
      linarith
    have hle : ∑ j ∈ (σ₁ ∪ σ₂).erase i, perturbedA p N ΔW i j * x j ≤
        ∑ j ∈ (σ₁ ∪ σ₂).erase i, (1 - p.ε + η) * x j := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_erase] at hj
      have hij : i ≠ j := hj.1.symm
      have hNij : N i j = 0 := by
        rcases Finset.mem_union.mp hj.2 with hj1 | hj2
        · exact h_fwd i hi j hj1
        · exact h_clq₂ i hi j hj2 hij
      rw [perturbedA_off p N ΔW hij, hNij, mul_zero, add_zero]
      have hlo : -η ≤ ΔW i j := (abs_le.mp (hΔ.2 i j hij)).1
      have hxj : 0 < x j := hx_pos j hj.2
      nlinarith
    rw [← Finset.mul_sum, hsum_erase] at hle
    linarith
  -- Sum over σ₂: d₂ ≤ d₂ * S - (ε - η) * (d₂ * S₁ + (d₂ - 1) * S₂).
  have havg₂ : d₂ ≤ d₂ * S - (p.ε - η) * (d₂ * S₁ + (d₂ - 1) * S₂) := by
    have hsum := Finset.sum_le_sum hrow₂
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at hsum
    have hS₂_eq : ∑ i ∈ σ₂, x i = S₂ := rfl
    change d₂ ≤ d₂ * S - (p.ε - η) * (d₂ * S - ∑ i ∈ σ₂, x i) at hsum
    rw [hS₂_eq] at hsum
    dsimp only [S] at hsum ⊢
    linarith
  -- Lower bound on every row i ∈ σ₁:
  -- S - (ε + η) * (S₁ - x i) + (δ - η) * S₂ ≤ 1.
  have hrow₁ : ∀ i ∈ σ₁, S - (p.ε + η) * (S₁ - x i) + (p.δ - η) * S₂ ≤ 1 := by
    intro i hi
    have hiU : i ∈ σ₁ ∪ σ₂ := Finset.mem_union_left σ₂ hi
    have hi_not_2 : i ∉ σ₂ := Finset.disjoint_left.mp h_disj hi
    have hrow := hx_eq i hiU
    have herase_eq : (σ₁ ∪ σ₂).erase i = σ₁.erase i ∪ σ₂ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, h1 | h2⟩
        · exact Or.inl ⟨hne, h1⟩
        · exact Or.inr h2
      · rintro (⟨hne, h1⟩ | h2)
        · exact ⟨hne, Or.inl h1⟩
        · refine ⟨?_, Or.inr h2⟩
          intro heq; subst heq; exact hi_not_2 h2
    have hdisj_er : Disjoint (σ₁.erase i) σ₂ :=
      Disjoint.mono_left (Finset.erase_subset i σ₁) h_disj
    rw [herase_eq, Finset.sum_union hdisj_er] at hrow
    have hpart1 : (1 - p.ε - η) * (S₁ - x i) ≤
        ∑ j ∈ σ₁.erase i, perturbedA p N ΔW i j * x j := by
      have hsum_er1 : ∑ j ∈ σ₁.erase i, x j = S₁ - x i := by
        have hsp := Finset.add_sum_erase σ₁ x hi
        linarith
      rw [← hsum_er1, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_erase] at hj
      have hij : i ≠ j := hj.1.symm
      rw [perturbedA_off p N ΔW hij]
      have hNnn : 0 ≤ N i j := by rcases hN.2 i j with h0 | h1 <;> linarith
      have hNmul : 0 ≤ (p.δ + p.ε) * N i j := mul_nonneg (le_of_lt p.hδ_add_ε_pos) hNnn
      have hhi : ΔW i j ≤ η := (abs_le.mp (hΔ.2 i j hij)).2
      have hxj : 0 < x j := hx_pos j (Finset.mem_union_left σ₂ hj.2)
      nlinarith
    have hpart2 : (1 + p.δ - η) * S₂ ≤
        ∑ j ∈ σ₂, perturbedA p N ΔW i j * x j := by
      dsimp only [S₂]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hij : i ≠ j := by intro heq; subst heq; exact hi_not_2 hj
      rw [perturbedA_off p N ΔW hij, h_noback i hi j hj, mul_one]
      have hhi : ΔW i j ≤ η := (abs_le.mp (hΔ.2 i j hij)).2
      have hxj : 0 < x j := hx_pos j (Finset.mem_union_right σ₁ hj)
      nlinarith
    dsimp only [S]
    linarith
  -- Sum over σ₁: d₁ * S - (ε + η) * (d₁ - 1) * S₁ + (δ - η) * d₁ * S₂ ≤ d₁.
  have havg₁ : d₁ * S - (p.ε + η) * (d₁ - 1) * S₁ + (p.δ - η) * d₁ * S₂ ≤ d₁ := by
    have hsum := Finset.sum_le_sum hrow₁
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum] at hsum
    have hS₁_eq : ∑ i ∈ σ₁, x i = S₁ := rfl
    change d₁ * S - (p.ε + η) * (d₁ * S₁ - ∑ i ∈ σ₁, x i) + d₁ * ((p.δ - η) * S₂) ≤ d₁ at hsum
    rw [hS₁_eq] at hsum
    linarith
  -- Cross-multiply havg₁ by d₂ > 0 and havg₂ by d₁ > 0 and subtract:
  have hcross1 : d₂ * (d₁ * S - (p.ε + η) * (d₁ - 1) * S₁ + (p.δ - η) * d₁ * S₂) ≤ d₂ * d₁ :=
    mul_le_mul_of_nonneg_left havg₁ (le_of_lt hd₂_pos)
  have hcross2 : d₁ * d₂ ≤ d₁ * (d₂ * S - (p.ε - η) * (d₂ * S₁ + (d₂ - 1) * S₂)) :=
    mul_le_mul_of_nonneg_left havg₂ (le_of_lt hd₁_pos)
  have hcomb :
      0 ≤ d₂ * ((2 * d₁ - 1) * η - p.ε) * S₁ -
        d₁ * (d₂ * (p.δ - η) + (d₂ - 1) * (p.ε - η)) * S₂ := by
    linarith
  have hterm1_neg : d₂ * ((2 * d₁ - 1) * η - p.ε) * S₁ < 0 := by
    have h1 : (2 * d₁ - 1) * η - p.ε < 0 := by linarith
    have h12 : d₂ * ((2 * d₁ - 1) * η - p.ε) < 0 := mul_neg_of_pos_of_neg hd₂_pos h1
    exact mul_neg_of_neg_of_pos h12 hS₁_pos
  have hterm2_pos : 0 < d₁ * (d₂ * (p.δ - η) + (d₂ - 1) * (p.ε - η)) * S₂ := by
    have h1 : 0 < d₂ * (p.δ - η) := mul_pos hd₂_pos (by linarith)
    have h2 : 0 ≤ (d₂ - 1) * (p.ε - η) := mul_nonneg (by linarith) (by linarith)
    have h12 : 0 < d₁ * (d₂ * (p.δ - η) + (d₂ - 1) * (p.ε - η)) := mul_pos hd₁_pos (by linarith)
    exact mul_pos h12 hS₂_pos
  linarith

/-- **Theorem 3.1 (Graph-Predicate Wrapper matching Spec Section 3):**
Graph-predicate formulation of `two_block_feedforward_excl_matrix`. -/
theorem two_block_feedforward_excl
    {n : ℕ} (p : LegalParams) (η : ℝ) (hη0 : 0 ≤ η)
    (G : Fin n → Fin n → Prop) (σ₁ σ₂ : Finset (Fin n))
    (h_disj : Disjoint σ₁ σ₂) (h₁ : σ₁.Nonempty) (h₂ : σ₂.Nonempty)
    (h_clq₂ : ∀ i ∈ σ₂, ∀ j ∈ σ₂, i ≠ j → G i j)
    (h_fwd : ∀ i ∈ σ₂, ∀ j ∈ σ₁, G i j)
    (h_noback : ∀ i ∈ σ₁, ∀ j ∈ σ₂, ¬ G i j)
    (hη_eps : η < p.ε / (2 * (σ₁.card : ℝ) - 1))
    (hη_del : η < p.δ)
    (ΔW : Matrix (Fin n) (Fin n) ℝ) (hΔ : ValidPerturb ΔW η) :
    ¬ HasPosFixedPointOn p (graphNonEdge G) ΔW (σ₁ ∪ σ₂) := by
  refine two_block_feedforward_excl_matrix p η hη0 (graphNonEdge G)
    (graphNonEdge_isNonEdgeMatrix G) σ₁ σ₂ h_disj h₁ h₂ ?_ ?_ ?_ hη_eps hη_del ΔW hΔ
  · intro i hi j hj hij; exact graphNonEdge_eq_zero_of_adj (h_clq₂ i hi j hj hij)
  · intro i hi j hj; exact graphNonEdge_eq_zero_of_adj (h_fwd i hi j hj)
  · intro i hi j hj
    have hij : i ≠ j := by
      intro heq; subst heq; exact Finset.disjoint_left.mp h_disj hi hj
    exact graphNonEdge_eq_one_of_not_adj hij (h_noback i hi j hj)

/-! ### Theorem 3.2: Exact 2-Term Symbolic Farkas Certificate for 3-Block Chains -/

/-- Structural predicate for a 3-block feedforward chain `σ₁ → σ₂ → σ₃ → {v}` with an external
off-neuron `v`:
- `σ₂` is a clique, receives all edges from `σ₁`, and receives zero edges from `σ₃`;
- `σ₁` receives zero edges from `σ₂ ∪ σ₃`;
- `v` receives all edges from `σ₃` and zero edges from `σ₁ ∪ σ₂`. -/
structure IsThreeBlockChainWithOff {n : ℕ} (G : Fin n → Fin n → Prop)
    (σ₁ σ₂ σ₃ : Finset (Fin n)) (v : Fin n) : Prop where
  clq₂ : ∀ i ∈ σ₂, ∀ j ∈ σ₂, i ≠ j → G i j
  fwd₁₂ : ∀ i ∈ σ₂, ∀ j ∈ σ₁, G i j
  noback₂₁ : ∀ i ∈ σ₁, ∀ j ∈ σ₂, ¬ G i j
  noback₃₁ : ∀ i ∈ σ₁, ∀ j ∈ σ₃, ¬ G i j
  noback₃₂ : ∀ i ∈ σ₂, ∀ j ∈ σ₃, ¬ G i j
  off_from₃ : ∀ j ∈ σ₃, G v j
  off_no₁ : ∀ j ∈ σ₁, ¬ G v j
  off_no₂ : ∀ j ∈ σ₂, ¬ G v j

/-- **Theorem 3.2 (Exact 2-Term Symbolic Farkas Certificate — Matrix Form):**
For any 3-block feedforward chain `(σ₁, σ₂, σ₃)` with `|σ₁| = 1`, `σ₂, σ₃` nonempty, and an
inactive off-neuron `v ∉ σ₁ ∪ σ₂ ∪ σ₃`, for ALL legal `(ε, δ)` and ALL `0 ≤ η < ε / 3`,
`σ₁ ∪ σ₂ ∪ σ₃` admits no invasion-free positive fixed point (`¬ HasInvasionFreePosFP`, hence
`¬ SupportsStableFP`). -/
theorem three_block_chain_farkas_excl_matrix
    {n : ℕ} (p : LegalParams) (η : ℝ) (hη0 : 0 ≤ η) (hη : η < p.ε / 3)
    (N : Matrix (Fin n) (Fin n) ℝ)
    (σ₁ σ₂ σ₃ : Finset (Fin n)) (v : Fin n)
    (h1_card : σ₁.card = 1) (h2_pos : σ₂.Nonempty) (h3_pos : σ₃.Nonempty)
    (h_disj12 : Disjoint σ₁ σ₂) (h_disj13 : Disjoint σ₁ σ₃) (h_disj23 : Disjoint σ₂ σ₃)
    (hv_out : v ∉ σ₁ ∧ v ∉ σ₂ ∧ v ∉ σ₃)
    (h_clq₂ : ∀ i ∈ σ₂, ∀ j ∈ σ₂, i ≠ j → N i j = 0)
    (h_fwd₁₂ : ∀ i ∈ σ₂, ∀ j ∈ σ₁, N i j = 0)
    (h_noback₂₁ : ∀ i ∈ σ₁, ∀ j ∈ σ₂, N i j = 1)
    (h_noback₃₁ : ∀ i ∈ σ₁, ∀ j ∈ σ₃, N i j = 1)
    (h_noback₃₂ : ∀ i ∈ σ₂, ∀ j ∈ σ₃, N i j = 1)
    (h_off₃ : ∀ j ∈ σ₃, N v j = 0)
    (h_off₁ : ∀ j ∈ σ₁, N v j = 1)
    (h_off₂ : ∀ j ∈ σ₂, N v j = 1)
    (ΔW : Matrix (Fin n) (Fin n) ℝ) (hΔ : ValidPerturb ΔW η) :
    ¬ HasInvasionFreePosFP p N ΔW (σ₁ ∪ σ₂ ∪ σ₃) := by
  rintro ⟨x, hx_pos, hx_eq, hoff⟩
  set σ : Finset (Fin n) := σ₁ ∪ σ₂ ∪ σ₃
  have h_disj12_3 : Disjoint (σ₁ ∪ σ₂) σ₃ := Finset.disjoint_union_left.mpr ⟨h_disj13, h_disj23⟩
  have h1_sub : σ₁ ⊆ σ := fun j hj => Finset.mem_union_left σ₃ (Finset.mem_union_left σ₂ hj)
  have h2_sub : σ₂ ⊆ σ := fun j hj => Finset.mem_union_left σ₃ (Finset.mem_union_right σ₁ hj)
  have h3_sub : σ₃ ⊆ σ := fun j hj => Finset.mem_union_right (σ₁ ∪ σ₂) hj
  obtain ⟨i₁, hσ₁_eq⟩ := Finset.card_eq_one.mp h1_card
  have hi₁_mem1 : i₁ ∈ σ₁ := by rw [hσ₁_eq]; exact Finset.mem_singleton_self i₁
  have hi₁_mem : i₁ ∈ σ := h1_sub hi₁_mem1
  let S₁ : ℝ := ∑ j ∈ σ₁, x j
  let S₂ : ℝ := ∑ j ∈ σ₂, x j
  let S₃ : ℝ := ∑ j ∈ σ₃, x j
  let S : ℝ := S₁ + S₂ + S₃
  have hS₁_eq : S₁ = x i₁ := by dsimp [S₁]; rw [hσ₁_eq, Finset.sum_singleton]
  have hS₁_pos : 0 < S₁ := by rw [hS₁_eq]; exact hx_pos i₁ hi₁_mem
  have hS₂_pos : 0 < S₂ := Finset.sum_pos (fun j hj => hx_pos j (h2_sub hj)) h2_pos
  have hS₃_pos : 0 < S₃ := Finset.sum_pos (fun j hj => hx_pos j (h3_sub hj)) h3_pos
  have hη_lt_ε : η < p.ε := by linarith [p.hε_pos]
  have hε_lt_δ : p.ε < p.δ := p.hε_lt_δ
  -- Bound 1 (L₁ ≤ 1): unique vertex i₁ ∈ σ₁ receives non-edges from all of σ₂ ∪ σ₃.
  have hL1 : S + (p.δ - η) * (S₂ + S₃) ≤ 1 := by
    have hrow := hx_eq i₁ hi₁_mem
    have herase : σ.erase i₁ = σ₂ ∪ σ₃ := by
      ext j
      simp only [σ, Finset.mem_erase, Finset.mem_union, hσ₁_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, (rfl | h2) | h3⟩
        · exact absurd rfl hne
        · exact Or.inl h2
        · exact Or.inr h3
      · rintro (h2 | h3)
        · refine ⟨?_, Or.inl (Or.inr h2)⟩
          intro heq; subst heq; exact Finset.disjoint_left.mp h_disj12 hi₁_mem1 h2
        · refine ⟨?_, Or.inr h3⟩
          intro heq; subst heq; exact Finset.disjoint_left.mp h_disj13 hi₁_mem1 h3
    rw [herase, Finset.sum_union h_disj23] at hrow
    have hge2 : (1 + p.δ - η) * S₂ ≤ ∑ j ∈ σ₂, perturbedA p N ΔW i₁ j * x j := by
      dsimp only [S₂]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hij : i₁ ≠ j := by
        intro heq; subst heq; exact Finset.disjoint_left.mp h_disj12 hi₁_mem1 hj
      rw [perturbedA_off p N ΔW hij, h_noback₂₁ i₁ hi₁_mem1 j hj, mul_one]
      have hhi : ΔW i₁ j ≤ η := (abs_le.mp (hΔ.2 i₁ j hij)).2
      have hxj : 0 < x j := hx_pos j (h2_sub hj)
      nlinarith
    have hge3 : (1 + p.δ - η) * S₃ ≤ ∑ j ∈ σ₃, perturbedA p N ΔW i₁ j * x j := by
      dsimp only [S₃]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hij : i₁ ≠ j := by
        intro heq; subst heq; exact Finset.disjoint_left.mp h_disj13 hi₁_mem1 hj
      rw [perturbedA_off p N ΔW hij, h_noback₃₁ i₁ hi₁_mem1 j hj, mul_one]
      have hhi : ΔW i₁ j ≤ η := (abs_le.mp (hΔ.2 i₁ j hij)).2
      have hxj : 0 < x j := hx_pos j (h3_sub hj)
      nlinarith
    dsimp only [S]
    linarith
  -- Bound 2 (1 ≤ U₂): average over σ₂ (edges from σ₁ and σ₂ \ {i}, non-edges from σ₃).
  have hU2 : 1 ≤ S - (p.ε - η) * S₁ + (p.δ + η) * S₃ := by
    let d₂ : ℝ := (σ₂.card : ℝ)
    have hd₂_ge1 : (1 : ℝ) ≤ d₂ := by
      dsimp only [d₂]
      have : 1 ≤ σ₂.card := Finset.card_pos.mpr h2_pos
      exact_mod_cast this
    have hd₂_pos : 0 < d₂ := by linarith
    have hrow₂ : ∀ i ∈ σ₂, 1 ≤ S - (p.ε - η) * (S₁ + S₂ - x i) + (p.δ + η) * S₃ := by
      intro i hi
      have hiσ : i ∈ σ := h2_sub hi
      have hrow := hx_eq i hiσ
      have herase : σ.erase i = (σ₁ ∪ σ₂.erase i) ∪ σ₃ := by
        ext j
        simp only [σ, Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hne, (h1 | h2) | h3⟩
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr ⟨hne, h2⟩)
          · exact Or.inr h3
        · rintro ((h1 | ⟨hne, h2⟩) | h3)
          · refine ⟨?_, Or.inl (Or.inl h1)⟩
            intro heq; subst heq; exact Finset.disjoint_left.mp h_disj12 h1 hi
          · exact ⟨hne, Or.inl (Or.inr h2)⟩
          · refine ⟨?_, Or.inr h3⟩
            intro heq; subst heq; exact Finset.disjoint_left.mp h_disj23 hi h3
      have hdisj_1_2e : Disjoint σ₁ (σ₂.erase i) :=
        Disjoint.mono_right (Finset.erase_subset i σ₂) h_disj12
      have hdisj_12e_3 : Disjoint (σ₁ ∪ σ₂.erase i) σ₃ :=
        Finset.disjoint_union_left.mpr ⟨h_disj13, Disjoint.mono_left (Finset.erase_subset i σ₂) h_disj23⟩
      rw [herase, Finset.sum_union hdisj_12e_3, Finset.sum_union hdisj_1_2e] at hrow
      have hle1 : ∑ j ∈ σ₁, perturbedA p N ΔW i j * x j ≤ (1 - p.ε + η) * S₁ := by
        dsimp only [S₁]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hij : i ≠ j := by
          intro heq; subst heq; exact Finset.disjoint_left.mp h_disj12 hj hi
        rw [perturbedA_off p N ΔW hij, h_fwd₁₂ i hi j hj, mul_zero, add_zero]
        have hlo : -η ≤ ΔW i j := (abs_le.mp (hΔ.2 i j hij)).1
        have hxj : 0 < x j := hx_pos j (h1_sub hj)
        nlinarith
      have hle2 : ∑ j ∈ σ₂.erase i, perturbedA p N ΔW i j * x j ≤ (1 - p.ε + η) * (S₂ - x i) := by
        have hsum_er2 : ∑ j ∈ σ₂.erase i, x j = S₂ - x i := by
          have hsp := Finset.add_sum_erase σ₂ x hi
          linarith
        rw [← hsum_er2, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_erase] at hj
        have hij : i ≠ j := hj.1.symm
        rw [perturbedA_off p N ΔW hij, h_clq₂ i hi j hj.2 hij, mul_zero, add_zero]
        have hlo : -η ≤ ΔW i j := (abs_le.mp (hΔ.2 i j hij)).1
        have hxj : 0 < x j := hx_pos j (h2_sub hj.2)
        nlinarith
      have hle3 : ∑ j ∈ σ₃, perturbedA p N ΔW i j * x j ≤ (1 + p.δ + η) * S₃ := by
        dsimp only [S₃]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hij : i ≠ j := by
          intro heq; subst heq; exact Finset.disjoint_left.mp h_disj23 hi hj
        rw [perturbedA_off p N ΔW hij, h_noback₃₂ i hi j hj, mul_one]
        have hlo : -η ≤ ΔW i j := (abs_le.mp (hΔ.2 i j hij)).1
        have hxj : 0 < x j := hx_pos j (h3_sub hj)
        nlinarith
      dsimp only [S]
      linarith
    have hsum := Finset.sum_le_sum hrow₂
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum] at hsum
    have hS₂_eq : ∑ i ∈ σ₂, x i = S₂ := rfl
    change d₂ ≤ d₂ * S - (p.ε - η) * (d₂ * S₁ + d₂ * S₂ - ∑ i ∈ σ₂, x i) + d₂ * ((p.δ + η) * S₃) at hsum
    rw [hS₂_eq] at hsum
    have hdrop : 0 ≤ (p.ε - η) * ((d₂ - 1) * S₂) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (le_of_lt hS₂_pos))
    nlinarith
  -- Bound 3 (1 ≤ U_off): off-neuron v ∉ σ receives edges from σ₃ and non-edges from σ₁ ∪ σ₂.
  have hUoff : 1 ≤ S + (p.δ + η) * (S₁ + S₂) - (p.ε - η) * S₃ := by
    have hv_not : v ∉ σ := by
      simp only [σ, Finset.mem_union, not_or]
      exact ⟨⟨hv_out.1, hv_out.2.1⟩, hv_out.2.2⟩
    have hneg := hoff v hv_not
    rw [Finset.sum_union h_disj12_3, Finset.sum_union h_disj12] at hneg
    have hge1 : -(1 + p.δ + η) * S₁ ≤
        ∑ j ∈ σ₁, ((-1 + p.ε - (p.δ + p.ε) * N v j) + ΔW v j) * x j := by
      dsimp only [S₁]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hvj : v ≠ j := by intro heq; subst heq; exact hv_out.1 hj
      rw [h_off₁ j hj, mul_one]
      have hlo : -η ≤ ΔW v j := (abs_le.mp (hΔ.2 v j hvj)).1
      have hxj : 0 < x j := hx_pos j (h1_sub hj)
      nlinarith
    have hge2 : -(1 + p.δ + η) * S₂ ≤
        ∑ j ∈ σ₂, ((-1 + p.ε - (p.δ + p.ε) * N v j) + ΔW v j) * x j := by
      dsimp only [S₂]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hvj : v ≠ j := by intro heq; subst heq; exact hv_out.2.1 hj
      rw [h_off₂ j hj, mul_one]
      have hlo : -η ≤ ΔW v j := (abs_le.mp (hΔ.2 v j hvj)).1
      have hxj : 0 < x j := hx_pos j (h2_sub hj)
      nlinarith
    have hge3 : -(1 - p.ε + η) * S₃ ≤
        ∑ j ∈ σ₃, ((-1 + p.ε - (p.δ + p.ε) * N v j) + ΔW v j) * x j := by
      dsimp only [S₃]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hvj : v ≠ j := by intro heq; subst heq; exact hv_out.2.2 hj
      rw [h_off₃ j hj, mul_zero, sub_zero]
      have hlo : -η ≤ ΔW v j := (abs_le.mp (hΔ.2 v j hvj)).1
      have hxj : 0 < x j := hx_pos j (h3_sub hj)
      nlinarith
    dsimp only [S]
    linarith
  -- Exact 2-term symbolic Farkas identity with nonnegative weights w₁ = δ + ε - 2η, w₂ = 2η.
  let L₁ : ℝ := S + (p.δ - η) * (S₂ + S₃)
  let U₂ : ℝ := S - (p.ε - η) * S₁ + (p.δ + η) * S₃
  let Uoff : ℝ := S + (p.δ + η) * (S₁ + S₂) - (p.ε - η) * S₃
  have hdiff1 : 0 ≤ U₂ - L₁ := by dsimp [U₂, L₁]; linarith
  have hdiff2 : 0 ≤ Uoff - L₁ := by dsimp [Uoff, L₁]; linarith
  have hw1_pos : 0 < p.δ + p.ε - 2 * η := by linarith
  have hw2_nn : 0 ≤ 2 * η := by linarith
  have hfarkas_nn : 0 ≤ (p.δ + p.ε - 2 * η) * (U₂ - L₁) + (2 * η) * (Uoff - L₁) :=
    add_nonneg (mul_nonneg (le_of_lt hw1_pos) hdiff1) (mul_nonneg hw2_nn hdiff2)
  have hfarkas_id :
      (p.δ + p.ε - 2 * η) * (U₂ - L₁) + (2 * η) * (Uoff - L₁) =
      (p.δ + p.ε) * (3 * η - p.ε) * S₁ +
      (-(p.δ ^ 2) - p.δ * p.ε + 3 * η * p.δ + η * p.ε + 2 * η ^ 2) * S₂ := by
    dsimp [U₂, Uoff, L₁]
    ring
  rw [hfarkas_id] at hfarkas_nn
  have hc1_neg : (p.δ + p.ε) * (3 * η - p.ε) < 0 := by
    have h1 : 0 < p.δ + p.ε := p.hδ_add_ε_pos
    have h2 : 3 * η - p.ε < 0 := by linarith
    nlinarith
  have hc2_neg : -(p.δ ^ 2) - p.δ * p.ε + 3 * η * p.δ + η * p.ε + 2 * η ^ 2 < 0 := by
    -- Since η < ε / 3 and 0 < ε < δ:
    -- 3 η δ < ε δ, η ε < ε² / 3, 2 η² < 2 ε² / 9, so sum < -δ² + (5/9) ε² < 0.
    nlinarith [p.hε_pos, p.hδ_pos]
  nlinarith

/-- **Theorem 3.2 (Graph-Predicate Wrapper matching Spec Section 3):**
Graph-predicate formulation of `three_block_chain_farkas_excl_matrix`. -/
theorem three_block_chain_farkas_excl
    {n : ℕ} (p : LegalParams) (η : ℝ) (hη0 : 0 ≤ η) (hη : η < p.ε / 3)
    (G : Fin n → Fin n → Prop)
    (σ₁ σ₂ σ₃ : Finset (Fin n)) (v : Fin n)
    (h1_card : σ₁.card = 1) (h2_pos : σ₂.Nonempty) (h3_pos : σ₃.Nonempty)
    (h_disj12 : Disjoint σ₁ σ₂) (h_disj13 : Disjoint σ₁ σ₃) (h_disj23 : Disjoint σ₂ σ₃)
    (hv_out : v ∉ σ₁ ∧ v ∉ σ₂ ∧ v ∉ σ₃)
    (h_chain : IsThreeBlockChainWithOff G σ₁ σ₂ σ₃ v)
    (ΔW : Matrix (Fin n) (Fin n) ℝ) (hΔ : ValidPerturb ΔW η) :
    ¬ HasInvasionFreePosFP p (graphNonEdge G) ΔW (σ₁ ∪ σ₂ ∪ σ₃) := by
  refine three_block_chain_farkas_excl_matrix p η hη0 hη (graphNonEdge G) σ₁ σ₂ σ₃ v
    h1_card h2_pos h3_pos h_disj12 h_disj13 h_disj23 hv_out ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ΔW hΔ
  · intro i hi j hj hij; exact graphNonEdge_eq_zero_of_adj (h_chain.clq₂ i hi j hj hij)
  · intro i hi j hj; exact graphNonEdge_eq_zero_of_adj (h_chain.fwd₁₂ i hi j hj)
  · intro i hi j hj
    have hij : i ≠ j := by intro h; subst h; exact Finset.disjoint_left.mp h_disj12 hi hj
    exact graphNonEdge_eq_one_of_not_adj hij (h_chain.noback₂₁ i hi j hj)
  · intro i hi j hj
    have hij : i ≠ j := by intro h; subst h; exact Finset.disjoint_left.mp h_disj13 hi hj
    exact graphNonEdge_eq_one_of_not_adj hij (h_chain.noback₃₁ i hi j hj)
  · intro i hi j hj
    have hij : i ≠ j := by intro h; subst h; exact Finset.disjoint_left.mp h_disj23 hi hj
    exact graphNonEdge_eq_one_of_not_adj hij (h_chain.noback₃₂ i hi j hj)
  · intro j hj; exact graphNonEdge_eq_zero_of_adj (h_chain.off_from₃ j hj)
  · intro j hj
    have hvj : v ≠ j := by intro h; subst h; exact hv_out.1 hj
    exact graphNonEdge_eq_one_of_not_adj hvj (h_chain.off_no₁ j hj)
  · intro j hj
    have hvj : v ≠ j := by intro h; subst h; exact hv_out.2.1 hj
    exact graphNonEdge_eq_one_of_not_adj hvj (h_chain.off_no₂ j hj)

end ModularCTLN
