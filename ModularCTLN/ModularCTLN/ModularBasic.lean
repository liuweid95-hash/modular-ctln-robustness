import PerturbedCTLN.Basic
import PerturbedCTLN.GlobalPerturbedTFC
import PerturbedCTLN.CycleCPGRobustness

/-!
# Core Definitions for Hierarchical and Modular Perturbed CTLNs (Paper 5, Module 1)

This module establishes the shared modular graph operations, block-ring index arithmetic,
support-level fixed-point bridges, and the strengthened bidirectional-quadratic `c₂` exclusion
inequality reused across all Paper 5 modules:

- `ModularGraph`, `isDisjointUnionCliques`, `isCyclicUnionCliques`: block-partitioned graph
  operations over `Fin n` with block assignment `modOf : Fin n → Fin L`.
- `graphNonEdge`, `disjointUnionNonEdge`, `cyclicUnionNonEdge`: `0/1` non-edge matrices
  compatible with Paper 4's `PerturbedCTLN.perturbedA` and `PerturbedCTLN.SupportsStableFP`.
- `modVertices`, `modNext`, `modPrev`: modular block slices and cyclic-ring arithmetic for
  `L ≥ 2`, `L ≥ 3`, and `L ≥ 4`.
- `HasPosFixedPointOn`, `HasInvasionFreePosFP`, and `Equiv`-invariance bridges to Paper 4's
  `SupportsStableFP`.
- `full_c2_bound`: strengthened perturbed `c₂` inequality retaining the bidirectional non-edge
  quadratic term `-((δ + ε) / (ε + η))² · B`.
-/

open Matrix BigOperators PerturbedCTLN

namespace ModularCTLN

/-! ### Block-Partitioned Modular Graphs -/

/-- A directed loopless graph on `Fin n` equipped with a block assignment `modOf : Fin n → Fin L`. -/
structure ModularGraph (n L : ℕ) where
  modOf : Fin n → Fin L
  adj : Fin n → Fin n → Prop
  irrefl : ∀ i, ¬ adj i i

/-- Adjacency predicate for Model 1 (Modular Disjoint Union of Cliques `⊔_{a=1}^L K_{k_a}`):
edge `j → i` iff `i ≠ j` and `modOf i = modOf j`. -/
def isDisjointUnionCliques {n L : ℕ} (modOf : Fin n → Fin L) : Fin n → Fin n → Prop :=
  fun i j => i ≠ j ∧ modOf i = modOf j

/-- Adjacency predicate for Model 2 (Modular Cyclic Union of Cliques `CU(K_{m_1}, ..., K_{m_L})`):
edge `j → i` (column `j` excites row `i`) iff `i ≠ j` and either `modOf i = modOf j` or
`(modOf j + 1) mod L = modOf i`. -/
def isCyclicUnionCliques {n L : ℕ} (_hL : 3 ≤ L) (modOf : Fin n → Fin L) :
    Fin n → Fin n → Prop :=
  fun i j => i ≠ j ∧ (modOf i = modOf j ∨ ((modOf j).val + 1) % L = (modOf i).val)

/-- Generic `0/1` non-edge matrix associated with a directed graph predicate `G`:
`N i j = 0` on the diagonal or whenever `G i j` holds (`j → i`), and `1` otherwise. -/
noncomputable def graphNonEdge {n : ℕ} (G : Fin n → Fin n → Prop) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if i = j then 0 else if G i j then 0 else 1

lemma graphNonEdge_isNonEdgeMatrix {n : ℕ} (G : Fin n → Fin n → Prop) :
    IsNonEdgeMatrix (graphNonEdge G) := by
  classical
  refine ⟨fun i => by simp [graphNonEdge], fun i j => ?_⟩
  unfold graphNonEdge
  split_ifs <;> simp

lemma graphNonEdge_diag {n : ℕ} (G : Fin n → Fin n → Prop) (i : Fin n) :
    graphNonEdge G i i = 0 := by
  classical
  simp [graphNonEdge]

lemma graphNonEdge_eq_zero_of_adj {n : ℕ} {G : Fin n → Fin n → Prop} {i j : Fin n}
    (h : G i j) : graphNonEdge G i j = 0 := by
  classical
  by_cases hij : i = j
  · simp [graphNonEdge, hij]
  · simp [graphNonEdge, hij, h]

lemma graphNonEdge_eq_one_of_not_adj {n : ℕ} {G : Fin n → Fin n → Prop} {i j : Fin n}
    (hij : i ≠ j) (h : ¬ G i j) : graphNonEdge G i j = 1 := by
  classical
  unfold graphNonEdge
  simp [hij, h]

lemma graphNonEdge_eq_zero_iff {n : ℕ} {G : Fin n → Fin n → Prop} {i j : Fin n}
    (hij : i ≠ j) : graphNonEdge G i j = 0 ↔ G i j := by
  classical
  unfold graphNonEdge
  simp only [hij, ↓reduceIte]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0 (by norm_num), fun hg => absurd hg h⟩

/-- Decidable `0/1` non-edge matrix for Disjoint Union of Cliques. -/
def disjointUnionNonEdge {n L : ℕ} (modOf : Fin n → Fin L) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else if modOf i = modOf j then 0 else 1

lemma disjointUnionNonEdge_eq_graphNonEdge {n L : ℕ} (modOf : Fin n → Fin L) :
    disjointUnionNonEdge modOf = graphNonEdge (isDisjointUnionCliques modOf) := by
  classical
  ext i j
  unfold disjointUnionNonEdge graphNonEdge isDisjointUnionCliques
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

lemma disjointUnionNonEdge_isNonEdgeMatrix {n L : ℕ} (modOf : Fin n → Fin L) :
    IsNonEdgeMatrix (disjointUnionNonEdge modOf) := by
  rw [disjointUnionNonEdge_eq_graphNonEdge]
  exact graphNonEdge_isNonEdgeMatrix _

/-- Decidable `0/1` non-edge matrix for Cyclic Union of Cliques. -/
def cyclicUnionNonEdge {n L : ℕ} (_hL : 3 ≤ L) (modOf : Fin n → Fin L) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i = j then 0
    else if modOf i = modOf j ∨ ((modOf j).val + 1) % L = (modOf i).val then 0
    else 1

lemma cyclicUnionNonEdge_eq_graphNonEdge {n L : ℕ} (hL : 3 ≤ L) (modOf : Fin n → Fin L) :
    cyclicUnionNonEdge hL modOf = graphNonEdge (isCyclicUnionCliques hL modOf) := by
  classical
  ext i j
  unfold cyclicUnionNonEdge graphNonEdge isCyclicUnionCliques
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

lemma cyclicUnionNonEdge_isNonEdgeMatrix {n L : ℕ} (hL : 3 ≤ L) (modOf : Fin n → Fin L) :
    IsNonEdgeMatrix (cyclicUnionNonEdge hL modOf) := by
  rw [cyclicUnionNonEdge_eq_graphNonEdge]
  exact graphNonEdge_isNonEdgeMatrix _

/-! ### Module Slices and Cyclic-Ring Arithmetic -/

/-- The vertex set belonging to module `a : Fin L`. -/
def modVertices {n L : ℕ} (modOf : Fin n → Fin L) (a : Fin L) : Finset (Fin n) :=
  Finset.univ.filter (fun i => modOf i = a)

lemma mem_modVertices {n L : ℕ} (modOf : Fin n → Fin L) (a : Fin L) (i : Fin n) :
    i ∈ modVertices modOf a ↔ modOf i = a := by
  simp [modVertices]

/-- Cyclic successor `(a + 1) mod L` on `Fin L`. -/
def modNext {L : ℕ} (hL : 1 ≤ L) (a : Fin L) : Fin L :=
  ⟨(a.val + 1) % L, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor `(a + L - 1) mod L` on `Fin L`. -/
def modPrev {L : ℕ} (hL : 1 ≤ L) (a : Fin L) : Fin L :=
  ⟨(a.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩

lemma modNext_val {L : ℕ} (hL : 1 ≤ L) (a : Fin L) :
    (modNext hL a).val = (a.val + 1) % L := rfl

lemma modNext_modPrev {L : ℕ} (hL : 1 ≤ L) (a : Fin L) :
    modNext hL (modPrev hL a) = a := by
  apply Fin.ext
  have ha : a.val < L := a.isLt
  simp only [modNext, modPrev]
  by_cases ha0 : a.val = 0
  · rw [ha0]
    have h1 : (0 + L - 1) % L = L - 1 := by
      have h0 : 0 + L - 1 = L - 1 := by omega
      rw [h0, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show L - 1 + 1 = L by omega, Nat.mod_self]
  · have h1 : (a.val + L - 1) % L = a.val - 1 := by
      have hrew : a.val + L - 1 = (a.val - 1) + L := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a.val - 1 + 1 = a.val by omega, Nat.mod_eq_of_lt ha]

lemma modPrev_modNext {L : ℕ} (hL : 1 ≤ L) (a : Fin L) :
    modPrev hL (modNext hL a) = a := by
  apply Fin.ext
  have ha : a.val < L := a.isLt
  simp only [modNext, modPrev]
  by_cases hlast : a.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlast]
    have hrew : a.val + 1 + L - 1 = a.val + L := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have heq : a.val + 1 = L := by omega
    rw [heq, Nat.mod_self]
    have hrew : 0 + L - 1 = a.val := by omega
    rw [hrew, Nat.mod_eq_of_lt ha]

lemma modNext_eq_iff {L : ℕ} (hL : 1 ≤ L) (a b : Fin L) :
    modNext hL a = b ↔ (a.val + 1) % L = b.val := by
  constructor
  · intro h; exact congr_arg Fin.val h
  · intro h; exact Fin.ext h

lemma modPrev_eq_iff {L : ℕ} (hL : 1 ≤ L) (a b : Fin L) :
    a = modPrev hL b ↔ modNext hL a = b := by
  constructor
  · intro h; rw [h, modNext_modPrev]
  · intro h; rw [← h, modPrev_modNext]

lemma modNext_ne_self {L : ℕ} (hL : 2 ≤ L) (a : Fin L) :
    modNext (by omega) a ≠ a := by
  intro h
  have hval : (a.val + 1) % L = a.val := congr_arg Fin.val h
  have ha : a.val < L := a.isLt
  by_cases hlt : a.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have : a.val + 1 = L := by omega
    rw [this, Nat.mod_self] at hval; omega

lemma modPrev_ne_self {L : ℕ} (hL : 2 ≤ L) (a : Fin L) :
    modPrev (by omega) a ≠ a := by
  intro h
  have h1 := congr_arg (modNext (by omega : 1 ≤ L)) h
  rw [modNext_modPrev] at h1
  exact modNext_ne_self hL a h1.symm

lemma modNext_two_ne_self {L : ℕ} (hL : 3 ≤ L) (a : Fin L) :
    modNext (by omega) (modNext (by omega) a) ≠ a := by
  intro h
  have ha : a.val < L := a.isLt
  have hval : ((a.val + 1) % L + 1) % L = a.val := congr_arg Fin.val h
  by_cases h1 : a.val + 1 < L
  · rw [Nat.mod_eq_of_lt h1] at hval
    by_cases h2 : a.val + 1 + 1 < L
    · rw [Nat.mod_eq_of_lt h2] at hval; omega
    · have : a.val + 1 + 1 = L := by omega
      rw [this, Nat.mod_self] at hval; omega
  · have heq : a.val + 1 = L := by omega
    rw [heq, Nat.mod_self] at hval
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < L)] at hval
    omega

lemma modNext_ne_modPrev {L : ℕ} (hL : 3 ≤ L) (a : Fin L) :
    modNext (by omega) a ≠ modPrev (by omega) a := by
  intro h
  have h1 := congr_arg (modNext (by omega : 1 ≤ L)) h
  rw [modNext_modPrev] at h1
  exact modNext_two_ne_self hL a h1

lemma modNext_no_mutual {L : ℕ} (hL : 3 ≤ L) {a b : Fin L}
    (hab : modNext (by omega) a = b) (hba : modNext (by omega) b = a) : False := by
  rw [← hab] at hba
  exact modNext_two_ne_self hL a hba

lemma modNext_three_ne_self {L : ℕ} (hL : 4 ≤ L) (a : Fin L) :
    modNext (by omega) (modNext (by omega) (modNext (by omega) a)) ≠ a := by
  intro h
  have ha : a.val < L := a.isLt
  have hval : (((a.val + 1) % L + 1) % L + 1) % L = a.val := congr_arg Fin.val h
  have hmod : (((a.val + 1) % L + 1) % L + 1) % L = (a.val + 3) % L := by
    have hstep1 : ((a.val + 1) % L + 1) % L = (a.val + 2) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hstep1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod] at hval
  by_cases h3 : a.val + 3 < L
  · rw [Nat.mod_eq_of_lt h3] at hval; omega
  · have hrew : (a.val + 3) % L = a.val + 3 - L := by
      have h1 : a.val + 3 = (a.val + 3 - L) + L := by omega
      have hlt : a.val + 3 - L < L := by omega
      calc
        (a.val + 3) % L = ((a.val + 3 - L) + L) % L := congrArg (· % L) h1
        _ = (a.val + 3 - L) % L := Nat.add_mod_right _ L
        _ = a.val + 3 - L := Nat.mod_eq_of_lt hlt
    rw [hrew] at hval; omega

/-! ### Support-Level Fixed-Point Predicates & `Equiv` Bridges -/

/-- Support `σ ⊆ Fin n` admits a strictly positive solution `x > 0` to `Ã_σ x = 1`. -/
def HasPosFixedPointOn {n : ℕ} (p : LegalParams)
    (N ΔW : Matrix (Fin n) (Fin n) ℝ) (σ : Finset (Fin n)) : Prop :=
  ∃ x : Fin n → ℝ,
    (∀ i ∈ σ, 0 < x i) ∧
    (∀ i ∈ σ, x i + ∑ j ∈ σ.erase i, perturbedA p N ΔW i j * x j = 1)

/-- Support `σ ⊆ Fin n` admits a strictly positive fixed point with no off-neuron invasion
(`h_v < 0` for every `v ∉ σ`). -/
def HasInvasionFreePosFP {n : ℕ} (p : LegalParams)
    (N ΔW : Matrix (Fin n) (Fin n) ℝ) (σ : Finset (Fin n)) : Prop :=
  ∃ x : Fin n → ℝ,
    (∀ i ∈ σ, 0 < x i) ∧
    (∀ i ∈ σ, x i + ∑ j ∈ σ.erase i, perturbedA p N ΔW i j * x j = 1) ∧
    (∀ v : Fin n, v ∉ σ →
      1 + ∑ j ∈ σ, ((-1 + p.ε - (p.δ + p.ε) * N v j) + ΔW v j) * x j < 0)

lemma PosStable.of_equiv {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    {A₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {A₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (heq : ∀ a b, A₁ a b = A₂ (e a) (e b))
    (hPos₂ : PosStable A₂) : PosStable A₁ := by
  intro μ v hv hmul
  let w : Fin d₂ → ℂ := fun b => v (e.symm b)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv
    funext a
    have := congr_fun hw0 (e a)
    simpa [w] using this
  have hw_mul : (A₂.map (algebraMap ℝ ℂ)).mulVec w = μ • w := by
    funext b
    have ha := congr_fun hmul (e.symm b)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.smul_apply, smul_eq_mul] at ha ⊢
    rw [← ha]
    have hstep :
        ∑ c : Fin d₂, (A₂ b c : ℂ) * w c =
        ∑ a : Fin d₁, (A₂ b (e a) : ℂ) * v a := by
      symm
      exact Fintype.sum_equiv e _ _ fun a => by simp [w]
    rw [hstep]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hb : e (e.symm b) = b := e.apply_symm_apply b
    rw [heq (e.symm b) a, hb]
  exact hPos₂ μ w hw_ne hw_mul

/-- Construct `SupportsStableFP` from any convenient enumeration `e' : Fin d ≃ σ`. -/
lemma supportsStableFP_of_equiv {n d : ℕ} (p : LegalParams)
    (N ΔW : Matrix (Fin n) (Fin n) ℝ) (σ : Finset (Fin n))
    (e' : Fin d ≃ σ)
    (h :
      let N' : Matrix (Fin d) (Fin d) ℝ := fun a b => N (e' a).1 (e' b).1
      let ΔW' : Matrix (Fin d) (Fin d) ℝ := fun a b => ΔW (e' a).1 (e' b).1
      ∃ x : Fin d → ℝ,
        (∀ a, 0 < x a) ∧
        (perturbedA p N' ΔW').mulVec x = (fun _ => 1) ∧
        (∀ i : Fin n, i ∉ σ →
          1 + ∑ a : Fin d, ((-1 + p.ε - (p.δ + p.ε) * N i (e' a).1) + ΔW i (e' a).1) * x a < 0) ∧
        PosStable (perturbedA p N' ΔW')) :
    SupportsStableFP p N ΔW σ := by
  dsimp only [SupportsStableFP] at h ⊢
  set e : Fin σ.card ≃ σ := (Fintype.equivFinOfCardEq (Fintype.card_coe σ)).symm
  set Nσ : Matrix (Fin σ.card) (Fin σ.card) ℝ := fun u v => N (e u).1 (e v).1
  set ΔWσ : Matrix (Fin σ.card) (Fin σ.card) ℝ := fun u v => ΔW (e u).1 (e v).1
  set N' : Matrix (Fin d) (Fin d) ℝ := fun u v => N (e' u).1 (e' v).1
  set ΔW' : Matrix (Fin d) (Fin d) ℝ := fun u v => ΔW (e' u).1 (e' v).1
  let φ : Fin σ.card ≃ Fin d := e.trans e'.symm
  have hφ : ∀ a : Fin σ.card, (e' (φ a)).1 = (e a).1 := fun a => by
    simp [φ]
  obtain ⟨x', hx'_pos, hx'_eq, hoff', hPos'⟩ := h
  let x : Fin σ.card → ℝ := fun a => x' (φ a)
  have hA_eq : ∀ a b : Fin σ.card,
      perturbedA p Nσ ΔWσ a b = perturbedA p N' ΔW' (φ a) (φ b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · have hφab : φ a ≠ φ b := fun h0 => hab (φ.injective h0)
      rw [perturbedA_off p Nσ ΔWσ hab, perturbedA_off p N' ΔW' hφab]
      dsimp only [Nσ, ΔWσ, N', ΔW']
      rw [hφ a, hφ b]
  refine ⟨x, fun a => hx'_pos (φ a), ?_, ?_, ?_⟩
  · funext a
    have ha := congr_fun hx'_eq (φ a)
    simp only [Matrix.mulVec, dotProduct] at ha ⊢
    rw [← ha]
    calc
      ∑ b : Fin σ.card, perturbedA p Nσ ΔWσ a b * x b
          = ∑ b : Fin σ.card, perturbedA p N' ΔW' (φ a) (φ b) * x' (φ b) :=
            Finset.sum_congr rfl fun b _ => by rw [hA_eq a b]
      _ = ∑ c : Fin d, perturbedA p N' ΔW' (φ a) c * x' c :=
            Fintype.sum_equiv φ _ _ fun _ => rfl
  · intro i hi
    have hsum :
        ∑ a : Fin σ.card, ((-1 + p.ε - (p.δ + p.ε) * N i (e a).1) + ΔW i (e a).1) * x a =
        ∑ c : Fin d, ((-1 + p.ε - (p.δ + p.ε) * N i (e' c).1) + ΔW i (e' c).1) * x' c := by
      calc
        ∑ a : Fin σ.card, ((-1 + p.ε - (p.δ + p.ε) * N i (e a).1) + ΔW i (e a).1) * x a
            = ∑ a : Fin σ.card,
                ((-1 + p.ε - (p.δ + p.ε) * N i (e' (φ a)).1) + ΔW i (e' (φ a)).1) * x' (φ a) :=
              Finset.sum_congr rfl fun a _ => by rw [hφ a]
        _ = ∑ c : Fin d, ((-1 + p.ε - (p.δ + p.ε) * N i (e' c).1) + ΔW i (e' c).1) * x' c :=
              Fintype.sum_equiv φ _ _ fun _ => rfl
    rw [hsum]
    exact hoff' i hi
  · exact PosStable.of_equiv φ hA_eq hPos'

/-- Extract `HasInvasionFreePosFP` (in `Finset` form) from `SupportsStableFP`. -/
lemma supportsStableFP_to_hasInvasionFreePosFP {n : ℕ} {p : LegalParams}
    {N ΔW : Matrix (Fin n) (Fin n) ℝ} {σ : Finset (Fin n)}
    (hFP : SupportsStableFP p N ΔW σ) :
    HasInvasionFreePosFP p N ΔW σ := by
  classical
  dsimp only [SupportsStableFP] at hFP
  set d := σ.card
  set e : Fin d ≃ σ := (Fintype.equivFinOfCardEq (Fintype.card_coe σ)).symm
  set Nσ : Matrix (Fin d) (Fin d) ℝ := fun u v => N (e u).1 (e v).1
  set ΔWσ : Matrix (Fin d) (Fin d) ℝ := fun u v => ΔW (e u).1 (e v).1
  obtain ⟨y, hy_pos, hy_eq, hoff, _⟩ := hFP
  let x : Fin n → ℝ := fun i => if hi : i ∈ σ then y (e.symm ⟨i, hi⟩) else 0
  have hx_mem : ∀ (i : Fin n) (hi : i ∈ σ), x i = y (e.symm ⟨i, hi⟩) := by
    intro i hi; simp [x, hi]
  have hx_e : ∀ a : Fin d, x (e a).1 = y a := by
    intro a
    rw [hx_mem (e a).1 (e a).2]
    simp
  refine ⟨x, fun i hi => by rw [hx_mem i hi]; exact hy_pos _, ?_, ?_⟩
  · intro i hi
    let a : Fin d := e.symm ⟨i, hi⟩
    have hea : (e a).1 = i := by simp [a]
    have ha := congr_fun hy_eq a
    simp only [Matrix.mulVec, dotProduct] at ha
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun b : Fin d => perturbedA p Nσ ΔWσ a b * y b) (Finset.mem_univ a)
    rw [perturbedA_diag, one_mul] at hsplit
    have hya : y a = x i := (hx_mem i hi).symm
    have hsum_eq :
        ∑ b ∈ Finset.univ.erase a, perturbedA p Nσ ΔWσ a b * y b =
        ∑ j ∈ σ.erase i, perturbedA p N ΔW i j * x j := by
      refine Finset.sum_nbij (fun b : Fin d => (e b).1) ?_ ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_erase] at hb ⊢
        refine ⟨?_, (e b).2⟩
        intro heq
        apply hb.1
        apply e.injective
        apply Subtype.ext
        rw [heq, hea]
      · intro b₁ _ b₂ _ heq
        exact e.injective (Subtype.ext heq)
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_erase] at hj
        let b : Fin d := e.symm ⟨j, hj.2⟩
        refine ⟨b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ b⟩), by simp [b]⟩
        intro hba
        have : (e b).1 = (e a).1 := congr_arg (fun z => (e z).1) hba
        simp [b, hea] at this
        exact hj.1 this
      · intro b hb
        have hba : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        have hij : i ≠ (e b).1 := by
          intro heq
          apply hba
          apply e.injective
          apply Subtype.ext
          rw [hea, heq]
        rw [perturbedA_off p Nσ ΔWσ hba, perturbedA_off p N ΔW hij]
        dsimp only [Nσ, ΔWσ]
        rw [hea, hx_e b]
    rw [hya, hsum_eq] at hsplit
    linarith
  · intro v hv
    have hsum_eq :
        ∑ a : Fin d, ((-1 + p.ε - (p.δ + p.ε) * N v (e a).1) + ΔW v (e a).1) * y a =
        ∑ j ∈ σ, ((-1 + p.ε - (p.δ + p.ε) * N v j) + ΔW v j) * x j := by
      refine Finset.sum_nbij (fun a : Fin d => (e a).1) ?_ ?_ ?_ ?_
      · intro a _; exact (e a).2
      · intro a₁ _ a₂ _ heq; exact e.injective (Subtype.ext heq)
      · intro j hj
        exact ⟨e.symm ⟨j, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by simp⟩
      · intro a _; rw [hx_e a]
    rw [← hsum_eq]
    exact hoff v hv

lemma supportsStableFP_to_hasPosFixedPointOn {n : ℕ} {p : LegalParams}
    {N ΔW : Matrix (Fin n) (Fin n) ℝ} {σ : Finset (Fin n)}
    (hFP : SupportsStableFP p N ΔW σ) :
    HasPosFixedPointOn p N ΔW σ := by
  obtain ⟨x, hx_pos, hx_eq, _⟩ := supportsStableFP_to_hasInvasionFreePosFP hFP
  exact ⟨x, hx_pos, hx_eq⟩

/-! ### Strengthened Bidirectional-Quadratic `c₂` Inequality -/

/-- Number of unordered bidirectional non-edge pairs `B = |{{i, j} : i < j, N i j = 1 ∧ N j i = 1}|`. -/
def bidirNonEdgeCount {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2), N q.1 q.2 * N q.2 q.1

private lemma pair_card_lt (d : ℕ) :
    ((Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2)).card : ℝ) =
      (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  have hbij :
      (Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2)).card =
      ((Finset.univ : Finset (Fin d)).powersetCard 2).card := by
    refine Finset.card_bij (fun q _ => ({q.1, q.2} : Finset (Fin d))) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hq.2)⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_filter] at hq₁ hq₂
      have h1 : q₁.1 ∈ ({q₂.1, q₂.2} : Finset (Fin d)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have h2 : q₁.2 ∈ ({q₂.1, q₂.2} : Finset (Fin d)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h3 : q₂.1 ∈ ({q₁.1, q₁.2} : Finset (Fin d)) := by
        rw [heq]; exact Finset.mem_insert_self _ _
      have h4 : q₂.2 ∈ ({q₁.1, q₁.2} : Finset (Fin d)) := by
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      have hlt1 : q₁.1 < q₁.2 := hq₁.2
      have hlt2 : q₂.1 < q₂.2 := hq₂.2
      ext
      · rcases h1 with a | a <;> rcases h3 with b | b <;> omega
      · rcases h2 with a | a <;> rcases h4 with b | b <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have heven : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
  cases d with
  | zero => simp
  | succ m =>
    have h2 : (2 : ℕ) ∣ (m + 1) * m := by simpa using heven
    rw [Nat.add_sub_cancel, Nat.cast_div h2 (by norm_num)]
    push_cast
    ring

private lemma pair_sum_symm {d : ℕ} (f : Fin d → Fin d → ℝ) (hdiag : ∀ i, f i i = 0) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2), (f q.1 q.2 + f q.2 q.1) =
    ∑ i : Fin d, ∑ j : Fin d, f i j := by
  have hswap :
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2), f q.2 q.1 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.2 < q.1), f q.1 q.2 := by
    refine Finset.sum_nbij (fun q : Fin d × Fin d => (q.2, q.1)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    · intro q₁ _ q₂ _ h; ext <;> simp_all [Prod.mk.injEq]
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [hq], rfl⟩
    · intro _ _; rfl
  rw [Finset.sum_add_distrib, hswap]
  have hdisj : Disjoint
      (Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2))
      (Finset.univ.filter (fun q : Fin d × Fin d => q.2 < q.1)) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  rw [← Finset.sum_union hdisj]
  have hunion :
      Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2) ∪
        Finset.univ.filter (fun q : Fin d × Fin d => q.2 < q.1) =
      Finset.univ.filter (fun q : Fin d × Fin d => q.1 ≠ q.2) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  rw [hunion]
  have hfull :
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 ≠ q.2), f q.1 q.2 =
      ∑ q : Fin d × Fin d, f q.1 q.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin d × Fin d => q.1 ≠ q.2)]
    have hdiag_sum :
        ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => ¬q.1 ≠ q.2), f q.1 q.2 = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq
      rw [hq, hdiag]
    rw [hdiag_sum, add_zero]
  rw [hfull, Fintype.sum_prod_type]

/-- **Strengthened Full `c₂` Inequality (Retaining Bidirectional Non-Edge Quadratic Terms):**
For any positive-stable perturbed matrix `perturbedA p N ΔW` (`d ≥ 2`, `0 ≤ η < 1 - ε`),
setting `εh = ε + η`, `th = (1 - εh) / εh`, and `r = (δ + ε) / εh`:
`0 < (d (d - 1) / 2) * (1 + 2 * th) - th * r * nonEdgeCount N - r ^ 2 * bidirNonEdgeCount N`. -/
theorem full_c2_bound {d : ℕ} (hd : 2 ≤ d) (p : LegalParams)
    (N ΔW : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (hN : IsNonEdgeMatrix N) (hΔ : ValidPerturb ΔW η)
    (hη0 : 0 ≤ η) (hη_lt : η < 1 - p.ε)
    (hPos : PosStable (perturbedA p N ΔW)) :
    let εh := epsHat p η
    let th := (1 - εh) / εh
    let r := (p.δ + p.ε) / εh
    0 < ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 2 * th) -
      th * r * nonEdgeCount N - r ^ 2 * bidirNonEdgeCount N := by
  dsimp only
  set εh : ℝ := epsHat p η
  set th : ℝ := (1 - εh) / εh
  set r : ℝ := (p.δ + p.ε) / εh
  have hεh_pos : 0 < εh := by dsimp [εh, epsHat]; linarith [p.hε_pos]
  have hεh_lt1 : εh < 1 := by dsimp [εh, epsHat]; linarith
  have hth_nn : 0 ≤ th := div_nonneg (by linarith) (le_of_lt hεh_pos)
  have hdecomp := nonneg_shift_decomp p N ΔW η hN hΔ
  have hE_nn := hdecomp.1
  have hE_ge := hdecomp.2.1
  have hA_eq := hdecomp.2.2
  let M : Matrix (Fin d) (Fin d) ℝ := (1 / εh) • perturbedA p N ΔW
  have hM_pos : PosStable M := hPos.smul_pos (div_pos one_pos hεh_pos)
  have hc2 := c2_pos_of_posStable hd M hM_pos
  have hM_diag : ∀ i : Fin d, M i i = 1 + th := by
    intro i
    change (1 / εh) * perturbedA p N ΔW i i = 1 + (1 - εh) / εh
    rw [perturbedA_diag, mul_one, sub_div, div_self (ne_of_gt hεh_pos)]
    ring
  have hM_off : ∀ {i j : Fin d}, i ≠ j → M i j = th + EHat p N ΔW η i j / εh := by
    intro i j hij
    change (1 / εh) * perturbedA p N ΔW i j = (1 - εh) / εh + EHat p N ΔW η i j / εh
    rw [hA_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij,
      mul_zero, zero_add, allOnes_apply, mul_one]
    change (1 / εh) * (1 - εh + EHat p N ΔW η i j) = (1 - εh) / εh + EHat p N ΔW η i j / εh
    ring
  have hN_nn : ∀ i j : Fin d, 0 ≤ N i j := fun i j => by
    rcases hN.2 i j with h0 | h1 <;> linarith
  have hminor_le : ∀ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
      M q.1 q.1 * M q.2 q.2 - M q.1 q.2 * M q.2 q.1 ≤
      (1 + 2 * th) - th * r * (N q.1 q.2 + N q.2 q.1) - r ^ 2 * (N q.1 q.2 * N q.2 q.1) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hne : q.1 ≠ q.2 := ne_of_lt hq.2
    rw [hM_diag q.1, hM_diag q.2, hM_off hne, hM_off hne.symm]
    have h1 : r * N q.1 q.2 ≤ EHat p N ΔW η q.1 q.2 / εh := by
      have := div_le_div_of_nonneg_right (hE_ge q.1 q.2) (le_of_lt hεh_pos)
      simpa [r, mul_div_right_comm] using this
    have h2 : r * N q.2 q.1 ≤ EHat p N ΔW η q.2 q.1 / εh := by
      have := div_le_div_of_nonneg_right (hE_ge q.2 q.1) (le_of_lt hεh_pos)
      simpa [r, mul_div_right_comm] using this
    have hr_nn : 0 ≤ r := div_nonneg (le_of_lt p.hδ_add_ε_pos) (le_of_lt hεh_pos)
    have hprod_ge : r ^ 2 * (N q.1 q.2 * N q.2 q.1) ≤
        (EHat p N ΔW η q.1 q.2 / εh) * (EHat p N ΔW η q.2 q.1 / εh) := by
      have hmul := mul_le_mul h1 h2
        (mul_nonneg hr_nn (hN_nn q.2 q.1))
        (div_nonneg (hE_nn q.1 q.2) (le_of_lt hεh_pos))
      linarith [show (r * N q.1 q.2) * (r * N q.2 q.1) = r ^ 2 * (N q.1 q.2 * N q.2 q.1) by ring]
    have hlin_ge : th * r * (N q.1 q.2 + N q.2 q.1) ≤
        th * (EHat p N ΔW η q.1 q.2 / εh + EHat p N ΔW η q.2 q.1 / εh) := by
      have hadd : r * (N q.1 q.2 + N q.2 q.1) ≤
          EHat p N ΔW η q.1 q.2 / εh + EHat p N ΔW η q.2 q.1 / εh := by linarith
      have := mul_le_mul_of_nonneg_left hadd hth_nn
      linarith
    have hid :
        (1 + th) * (1 + th) -
          (th + EHat p N ΔW η q.1 q.2 / εh) * (th + EHat p N ΔW η q.2 q.1 / εh) =
        (1 + 2 * th) - th * (EHat p N ΔW η q.1 q.2 / εh + EHat p N ΔW η q.2 q.1 / εh) -
          (EHat p N ΔW η q.1 q.2 / εh) * (EHat p N ΔW η q.2 q.1 / εh) := by ring
    linarith
  have hsum :
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
        (M q.1 q.1 * M q.2 q.2 - M q.1 q.2 * M q.2 q.1) ≤
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 2 * th) -
        th * r * nonEdgeCount N - r ^ 2 * bidirNonEdgeCount N := by
    calc
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
          (M q.1 q.1 * M q.2 q.2 - M q.1 q.2 * M q.2 q.1)
          ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
              ((1 + 2 * th) - th * r * (N q.1 q.2 + N q.2 q.1) - r ^ 2 * (N q.1 q.2 * N q.2 q.1)) :=
            Finset.sum_le_sum hminor_le
      _ = ((Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2)).card : ℝ) * (1 + 2 * th) -
            th * r * ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
              (N q.1 q.2 + N q.2 q.1) -
            r ^ 2 * ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
              (N q.1 q.2 * N q.2 q.1) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ = ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 2 * th) -
            th * r * nonEdgeCount N - r ^ 2 * bidirNonEdgeCount N := by
            rw [pair_card_lt d, pair_sum_symm (fun i j => N i j) hN.1]
            rfl
  linarith

end ModularCTLN
