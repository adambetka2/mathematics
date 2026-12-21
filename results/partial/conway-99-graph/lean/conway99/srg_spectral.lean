module

public import conway99.statement
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# General Algebraic & Spectral Theory of Strongly Regular Graphs and Conway's 99-Graph

This module develops the complete algebraic, spectral, and local combinatorial theory of
strongly regular graphs `srg(v, k, λ, μ)` and specializes it to Conway's 99-graph `srg(99, 14, 1, 2)`:

1. **Parameter Feasibility & Local Counting (`srg_param_eq`, `sum_degree_eq_two_mul_card_edgeFinset`,
   `three_mul_card_triangleFinset_eq_card_edgeFinset`)**:
   - Fundamental feasibility identity `k * (k - lam - 1) = mu * (v - k - 1)`.
   - Handshake lemma and unique-triangle counting for `λ = 1` graphs.
2. **Adjacency-Matrix Quadratic Identity (`srg_adj_sq`, `srg_adj_quadratic_on_orth`)**:
   - `A * A + ((mu : ℝ) - lam) • A + ((mu : ℝ) - k) • 1 = (mu : ℝ) • Matrix.of (fun _ _ => 1)`.
   - On `1^⊥ = {x | ∑ i, x i = 0}`, `A` annihilates `x^2 + (mu - lam) x + (mu - k)`.
3. **General Spectral Decomposition & Integrality (`srg_spectral_decomp`,
   `srg_multiplicity_integrality`)**:
   - For every connected non-complete `srg(v, k, lam, mu)` (`0 < mu`, `k + 1 < v`), the eigenvalues
     of `A = G.adjMatrix ℝ` are `k` (with exact multiplicity `1`) and the two distinct real roots
     `r, s` of `x^2 + (mu - lam) x + (mu - k) = 0` with multiplicities `f, g` satisfying
     `f + g = v - 1`, `k + f * r + g * s = 0`, and `k^2 + f * r^2 + g * s^2 = v * k`.
   - **Integrality theorem:** if `f ≠ g`, then `Δ = (lam - mu)^2 + 4 * (k - mu)` is a perfect
     square in `ℕ` and both `r` and `s` are integers.
4. **Conway's 99-Graph Specialization**:
   - `conway99_minpoly_on_orth`: `(A - 3 • 1) *ᵥ ((A + 4 • 1) *ᵥ x) = 0` for `∑ i, x i = 0`.
   - `conway99_spectrum`: exact spectrum `{14^1, 3^54, (-4)^44}` with trace and squared-trace
     identities.
   - `conway99_krein_and_absolute_bounds`: verification that `srg(99, 14, 1, 2)` satisfies both
     classical Krein conditions and both absolute bounds.
   - `conway99_local_structure`: for every vertex `u`, `|N(u)| = 14`, `G[N(u)]` is 1-regular
     (perfect matching `7 · K_2` with 7 edges), `|M(u)| = 84`, every `w ∈ M(u)` has exactly 2
     non-adjacent neighbors in `N(u)` and 12 neighbors in `M(u)`, `|E(G)| = 693`, and
     `|Triangles(G)| = 231`.
-/

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset Matrix

section LocalCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices distinct from `u` and non-adjacent to `u`. -/
def nonNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  (Finset.univ.erase u) \ G.neighborFinset u

@[simp]
lemma mem_nonNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] {u w : V} :
    w ∈ nonNeighborFinset G u ↔ w ≠ u ∧ ¬ G.Adj u w := by
  simp [nonNeighborFinset]

lemma card_nonNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (nonNeighborFinset G u).card = Fintype.card V - 1 - G.degree u := by
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
    intro x hx
    rw [Finset.mem_erase]
    exact ⟨(G.ne_of_adj (G.mem_neighborFinset.mp hx)).symm, Finset.mem_univ x⟩
  rw [nonNeighborFinset, Finset.card_sdiff_of_subset hsub,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, SimpleGraph.degree]

lemma neighborFinset_filter_adj_eq_common (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (G.neighborFinset u).filter (G.Adj v) = G.commonNeighborFinset u v := by
  ext x
  simp [SimpleGraph.mem_commonNeighborFinset]

/-- Handshake lemma: `∑ u : V, G.degree u = 2 * G.edgeFinset.card`. -/
theorem sum_degree_eq_two_mul_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, G.degree u = 2 * G.edgeFinset.card := by
  have hdeg : ∀ u : V, G.degree u = (G.edgeFinset.filter (fun e => u ∈ e)).card := by
    intro u
    unfold SimpleGraph.degree
    refine Finset.card_bij (fun v _ => ({u, v} : Finset V)) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter]
      exact ⟨G.pair_mem_edgeFinset.mpr (G.mem_neighborFinset.mp hv), by simp⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have hne₁ : v₁ ≠ u := (G.ne_of_adj (G.mem_neighborFinset.mp hv₁)).symm
      have hv₁_mem : v₁ ∈ ({u, v₂} : Finset V) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_mem
      exact hv₁_mem.resolve_left hne₁
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨⟨hcard, hadj⟩, hu⟩
      have hcard_erase : (e.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hu, hcard]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard_erase
      have hv_mem_erase : v ∈ e.erase u := by rw [hv]; simp
      rw [Finset.mem_erase] at hv_mem_erase
      refine ⟨v, G.mem_neighborFinset.mpr (hadj u hu v hv_mem_erase.2 hv_mem_erase.1.symm), ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact hu
        · exact hv_mem_erase.2
      · intro hx
        by_cases hxu : x = u
        · exact Or.inl hxu
        · have : x ∈ e.erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
          rw [hv, Finset.mem_singleton] at this
          exact Or.inr this
  have hdouble :
      ∑ u : V, (G.edgeFinset.filter (fun e => u ∈ e)).card =
      ∑ e ∈ G.edgeFinset, (Finset.univ.filter (fun u : V => u ∈ e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hedge : ∀ e ∈ G.edgeFinset, (Finset.univ.filter (fun u : V => u ∈ e)).card = 2 := by
    intro e he
    have hfilt : Finset.univ.filter (fun u : V => u ∈ e) = e := by
      ext x; simp
    rw [hfilt, (SimpleGraph.mem_edgeFinset G).mp he |>.1]
  calc ∑ u : V, G.degree u
      = ∑ u : V, (G.edgeFinset.filter (fun e => u ∈ e)).card :=
        Finset.sum_congr rfl fun u _ => hdeg u
    _ = ∑ e ∈ G.edgeFinset, (Finset.univ.filter (fun u : V => u ∈ e)).card := hdouble
    _ = ∑ _e ∈ G.edgeFinset, 2 := Finset.sum_congr rfl hedge
    _ = 2 * G.edgeFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- In any graph where every edge lies in a unique triangle (`λ = 1`),
`3 * G.triangleFinset.card = G.edgeFinset.card`. -/
theorem three_mul_card_triangleFinset_eq_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlam : ∀ u w : V, G.Adj u w → (G.commonNeighborFinset u w).card = 1) :
    3 * G.triangleFinset.card = G.edgeFinset.card := by
  have hdouble :
      ∑ t ∈ G.triangleFinset, (G.edgeFinset.filter (fun e => e ⊆ t)).card =
      ∑ e ∈ G.edgeFinset, (G.triangleFinset.filter (fun t => e ⊆ t)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs : ∀ t ∈ G.triangleFinset, (G.edgeFinset.filter (fun e => e ⊆ t)).card = 3 := by
    intro t ht
    rw [SimpleGraph.mem_triangleFinset] at ht
    have hset : G.edgeFinset.filter (fun e => e ⊆ t) = t.powersetCard 2 := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hcard, _⟩, hsub⟩
        exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨hcard, fun x hx y hy hxy => ht.2 x (hsub hx) y (hsub hy) hxy⟩, hsub⟩
    rw [hset, Finset.card_powersetCard, ht.1]
    decide
  have hrhs : ∀ e ∈ G.edgeFinset, (G.triangleFinset.filter (fun t => e ⊆ t)).card = 1 := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    obtain ⟨u, v, huv_ne, rfl⟩ := Finset.card_eq_two.mp he.1
    have huv : G.Adj u v := he.2 u (by simp) v (by simp) huv_ne
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (hlam u v huv)
    have hw_mem : w ∈ G.commonNeighborFinset u v := by rw [hw_eq]; simp
    rw [SimpleGraph.mem_commonNeighborFinset] at hw_mem
    have hwu : w ≠ u := (G.ne_of_adj hw_mem.1).symm
    have hwv : w ≠ v := (G.ne_of_adj hw_mem.2).symm
    have htri : ({u, v, w} : Finset V) ∈ G.triangleFinset := by
      rw [SimpleGraph.mem_triangleFinset]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hwv.symm]
        simp [huv_ne, hwu.symm]
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact huv
        · exact hw_mem.1
        · exact G.symm huv
        · exact (hxy rfl).elim
        · exact hw_mem.2
        · exact G.symm hw_mem.1
        · exact G.symm hw_mem.2
        · exact (hxy rfl).elim
    have huniq : G.triangleFinset.filter (fun t => ({u, v} : Finset V) ⊆ t) = {{u, v, w}} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hsub⟩
        rw [SimpleGraph.mem_triangleFinset] at ht
        have hu_t : u ∈ t := hsub (by simp)
        have hv_t : v ∈ t := hsub (by simp)
        have hcard_sdiff : (t \ {u, v}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, ht.1, Finset.card_pair huv_ne]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_sdiff
        have hz_mem : z ∈ t \ {u, v} := by rw [hz]; simp
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
        have hz_comm : z ∈ G.commonNeighborFinset u v := by
          rw [SimpleGraph.mem_commonNeighborFinset]
          exact ⟨ht.2 u hu_t z hz_mem.1 (Ne.symm hz_mem.2.1),
            ht.2 v hv_t z hz_mem.1 (Ne.symm hz_mem.2.2)⟩
        rw [hw_eq, Finset.mem_singleton] at hz_comm
        subst hz_comm
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxu : x = u
          · exact Or.inl hxu
          · by_cases hxv : x = v
            · exact Or.inr (Or.inl hxv)
            · have : x ∈ t \ {u, v} := by simp [hx, hxu, hxv]
              rw [hz, Finset.mem_singleton] at this
              exact Or.inr (Or.inr this)
        · rintro (rfl | rfl | rfl)
          · exact hu_t
          · exact hv_t
          · exact hz_mem.1
      · rintro rfl
        refine ⟨htri, ?_⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    rw [huniq, Finset.card_singleton]
  have h1 : ∑ t ∈ G.triangleFinset, (G.edgeFinset.filter (fun e => e ⊆ t)).card =
      3 * G.triangleFinset.card := by
    rw [Finset.sum_congr rfl hlhs, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ e ∈ G.edgeFinset, (G.triangleFinset.filter (fun t => e ⊆ t)).card =
      G.edgeFinset.card := by
    rw [Finset.sum_congr rfl hrhs, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- For an adjacent vertex `a ∈ N(u)`, the neighbors of `a` partition into `{u}`,
the common neighbors of `u` and `a`, and the neighbors of `a` inside `nonNeighborFinset G u`. -/
lemma degree_eq_one_add_common_add_nonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    {u a : V} (hua : G.Adj u a) :
    G.degree a = 1 + (G.commonNeighborFinset u a).card +
      ((nonNeighborFinset G u).filter (G.Adj a)).card := by
  have hpart : G.neighborFinset a =
      insert u (G.commonNeighborFinset u a ∪ (nonNeighborFinset G u).filter (G.Adj a)) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_union,
      SimpleGraph.mem_commonNeighborFinset, Finset.mem_filter, mem_nonNeighborFinset]
    constructor
    · intro hax
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hux : G.Adj u x
        · exact Or.inr (Or.inl ⟨hux, hax⟩)
        · exact Or.inr (Or.inr ⟨⟨hxu, hux⟩, hax⟩)
    · rintro (rfl | ⟨_, hax⟩ | ⟨_, hax⟩)
      · exact G.symm hua
      · exact hax
      · exact hax
  have hu_not_mem : u ∉ G.commonNeighborFinset u a ∪ (nonNeighborFinset G u).filter (G.Adj a) := by
    simp [SimpleGraph.mem_commonNeighborFinset, G.not_adj_self]
  have hdisj : Disjoint (G.commonNeighborFinset u a) ((nonNeighborFinset G u).filter (G.Adj a)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [SimpleGraph.mem_commonNeighborFinset] at hx₁
    rw [Finset.mem_filter, mem_nonNeighborFinset] at hx₂
    exact hx₂.1.2 hx₁.1
  rw [SimpleGraph.degree, hpart, Finset.card_insert_of_notMem hu_not_mem,
    Finset.card_union_of_disjoint hdisj]
  omega

/-- For a non-neighbor `w ∈ M(u)`, the neighbors of `w` partition into its common neighbors with
`u` and its neighbors inside `M(u)`. -/
lemma degree_eq_common_add_nonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w : V} (hw : w ∈ nonNeighborFinset G u) :
    G.degree w = (G.commonNeighborFinset u w).card +
      ((nonNeighborFinset G u).filter (G.Adj w)).card := by
  rw [mem_nonNeighborFinset] at hw
  have hpart : G.neighborFinset w =
      G.commonNeighborFinset u w ∪ (nonNeighborFinset G u).filter (G.Adj w) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union,
      SimpleGraph.mem_commonNeighborFinset, Finset.mem_filter, mem_nonNeighborFinset]
    constructor
    · intro hwx
      by_cases hux : G.Adj u x
      · exact Or.inl ⟨hux, hwx⟩
      · refine Or.inr ⟨⟨?_, hux⟩, hwx⟩
        rintro rfl
        exact hw.2 (G.symm hwx)
    · rintro (⟨_, hwx⟩ | ⟨_, hwx⟩) <;> exact hwx
  have hdisj : Disjoint (G.commonNeighborFinset u w) ((nonNeighborFinset G u).filter (G.Adj w)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [SimpleGraph.mem_commonNeighborFinset] at hx₁
    rw [Finset.mem_filter, mem_nonNeighborFinset] at hx₂
    exact hx₂.1.2 hx₁.1
  rw [SimpleGraph.degree, hpart, Finset.card_union_of_disjoint hdisj]

/-- **Fundamental SRG parameter identity:** for any strongly regular graph `srg(v, k, lam, mu)`
with `v > 0`, `k * (k - lam - 1) = mu * (v - k - 1)`. -/
theorem srg_param_eq {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hv : 0 < v) :
    k * (k - lam - 1) = mu * (v - k - 1) := by
  have hcard : 0 < Fintype.card V := by rw [hG.card_eq]; exact hv
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hcard
  let N := G.neighborFinset u
  let M := nonNeighborFinset G u
  have hN : N.card = k := hG.degree_eq u
  have hM : M.card = v - k - 1 := by
    change (nonNeighborFinset G u).card = v - k - 1
    rw [card_nonNeighborFinset, hG.card_eq, hG.degree_eq u]
    omega
  have hlhs : ∑ a ∈ N, (M.filter (G.Adj a)).card = k * (k - lam - 1) := by
    have hconst : ∀ a ∈ N, (M.filter (G.Adj a)).card = k - lam - 1 := by
      intro a ha
      have hua : G.Adj u a := G.mem_neighborFinset.mp ha
      have hdeg := degree_eq_one_add_common_add_nonNeighbors G hua
      rw [hG.degree_eq a, hG.card_commonNeighborFinset_adj hua] at hdeg
      change ((nonNeighborFinset G u).filter (G.Adj a)).card = k - lam - 1
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hN]
  have hrhs : ∑ b ∈ M, (N.filter (G.Adj b)).card = mu * (v - k - 1) := by
    have hconst : ∀ b ∈ M, (N.filter (G.Adj b)).card = mu := by
      intro b hb
      rw [mem_nonNeighborFinset] at hb
      rw [neighborFinset_filter_adj_eq_common]
      exact hG.card_commonNeighborFinset_not_adj hb.1.symm hb.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hM, mul_comm]
  have hdouble :
      ∑ a ∈ N, (M.filter (G.Adj a)).card = ∑ b ∈ M, (N.filter (G.Adj b)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [G.adj_comm a b]
  omega

/-- In any strongly regular graph with `k + 1 < v`, there exists a distinct non-adjacent pair,
hence `mu ≤ k`. -/
lemma srg_mu_le_k {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hkv : k + 1 < v) :
    mu ≤ k := by
  have hv : 0 < Fintype.card V := by rw [hG.card_eq]; omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hv
  have hMpos : 0 < (nonNeighborFinset G u).card := by
    rw [card_nonNeighborFinset, hG.card_eq, hG.degree_eq u]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hMpos
  rw [mem_nonNeighborFinset] at hw
  have hsub : G.commonNeighborFinset u w ⊆ G.neighborFinset u := Finset.inter_subset_left
  calc mu = (G.commonNeighborFinset u w).card :=
        (hG.card_commonNeighborFinset_not_adj hw.1.symm hw.2).symm
    _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
    _ = k := hG.degree_eq u

/-- In any strongly regular graph with `0 < v` and `0 < k`, there exists an adjacent pair,
hence `lam + 1 ≤ k`. -/
lemma srg_lam_lt_k {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hv : 0 < v) (hk : 0 < k) :
    lam + 1 ≤ k := by
  have hcard : 0 < Fintype.card V := by rw [hG.card_eq]; exact hv
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hcard
  have hNpos : 0 < (G.neighborFinset u).card := by
    rw [← SimpleGraph.degree, hG.degree_eq u]; exact hk
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hNpos
  have hua : G.Adj u a := G.mem_neighborFinset.mp ha
  have hdeg := degree_eq_one_add_common_add_nonNeighbors G hua
  rw [hG.degree_eq a, hG.card_commonNeighborFinset_adj hua] at hdeg
  omega

/-- Every `λ = 1` graph has even degrees because the induced subgraph on every neighborhood `N(u)`
is 1-regular (a perfect matching). -/
lemma even_degree_of_common_adj_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlam : ∀ u w : V, G.Adj u w → (G.commonNeighborFinset u w).card = 1) (u : V) :
    Even (G.degree u) := by
  let H := G.induce (fun x : V => x ∈ G.neighborFinset u)
  have hdegH : ∀ x : {x : V // x ∈ G.neighborFinset u}, H.degree x = 1 := by
    intro x
    have hbij : H.degree x = (G.commonNeighborFinset u x.1).card := by
      unfold SimpleGraph.degree
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rw [SimpleGraph.mem_commonNeighborFinset]
        exact ⟨G.mem_neighborFinset.mp y.2, hy⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro z hz
        rw [SimpleGraph.mem_commonNeighborFinset] at hz
        refine ⟨⟨z, G.mem_neighborFinset.mpr hz.1⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hz.2
    rw [hbij]
    exact hlam u x.1 (G.mem_neighborFinset.mp x.2)
  have hsum := sum_degree_eq_two_mul_card_edgeFinset H
  have hsum1 : ∑ x : {x : V // x ∈ G.neighborFinset u}, H.degree x = G.degree u := by
    rw [Finset.sum_congr rfl fun x _ => hdegH x]
    simp [SimpleGraph.degree]
  rw [hsum1] at hsum
  exact ⟨H.edgeFinset.card, by omega⟩

end LocalCounting

section AdjacencyEquation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entry `(u, w)` of `A * A` counts the common neighbors of `u` and `w` (or `G.degree u` when
`u = w`). -/
lemma adjMatrix_mul_adjMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) :
    ((G.adjMatrix ℝ) * (G.adjMatrix ℝ)) u w = ((G.commonNeighborFinset u w).card : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ x : V,
      G.adjMatrix ℝ u x * G.adjMatrix ℝ x w =
        if x ∈ G.commonNeighborFinset u w then (1 : ℝ) else 0 := by
    intro x
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_commonNeighborFinset, G.adj_comm x w]
    by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj w x <;> simp [h1, h2]
  simp_rw [hterm, Finset.sum_boole]
  congr 2
  ext x
  simp [SimpleGraph.mem_commonNeighborFinset]

/-- **Exact SRG adjacency-matrix quadratic identity:**
`A * A + (mu - lam) • A + (mu - k) • 1 = mu • J` where `J` is the all-ones matrix. -/
theorem srg_adj_sq {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) :
    let A := G.adjMatrix ℝ
    A * A + ((mu : ℝ) - (lam : ℝ)) • A + ((mu : ℝ) - (k : ℝ)) • (1 : Matrix V V ℝ) =
      (mu : ℝ) • Matrix.of (fun _ _ => (1 : ℝ)) := by
  intro A
  dsimp only [A]
  ext u w
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    adjMatrix_mul_adjMatrix_apply, SimpleGraph.adjMatrix_apply, Matrix.one_apply]
  by_cases huw_eq : u = w
  · subst huw_eq
    have hcomm : G.commonNeighborFinset u u = G.neighborFinset u := Finset.inter_self _
    rw [hcomm, ← SimpleGraph.degree, hG.degree_eq u]
    simp [G.not_adj_self]
  · by_cases hadj : G.Adj u w
    · rw [hG.card_commonNeighborFinset_adj hadj]
      simp [huw_eq, hadj]
    · rw [hG.card_commonNeighborFinset_not_adj huw_eq hadj]
      simp [huw_eq, hadj]

/-- The all-ones vector is a `k`-eigenvector of the adjacency matrix of any `k`-regular graph. -/
theorem srg_adj_mulVec_ones {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) :
    (G.adjMatrix ℝ) *ᵥ (fun _ => (1 : ℝ)) = (k : ℝ) • (fun _ => (1 : ℝ)) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
    mul_one, Finset.sum_boole]
  change ((G.neighborFinset u).card : ℝ) = (k : ℝ)
  rw [← SimpleGraph.degree, hG.degree_eq u]

/-- On the orthogonal complement `1^⊥ = {x : V → ℝ | ∑ i, x i = 0}`, the adjacency matrix
satisfies `A^2 x + (mu - lam) A x + (mu - k) x = 0`. -/
theorem srg_adj_quadratic_on_orth {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) {x : V → ℝ} (hx : ∑ i : V, x i = 0) :
    let A := G.adjMatrix ℝ
    A *ᵥ (A *ᵥ x) + ((mu : ℝ) - (lam : ℝ)) • (A *ᵥ x) + ((mu : ℝ) - (k : ℝ)) • x = 0 := by
  intro A
  dsimp only [A]
  have hJ : (Matrix.of (fun _ _ : V => (1 : ℝ))) *ᵥ x = 0 := by
    ext u
    simp [Matrix.mulVec, dotProduct, hx]
  have hsq := congrArg (fun M : Matrix V V ℝ => M *ᵥ x) (srg_adj_sq hG)
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJ, smul_zero] at hsq
  rw [← Matrix.mulVec_mulVec] at hsq
  exact hsq

end AdjacencyEquation

section SpectralTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The real adjacency matrix of any simple graph is Hermitian. -/
lemma adjMatrix_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  ext u v
  simp [Matrix.conjTranspose_apply, G.adj_comm]

/-- Elementary number-theoretic helper: if `m > 0` and `m^2 * n = p^2` in `ℕ`, then `n` is a
perfect square. -/
lemma exists_sq_of_sq_mul_eq_sq {m n p : ℕ} (hm : 0 < m) (h : m ^ 2 * n = p ^ 2) :
    ∃ d : ℕ, d * d = n := by
  let g := Nat.gcd m p
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p hm
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_left m p
  obtain ⟨p', hp'⟩ := Nat.gcd_dvd_right m p
  have hcop : Nat.Coprime m' p' := by
    have hgcd := Nat.gcd_mul_left g m' p'
    rw [← hm', ← hp'] at hgcd
    have h1 : g * 1 = g * Nat.gcd m' p' := by simpa [g] using hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1 |>.symm
  have hred : m' ^ 2 * n = p' ^ 2 := by
    have hmul : g ^ 2 * (m' ^ 2 * n) = g ^ 2 * p' ^ 2 := by
      calc g ^ 2 * (m' ^ 2 * n) = (g * m') ^ 2 * n := by ring
        _ = m ^ 2 * n := by rw [← hm']
        _ = p ^ 2 := h
        _ = (g * p') ^ 2 := by rw [hp']
        _ = g ^ 2 * p' ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hdvd : m' ∣ p' ^ 2 := ⟨m' * n, by linarith [hred]⟩
  have hcop2 : Nat.Coprime m' (p' ^ 2) := hcop.pow_right 2
  have hm'_eq_one : m' = 1 := Nat.eq_one_of_dvd_one (hcop2.dvd_of_dvd_mul_left (by simpa using hdvd))
  refine ⟨p', ?_⟩
  rw [hm'_eq_one, one_pow, one_mul] at hred
  linarith [sq p', hred]

/-- **General SRG Spectral Decomposition:**
For any non-complete connected strongly regular graph `srg(v, k, lam, mu)` (`0 < mu`, `k + 1 < v`),
with discriminant `Δ = (lam - mu)^2 + 4 * (k - mu) > 0` and roots
`r = ((lam - mu) + √Δ) / 2`, `s = ((lam - mu) - √Δ) / 2`:
1. Every eigenvalue of `G.adjMatrix ℝ` belongs to `{k, r, s}`, and `k, r, s` are pairwise distinct.
2. `k` has exact multiplicity `1`.
3. The multiplicities `f` of `r` and `g` of `s` satisfy:
   - `f + g = v - 1`,
   - `(k : ℝ) + f * r + g * s = 0`,
   - `(k : ℝ)^2 + f * r^2 + g * s^2 = v * k`. -/
theorem srg_spectral_decomp {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hmu : 0 < mu) (hkv : k + 1 < v) :
    let hA := adjMatrix_isHermitian G
    let Δ : ℝ := ((lam : ℝ) - (mu : ℝ)) ^ 2 + 4 * ((k : ℝ) - (mu : ℝ))
    let r : ℝ := ((lam : ℝ) - (mu : ℝ) + Real.sqrt Δ) / 2
    let s : ℝ := ((lam : ℝ) - (mu : ℝ) - Real.sqrt Δ) / 2
    let mult := fun val : ℝ => (Finset.univ.filter (fun i : V => hA.eigenvalues i = val)).card
    0 < Δ ∧ s < r ∧ r ≠ (k : ℝ) ∧ s ≠ (k : ℝ) ∧
    (∀ i : V, hA.eigenvalues i = (k : ℝ) ∨ hA.eigenvalues i = r ∨ hA.eigenvalues i = s) ∧
    mult (k : ℝ) = 1 ∧
    mult r + mult s = v - 1 ∧
    (k : ℝ) + (mult r : ℝ) * r + (mult s : ℝ) * s = 0 ∧
    (k : ℝ) ^ 2 + (mult r : ℝ) * r ^ 2 + (mult s : ℝ) * s ^ 2 = (v : ℝ) * (k : ℝ) := by
  intro hA Δ r s mult
  have hv_pos : 0 < v := by omega
  have hmu_le_k : mu ≤ k := srg_mu_le_k hG hkv
  have hk_pos : 0 < k := by omega
  have hlam_lt_k : lam + 1 ≤ k := srg_lam_lt_k hG hv_pos hk_pos
  -- Step 1: Positivity of discriminant Δ and distinctness of roots r, s, k.
  have hΔ_pos : 0 < Δ := by
    by_cases hkm : mu < k
    · have h1 : (0 : ℝ) < (k : ℝ) - (mu : ℝ) := by
        have : (mu : ℝ) < (k : ℝ) := by exact_mod_cast hkm
        linarith
      have h2 : (0 : ℝ) ≤ ((lam : ℝ) - (mu : ℝ)) ^ 2 := sq_nonneg _
      dsimp only [Δ]; linarith
    · have hk_eq_mu : k = mu := by omega
      have hlam_lt_mu : (lam : ℝ) < (mu : ℝ) := by
        have : lam < mu := by omega
        exact_mod_cast this
      have h1 : (0 : ℝ) < ((lam : ℝ) - (mu : ℝ)) ^ 2 := sq_pos_of_ne_zero (by linarith)
      dsimp only [Δ]
      rw [hk_eq_mu]; linarith
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hsqrt_sq : (Real.sqrt Δ) ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hsr : s < r := by dsimp only [r, s]; linarith
  have hparam_nat : k * (k - lam - 1) = mu * (v - k - 1) := srg_param_eq hG hv_pos
  have hparam_real :
      (k : ℝ) * ((k : ℝ) - (lam : ℝ) - 1) = (mu : ℝ) * ((v : ℝ) - (k : ℝ) - 1) := by
    have h1 : ((k * (k - lam - 1) : ℕ) : ℝ) = ((mu * (v - k - 1) : ℕ) : ℝ) := by
      exact_mod_cast hparam_nat
    push_cast [Nat.cast_sub (by omega : 1 ≤ k - lam), Nat.cast_sub (by omega : lam ≤ k),
      Nat.cast_sub (by omega : 1 ≤ v - k), Nat.cast_sub (by omega : k ≤ v)] at h1
    linarith
  have hk_quad : (k : ℝ) ^ 2 + ((mu : ℝ) - (lam : ℝ)) * (k : ℝ) + ((mu : ℝ) - (k : ℝ)) =
      (mu : ℝ) * (v : ℝ) := by
    linarith
  have hmu_v_pos : (0 : ℝ) < (mu : ℝ) * (v : ℝ) := by positivity
  have hquad_root : ∀ t : ℝ,
      t ^ 2 + ((mu : ℝ) - (lam : ℝ)) * t + ((mu : ℝ) - (k : ℝ)) = 0 ↔ t = r ∨ t = s := by
    intro t
    have hfac : t ^ 2 + ((mu : ℝ) - (lam : ℝ)) * t + ((mu : ℝ) - (k : ℝ)) =
        (t - r) * (t - s) := by
      dsimp only [r, s]
      nlinarith [hsqrt_sq]
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hrk : r ≠ (k : ℝ) := by
    intro h
    have h0 := (hquad_root r).mpr (Or.inl rfl)
    rw [h, hk_quad] at h0
    linarith
  have hsk : s ≠ (k : ℝ) := by
    intro h
    have h0 := (hquad_root s).mpr (Or.inr rfl)
    rw [h, hk_quad] at h0
    linarith
  -- Step 2: Analyze eigenvectors `e_i` of `A = G.adjMatrix ℝ`.
  let A := G.adjMatrix ℝ
  let onesV : V → ℝ := fun _ => 1
  have hA_ones : A *ᵥ onesV = (k : ℝ) • onesV := srg_adj_mulVec_ones hG
  have heig_sum : ∀ i : V, (hA.eigenvalues i - (k : ℝ)) * (∑ u : V, (hA.eigenvectorBasis i) u) = 0 := by
    intro i
    let e : V → ℝ := ⇑(hA.eigenvectorBasis i)
    have hAe : A *ᵥ e = (hA.eigenvalues i) • e := hA.mulVec_eigenvectorBasis i
    have hdot1 : onesV ⬝ᵥ (A *ᵥ e) = (hA.eigenvalues i) * (∑ u : V, e u) := by
      rw [hAe, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, onesV]
    have hdot2 : onesV ⬝ᵥ (A *ᵥ e) = (k : ℝ) * (∑ u : V, e u) := by
      have hsym : Aᵀ = A := G.adjMatrix_isSymm ℝ
      rw [Matrix.dotProduct_mulVec, ← hsym, Matrix.vecMul_transpose, hA_ones,
        smul_dotProduct, smul_eq_mul]
      simp [dotProduct, onesV]
    linarith
  have horth_quad : ∀ {w : V → ℝ} {t : ℝ},
      A *ᵥ w = t • w → (∑ u : V, w u = 0) → w ≠ 0 →
      t ^ 2 + ((mu : ℝ) - (lam : ℝ)) * t + ((mu : ℝ) - (k : ℝ)) = 0 := by
    intro w t hAw hsum hw_ne
    have hq := srg_adj_quadratic_on_orth hG hsum
    dsimp only at hq
    rw [hAw, Matrix.mulVec_smul, hAw, smul_smul] at hq
    have hcomb : (t ^ 2 + ((mu : ℝ) - (lam : ℝ)) * t + ((mu : ℝ) - (k : ℝ))) • w = 0 := by
      ext u
      have hu := congrFun hq u
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hu ⊢
      linarith
    rcases smul_eq_zero.mp hcomb with hcoeff | hzero
    · exact hcoeff
    · exact (hw_ne hzero).elim
  have heig_ne_zero : ∀ i : V, (⇑(hA.eigenvectorBasis i) : V → ℝ) ≠ 0 := by
    intro i h0
    have hne := hA.eigenvectorBasis.orthonormal.ne_zero i
    apply hne
    ext u
    exact congrFun h0 u
  have heig_in : ∀ i : V,
      hA.eigenvalues i = (k : ℝ) ∨ hA.eigenvalues i = r ∨ hA.eigenvalues i = s := by
    intro i
    by_cases hik : hA.eigenvalues i = (k : ℝ)
    · exact Or.inl hik
    · right
      have hsum0 : ∑ u : V, (hA.eigenvectorBasis i) u = 0 := by
        have h := heig_sum i
        rcases mul_eq_zero.mp h with h1 | h2
        · exact (hik (sub_eq_zero.mp h1)).elim
        · exact h2
      exact (hquad_root _).mp (horth_quad (hA.mulVec_eigenvectorBasis i) hsum0 (heig_ne_zero i))
  -- Step 3: Exact multiplicity 1 for eigenvalue `k`.
  have huniq_k : ∀ i j : V, hA.eigenvalues i = (k : ℝ) → hA.eigenvalues j = (k : ℝ) → i = j := by
    intro i j hi hj
    by_contra hij
    let ei : V → ℝ := ⇑(hA.eigenvectorBasis i)
    let ej : V → ℝ := ⇑(hA.eigenvectorBasis j)
    let si : ℝ := ∑ u : V, ei u
    let sj : ℝ := ∑ u : V, ej u
    let w : V → ℝ := sj • ei - si • ej
    have hAw : A *ᵥ w = (k : ℝ) • w := by
      dsimp only [w]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hA.mulVec_eigenvectorBasis i, hA.mulVec_eigenvectorBasis j, hi, hj, smul_sub,
        smul_comm sj (k : ℝ) ei, smul_comm si (k : ℝ) ej]
    have hsum_w : ∑ u : V, w u = 0 := by
      dsimp only [w, si, sj]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hw_zero : w = 0 := by
      by_contra hw_ne
      have h0 := horth_quad hAw hsum_w hw_ne
      rw [hk_quad] at h0
      linarith
    have horth_ij : ej ⬝ᵥ ei = 0 := by
      have h : inner ℝ (hA.eigenvectorBasis j) (hA.eigenvectorBasis i) = 0 :=
        hA.eigenvectorBasis.orthonormal.2 (Ne.symm hij)
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [ej, ei, dotProduct_comm] using h
    have hnorm_i : ei ⬝ᵥ ei = 1 := by
      have h := hA.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
      simpa [ei] using hsq
    have hsj_zero : sj = 0 := by
      have hdot : w ⬝ᵥ ei = 0 := by rw [hw_zero, zero_dotProduct]
      dsimp only [w] at hdot
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, hnorm_i, horth_ij,
        smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_zero] at hdot
      exact hdot
    have hAej : A *ᵥ ej = (k : ℝ) • ej := by
      rw [← hj]
      exact hA.mulVec_eigenvectorBasis j
    have hj_quad := horth_quad hAej hsj_zero (heig_ne_zero j)
    rw [hk_quad] at hj_quad
    linarith
  have hexists_k : ∃ i : V, hA.eigenvalues i = (k : ℝ) := by
    by_contra hnone
    push Not at hnone
    let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 onesV
    have hinner_zero : ∀ i : V, inner ℝ (hA.eigenvectorBasis i) onesE = 0 := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hsum0 : ∑ u : V, (hA.eigenvectorBasis i) u = 0 := by
        have h := heig_sum i
        rcases mul_eq_zero.mp h with h1 | h2
        · exact (hnone i (sub_eq_zero.mp h1)).elim
        · exact h2
      simpa [onesE, onesV, dotProduct] using hsum0
    have hones_zero : onesE = 0 := by
      rw [← hA.eigenvectorBasis.sum_repr' onesE]
      simp [hinner_zero]
    have hcard_pos : 0 < Fintype.card V := by rw [hG.card_eq]; exact hv_pos
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp hcard_pos
    have hu : (onesE : V → ℝ) u = 0 := by rw [hones_zero]; rfl
    simp [onesE, onesV] at hu
  obtain ⟨i₀, hi₀⟩ := hexists_k
  have hmult_k : mult (k : ℝ) = 1 := by
    have hfilt : Finset.univ.filter (fun i : V => hA.eigenvalues i = (k : ℝ)) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hi => huniq_k i i₀ hi hi₀, fun h => h ▸ hi₀⟩
    dsimp only [mult]
    rw [hfilt, Finset.card_singleton]
  -- Step 4: Partition of eigenvalues and trace identities.
  let Sk := Finset.univ.filter (fun i : V => hA.eigenvalues i = (k : ℝ))
  let Sr := Finset.univ.filter (fun i : V => hA.eigenvalues i = r)
  let Ss := Finset.univ.filter (fun i : V => hA.eigenvalues i = s)
  have hdisj_kr : Disjoint Sk Sr := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Sk, Sr, Finset.mem_filter] at h1 h2
    exact hrk (h2.2.symm.trans h1.2)
  have hdisj_ks : Disjoint Sk Ss := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Sk, Ss, Finset.mem_filter] at h1 h2
    exact hsk (h2.2.symm.trans h1.2)
  have hdisj_rs : Disjoint Sr Ss := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Sr, Ss, Finset.mem_filter] at h1 h2
    linarith [h1.2, h2.2]
  have hunion : Sk ∪ (Sr ∪ Ss) = Finset.univ := by
    ext i
    simp only [Sk, Sr, Ss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact heig_in i
  have hcard_sum : mult (k : ℝ) + (mult r + mult s) = v := by
    have hc : (Sk ∪ (Sr ∪ Ss)).card = Fintype.card V := by rw [hunion, Finset.card_univ]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_kr, hdisj_ks⟩),
      Finset.card_union_of_disjoint hdisj_rs, hG.card_eq] at hc
    exact hc
  have hfg_sum : mult r + mult s = v - 1 := by omega
  have htrace0 : Matrix.trace A = 0 := by
    simp [Matrix.trace, Matrix.diag, A, G.not_adj_self]
  have hsum_eig : ∑ i : V, hA.eigenvalues i = 0 := by
    have htr := hA.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    dsimp only [A] at htrace0
    linarith
  have htrace_eq : (k : ℝ) + (mult r : ℝ) * r + (mult s : ℝ) * s = 0 := by
    have hsplit : ∑ i : V, hA.eigenvalues i =
        (∑ i ∈ Sk, hA.eigenvalues i) + ((∑ i ∈ Sr, hA.eigenvalues i) + ∑ i ∈ Ss, hA.eigenvalues i) := by
      rw [← Finset.sum_union hdisj_rs,
        ← Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_kr, hdisj_ks⟩), hunion]
    have hSk : ∑ i ∈ Sk, hA.eigenvalues i = (k : ℝ) := by
      have : ∑ i ∈ Sk, hA.eigenvalues i = ∑ _i ∈ Sk, (k : ℝ) :=
        Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      rw [this, Finset.sum_const, nsmul_eq_mul]
      have hcardSk : Sk.card = 1 := hmult_k
      rw [hcardSk]; simp
    have hSr : ∑ i ∈ Sr, hA.eigenvalues i = (mult r : ℝ) * r := by
      have : ∑ i ∈ Sr, hA.eigenvalues i = ∑ _i ∈ Sr, r :=
        Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      rw [this, Finset.sum_const, nsmul_eq_mul]
    have hSs : ∑ i ∈ Ss, hA.eigenvalues i = (mult s : ℝ) * s := by
      have : ∑ i ∈ Ss, hA.eigenvalues i = ∑ _i ∈ Ss, s :=
        Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      rw [this, Finset.sum_const, nsmul_eq_mul]
    rw [hSk, hSr, hSs] at hsplit
    linarith
  -- Step 5: Squared trace identity from the quadratic equation and `srg_param_eq`.
  have hr_sq : r ^ 2 = ((lam : ℝ) - (mu : ℝ)) * r + ((k : ℝ) - (mu : ℝ)) := by
    linarith [(hquad_root r).mpr (Or.inl rfl)]
  have hs_sq : s ^ 2 = ((lam : ℝ) - (mu : ℝ)) * s + ((k : ℝ) - (mu : ℝ)) := by
    linarith [(hquad_root s).mpr (Or.inr rfl)]
  have hfg_real : (mult r : ℝ) + (mult s : ℝ) = (v : ℝ) - 1 := by
    have h1 : ((mult r + mult s : ℕ) : ℝ) = ((v - 1 : ℕ) : ℝ) := by exact_mod_cast hfg_sum
    push_cast [Nat.cast_sub (by omega : 1 ≤ v)] at h1
    exact h1
  have hsq_trace :
      (k : ℝ) ^ 2 + (mult r : ℝ) * r ^ 2 + (mult s : ℝ) * s ^ 2 = (v : ℝ) * (k : ℝ) := by
    rw [hr_sq, hs_sq]
    nlinarith [htrace_eq, hfg_real, hparam_real]
  exact ⟨hΔ_pos, hsr, hrk, hsk, heig_in, hmult_k, hfg_sum, htrace_eq, hsq_trace⟩

/-- **SRG Integrality / Rationality Condition:**
In any connected non-complete strongly regular graph `srg(v, k, lam, mu)` (`0 < mu`, `k + 1 < v`),
let `f, g` be the multiplicities of the non-principal eigenvalues `r, s`.
If `f ≠ g`, then:
1. The integer discriminant `Δ_nat = |lam - mu|^2 + 4 * (k - mu)` is a perfect square `d^2`
   (with `d > 0`),
2. `r` and `s` are integers: `∃ r_int s_int : ℤ, r = r_int ∧ s = s_int ∧ r_int + s_int = lam - mu ∧
   r_int * s_int = mu - k`,
3. The exact integer trace equation `(k : ℤ) + f * r_int + g * s_int = 0` holds, and
4. `(d : ℤ) * ((f : ℤ) - (g : ℤ)) = -(2 * (k : ℤ) + ((v : ℤ) - 1) * ((lam : ℤ) - (mu : ℤ)))`. -/
theorem srg_multiplicity_integrality {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hmu : 0 < mu) (hkv : k + 1 < v) :
    let hA := adjMatrix_isHermitian G
    let Δ : ℝ := ((lam : ℝ) - (mu : ℝ)) ^ 2 + 4 * ((k : ℝ) - (mu : ℝ))
    let r : ℝ := ((lam : ℝ) - (mu : ℝ) + Real.sqrt Δ) / 2
    let s : ℝ := ((lam : ℝ) - (mu : ℝ) - Real.sqrt Δ) / 2
    let f : ℕ := (Finset.univ.filter (fun i : V => hA.eigenvalues i = r)).card
    let g : ℕ := (Finset.univ.filter (fun i : V => hA.eigenvalues i = s)).card
    f ≠ g →
    ∃ (d : ℕ) (r_int s_int : ℤ),
      0 < d ∧
      d * d = ((lam : ℤ) - (mu : ℤ)).natAbs ^ 2 + 4 * (k - mu) ∧
      r = (r_int : ℝ) ∧
      s = (s_int : ℝ) ∧
      r_int + s_int = (lam : ℤ) - (mu : ℤ) ∧
      r_int * s_int = (mu : ℤ) - (k : ℤ) ∧
      (k : ℤ) + (f : ℤ) * r_int + (g : ℤ) * s_int = 0 ∧
      (d : ℤ) * ((f : ℤ) - (g : ℤ)) =
        -(2 * (k : ℤ) + ((v : ℤ) - 1) * ((lam : ℤ) - (mu : ℤ))) := by
  intro hA Δ r s f g hfg_ne
  obtain ⟨hΔ_pos, _, _, _, _, _, hfg_sum, htrace_eq, _⟩ := srg_spectral_decomp hG hmu hkv
  have hmu_le_k : mu ≤ k := srg_mu_le_k hG hkv
  let Δ_nat : ℕ := ((lam : ℤ) - (mu : ℤ)).natAbs ^ 2 + 4 * (k - mu)
  have hΔ_eq : (Δ_nat : ℝ) = Δ := by
    dsimp only [Δ_nat, Δ]
    have habs : ((((lam : ℤ) - (mu : ℤ)).natAbs : ℝ)) ^ 2 = ((lam : ℝ) - (mu : ℝ)) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]
      push_cast; rfl
    push_cast [Nat.cast_sub hmu_le_k]
    linarith
  have hfg_sum' : f + g = v - 1 := hfg_sum
  have htrace_eq' : (k : ℝ) + (f : ℝ) * r + (g : ℝ) * s = 0 := htrace_eq
  have hfg_real : (f : ℝ) + (g : ℝ) = (v : ℝ) - 1 := by
    have h1 : ((f + g : ℕ) : ℝ) = ((v - 1 : ℕ) : ℝ) := by exact_mod_cast hfg_sum'
    push_cast [Nat.cast_sub (by omega : 1 ≤ v)] at h1
    exact h1
  let a : ℤ := (f : ℤ) - (g : ℤ)
  let b : ℤ := -(2 * (k : ℤ) + ((v : ℤ) - 1) * ((lam : ℤ) - (mu : ℤ)))
  have ha_ne : a ≠ 0 := by dsimp only [a]; omega
  have hab_real : (a : ℝ) * Real.sqrt Δ = (b : ℝ) := by
    dsimp only [a, b, r, s] at htrace_eq' ⊢
    push_cast
    nlinarith [htrace_eq', hfg_real]
  have hsq_real : ((a.natAbs ^ 2 * Δ_nat : ℕ) : ℝ) = ((b.natAbs ^ 2 : ℕ) : ℝ) := by
    have hsq1 : (a : ℝ) ^ 2 * Δ = (b : ℝ) ^ 2 := by
      have := congrArg (fun x : ℝ => x ^ 2) hab_real
      rw [mul_pow, Real.sq_sqrt hΔ_pos.le] at this
      exact this
    have ha_abs : ((a.natAbs : ℝ)) ^ 2 = (a : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]
      push_cast; rfl
    have hb_abs : ((b.natAbs : ℝ)) ^ 2 = (b : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]
      push_cast; rfl
    push_cast
    rw [ha_abs, hb_abs, hΔ_eq]
    exact hsq1
  have hsq_nat : a.natAbs ^ 2 * Δ_nat = b.natAbs ^ 2 := by exact_mod_cast hsq_real
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha_ne
  obtain ⟨d, hd⟩ := exists_sq_of_sq_mul_eq_sq ha_pos hsq_nat
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq0 : d = 0 := by omega
    rw [hd_eq0, zero_mul] at hd
    have : Δ = 0 := by rw [← hΔ_eq, ← hd]; simp
    linarith
  have hsqrt_eq : Real.sqrt Δ = (d : ℝ) := by
    rw [← hΔ_eq, ← hd]
    push_cast
    rw [← sq, Real.sqrt_sq (by positivity)]
  have hd_int_sq : (d : ℤ) ^ 2 = ((lam : ℤ) - (mu : ℤ)) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ)) := by
    have h1 : ((d * d : ℕ) : ℤ) = (Δ_nat : ℤ) := by exact_mod_cast hd
    dsimp only [Δ_nat] at h1
    push_cast [Int.ofNat_sub hmu_le_k] at h1
    have h2 : |((lam : ℤ) - (mu : ℤ))| ^ 2 = ((lam : ℤ) - (mu : ℤ)) ^ 2 := sq_abs _
    nlinarith
  -- Parity: `d` and `lam - mu` have the same parity, so `(lam - mu ± d)` are even.
  have hparity : (2 : ℤ) ∣ ((lam : ℤ) - (mu : ℤ) + (d : ℤ)) := by
    set u : ℤ := (lam : ℤ) - (mu : ℤ) + (d : ℤ)
    have hu_sq : u ^ 2 = 2 * (u * (d : ℤ) - 2 * ((k : ℤ) - (mu : ℤ))) := by
      dsimp only [u]
      linarith [hd_int_sq]
    refine ⟨u / 2, ?_⟩
    have hdiv : u = 2 * (u / 2) + u % 2 := by omega
    rcases Int.emod_two_eq_zero_or_one u with h0 | h1
    · omega
    · exfalso
      set q : ℤ := u / 2
      have huq : u = 2 * q + 1 := by omega
      have hcontra : (2 * q + 1) ^ 2 = 2 * (u * (d : ℤ) - 2 * ((k : ℤ) - (mu : ℤ))) := by
        rw [← huq]; exact hu_sq
      have : (2 * q + 1) ^ 2 = 2 * (2 * q ^ 2 + 2 * q) + 1 := by ring
      omega
  obtain ⟨r_int, hr_int⟩ := hparity
  let s_int : ℤ := r_int - (d : ℤ)
  have hs_int : (lam : ℤ) - (mu : ℤ) - (d : ℤ) = 2 * s_int := by dsimp only [s_int]; omega
  have hr_eq : r = (r_int : ℝ) := by
    dsimp only [r]
    rw [hsqrt_eq]
    have h1 : ((lam : ℝ) - (mu : ℝ) + (d : ℝ)) = 2 * (r_int : ℝ) := by exact_mod_cast hr_int
    linarith
  have hs_eq : s = (s_int : ℝ) := by
    dsimp only [s]
    rw [hsqrt_eq]
    have h1 : ((lam : ℝ) - (mu : ℝ) - (d : ℝ)) = 2 * (s_int : ℝ) := by exact_mod_cast hs_int
    linarith
  have hrs_add : r_int + s_int = (lam : ℤ) - (mu : ℤ) := by omega
  have hrs_mul : r_int * s_int = (mu : ℤ) - (k : ℤ) := by nlinarith [hr_int, hs_int, hd_int_sq]
  have htrace_int : (k : ℤ) + (f : ℤ) * r_int + (g : ℤ) * s_int = 0 := by
    have h1 : ((k : ℤ) + (f : ℤ) * r_int + (g : ℤ) * s_int : ℝ) = 0 := by
      push_cast; rw [← hr_eq, ← hs_eq]; exact htrace_eq'
    exact_mod_cast h1
  have hdiv_int : (d : ℤ) * ((f : ℤ) - (g : ℤ)) =
      -(2 * (k : ℤ) + ((v : ℤ) - 1) * ((lam : ℤ) - (mu : ℤ))) := by
    have h1 : (((d : ℤ) * a : ℤ) : ℝ) = (b : ℝ) := by
      push_cast; rw [mul_comm, ← hsqrt_eq]; exact hab_real
    change (d : ℤ) * a = b
    exact_mod_cast h1
  exact ⟨d, r_int, s_int, hd_pos, hd, hr_eq, hs_eq, hrs_add, hrs_mul, htrace_int, hdiv_int⟩

/-- **Reusable non-existence criterion for SRG parameters:**
Whenever `0 < mu`, `k + 1 < v`, and there is NO integer pair `(f, g)` with `f + g = v - 1`
satisfying either the conference-graph case (`f = g` and `2 * k + (v - 1) * (lam - mu) = 0`)
or the integral-eigenvalue case (`∃ d : ℕ, d * d = |lam - mu|^2 + 4 * (k - mu)` and
`d * (f - g) = -(2 * k + (v - 1) * (lam - mu))`), no `srg(v, k, lam, mu)` exists! -/
theorem srg_impossible_of_spectral_obstruction {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k lam mu : ℕ} (hG : IsStronglyRegular G v k lam mu) (hmu : 0 < mu) (hkv : k + 1 < v)
    (hno_conf : ¬ (2 ∣ (v - 1) ∧ 2 * (k : ℤ) + ((v : ℤ) - 1) * ((lam : ℤ) - (mu : ℤ)) = 0))
    (hno_int : ∀ (d : ℕ) (f g : ℕ),
      0 < d →
      d * d = ((lam : ℤ) - (mu : ℤ)).natAbs ^ 2 + 4 * (k - mu) →
      f + g = v - 1 →
      (d : ℤ) * ((f : ℤ) - (g : ℤ)) = -(2 * (k : ℤ) + ((v : ℤ) - 1) * ((lam : ℤ) - (mu : ℤ))) →
      False) : False := by
  let hA := adjMatrix_isHermitian G
  let Δ : ℝ := ((lam : ℝ) - (mu : ℝ)) ^ 2 + 4 * ((k : ℝ) - (mu : ℝ))
  let r : ℝ := ((lam : ℝ) - (mu : ℝ) + Real.sqrt Δ) / 2
  let s : ℝ := ((lam : ℝ) - (mu : ℝ) - Real.sqrt Δ) / 2
  let f : ℕ := (Finset.univ.filter (fun i : V => hA.eigenvalues i = r)).card
  let g : ℕ := (Finset.univ.filter (fun i : V => hA.eigenvalues i = s)).card
  obtain ⟨_, _, _, _, _, _, hfg_sum, htrace_eq, _⟩ := srg_spectral_decomp hG hmu hkv
  have hfg_sum' : f + g = v - 1 := hfg_sum
  have htrace_eq' : (k : ℝ) + (f : ℝ) * r + (g : ℝ) * s = 0 := htrace_eq
  by_cases hfg : f = g
  · apply hno_conf
    refine ⟨⟨f, by omega⟩, ?_⟩
    have hfg_real : (f : ℝ) + (g : ℝ) = (v : ℝ) - 1 := by
      have h1 : ((f + g : ℕ) : ℝ) = ((v - 1 : ℕ) : ℝ) := by exact_mod_cast hfg_sum'
      push_cast [Nat.cast_sub (by omega : 1 ≤ v)] at h1
      exact h1
    have h0 : (2 * (k : ℝ) + ((v : ℝ) - 1) * ((lam : ℝ) - (mu : ℝ))) = 0 := by
      have hf_eq_g : (f : ℝ) = (g : ℝ) := by exact_mod_cast hfg
      dsimp only [r, s] at htrace_eq'
      nlinarith [htrace_eq', hfg_real, hf_eq_g]
    exact_mod_cast h0
  · obtain ⟨d, _, _, hd_pos, hd_sq, _, _, _, _, _, hdiv⟩ :=
      srg_multiplicity_integrality hG hmu hkv hfg
    exact hno_int d f g hd_pos hd_sq hfg_sum' hdiv

end SpectralTheory

section Conway99Specialization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Conway's 99-graph minimal polynomial on `1^⊥`:**
For every vector `x : V → ℝ` with `∑ i, x i = 0`, `(A - 3 • 1) *ᵥ ((A + 4 • 1) *ᵥ x) = 0`. -/
theorem conway99_minpoly_on_orth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {x : V → ℝ} (hx : ∑ i : V, x i = 0) :
    let A := G.adjMatrix ℝ
    (A - (3 : ℝ) • (1 : Matrix V V ℝ)) *ᵥ ((A + (4 : ℝ) • (1 : Matrix V V ℝ)) *ᵥ x) = 0 := by
  intro A
  dsimp only [A]
  have hq := srg_adj_quadratic_on_orth hG hx
  dsimp only at hq
  ext u
  have hu := congrFun hq u
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hu ⊢
  have hlin : (G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ x + (4 : ℝ) • x)) u =
      (G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ x)) u + 4 * (G.adjMatrix ℝ *ᵥ x) u := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin]
  norm_num at hu
  rw [← Matrix.mulVec_mulVec] at hu
  linarith

/-- **Exact Spectrum of Conway's 99-Graph:**
Every Conway 99-graph has adjacency eigenvalues strictly in `{14, 3, -4}` with exact
multiplicities `m(14) = 1`, `m(3) = 54`, `m(-4) = 44`, satisfying:
- `1 + 54 + 44 = 99`,
- `14 + 54 * 3 + 44 * (-4) = 0`,
- `14^2 + 54 * 3^2 + 44 * (-4)^2 = 99 * 14 = 1386`. -/
theorem conway99_spectrum {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) :
    let hA := adjMatrix_isHermitian G
    let mult := fun val : ℝ => (Finset.univ.filter (fun i : V => hA.eigenvalues i = val)).card
    (∀ i : V, hA.eigenvalues i = 14 ∨ hA.eigenvalues i = 3 ∨ hA.eigenvalues i = -4) ∧
    mult 14 = 1 ∧
    mult 3 = 54 ∧
    mult (-4) = 44 ∧
    (1 + 54 + 44 = 99) ∧
    ((14 : ℤ) + 54 * 3 + 44 * (-4) = 0) ∧
    ((14 : ℤ) ^ 2 + 54 * 3 ^ 2 + 44 * (-4) ^ 2 = 99 * 14) := by
  intro hA mult
  obtain ⟨_, _, _, _, heig, hmk, hfg_sum, htrace, _⟩ :=
    srg_spectral_decomp hG (by omega : 0 < 2) (by omega : 14 + 1 < 99)
  simp only [Nat.cast_ofNat, Nat.cast_one] at heig hmk hfg_sum htrace
  have hΔ49 : ((1 : ℝ) - (2 : ℝ)) ^ 2 + 4 * ((14 : ℝ) - (2 : ℝ)) = 49 := by norm_num
  have hsqrt49 : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr3 : ((1 : ℝ) - (2 : ℝ) + Real.sqrt (((1 : ℝ) - (2 : ℝ)) ^ 2 + 4 * ((14 : ℝ) - (2 : ℝ)))) / 2 = 3 := by
    rw [hΔ49, hsqrt49]; norm_num
  have hs4 : ((1 : ℝ) - (2 : ℝ) - Real.sqrt (((1 : ℝ) - (2 : ℝ)) ^ 2 + 4 * ((14 : ℝ) - (2 : ℝ)))) / 2 = -4 := by
    rw [hΔ49, hsqrt49]; norm_num
  rw [hr3, hs4] at heig hfg_sum htrace
  have hmk14 : mult 14 = 1 := by simpa [mult] using hmk
  have hsum98 : mult 3 + mult (-4) = 98 := by simpa [mult] using hfg_sum
  have htr_real : (14 : ℝ) + (mult 3 : ℝ) * 3 + (mult (-4) : ℝ) * (-4) = 0 := by
    simpa [mult] using htrace
  have hm3 : mult 3 = 54 := by
    have hsum_r : (mult 3 : ℝ) + (mult (-4) : ℝ) = 98 := by exact_mod_cast hsum98
    have hm3_r : (mult 3 : ℝ) = 54 := by linarith
    exact_mod_cast hm3_r
  have hm4 : mult (-4) = 44 := by omega
  refine ⟨by simpa using heig, hmk14, hm3, hm4, by omega, by omega, by omega⟩

/-- Classical Krein feasibility inequalities for `srg(v, k, lam, mu)` with eigenvalues `k, r, s`. -/
def SatisfiesKreinBounds (k : ℕ) (r s : ℝ) : Prop :=
  (r + 1) * ((k : ℝ) + r + 2 * r * s) ≤ ((k : ℝ) + r) * (s + 1) ^ 2 ∧
  (s + 1) * ((k : ℝ) + s + 2 * r * s) ≤ ((k : ℝ) + s) * (r + 1) ^ 2

/-- Classical absolute bounds `v ≤ f (f + 3) / 2` and `v ≤ g (g + 3) / 2` (cleared of
denominators as `2 * v ≤ f * (f + 3)` and `2 * v ≤ g * (g + 3)`). -/
def SatisfiesAbsoluteBounds (v f g : ℕ) : Prop :=
  2 * v ≤ f * (f + 3) ∧ 2 * v ≤ g * (g + 3)

/-- Conway's 99-graph parameters `(99, 14, 1, 2)` with eigenvalues `14, 3, -4` and multiplicities
`1, 54, 44` satisfy both classical Krein bounds and both absolute bounds. -/
theorem conway99_krein_and_absolute_bounds :
    SatisfiesKreinBounds 14 3 (-4) ∧ SatisfiesAbsoluteBounds 99 54 44 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

/-- **Local Neighborhood and Global Counting Structure of Conway's 99-Graph:**
For EVERY Conway 99-graph `G`:
1. `G.edgeFinset.card = 693` and `G.triangleFinset.card = 231`.
2. For EVERY vertex `u`:
   - `|N(u)| = 14`,
   - every `v ∈ N(u)` has degree exactly `1` inside `N(u)` (so `G[N(u)]` is a perfect matching
     `7 · K_2` with `7` edges),
   - `|M(u)| = 84`,
   - every `w ∈ M(u)` has exactly `2` neighbors in `N(u)`, those two neighbors are non-adjacent,
     and `w` has exactly `12` neighbors in `M(u)`. -/
theorem conway99_local_structure {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) :
    G.edgeFinset.card = 693 ∧
    G.triangleFinset.card = 231 ∧
    ∀ u : V,
      (G.neighborFinset u).card = 14 ∧
      (∀ v ∈ G.neighborFinset u, ((G.neighborFinset u).filter (G.Adj v)).card = 1) ∧
      (G.induce (fun x : V => x ∈ G.neighborFinset u)).edgeFinset.card = 7 ∧
      (nonNeighborFinset G u).card = 84 ∧
      (∀ w ∈ nonNeighborFinset G u, ((G.neighborFinset u).filter (G.Adj w)).card = 2) ∧
      (∀ w ∈ nonNeighborFinset G u, ∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset u,
        G.Adj w a → G.Adj w b → a ≠ b → ¬ G.Adj a b) ∧
      (∀ w ∈ nonNeighborFinset G u, ((nonNeighborFinset G u).filter (G.Adj w)).card = 12) := by
  have hedges : G.edgeFinset.card = 693 := by
    have hhand := sum_degree_eq_two_mul_card_edgeFinset G
    have hsum : ∑ u : V, G.degree u = 99 * 14 := by
      simp only [hG.degree_eq, Finset.sum_const, Finset.card_univ, hG.card_eq, smul_eq_mul]
    omega
  have htri : G.triangleFinset.card = 231 := by
    have h3 := three_mul_card_triangleFinset_eq_card_edgeFinset G
      (fun u w huw => hG.card_commonNeighborFinset_adj huw)
    omega
  refine ⟨hedges, htri, fun u => ?_⟩
  have hNu : (G.neighborFinset u).card = 14 := hG.degree_eq u
  have hNdeg1 : ∀ v ∈ G.neighborFinset u, ((G.neighborFinset u).filter (G.Adj v)).card = 1 := by
    intro v hv
    rw [neighborFinset_filter_adj_eq_common]
    exact hG.card_commonNeighborFinset_adj (G.mem_neighborFinset.mp hv)
  have hNedges : (G.induce (fun x : V => x ∈ G.neighborFinset u)).edgeFinset.card = 7 := by
    let H := G.induce (fun x : V => x ∈ G.neighborFinset u)
    have hhandH := sum_degree_eq_two_mul_card_edgeFinset H
    have hdegH : ∀ x : {x : V // x ∈ G.neighborFinset u}, H.degree x = 1 := by
      intro x
      have hbij : H.degree x = ((G.neighborFinset u).filter (G.Adj x.1)).card := by
        unfold SimpleGraph.degree
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          exact Finset.mem_filter.mpr ⟨y.2, hy⟩
        · intro y₁ _ y₂ _ h
          exact Subtype.ext h
        · intro z hz
          rw [Finset.mem_filter] at hz
          exact ⟨⟨z, hz.1⟩, H.mem_neighborFinset.mpr hz.2, rfl⟩
      rw [hbij]
      exact hNdeg1 x.1 x.2
    have hsumH : ∑ x : {x : V // x ∈ G.neighborFinset u}, H.degree x = 14 := by
      rw [Finset.sum_congr rfl fun x _ => hdegH x]
      simp [hNu]
    change H.edgeFinset.card = 7
    omega
  have hMu : (nonNeighborFinset G u).card = 84 := by
    rw [card_nonNeighborFinset, hG.card_eq, hG.degree_eq u]
  have hMtoN : ∀ w ∈ nonNeighborFinset G u, ((G.neighborFinset u).filter (G.Adj w)).card = 2 := by
    intro w hw
    rw [mem_nonNeighborFinset] at hw
    rw [neighborFinset_filter_adj_eq_common]
    exact hG.card_commonNeighborFinset_not_adj hw.1.symm hw.2
  have hMnonadj : ∀ w ∈ nonNeighborFinset G u, ∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset u,
      G.Adj w a → G.Adj w b → a ≠ b → ¬ G.Adj a b := by
    intro w hw a ha b hb hwa hwb _ hab
    rw [mem_nonNeighborFinset] at hw
    have hu_comm : u ∈ G.commonNeighborFinset a b := by
      rw [SimpleGraph.mem_commonNeighborFinset]
      exact ⟨G.symm (G.mem_neighborFinset.mp ha), G.symm (G.mem_neighborFinset.mp hb)⟩
    have hw_comm : w ∈ G.commonNeighborFinset a b := by
      rw [SimpleGraph.mem_commonNeighborFinset]
      exact ⟨G.symm hwa, G.symm hwb⟩
    have hcard_le : 2 ≤ (G.commonNeighborFinset a b).card := by
      have hpair : ({u, w} : Finset V) ⊆ G.commonNeighborFinset a b := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu_comm
        · exact hw_comm
      calc 2 = ({u, w} : Finset V).card := (Finset.card_pair hw.1.symm).symm
        _ ≤ (G.commonNeighborFinset a b).card := Finset.card_le_card hpair
    have hcard1 := hG.card_commonNeighborFinset_adj hab
    omega
  have hMtoM : ∀ w ∈ nonNeighborFinset G u,
      ((nonNeighborFinset G u).filter (G.Adj w)).card = 12 := by
    intro w hw
    have hdeg := degree_eq_common_add_nonNeighbors G hw
    have h2 := hMtoN w hw
    rw [neighborFinset_filter_adj_eq_common] at h2
    rw [hG.degree_eq w, h2] at hdeg
    omega
  exact ⟨hNu, hNdeg1, hNedges, hMu, hMtoN, hMnonadj, hMtoM⟩

end Conway99Specialization

end Conway99
