module

public import conway99.srg_spectral
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Prime-Order Automorphism Obstructions for Conway's 99-Graph & the `srg(9, 4, 1, 2)` Realization

This module proves unconditional structural obstructions on the automorphism group of ANY Conway
99-graph `srg(99, 14, 1, 2)` and constructs the unique non-trivial smaller `(λ = 1, μ = 2)`
strongly regular graph `srg(9, 4, 1, 2)`:

1. **Automatic Regularity of `(λ, μ)`-Graphs with `μ ≥ 2`
   (`regular_of_commonNeighbors_const_ge_two`):**
   Every finite simple graph in which every adjacent pair has `lam` common neighbors and every
   distinct non-adjacent pair has `mu ≥ 2` common neighbors is automatically regular (via a
   3-walk double-counting identity `(mu - a_{uv})(d_u - d_v) = 0`).
2. **Complete Classification of Feasible `(λ = 1, μ = 2)` Graphs on `≤ 99` Vertices
   (`card_of_lam1_mu2_le_99`, `no_srg_19_6_1_2`, `no_srg_33_8_1_2`, `no_srg_51_10_1_2`,
   `no_srg_73_12_1_2`):**
   Combining automatic regularity, neighborhood matching parity, the SRG parameter equation, and
   `srg_impossible_of_spectral_obstruction`, every `(λ = 1, μ = 2)` graph on `m ≤ 99` vertices
   must have `m ∈ {0, 1, 3, 9, 99}`.
3. **Fixed-Subgraph Structure & Prime-Order Automorphism Obstructions
   (`fixed_subgraph_conway99`, `fixed_card_of_odd_prime_aut`, `prime_order_aut_mem`,
   `no_prime_dvd_aut_card_ge_13`):**
   - For ANY automorphism `σ` of a Conway 99-graph `G`, `G[Fix(σ)]` has `λ = 1` (hence even
     degrees) and every non-adjacent pair in `Fix(σ)` has `0` or `2` common neighbors in `Fix(σ)`.
   - For ANY automorphism `σ` of odd prime order `p ≥ 3`, `G[Fix(σ)]` has `λ = 1` and `μ = 2` on
     strictly fewer than 99 vertices, forcing `|Fix(σ)| ∈ {0, 1, 3, 9}` and `p ∣ (99 - |Fix(σ)|)`.
   - Consequently, every prime `p` dividing `|Aut(G)|` belongs to `{2, 3, 5, 7, 11}`, NO prime
     `p ≥ 13` divides `|Aut(G)|`, and exact fixed-point counts hold for `p ∈ {3, 5, 7, 11}`:
     `p = 11 ⇒ |Fix| = 0`, `p = 7 ⇒ |Fix| = 1`, `p = 5 ⇒ |Fix| = 9`, `p = 3 ⇒ |Fix| ∈ {0, 3, 9}`.
4. **Explicit `srg(9, 4, 1, 2)` Companion (`rookGraph3_isSRG`, `exists_srg_9_4_1_2`):**
   Direct construction and verification of the rook's graph `K_3 □ K_3` (Paley(9)) realizing
   `srg(9, 4, 1, 2)`.
-/

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section AutomaticRegularity

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Automatic Regularity of `(λ, μ)`-Graphs with `μ ≥ 2`:**
If every adjacent pair of vertices in a finite simple graph `H` has `lam` common neighbors and
every distinct non-adjacent pair has `mu ≥ 2` common neighbors, then `H` is regular:
`∀ u v : W, H.degree u = H.degree v`. -/
theorem regular_of_commonNeighbors_const_ge_two (H : SimpleGraph W) [DecidableRel H.Adj]
    {lam mu : ℕ} (hmu : 2 ≤ mu)
    (hlam : ∀ u v : W, H.Adj u v → (H.commonNeighborFinset u v).card = lam)
    (hmu_eq : ∀ u v : W, u ≠ v → ¬ H.Adj u v → (H.commonNeighborFinset u v).card = mu) :
    ∀ u v : W, H.degree u = H.degree v := by
  let a : W → W → ℤ := fun x y => if H.Adj x y then 1 else 0
  let c : W → W → ℤ := fun x y => ((H.commonNeighborFinset x y).card : ℤ)
  have ha_symm : ∀ x y : W, a x y = a y x := by
    intro x y; dsimp only [a]; simp [H.adj_comm x y]
  have hc_symm : ∀ x y : W, c x y = c y x := by
    intro x y; dsimp only [c]; rw [H.commonNeighborFinset_comm]
  have ha_sum : ∀ x : W, ∑ y : W, a x y = (H.degree x : ℤ) := by
    intro x
    dsimp only [a]
    rw [Finset.sum_boole]
    change ((H.neighborFinset x).card : ℤ) = (H.degree x : ℤ)
    rfl
  have hc_sum : ∀ x y : W, c x y = ∑ z : W, a x z * a z y := by
    intro x y
    have hterm : ∀ z : W,
        a x z * a z y = if z ∈ H.commonNeighborFinset x y then (1 : ℤ) else 0 := by
      intro z
      dsimp only [a]
      simp only [SimpleGraph.mem_commonNeighborFinset, H.adj_comm z y]
      by_cases h1 : H.Adj x z <;> by_cases h2 : H.Adj y z <;> simp [h1, h2]
    simp_rw [hterm, Finset.sum_boole]
    dsimp only [c]
    congr 2
    ext z
    simp [SimpleGraph.mem_commonNeighborFinset]
  have hc_formula : ∀ x y : W,
      c x y = (if x = y then (H.degree y : ℤ) - (mu : ℤ) else 0) +
        ((lam : ℤ) - (mu : ℤ)) * a x y + (mu : ℤ) := by
    intro x y
    dsimp only [c, a]
    by_cases hxy : x = y
    · subst hxy
      have hself : H.commonNeighborFinset x x = H.neighborFinset x := Finset.inter_self _
      rw [hself]
      simp [H.not_adj_self, SimpleGraph.degree]
    · by_cases hadj : H.Adj x y
      · rw [hlam x y hadj]
        simp [hxy, hadj]
      · rw [hmu_eq x y hxy hadj]
        simp [hxy, hadj]
  -- Evaluate the 3-walk count `∑ w, a u w * c w v` directly via `hc_formula`.
  have hwalk_eval : ∀ u v : W,
      ∑ w : W, a u w * c w v =
        a u v * ((H.degree v : ℤ) - (mu : ℤ)) +
        ((lam : ℤ) - (mu : ℤ)) * c u v + (mu : ℤ) * (H.degree u : ℤ) := by
    intro u v
    have hexp : ∀ w : W,
        a u w * c w v =
          (if w = v then a u v * ((H.degree v : ℤ) - (mu : ℤ)) else 0) +
          ((lam : ℤ) - (mu : ℤ)) * (a u w * a w v) +
          (mu : ℤ) * a u w := by
      intro w
      rw [hc_formula w v]
      by_cases hwv : w = v
      · subst hwv; simp; ring
      · simp [hwv]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← hc_sum u v, ha_sum u]
  -- Symmetry of 3-walk counts: `∑ w, a u w * c w v = ∑ z, a v z * c z u`.
  have hwalk_symm : ∀ u v : W, ∑ w : W, a u w * c w v = ∑ z : W, a v z * c z u := by
    intro u v
    calc ∑ w : W, a u w * c w v
        = ∑ w : W, a u w * ∑ z : W, a w z * a z v := by simp_rw [hc_sum]
      _ = ∑ w : W, ∑ z : W, a u w * (a w z * a z v) := by simp_rw [Finset.mul_sum]
      _ = ∑ z : W, ∑ w : W, a u w * (a w z * a z v) := Finset.sum_comm
      _ = ∑ z : W, a v z * ∑ w : W, a z w * a w u := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [ha_symm v z, ha_symm z w, ha_symm w u]
          ring
      _ = ∑ z : W, a v z * c z u := by simp_rw [← hc_sum]
  intro u v
  have heq := hwalk_symm u v
  rw [hwalk_eval u v, hwalk_eval v u, ha_symm v u, hc_symm v u] at heq
  have hfac : ((mu : ℤ) - a u v) * ((H.degree u : ℤ) - (H.degree v : ℤ)) = 0 := by linarith
  have hpos : (0 : ℤ) < (mu : ℤ) - a u v := by
    dsimp only [a]
    by_cases hadj : H.Adj u v <;> simp [hadj] <;> omega
  rcases mul_eq_zero.mp hfac with h0 | hdeg
  · linarith
  · have : (H.degree u : ℤ) = (H.degree v : ℤ) := sub_eq_zero.mp hdeg
    exact_mod_cast this

/-- Corollary: any nonempty `(λ, μ)`-graph with `μ ≥ 2` is strongly regular. -/
theorem isStronglyRegular_of_commonNeighbors_const_ge_two (H : SimpleGraph W) [DecidableRel H.Adj]
    [Nonempty W] {lam mu : ℕ} (hmu : 2 ≤ mu)
    (hlam : ∀ u v : W, H.Adj u v → (H.commonNeighborFinset u v).card = lam)
    (hmu_eq : ∀ u v : W, u ≠ v → ¬ H.Adj u v → (H.commonNeighborFinset u v).card = mu) :
    ∃ k : ℕ, IsStronglyRegular H (Fintype.card W) k lam mu := by
  obtain ⟨u₀⟩ := ‹Nonempty W›
  refine ⟨H.degree u₀, rfl, fun u => ?_, hlam, hmu_eq⟩
  exact regular_of_commonNeighbors_const_ge_two H hmu hlam hmu_eq u u₀

end AutomaticRegularity

section Lam1Mu2Classification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- No strongly regular graph `srg(19, 6, 1, 2)` exists (discriminant `Δ = 17` is not a square). -/
theorem no_srg_19_6_1_2 (H : SimpleGraph W) [DecidableRel H.Adj] :
    ¬ IsStronglyRegular H 19 6 1 2 := by
  intro hH
  refine srg_impossible_of_spectral_obstruction hH (by omega) (by omega) ?_ ?_
  · omega
  · intro d _ _ _ hsq _ _
    have h17 : d * d = 17 := by simpa using hsq
    have hle : d ≤ 4 := by nlinarith
    interval_cases d <;> omega

/-- No strongly regular graph `srg(33, 8, 1, 2)` exists (eigenvalue multiplicities fail
integrality: `5 ∤ 16`). -/
theorem no_srg_33_8_1_2 (H : SimpleGraph W) [DecidableRel H.Adj] :
    ¬ IsStronglyRegular H 33 8 1 2 := by
  intro hH
  refine srg_impossible_of_spectral_obstruction hH (by omega) (by omega) ?_ ?_
  · omega
  · intro d f g _ hsq _ hdiv
    have h25 : d * d = 25 := by simpa using hsq
    have hd5 : d = 5 := by nlinarith
    subst hd5
    omega

/-- No strongly regular graph `srg(51, 10, 1, 2)` exists (discriminant `Δ = 33` is not a square). -/
theorem no_srg_51_10_1_2 (H : SimpleGraph W) [DecidableRel H.Adj] :
    ¬ IsStronglyRegular H 51 10 1 2 := by
  intro hH
  refine srg_impossible_of_spectral_obstruction hH (by omega) (by omega) ?_ ?_
  · omega
  · intro d _ _ _ hsq _ _
    have h33 : d * d = 33 := by simpa using hsq
    have hle : d ≤ 5 := by nlinarith
    interval_cases d <;> omega

/-- No strongly regular graph `srg(73, 12, 1, 2)` exists (discriminant `Δ = 41` is not a square). -/
theorem no_srg_73_12_1_2 (H : SimpleGraph W) [DecidableRel H.Adj] :
    ¬ IsStronglyRegular H 73 12 1 2 := by
  intro hH
  refine srg_impossible_of_spectral_obstruction hH (by omega) (by omega) ?_ ?_
  · omega
  · intro d _ _ _ hsq _ _
    have h41 : d * d = 41 := by simpa using hsq
    have hle : d ≤ 6 := by nlinarith
    interval_cases d <;> omega

/-- **Classification of Feasible `(λ = 1, μ = 2)` Graphs on at Most 99 Vertices:**
Every finite simple graph `H` on `m ≤ 99` vertices in which every adjacent pair has `1` common
neighbor and every distinct non-adjacent pair has `2` common neighbors has
`m ∈ {0, 1, 3, 9, 99}`. -/
theorem card_of_lam1_mu2_le_99 (H : SimpleGraph W) [DecidableRel H.Adj]
    (hle : Fintype.card W ≤ 99)
    (hlam : ∀ u v : W, H.Adj u v → (H.commonNeighborFinset u v).card = 1)
    (hmu : ∀ u v : W, u ≠ v → ¬ H.Adj u v → (H.commonNeighborFinset u v).card = 2) :
    Fintype.card W ∈ ({0, 1, 3, 9, 99} : Finset ℕ) := by
  by_cases hm0 : Fintype.card W = 0
  · simp [hm0]
  have hm_pos : 0 < Fintype.card W := Nat.pos_of_ne_zero hm0
  have : Nonempty W := Fintype.card_pos_iff.mp hm_pos
  obtain ⟨k, hSRG⟩ := isStronglyRegular_of_commonNeighbors_const_ge_two H (by omega) hlam hmu
  obtain ⟨u₀⟩ := ‹Nonempty W›
  have hkeven : Even k := by
    rw [← hSRG.degree_eq u₀]
    exact even_degree_of_common_adj_one H hlam u₀
  obtain ⟨t, ht⟩ := hkeven
  have hparam := srg_param_eq hSRG hm_pos
  have hk_lt_card : k < Fintype.card W := by
    have hsub : H.neighborFinset u₀ ⊆ Finset.univ.erase u₀ := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(H.ne_of_adj (H.mem_neighborFinset.mp hx)).symm, Finset.mem_univ x⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ] at this
    have hdeg := hSRG.degree_eq u₀
    unfold SimpleGraph.degree at hdeg
    omega
  have ht_le : t ≤ 7 := by
    by_contra hgt
    have hk16 : 16 ≤ k := by omega
    have hge : 16 * 14 ≤ k * (k - 1 - 1) := Nat.mul_le_mul hk16 (by omega)
    omega
  interval_cases t
  · -- k = 0 → m = 1
    have hk0 : k = 0 := by omega
    rw [hk0] at hparam
    have hm1 : Fintype.card W = 1 := by omega
    simp [hm1]
  · -- k = 2 → m = 3
    have hk2 : k = 2 := by omega
    rw [hk2] at hparam
    have hm3 : Fintype.card W = 3 := by omega
    simp [hm3]
  · -- k = 4 → m = 9
    have hk4 : k = 4 := by omega
    rw [hk4] at hparam
    have hm9 : Fintype.card W = 9 := by omega
    simp [hm9]
  · -- k = 6 → m = 19 (impossible)
    have hk6 : k = 6 := by omega
    rw [hk6] at hparam
    have hm19 : Fintype.card W = 19 := by omega
    rw [hm19, hk6] at hSRG
    exact (no_srg_19_6_1_2 H hSRG).elim
  · -- k = 8 → m = 33 (impossible)
    have hk8 : k = 8 := by omega
    rw [hk8] at hparam
    have hm33 : Fintype.card W = 33 := by omega
    rw [hm33, hk8] at hSRG
    exact (no_srg_33_8_1_2 H hSRG).elim
  · -- k = 10 → m = 51 (impossible)
    have hk10 : k = 10 := by omega
    rw [hk10] at hparam
    have hm51 : Fintype.card W = 51 := by omega
    rw [hm51, hk10] at hSRG
    exact (no_srg_51_10_1_2 H hSRG).elim
  · -- k = 12 → m = 73 (impossible)
    have hk12 : k = 12 := by omega
    rw [hk12] at hparam
    have hm73 : Fintype.card W = 73 := by omega
    rw [hm73, hk12] at hSRG
    exact (no_srg_73_12_1_2 H hSRG).elim
  · -- k = 14 → m = 99
    have hk14 : k = 14 := by omega
    rw [hk14] at hparam
    have hm99 : Fintype.card W = 99 := by omega
    simp [hm99]

end Lam1Mu2Classification

section AutomorphismObstructions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of vertices fixed by an automorphism `σ : Aut G`. -/
def fixedFinset {G : SimpleGraph V} (σ : SimpleGraph.Aut G) : Finset V :=
  Finset.univ.filter (fun v => σ v = v)

/-- The induced subgraph of `G` on the fixed vertices of an automorphism `σ : Aut G`. -/
def fixedSubgraph {G : SimpleGraph V} (σ : SimpleGraph.Aut G) :
    SimpleGraph {v : V // σ v = v} :=
  G.induce (fun v => σ v = v)

instance fixedSubgraphDecidableRel {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : SimpleGraph.Aut G) : DecidableRel (fixedSubgraph σ).Adj :=
  inferInstanceAs (DecidableRel (G.induce (fun v => σ v = v)).Adj)

lemma card_fixedSubgraph_eq {G : SimpleGraph V} (σ : SimpleGraph.Aut G) :
    Fintype.card {v : V // σ v = v} = (fixedFinset σ).card := by
  rw [fixedFinset, Fintype.card_subtype]

/-- **Induced Fixed-Subgraph Structure for ANY Automorphism of Conway's 99-Graph:**
For any automorphism `σ` of a Conway 99-graph `G`, the induced subgraph `H = fixedSubgraph σ`
satisfies:
1. Every adjacent pair in `H` has **exactly `1`** common neighbor in `H` (so every vertex in `H`
   has EVEN degree in `H`), and
2. Every distinct non-adjacent pair in `H` has **either `0` or `2`** common neighbors in `H`. -/
theorem fixed_subgraph_conway99 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) :
    let H := fixedSubgraph σ
    (∀ u w : {v : V // σ v = v}, H.Adj u w → (H.commonNeighborFinset u w).card = 1) ∧
    (∀ u : {v : V // σ v = v}, Even (H.degree u)) ∧
    (∀ u w : {v : V // σ v = v}, u ≠ w → ¬ H.Adj u w →
      (H.commonNeighborFinset u w).card = 0 ∨ (H.commonNeighborFinset u w).card = 2) := by
  intro H
  -- Helper: `σ` maps `G.commonNeighborFinset u.1 w.1` into itself whenever `σ u.1 = u.1, σ w.1 = w.1`.
  have hσ_comm : ∀ (u w : {v : V // σ v = v}) (x : V),
      x ∈ G.commonNeighborFinset u.1 w.1 → σ x ∈ G.commonNeighborFinset u.1 w.1 := by
    intro u w x hx
    rw [SimpleGraph.mem_commonNeighborFinset] at hx ⊢
    exact ⟨by simpa [u.2] using σ.map_rel_iff.mpr hx.1, by simpa [w.2] using σ.map_rel_iff.mpr hx.2⟩
  -- Helper: `(H.commonNeighborFinset u w).card` equals `#({x ∈ G.commonNeighborFinset u.1 w.1 | σ x = x})`.
  have hcard_fix_comm : ∀ u w : {v : V // σ v = v},
      (H.commonNeighborFinset u w).card =
        ((G.commonNeighborFinset u.1 w.1).filter (fun x => σ x = x)).card := by
    intro u w
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_commonNeighborFinset] at hx
      rw [Finset.mem_filter, SimpleGraph.mem_commonNeighborFinset]
      exact ⟨hx, x.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro x hx
      rw [Finset.mem_filter, SimpleGraph.mem_commonNeighborFinset] at hx
      exact ⟨⟨x, hx.2⟩, (SimpleGraph.mem_commonNeighborFinset H).mpr hx.1, rfl⟩
  have hlam1 : ∀ u w : {v : V // σ v = v}, H.Adj u w → (H.commonNeighborFinset u w).card = 1 := by
    intro u w huw
    rw [hcard_fix_comm]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hG.card_commonNeighborFinset_adj huw)
    have hx_mem : x ∈ G.commonNeighborFinset u.1 w.1 := by rw [hx]; simp
    have hσx_mem : σ x ∈ G.commonNeighborFinset u.1 w.1 := hσ_comm u w x hx_mem
    rw [hx, Finset.mem_singleton] at hσx_mem
    rw [hx, Finset.filter_singleton]
    simp [hσx_mem]
  have heven : ∀ u : {v : V // σ v = v}, Even (H.degree u) :=
    fun u => even_degree_of_common_adj_one H hlam1 u
  have hmu02 : ∀ u w : {v : V // σ v = v}, u ≠ w → ¬ H.Adj u w →
      (H.commonNeighborFinset u w).card = 0 ∨ (H.commonNeighborFinset u w).card = 2 := by
    intro u w hne hnot
    rw [hcard_fix_comm]
    have hne1 : u.1 ≠ w.1 := fun h => hne (Subtype.ext h)
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp (hG.card_commonNeighborFinset_not_adj hne1 hnot)
    have ha_mem : a ∈ G.commonNeighborFinset u.1 w.1 := by rw [hpair]; simp
    have hb_mem : b ∈ G.commonNeighborFinset u.1 w.1 := by rw [hpair]; simp
    have hσa : σ a = a ∨ σ a = b := by
      have := hσ_comm u w a ha_mem
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    have hσb : σ b = a ∨ σ b = b := by
      have := hσ_comm u w b hb_mem
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    rcases hσa with ha_fix | ha_swap
    · right
      have hb_fix : σ b = b := by
        rcases hσb with hba | hbb
        · exact (hab (σ.injective (ha_fix.trans hba.symm))).elim
        · exact hbb
      rw [hpair]
      have hfilt : ({a, b} : Finset V).filter (fun x => σ x = x) = {a, b} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.left
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, ha_fix⟩
          · exact ⟨Or.inr rfl, hb_fix⟩
      rw [hfilt, Finset.card_pair hab]
    · left
      have hb_swap : σ b = a := by
        rcases hσb with hba | hbb
        · exact hba
        · exact (hab (σ.injective (ha_swap.trans hbb.symm))).elim
      rw [hpair]
      have hfilt : ({a, b} : Finset V).filter (fun x => σ x = x) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]
        rintro (rfl | rfl)
        · rw [ha_swap]; exact hab.symm
        · rw [hb_swap]; exact hab
      rw [hfilt, Finset.card_empty]
  exact ⟨hlam1, heven, hmu02⟩

/-- **Fixed-Point Count & Congruence Theorem for Odd Prime Automorphisms:**
For ANY Conway 99-graph `G` and ANY automorphism `σ : Aut G` of odd prime order `p ≥ 3`:
1. `fixedSubgraph σ` has `λ = 1` AND `μ = 2`,
2. `(fixedFinset σ).card ∈ {0, 1, 3, 9}`,
3. `p ∣ (99 - (fixedFinset σ).card)`. -/
theorem fixed_card_of_odd_prime_aut {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (σ : SimpleGraph.Aut G) (hord : orderOf σ = p) :
    (∀ u w : {v : V // σ v = v}, u ≠ w → ¬ (fixedSubgraph σ).Adj u w →
      ((fixedSubgraph σ).commonNeighborFinset u w).card = 2) ∧
    (fixedFinset σ).card ∈ ({0, 1, 3, 9} : Finset ℕ) ∧
    p ∣ (99 - (fixedFinset σ).card) := by
  obtain ⟨hlam1, _, hmu02⟩ := fixed_subgraph_conway99 hG σ
  -- Step 1: Rule out the `0` case in `hmu02` using `p` odd.
  have hmu2 : ∀ u w : {v : V // σ v = v}, u ≠ w → ¬ (fixedSubgraph σ).Adj u w →
      ((fixedSubgraph σ).commonNeighborFinset u w).card = 2 := by
    intro u w hne hnot
    rcases hmu02 u w hne hnot with h0 | h2
    · exfalso
      have hne1 : u.1 ≠ w.1 := fun h => hne (Subtype.ext h)
      obtain ⟨a, b, hab, hpair⟩ :=
        Finset.card_eq_two.mp (hG.card_commonNeighborFinset_not_adj hne1 hnot)
      have ha_mem : a ∈ G.commonNeighborFinset u.1 w.1 := by rw [hpair]; simp
      have hb_mem : b ∈ G.commonNeighborFinset u.1 w.1 := by rw [hpair]; simp
      have ha_not_fix : σ a ≠ a := by
        intro hfix
        have hmemH : (⟨a, hfix⟩ : {v : V // σ v = v}) ∈ (fixedSubgraph σ).commonNeighborFinset u w := by
          rw [SimpleGraph.mem_commonNeighborFinset]
          exact (SimpleGraph.mem_commonNeighborFinset G).mp ha_mem
        have hpos : 0 < ((fixedSubgraph σ).commonNeighborFinset u w).card :=
          Finset.card_pos.mpr ⟨_, hmemH⟩
        omega
      have hb_not_fix : σ b ≠ b := by
        intro hfix
        have hmemH : (⟨b, hfix⟩ : {v : V // σ v = v}) ∈ (fixedSubgraph σ).commonNeighborFinset u w := by
          rw [SimpleGraph.mem_commonNeighborFinset]
          exact (SimpleGraph.mem_commonNeighborFinset G).mp hb_mem
        have hpos : 0 < ((fixedSubgraph σ).commonNeighborFinset u w).card :=
          Finset.card_pos.mpr ⟨_, hmemH⟩
        omega
      have hσ_comm : ∀ x ∈ G.commonNeighborFinset u.1 w.1, σ x ∈ G.commonNeighborFinset u.1 w.1 := by
        intro x hx
        rw [SimpleGraph.mem_commonNeighborFinset] at hx ⊢
        exact ⟨by simpa [u.2] using σ.map_rel_iff.mpr hx.1,
          by simpa [w.2] using σ.map_rel_iff.mpr hx.2⟩
      have hσa : σ a = b := by
        have := hσ_comm a ha_mem
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left ha_not_fix
      have hσb : σ b = a := by
        have := hσ_comm b hb_mem
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_right hb_not_fix
      have hsq : ∀ k : ℕ, (σ ^ (2 * k)) a = a := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [hstep, pow_add, SimpleGraph.Aut.mul_apply, pow_two, SimpleGraph.Aut.mul_apply,
            hσa, hσb, ih]
      have hp_odd : p % 2 = 1 := by
        have hne2 : p ≠ 2 := by omega
        have h2not : ¬ (2 ∣ p) := by
          intro h2
          rcases (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp h2 with rfl
          exact hne2 rfl
        omega
      have hp1_even : p + 1 = 2 * ((p + 1) / 2) := by omega
      have hfix_a : σ a = a := by
        have h1 : (σ ^ (p + 1)) a = a := by rw [hp1_even]; exact hsq ((p + 1) / 2)
        have hpowp : σ ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
        rw [pow_succ', SimpleGraph.Aut.mul_apply, hpowp, SimpleGraph.Aut.one_apply] at h1
        exact h1
      exact ha_not_fix hfix_a
    · exact h2
  -- Step 2: Apply `card_of_lam1_mu2_le_99` and note `|Fix(σ)| < 99` since `σ ≠ 1`.
  have hle99 : Fintype.card {v : V // σ v = v} ≤ 99 := by
    rw [card_fixedSubgraph_eq, ← hG.card_eq]
    exact Finset.card_le_univ _
  have hmem5 := card_of_lam1_mu2_le_99 (fixedSubgraph σ) hle99 hlam1 hmu2
  rw [card_fixedSubgraph_eq] at hmem5
  have hne99 : (fixedFinset σ).card ≠ 99 := by
    intro h99
    have hfull : fixedFinset σ = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [h99, hG.card_eq])
    have hσ1 : σ = 1 := SimpleGraph.Iso.ext fun v => by
      have hv : v ∈ fixedFinset σ := by rw [hfull]; exact Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    rw [hσ1, orderOf_one] at hord
    omega
  have hmem4 : (fixedFinset σ).card ∈ ({0, 1, 3, 9} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem5 ⊢
    rcases hmem5 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact (hne99 h).elim
  -- Step 3: Orbit-counting congruence `p ∣ (99 - |Fix(σ)|)` via `IsPGroup.card_modEq_card_fixedPoints`.
  have hdvd : p ∣ (99 - (fixedFinset σ).card) := by
    have : Fact p.Prime := ⟨hp⟩
    let Hcyc : Subgroup (SimpleGraph.Aut G) := Subgroup.zpowers σ
    have hHcard : Nat.card Hcyc = p := by
      dsimp only [Hcyc]
      rw [Nat.card_zpowers, hord]
    have hPgrp : IsPGroup p Hcyc := IsPGroup.of_card (n := 1) (by simpa using hHcard)
    have hmod := hPgrp.card_modEq_card_fixedPoints (α := V)
    have hfix_eq : Nat.card (MulAction.fixedPoints Hcyc V) = (fixedFinset σ).card := by
      have heq_set : (MulAction.fixedPoints Hcyc V : Set V) = (fixedFinset σ : Set V) := by
        ext v
        simp only [MulAction.mem_fixedPoints, Finset.mem_coe, fixedFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro h
          exact h ⟨σ, Subgroup.mem_zpowers σ⟩
        · rintro hv ⟨τ, hτ⟩
          have hτ' := Subgroup.mem_zpowers_iff.mp hτ
          obtain ⟨k, rfl⟩ := hτ'
          change (σ ^ k) v = v
          clear hτ
          induction k using Int.induction_on with
          | zero => simp
          | succ n ih =>
            rw [zpow_add, zpow_one, SimpleGraph.Aut.mul_apply, hv, ih]
          | pred n ih =>
            have hinv : σ⁻¹ v = v := by
              have := congrArg σ.symm hv
              simpa using this.symm
            rw [zpow_sub, zpow_one, SimpleGraph.Aut.mul_apply, hinv, ih]
      rw [heq_set, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [Nat.card_eq_fintype_card, hG.card_eq, hfix_eq] at hmod
    have hle : (fixedFinset σ).card ≤ 99 := by
      rw [← hG.card_eq]; exact Finset.card_le_univ _
    exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
  exact ⟨hmu2, hmem4, hdvd⟩

/-- **Prime-Order Automorphism Obstruction Theorem:**
Every prime `p` that occurs as the order of an automorphism of a Conway 99-graph belongs to
`{2, 3, 5, 7, 11}`. Moreover, for odd prime orders:
- `p = 11 ⇒ |Fix(σ)| = 0`,
- `p = 7 ⇒ |Fix(σ)| = 1`,
- `p = 5 ⇒ |Fix(σ)| = 9`,
- `p = 3 ⇒ |Fix(σ)| ∈ {0, 3, 9}`. -/
theorem prime_order_aut_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {p : ℕ} (hp : Nat.Prime p)
    (σ : SimpleGraph.Aut G) (hord : orderOf σ = p) :
    p ∈ ({2, 3, 5, 7, 11} : Finset ℕ) := by
  by_cases hp2 : p = 2
  · simp [hp2]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨_, hmem4, hdvd⟩ := fixed_card_of_odd_prime_aut hG hp hp3 σ hord
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem4 ⊢
  rcases hmem4 with h0 | h1 | h3 | h9
  · rw [h0] at hdvd
    have hle : p ≤ 99 := Nat.le_of_dvd (by decide) hdvd
    have h99 : p ∣ 99 := hdvd
    have hcases : p ∣ 9 ∨ p ∣ 11 := hp.dvd_mul.mp (show p ∣ 9 * 11 from h99)
    rcases hcases with h9d | h11d
    · have h3d : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from h9d)
      have hp3' := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3d
      exact Or.inr (Or.inl hp3')
    · have hp11 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h11d
      exact Or.inr (Or.inr (Or.inr (Or.inr hp11)))
  · rw [h1] at hdvd
    have hcases : p ∣ 2 ∨ p ∣ 49 := hp.dvd_mul.mp (show p ∣ 2 * 49 from hdvd)
    rcases hcases with h2d | h49d
    · have hp2' := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h2d
      exact Or.inl hp2'
    · have h7d : p ∣ 7 := hp.dvd_of_dvd_pow (show p ∣ 7 ^ 2 from h49d)
      have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7d
      exact Or.inr (Or.inr (Or.inr (Or.inl hp7)))
  · rw [h3] at hdvd
    have hcases : p ∣ 32 ∨ p ∣ 3 := hp.dvd_mul.mp (show p ∣ 32 * 3 from hdvd)
    rcases hcases with h32d | h3d
    · have h2d : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 5 from h32d)
      have hp2' := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h2d
      exact Or.inl hp2'
    · have hp3' := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3d
      exact Or.inr (Or.inl hp3')
  · rw [h9] at hdvd
    have hcases : p ∣ 18 ∨ p ∣ 5 := hp.dvd_mul.mp (show p ∣ 18 * 5 from hdvd)
    rcases hcases with h18d | h5d
    · have hcases2 : p ∣ 2 ∨ p ∣ 9 := hp.dvd_mul.mp (show p ∣ 2 * 9 from h18d)
      rcases hcases2 with h2d | h9d
      · have hp2' := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h2d
        exact Or.inl hp2'
      · have h3d : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from h9d)
        have hp3' := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3d
        exact Or.inr (Or.inl hp3')
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5d
      exact Or.inr (Or.inr (Or.inl hp5))

/-- Exact fixed-point classification for automorphisms of orders `3, 5, 7, 11`. -/
theorem fixed_card_exact_of_prime_order {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) :
    (orderOf σ = 11 → (fixedFinset σ).card = 0) ∧
    (orderOf σ = 7 → (fixedFinset σ).card = 1) ∧
    (orderOf σ = 5 → (fixedFinset σ).card = 9) ∧
    (orderOf σ = 3 → (fixedFinset σ).card ∈ ({0, 3, 9} : Finset ℕ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h11
    obtain ⟨_, hmem, hdvd⟩ := fixed_card_of_odd_prime_aut hG (by decide) (by omega) σ h11
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> rw [h] at hdvd <;> omega
  · intro h7
    obtain ⟨_, hmem, hdvd⟩ := fixed_card_of_odd_prime_aut hG (by decide) (by omega) σ h7
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> rw [h] at hdvd <;> omega
  · intro h5
    obtain ⟨_, hmem, hdvd⟩ := fixed_card_of_odd_prime_aut hG (by decide) (by omega) σ h5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> rw [h] at hdvd <;> omega
  · intro h3
    obtain ⟨_, hmem, hdvd⟩ := fixed_card_of_odd_prime_aut hG (by decide) (by omega) σ h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h | h
    · exact Or.inl h
    · rw [h] at hdvd; omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **No Prime `p ≥ 13` Divides `|Aut(G)|`:**
By Cauchy's theorem combined with `prime_order_aut_mem`, the automorphism group of ANY Conway
99-graph has NO prime divisor `p ≥ 13`. -/
theorem no_prime_dvd_aut_card_ge_13 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {p : ℕ} (hp : Nat.Prime p) (hp13 : 13 ≤ p) :
    ¬ (p ∣ Nat.card (SimpleGraph.Aut G)) := by
  intro hdvd
  have : Finite (SimpleGraph.Aut G) := Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hord⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hmem := prime_order_aut_mem hG hp σ hord
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

end AutomorphismObstructions

section SmallCompanionSRG9

/-- The 3×3 rook's graph `K_3 □ K_3` (isomorphic to the Paley graph of order 9):
vertices are pairs `(a, b) : Fin 3 × Fin 3`, adjacent iff they share a row or column (but not both). -/
def rookGraph3 : SimpleGraph (Fin 3 × Fin 3) where
  Adj u w := (u.1 = w.1 ∧ u.2 ≠ w.2) ∨ (u.2 = w.2 ∧ u.1 ≠ w.1)
  symm _ _ h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩
  loopless _ h := by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2 rfl

instance rookGraph3DecidableRel : DecidableRel rookGraph3.Adj :=
  fun _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- The rook's graph `K_3 □ K_3` is a strongly regular graph `srg(9, 4, 1, 2)`. -/
theorem rookGraph3_isSRG : IsStronglyRegular rookGraph3 9 4 1 2 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  · intro ⟨a, b⟩ ⟨c, d⟩ h
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [rookGraph3] <;> decide
  · intro ⟨a, b⟩ ⟨c, d⟩ hne hnot
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [rookGraph3] <;> decide

/-- **Explicit Existence of `srg(9, 4, 1, 2)` on `Fin 9`:**
The unique non-trivial smaller member of the `(λ = 1, μ = 2)` strongly regular family exists on
`Fin 9` (realized by `K_3 □ K_3 ≅ Paley(9)`). -/
theorem exists_srg_9_4_1_2 :
    ∃ (G : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj), IsStronglyRegular G 9 4 1 2 := by
  let e : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv
  exact ⟨rookGraph3.map e, inferInstance, rookGraph3_isSRG.iso_congr (rookGraph3.mapIso e)⟩

end SmallCompanionSRG9

end Conway99
