module

public import Conway99.Automorphisms

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section OrderThree

variable {V : Type*} [Fintype V] [DecidableEq V]

def movedNeighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G)
    (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun x => σ x ≠ x)

omit [Fintype V] [DecidableEq V] in
lemma aut_apply_three {G : SimpleGraph V} (σ : SimpleGraph.Aut G) (hord : orderOf σ = 3)
    (x : V) : σ (σ (σ x)) = x := by
  have h := pow_orderOf_eq_one σ
  rw [hord] at h
  have h' : (σ ^ 3) x = (1 : SimpleGraph.Aut G) x := by rw [h]
  rw [SimpleGraph.Aut.pow_apply] at h'
  exact h'

theorem three_dvd_card_movedNeighborFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : SimpleGraph.Aut G) (hord : orderOf σ = 3) {v : V} (hv : σ v = v) :
    3 ∣ (movedNeighborFinset σ v).card := by
  have hmaps : ∀ x ∈ movedNeighborFinset σ v, σ x ∈ movedNeighborFinset σ v := by
    intro x hx
    rw [movedNeighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx ⊢
    refine ⟨?_, fun h => hx.2 (σ.injective h)⟩
    have hadj := σ.map_rel_iff.mpr hx.1
    rwa [hv] at hadj
  let f : {x // x ∈ movedNeighborFinset σ v} → {x // x ∈ movedNeighborFinset σ v} :=
    fun x => ⟨σ x.1, hmaps x.1 x.2⟩
  have hf : f^[3 ^ 1] = id := by
    funext x
    apply Subtype.ext
    exact aut_apply_three σ hord x.1
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 3) (n := 1) hf
  have hempty : IsEmpty (Function.fixedPoints f) := by
    refine ⟨fun x => ?_⟩
    have hx : f x.1 = x.1 := x.2
    have h1 : σ x.1.1 = x.1.1 := congrArg Subtype.val hx
    have hxS : x.1.1 ∈ (G.neighborFinset v).filter (fun y => σ y ≠ y) := x.1.2
    exact (Finset.mem_filter.mp hxS).2 h1
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := Fintype.card_eq_zero_iff.mpr hempty
  rw [h0, Fintype.card_coe] at hmod
  exact (Nat.modEq_zero_iff_dvd).mp hmod

lemma card_movedNeighborFinset_add_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (u : {v : V // σ v = v}) :
    (movedNeighborFinset σ u.1).card + (fixedSubgraph σ).degree u = 14 := by
  have h14 : (G.neighborFinset u.1).card = 14 := hG.degree_eq u.1
  have hfix : (fixedSubgraph σ).degree u =
      ((G.neighborFinset u.1).filter (fun x => σ x = x)).card := by
    unfold SimpleGraph.degree
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.2⟩
    · rintro ⟨hadj, hx⟩
      exact ⟨⟨x, hx⟩, hadj, rfl⟩
  rw [hfix, movedNeighborFinset, ← h14, add_comm]
  exact Finset.card_filter_add_card_filter_not _

theorem fixed_card_of_order_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 3) :
    (fixedFinset σ).card ∈ ({0, 3} : Finset ℕ) := by
  obtain ⟨hmu2, _, _⟩ :=
    fixed_card_of_odd_prime_aut hG (by norm_num : Nat.Prime 3) (le_refl 3) σ hord
  obtain ⟨hlam1, _, _⟩ := fixed_subgraph_conway99 hG σ
  have h039 := (fixed_card_exact_of_prime_order hG σ).2.2.2 hord
  simp only [Finset.mem_insert, Finset.mem_singleton] at h039 ⊢
  rcases h039 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have hcard : Fintype.card {v : V // σ v = v} = 9 := by rw [card_fixedSubgraph_eq, h]
    have : Nonempty {v : V // σ v = v} := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨k, hk⟩ := isStronglyRegular_of_commonNeighbors_const_ge_two (fixedSubgraph σ)
      (le_refl 2) hlam1 hmu2
    rw [hcard] at hk
    have hpar := srg_param_eq hk (by norm_num)
    have hk4 : k = 4 := by
      rcases Nat.lt_or_ge k 9 with hlt | hge
      · interval_cases k <;> first | rfl | (exfalso; revert hpar; decide)
      · have h0 : 9 - k - 1 = 0 := by omega
        rw [h0, Nat.mul_zero] at hpar
        rcases Nat.mul_eq_zero.mp hpar with h1 | h1 <;> omega
    obtain ⟨u⟩ := ‹Nonempty {v : V // σ v = v}›
    have hdeg : (fixedSubgraph σ).degree u = 4 := by rw [hk.degree_eq u, hk4]
    have hsum := card_movedNeighborFinset_add_degree hG σ u
    have hdvd := three_dvd_card_movedNeighborFinset σ hord u.2
    omega

theorem fixed_adj_of_order_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 3)
    (h3 : (fixedFinset σ).card = 3) {u w : V} (hu : σ u = u) (hw : σ w = w) (hne : u ≠ w) :
    G.Adj u w := by
  by_contra hnadj
  obtain ⟨hmu2, _, _⟩ :=
    fixed_card_of_odd_prime_aut hG (by norm_num : Nat.Prime 3) (le_refl 3) σ hord
  have hne' : (⟨u, hu⟩ : {v : V // σ v = v}) ≠ ⟨w, hw⟩ := fun h => hne (congrArg Subtype.val h)
  have h2 := hmu2 ⟨u, hu⟩ ⟨w, hw⟩ hne' hnadj
  have hsub : (fixedSubgraph σ).commonNeighborFinset ⟨u, hu⟩ ⟨w, hw⟩ ⊆
      (Finset.univ.erase ⟨u, hu⟩).erase ⟨w, hw⟩ := by
    intro z hz
    rw [SimpleGraph.mem_commonNeighborFinset] at hz
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact (fixedSubgraph σ).loopless _ hz.2
    · rintro rfl
      exact (fixedSubgraph σ).loopless _ hz.1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_fixedSubgraph_eq,
    h3] at hle
  omega

end OrderThree

end Conway99
