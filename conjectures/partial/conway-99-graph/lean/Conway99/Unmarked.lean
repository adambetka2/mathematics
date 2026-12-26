module

public import Conway99.Crossings

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

lemma full_mass (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    mass G (G.neighborFinset x) (G.neighborFinset y) = 26 := by
  have n : y ∉ G.neighborFinset x := by simp [(mem_across.mp xy).2]
  have k : hit G (G.neighborFinset x) y = 2 := by
    rw [hit_nbr h]
    simp [edge, (mem_across.mp (reverse xy)).1, (mem_across.mp (reverse xy)).2]
  have E (u : V) (hu : u ∈ G.neighborFinset x) : hit G (G.neighborFinset y) u = 2 - edge G y u := by
    have ne : u ≠ y := by rintro rfl; exact n hu
    rw [hit_nbr h, ite_eq_right ne, zero_add, Rigidity.symm]
  unfold mass
  rw [sum_congr rfl E, sum_sub_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    h.regular x, nsmul_eq_mul]
  unfold hit at k
  omega

lemma free_split (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) (S : Finset V) :
    mass G S (free G x y) = mass G S (G.neighborFinset x) -
      mass G S (common G x y) - mass G S (tips G x y) := by
  have hd : Disjoint (G.neighborFinset x \ (common G x y ∪ tips G x y))
      (common G x y ∪ tips G x y) := disjoint_left.mpr fun _ e => (mem_sdiff.mp e).2
  have eq := mass_union (G := G) hd S
  have sub := union_subset (common_sub G x y) (tips_sub G x y)
  rw [sdiff_union_of_subset sub, mass_union (common_tips h xy)] at eq
  unfold free
  linarith

lemma free_mass (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    mass G (free G x y) (free G y x) = 18 + directions G x y := by
  have c : mass G (common G x y) (common G x y) = 0 :=
    sum_eq_zero fun _ ha => hit_zero fun _ hb => independent h xy ha hb
  have v := cross_mass h (reverse xy)
  have w := adjacent_mass h (common_sub G y x)
  rw [common_symm G y x] at v w
  rw [free_split h (reverse xy), common_symm G y x, mass_symm _ (G.neighborFinset y),
      mass_symm _ (common G x y), mass_symm _ (tips G y x)]
  simp only [free_split h xy]
  rw [full_mass h (reverse xy), mass_symm (G.neighborFinset y), w, two h xy,
    mass_symm (G.neighborFinset y), tips_other h xy, adjacent_mass h (common_sub G x y), two h xy,
    c, cross_mass h xy, tips_other h (reverse xy), mass_symm (tips G y x) (common G x y), v,
    mass_symm (tips G y x)]
  unfold directions
  ring

lemma free_part (fz : z ∈ far G x y) (e : turn G x y z = 0) :
    free G x y ∩ G.neighborFinset z = common G x z := by
  ext u
  simp only [free, mem_inter, mem_sdiff, mem_union, SimpleGraph.mem_neighborFinset, mem_common]
  refine ⟨fun p => ⟨p.1.1,p.2⟩, fun p => ⟨⟨p.1, ?_⟩,p.2⟩⟩
  rintro (q|q)
  · exact (mem_far.mp fz).2.2 _ (mem_common.mpr q) p.2
  · have l : 0 < turn G x y z := hit_pos.mpr ⟨u,q,p.2⟩
    omega

def unmarked (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : ℤ :=
  if turn G x y z = 0 ∧ turn G y x z = 0 then turn G z x y else 0

lemma unmarked_sum (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    ∑ z ∈ far G x y, unmarked G x y z ≤ 18 + directions G x y := by
  have k (z : V) (fz : z ∈ far G x y) :
      unmarked G x y z ≤ sharedMass G (free G x y) (free G y x) z := by
    unfold unmarked sharedMass
    split
    · rename_i e
      rw [free_part fz e.1, free_part (show z ∈ far G y x by rw [far_symm]; exact fz) e.2,
        turn_mass h, common_symm G z x, common_symm G z y, mass_symm]
    · exact mass_nonneg _ _
  refine (sum_le_sum k).trans ?_
  rw [← free_mass h xy, ← shared_sum h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mass_nonneg _ _

end Conway99.Diagonal
