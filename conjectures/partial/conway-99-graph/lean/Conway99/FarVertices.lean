module

public import Conway99.WingCounts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

lemma two_eq (h : G.IsSRGWith 99 14 1 2) (n : x ≠ y) (d : a ≠ b)
    (xa : G.Adj x a) (ya : G.Adj y a) (xb : G.Adj x b) (yb : G.Adj y b) :
    common G x y = {a,b} := by
  have l : y ∈ across G x := mem_across.mpr ⟨n, fun e => d (unique h e xa ya xb yb)⟩
  apply Eq.symm
  exact eq_of_subset_of_card_le (insert_subset (mem_common.mpr ⟨xa,ya⟩)
    (singleton_subset_iff.mpr (mem_common.mpr ⟨xb,yb⟩))) (by rw [two h l, card_pair d])

lemma both (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (l : 2 ≤ hit G (common G x y) z) : z = x ∨ z = y := by
  obtain ⟨p,q,d,c⟩ := card_eq_two.mp (two h xy)
  obtain ⟨xp,yp⟩ := mem_common.mp (show p ∈ common G x y by rw [c]; simp)
  obtain ⟨xq,yq⟩ := mem_common.mp (show q ∈ common G x y by rw [c]; simp)
  have hz : G.Adj z p ∧ G.Adj z q := by
    simp only [c, hit, sum_insert (show p ∉ ({q} : Finset V) by simp [d]), sum_singleton, edge] at l
    split_ifs at l <;> first | omega | exact ⟨by assumption,by assumption⟩
  have he := two_eq h d (mem_across.mp xy).1 xp.symm xq.symm yp.symm yq.symm
  have ht : z ∈ common G p q := mem_common.mpr ⟨hz.1.symm,hz.2.symm⟩
  simpa only [he, mem_insert, mem_singleton] using ht

lemma hit_all (s : S ⊆ G.neighborFinset x) : hit G S x = S.card := by
  rw [hit_eq, inter_eq_left.mpr s]

lemma far_indicator (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) (z : V) :
    mark (far G x y) z =
    1 - edge G z x - edge G z y - hit G (common G x y) z +
    (if z = x then 1 else 0) + (if z = y then 1 else 0) +
    mark (common G x y) z + mark (tips G x y) z + mark (tips G y x) z := by
  have d := mem_across.mp xy
  have d' := mem_across.mp (reverse xy)
  rw [Rigidity.symm (G := G) z x, Rigidity.symm (G := G) z y]
  by_cases zx : z = x
  · subst z
    rw [hit_all (common_sub G x y)]
    simp [mark, edge, d.1, d'.2, two h xy]
  by_cases zy : z = y
  · subst z
    rw [hit_all (show common G x y ⊆ G.neighborFinset y from inter_subset_right)]
    simp [mark, edge, d'.1, d.2, two h xy]
  by_cases xz : G.Adj x z
  · have l := tip_hit h (y := y) xz
    have ns : z ∉ tips G y x := fun hz => tip_private h (reverse xy) hz xz
    have nf : z ∉ far G x y := fun hz => (mem_across.mp (mem_far.mp hz).1).2 xz
    rw [l, mark_zero _ ns, mark_zero _ nf]
    by_cases yz : G.Adj y z <;> simp [mark, edge, xz, yz, zx, zy]
    ring
  by_cases yz : G.Adj y z
  · have l := tip_hit h (y := x) yz
    have ns : z ∉ tips G x y := fun hz => tip_private h xy hz yz
    have nf : z ∉ far G x y := fun hz => (mem_across.mp (mem_far.mp hz).2.1).2 yz
    rw [common_symm G x y, l, mark_zero _ ns, mark_zero _ nf]
    simp [mark, edge, xz, yz, zx, zy]
  have k : hit G (common G x y) z ≤ 1 := by
    by_contra! e
    exact (both h xy (by omega : 2 ≤ hit G (common G x y) z)).elim zx zy
  by_cases f : z ∈ far G x y
  · rw [hit_zero (mem_far.mp f).2.2, show mark (far G x y) z = 1 by simp only [mark, f, ↓reduceIte]]
    simp [mark, edge, zx, zy, xz, yz]
  have p : 0 < hit G (common G x y) z := by
    by_contra m
    apply f
    exact mem_far.mpr ⟨mem_across.mpr ⟨Ne.symm zx,xz⟩, mem_across.mpr ⟨Ne.symm zy,yz⟩,
      fun a ha za => m (hit_pos.mpr ⟨a,ha,za⟩)⟩
  rw [mark_zero _ f, show hit G (common G x y) z = 1 by omega]
  simp [mark, edge, zx, zy, xz, yz]

lemma far_size (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    (far G x y).card = 51 := by
  have K := sum_congr (s₁ := univ) rfl fun z _ => far_indicator h xy z
  simp_rw [Rigidity.symm (G := G) _ x, Rigidity.symm (G := G) _ y] at K
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, mark_sum, total h, degree h,
    sum_ite_eq', mem_univ, ↓reduceIte, card_univ, h.card, two h xy, tips_card h xy,
    tips_card h (reverse xy), nsmul_eq_mul] at K
  omega

lemma sum_edge_hit (h : G.IsSRGWith 99 14 1 2) (a : V) (S : Finset V) :
    ∑ z, edge G z a * hit G S z =
      12 * mark S a + 2 * S.card - hit G S a := by
  have e := moment h {a} S
  have k : (({a} ∩ S : Finset V).card : ℤ) = mark S a := by
    by_cases ha : a ∈ S
    · simp [mark, ha]
    · simp [mark, ha, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr ha)]
  rw [k] at e
  simpa [mass, hit] using e

lemma turn_sum (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    ∑ z ∈ far G x y, turn G x y z = 20 + directions G x y := by
  have px : x ∉ tips G x y := by simp
  have py : y ∉ tips G x y := by simp [show ¬ G.Adj x y from (mem_across.mp xy).2]
  have ix : hit G (tips G x y) x = 2 := by rw [hit_all (tips_sub G x y), tips_card h xy]; rfl
  have iy : hit G (tips G x y) y = 0 := hit_zero fun _ hu => tip_private h xy hu
  have K := sum_mark_hit (G := G) (far G x y) (tips G x y)
  rw [sum_congr rfl fun z _ => congrArg (· * hit G (tips G x y) z) (far_indicator h xy z)] at K
  simp only [add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib, total h,
    sum_edge_hit h, moment h, disjoint_iff_inter_eq_empty.mp (common_tips h xy),
    ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ, ↓reduceIte, sum_mark_hit, two h xy,
    tips_card h xy, card_empty, Nat.cast_zero, cross_mass h xy, tip_mass h xy, ix, iy,
    mark_zero _ px, mark_zero _ py] at K
  rw [mass_symm (G := G) (tips G y x) (tips G x y)] at K
  unfold turn directions
  exact K.symm.trans (by ring)

end Conway99.Diagonal
