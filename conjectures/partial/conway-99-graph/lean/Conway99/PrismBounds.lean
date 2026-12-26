module

public import Conway99.PrismIncidence
public import Conway99.GridRecognition

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

lemma prism_exists (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    0 < directions G x y ↔ ∃ r ∈ bases G, x ∈ r.1 ∧ y ∈ r.2 := by
  rw [prism_fiber h xy,sum_boole]
  simp [card_pos,Finset.Nonempty]

lemma square_in_prism (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (r : (S,T) ∈ bases G) (xs : x ∈ S) (yt : y ∈ T) : square G x y ⊆ S ∪ T := by
  obtain ⟨s,t,d,_⟩ := mem_bases.mp r
  obtain ⟨a,sa,ya⟩ := hit_pos.mp (show 0 < hit G S y by rw [base_hit h (bases_swap r) yt]; decide)
  obtain ⟨b,tb,xb⟩ := hit_pos.mp (show 0 < hit G T x by rw [base_hit h r xs]; decide)
  have nx := (mem_across.mp xy).2
  have xa : x ≠ a := fun e => nx (e.symm ▸ ya.symm)
  have yb : y ≠ b := fun e => nx (e.symm ▸ xb)
  have ab : a ≠ b := fun e => disjoint_left.mp d sa (e.symm ▸ tb)
  rw [square, two_eq h (mem_across.mp xy).1 ab (s.isClique xs sa xa) ya xb (t.isClique yt tb yb)]
  exact insert_subset (mem_union_left _ xs) (insert_subset (mem_union_right _ yt)
    (insert_subset (mem_union_left _ sa) (singleton_subset_iff.mpr (mem_union_right _ tb))))

lemma cross_point (r : (S,T) ∈ bases G) (xy : y ∈ across G x)
    (xs : x ∈ S) (ys : y ∈ S ∪ T) : y ∈ T := by
  obtain ⟨s,_,_,_⟩ := mem_bases.mp r
  exact (mem_union.mp ys).resolve_left fun a => (mem_across.mp xy).2
    (s.isClique xs a (mem_across.mp xy).1)

theorem uncovered_iff (h : G.IsSRGWith 99 14 1 2) {Q : Finset V} :
    Q ∈ uncovered G ↔ Q.card = 4 ∧ (∀ x ∈ Q, hit G Q x = 2) ∧
      ∀ p ∈ prismPairs G, ¬ Q ⊆ p.biUnion id := by
  constructor
  · intro l
    obtain ⟨sz,H⟩ := mem_uncovered.mp l
    refine ⟨sz,fun x hx => (H x hx).1,?_⟩
    intro p hp sub
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hp).1).2
    have r := mem_pair.mp hp
    simp only [biUnion_insert,singleton_biUnion,id_eq] at sub
    obtain ⟨x,xs⟩ := card_pos.mp (show 0 < Q.card by omega)
    have c := inside_count (G := G) xs
    rw [sz,(H x xs).1,sum_boole] at c
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((across G x).filter (· ∈ Q)).card by omega)
    obtain ⟨xy,ys⟩ := mem_filter.mp hy
    have e : 0 < directions G x y := by
      apply (prism_exists h xy).mpr
      rcases mem_union.mp (sub xs) with ax|bx
      · exact ⟨_,r,ax,cross_point r xy ax (sub ys)⟩
      · exact ⟨_,bases_swap r,bx,cross_point (bases_swap r) xy bx (by rw [union_comm]; exact sub ys)⟩
    rw [(H x xs).2 y ys xy] at e
    omega
  · rintro ⟨sz,k,no⟩
    refine mem_uncovered.mpr ⟨sz,fun x xs => ⟨k x xs,fun y ys xy => ?_⟩⟩
    apply le_antisymm _ (direction_bounds h xy).1
    by_contra! p
    obtain ⟨⟨a,b⟩,r,ax,by'⟩ := (prism_exists h xy).mp p
    apply no _ (mem_pair.mpr r)
    rw [square_unique xy xs ys sz (k x xs) (k y ys) h]
    simpa only [biUnion_insert,singleton_biUnion,id_eq] using square_in_prism h xy r ax by'

lemma closed_le (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    coveredTriples G x y ≤ double (directions G x y) := by
  by_cases a : directions G x y = 2
  · rw [double,a,ite_eq_left rfl]
    refine le_trans (sum_le_sum ?_) (sum_double h xy)
    intro z _
    unfold closed double
    split_ifs <;> omega
  · rw [no_closed h xy a, double, ite_eq_right a]

lemma diagonal_lower (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    1 + coveredTriples G x y ≤ directions G x y + (if directions G x y = 0 then 1 else 0) := by
  have K := closed_le h xy
  have L := direction_bounds h xy
  unfold double at K
  split_ifs at * <;> omega

theorem prism_balance (h : G.IsSRGWith 99 14 1 2) :
    3 * (prismPairs G).card ≤ 2079 + 9 * (grids G).card ∧
    2079 + 9 * (grids G).card ≤ 3 * (prismPairs G).card + (uncovered G).card := by
  have L := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := across G x) fun _ xy =>
    diagonal_lower h xy
  simp only [coveredTriples, sum_add_distrib, sum_const, count_across h, card_univ, h.card,
    nsmul_eq_mul] at L
  change _ + triples G ≤ prisms G + squares G at L
  have M := prism_capacity h
  rw [prism_count h, grid_count h] at L M
  rw [uncovered_count h] at L
  omega

theorem prism_grid_bound (h : G.IsSRGWith 99 14 1 2) :
    27 * (prismPairs G).card + 36 * (grids G).card + (uncovered G).card ≤ 24948 := by
  have L := prism_moment h
  rw [prism_count h,grid_count h,uncovered_count h] at L
  omega

theorem prism_uncovered_bound (h : G.IsSRGWith 99 14 1 2) :
    39 * (prismPairs G).card + (uncovered G).card ≤ 33264 := by
  have := prism_grid_bound h
  have := prism_balance h
  omega

theorem prism_endpoint (h : G.IsSRGWith 99 14 1 2) :
    (prismPairs G).card ≤ 851 ∨
    ((prismPairs G).card = 852 ∧ (grids G).card = 53 ∧ (uncovered G).card ≤ 36) := by
  have := prism_grid_bound h
  have := prism_balance h
  omega

end Conway99.Diagonal
