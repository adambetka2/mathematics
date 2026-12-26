module

public import Conway99.TripleFork

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

lemma tip_across (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (hu : u ∈ tips G y x) : u ∈ across G x :=
  mem_across.mpr ⟨fun e => (mem_across.mp (reverse xy)).2 (e.symm ▸ (mem_tips.mp hu).1),
    tip_private h (reverse xy) hu⟩

lemma cross_tips (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (p : directions G x y = 2) (hu : u ∈ tips G y x) (hv : v ∈ tips G y x)
    (ne : u ≠ v) (ha : a ∈ common G x y) (ua : G.Adj u a)
    (xb : G.Adj x b) (ab : G.Adj a b) : G.Adj b v := by
  have hb : b ∈ tips G x y := mem_tips.mpr ⟨xb,a,ha,ab.symm⟩
  have k := all_linked h xy p hb
  obtain ⟨t,ht,bt⟩ := hit_pos.mp (show 0 < hit G (tips G y x) b by omega)
  have e : tips G y x = {u,v} := (eq_of_subset_of_card_le
    (insert_subset hu (singleton_subset_iff.mpr hv)) (by rw [tips_card h (reverse xy),card_pair ne])).symm
  simp only [e,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · have := unique h ab (mem_common.mp ha).1.symm xb.symm ua.symm bt
    exact ((mem_across.mp (tip_across h xy hu)).1 this).elim
  · exact bt

lemma opposite_fork (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (p : directions G x y = 2) (hu : u ∈ tips G y x) (hv : v ∈ tips G y x)
    (ne : u ≠ v) : u ∈ across G x ∧ v ∈ far G x u ∧ turn G x u v = 2 := by
  have xu := tip_across h xy hu
  have xv := tip_across h xy hv
  obtain ⟨yu,a,ha,ua⟩ := mem_tips.mp hu
  obtain ⟨yv,b,hb,vb⟩ := mem_tips.mp hv
  rw [common_symm G y x] at ha hb
  obtain ⟨xa,ya⟩ := mem_common.mp ha
  obtain ⟨xb,yb⟩ := mem_common.mp hb
  obtain ⟨s,xs,as'⟩ := triangle h xa
  obtain ⟨t,xt,bt⟩ := triangle h xb
  have sv := cross_tips h xy p hu hv ne ha ua xs as'
  have tu := cross_tips h xy p hv hu ne.symm hb vb xt bt
  have ns : s ≠ b := fun e => independent h xy ha hb (e ▸ as')
  have C : common G x v = {s,b} := two_eq h (mem_across.mp xv).1 ns xs sv.symm xb vb
  have B : common G x v = tips G x u := by
    refine eq_of_subset_of_card_le ?_ (by rw [tips_card h xu,two h xv])
    rw [C]
    exact insert_subset (mem_tips.mpr ⟨xs,a,mem_common.mpr ⟨xa,ua⟩,as'.symm⟩)
      (singleton_subset_iff.mpr (mem_tips.mpr ⟨xb,t,mem_common.mpr ⟨xt,tu.symm⟩,bt⟩))
  have uv := mem_across.mpr ⟨ne,tips_independent h (reverse xy) hu hv⟩
  exact ⟨xu,mem_far.mpr ⟨xv,uv,fun _ e => corner_avoids h xu B e⟩,(full_turn h xu xv).mpr B⟩

def contribution (G : SimpleGraph V) [DecidableRel G.Adj] (x y u v : V) : ℤ :=
  if directions G x y = 2 ∧ u ∈ tips G y x ∧ v ∈ tips G y x ∧ u ≠ v then 1 else 0

lemma tip_pair_sum (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    (∑ u, ∑ v, contribution G x y u v) = 2 * double (directions G x y) := by
  let T := tips G y x
  have ct : T.card = 2 := tips_card h (reverse xy)
  by_cases d : directions G x y = 2
  · have K (u : V) : ∑ v, contribution G x y u v = mark T u := by
      unfold contribution mark
      by_cases hu : u ∈ T
      · change (∑ v, if directions G x y = 2 ∧ u ∈ T ∧ v ∈ T ∧ u ≠ v then (1 : ℤ) else 0) = _
        simp only [d,hu,true_and,↓reduceIte,sum_boole]
        rw [show univ.filter (fun v => v ∈ T ∧ u ≠ v) = T.erase u by
          ext; simp [and_comm,ne_comm]]
        rw [card_erase_of_mem hu,ct]
        rfl
      · simp only [T] at hu ⊢
        simp only [hu,false_and,and_false,↓reduceIte,sum_const_zero]
    rw [sum_congr rfl fun u _ => K u,mark_sum,ct,double,ite_eq_left d]
    rfl
  · simp [contribution,double,d]

lemma fork_contribution (h : G.IsSRGWith 99 14 1 2) (x u v : V) :
    (∑ y ∈ across G x, contribution G x y u v) ≤ forkWeight G x u v := by
  let S := (across G x).filter (fun y =>
    directions G x y = 2 ∧ u ∈ tips G y x ∧ v ∈ tips G y x ∧ u ≠ v)
  have K : (∑ y ∈ across G x, contribution G x y u v) = S.card := by
    simp only [contribution,S,sum_boole]
  rw [K,forkWeight,fork]
  split
  · have l : S ⊆ tips G u x ∩ G.neighborFinset v := by
      intro y hy
      obtain ⟨_,_,yu,yv,_⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨(mutual_tip G x y u).mp yu,(G.mem_neighborFinset _ _).mpr
        (mem_tips.mp yv).1.symm⟩
    have r : S ⊆ tips G v x ∩ G.neighborFinset u := by
      intro y hy
      obtain ⟨_,_,yu,yv,_⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨(mutual_tip G x y v).mp yv,(G.mem_neighborFinset _ _).mpr
        (mem_tips.mp yu).1.symm⟩
    simp only [turn,hit_eq]
    exact le_min (by exact_mod_cast card_le_card l) (by exact_mod_cast card_le_card r)
  · rename_i e
    have z : S = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨xy,p,hu,hv,ne⟩ := mem_filter.mp hy
      exact e (opposite_fork h xy p hu hv ne).2.2
    rw [z,card_empty,Nat.cast_zero]

lemma double_forks (h : G.IsSRGWith 99 14 1 2) (x : V) :
    2 * (∑ y ∈ across G x, double (directions G x y)) ≤
    ∑ u ∈ across G x, ∑ v ∈ far G x u, forkWeight G x u v := by
  have e (y : V) (hy : y ∈ across G x) :
      2 * double (directions G x y) =
      ∑ u ∈ across G x, ∑ v ∈ far G x u, contribution G x y u v := by
    rw [← tip_pair_sum h hy]
    symm
    rw [sum_congr rfl fun u _ => show (∑ v ∈ far G x u, contribution G x y u v) =
      ∑ v, contribution G x y u v from sum_subset (subset_univ _) (fun v _ n => by
        unfold contribution
        split
        · rename_i t
          exact (n (opposite_fork h hy t.1 t.2.1 t.2.2.1 t.2.2.2).2.1).elim
        · rfl)]
    apply sum_subset (subset_univ _)
    intro u _ n
    apply sum_eq_zero
    intro v _
    unfold contribution
    split
    · rename_i t
      exact (n (opposite_fork h hy t.1 t.2.1 t.2.2.1 t.2.2.2).1).elim
    · rfl
  rw [mul_sum,sum_congr rfl e,sum_comm]
  exact sum_le_sum fun u _ => by
    rw [sum_comm]
    exact sum_le_sum fun v _ => fork_contribution h x u v

lemma fork_total (h : G.IsSRGWith 99 14 1 2) :
    2 * (prisms G + squares G - 8316) ≤ forks G := by
  have K (x y : V) (xy : y ∈ across G x) :
      double (directions G x y) = directions G x y + (if directions G x y = 0 then 1 else 0) - 1 := by
    have := direction_bounds h xy
    unfold double
    split_ifs <;> omega
  have L := sum_le_sum (s := univ) fun x _ => double_forks h x
  rw [← mul_sum, sum_congr rfl fun x _ => sum_congr rfl fun y hy => K x y hy] at L
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,count_across h,card_univ,h.card] at L
  unfold prisms squares forks
  norm_num only at L
  exact L

theorem double_bound (h : G.IsSRGWith 99 14 1 2) :
    180 * ((prismPairs G).card : ℤ) + 24 * (uncovered G).card + bareTriples G ≤
    149688 + 72 * (grids G).card := by
  have K := fork_limit h
  have L := fork_total h
  rw [prism_count h,grid_count h] at K
  rw [prism_count h,uncovered_count h] at L
  omega

lemma bare_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ bareTriples G := by
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => ?_
  unfold bareWeight bare
  split <;> norm_num

theorem square_trade (h : G.IsSRGWith 99 14 1 2) :
    9 * (prismPairs G).card + (uncovered G).card ≤ 7676 := by
  have K := prism_grid_bound h
  have L := double_bound h
  have := bare_nonneg G
  omega

theorem exceptional_count (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852) :
    (grids G).card = 53 ∧ 24 * ((uncovered G).card : ℤ) + bareTriples G ≤ 144 ∧
      (uncovered G).card ≤ 6 := by
  have K := prism_endpoint h
  have L := double_bound h
  have := bare_nonneg G
  omega

end Conway99.Diagonal
