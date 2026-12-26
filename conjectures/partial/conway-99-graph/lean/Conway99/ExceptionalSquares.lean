module

public import Conway99.CornerSwitch

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

def exceptional (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (across G x).filter (fun y => sign G x y = 1)

def involved (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter (fun x => (exceptional G x).Nonempty)

lemma involved_of (l : occurrence G x a 1) : x ∈ involved G := by
  obtain ⟨y,xy,_,e⟩ := l
  exact mem_filter.mpr ⟨mem_univ _,y,mem_filter.mpr ⟨xy,e⟩⟩

lemma involved_exists (l : x ∈ involved G) : ∃ y ∈ across G x, sign G x y = 1 := by
  obtain ⟨y,hy⟩ := (mem_filter.mp l).2
  exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩

lemma tip_occurrence (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852)
    (xy : y ∈ across G x) (q : sign G x y = 1) (hu : u ∈ tips G x y) : occurrence G x u 1 := by
  obtain ⟨xu,a,ha,ua⟩ := mem_tips.mp hu
  exact across_mate h p ⟨y,xy,ha,q⟩ (mem_common.mp ha).1 xu ua.symm

lemma involved_degree (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852)
    (l : x ∈ involved G) : 4 ≤ hit G (involved G) x := by
  obtain ⟨y,xy,q⟩ := involved_exists l
  have K : common G x y ∪ tips G x y ⊆ involved G ∩ G.neighborFinset x := by
    refine subset_inter ?_ (union_subset (common_sub G x y) (tips_sub G x y))
    intro a ha
    apply involved_of (a := x)
    apply reverse_occurrence h
    rcases mem_union.mp ha with m|m
    · exact ⟨y,xy,m,q⟩
    · exact tip_occurrence h p xy q m
  have e := card_le_card K
  rw [card_union_of_disjoint (common_tips h xy), two h xy,tips_card h xy] at e
  rw [hit_eq]
  omega

lemma involved_count (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852)
    (l : x ∈ involved G) : 3 ≤ (exceptional G x).card := by
  obtain ⟨y,xy,q⟩ := involved_exists l
  obtain ⟨a,b,d,e⟩ := card_eq_two.mp (tips_card h xy)
  have ha : a ∈ tips G x y := by rw [e];simp
  have hb : b ∈ tips G x y := by rw [e];simp
  obtain ⟨r,xr,ar,tr⟩ := tip_occurrence h p xy q ha
  obtain ⟨s,xs,bs,ts⟩ := tip_occurrence h p xy q hb
  have yr : y ≠ r := fun j => disjoint_left.mp (common_tips h xy) (j.symm ▸ ar) ha
  have ys : y ≠ s := fun j => disjoint_left.mp (common_tips h xy) (j.symm ▸ bs) hb
  have rs : r ≠ s := by
    rintro rfl
    have H := two_eq h (mem_across.mp xr).1 d (mem_common.mp ar).1 (mem_common.mp ar).2
      (mem_common.mp bs).1 (mem_common.mp bs).2
    have L := opposite_sign h p xy xr (H.trans e.symm)
    omega
  have m : ({y,r,s} : Finset V) ⊆ exceptional G x :=
    insert_subset (mem_filter.mpr ⟨xy,q⟩) (insert_subset (mem_filter.mpr ⟨xr,tr⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨xs,ts⟩)))
  exact (card_eq_three.mpr ⟨y,r,s,yr,ys,rs,rfl⟩).ge.trans (card_le_card m)

lemma involved_size (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852) :
    (involved G).card ≤ 8 := by
  have K (x : V) : 3 * mark (involved G) x ≤
      ∑ y ∈ across G x, if directions G x y = 0 then (1 : ℤ) else 0 := by
    rw [sum_boole]
    have eq : (across G x).filter (fun y => directions G x y = 0) = exceptional G x := by
      exact filter_congr (fun _ xy => (sign_one h xy).symm)
    rw [eq]
    by_cases q : x ∈ involved G
    · rw [mark,ite_eq_left q]
      have := involved_count h p q
      omega
    · rw [mark_zero _ q]
      omega
  have k := sum_le_sum (s := univ) fun x _ => K x
  rw [← mul_sum, mark_sum] at k
  change _ ≤ squares G at k
  rw [uncovered_count h] at k
  have := (exceptional_count h p).2.2
  omega

lemma four_degree (h : G.IsSRGWith 99 14 1 2) (m : S.card ≤ 8)
    (k : ∀ x ∈ S, 4 ≤ hit G S x) : S = ∅ := by
  have e : 4 * (S.card : ℤ) ≤ mass G S S := by
    simpa [mass,mul_comm] using sum_le_sum (s := S) fun x hx => k x hx
  have g (x : V) : hit G S x + 12 * mark S x ≤ hit G S x * hit G S x := by
    by_cases a : x ∈ S
    · rw [mark,ite_eq_left a]
      nlinarith [k x a]
    rw [mark_zero _ a]
    rcases le_or_gt (hit G S x) 0 with l|l <;> nlinarith
  have L := sum_le_sum (s := univ) fun x _ => g x
  rw [sum_add_distrib, total h,← mul_sum,mark_sum,moment h,inter_self] at L
  by_contra l
  have n : (0 : ℤ) < S.card := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp l)
  have r : (S.card : ℤ) ≤ 8 := by omega
  nlinarith [mul_nonneg n.le (sub_nonneg.mpr r)]

theorem covered_endpoint (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852) :
    ∀ x, ∀ y ∈ across G x, 0 < directions G x y := by
  have e := four_degree h (involved_size h p) fun _ hx => involved_degree h p hx
  intro x y xy
  have q : x ∉ involved G := by simp [e]
  have z : directions G x y ≠ 0 := fun f => q (mem_filter.mpr
    ⟨mem_univ _,y,mem_filter.mpr ⟨xy,(sign_one h xy).mpr f⟩⟩)
  have := direction_bounds h xy
  omega

theorem no_exceptional (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852)
    (xy : y ∈ across G x) : directions G x y = 1 + coveredTriples G x y := by
  obtain ⟨z,xz,k⟩ := other_corner h xy
  have a := opposite_sign h p xy xz k
  have b := diagonal_lower h xy
  have c := diagonal_lower h xz
  rw [ite_eq_right (covered_endpoint h p _ _ xy).ne'] at b
  rw [ite_eq_right (covered_endpoint h p _ _ xz).ne'] at c
  unfold sign at a
  omega

theorem square_endpoint (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852) :
    (grids G).card = 53 ∧ uncovered G = ∅ ∧ bareTriples G ≤ 144 := by
  obtain ⟨a,b,_⟩ := exceptional_count h p
  have e : squares G = 0 := by
    exact sum_eq_zero fun x _ => sum_eq_zero fun y xy => ite_eq_right (covered_endpoint h p _ _ xy).ne'
  rw [uncovered_count h] at e
  refine ⟨a,card_eq_zero.mp (by omega),by omega⟩

end Conway99.Diagonal
