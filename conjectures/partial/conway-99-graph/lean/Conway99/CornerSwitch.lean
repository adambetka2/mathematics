module

public import Conway99.DoubleDirections

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

def sign (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  1 + coveredTriples G x y - directions G x y

def occurrence (G : SimpleGraph V) [DecidableRel G.Adj] (x a : V) (s : ℤ) :=
  ∃ y ∈ across G x, a ∈ common G x y ∧ sign G x y = s

lemma sign_one (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    sign G x y = 1 ↔ directions G x y = 0 := by
  have K := closed_le h xy
  have L := direction_bounds h xy
  unfold sign
  by_cases e : directions G x y = 2
  · rw [double,ite_eq_left e] at K
    omega
  · rw [no_closed h xy e]
    omega

lemma sum_sign (h : G.IsSRGWith 99 14 1 2) (x : V) :
    0 ≤ ∑ y ∈ across G x, sign G x y := by
  simp only [sign, sum_add_distrib, sum_sub_distrib, sum_const, count_across h, nsmul_eq_mul]
  have := direction_total h x
  omega

lemma opposite_sign (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852)
    (xy : y ∈ across G x) (xz : z ∈ across G x) (q : common G x z = tips G x y) :
    sign G x z = -sign G x y := by
  have E : ∑ i, ∑ j ∈ across G i, sign G i j = 0 := by
    simp only [sign,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
      h.card,count_across h]
    change _ + triples G - prisms G = 0
    rw [grid_count h,prism_count h,(exceptional_count h p).1,p]
    norm_num
  have L := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_sign h i)).mp E x (mem_univ _)
  have fex : ∀ t, ∃ w, t ∈ across G x → w ∈ across G x ∧ common G x w = tips G x t := by
    intro t
    by_cases ht : t ∈ across G x
    · obtain ⟨w,hw,q'⟩ := other_corner h ht
      exact ⟨w,fun _ => ⟨hw,q'⟩⟩
    exact ⟨x,fun a => (ht a).elim⟩
  choose f e using fex
  have K (t : V) (ht : t ∈ across G x) : 0 ≤ sign G x t + sign G x (f t) := by
    have := direction_cost h ht (e t ht).1 (e t ht).2
    unfold sign
    omega
  have T : (∑ t ∈ across G x, (sign G x t + sign G x (f t))) = 0 := by
    rw [sum_add_distrib,sum_opposite h x f e,L,add_zero]
  have M := (sum_eq_zero_iff_of_nonneg K).mp T y xy
  rw [corner_unique h (e y xy).1 xz ((e y xy).2.trans q.symm)] at M
  omega

lemma prism_diagonal (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    2 * directions G x y =
      ∑ r ∈ bases G, if square G x y ⊆ r.1 ∪ r.2 then (1 : ℤ) else 0 := by
  rw [two_mul, direction_symm G x y]
  conv_lhs => rhs; rw [direction_symm G y x]
  rw [prism_fiber h (reverse xy),prism_fiber h xy,← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨s,t⟩ r
  have d := (mem_bases.mp r).2.2.1
  by_cases f : square G x y ⊆ s ∪ t
  · have xs : x ∈ s ∪ t := f (by simp [square])
    have ys : y ∈ s ∪ t := f (by simp [square])
    rcases mem_union.mp xs with k|k
    · have a := cross_point r xy k ys
      have n := disjoint_left.mp d k
      simp [a,k,n,f]
    · have a := cross_point (bases_swap r) xy k (show y ∈ t ∪ s by rwa [union_comm])
      have n := disjoint_right.mp d k
      simp [a,k,n,f]
  · have q : ¬ (x ∈ s ∧ y ∈ t) := fun j => f (square_in_prism h xy r j.1 j.2)
    have m : ¬ (y ∈ s ∧ x ∈ t) := fun j => f (by
      rw [square_symm]
      exact square_in_prism h (reverse xy) r j.1 j.2)
    simp only [q,m,f,↓reduceIte,add_zero]

lemma grid_diagonal (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    coveredTriples G x y =
      ∑ S ∈ grids G, if square G x y ⊆ S then (1 : ℤ) else 0 := by
  rw [grid_fiber h xy]
  refine sum_congr rfl fun s gs => if_congr ?_ rfl rfl
  exact ⟨fun d => insert_subset d.1 (insert_subset d.2 (grid_closure h gs d.1 d.2 (mem_across.mp xy).1)),
    fun l => ⟨l (by simp [square]),l (by simp [square])⟩⟩

lemma sign_square (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (ab : b ∈ across G a) (e : square G x y = square G a b) : sign G x y = sign G a b := by
  have P := prism_diagonal h xy
  rw [e, ← prism_diagonal h ab] at P
  unfold sign
  rw [grid_diagonal h xy, e, ← grid_diagonal h ab]
  omega

lemma reverse_occurrence (h : G.IsSRGWith 99 14 1 2) {s : ℤ} (l : occurrence G x a s) :
    occurrence G a x s := by
  obtain ⟨y,xy,ha,hy⟩ := l
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((common G x y).erase a).card by
    rw [card_erase_of_mem ha,two h xy]; decide)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ab,e,q⟩ := dual_corners h xy ha hb ba.symm
  exact ⟨b,ab,by rw [e];simp,(sign_square h xy ab q).symm.trans hy⟩

lemma switch (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852)
    {s : ℤ} (l : occurrence G x a s) (xb : G.Adj x b) (ab : G.Adj a b) :
    occurrence G x b (-s) := by
  obtain ⟨y,xy,ha,hy⟩ := l
  obtain ⟨z,xz,q⟩ := other_corner h xy
  exact ⟨z,xz,by rw [q]; exact mem_tips.mpr ⟨xb,a,ha,ab.symm⟩, by rw [opposite_sign h p xy xz q, hy]⟩

lemma across_mate (h : G.IsSRGWith 99 14 1 2) (p : (prismPairs G).card = 852)
    {s : ℤ} (l : occurrence G x a s) (xa : G.Adj x a) (xb : G.Adj x b) (ab : G.Adj a b) :
    occurrence G x b s := by
  have u := switch h p (reverse_occurrence h l) ab xb
  have v := switch h p (reverse_occurrence h u) xb.symm xa.symm
  simpa only [neg_neg] using reverse_occurrence h v

end Conway99.Diagonal
