module

public import Conway99.FaultPairs

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

lemma rotate_active (h : G.IsSRGWith 99 14 1 2) (m : y ∈ active G x)
    (e : common G x y = {a,b}) : b ∈ active G a ∧ common G a b = {x,y} := by
  obtain ⟨xy,hp⟩ := mem_filter.mp m
  obtain ⟨u,v,w⟩ := dual_corners h xy (by rw [e]; simp : a ∈ common G x y)
    (by rw [e]; simp : b ∈ common G x y) (pair_different h xy e)
  have E := prism_diagonal h xy
  rw [w,← prism_diagonal h u] at E
  exact ⟨mem_filter.mpr ⟨u,by omega⟩,v⟩

lemma shift_point (m : y ∈ active G x) (q : r.parent y = a) (p : Root G a false)
    (ij : i ≠ j) (u : p.pt i s = x) (v : p.pt j t = y) :
    p.point i j (!s) t = r.shift y := by
  have K := r.parent_triangle m
  rw [q] at K
  have U := p.touch i (!s)
  have T := p.flip i s
  rw [u] at T
  have E := unique r.h K.1 T U K.2.1 K.2.2.1
  apply p.point_eq ij
  · intro l
    exact (mem_across.mp (active_xy (r.shift_data m).1)).2 (l.symm ▸ K.1)
  · rw [E]
    exact K.2.2.2
  · rw [v]
    exact (r.shift_adj m).symm

lemma send_break (h : y ∈ r.breaks a) (p : Root G a false) :
    ∃ i j s t, p.single i j s ∧ p.pt i s = x ∧ p.pt j t = y ∧ p.pt j (!t) = r.inner y := by
  obtain ⟨⟨m,n⟩,q⟩ := r.mem_breaks.mp h
  obtain ⟨b,c,u,v,bc⟩ := r.pair_link m
  rw [q] at u v
  obtain ⟨U,B⟩ := rotate_active r.h m u
  obtain ⟨V,C⟩ := rotate_active r.h (r.inner_data m).1 v
  have ax := (r.parent_triangle m).1
  rw [q] at ax
  obtain ⟨i,s,e⟩ := p.onto _ ax.symm
  rw [← e] at B
  obtain ⟨j,t,ij,f,g⟩ := p.labels_at (active_xy U) B
  have ai : G.Adj a (r.inner y) :=
    (mem_common.mp (show r.inner y ∈ common G a c by rw [C]; simp)).1
  have Y := p.touch j t
  have Z := p.flip j t
  rw [f] at Y Z
  have w := unique r.h Y (p.touch j (!t)) Z ai (r.inner_adj m)
  have l : p.point i j s (!t) = c := by
    apply p.point_eq ij (mem_across.mp (active_xy V)).1.symm
    · rw [e]
      exact (mem_common.mp (show x ∈ common G a c by rw [C]; simp)).2
    · rw [w]
      exact (mem_common.mp (show r.inner y ∈ common G a c by rw [C]; simp)).2
  have A : p.bond i j s := (p.bond_iff i j s t).mpr (by rwa [g,l])
  have D : ¬p.bond i j (!s) := by
    rw [p.bond_iff i j (!s) t,r.shift_point m q p ij e f,
      r.shift_point (r.inner_data m).1 ((r.inner_parent m).trans q) p ij e w]
    exact r.fault_not_adjacent m n
  have Q (t' : Bool) : ¬p.bond j i t' := by
    have H : p.point i j s t' ∈ active G a := by
      by_cases k : t = t'
      · rwa [← k,g]
      · rwa [complement k,l]
    have K := (mem_filter.mp H).2
    rw [p.point_dirs ij,ite_eq_left A] at K
    intro W
    rw [ite_eq_left W] at K
    contradiction
  exact ⟨i,j,s,t,⟨ij,A,D,Q⟩,e,f,w⟩

lemma two_breaks (h : y ∈ r.breaks a) (p : Root G a false) :
    2 ≤ (p.outgoing x).card := by
  obtain ⟨z,m,u,v⟩ := r.another_break h
  obtain ⟨i,j,s,t,d,e,f,g⟩ := r.send_break h p
  obtain ⟨k,l,w,b,D,E,F,_⟩ := r.send_break m p
  obtain ⟨rfl,rfl⟩ := p.inj (e.trans E.symm)
  rw [← e]
  apply p.outgoing_two d D
  rintro rfl
  by_cases n : t = b
  · rw [← n] at F
    exact u (F.symm.trans f)
  rw [complement n] at F
  exact v (F.symm.trans g)

lemma breaks_le (p : Root G a false) : (r.breaks a).card ≤ p.faultCharge x := by
  rcases (r.breaks a).eq_empty_or_nonempty with h|⟨y,h⟩
  · simp [h]
  rw [faultCharge,ite_eq_left (r.two_breaks h p)]
  let S := (univ : Finset Bool) ×ˢ p.outgoing x
  let f (z : Bool × Dart) := p.pt z.2.2.1 z.1
  have E : 2 * (p.outgoing x).card = S.card := by simp [S]
  rw [E]
  apply le_trans _ (card_image_le (s := S) (f := f))
  apply card_le_card
  intro z m
  obtain ⟨i,j,s,t,d,e,g,_⟩ := r.send_break m p
  exact mem_image.mpr ⟨(t,i,j,s),mem_product.mpr ⟨mem_univ _,p.in_outgoing.mpr ⟨d,e⟩⟩,g⟩

lemma loss_le (P : ∀ a, Root G a false) :
    r.loss ≤ ((∑ a, (P a).faultCharge x : ℕ) : ℤ) := by
  have M := sum_le_sum (s := univ) (fun a _ => r.breaks_le (P a))
  have E : ∑ a, (r.breaks a).card = ((active G x).filter r.Fault).card := by
    simpa only [breaks,mem_univ,filter_true] using
      sum_card_fiberwise_eq_card_filter ((active G x).filter r.Fault) univ r.parent
  rw [E] at M
  unfold loss errors
  rw [sum_boole]
  exact_mod_cast M

end Root

end Conway99.Cells
