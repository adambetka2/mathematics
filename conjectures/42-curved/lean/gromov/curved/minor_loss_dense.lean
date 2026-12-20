module

public import gromov.curved.minor_loss

@[expose] public section

/-! Use the full gradient and normalize both relations to avoid every bad jet on a patch. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

open Module
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set (R n)} {Z : P × R n → Frame n q} {L : P × R n → Rate n q}
    {p : P} {x : R n} {b c : Vec n} {i : Tag n} {r : Fin q}

lemma good_of_losses (hq : Fintype.card (Tag n) ≤ q)
    (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x))) (hl : High Z L (p,x))
    (hu : independent (fun i : Fin n => Z (p,x) (.inl i)))
    (ha' : ∀ b l, (p,x,b) ∉ Avoid.regular (one Z L l))
    (ha'' : ∀ b c l, (p,x,b,c) ∉ Avoid.regular (two Z L l)) :
    independent (stack (Z (p,x)) (L (p,x))) := by
  refine block_test fun b hb he => ?_
  by_contra hn'
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! h
    exact hn' (funext h)
  let a := (b i)⁻¹ • b
  have ha : a i = 1 := inv_mul_cancel₀ hi
  have hz : columns _ _ (Z (p,x)) a = 0 := by
    simp [a,hb]
  have hh : ∃ s, a (.inr s) ≠ 0 := by
    by_contra! h0
    have hu' : columns _ _ (fun j : Fin n => Z (p,x) (.inl j)) (fun j => a (.inl j)) = 0 := by
      simpa only [columns_apply,Fintype.sum_sum_type,h0,zero_smul,Finset.sum_const_zero,add_zero]
        using hz
    have h1 : (fun j : Fin n => a (.inl j)) = 0 := hu (hu'.trans (map_zero _).symm)
    have h2 : a = 0 := by
      funext t
      rcases t with j|s
      · exact congrFun h1 j
      · exact h0 s
    rw [h2] at ha
    exact zero_ne_one ha
  suffices hh' : ∀ j, diffRes i (Z (p,x)) (L (p,x) (axis j a)) = 0 by
    by_cases hs : Single (Z (p,x)) i
    · obtain ⟨l,hw⟩ := simple_loss hZ hL h hl hq hz ha hs hh hh'
      exact ha' a l hw
    obtain ⟨l,u,v,hw⟩ := double_loss hZ hL h hz ha hs
    exact ha'' u v l hw
  intro j
  funext r
  rw [← show ∑ t, a t * entries (Z (p,x)) (L (p,x)) t (i,r,j) = _ from
    entries_eq (Z (p,x)) (L (p,x)) a (i,r,j)]
  simp only [a,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,he,mul_zero,Pi.zero_apply]

variable [FiniteDimensional ℝ P]

theorem dense_loss (hb : Fintype.card (Tag n) ≤ q)
    (hq : n + 2 * Fintype.card (Tag n) ≤ 2*q+3) (hu : 2*n ≤ q)
    (hp : 0 < finrank ℝ P)
    (hZ : ∀ p x, x ∈ O → ContDiffAt ℝ ∞ Z (p,x))
    (hL : ∀ p x, x ∈ O → ContDiffAt ℝ ∞ L (p,x))
    (hm : Directions O (fun z i => Z z (.inl i)))
    (hs : ∀ p x, x ∈ O → Function.Surjective (fderiv ℝ Z (p,x)))
    (hh : ∀ p x, x ∈ O → High Z L (p,x)) :
    Dense {p | ∀ x ∈ O, independent (stack (Z (p,x)) (L (p,x)))} := by
  let U := fun z i => Z z (.inl i)
  let A := ⋃ i, Avoid.regular (incidence U i)
  let B := ⋃ l, Avoid.regular (one Z L l)
  let C := ⋃ l, Avoid.regular (two Z L l)
  have he : Dense ((Prod.fst '' A) ∪ ((Prod.fst '' B) ∪ (Prod.fst '' C)))ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_union,max_lt_iff,dimH_union,max_lt_iff]
    refine ⟨?_,?_,?_⟩
    · have ha : dimH (Prod.fst '' A) ≤ dimH A :=
        (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
      apply ha.trans_lt
      unfold A
      rw [dimH_iUnion]
      refine lt_of_le_of_lt (b := ↑(finrank ℝ P - 1)) (iSup_le (fun i => ?_))
        (Nat.cast_lt.mpr (by omega))
      refine (Avoid.regular_dim (incidence U i)).trans ?_
      simp only [finrank_prod,Coords,R,finrank_pi,Fintype.card_fin,finrank_self]
      exact Nat.cast_le.mpr (by omega)
    · have ha : dimH (Prod.fst '' B) ≤ dimH B :=
        (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
      apply ha.trans_lt
      unfold B
      rw [dimH_iUnion]
      refine lt_of_le_of_lt (b := ↑(finrank ℝ P - 1)) (iSup_le (fun i => ?_))
        (Nat.cast_lt.mpr (by omega))
      refine (Avoid.regular_dim (one Z L i)).trans ?_
      simp only [finrank_prod,Vec,Coords,R,finrank_pi,Fintype.card_fin,finrank_self]
      exact Nat.cast_le.mpr (by omega)
    · have ha : dimH (Prod.fst '' C) ≤ dimH C :=
        (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
      apply ha.trans_lt
      unfold C
      rw [dimH_iUnion]
      refine lt_of_le_of_lt (b := ↑(finrank ℝ P - 1)) (iSup_le (fun i => ?_))
        (Nat.cast_lt.mpr (by omega))
      refine (Avoid.regular_dim (two Z L i)).trans ?_
      simp only [Source,Output,finrank_prod,Vec,Coords,R,finrank_pi,Fintype.card_fin,finrank_self]
      exact Nat.cast_le.mpr (by omega)
  apply he.mono
  intro p h x hx
  apply good_of_losses hb (hZ p x hx) (hL p x hx) (hs p x hx) (hh p x hx)
  · apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    by_contra hn
    obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    let c := (b i)⁻¹ • b
    have hc : c i = 1 := inv_mul_cancel₀ hi
    have hz : columns _ _ (U (p,x)) c = 0 := by
      rw [show c = _ from rfl,map_smul,show columns _ _ (U (p,x)) b = 0 from hb,smul_zero]
    have hU : ∀ r y, y ∈ O → ContDiffAt ℝ ∞ U (r,y) := fun r y hy =>
      contDiffAt_pi.mpr fun j => contDiffAt_pi.mp (hZ r y hy) (.inl j)
    exact h (.inl ⟨(p,x,c),mem_iUnion.mpr ⟨i,regular_incidence hU hm p x hx c i hc hz⟩,rfl⟩)
  · intro b l hl
    exact h (.inr (.inl ⟨(p,x,b),mem_iUnion.mpr ⟨l,hl⟩,rfl⟩))
  · intro b c l hl
    exact h (.inr (.inr ⟨(p,x,b,c),mem_iUnion.mpr ⟨l,hl⟩,rfl⟩))

end Gromov.Curved.Minor
end
