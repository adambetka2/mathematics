module

public import gromov.curved.minor_more

@[expose] public section

/-! Changes of the coefficients can be offset by varying the jets at fixed coefficients. -/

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
    {p : P} {x : R n} {b c : Vec n} {i : Tag n}

variable {j k : Fin n}

lemma offset (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x))) (hl : High Z L (p,x))
    (hi : b i = 1) (hj : axis j b ≠ 0) (c : Vec n) (w : R q × R q) :
    ∃ v : P × R n, fderiv ℝ (joint Z L i (some j)) (p,x,b,c) (v.1,v.2,0,0) = (w,0) := by
  let d := some j
  have h1 := first_onto hZ h hi
  have hs : ∃ s, b (.inr s) ≠ 0 := by
    by_contra! h
    apply hj
    simp [axis,columns_apply,Fintype.sum_sum_type,h,symAxis]
  have h2 (y : R q) : ∃ v, fderiv ℝ (fstCol Z b) (p,x) v = 0 ∧
      fderiv ℝ (sndCol Z L d b c) (p,x) v = y := by
    obtain ⟨v,hv,hv'⟩ := hl b hs _ hj y
    exact ⟨v,by rw [first_deriv hZ,hv,map_zero]; rfl,
      by rw [snd_deriv hZ hL,hv',hv,map_zero,show (0 : Vec n →L[ℝ] R q) c = 0 from rfl,zero_add]⟩
  let z := (p,x,b,c)
  let A := joint Z L i d
  let B := fun w : P × R n => (w.1,w.2,b,c)
  have hh := joint_smooth hZ hL i d b c
  have hd : HasFDerivAt A (fderiv ℝ A z) z := (hh.differentiableAt (by simp)).hasFDerivAt
  have hB : DifferentiableAt ℝ B (p,x) := by unfold B; fun_prop
  have hA := hd.comp (p,x) hB.hasFDerivAt
  let T := (fderiv ℝ A z).comp (fderiv ℝ B (p,x))
  have eq (v) : T v =
      ((fderiv ℝ (fstCol Z b) (p,x) v,fderiv ℝ (sndCol Z L d b c) (p,x) v),0) := by
    have H₁ : HasFDerivAt (fstCol Z b) _ (p,x) := hA.fst.fst
    have H₂ : HasFDerivAt (sndCol Z L d b c) _ (p,x) := hA.fst.snd
    have H₃ : HasFDerivAt (fun _ : P × R n => (b i-1,c i)) _ (p,x) := hA.snd
    have e := H₃.unique (hasFDerivAt_const _ _)
    rw [H₁.fderiv,H₂.fderiv]
    exact Prod.ext rfl (DFunLike.congr_fun e v)
  obtain ⟨u,hu⟩ := h1 w.1
  obtain ⟨v,hv,hv'⟩ := h2 (w.2 - fderiv ℝ (sndCol Z L d b c) (p,x) u)
  refine ⟨(u+v),?_⟩
  have he : fderiv ℝ B (p,x) (u+v) = ((u+v).1,(u+v).2,0,0) := by
    have hh := hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line (p,x) (u+v)) (by simp)
    have h : B ∘ (fun t : ℝ => (p,x)+t • (u+v)) =
        fun t : ℝ => B (p,x)+t • ((u+v).1,(u+v).2,0,0) := by
      funext t
      simp [B]
    rw [h] at hh
    exact hh.unique (line _ _)
  rw [← he]
  change T (u+v) = _
  rw [map_add,eq,eq,hu,hv,hv']
  ext1 <;> simp


lemma coeff_regular (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x))) (hl : High Z L (p,x))
    (hi : b i = 1) (hc : c i = 0) (hb : columns _ _ (Z (p,x)) b = 0)
    {j : Fin n} (hj : axis j b ≠ 0) (he : sndCol Z L (some j) b c (p,x) = 0)
    {B : Vec n → ℝ} (hB : ContDiff ℝ ∞ B) (h0 : B b = 0)
    (h1 : fderiv ℝ B b b = 0) {e : Vec n} (h2 : fderiv ℝ B b e ≠ 0) :
    (p,x,b,c) ∈ Avoid.regular (fun z => (joint Z L i (some j) z,B z.2.2.1)) := by
  let z := (p,x,b,c)
  let A := joint Z L i (some j)
  let a := e - e i • b
  let w : Source P n := (0,0,a,0)
  have ha : a i = 0 := by simp [a,hi]
  have hw : (fderiv ℝ A z w).2 = 0 := by
    have hh := ((joint_smooth hZ hL i (some j) b c).differentiableAt (by simp)).hasFDerivAt
    have hu := hh.snd.comp_hasDerivAt_of_eq 0 (line z w) (by simp [z])
    have hv : Prod.snd ∘ A ∘ (fun t : ℝ => z + t • w) = fun _ => (0 : ℝ × ℝ) := by
      funext t
      simp [z,w,A,joint,hi,hc,ha]
    change HasDerivAt (Prod.snd ∘ A ∘ _) _ _ at hu
    rw [hv] at hu
    exact hu.unique (hasDerivAt_const _ _)
  obtain ⟨v,hv⟩ := offset hZ hL h hl hi hj c (fderiv ℝ A z w).1
  let d : Source P n := w - (v.1,v.2,0,0)
  let T : Source P n → Vec n := fun y => y.2.2.1
  have ht : ContDiff ℝ ∞ T := by unfold T; fun_prop
  refine extend_regular (tangent hZ hL h hl hi hc hb hj he) (hB.comp ht).contDiffAt h0
    (v := d) ?_ ?_
  · rw [show d = _ from rfl,map_sub,hv,sub_eq_zero]
    exact Prod.ext rfl hw
  change fderiv ℝ (B ∘ T) z d ≠ 0
  have he' : fderiv ℝ T z d = a := by
    have hu := (ht.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line z d) (by simp)
    have hv' : T ∘ (fun t : ℝ => z + t • d) = fun t : ℝ => b + t • a := by
      funext t
      simp [T,z,d,w]
    rw [hv'] at hu
    exact hu.unique (line b a)
  rw [fderiv_comp _ (hB.differentiable (by simp) _) (ht.differentiable (by simp) z),
    ContinuousLinearMap.comp_apply,he',show T z = b from rfl,show a = _ from rfl,
    map_sub,map_smul,h1,smul_zero,sub_zero]
  exact h2

end Gromov.Curved.Minor
end
