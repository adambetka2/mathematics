module

public import gromov.family
public import gromov.avoid
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! From the formal minor to strict differentiability with a surjective
derivative on the joint parameter and position space. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Universal MvPolynomial

namespace Gromov.Jets.RealChart

variable {n q k d : ℕ} {O : Set (Space n)} {p : O} {ι : Type} [Fintype ι]
    {hO : IsOpen O} {Y : ι → Fields p q}

lemma line_derivative (hO : IsOpen O) (Z : Fields p q) (Y : ι → Fields p q)
    (u : Params ι) (x : O) (t : Index n q) (v : Params ι)
    (hv : ∀ w ∈ level n q k, sample hO p x w (vary Y v) = if w = t then 1 else 0)
    (f : RingX n q) (hf : f ∈ coeffs n q k) :
    HasDerivAt (fun a : ℝ => raw (Z + vary Y (u + a • v)) x f)
      (raw (Z + vary Y u) x (pderiv t f)) 0 := by
  unfold Universal.coeffs at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨w,hw,rfl⟩ := hz
    simp only [raw_X hO,map_add,map_smul,smul_eq_mul,hv w (mem_level.mpr hw)]
    have he : raw (Z + vary Y u) x (pderiv t (X w)) = if w = t then 1 else 0 := by
      by_cases hw : w = t
      · subst w; simp
      simp [pderiv_X,hw]
    rw [he]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (if w = t then (1:ℝ) else 0)).const_add
      (sample hO p x w (vary Y u))).const_add (sample hO p x w Z)
  | algebraMap a =>
    simpa using (hasDerivAt_const (0 : ℝ) a)
  | add f g _ _ hf hg =>
    simp only [map_add]
    have e := hf.add hg
    simp only [map_add] at e
    exact e
  | mul f g _ _ hf hg =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    have h := hf.mul hg
    simp only [map_add,zero_smul,add_zero] at h
    rw [add_comm,mul_comm (raw (Z + vary Y u) x g)]
    exact h

lemma column (hO : IsOpen O) (Z : Fields p q) (Y : ι → Fields p q)
    (u : Params ι) (x : O) (t : Index n q) (v : Params ι)
    (hv : ∀ w ∈ level n q k, sample hO p x w (vary Y v) = if w = t then 1 else 0)
    (f : RingX n q) (hf : f ∈ coeffs n q k) :
    fderiv ℝ (scan Z Y f) (u,x.val) (v,0) = raw (Z + vary Y u) x (pderiv t f) := by
  have hd := ((scan_smooth hO Z Y f u x).differentiableAt (by simp)).hasFDerivAt
  have he : HasDerivAt (fun a : ℝ => (u,x.val) + a • (v,(0:Space n))) (v,0) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (v,(0:Space n))).const_add (u,x.val))
  have hl := hd.comp_hasDerivAt_of_eq 0 he (by simp)
  apply HasDerivAt.unique hl
  simpa [Function.comp_def,scan] using line_derivative hO Z Y u x t v hv f hf

theorem regular_at (hY : Rich hO k Y) (Z : Fields p q) (u : Params ι) (x : O)
    (g : Fin d → RingX n q) (t : Fin d → Index n q)
    (hg : ∀ i, g i ∈ coeffs n q k ∧ raw (Z + vary Y u) x (g i) = 0 ∧ t i ∈ level n q k)
    (hj : (jac (raw (Z + vary Y u) x) g t).det ≠ 0) :
    (u,x.val) ∈ Avoid.regular (fun w i => scan Z Y (g i) w) := by
  let L := fun i => fderiv ℝ (scan Z Y (g i)) (u,x.val)
  refine ⟨funext (fun i => ?_),ContinuousLinearMap.pi L,?_,?_⟩
  · simpa [scan] using (hg i).2.1
  · apply hasStrictFDerivAt_pi.mpr
    intro i
    have hh := scan_smooth hO Z Y (g i) u x
    exact hh.hasStrictFDerivAt (hh.differentiableAt (by simp)).hasFDerivAt (by simp)
  · choose v hv using fun j => hY x (t j) (hg j).2.2
    let A := jac (raw (Z + vary Y u) x) g t
    have hs : Function.Surjective A.mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr
        (isUnit_iff_ne_zero.mpr hj))
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨c,rfl⟩ := hs y
    refine ⟨∑ j, c j • (v j,(0:Space n)),funext fun i => ?_⟩
    change L i (∑ j, c j • (v j,(0:Space n))) = ∑ j, A i j * c j
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    exact congrArg (· * c j) (column hO Z Y u x (t j) (v j) (hv j) (g i) (hg i).1)

end Gromov.Jets.RealChart
end
