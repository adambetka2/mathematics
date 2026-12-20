module
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import wave3.local_embedding.macaulay
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
@[expose] public section
noncomputable section
namespace Wave3.Long
open Horner
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def quartic (x y z w : ℂ) : ℂ :=
  -2*w^4 + 2*w^3*x + 2*w^3*y + 2*w^3*z + 14*w^2*x*y + 14*w^2*x*z + 14*w^2*y*z - 4*w*x^3 + 4*w*x^2*y - 12*w*x^2*z - 12*w*x*y^2 - 108*w*x*y*z + 4*w*x*z^2 - 4*w*y^3 + 4*w*y^2*z - 12*w*y*z^2 - 4*w*z^3 - 8*x^3*y - 4*x^3*z - 12*x^2*y^2 + 72*x^2*y*z - 12*x^2*z^2 - 4*x*y^3 + 72*x*y^2*z + 72*x*y*z^2 - 8*x*z^3 - 8*y^3*z - 12*y^2*z^2 - 4*y*z^3

lemma det (u : Fin 4 → ℂ) :
    (jacobian u).det = quartic (u 0) (u 1) (u 2) (u 3) := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,
    Fin.succAbove,jacobian,face,quadrics,quartic]
  ring

lemma smooth (u : Fin 4 → ℂ) : DifferentiableAt ℂ (fun y => (jacobian y).det) u := by
  simp only [det,quartic]
  fun_prop

lemma directional (u : Fin 4 → ℂ)
    (hu : fderiv ℂ (fun y => (jacobian y).det) u = 0)
    (i : Fin 4) (a : ℂ) (r : ℂ → ℂ) (dr : DifferentiableAt ℂ r 0)
    (he : ∀ t : ℂ, (jacobian (u + t • Pi.single i 1)).det =
      (jacobian u).det + t*a + t^2*r t) : a = 0 := by
  have hd := (smooth u).hasFDerivAt
  rw [hu] at hd
  let v : Fin 4 → ℂ := Pi.single i 1
  have h : HasDerivAt (fun t : ℂ => u + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add u)
  have he' : HasDerivAt (fun t : ℂ => (jacobian (u + t • v)).det) 0 0 := by
    have d := hd.comp_hasDerivAt_of_eq 0 h (by simp)
    exact d
  have ht := hasDerivAt_id' (0:ℂ)
  have hr := ((ht.mul_const a).const_add (jacobian u).det).add ((ht.pow 2).mul dr.hasDerivAt)
  have he'' := hr.congr_of_eventuallyEq (Filter.Eventually.of_forall he)
  simpa using he''.unique he'
end Wave3.Long
