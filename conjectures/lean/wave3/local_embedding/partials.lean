module
public import wave3.local_embedding.quartic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
@[expose] public section
noncomputable section
namespace Wave3.Long
open Horner
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000


lemma partial0 (u : Fin 4 → ℂ)
    (hu : fderiv ℂ (fun y => (jacobian y).det) u = 0) :
    (at4 (u 0) (u 1) (u 2) (u 3)).ev g0 = 0 := by
  let rem (x y z w t : ℂ) : ℂ := -4*t*w - 8*t*y - 4*t*z - 12*w*x + 4*w*y - 12*w*z - 24*x*y - 12*x*z - 12*y^2 + 72*y*z - 12*z^2
  apply directional u hu 0 _ (rem (u 0) (u 1) (u 2) (u 3)) (by unfold rem; fun_prop)
  intro t
  norm_num [det,quartic,rem,Pi.single_apply,at4,g0,step,ev,base]
  ring

lemma partial1 (u : Fin 4 → ℂ)
    (hu : fderiv ℂ (fun y => (jacobian y).det) u = 0) :
    (at4 (u 0) (u 1) (u 2) (u 3)).ev g1 = 0 := by
  let rem (x y z w t : ℂ) : ℂ := -4*t*w - 4*t*x - 8*t*z - 12*w*x - 12*w*y + 4*w*z - 12*x^2 - 12*x*y + 72*x*z - 24*y*z - 12*z^2
  apply directional u hu 1 _ (rem (u 0) (u 1) (u 2) (u 3)) (by unfold rem; fun_prop)
  intro t
  norm_num [det,quartic,rem,Pi.single_apply,at4,g1,step,ev,base]
  ring

lemma partial2 (u : Fin 4 → ℂ)
    (hu : fderiv ℂ (fun y => (jacobian y).det) u = 0) :
    (at4 (u 0) (u 1) (u 2) (u 3)).ev g2 = 0 := by
  let rem (x y z w t : ℂ) : ℂ := -4*t*w - 8*t*x - 4*t*y + 4*w*x - 12*w*y - 12*w*z - 12*x^2 + 72*x*y - 24*x*z - 12*y^2 - 12*y*z
  apply directional u hu 2 _ (rem (u 0) (u 1) (u 2) (u 3)) (by unfold rem; fun_prop)
  intro t
  norm_num [det,quartic,rem,Pi.single_apply,at4,g2,step,ev,base]
  ring

lemma partial3 (u : Fin 4 → ℂ)
    (hu : fderiv ℂ (fun y => (jacobian y).det) u = 0) :
    (at4 (u 0) (u 1) (u 2) (u 3)).ev g3 = 0 := by
  let rem (x y z w t : ℂ) : ℂ := -2*t^2 - 8*t*w + 2*t*x + 2*t*y + 2*t*z - 12*w^2 + 6*w*x + 6*w*y + 6*w*z + 14*x*y + 14*x*z + 14*y*z
  apply directional u hu 3 _ (rem (u 0) (u 1) (u 2) (u 3)) (by unfold rem; fun_prop)
  intro t
  norm_num [det,quartic,rem,Pi.single_apply,at4,g3,step,ev,base]
  ring
end Wave3.Long
