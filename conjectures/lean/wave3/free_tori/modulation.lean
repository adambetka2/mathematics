module
public import wave3.free_tori.loop
public import wave3.free_tori.pull
public import wave3.mixed_hessian.waves
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
noncomputable section
namespace Wave3.FreeTori
open Wave3.MixedHessian Real
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I] {U V : ℝ → ℝ}

theorem Loop.d (h : Loop U) : Loop (deriv U) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.smooth).2,fun t => ?_⟩
  have he : (fun x => U (x+2*π)) = U := funext h.period
  rw [← deriv_comp_add_const,he]

theorem Loop.pull (h : Loop U) (v : I → ℤ) : Periodic (U ∘ angle v) := by
  refine ⟨h.smooth.comp (angle v).contDiff,fun i x => ?_⟩
  simp only [Function.comp_apply,map_add,map_smul,angle_unit,smul_eq_mul]
  rw [mul_comm (2*π)]
  exact h.period.int_mul (v i) _

theorem Loop.first (h : Loop U) (v : I → ℤ) (i : I) (x : Space I) :
    D (U ∘ angle v) i x = deriv U (angle v x) * v i := by
  unfold D
  rw [(((h.smooth.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x
    (angle v).hasFDerivAt).fderiv]
  simp [angle_unit]

theorem Loop.second (h : Loop U) (v : I → ℤ) (i j : I) (x : Space I) :
    H (U ∘ angle v) i j x = deriv (deriv U) (angle v x) * (v i:ℝ) * v j := by
  have hd : D (U ∘ angle v) j = fun y => (deriv U ∘ angle v) y * (v j:ℝ) :=
    funext fun y => h.first v j y
  rw [H,hd,← h.d.first v i x]
  unfold D
  rw [fderiv_mul_const ((h.d.pull v).smooth.differentiable (by simp) x)]
  simp [mul_comm]

theorem Periodic.mul {f g : Space I → ℝ} (hf : Periodic f) (hg : Periodic g) :
    Periodic (f*g) :=
  ⟨hf.smooth.mul hg.smooth,fun i x => by simp [hf.period,hg.period]⟩

theorem prodD {f g : Space I → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : I) :
    D (f*g) i = D f i * g + f * D g i := by
  funext x
  unfold D
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp
  ring

theorem prodH {f g : Space I → ℝ} (hf : Periodic f) (hg : Periodic g) (i j : I) (x : Space I) :
    H (f*g) i j x = H f i j x * g x + D f j x * D g i x +
      (D f i x * D g j x + f x * H g i j x) := by
  rw [H,prodD hf.smooth hg.smooth,add_d (f := D f j * g) (g := f * D g j) ((smoothD hf.smooth j).mul hg.smooth)
    (hf.smooth.mul (smoothD hg.smooth j)),prodD (smoothD hf.smooth j) hg.smooth,
    prodD hf.smooth (smoothD hg.smooth j)]
  rfl

def modR (N : ℝ) (U V : ℝ → ℝ) (w v : I → ℤ) :=
  wave w N 0 + (U ∘ angle v)*wave w 1 0 + (V ∘ angle v)*wave w 0 (-1)

def modI (N : ℝ) (U V : ℝ → ℝ) (w v : I → ℤ) :=
  wave w 0 N + (U ∘ angle v)*wave w 0 1 + (V ∘ angle v)*wave w 1 0

theorem modR_ok (N : ℝ) (hu : Loop U) (hv : Loop V) (w v : I → ℤ) : Periodic (modR N U V w v) :=
  add_ok (add_ok (wave_ok ..) ((hu.pull v).mul (wave_ok ..))) ((hv.pull v).mul (wave_ok ..))

theorem modI_ok (N : ℝ) (hu : Loop U) (hv : Loop V) (w v : I → ℤ) : Periodic (modI N U V w v) :=
  add_ok (add_ok (wave_ok ..) ((hu.pull v).mul (wave_ok ..))) ((hv.pull v).mul (wave_ok ..))

set_option maxHeartbeats 1500000 in
theorem mod_rotate (N : ℝ) (hu : Loop U) (hv : Loop V) (w v : I → ℤ)
    (i j : I) (x : Space I) :
    let a := angle w x
    let t := angle v x
    let X := (w i:ℝ)*w j
    let Y := (w i:ℝ)*v j+(v i:ℝ)*w j
    let Z := (v i:ℝ)*v j
    let R := H (modR N U V w v) i j x
    let S := H (modI N U V w v) i j x
    (cos a * R + sin a * S = -(N+U t)*X - deriv V t*Y + deriv (deriv U) t*Z) ∧
    (-sin a * R + cos a * S = -V t*X + deriv U t*Y + deriv (deriv V) t*Z) := by
  simp only [modR,modI,
    add_h (add_ok (wave_ok ..) ((hu.pull v).mul (wave_ok ..))) ((hv.pull v).mul (wave_ok ..)),
    add_h (wave_ok ..) ((hu.pull v).mul (wave_ok ..)),prodH (hu.pull v) (wave_ok ..),
    prodH (hv.pull v) (wave_ok ..),wave_h,wave_d,hu.second,hv.second,hu.first,hv.first,
    Function.comp_apply,wave]
  constructor
  · linear_combination (-(N+U (angle v x))*(w i:ℝ)*w j -
      deriv V (angle v x)*((w i:ℝ)*v j+(v i:ℝ)*w j) +
      deriv (deriv U) (angle v x)*(v i:ℝ)*v j) * Real.cos_sq_add_sin_sq (angle w x)
  · linear_combination (-V (angle v x)*(w i:ℝ)*w j +
      deriv U (angle v x)*((w i:ℝ)*v j+(v i:ℝ)*w j) +
      deriv (deriv V) (angle v x)*(v i:ℝ)*v j) * Real.cos_sq_add_sin_sq (angle w x)
end Wave3.FreeTori
