module
public import wave3.mixed_hessian.search_defs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
@[expose] public section
noncomputable section
namespace Wave3.MixedHessian
open Wave3.FreeTori Real
open scoped ContDiff
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def angle (w : I → ℤ) : Space I →L[ℝ] ℝ :=
  ∑ i, (w i:ℝ) • ContinuousLinearMap.proj i

omit [DecidableEq I] in
lemma angle_apply (w : I → ℤ) (x : Space I) : angle w x = ∑ i, (w i:ℝ) * x i := by
  simp [angle]

lemma angle_unit (w : I → ℤ) (i : I) : angle w (e i) = (w i:ℝ) := by
  simp [angle_apply,e,Pi.single_apply]

def wave (w : I → ℤ) (A B : ℝ) (x : Space I) :=
  A * cos (angle w x) + B * sin (angle w x)

lemma wave_ok (w : I → ℤ) (A B : ℝ) : Periodic (wave w A B) := by
  constructor
  · unfold wave; fun_prop
  · intro i x
    simp only [wave,map_add,map_smul,angle_unit,smul_eq_mul]
    rw [mul_comm (2*π),cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

lemma wave_d (w : I → ℤ) (A B : ℝ) (i : I) :
    D (wave w A B) i = wave w (B*w i) (-A*w i) := by
  funext x
  have ha := (angle w).hasFDerivAt (x := x)
  have hc := (Real.hasDerivAt_cos (angle w x)).comp_hasFDerivAt x ha
  have hs := (Real.hasDerivAt_sin (angle w x)).comp_hasFDerivAt x ha
  have hd := (hc.const_mul A).fun_add (hs.const_mul B)
  simp only [Function.comp_apply] at hd
  unfold D wave
  rw [hd.fderiv]
  simp [angle_unit]
  ring

lemma wave_h (w : I → ℤ) (A B : ℝ) (i j : I) (x : Space I) :
    H (wave w A B) i j x = -(w i:ℝ)*w j*wave w A B x := by
  rw [H,wave_d,wave_d]
  unfold wave
  ring

lemma sum_ok {F : J → Space I → ℝ} (h : ∀ l, Periodic (F l)) :
    Periodic (fun x => ∑ l, F l x) :=
  ⟨ContDiff.sum fun l _ => (h l).smooth,fun i x =>
    Finset.sum_congr rfl fun l _ => (h l).period i x⟩

lemma sum_d {F : J → Space I → ℝ} (h : ∀ l, ContDiff ℝ ∞ (F l)) (i : I) :
    D (fun x => ∑ l, F l x) i = fun x => ∑ l, D (F l) i x := by
  funext x
  have hd := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun l _ => ((h l).differentiable (by simp) x).hasFDerivAt)
  unfold D
  simp [hd.fderiv]

lemma sum_h {F : J → Space I → ℝ} (h : ∀ l, Periodic (F l)) (i j : I) (x : Space I) :
    H (fun x => ∑ l, F l x) i j x = ∑ l, H (F l) i j x := by
  have hh (l) : ContDiff ℝ ∞ (D (F l) j) :=
    ((h l).smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [H,sum_d (fun l => (h l).smooth),sum_d hh]
  rfl

lemma add_ok {f g : Space I → ℝ} (hf : Periodic f) (hg : Periodic g) :
    Periodic (f+g) := ⟨hf.smooth.add hg.smooth,by intro i x; simp [hf.period,hg.period]⟩

lemma add_d {f g : Space I → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : I) :
    D (f+g) i = D f i + D g i := by
  funext x
  unfold D
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma add_h {f g : Space I → ℝ} (hf : Periodic f) (hg : Periodic g) (i j : I) (x : Space I) :
    H (f+g) i j x = H f i j x + H g i j x := by
  have hh {u : Space I → ℝ} (hu : Periodic u) : ContDiff ℝ ∞ (D u j) :=
    (hu.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [H,add_d hf.smooth hg.smooth,add_d (hh hf) (hh hg)]
  rfl
end Wave3.MixedHessian
