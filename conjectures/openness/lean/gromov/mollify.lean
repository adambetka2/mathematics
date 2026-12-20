module

public import gromov.targets
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-! Compactly supported smoothing in sup norms. The high derivative
estimate differentiates the kernel. The approximation estimate
differentiates the input, using the same convolution. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Convolution Topology
open Gromov.Targets Filter Metric Set MeasureTheory ContinuousLinearMap

namespace Gromov.Nash

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : R n → F} {B : ℝ} {j : ℕ}

def Bound (j : ℕ) (f : R n → F) (B : ℝ) : Prop :=
  ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B

lemma Bound.mono {C : ℝ} (h : Bound j f B) (hBC : B ≤ C) : Bound j f C :=
  fun x => (h x).trans hBC

lemma Bound.nonneg (h : Bound j f B) : 0 ≤ B := (norm_nonneg _).trans (h 0)

lemma Bound.add {g : R n → F} {C : ℝ} (ha : Bound j f B) (hb : Bound j g C)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Bound j (f+g) (B+C) := by
  intro x
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (ha x) (hb x))

lemma Bound.sub {g : R n → F} {C : ℝ} (ha : Bound j f B) (hb : Bound j g C)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Bound j (f-g) (B+C) := by
  intro x
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (ha x) (hb x))

lemma bound_zero : Bound 0 f B ↔ ∀ x, ‖f x‖ ≤ B := by simp [Bound]

lemma bound_succ : Bound (j+1) f B ↔ Bound j (fderiv ℝ f) B := by
  simp only [Bound,norm_iteratedFDeriv_fderiv]

lemma kernel_estimate {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (j : ℕ) (L : U →L[ℝ] F →L[ℝ] W)
    {φ : R n → U} (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : R n → F} {b : ℝ}, Continuous g → Bound 0 g b →
      Bound j (φ ⋆[L, volume] g) (C*b) := by
  induction j generalizing U W with
  | zero =>
    refine ⟨∫ y, ‖L‖ * ‖φ y‖, integral_nonneg (fun y => mul_nonneg (norm_nonneg L)
      (norm_nonneg (φ y))), fun {g b} _ hb => bound_zero.mpr fun x => ?_⟩
    rw [convolution_def,← integral_mul_const]
    refine norm_integral_le_of_norm_le
      (((hs.continuous.integrable_of_hasCompactSupport hc).norm.const_mul ‖L‖).mul_const b) ?_
    filter_upwards with y
    exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (bound_zero.mp hb _) (by positivity))
  | succ i ih =>
    obtain ⟨C,hC,h⟩ := ih (L.precompL (R n)) (hc.fderiv ℝ)
      (hs.fderiv_right (m := ∞) (by simp))
    refine ⟨C,hC,fun {g b} hg hb => bound_succ.mpr ?_⟩
    have D : fderiv ℝ (φ ⋆[L, volume] g) = fderiv ℝ φ ⋆[L.precompL (R n), volume] g :=
      funext fun x => (hc.hasFDerivAt_convolution_left L (hs.of_le (by simp))
        hg.locallyIntegrable x).fderiv
    rw [D]
    exact h hg hb

def bump (n : ℕ) : ContDiffBump (0 : R n) := ⟨1/2,1,by norm_num,by norm_num⟩

def avg (f : R n → F) : R n → F := (bump n).normed volume ⋆[lsmul ℝ ℝ, volume] f

theorem avg_high (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : R n → F} {b : ℝ}, Continuous g → Bound 0 g b →
      Bound j (avg g) (C*b) :=
  kernel_estimate j (lsmul ℝ ℝ) ((bump n).hasCompactSupport_normed)
    ((bump n).contDiff_normed (n := ⊤))

lemma avg_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (avg f) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left _ (n := ⊤)
    (bump n).contDiff_normed hf.continuous.locallyIntegrable

lemma avg_compact (hc : HasCompactSupport f) : HasCompactSupport (avg f) :=
  (bump n).hasCompactSupport_normed.convolution _ hc

lemma avg_deriv (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    fderiv ℝ (avg f) = avg (fderiv ℝ f) := by
  funext x
  exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((bump n).integrable_normed (μ := volume)).locallyIntegrable (hf.of_le (by simp)) x).fderiv

lemma avg_low (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : Bound j f B) : Bound j (avg f) B := by
  induction j generalizing F with
  | zero =>
    refine bound_zero.mpr fun x => ?_
    rw [avg,convolution_def]
    have hi := (bump n).integral_normed (μ := volume)
    calc
      _ ≤ ∫ y, (bump n).normed volume y * B := by
        refine norm_integral_le_of_norm_le ((bump n).integrable_normed.mul_const B) ?_
        filter_upwards with y
        rw [lsmul_apply,norm_smul,Real.norm_of_nonneg ((bump n).nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (bound_zero.mp h _) ((bump n).nonneg_normed y)
      _ = B := by rw [integral_mul_const,hi,one_mul]
  | succ i ih =>
    rw [bound_succ,avg_deriv hf hc]
    exact ih (hf.fderiv_right (by simp)) (hc.fderiv ℝ) (bound_succ.mp h)

lemma avg_error [CompleteSpace F] (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : Bound (j+1) f B) : Bound j (f - avg f) B := by
  induction j generalizing F with
  | zero =>
    refine bound_zero.mpr fun x => ?_
    rw [Pi.sub_apply,← dist_eq_norm_sub,dist_comm]
    apply ContDiffBump.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    intro y hy
    rw [dist_eq_norm_sub]
    have ht : ‖y-x‖ ≤ 1 := (dist_eq_norm_sub y x ▸ (mem_ball.mp hy).le : ‖y-x‖ ≤ 1)
    exact ((convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by simp) z)
      (fun z _ => bound_zero.mp (bound_succ.mp h) z)
      (mem_univ x) (mem_univ y)).trans (mul_le_of_le_one_right h.nonneg ht)
  | succ i ih =>
    have D : fderiv ℝ (f - avg f) = fderiv ℝ f - fderiv ℝ (avg f) :=
      funext fun x => fderiv_sub (hf.differentiable (by simp) x)
        ((avg_smooth hf).differentiable (by simp) x)
    rw [bound_succ,D,avg_deriv hf hc]
    exact ih (hf.fderiv_right (by simp)) (hc.fderiv ℝ) (bound_succ.mp h)

end Gromov.Nash
end
