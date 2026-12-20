module
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
namespace Wave3.Warp
open FormalMultilinearSeries Metric Filter Topology
open scoped ContDiff

/-- Integrate a scalar series term by term, with zero constant coefficient. -/
private def anti (p : FormalMultilinearSeries ℝ ℝ ℝ) :=
  ofScalars ℝ (fun n => p.coeff (n-1) / n)

private lemma radius_anti (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    p.radius ≤ (anti p).radius := by
  rw [← radius_shift (anti p)]
  apply radius_le_of_le
  intro n
  simp only [shift,ContinuousMultilinearMap.curryRight_norm,anti,coeff_ofScalars,
    norm_div,norm_apply_eq_norm_coef]
  exact div_le_self (norm_nonneg _) (by simp [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ n + 1 by positivity)])

private lemma anti_coeff (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) :
    (n+1) • (anti p).coeff (n+1) = p.coeff n := by
  simp only [anti,coeff_ofScalars,Nat.add_sub_cancel,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

/-- A real primitive of a real analytic function is real analytic. -/
theorem primitive {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : ContDiff ℝ ω g) : ContDiff ℝ ω f := by
  apply contDiff_omega_iff_analyticOnNhd.mpr
  intro x _
  obtain ⟨p,r,hp⟩ := hg.analyticOnNhd x (Set.mem_univ _)
  let F : ℝ → ℝ := fun y => (anti p).sum (y-x) + (f x - (anti p).sum 0)
  have hrad := hp.r_le.trans (radius_anti p)
  have hder (y : ℝ) (hy : y ∈ eball x r) : HasDerivAt F (g y) y := by
    have hh : ‖y-x‖ₑ < (anti p).radius := by
      rw [← eDist_eq_eNorm_sub]
      exact lt_of_lt_of_le (mem_eball.mp hy) hrad
    have ha := (anti p).hasDerivAt_sum hh
    simp only [anti_coeff] at ha
    have hs := (hp.hasSum_sub hy).tsum_eq
    simp only [apply_eq_pow_smul_coeff] at hs
    rw [hs] at ha
    simpa [F,Function.comp_def] using
      (ha.comp (h := fun t => t-x) y ((hasDerivAt_id' y).sub_const x)).add_const (f x - (anti p).sum 0)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds x hp.r_pos)
  have he := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball x ε).isPreconnected
    (f := F) (g := f) (fun y hy => (hder y (hsub hy)).differentiableAt.differentiableWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y hy => (hder y (hsub hy)).deriv.trans (hd y).deriv.symm)
    (mem_ball_self hε) (by simp [F])
  have ha : AnalyticAt ℝ (anti p).sum (x-x) := by
    rw [sub_self]
    exact ((anti p).hasFPowerSeriesOnBall (hp.r_pos.trans_le hrad)).analyticAt
  have hf : AnalyticAt ℝ F x :=
    (ha.comp (f := fun t => t-x) (analyticAt_id.sub analyticAt_const)).add analyticAt_const
  exact hf.congr (he.eventuallyEq_of_mem (ball_mem_nhds _ hε))

end Wave3.Warp
