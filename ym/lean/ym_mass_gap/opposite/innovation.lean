module

public import ym_mass_gap.opposite.information

/-! Estimate one conditional reading by the change in its local log
weight. Any offset integrating to the same value in the two laws drops out. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Reveal

lemma log_pair {f g : ℝ} (hf : 0 < f) (hg : 0 < g) :
    2*(f-g)^2 ≤ (f*f-g*g)*(log f-log g) := by
  let x := (log f-log g)/2
  have eq : f = g*exp x*exp x := by
    rw [mul_assoc,← exp_add,show x+x = log f-log g by unfold x;ring,
      exp_sub,exp_log hf,exp_log hg]
    field_simp
  have inv : exp x * exp (-x) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have u : f-g = 2*(g*exp x)*sinh x := by
    rw [sinh_eq]
    linear_combination eq + g * inv
  have v : f+g = 2*(g*exp x)*cosh x := by
    rw [cosh_eq]
    linear_combination eq - g * inv
  rw [← sq f,← sq g,sq_sub_sq,u,v,show log f-log g = 2*x by unfold x;ring]
  linarith only [mul_le_mul_of_nonneg_left (Local.tangent x)
    (sq_nonneg (g*exp x))]

lemma offset_point {f g d c : ℝ} (hf : 0 < f) (hg : 0 < g)
    (eq : 2*(log f-log g) = d+c) :
    8*(f-g)^2 ≤ (f*f+g*g)*d^2 + 4*((f*f-g*g)*c) := by
  have v : 4*(f-g)^2 ≤ (f*f-g*g)*(d+c) := by
    rw [← eq]
    linarith only [log_pair hf hg]
  linarith only [v,sq_nonneg (4*(f-g)-(f+g)*d),sq_nonneg ((f-g)*d)]

variable {I : Type} [Fintype I] {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g d c : X → ℝ}

theorem offset_bound (cf : Continuous f) (cg : Continuous g)
    (cd : Continuous d) (cc : Continuous c)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (eq : ∀ x, 2*(log (f x)-log (g x)) = d x + c x)
    (cancel : (∫ x, (f x*f x-g x*g x)*c x ∂μ) = 0) :
    8*(∫ x, (f x-g x)^2 ∂μ) ≤ ∫ x, (f x*f x+g x*g x)*(d x)^2 ∂μ := by
  have u : Continuous (fun x => (f x*f x+g x*g x)*d x^2) := by fun_prop
  have v : Continuous (fun x => (f x*f x-g x*g x)*c x) := by fun_prop
  have e := integral_mono (μ:=μ)
    (ci (show Continuous (fun x => 8*(f x-g x)^2) by fun_prop))
    (ci (show Continuous (fun x => (f x*f x+g x*g x)*d x^2 +
      4*((f x*f x-g x*g x)*c x)) by fun_prop))
    (fun x => offset_point (hf x) (hg x) (eq x))
  rw [integral_const_mul,integral_add (ci u) ((ci v).const_mul _),
    integral_const_mul,cancel,mul_zero,add_zero] at e
  exact e

theorem data [μ.IsOpenPosMeasure] (M : Observation X I)
    (cf : Continuous f) (cg : Continuous g) (nf : dot μ f f = 1) (ng : dot μ g g = 1) :
    dist (M.mix μ f f) (M.mix μ g g) ≤ ∫ x, (f x-g x)^2 ∂μ := by
  have t := M.split (μ:=μ) cf cg
  have z := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => M.hidden_nn (μ:=μ) cf cg i)
  have e := visible_eq M cf cg nf ng
  have j : (∫ x, (f x-g x)^2 ∂μ) = dot μ f f - 2*dot μ f g + dot μ g g := by
    have a : Integrable (fun x => f x*f x) μ := ci (cf.mul cf)
    have b : Integrable (fun x => 2*(f x*g x)) μ := ci ((cf.mul cg).const_mul _)
    have c : Integrable (fun x => g x*g x) μ := ci (cg.mul cg)
    simp_rw [sub_sq,sq,mul_assoc]
    have ab : Integrable (fun x => f x*f x-2*(f x*g x)) μ := a.sub b
    rw [integral_add ab c,integral_sub a b,integral_const_mul]
    rfl
  rw [j,nf,ng,dist,← e]
  linarith

end YMMassGap.Opposite.Reveal
