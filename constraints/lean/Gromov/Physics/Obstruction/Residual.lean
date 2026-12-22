module

public import Gromov.Physics.Obstruction.Pair

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

abbrev TensorPair := L2B Sym2Tensor × L2B Sym2Tensor

def values : X →L[ℝ] TensorPair :=
  (restrictB.prodMap restrictB).comp
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => L2R3 Sym2Tensor) 0).prod
      (ContinuousLinearMap.proj 1)).comp components)

theorem values_apply (v : X) :
    values v = (restrictB v.1.1.val, restrictB v.2.1.val) := rfl

theorem values_test (h k : Test) : values (test h k) = (embedL2B h,embedL2B k) := by
  rw [values_apply]
  have e (u : Test) : restrictB (embedL2R3 u) = embedL2B u := by
    apply Lp.ext
    exact (restrictB_coeFn _).trans (((embedL2R3_coeFn u).filter_mono
      (ae_mono Measure.restrict_le_self)).trans (embedL2B_coeFn u).symm)
  exact Prod.ext (e h) (e k)

def sym (T : Vec 3 → SMat 3) (x : Vec 3) := Sym2Tensor.symPartCLM (T x)

lemma sym_cont {T : Vec 3 → SMat 3} (h : ContinuousOn T ball) :
    ContinuousOn (sym T) ball := Sym2Tensor.symPartCLM.continuous.comp_continuousOn h

theorem sym_pair (A : Sym2Tensor) (B : SMat 3) :
    ⟪A,Sym2Tensor.symPartCLM B⟫ = ∑ i, ∑ j, A.val i j * B i j := by
  rw [Sym2Tensor.inner_def]
  change ∑ i, ∑ j, A.val i j * ((1/2:ℝ)*(B i j + B j i)) = _
  have he : ∑ i, ∑ j, A.val i j * B j i = ∑ i, ∑ j, A.val i j * B i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [A.symm]
  simp only [mul_add,mul_left_comm _ (1/2:ℝ),sum_add_distrib,← mul_sum,he]
  ring

def residual (t r : ℝ) : X →L[ℝ] ℝ :=
  (paired (onB (sym (alpha t r))) (onB (sym (beta t r)))).comp values

variable {t r : ℝ}

theorem continuous_test (ht : |t| ≤ 1) (hr : |r| ≤ 1/2) :
    ContinuousOn (alpha t r) ball ∧ ContinuousOn (beta t r) ball := by
  have he : ContinuousOn (fun x => remTest (t,r,x)) ball := by
    intro x hx
    have hh := (regular (w := (t,r,x)) ⟨abs_le.mp ht,abs_le.mp hr,hx⟩).continuousAt
    exact (hh.comp (f := fun y => (t,r,y)) (by fun_prop)).continuousWithinAt
  exact ⟨he.fst, he.snd⟩

theorem residual_integral (ht : |t| ≤ 1) (hr : |r| ≤ 1/2) (h k : Test) :
    residual t r (test h k) = ∫ x in unitBall,
      ((∑ i, ∑ j, field h x i j * alpha t r x i j) +
       (∑ i, ∑ j, field k x i j * beta t r x i j)) := by
  rw [residual, ContinuousLinearMap.comp_apply, values_test, paired_integral]
  obtain ⟨ha,hb⟩ := continuous_test ht hr
  refine integral_congr_ae ?_
  filter_upwards [embedL2B_coeFn h, embedL2B_coeFn k,
    onB_ae (sym_cont ha), onB_ae (sym_cont hb)] with x he hf hg hh
  rw [he,hf,hg,hh,sym,sym,sym_pair,sym_pair]
  rfl

theorem uniform_residual : ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 →
    ∀ v, |residual t r v| ≤ C * (|t|+|r|) * ‖v‖ := by
  obtain ⟨C,hc,h⟩ := residual_bound
  let D := volumeFactor * (‖Sym2Tensor.symPartCLM‖ * C)
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have hD : 0 ≤ D := mul_nonneg volumeFactor_nonneg (by positivity)
  refine ⟨max 1 (2 * D * ‖values‖),le_max_left _ _,fun t r ht hr v => ?_⟩
  have htest (T : Vec 3 → SMat 3) (hT : ContinuousOn T ball)
      (hm : ∀ x ∈ ball, ‖T x‖ ≤ C*(|t|+|r|)) :
      ‖onB (sym T)‖ ≤ D * (|t|+|r|) := by
    unfold D
    rw [mul_assoc, mul_assoc]
    exact onB_bound (sym_cont hT) (by positivity) fun x hx =>
      (Sym2Tensor.symPartCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hm x hx) (norm_nonneg _))
  obtain ⟨ha,hb⟩ := continuous_test ht hr
  have h₁ := htest _ ha fun x hx => (norm_fst_le _).trans (h t r ht hr x hx)
  have h₂ := htest _ hb fun x hx => (norm_snd_le _).trans (h t r ht hr x hx)
  apply (paired_bound _ _ (values v)).trans
  apply (mul_le_mul (add_le_add h₁ h₂) (values.le_opNorm v) (norm_nonneg _) (by positivity)).trans
  apply le_trans (b := 2 * D * ‖values‖ * (|t|+|r|) * ‖v‖) (by ring_nf; exact le_rfl)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (norm_nonneg _)

end Gromov.Physics.Obstruction
