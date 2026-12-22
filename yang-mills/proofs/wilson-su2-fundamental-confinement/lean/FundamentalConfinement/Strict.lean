module
public import FundamentalConfinement.Statement
@[expose] public section
noncomputable section
namespace Wave3.Area
open Wave3.Center YMMassGap YMMassGap.Infrared MeasureTheory

private lemma ci (μ : Law) {f : Obs} (h : Continuous f) :
    Integrable f (μ : Measure ConfigZ4) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma variance (μ : Law) {f : Obs} (h : Continuous f) :
    mean μ (fun U => (f U - mean μ f)^2) =
      mean μ (fun U => (f U)^2) - (mean μ f)^2 := by
  let a := mean μ f
  have hc : Continuous (fun U => f U ^ 2 - 2 * a * f U) :=
    (h.pow 2).sub (continuous_const.mul h)
  simp only [sub_sq,show ∀ x : ℝ, 2*x*a = 2*a*x by intro x; ring,← show a = mean μ f from rfl]
  change (∫ U, (f U ^ 2 - 2*a*f U + a^2) ∂μ) = (∫ U, f U^2 ∂μ) - a^2
  rw [integral_add (ci μ hc) (integrable_const _),
    integral_sub (f := fun U => f U ^ 2) (g := fun U => 2*a*f U) (ci μ (h.pow 2)) (ci μ (continuous_const.mul h)),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  change _ - 2 * a * a + a^2 = _
  ring

private lemma variance_pos (β : ℝ) (R : ℕ) (hR : 1 ≤ R) (U : ConfigZ4) (a : ℝ) :
    0 < mean ((wilson β 1).K R U) (fun W => (component 0 1 0 W - a)^2) := by
  have hc : Continuous (fun W => (component 0 1 0 W - a)^2) := ((component_cont 0 1 0).sub (continuous_const (y := a))).pow 2
  rw [wilson_mean β 1 R U hc]
  refine div_pos ?_ (wilson_partition_pos ..)
  have he : active 0 1 R (vertical 0) := by
    norm_num [active,Wave3.Center.interior,vertical,time,spatial,stepSiteZ4]
    omega
  obtain ⟨q,hq⟩ : ∃ q : SU2, q.val 0 ≠ a := by
    by_cases h : a = 1
    · exact ⟨minus,by rw [h]; change (-1 : ℝ) ≠ 1; norm_num⟩
    · exact ⟨1,Ne.symm h⟩
  let X : Box.Sample 1 R := fun _ => q
  have hx : component 0 1 0 (Box.fill U X) = q.val 0 := by
    simp [component,line,Box.fill_of _ _ _ he,X]
  have : (piHaar (Box.Inside 1 R)).IsOpenPosMeasure := by unfold piHaar; infer_instance
  have hh := (hc.mul (wilson_cont β 1 R).rexp).comp (Box.fill_right (N := 1) (R := R) U)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := X) hh
    (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun Y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (hx.trans_ne hq))) (Real.exp_pos _).ne'

lemma bias_lt (β : ℝ) (R : ℕ) (hR : 1 ≤ R) (U : ConfigZ4) : qnorm (bias β R U) < 1 := by
  let μ := (wilson β 1).K R U
  let f (i : Fin 4) (W : ConfigZ4) := component 0 1 i W ^ 2
  have hc (i) : Continuous (f i) := (component_cont ..).pow 2
  have hsum : mean μ (f 0) + mean μ (f 1) + mean μ (f 2) + mean μ (f 3) = 1 := by
    have hu : ∀ W, f 0 W + f 1 W + f 2 W + f 3 W = 1 := fun W => (line 0 1 W).property
    unfold mean
    rw [← integral_add (ci μ (hc 0)) (ci μ (hc 1)),
        ← integral_add (f := fun U => f 0 U + f 1 U) (ci μ ((hc 0).add (hc 1))) (ci μ (hc 2)),
        ← integral_add (f := fun U => f 0 U + f 1 U + f 2 U) (ci μ (((hc 0).add (hc 1)).add (hc 2))) (ci μ (hc 3))]
    simp only [hu, integral_const, probReal_univ, one_smul]
  have h (i) : (bias β R U i)^2 ≤ mean μ (f i) := by
    apply sub_nonneg.mp
    rw [show mean μ (f i) - (bias β R U i)^2 = _ from (variance μ (component_cont 0 1 i)).symm]
    exact integral_nonneg fun _ => sq_nonneg _
  have h0 : (bias β R U 0)^2 < mean μ (f 0) := by
    apply sub_pos.mp
    rw [show mean μ (f 0) - (bias β R U 0)^2 = _ from (variance μ (component_cont 0 1 0)).symm]
    exact variance_pos β R hR U _
  unfold qnorm
  exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith [h 1,h 2,h 3])

theorem strict (β : ℝ) (R : ℕ) (hR : 1 ≤ R) :
    ∃ b : ℝ, b < 1 ∧ ∀ U, qnorm (bias β R U) ≤ b := by
  have hc (i) : Continuous (fun U => bias β R U i) :=
    (mean_cont (component_cont ..)).comp ((wilson β 1).cont R)
  have hh : Continuous (fun U => qnorm (bias β R U)) :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2) |>.add ((hc 3).pow 2)).sqrt
  obtain ⟨U,_,hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.continuousOn
  exact ⟨_,bias_lt β R hR U, fun W => hm (Set.mem_univ W)⟩
end Wave3.Area
