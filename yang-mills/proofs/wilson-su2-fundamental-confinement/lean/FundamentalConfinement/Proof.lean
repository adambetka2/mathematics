module
public import FundamentalConfinement.Transfer
public import FundamentalConfinement.Strict
@[expose] public section
noncomputable section
namespace Wave3.Area
open Wave3.Center YMMassGap YMMassGap.Strings YMMassGap.Infrared MeasureTheory Real Filter

lemma squares (p : Q) : qnorm p ^ 2 = ∑ i, p i ^ 2 := by
  rw [qnorm,Real.sq_sqrt (by positivity),Fin.sum_univ_four]

lemma tower_norm (β : ℝ) (R : ℕ) (hR : 1 ≤ R) (U : ConfigZ4) {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ V, qnorm (bias β 1 V) ≤ b) : qnorm (bias β R U) ≤ b := by
  let μ := (wilson β 1).K R U
  let f (i : Fin 4) (V : ConfigZ4) := bias β 1 V i
  have hc (i) : Continuous (f i) := (continuous_apply i).comp (bias_cont β 1)
  have hi2 (i) : Integrable (fun V => f i V ^ 2) (μ : Measure ConfigZ4) :=
    ((hc i).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have var (i) : bias β R U i ^ 2 ≤ mean μ (fun V => f i V ^ 2) := by
    have e : mean μ (f i) = bias β R U i :=
      (wilson β 1).tower 1 R hR U _ (component_cont 0 1 i)
    rw [← e,← sub_nonneg,← variance μ (hc i)]
    exact integral_nonneg fun _ => sq_nonneg _
  apply le_of_sq_le_sq _ hb
  rw [squares]
  refine (Finset.sum_le_sum (fun i _ => var i)).trans ?_
  unfold mean
  rw [← integral_finsetSum _ (fun i _ => hi2 i)]
  apply le_trans (integral_mono (integrable_finsetSum _ (fun i _ => hi2 i))
    (integrable_const (b^2)) (fun V => ?_))
  · simp
  · exact (squares (bias β 1 V)).symm.le.trans (pow_le_pow_left₀ (qnorm_nonneg _) (bound V) 2)

theorem uniform_contraction (β : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ R, 1 ≤ R → ∀ U, qnorm (bias β R U) ≤ b := by
  obtain ⟨b,hb,h⟩ := strict β 1 le_rfl
  have p := (qnorm_nonneg _).trans (h (fun _ => 1))
  exact ⟨b,p,hb,fun R hR U => tower_norm β R hR U p h⟩

theorem time_decay (β : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ μ, DLR β μ → ∀ R T : ℕ, 1 ≤ R →
      |mean μ (rectWilsonLoopZ4 R T)| ≤ b^T := by
  obtain ⟨b,hb,h,h'⟩ := uniform_contraction β
  exact ⟨b,hb,h,fun _ hm R T hR => power_bound hm hb (h' R hR) T⟩

theorem screening_area {β : ℝ} (hs : Screening β) : AreaLaw β := by
  obtain ⟨a,ha,hs⟩ := hs
  obtain ⟨K,hK⟩ := eventually_atTop.1 hs
  obtain ⟨b,_,h,h'⟩ := uniform_contraction β
  let d := (1-b) / ((K:ℝ)+1)
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  let c := min a d
  refine ⟨c,lt_min ha hd,fun μ hm R T hR _ => ?_⟩
  rw [mul_comm _ (T:ℝ),Real.exp_natCast_mul]
  apply power_bound hm (exp_pos _).le
  intro U
  by_cases e : K ≤ R
  · exact (hK R e U).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)))
  have he : (R:ℝ) ≤ (K:ℝ)+1 := by exact_mod_cast (show R ≤ K+1 by omega)
  have H := mul_le_mul (show c ≤ d from min_le_right _ _) he (by positivity) hd.le
  rw [show d * ((K:ℝ)+1) = 1-b from div_mul_cancel₀ _ (by positivity)] at H
  exact (h' R hR U).trans ((show b ≤ -c*R+1 by linarith).trans (add_one_le_exp _))
end Wave3.Area
