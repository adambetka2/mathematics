module

public import ym_mass_gap.holonomy.tail

/-! Average flatness and extreme plaquettes in the same four-dimensional
Wilson ensemble. No independence of plaquettes is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Real YMMassGap.SU2 Finset MeasureTheory Filter Topology
namespace YMMassGap.Holonomy

variable {L T : ℕ} [NeZero L] [NeZero T]

def volume (L T : ℕ) : ℝ := Fintype.card (Site4 L T)

theorem volume_ge (L T : ℕ) [NeZero L] [NeZero T] : 1 ≤ volume L T := by
  unfold volume
  exact_mod_cast Fintype.card_pos (α:=Site4 L T)

theorem small_cube {d : ℝ} (hd : 0 < d) :
    ∃ C : Set SU2, MeasurableSet C ∧ 0 < su2Haar.real C ∧
      ∀ a : Frame, (∀ i, a i ∈ C) → 1-d ≤ normTrace (loop a) := by
  have hc : ContinuousAt (fun a : Frame => normTrace (loop a)) 1 :=
    (continuous_normTrace.comp loop_cont).continuousAt
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hc d hd
  refine ⟨Metric.ball 1 r, Metric.isOpen_ball.measurableSet,
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos su2Haar
      ⟨1,Metric.mem_ball_self hr⟩).ne' (measure_ne_top _ _),fun a ha => ?_⟩
  have b := h ((dist_pi_lt_iff hr).mpr (show ∀ i, dist (a i) ((1:Frame) i) < r from ha))
  simp [Real.dist_eq,loop,normTrace_one] at b
  unfold loop
  linarith [(abs_lt.mp b).1]

theorem near_identity {d : ℝ} {C : Set SU2}
    (hc : ∀ a : Frame, (∀ i, a i ∈ C) → 1-d ≤ normTrace (loop a))
    (U : Config4 L T) (hu : U ∈ Set.univ.pi (fun _ => C)) :
    6 * volume L T * (1-d) ≤ wilsonAction4 1 U := by
  have e : plaqPairs4.card = 6 := by decide
  have lower (x : Site4 L T) (p : Fin 4 × Fin 4) :
      1-d ≤ normTrace (plaquetteHol4 U x p.1 p.2) := by
    refine hc (frame U (x,p)) (fun i => ?_)
    fin_cases i <;> exact hu _ (Set.mem_univ _)
  unfold wilsonAction4
  rw [one_mul]
  have h := sum_le_sum (s:=(univ : Finset (Site4 L T))) fun x _ =>
    sum_le_sum (s:=plaqPairs4) fun p _ => lower x p
  simp only [sum_const,card_univ,e,nsmul_eq_mul] at h
  push_cast at h
  unfold volume
  linarith only [h]

theorem cube_lower {d : ℝ} {C : Set SU2} (hm : MeasurableSet C)
    (hp : 0 < su2Haar.real C)
    (hc : ∀ a : Frame, (∀ i, a i ∈ C) → 1-d ≤ normTrace (loop a))
    {b : ℝ} (hb : 0 ≤ b) :
    exp (volume L T * (4*log (su2Haar.real C)+6*b*(1-d))) ≤
      ∫ U in Set.univ.pi (fun _ => C), wilsonWeight4 b U ∂configHaar4 L T := by
  let A : Set (Config4 L T) := Set.univ.pi fun _ => C
  have ha : MeasurableSet A := MeasurableSet.univ_pi (fun _ => hm)
  have size : (configHaar4 L T).real A = exp (volume L T * (4*log (su2Haar.real C))) := by
    have e : Fintype.card (Link4 L T) = Fintype.card (Site4 L T) * 4 := by
      rw [Fintype.card_prod,Fintype.card_fin]
    unfold Measure.real configHaar4 piHaar A
    rw [Measure.pi_pi,prod_const,card_univ,ENNReal.toReal_pow]
    change (su2Haar.real C) ^ _ = _
    rw [← exp_log hp, ← exp_natCast_mul,e,volume]
    unfold Measure.real; push_cast; ring_nf
  let W := wilsonWeight4 (L:=L) (T:=T) b
  have hw : Integrable W (configHaar4 L T) :=
    (continuous_wilsonAction4 b).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let k := exp (6 * b * volume L T * (1-d))
  have lift (U : Config4 L T) (hu : U ∈ A) : k ≤ W U := by
    have g := mul_le_mul_of_nonneg_left (near_identity hc U hu) hb
    apply exp_le_exp.mpr
    simp only [wilsonAction4,one_mul] at g ⊢
    linarith only [g]
  have sub := setIntegral_mono_on (integrable_const k).integrableOn hw.integrableOn ha lift
  rw [setIntegral_const,size,smul_eq_mul,← exp_add] at sub
  exact le_trans (le_of_eq (congrArg exp (by ring))) sub

theorem partition_lower {d : ℝ} {C : Set SU2} (hm : MeasurableSet C)
    (hp : 0 < su2Haar.real C)
    (hc : ∀ a : Frame, (∀ i, a i ∈ C) → 1-d ≤ normTrace (loop a))
    {b : ℝ} (hb : 0 ≤ b) :
    exp (volume L T * (4*log (su2Haar.real C)+6*b*(1-d))) ≤ wilsonPartition4 L T b := by
  have hw : Integrable (wilsonWeight4 b) (configHaar4 L T) :=
    (continuous_wilsonAction4 b).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (cube_lower hm hp hc hb).trans (setIntegral_le_integral hw
    (Eventually.of_forall fun _ => (exp_pos _).le))

/-- Probability of the union of two failures. The mean half-trace over the
whole four-volume is too small, or the prescribed trace occurs too seldom
on the selected spatial plaquettes. -/
def failure (s : Finset (Site4 L T)) (y : SU2) (δ d k b : ℝ) : ℝ :=
  wilsonExpect4 L T b (fun U =>
    if wilsonAction4 1 U ≤ 6 * volume L T * (1-d) ∨ hits y δ s U ≤ k then 1 else 0)

theorem failure_nn (s : Finset (Site4 L T)) (y : SU2) (δ d k b : ℝ) :
    0 ≤ failure s y δ d k b := by
  refine mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
    (integral_nonneg (fun _ => mul_nonneg ?_ (exp_pos _).le))
  dsimp only; split <;> norm_num

theorem failure_le (s : Finset (Site4 L T)) (y : SU2) (δ d k : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    failure s y δ d k b ≤
      (wilsonPartition4 L T b)⁻¹ * exp (6*b*volume L T*(1-d)) + few y δ s b k := by
  let μ := configHaar4 L T
  let W := wilsonWeight4 (L:=L) (T:=T) b
  let A := {U : Config4 L T | wilsonAction4 1 U ≤ 6 * volume L T * (1-d)}
  let B := {U : Config4 L T | hits y δ s U ≤ k}
  have ha : MeasurableSet A := measurableSet_le (continuous_wilsonAction4 1).measurable measurable_const
  have hm : MeasurableSet B := measurableSet_le (hits_meas y δ s) measurable_const
  have hw : Integrable W μ :=
    (continuous_wilsonAction4 b).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let c := exp (6*b*volume L T*(1-d))
  have sub (U : Config4 L T) : (A ∪ B).indicator W U ≤ c + B.indicator W U := by
    have cp : 0 ≤ c := (exp_pos _).le
    have wp : 0 ≤ W U := (exp_pos _).le
    by_cases h : U ∈ B
    · rw [Set.indicator_of_mem (Set.mem_union_right A h),Set.indicator_of_mem h]; linarith
    rw [Set.indicator_of_notMem h,add_zero]
    by_cases h' : U ∈ A
    · rw [Set.indicator_of_mem (Set.mem_union_left _ h')]
      change wilsonAction4 1 U ≤ _ at h'
      apply exp_le_exp.mpr
      have price := mul_le_mul_of_nonneg_left h' hb
      simp only [wilsonAction4,one_mul] at price ⊢
      linarith only [price]
    · exact (Set.indicator_of_notMem (show U ∉ A ∪ B from not_or.mpr ⟨h',h⟩) _).le.trans cp
  have q := integral_mono (hw.indicator (ha.union hm)) ((integrable_const c).add (hw.indicator hm)) sub
  simp only [Pi.add_apply] at q
  rw [integral_add (integrable_const c) (hw.indicator hm),integral_const,
    probReal_univ,one_smul] at q
  unfold failure few wilsonExpect4
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  simp only [ite_mul,one_mul,zero_mul]
  have ea : (A ∪ B).indicator W = fun U =>
      if wilsonAction4 1 U ≤ 6*volume L T*(1-d) ∨ hits y δ s U ≤ k then W U else 0 := by
    funext U; simp [Set.indicator,A,B]
  have eb : B.indicator W = fun U => if hits y δ s U ≤ k then W U else 0 := by
    funext U; simp [Set.indicator,B]
  rw [ea,eb] at q
  exact q

theorem average_cost {D : ℕ → ℕ} (mono : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 slope)) :
    Tendsto b atTop atTop := by
  have ps : 0 < slope := lt_trans (by norm_num) slope_bounds.1
  have den : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop
  apply (run.pos_mul_atTop ps (tendsto_log_atTop.comp den)).congr'
  filter_upwards [den.eventually (eventually_gt_atTop 1)] with n hn
  exact div_mul_cancel₀ _ (log_pos hn).ne'

/-- The probability that either requirement fails tends to zero, in one law.
    The target can vary with the cutoff. The tolerance stays fixed. -/
theorem coexistence {D L T : ℕ → ℕ} [∀ n, NeZero (L n)] [∀ n, NeZero (T n)]
    (mono : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 slope))
    (space : ∀ᶠ n in atTop, D n ≤ L n) (time : ∀ᶠ n in atTop, 2 ≤ T n)
    (t : ∀ n, Fin (T n)) (target : ℕ → SU2)
    {δ d c : ℝ} (hd : 0 < δ) (hp : 0 < d) (hc : 0 < c) (gap : 8*slope+c < 3) :
    Tendsto (fun n => failure (slice (L n) (t n)) (target n) δ d (exp (c*log (D n:ℝ))) (b n))
      atTop (𝓝 0) := by
  obtain ⟨C,hm,hq,hw⟩ := small_cube (show 0 < d/2 by positivity)
  have tail := slice_limit mono run space time t target hd hc gap
  have hb := average_cost mono run
  have big : Tendsto (fun n => 4*log (su2Haar.real C)+3*d*b n) atTop atTop := by
    exact tendsto_atTop_mono' atTop (f₁:=fun n => d*b n) (by
      filter_upwards [(hb.const_mul_atTop hp).eventually
        (eventually_ge_atTop (-(2*log (su2Haar.real C))))] with n hn
      linarith) (hb.const_mul_atTop hp)
  have bound := (tendsto_exp_neg_atTop_nhds_zero.comp big).add tail
  rw [zero_add] at bound
  refine squeeze_zero' (Eventually.of_forall (fun n => failure_nn _ _ _ _ _ _)) ?_ bound
  filter_upwards [hb.eventually (eventually_ge_atTop 0),
    big.eventually (eventually_ge_atTop 0)] with n hn hu
  refine (failure_le _ _ _ _ _ hn).trans (add_le_add_left ?_ _)
  have low := partition_lower (L:=L n) (T:=T n) hm hq hw hn
  have hi := one_div_le_one_div_of_le (exp_pos _) low
  simp only [one_div] at hi
  refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans ?_
  rw [Function.comp_apply,← exp_neg,← exp_add,exp_le_exp]
  linarith only [mul_nonneg (sub_nonneg.mpr (volume_ge (L n) (T n))) hu]

end YMMassGap.Holonomy
