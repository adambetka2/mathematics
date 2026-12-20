module
public import wave3.gauss_extension.estimate
public import wave3.gauss_extension.rough
@[expose] public section
noncomputable section
namespace Wave3.Gauss
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Field E} {C R : ℝ} {χ : X → ℝ} {U : Electric E}

private lemma pair_int {μ : Measure X} {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x,g x⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

lemma corrected (hR : 0 < R) (hc : ContDiff ℝ ∞ χ)
    (hi : ∀ x, ‖x‖ ≤ 2*R → χ x = 1) (hz : ∀ x, 3*R ≤ ‖x‖ → χ x = 0)
    (ha : LocallySquare A) (hg : GaussOn A U (shell R))
    (he : MemLp (weight R • error χ U) 2 (volume.restrict (ball (0:X) (2*R))ᶜ))
    {d : Lp E 2 (volume.restrict (ball (0:X) (2*R))ᶜ)}
    (hd : Solves (ball (0:X) (2*R))ᶜ R A (error χ U) d) :
    GaussOn A (χ • U - lift R ((ball (0:X) (2*R))ᶜ.indicator d)) (out R) := by
  let Ω := (ball (0:X) (2*R))ᶜ
  have hs : MeasurableSet Ω := measurableSet_ball.compl
  intro φ ht hp
  have ht' : Test (χ • φ) := ⟨hc.smul ht.1,ht.2.smul_left⟩
  have hp' : tsupport (χ • φ) ⊆ shell R := by
    refine subset_inter ((tsupport_smul_subset_right _ _).trans hp) ?_
    apply (tsupport_smul_subset_left _ _).trans
    apply Subset.trans _ (closedBall_subset_ball (by linarith : 3*R < 4*R))
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (hz x h.le)
  obtain ⟨h₁,h₂⟩ := hg _ ht' hp'
  let a := fun x => ⟪error χ U x,φ x⟫
  let b := fun x => ⟪d x,radial R A φ x⟫
  have ha' : Integrable a (volume.restrict Ω) := by
    apply (pair_int he (ht.scaled_mem hR _)).congr
    filter_upwards with x
    rw [Pi.smul_apply',scaled,real_inner_smul_left,real_inner_smul_right,
      ← mul_assoc,mul_inv_cancel₀ (weight_pos hR x).ne',one_mul]
  have hb : Integrable b (volume.restrict Ω) := pair_int (Lp.memLp d) (radial_rough hR ha _ ht)
  have heq : pairing A (χ • U - lift R (Ω.indicator d)) φ =
      pairing A U (χ • φ) - Ω.indicator (a+b) := by
    funext x
    rw [Pi.sub_apply,pairing_cut hc ht]
    have hsub : pairing A (χ • U - lift R (Ω.indicator d)) φ x =
        pairing A (χ • U) φ x - pairing A (lift R (Ω.indicator d)) φ x := by
      simp only [pairing,Pi.sub_apply,inner_sub_left,Finset.sum_sub_distrib]
    rw [hsub,pairing_lift]
    by_cases hx : x ∈ Ω
    · simp [hx,a,b]; ring
    have hx' : ‖x‖ < 2*R := by simpa [Ω] using hx
    have hf : χ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx')] with y hy
      exact hi y (le_of_lt hy)
    simp [hx,error,hf.fderiv_eq (𝕜 := ℝ)]
  have hi' := (integrable_indicator_iff hs).mpr (ha'.add hb)
  rw [heq]
  refine ⟨h₁.sub hi',?_⟩
  rw [integral_sub' h₁ hi',h₂,integral_indicator hs,integral_add' ha' hb]
  have hh : (∫ x in Ω, b x) = -(∫ x in Ω, a x) := hd φ ht
  rw [hh,add_neg_cancel,sub_zero]

variable [CompleteSpace E]

/-- Critical four-dimensional electric extension for a fixed continuous
metric connection. The input field may be the zero extension of shell data.
The bound is independent of the radius and the size of the connection. -/
theorem extension : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∀ A : Field E, LocallySquare A → Skew A →
    ∀ U : Electric E, ∀ hU : MemLp U 2 volume, GaussOn A U (shell R) →
    ∃ V : Electric E, ∃ hV : MemLp V 2 volume,
      ‖hV.toLp _‖ ≤ K * ‖hU.toLp _‖ ∧ EqOn V U (ball 0 (2*R)) ∧ GaussOn A V (out R) := by
  obtain ⟨C,hC,H⟩ := cutoff
  refine ⟨1 + 16*C,by positivity,fun R hR A ha hs U hU hg => ?_⟩
  obtain ⟨χ,hχ,hb,hi,hz,hD⟩ := H R hR
  obtain ⟨he,hb'⟩ := error_estimate hR hχ hz hD hU
  obtain ⟨d,hd,hsol⟩ := weighted (exterior_ball _) hR hs (radial_rough hR ha) _ he
  obtain ⟨hl,hl'⟩ := lift_estimate hR d
  have hh (x) : ‖(χ • U) x‖ ≤ 1 * ‖U x‖ := by
    rw [Pi.smul_apply',norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have hm := hU.of_le_mul (hχ.continuous.aestronglyMeasurable.smul hU.aestronglyMeasurable)
    (Eventually.of_forall hh)
  refine ⟨_,hm.sub hl,?_,?_,corrected hR hχ hi hz ha hg he hsol⟩
  · rw [MemLp.toLp_sub hm hl,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (lp_bound hm hU hh) (hl'.trans (hd.trans hb')))
  · intro x hx
    have hn : x ∉ (ball (0:X) (2*R))ᶜ := not_not.mpr hx
    funext i
    simp [Pi.smul_apply',lift,hn,hi x (by simpa using (mem_ball.mp hx).le)]
end Wave3.Gauss
