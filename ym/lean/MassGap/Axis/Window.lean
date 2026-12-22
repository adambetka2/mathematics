module

public import MassGap.Axis.Ward
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Set
namespace YMMassGap.Axis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {N : ℕ} (U : Descent.Channel (H →L[ℝ] H) N)

theorem projection_diff (x : H) {i j : ℕ} (hij : i ≤ j) :
    ‖U.cut.P i x - U.cut.P j x‖^2 = ‖U.cut.P i x‖^2 - ‖U.cut.P j x‖^2 := by
  have move (k : ℕ) (y : H) :
      inner ℝ (U.cut.P k x) y = inner ℝ x (U.cut.P k y) := by
    have e := (U.cut.P k).adjoint_inner_left y x
    rwa [← ContinuousLinearMap.star_eq_adjoint, U.cut.self] at e
  have e : inner ℝ (U.cut.P i x) (U.cut.P j x) = ‖U.cut.P j x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, move i, move j]
    change inner ℝ x ((U.cut.P i * U.cut.P j) x) =
      inner ℝ x ((U.cut.P j * U.cut.P j) x)
    rw [U.cut.meet i j hij, U.cut.meet j j le_rfl]
  rw [norm_sub_sq_real,e]
  ring

theorem window_limit (x : H) :
    ∃ y, Low U y ∧ Tendsto (fun j => U.cut.P j x) atTop (𝓝 y) := by
  let a (j : ℕ) := ‖U.cut.P j x‖^2
  have ha : Antitone a := by
    intro i j hij
    exact sub_nonneg.mp ((projection_diff U x hij) ▸ sq_nonneg _)
  have hc : CauchySeq (fun j => U.cut.P j x) := by
    have hb : BddBelow (range a) := ⟨0, by rintro _ ⟨i,rfl⟩; exact sq_nonneg _⟩
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨i,hi⟩ := ((tendsto_atTop_ciInf ha hb).eventually
      (gt_mem_nhds (show (⨅ j, a j) < (⨅ j, a j) + ε^2 by
        exact lt_add_of_pos_right _ (sq_pos_of_pos hε)))).exists
    refine ⟨i,fun j hij => ?_⟩
    rw [dist_comm,dist_eq_norm]
    have diff : ‖U.cut.P i x - U.cut.P j x‖^2 = a i - a j := projection_diff U x hij
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith only [diff,hi,ciInf_le hb j])
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y,?_,hy⟩
  intro i
  refine tendsto_nhds_unique_of_eventuallyEq (((U.cut.P i).continuous.tendsto y).comp hy) hy ?_
  filter_upwards [eventually_ge_atTop i] with j hij
  exact congrArg (fun q : H →L[ℝ] H => q x) (U.cut.meet i j hij)

variable {U} {B M : ℝ} {Ω : H} {p h : H →L[ℝ] H}

theorem first_moment (t : U.BandTest B M) (W : Local U Ω p) (R : Boost U p h) (x : H) :
    Tendsto (fun j => inner ℝ (U.cut.P j x) (h (U.cut.P j x))) atTop (𝓝 0) := by
  obtain ⟨y,hy,hlim⟩ := window_limit U x
  have ht := hlim.inner (𝕜 := ℝ) ((h.continuous.tendsto y).comp hlim)
  rw [band_energy_zero t W R hy] at ht
  exact ht

theorem no_light_weight (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hm : Tendsto (fun j => ∫ e in Ioc 0 (Descent.window j), e ∂μ) atTop (𝓝 0)) :
    ∀ᵐ e ∂μ, 0 < e → 1/2 < e := by
  have pos (b : ℝ) : 0 ≤ᵐ[μ.restrict (Ioc 0 b)] (fun e => e) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with e he using he.1.le
  have integrable (b : ℝ) : IntegrableOn (fun e => e) (Ioc 0 b) μ := by
    refine (integrable_const b).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with e he
    simpa [Real.norm_of_nonneg he.1.le] using he.2
  have hz : (∫ e in Ioc 0 (1/2), e ∂μ) = 0 := by
    refine le_antisymm (ge_of_tendsto hm (Eventually.of_forall fun j => ?_))
      (integral_nonneg_of_ae (pos _))
    apply setIntegral_mono_set (integrable _) (pos _)
    have hwin : 1/2 ≤ Descent.window j := by
      unfold Descent.window
      linarith only [show (0:ℝ) ≤ (3/4:ℝ)^j by positivity]
    exact Eventually.of_forall fun _ he => ⟨he.1,he.2.trans hwin⟩
  have he : ∀ᵐ e ∂μ.restrict (Ioc 0 (1/2)), e = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (pos _) (integrable _)).mp hz
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp he] with e he' hpos
  exact lt_of_not_ge fun hle => hpos.ne' (he' ⟨hpos,hle⟩)

end YMMassGap.Axis
