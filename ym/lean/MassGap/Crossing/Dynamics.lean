module

public import MassGap.Response.Bridge
public import MassGap.Bending.GaussCost
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory YMMassGap.Bending YMMassGap.Response
namespace YMMassGap.Crossing

variable {S : Spectrum}

def weightedLaw (S : Spectrum) (h : S.Excited) : Spectrum where
  μ := S.μ.withDensity ENNReal.ofReal
  cut := S.cut
  edge := S.edge
  cut_nonneg := S.cut_nonneg
  nonneg := S.nonneg
  lower := (withDensity_absolutelyContinuous _ _).ae_le S.lower
  thick := by
    intro b hb
    rw [withDensity_apply _ measurableSet_Iic,lintegral_pos_iff_support (ENNReal.continuous_ofReal.measurable),
      Measure.restrict_apply (show MeasurableSet (Function.support ENNReal.ofReal) by
        exact (measurableSet_eq_fun ENNReal.continuous_ofReal.measurable
          (measurable_const (a:=(0:ENNReal)))).compl)]
    apply (S.thick _ hb).trans_le
    apply measure_mono_ae
    filter_upwards [h] with E he using fun hE => ⟨(ENNReal.ofReal_pos.mpr he).ne',hE⟩
  finite := by
    intro t ht
    apply (integrable_withDensity_iff_integrable_smul' (ENNReal.continuous_ofReal.measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    apply (S.moment ht).congr
    filter_upwards [h] with E he
    rw [ENNReal.toReal_ofReal he.le,smul_eq_mul]

theorem weighted_integral (h : S.Excited) (f : ℝ → ℝ) :
    (∫ E, f E ∂(weightedLaw S h).μ) = ∫ E, E*f E ∂S.μ := by
  change (∫ E, f E ∂S.μ.withDensity ENNReal.ofReal) = _
  rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.continuous_ofReal.measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h] with E he
  rw [ENNReal.toReal_ofReal he.le,smul_eq_mul]

theorem weighted_mean (h : S.Excited) (t : ℝ) :
    (weightedLaw S h).M t = second S t / S.N t := by
  unfold Spectrum.M Spectrum.D Spectrum.N second
  rw [weighted_integral h,weighted_integral h]

theorem edge_limit (h : S.Excited) :
    Tendsto (fun t => second S t / S.N t) atTop (𝓝 S.edge) := by
  exact (weightedLaw S h).mean_limit.congr (weighted_mean h)

theorem ratio_anti (h : S.Excited) {t u : ℝ} (ht : S.cut < t) (hu : t ≤ u) :
    second S u / S.N u ≤ second S t / S.N t := by
  rw [← weighted_mean h,← weighted_mean h]
  exact (weightedLaw S h).mean_anti ht hu

structure Balance (S : Spectrum) (a : ℝ) (V : ℝ → ℝ) : Prop where
  live : S.Excited
  split : ∀ t, S.cut < t → a*S.N t + V t ≤ second S t

variable {a : ℝ} {V : ℝ → ℝ}

theorem gauss_bound {A F Q D κ M V : ℝ} (_hk : 0 < κ)
    (stars : Q / 3 + 2 * D / 5 ≤ A) (outer : A ≤ 6 * F)
    (bochner : M = κ^2*(D+A+F+Q/2)+V) :
    (8*κ/9)*(κ*Q) + 22/15*κ^2*D + V ≤ M := by
  linarith only [bochner,mul_le_mul_of_nonneg_left (GaussCost.mixed stars outer)
    (sq_nonneg κ),show 0 ≤ κ^2 by positivity]

theorem gauss_balance (hx : S.Excited) {κ : ℝ} (hk : 0 < κ)
    (geo : ∀ t, S.cut < t → ∃ A F Q D : ℝ, 0 ≤ D ∧ S.N t = κ*Q ∧
      Q / 3 + 2 * D / 5 ≤ A ∧ A ≤ 6 * F ∧ second S t = κ^2*(D+A+F+Q/2)+V t) :
    Balance S (8*κ/9) V where
  live := hx
  split t ht := by
    obtain ⟨A,F,Q,D,hd,hn,h₁,h₂,h₃⟩ := geo t ht
    rw [hn]
    linarith only [gauss_bound hk h₁ h₂ h₃,show 0 ≤ 22/15*κ^2*D by positivity]

theorem soft_exclusion (B : Balance S a V) {t r : ℝ} (ht : S.cut < t)
    (hr : second S t / S.N t ≤ r) :
    ∀ u, t ≤ u → V u ≤ (r-a)*S.N u := by
  intro u hu
  have hh := ht.trans_le hu
  have he := (div_le_iff₀ (S.moment_pos B.live hh)).mp ((ratio_anti B.live ht hu).trans hr)
  linarith only [he,B.split u hh]

theorem eventual_deficit (B : Balance S a V) {r : ℝ} (hr : S.edge < r) :
    ∀ᶠ t in atTop, V t < (r-a)*S.N t := by
  filter_upwards [eventually_gt_atTop S.cut,
    (edge_limit B.live).eventually_lt_const hr] with t ht he
  have hd := (div_lt_iff₀ (S.moment_pos B.live ht)).mp he
  linarith only [hd,B.split t ht]

theorem persistent (B : Balance S a V) {δ : ℝ}
    (hs : ∃ᶠ t in atTop, -δ*S.N t ≤ V t) :
    a-δ ≤ S.edge := by
  by_contra! h
  obtain ⟨t,ht,hu⟩ := (hs.and_eventually (eventual_deficit B h)).exists
  linarith only [ht,hu]

theorem recurrent_zero (B : Balance S a V) (hs : ∃ᶠ t in atTop, V t = 0) :
    a ≤ S.edge := by
  have he : ∃ᶠ t in atTop, -(0:ℝ)*S.N t ≤ V t := hs.mono fun t ht => by simp [ht]
  simpa using persistent B he

theorem eventual_negative (B : Balance S a V) (hs : S.edge < a) :
    ∀ᶠ t in atTop, V t < 0 := by
  simpa using eventual_deficit B hs

end YMMassGap.Crossing
