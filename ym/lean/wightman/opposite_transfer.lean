import OpenAIContinuumAdapter
import ym_mass_gap.opposite.bath_bound

/-! Conditional bridge to the pinned Wightman interface. The matching
condition is a separate hypothesis about the run and its insertion laws. -/
noncomputable section
set_option autoImplicit false
namespace YMMassGap.OpenAIContinuumAdapter
open scoped Topology InnerProductSpace
open MeasureTheory Set Real Filter YMMassGap.Opposite Torus Gromov.Quantum.Thermal
open YMMassGap.RigidityStep

theorem openai_wightman_gap_of_pressure
    {H : YangMills.HilbertSpace} {L : YangMills.FieldLabels}
    (T : YangMills.WightmanTheory H L) (hW0 : T.W0) (hW1 : T.W1)
    {A : ℕ} {D : ℕ → ℕ} {Z : ℕ → ℕ → YMMassGap.RigidityStep.Table}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧
      ThermalBridge.pressure (Z p k) (A*D k) ≤ 151/100000))
    (link : ∀ word : List (L.carrier × YangMills.TestFunction),
      ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
      ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
        ∃ (n : ℕ) (R : Tori (Z p k)), 3*(A*D k) ≤ n ∧
          A*D k*m ≤ n ∧ Moments.Triple
            ((T.energyMomentum.diagonal (T.fields.vector word).1).map YangMills.time)
            (2*(A:ℝ)) j ε B (A*D k) n (R.r n n n)) :
    T.energyMomentum.projection (YangMills.time ⁻¹' Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 := by
  refine Moments.periodic_transfer (S := openai_wightman_to_stripped_spectral_core T hW0 hW1)
    a (Moments.ready_pressure cal) ?_
  rintro _ ⟨word,rfl⟩
  exact link word

theorem openai_wightman_gap_of_angles
    {H : YangMills.HilbertSpace} {L : YangMills.FieldLabels}
    (T : YangMills.WightmanTheory H L) (hW0 : T.W0) (hW1 : T.W1)
    {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ PassAngles (b p k) (A*D k)))
    (link : ∀ word : List (L.carrier × YangMills.TestFunction),
      ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
      ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
        ∃ (n : ℕ) (R : Tori (table (su2 (b p k)) su2Haar)), 3*(A*D k) ≤ n ∧
          A*D k*m ≤ n ∧ Moments.Triple
            ((T.energyMomentum.diagonal (T.fields.vector word).1).map YangMills.time)
            (2*(A:ℝ)) j ε B (A*D k) n (R.r n n n)) :
    T.energyMomentum.projection (YangMills.time ⁻¹' Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 := by
  refine Moments.periodic_transfer (S := openai_wightman_to_stripped_spectral_core T hW0 hW1)
    a (Moments.ready_recurrent cal) ?_
  rintro _ ⟨word,rfl⟩
  exact link word

theorem openai_wightman_sharp_of_scheduled_measurements
    {H : YangMills.HilbertSpace} {L : YangMills.FieldLabels}
    (T : YangMills.WightmanTheory H L) (hW0 : T.W0) (hW1 : T.W1)
    (hfaith : T.fields.Faithful)
    (c : L.carrier) (hc_ne : c ≠ 0)
    (hc_centered : ∀ f : YangMills.TestFunction,
      inner ℂ T.fields.vacuum.1 (T.fields.field c f T.fields.vacuum).1 = 0)
    (Word Character : Type)
    [MetricSpace Character] [MeasurableSpace Character] [BorelSpace Character]
    [CompactSpace Character]
    (phaseMeasure : Measure Character) [IsProbabilityMeasure phaseMeasure]
    [phaseMeasure.IsOpenPosMeasure] (selected : Character)
    (unselected : Word → ℂ) (sig : Character → Word → ℂ)
    (sig_cont : ∀ w, Continuous (fun χ => sig χ w))
    (sig_injective : Function.Injective sig)
    (mixture : ∀ w, (∫ χ, sig χ w ∂phaseMeasure) = unselected w)
    (trainCorr : Word → ℕ → ℂ)
    (train_tendsto : ∀ w, Tendsto (fun j : ℕ => trainCorr w j) atTop
      (𝓝 (∫ χ, star (sig χ w) * sig χ w ∂phaseMeasure)))
    {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧
      (Mixed.Pass (b p k) (A*D k) ∨ Bath.Pass (b p k) (A*D k))))
    (train : Moments.TrainMatch (openai_wightman_to_stripped_continuum T hW0 hW1
      hfaith c hc_ne hc_centered Word Character phaseMeasure selected unselected sig sig_cont
      sig_injective mixture trainCorr train_tendsto) A D (Moments.wilson b))
    (link : Subsingleton Character → Moments.PeriodicMatch
      (openai_wightman_to_stripped_spectral_core T hW0 hW1) A D (Moments.wilson b)) :
    Subsingleton Character ∧
    T.energyMomentum.projection (YangMills.time ⁻¹' Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 ∧
    ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ T.energyMomentum.projection (YangMills.time ⁻¹' Ioo 0 d) = 0} m ∧
      T.energyMomentum.projection (YangMills.time ⁻¹' Ioo 0 m) = 0 :=
  Bath.transfer (openai_wightman_to_stripped_continuum T hW0 hW1
      hfaith c hc_ne hc_centered Word Character phaseMeasure selected unselected sig sig_cont
      sig_injective mixture trainCorr train_tendsto) a cal train link

end YMMassGap.OpenAIContinuumAdapter

#print axioms YMMassGap.OpenAIContinuumAdapter.openai_wightman_gap_of_angles
#print axioms YMMassGap.OpenAIContinuumAdapter.openai_wightman_sharp_of_scheduled_measurements
#print axioms YMMassGap.OpenAIContinuumAdapter.openai_wightman_gap_of_pressure
