module

public import ym_mass_gap.quantum_rigidity.wilson_events

/-!
# Pin events defined by contraction of the Wilson detector

For the pointwise test in detector-coupling.md, a successful pin is
one where the norm of the second prediction is at most q times the first.
The event is measurable, even at zeros of the first prediction. On it
the mixed estimate follows from the norm comparison alone.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open MeasureTheory
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep
open YMMassGap.Shift YMMassGap.Shift.Cycle YMMassGap.WilsonPins
open YMMassGap.WilsonDetector
namespace YMMassGap.WilsonMeasurable

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {t : ℕ} [NeZero t]

theorem norm_cont (F : MarkPair G t) :
    Continuous (fun p => ‖prediction ν A F p‖) := by
  have e (p : Pins G t) : ‖prediction ν A F p‖ =
      Real.sqrt (predict ν A (F true) p ^ 2 + predict ν A (F false) p ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _),Complex.sq_norm,Complex.normSq_apply]
    simp only [prediction,sq]
  simp_rw [e]
  exact (((pred_cont ν A (F true)).pow 2).add ((pred_cont ν A (F false)).pow 2)).sqrt

def success (q : ℝ) (F H : MarkPair G t) : Set (Pins G t) :=
  {p | ‖prediction ν A H p‖ ≤ q * ‖prediction ν A F p‖}

theorem measurable_success (q : ℝ) (F H : MarkPair G t) :
    MeasurableSet (success ν A q F H) :=
  measurableSet_le (norm_cont ν A H).measurable
    (measurable_const.mul (norm_cont ν A F).measurable)

def cut (q : ℝ) (F H : MarkPair G t) :=
  event (success ν A q F H) (measurable_success ν A q F H)

theorem comparison {q : ℝ} (hq : 0 < q) {F H : MarkPair G t}
    (f : ∀ b, Local t (F b)) (h : ∀ b, Local t (H b)) :
    mixed ν A (cut ν A q F H) F H ≤ q * mixed ν A (cut ν A q F H) F F := by
  let W := cut ν A q F H
  rw [representation ν A W f h,representation ν A W f f,← integral_const_mul]
  apply integral_mono (finite ν A W F H) ((finite ν A W F F).const_mul q)
  intro p
  by_cases a : p ∈ success ν A q F H
  · have l : ‖prediction ν A H p‖ ^ 2 ≤ (q * ‖prediction ν A F p‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) a 2
    rw [mul_pow,Complex.sq_norm,Complex.sq_norm] at l
    simp only [Complex.normSq_apply,prediction] at l
    let x := predict ν A (F true) p
    let y := predict ν A (F false) p
    let u := predict ν A (H true) p
    let v := predict ν A (H false) p
    have d : x*u + y*v ≤ q*(x*x+y*y) := by
      apply le_of_mul_le_mul_left _ hq
      change u*u+v*v ≤ q^2*(x*x+y*y) at l
      nlinarith only [l,sq_nonneg (u-q*x),sq_nonneg (v-q*y)]
    have dp : 0 ≤ density ν A p := div_nonneg (sq_nonneg _) (normalizer ν A t).le
    have e : W.w p = 1 := by simp [W,cut,event,a]
    simp only [integrand,e,WilsonOrder.term,one_apply,one_mul]
    unfold x y u v at d
    linarith only [mul_le_mul_of_nonneg_left d dp]
  · have e : W.w p = 0 := by simp [W,cut,event,a]
    simp only [integrand,e,zero_mul,mul_zero,le_refl]

theorem signal (q : ℝ) {F H : MarkPair G t} (f : ∀ b, Local t (F b)) :
    mixed ν A (cut ν A q F H) F F =
      ∫ p in success ν A q F H, density ν A p * ‖prediction ν A F p‖^2 ∂base ν t := by
  rw [representation ν A _ f f,← integral_indicator (measurable_success ν A q F H)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases a : p ∈ success ν A q F H
  · simp only [integrand,cut,event,Set.indicator_of_mem a,one_mul,WilsonOrder.term,
      one_apply,Complex.sq_norm,Complex.normSq_apply,prediction,mul_add]
  · simp only [integrand,cut,event,Set.indicator_of_notMem a,zero_mul]

end YMMassGap.WilsonMeasurable
