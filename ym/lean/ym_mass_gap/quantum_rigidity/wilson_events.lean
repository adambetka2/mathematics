module

public import ym_mass_gap.quantum_rigidity.wilson_measurable

/-!
# Size-biased contraction events for Wilson predictions

The observable pairs are the real and imaginary parts. The weight may
be any measurable function of both pins between zero and one. For the
specific contraction event only the signal mass needs to be estimated.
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

structure Gate (G : Type) [TopologicalSpace G] [MeasurableSpace G] (t : ℕ) where
  w : Pins G t → ℝ
  measurable : Measurable w
  cap : ∀ p, w p ∈ Set.Icc (0:ℝ) 1

instance : One (Gate G t) := ⟨⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩⟩

def event (S : Set (Pins G t)) (hs : MeasurableSet S) : Gate G t where
  w := S.indicator (fun _ => 1)
  measurable := measurable_const.indicator hs
  cap p := by by_cases h : p ∈ S <;> simp [h]

def mixed (W : Gate G t) (F H : MarkPair G t) :=
  pair ν A W.w (F true) (H true) + pair ν A W.w (F false) (H false)

def integrand (W : Gate G t) (F H : MarkPair G t) (p : Pins G t) :=
  W.w p * (WilsonOrder.term ν A 1 (F true) (H true) p +
    WilsonOrder.term ν A 1 (F false) (H false) p)

theorem weighted_integrable (W : Gate G t) {f : Pins G t → ℝ}
    (hi : Integrable f (base ν t)) : Integrable (fun p => W.w p * f p) (base ν t) := by
  apply hi.bdd_mul W.measurable.aestronglyMeasurable (c := 1)
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (W.cap _).1]
  exact (W.cap _).2

theorem finite (W : Gate G t) (F H : MarkPair G t) :
    Integrable (integrand ν A W F H) (base ν t) :=
  weighted_integrable ν W ((WilsonOrder.term_int ν A 1 (F true) (H true)).add
    (WilsonOrder.term_int ν A 1 (F false) (H false)))

theorem representation (W : Gate G t) {F H : MarkPair G t}
    (f : ∀ b, Local t (F b)) (h : ∀ b, Local t (H b)) :
    mixed ν A W F H = ∫ p, integrand ν A W F H p ∂base ν t := by
  have i (b : Bool) : Integrable (fun p => W.w p * WilsonOrder.term ν A 1 (F b) (H b) p)
      (base ν t) := weighted_integrable ν W (WilsonOrder.term_int ν A 1 _ _)
  have e (b : Bool) : pair ν A W.w (F b) (H b) =
      ∫ p, W.w p * WilsonOrder.term ν A 1 (F b) (H b) p ∂base ν t := by
    rw [disintegrate ν A W.measurable W.cap (f b) (h b)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [WilsonOrder.term,one_apply,one_mul]
    ring
  rw [mixed,e,e,← integral_add (i true) (i false)]
  simp only [integrand,mul_add]

theorem diagonal (F : MarkPair G t) : mixed ν A 1 F F = WilsonDetector.reading ν A F :=
  WilsonOrder.diagonal ν A F

def loss (W : Gate G t) (F H : MarkPair G t) (r : ℝ) (p : Pins G t) :=
  W.w p * (WilsonOrder.cost ν A 1 (F true) (H true) r p +
    WilsonOrder.cost ν A 1 (F false) (H false) r p)

theorem loss_int (W : Gate G t) (F H : MarkPair G t) (r : ℝ) :
    Integrable (loss ν A W F H r) (base ν t) :=
  weighted_integrable ν W ((WilsonOrder.cost_int ν A 1 (F true) (H true) r).add
    (WilsonOrder.cost_int ν A 1 (F false) (H false) r))

theorem expand (W : Gate G t) {F H : MarkPair G t} (f : ∀ b, Local t (F b))
    (h : ∀ b, Local t (H b)) (r : ℝ) :
    mixed ν A W H H - 2*r*mixed ν A W F H + r^2*mixed ν A W F F =
      ∫ p, loss ν A W F H r p ∂base ν t := by
  have i : Integrable (fun p => integrand ν A W H H p - 2*r*integrand ν A W F H p)
      (base ν t) := (finite ν A W H H).sub ((finite ν A W F H).const_mul _)
  rw [representation ν A W h h, representation ν A W f h, representation ν A W f f,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (finite ν A W H H) ((finite ν A W F H).const_mul _),
    ← integral_add i ((finite ν A W F F).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [integrand,loss,WilsonOrder.cost,WilsonOrder.term,one_apply]
  ring

theorem order (W : Gate G t) {F H : MarkPair G t} (f : ∀ b, Local t (F b))
    (h : ∀ b, Local t (H b)) (r : ℝ) :
    0 ≤ mixed ν A W H H - 2*r*mixed ν A W F H + r^2*mixed ν A W F F ∧
    mixed ν A W H H - 2*r*mixed ν A W F H + r^2*mixed ν A W F F ≤
      WilsonDetector.reading ν A H - 2*r*mixed ν A 1 F H + r^2*WilsonDetector.reading ν A F := by
  rw [← diagonal,← diagonal,expand ν A W f h,expand ν A 1 f h]
  have z (p : Pins G t) (b : Bool) : 0 ≤ WilsonOrder.cost ν A 1 (F b) (H b) r p := by
    simp only [WilsonOrder.cost,one_apply,mul_one]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (normalizer ν A t).le) (sq_nonneg _)
  constructor
  · exact integral_nonneg fun p => mul_nonneg (W.cap p).1 (add_nonneg (z p true) (z p false))
  · apply integral_mono (loss_int ν A W F H r) (loss_int ν A 1 F H r)
    exact fun p => mul_le_mul_of_nonneg_right (W.cap p).2 (add_nonneg (z p true) (z p false))

end YMMassGap.WilsonMeasurable
