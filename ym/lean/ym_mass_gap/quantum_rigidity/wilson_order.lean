module

public import ym_mass_gap.quantum_rigidity.wilson_detector

/-!
# Weighted residuals on the finite Wilson tape, detector-coupling.md

The weight can vary between boxes. The two marks need only be local
to the same half. In particular there is no rounding assumption and
no replacement of the mixed pair by the next diagonal.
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
namespace YMMassGap.WilsonOrder

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {t : ℕ} [NeZero t]

def pair (W : C(Pins G t,ℝ)) (F H : Observable G t) :=
  mean ν A (fun U => W (pins U) * F U * H (back 0 U))

def term (W : C(Pins G t,ℝ)) (F H : Observable G t) (p : Pins G t) :=
  density ν A p * (W p * predict ν A F p * predict ν A H p)

theorem term_int (W : C(Pins G t,ℝ)) (F H : Observable G t) :
    Integrable (term ν A W F H) ((slices ν t).prod (slices ν t)) :=
  ci ((density_cont ν A t).mul ((W.continuous.mul (pred_cont ν A F)).mul (pred_cont ν A H)))

def cost (W : C(Pins G t,ℝ)) (F H : Observable G t) (r : ℝ) (p : Pins G t) :=
  density ν A p * W p * (predict ν A H p - r*predict ν A F p)^2

theorem cost_int (W : C(Pins G t,ℝ)) (F H : Observable G t) (r : ℝ) :
    Integrable (cost ν A W F H r) ((slices ν t).prod (slices ν t)) :=
  ci (((density_cont ν A t).mul W.continuous).mul
    (((pred_cont ν A H).sub (continuous_const.mul (pred_cont ν A F))).pow 2))

theorem expand (W : C(Pins G t,ℝ)) {F H : Observable G t} (f : Local t F) (h : Local t H)
    (r : ℝ) :
    pair ν A W H H - 2*r*pair ν A W F H + r^2*pair ν A W F F =
      ∫ p, cost ν A W F H r p ∂(slices ν t).prod (slices ν t) := by
  let μ := (slices ν t).prod (slices ν t)
  unfold pair
  rw [disintegrate ν A W h h,disintegrate ν A W f h,disintegrate ν A W f f]
  change (∫ p, term ν A W H H p ∂μ) - 2*r*(∫ p, term ν A W F H p ∂μ) +
    r^2*(∫ p, term ν A W F F p ∂μ) = _
  have i : Integrable (fun p => term ν A W H H p - 2*r*term ν A W F H p) μ :=
    (term_int ν A W H H).sub ((term_int ν A W F H).const_mul _)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (term_int ν A W H H) ((term_int ν A W F H).const_mul _),
    ← integral_add i ((term_int ν A W F F).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [term,cost]
  ring

theorem component (W : C(Pins G t,ℝ)) (cap : ∀ p, W p ∈ Set.Icc (0:ℝ) 1)
    {F H : Observable G t} (f : Local t F) (h : Local t H) (r : ℝ) :
    0 ≤ pair ν A W H H - 2*r*pair ν A W F H + r^2*pair ν A W F F ∧
    pair ν A W H H - 2*r*pair ν A W F H + r^2*pair ν A W F F ≤
      pair ν A 1 H H - 2*r*pair ν A 1 F H + r^2*pair ν A 1 F F := by
  rw [expand ν A W f h,expand ν A 1 f h]
  have dp (p : Pins G t) : 0 ≤ density ν A p :=
    div_nonneg (sq_nonneg _) (normalizer ν A t).le
  constructor
  · exact integral_nonneg fun p => mul_nonneg (mul_nonneg (dp p) (cap p).1) (sq_nonneg _)
  · apply integral_mono (cost_int ν A W F H r) (cost_int ν A 1 F H r)
    intro p
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cap p).2 (dp p)) (sq_nonneg _)

def mixed (W : C(Pins G t,ℝ)) (F H : MarkPair G t) :=
  pair ν A W (F true) (H true) + pair ν A W (F false) (H false)

theorem diagonal (F : MarkPair G t) : mixed ν A 1 F F = WilsonDetector.reading ν A F := by
  simp only [mixed,pair,one_apply,one_mul,WilsonDetector.reading,WilsonDetector.diag]

theorem order (W : C(Pins G t,ℝ)) (cap : ∀ p, W p ∈ Set.Icc (0:ℝ) 1)
    {F H : MarkPair G t} (f : ∀ b, Local t (F b)) (h : ∀ b, Local t (H b)) (r : ℝ) :
    0 ≤ mixed ν A W H H - 2*r*mixed ν A W F H + r^2*mixed ν A W F F ∧
    mixed ν A W H H - 2*r*mixed ν A W F H + r^2*mixed ν A W F F ≤
      WilsonDetector.reading ν A H - 2*r*mixed ν A 1 F H + r^2*WilsonDetector.reading ν A F := by
  rw [← diagonal,← diagonal]
  unfold mixed
  obtain ⟨a,b⟩ := component ν A W cap (f true) (h true) r
  obtain ⟨c,d⟩ := component ν A W cap (f false) (h false) r
  constructor <;> linarith only [a,b,c,d]

end YMMassGap.WilsonOrder
