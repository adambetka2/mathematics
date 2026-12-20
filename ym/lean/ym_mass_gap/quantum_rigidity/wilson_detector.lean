module

public import ym_mass_gap.quantum_rigidity.wilson_pins

/-!
# The two components of a Wilson detector, shift-bits.md §§2–3

Locality and equal placement increments are needed only on the finite
window under consideration. The real and imaginary parts are treated
as two real marks, with the same pin law and the same coin scale.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep
open YMMassGap.Shift YMMassGap.Shift.Cycle YMMassGap.WilsonPins
namespace YMMassGap.WilsonDetector

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {t : ℕ} [NeZero t]

theorem pred_cont (F : Observable G t) : Continuous (predict ν A F) :=
  (marked ν A t F).continuous.div (marked ν A t 1).continuous (fun p => (K_pos ν A p).ne')

theorem density_cont (t : ℕ) [NeZero t] :
    Continuous (fun p : Pins G t => density ν A p) :=
  ((marked ν A t 1).continuous.pow 2).div_const _

theorem square (F : Observable G t) (f : Local t F) :
    mean ν A (fun U => F U * F (back 0 U)) =
      pinAverage ν A (fun p => predict ν A F p ^ 2) := by
  simp only [sq,pair_formula ν A f f]

def diag (F : Observable G t) := mean ν A (fun U => F U * F (back 0 U))

theorem residual {F H J : Observable G t} (f : Local t F) (h : Local t H)
    (j : Local t J) (d : ℕ) (s : ∀ U, H U = F (advance d U))
    (r : ∀ U, J U = H (advance d U)) (w : ℝ) :
    diag ν A F - 2*w*diag ν A H + w^2*diag ν A J =
      pinAverage ν A (fun p => (predict ν A F p - w*predict ν A J p)^2) := by
  let μ := (slices ν t).prod (slices ν t)
  let a := fun p => density ν A p * predict ν A F p ^ 2
  let b := fun p => density ν A p * (predict ν A J p * predict ν A F p)
  let c := fun p => density ν A p * predict ν A J p ^ 2
  have ha : Integrable a μ := ci ((density_cont ν A t).mul ((pred_cont ν A F).pow 2))
  have hb : Integrable b μ := ci ((density_cont ν A t).mul
    ((pred_cont ν A J).mul (pred_cont ν A F)))
  have hc : Integrable c μ := ci ((density_cont ν A t).mul ((pred_cont ν A J).pow 2))
  unfold diag
  rw [square ν A F f,square ν A H h,square ν A J j,← midpoint ν A f h j d s r]
  change (∫ p, a p ∂μ) - 2*w*(∫ p, b p ∂μ) + w^2*(∫ p, c p ∂μ) = _
  have hx : Integrable (fun p => a p - 2*w*b p) μ := ha.sub (hb.const_mul _)
  rw [← integral_const_mul,← integral_const_mul,← integral_sub ha (hb.const_mul _),
    ← integral_add hx (hc.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [a,b,c]
  ring

abbrev MarkPair (G : Type) [TopologicalSpace G] (t : ℕ) := Bool → Observable G t

def reading (F : MarkPair G t) := diag ν A (F true) + diag ν A (F false)

def prediction (F : MarkPair G t) (p : Pins G t) : ℂ :=
  ⟨predict ν A (F true) p,predict ν A (F false) p⟩

theorem norm_reading (F : MarkPair G t) (f : ∀ b, Local t (F b)) :
    reading ν A F = pinAverage ν A (fun p => ‖prediction ν A F p‖^2) := by
  unfold reading diag
  rw [square ν A _ (f true),square ν A _ (f false)]
  unfold pinAverage
  have h (b : Bool) : Integrable (fun p => density ν A p * predict ν A (F b) p ^ 2)
      ((slices ν t).prod (slices ν t)) :=
    ci ((density_cont ν A t).mul ((pred_cont ν A (F b)).pow 2))
  rw [← integral_add (h true) (h false)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [prediction,Complex.sq_norm,Complex.normSq_apply,← sq,mul_add]

def information (M : ℝ) (F : MarkPair G t) :=
  pinAverage ν A (fun p => ((predict ν A (F true) p/M)^2 +
    (predict ν A (F false) p/M)^2)/2)

theorem scale (M : ℝ) (F : MarkPair G t) (f : ∀ b, Local t (F b)) :
    information ν A M F = reading ν A F / (2*M^2) := by
  rw [norm_reading ν A F f]
  unfold information pinAverage
  rw [← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [prediction,Complex.sq_norm,Complex.normSq_apply,div_eq_mul_inv,mul_inv_rev]
  ring

theorem finite_squares (F : ℕ → MarkPair G t) (m d : ℕ)
    (loc : ∀ i ≤ m+1, ∀ b, Local t (F i b))
    (step : ∀ i ≤ m, ∀ b U, F (i+1) b U = F i b (advance d U))
    (w : ℝ) (i : ℕ) (hi : i < m) :
    0 ≤ reading ν A (F i) - 2*w*reading ν A (F (i+1)) + w^2*reading ν A (F (i+2)) := by
  have a (b : Bool) : 0 ≤ diag ν A (F i b) - 2*w*diag ν A (F (i+1) b) +
      w^2*diag ν A (F (i+2) b) := by
    rw [residual ν A (loc i (by omega) b) (loc (i+1) (by omega) b)
      (loc (i+2) (by omega) b) d (step i (by omega) b) (step (i+1) hi b)]
    apply integral_nonneg
    intro p
    exact mul_nonneg (div_nonneg (sq_nonneg _) (normalizer ν A t).le) (sq_nonneg _)
  unfold reading
  linarith only [a true,a false]

theorem backward (F : ℕ → MarkPair G t) (m d : ℕ)
    (loc : ∀ i ≤ m+1, ∀ b, Local t (F i b))
    (step : ∀ i ≤ m, ∀ b U, F (i+1) b U = F i b (advance d U))
    {w M : ℝ} (hw : 0 ≤ w) (hm : 0 < M)
    (drop : w * information ν A M (F (m+1)) ≤ information ν A M (F m)) :
    ∀ i ≤ m, w*reading ν A (F (i+1)) ≤ reading ν A (F i) := by
  rw [scale ν A M _ (loc _ le_rfl),scale ν A M _ (loc _ (by omega)),
    ← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)] at drop
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact drop
  | of_succ j hj ih =>
    linarith only [finite_squares ν A F m d loc step w j hj,
      mul_le_mul_of_nonneg_left ih hw]

end YMMassGap.WilsonDetector
