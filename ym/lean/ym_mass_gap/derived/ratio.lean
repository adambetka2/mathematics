module

public import ym_mass_gap.derived.real_time_model
import ym_mass_gap.bending.boxes

/-! A test written only in terms of the vacuum and real-time translations.
For a generic vector its limiting ratio determines the sharp mass. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open YMMassGap.ContinuumTarget YMMassGap.Vacuum
open YMMassGap.QuantumRigidity.ReciprocalRigidity

namespace YMMassGap.ContinuumBridge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The same Cauchy average is used at every integer dilation. -/
def signal (U : X → H ≃ₗᵢ[ℂ] H) (Ω x : H) (n : ℕ) : ℝ :=
  let y := x - inner ℂ Ω x • Ω
  (inner ℂ y (∫ r, U (AxisContinuum.time (n * r)) y ∂cauchyMeasure 0 1)).re

def ratio (U : X → H ≃ₗᵢ[ℂ] H) (Ω x : H) (n : ℕ) : ℝ :=
  signal U Ω x (n+1) / signal U Ω x n

theorem signal_eq (S : Sector H) {x : H} (hx : S.center x ≠ 0) (n : ℕ) :
    signal S.U S.Ω x n = (detector S hx).D n := by
  rw [correlation _ _ (Nat.cast_nonneg n),
    Translations.reconstruction (cauchyMeasure 0 1) cauchy_char S (Nat.cast_nonneg n)]
  rfl

theorem ratio_limit (S : Sector H) {x : H} (hx : S.center x ≠ 0) :
    Tendsto (ratio S.U S.Ω x) atTop (𝓝 (Real.exp (-(detector S hx).edge))) := by
  change Tendsto (fun n => ratio S.U S.Ω x n) _ _
  simpa only [ratio, signal_eq S hx, zero_add, mul_one, neg_mul, one_mul] using
    Bending.Boxes.time_ratio one_pos (detector S hx) 0

/-- A nonzero centered detector has a finite individual budget exactly
when its consecutive ratios fail to converge to one. -/
theorem budget_iff_ratio (S : Sector H) (x : H) :
    IndividualBudget S x ↔
      (S.center x ≠ 0 → ¬ Tendsto (ratio S.U S.Ω x) atTop (𝓝 1)) := by
  constructor
  · intro test hx lim
    obtain ⟨T, I, hT, hi⟩ := test hx
    have pos := (reciprocal_gap_iff_sparse (excited S hx) (T := T) hT).mpr ⟨I, hi⟩
    exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr pos)).ne
      (tendsto_nhds_unique (ratio_limit S hx) lim)
  · intro test hx
    have pos : 0 < (detector S hx).edge := by
      refine (detector S hx).nonneg.lt_of_ne fun hz => test hx ?_
      simpa only [← hz, neg_zero, Real.exp_zero] using ratio_limit S hx
    obtain ⟨I,hI⟩ := (reciprocal_gap_iff_sparse (excited S hx) (T := 1) one_pos).mp pos
    exact ⟨1, I, one_pos, hI⟩

variable {g : Gauge} {R : Reference g}

/-- A residual family sees the sharp edge even in continuous spectrum. -/
theorem generic_mass (Q : Theory R) :
    ∀ᶠ x in residual Q.H, Q.sector.center x ≠ 0 ∧ ∀ m > 0,
      Final.AtMass Q m ↔
        Tendsto (ratio Q.sector.U Q.sector.Ω x) atTop (𝓝 (Real.exp (-m))) := by
  filter_upwards [generic_detector Q] with x h
  obtain ⟨hx, hgap⟩ := h
  refine ⟨hx, fun m hm => ?_⟩
  have eq : Final.AtMass Q m ↔ (detector Q.sector hx).edge = m := by
    rw [Final.sharp_iff]
    constructor
    · rintro ⟨_,hs⟩
      have le := (hgap m hm).mp (Q.sector.gap_iff_open.mpr (Final.at_supremum Q hm hs))
      exact le.antisymm' (hs.1 (Q.sector.gap_iff_open.mp
        ((hgap _ (hm.trans_le le)).mpr le_rfl)))
    · rintro rfl
      exact ⟨hm, IsGreatest.isLUB ⟨Q.sector.gap_iff_open.mp ((hgap _ hm).mpr le_rfl),
        fun _ h => (hgap _ h.1).mp (Q.sector.gap_iff_open.mpr h)⟩⟩
  rw [eq]
  exact ⟨fun h => h ▸ ratio_limit Q.sector hx, fun h =>
    neg_injective (Real.exp_injective (tendsto_nhds_unique (ratio_limit Q.sector hx) h))⟩

/-- No rates, spectral measures, Euclidean operators or probe schedules
occur in this version of the infrared test. -/
theorem problem_iff_ratio (tables : (g : Gauge) → Reference g) :
    Final.Problem tables ↔ ∀ g : Gauge, ∃ M : RealTimeModel (tables g),
      ¬ IsMeagre {x : M.H | x - inner ℂ M.Ω x • M.Ω ≠ 0 ∧
        ¬ Tendsto (ratio M.D.U M.Ω x) atTop (𝓝 1)} := by
  rw [problem_iff_real_time]
  refine forall_congr' fun _ => exists_congr fun M => ?_
  apply not_congr
  change (∀ᶠ x in residual M.H, ¬ IndividualBudget M.toTheory.sector x) ↔
    ∀ᶠ x in residual M.H, ¬ (M.toTheory.sector.center x ≠ 0 ∧
      ¬ Tendsto (ratio M.D.U M.Ω x) atTop (𝓝 1))
  apply eventually_congr
  filter_upwards [generic_detector M.toTheory] with x hx
  have hn := hx.choose
  exact not_congr ((budget_iff_ratio M.toTheory.sector x).trans
    ⟨fun h => ⟨hn,h hn⟩, fun h _ => h.2⟩)

end YMMassGap.ContinuumBridge
