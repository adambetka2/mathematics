import ym_mass_gap.quantum_rigidity.detector_pins

/-! The randomized component readout of shift-bits.md §§2–3.
The same normalization must be used at every height on one box.
The probability model is the disintegration into independent halves.
Translation of the unconditioned mixed pair is a separate Wilson input. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped RealInnerProductSpace
namespace YMMassGap.DetectorCoupling.Bit

/-- Probability of the positive sign, given conditional mean s. -/
def plus (s : ℝ) := (1+s)/2

theorem coin {s : ℝ} (h : |s| ≤ 1) :
    plus s ∈ Set.Icc (0:ℝ) 1 ∧ plus s + plus (-s) = 1 ∧ plus s - plus (-s) = s := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  unfold plus
  exact ⟨⟨by linarith, by linarith⟩,by ring,by ring⟩

/-- Chi-square against the fair marginal, conditional on the public data. -/
def chi (s : ℝ) := ((2*plus s-1)^2+(2*plus (-s)-1)^2)/2

theorem chi_eq (s : ℝ) : chi s = s^2 := by unfold chi plus; ring

/-- Given two independent draws with mean s, their correlation is s². -/
theorem replica (s : ℝ) :
    plus s * plus s + plus (-s) * plus (-s) -
      plus s * plus (-s) - plus (-s) * plus s = chi s := by
  rw [chi_eq]
  unfold plus
  ring

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]

theorem marginal (μ : Measure Y) [IsProbabilityMeasure μ] {s : Y → ℝ}
    (hi : Integrable s μ) (zero : (∫ y, s y ∂μ) = 0) :
    (∫ y, plus (s y) ∂μ) = 1/2 := by
  unfold plus
  rw [integral_div, integral_add (integrable_const _) hi, zero]
  simp

/-- The probability of a positive sign at fixed pins after integrating
the private randomness and the open half. -/
theorem component (ν : Measure X) [IsProbabilityMeasure ν] {A : X → ℝ}
    (hi : Integrable A ν) (M : ℝ) :
    (∫ x, plus (A x/M) ∂ν) = plus ((∫ x, A x ∂ν)/M) := by
  unfold plus
  rw [integral_div, integral_add (integrable_const _) (hi.div_const M), integral_div]
  simp

def score (M : ℝ) (z : ℂ) := (chi (z.re/M) + chi (z.im/M))/2

theorem score_eq (M : ℝ) (z : ℂ) : score M z = ‖z‖^2 / (2*M^2) := by
  rw [score, chi_eq, chi_eq, div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable (μ : Measure Y) (ν : Y → Measure X) [∀ y, IsFiniteMeasure (ν y)]

def information (M : ℝ) (A : Y → X → ℂ) :=
  ∫ y, score M (predict ν A y) ∂μ

theorem information_eq (M : ℝ) (A : Y → X → ℂ) :
    information μ ν M A = reflected μ ν 1 A A / (2*M^2) := by
  unfold information
  simp_rw [score_eq, reflected_diag, Pi.one_apply, one_mul]
  rw [integral_div]

/-- At each index the shift of the mixed pair supplies the same
central reading as the diagonal at the intermediate height. -/
theorem moving {M w : ℝ} (hm : 0 < M) (hw : 0 < w) (A : ℕ → Y → X → ℂ)
    (u : ℕ → ℝ) (m : ℕ)
    (diag : ∀ j ≤ m+1, reflected μ ν 1 (A j) (A j) = u j)
    (cross : ∀ j < m, reflected μ ν 1 (A j) (A (j+2)) = u (j+1))
    (hi : ∀ j < m, FinitePairs μ 1 (predict ν (A j)) (predict ν (A (j+2))))
    (win : w * information μ ν M (A (m+1)) ≤ information μ ν M (A m)) :
    (∀ j < m, 0 ≤ u j - 2*w*u (j+1) + w^2*u (j+2)) ∧ w*u (m+1) ≤ u m := by
  constructor
  · intro j hj
    have cap : ∀ᵐ y ∂μ, (1 : Y → ℝ) y ∈ Set.Icc (0:ℝ) 1 :=
      Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩
    have b := (reflected_order μ ν cap (hi j hj) (hi j hj) w⁻¹).1
    rw [diag _ (by omega), cross j hj, diag _ (by omega)] at b
    field_simp at b
    linarith only [b]
  · rw [information_eq, information_eq, diag _ le_rfl, diag _ (by omega),
      ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at win
    exact win

end YMMassGap.DetectorCoupling.Bit
