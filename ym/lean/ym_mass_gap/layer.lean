module

public import ym_mass_gap.layer.current
public import ym_mass_gap.layer.orbit

/-! The two-sided Wilson bond integral at the flat background. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset MeasureTheory
namespace YMMassGap.Layer

/-- For a unit transverse profile the conditional helicity cost divided
by b is the alignment minus one current variance divided by b. -/
theorem stiffness {b m Q : ℝ} (hb : 1 ≤ b) (hm : 1-8/b ≤ m)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (J : X → ℝ) (hj : Integrable (fun x => J x ^ 2) μ)
    (hp : Integrable (fun x => exp (J x/8)) μ)
    (hn : Integrable (fun x => exp (-(J x/8))) μ)
    (plus : (∫ x, exp (J x/8) ∂μ) ≤ exp (2*log b+1))
    (minus : (∫ x, exp (-(J x/8)) ∂μ) ≤ exp (2*log b+1))
    (eq : Q = b*m - ∫ x, J x^2 ∂μ) :
    b - 8 - 64*(4*(2*log b+2)^2+16) ≤ Q := by
  have cmp : 2*exp (2*log b+1) ≤ exp (2*log b+2) := by
    rw [show 2*log b+2 = (2*log b+1)+1 by ring,exp_add (2*log b+1) 1]
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (2*log b+1)).le]
  have h := variance (D := 2*log b+2) J hj hp hn (by linarith)
  have k := mul_le_mul_of_nonneg_left hm (show 0 ≤ b by linarith)
  rw [mul_sub,mul_one,mul_div_cancel₀ _ (show b ≠ 0 by linarith)] at k
  linarith

/-- The diagonal normalization subtracts the entire quadratic term.
The fourth-order log coefficient is a squared difference of color Grams. -/
theorem quartic {E : Type*} [Fintype E] (G H : E → E → ℝ) :
    ((∑ i, ∑ j, G i j * H i j)/6 -
      ((∑ i, ∑ j, G i j ^ 2)/6 + (∑ i, ∑ j, H i j ^ 2)/6)/2) =
    -(∑ i, ∑ j, (G i j - H i j)^2)/12 := by
  have eq (i j : E) : (G i j - H i j)^2 =
      G i j^2 + H i j^2 - 2*(G i j * H i j) := by ring
  simp_rw [eq,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

/-- The mixed Gram contraction also has a nine-entry representation,
irrespective of the volume. -/
theorem contraction {E C : Type*} [Fintype E] [Fintype C] (a b : E → C → ℝ) :
    (∑ i, ∑ j, (∑ u, a i u * a j u)*(∑ v, b i v * b j v)) =
      ∑ u, ∑ v, (∑ i, a i u * b i v)^2 := by
  simp_rw [sq,sum_mul_sum]
  calc
    _ = ∑ u, ∑ i, ∑ j, ∑ v, (a i u * a j u)*(b i v * b j v) := by
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro u _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro j _
      ring

end YMMassGap.Layer
