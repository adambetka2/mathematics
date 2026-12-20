module

public import gromov.quantum.plaquettes
public import gromov.quantum.currents
public import Mathlib.Probability.Moments.Variance

/-!
# Local current and transfer correction for sparse spatial plaquette sums

quantum/notes/plaquettes.md §3a. The pressure comparison is used only
through one exponential moment per face. The spatial and time estimates
apply at the very same coupling. The loss is used once only.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace
namespace Gromov.Quantum.PlaquetteResponse

variable {β D : ℝ}

theorem single {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → ℝ} (hf : MemLp F 2 μ) (pos : ∀ᵐ x ∂μ, 0 ≤ F x) (hb : 2 ≤ β)
    (hi : Integrable (fun x => Real.exp (β * F x / 2)) μ)
    (h : (∫ x, Real.exp (β * F x / 2) ∂μ) ≤ D) :
    β^2 * variance F μ ≤ 8*D := by
  have v : variance F μ ≤ ∫ x, F x^2 ∂μ := variance_le_expectation_sq hf.aestronglyMeasurable
  apply (mul_le_mul_of_nonneg_left v (sq_nonneg β)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8))
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (hf.integrable_sq.const_mul _) (hi.const_mul _)
  filter_upwards [pos] with x hx
  have z : 0 ≤ β*F x/2 := div_nonneg (mul_nonneg (by linarith) hx) (by norm_num)
  linarith only [Real.quadratic_le_exp_of_nonneg z,z]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {s : ℕ}

/-- Only the individual norms of the s contributing faces are needed.
No assumption on their relative positions or mutual correlations. -/
theorem spatial (v : Fin s → H) (c : Fin s → ℝ)
    (bound : ∀ i, β^2*‖v i‖^2 ≤ 8*D) :
    β^2 * ‖∑ i, c i • v i‖^2 ≤ 8*D*s*∑ i, c i^2 := by
  have h := Plaquettes.orientations (fun i => (β*c i) • v i) (fun i => c i^2) (48*D)
    (by
      intro i
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
      linarith only [mul_le_mul_of_nonneg_right (bound i) (sq_nonneg (c i))])
  simp_rw [mul_smul, ← smul_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith only [h]

/-- At β ≥ 2 the price constants reduce to 8β and 787β. -/
theorem fraction {Q A S V : ℝ} (hb : 2 ≤ β) (ha : 0 < A) (hq : 0 ≤ Q)
    (hd : 0 < D) (hs : 0 < s) (spatial : β^2*V ≤ 8*D*s*S)
    (grad : 2*S ≤ (6*β+4)*Q) (bochner : A ≤ 192*S+(2+18*β)*Q) :
    (1/(25184*D*s))*V ≤ Q^2/A := by
  have r : 0 ≤ Q^2/A := div_nonneg (sq_nonneg _) ha.le
  have b := Plaquettes.lower (by linarith : 1 ≤ β) r hq grad bochner
    (by rw [mul_div_cancel₀ _ ha.ne'])
  rw [div_le_iff₀ (mul_pos (by linarith : 0 < 6*β+4) (by linarith : 0 < 594*β+386))] at b
  have u := mul_le_mul (by linarith : 6*β+4 ≤ 8*β)
    (by linarith : 594*β+386 ≤ 787*β) (by linarith) (by linarith)
  have a : S ≤ 3148*β^2*(Q^2/A) := by
    linarith only [b, mul_le_mul_of_nonneg_left u r]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < β^2 by have : 0 < β := by linarith
                                                     positivity)
  have d : 0 < 25184*D*s := by positivity
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ d]
  linarith only [spatial, mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 8*D*s)]

/-- Both improvements, with the same explicit gain for all positive
strides. The price bound for the scaled current is part of the conclusion. -/
theorem response {U : H →L[ℝ] H} {Ω : H} (B : Transfer.Block U Ω)
    (f j : H) {Q A S : ℝ} (hb : 2 ≤ β) (ha : 0 < A) (hq : 0 ≤ Q)
    (hd : 0 < D) (hs : 0 < s) (spatial : β^2*‖f‖^2 ≤ 8*D*s*S)
    (grad : 2*S ≤ (6*β+4)*Q) (bochner : A ≤ 192*S+(2+18*β)*Q)
    (pair : ⟪f,j⟫ = Q) (hj : ‖j‖^2 ≤ A) (cur : Transfer.Current U j A) :
    let η := 1/(25184*D*s)
    ‖f - (Q/A) • j‖^2 ≤ (1-η)*‖f‖^2 ∧ (Q/A)^2*A ≤ ‖f‖^2 ∧
    ∀ b : ℕ, 1 ≤ b → ‖f - (f - U^[b] f)‖^2 ≤ (1-η)*‖f‖^2 := by
  have gain := fraction hb ha hq hd hs spatial grad bochner
  obtain ⟨cor,eq,le⟩ := Plaquettes.current f j ha hj pair
  have loss := cur f
  rw [real_inner_comm, pair] at loss
  exact ⟨by linarith only [cor,gain], eq.le.trans le,
    fun _ h => Plaquettes.transfer_gain B ha gain loss h⟩

end Gromov.Quantum.PlaquetteResponse
