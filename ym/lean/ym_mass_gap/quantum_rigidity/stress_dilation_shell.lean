module

public import ym_mass_gap.quantum_rigidity.stress_dilation_bounds

/-! Spectral tests for stress-dilation.md. A point mass at zero
gives F=1. The residual still contracts for every dilation measure
of total mass less than one, whereas no positive drop ever occurs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter
namespace YMMassGap.DilationShell
open DilationBounds

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem null_profile (t : ℝ) :
    (∫ m : ℝ, exp (-t*m) ∂Measure.dirac 0) = 1 := by simp

theorem null_iterate [IsFiniteMeasure μ] (c : X → ℝ) (n : ℕ) (t : ℝ) :
    iterate μ c (fun _ => 1) n t = μ.real Set.univ ^ n := by
  induction n generalizing t with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate]
    simp_rw [ih]
    rw [integral_const, smul_eq_mul, pow_succ, mul_comm]

theorem null_no_drop [IsFiniteMeasure μ] (c : X → ℝ) (small : μ.real Set.univ < 1)
    {γ : ℝ} (hg : 0 < γ) :
    let Q := fun t => 1 - iterate μ c (fun _ => 1) 1 t
    ¬ ∃ᶠ n : ℕ in atTop, exp γ * Q (n+1) ≤ Q n := by
  intro Q
  apply not_frequently.mpr
  filter_upwards with n
  simp only [Q, null_iterate, pow_one, not_le]
  exact lt_mul_of_one_lt_left (sub_pos.mpr small) (one_lt_exp_iff.mpr hg)

theorem spectral_drop (E m : X → ℝ) {γ : ℝ} (floor : ∀ᵐ q ∂μ, γ ≤ m q)
    (cone : ∀ᵐ q ∂μ, m q ≤ E q) (t : ℝ)
    (now : Integrable (fun q => exp (-t*E q)) μ)
    (later : Integrable (fun q => exp (-(t+1)*E q)) μ) :
    exp γ * (∫ q, exp (-(t+1)*E q) ∂μ) ≤ ∫ q, exp (-t*E q) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (later.const_mul _) now
  filter_upwards [floor,cone] with q a b
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem drops (E m : X → ℝ) {γ : ℝ} (floor : ∀ᵐ q ∂μ, γ ≤ m q)
    (cone : ∀ᵐ q ∂μ, m q ≤ E q) (D : ℕ → ℝ)
    (finite : ∀ n : ℕ, Integrable (fun q => exp (-((n:ℝ)+2)*E q)) μ)
    (reads : ∀ n : ℕ, D n = ∫ q, exp (-((n:ℝ)+2)*E q) ∂μ) :
    ∃ᶠ n in atTop, exp γ * D (n+1) ≤ D n := by
  apply Eventually.frequently
  filter_upwards with n
  rw [reads,reads,Nat.cast_add,Nat.cast_one,add_right_comm (n:ℝ) 1 2]
  apply spectral_drop μ E m floor cone _ (finite n)
  simpa only [Nat.cast_add,Nat.cast_one,add_right_comm (n:ℝ) 1 2] using finite (n+1)

end YMMassGap.DilationShell
