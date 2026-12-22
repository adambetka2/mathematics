module

public import MassGap.QuantumRigidity.GTGWeightedPrice

@[expose] public section
noncomputable section
set_option autoImplicit false
open YMMassGap.QuantumRigidity.GTGWilson
namespace YMMassGap.QuantumRigidity.CommutatorFloor

variable {L T : ℕ} [NeZero L] [NeZero T]

def commutator (x : Site4 L T) (μ ν ρ σ : Fin 4) (U : Config4 L T) : ℝ :=
  C (plaquetteHol4 U x μ ν) (plaquetteHol4 U x ρ σ)

theorem expect_const (b c : ℝ) :
    wilsonExpect4 L T b (fun _ => c) = c := by
  unfold wilsonExpect4
  rw [MeasureTheory.integral_const_mul, mul_left_comm]
  exact (congrArg (c * ·) (inv_mul_cancel₀ (wilsonPartition4_pos L T b).ne')).trans (mul_one c)

theorem floor (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (x : Site4 L T)
    {μ ν ρ σ : Fin 4} (h₁ : μ ≠ ν) (h₂ : ρ ≠ σ) (h₃ : μ ≠ ρ) (h₄ : μ ≠ σ) :
    1/(32*(1+9*b)^2) ≤ wilsonExpect4 L T b (commutator x μ ν ρ σ) := by
  have h := GTGWeightedPrice.wilson_tensor (ι := Unit) hL hT hb (fun _ => x) (fun _ => μ)
    (fun _ => ν) (fun _ => ρ) (fun _ => σ) (fun _ => h₁) (fun _ => h₂) (fun _ => h₃) (fun _ => h₄)
    (fun _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => continuous_const)
    (fun _ _ => continuous_const) (fun _ _ => continuous_const)
    (fun _ _ _ => hasDerivAt_const _ _) (fun _ _ _ => hasDerivAt_const _ _)
    (by simp [GTGWeightedPrice.squareMean, expect_const])
  have hs : GTGWeightedPrice.slopeMean (L := L) (T := T) b (fun _ _ => 0) = 0 := by
    unfold GTGWeightedPrice.slopeMean GTGWeightedPrice.grad
    simpa using expect_const (L := L) (T := T) b 0
  simp only [GTGWeightedPrice.squareMean, GTGWeightedPrice.priceMean, hs, one_pow, mul_one,
    expect_const, GTGWeightedPrice.scale, Finset.univ_unique, Finset.sum_singleton, add_zero] at h
  rw [div_le_iff₀ (by positivity)]
  unfold commutator
  linarith only [h]

theorem positive (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (x : Site4 L T)
    {μ ν ρ σ : Fin 4} (h₁ : μ ≠ ν) (h₂ : ρ ≠ σ) (h₃ : μ ≠ ρ) (h₄ : μ ≠ σ) :
    0 < wilsonExpect4 L T b (commutator x μ ν ρ σ) :=
  (by positivity : (0:ℝ) < 1/(32*(1+9*b)^2)).trans_le (floor hL hT hb x h₁ h₂ h₃ h₄)

end YMMassGap.QuantumRigidity.CommutatorFloor
