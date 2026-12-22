module

public import Gromov.Quantum.Recovery

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Gromov.Quantum
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Matrix LinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ P Q : Mat ι}

theorem zero_weight (hq : IsSelfAdjoint Q) (hi : Q * Q = Q)
    (hρ : 0 ≤ ρ) (h : (Q * ρ).trace.re = 0) : Q * ρ = 0 := by
  have ht : (Q * ρ).trace = 0 := by
    refine Complex.ext h (Complex.conj_eq_iff_im.mp ?_)
    change star (Q * ρ).trace = _
    rw [← trace_conjTranspose, ← star_eq_conjTranspose, star_mul, hq.star_eq,
      (IsSelfAdjoint.of_nonneg hρ).star_eq, Matrix.trace_mul_comm]
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ
  have hz : B * Q = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [← star_eq_conjTranspose, star_mul, hq.star_eq, ← mul_assoc, Matrix.trace_mul_cycle,
      ← mul_assoc, hi, mul_assoc]
    exact ht
  have hz' := congrArg star hz
  rw [star_mul, hq.star_eq, star_zero] at hz'
  rw [← mul_assoc, hz', zero_mul]

def leakage (P : Mat ι) : Variation ι →ₗ[ℝ] Mat ι :=
  (LinearMap.mulLeft ℝ (1 - P)).comp (matrix ι)

theorem supported {x : Variation ι} (hx : x ∈ (leakage P).ker) :
    P * matrix ι x = matrix ι x := by
  change (1 - P) * matrix ι x = 0 at hx
  rw [sub_mul, one_mul, sub_eq_zero] at hx
  exact hx.symm

theorem face_ball (hρ : State ρ) (hp : IsSelfAdjoint P) (hi : P * P = P) {r : ℝ}
    (hr : r • P ≤ ρ) {x : Variation ι} (hx : x ∈ (leakage P).ker) (hn : ‖x‖ ≤ r) :
    State (ρ + matrix ι x) := by
  have hl := supported hx
  have he := congrArg star hl
  rw [star_mul, hp.star_eq, (hermitian x).star_eq] at he
  have hm : -(algebraMap ℝ (Mat ι) r) ≤ matrix ι x :=
    (neg_le_neg (algebraMap_mono (Mat ι) (show ‖matrix ι x‖ ≤ r from hn))).trans
      (hermitian x).neg_algebraMap_norm_le_self
  have hs := star_left_conjugate_le_conjugate hm P
  rw [hp.star_eq, hl, he, mul_neg, neg_mul, Algebra.algebraMap_eq_smul_one,
    Matrix.mul_smul, mul_one, smul_mul_assoc, hi] at hs
  refine ⟨?_, by rw [trace_add, traceless, add_zero, hρ.2]⟩
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp ((neg_le_neg hr).trans hs)

variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]

theorem exposed_recovery (hρ : State ρ) (hp : IsSelfAdjoint P) (hi : P * P = P)
    (hs : P * ρ = ρ) {r : ℝ} (hr : 0 < r) (hb : r • P ≤ ρ)
    (A : Variation ι →ₗ[ℝ] Y) (E : Variation ι →ₗ[ℝ] Z)
    (witness : ker A ≤ ker (readout (1 - P))) :
    Determines ρ A E ↔ ker A ⊓ ker (leakage P) ≤ ker E := by
  apply relative_test
  · intro x hx ha
    have hz : (1 - P) * ρ = 0 := by rw [sub_mul, one_mul, hs, sub_self]
    have hq : (1 - P) * (1 - P) = 1 - P := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hi, sub_self, sub_zero]
    have hw := mem_ker.mp (witness (mem_ker.mpr ha))
    have ht := zero_weight ((IsSelfAdjoint.one _).sub hp) hq hx.1 (by
      rw [expectation, hz, hw, trace_zero, Complex.zero_re, add_zero])
    rw [mul_add, hz, zero_add] at ht
    exact ht
  · intro x hx
    obtain ⟨t, ht, hn⟩ := step hr x
    exact ⟨t, ht, face_ball hρ hp hi hb ((leakage P).ker.smul_mem t hx) hn⟩

end Gromov.Quantum
