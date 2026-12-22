module

public import Gromov.Quantum.Faces
public import Gromov.Quantum.Prolongation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Gromov.Quantum
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Module LinearMap Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_unitary (U : unitary (Mat ι)) (X : Mat ι) :
    (U.val * X * star U.val).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

theorem state_unitary (U : unitary (Mat ι)) {ρ : Mat ι} (h : State ρ) :
    State (U.val * ρ * star U.val) :=
  ⟨star_right_conjugate_nonneg h.1 _, (trace_unitary U ρ).trans h.2⟩

def conjugate (U : unitary (Mat ι)) : Variation ι →ₗ[ℝ] Variation ι := by
  let L := (LinearMap.mulRight ℝ (star U.val)).comp
    ((LinearMap.mulLeft ℝ U.val).comp (matrix ι))
  have hs : ∀ x, L x ∈ Herm ι := by
    intro x
    change star (U.val * matrix ι x * star U.val) = _
    rw [star_mul, star_mul, star_star, (hermitian x).star_eq, ← mul_assoc]
    rfl
  refine LinearMap.codRestrict _ (L.codRestrict (Herm ι) hs) ?_
  intro x
  change (U.val * matrix ι x * star U.val).trace.re = 0
  rw [trace_unitary, traceless, Complex.zero_re]

theorem matrix_conjugate (U : unitary (Mat ι)) (x : Variation ι) :
    matrix ι (conjugate U x) = U.val * matrix ι x * star U.val := rfl

theorem pulse (U : unitary (Mat ι)) (ρ : Mat ι) (x : Variation ι) :
    U.val * (ρ + matrix ι x) * star U.val =
      U.val * ρ * star U.val + matrix ι (conjugate U x) := by
  rw [matrix_conjugate, mul_add, add_mul]

theorem heisenberg (U : unitary (Mat ι)) (H : Mat ι) (x : Variation ι) :
    readout H (conjugate U x) = readout (star U.val * H * U.val) x := by
  change (H * matrix ι (conjugate U x)).trace.re =
    (star U.val * H * U.val * matrix ι x).trace.re
  rw [matrix_conjugate, ← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc]

end Gromov.Quantum
