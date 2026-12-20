import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Algebra of the collective four-dimensional Wilson estimate.
All geometric, moment and cutoff estimates are explicit hypotheses. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace YMMassGap.Shift.Collective

/-- Retain the squared mean in both variance estimates. -/
theorem center {M a l A B J m Y : ℝ} (pos : 0 ≤ A*B + (a-l)*J)
    (test : (a+l)*A*B*M - 2*m*(A*B+(a-l)*J)*M ≤
      a*l*A*B-(A*B+(a-l)*J)*m^2-(a-l)*Y) :
    (a-l)*(Y-J*M^2) ≤ (l-M)*(a-M)*A*B := by
  linarith only [test, mul_nonneg pos (sq_nonneg (M-m))]

/-- Subtract the actual square of the staple mean, even for negative means. -/
theorem staple {z : ℝ} (hz : z ≤ 0.159) :
    0.297-z^2 ≤ (0.185-z)*(5.3*(3-1.62*0.51)-1+0.185) := by
  linarith only [hz, sq_nonneg (z-0.159)]

theorem assemble {x Q : ℝ} (hx : 0 ≤ x)
    (signed : 3*x - 6*0.51*(2*0.191+0.192+
      3*0.0148*(2*0.51)^2*(5+20*0.185))*x ≤ Q) :
    0.013*x ≤ Q := by linarith

/-- The witness Z is the divergence of a cut-off Poisson gradient. -/
theorem event {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G Z : E) {M D loss : ℝ} (cost : 0 ≤ M)
    (pair : ⟪F,Z⟫_ℝ = ‖F‖^2) (outer : ⟪G,Z⟫_ℝ = 0)
    (energy : ‖Z‖^2 ≤ (1+M)*‖F‖^2)
    (orbit : D = 2*‖F‖^2) (projection : ‖F-G‖^2 ≤ loss) :
    D ≤ 2*(1+M)*loss := by
  have p := sq_nonneg ‖(1+M) • (F-G)-Z‖
  rw [norm_sub_sq_real,real_inner_smul_left,inner_sub_left,pair,outer,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at p
  have hp : 0 < 1+M := by linarith
  apply le_of_mul_le_mul_left _ hp
  linarith only [p,energy,congrArg (fun x : ℝ => (1+M)*x) orbit,
    mul_le_mul_of_nonneg_left projection (sq_nonneg (1+M))]

end YMMassGap.Shift.Collective

#print axioms YMMassGap.Shift.Collective.center
#print axioms YMMassGap.Shift.Collective.staple
#print axioms YMMassGap.Shift.Collective.assemble
#print axioms YMMassGap.Shift.Collective.event
