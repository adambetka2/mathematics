import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a local stress commutator to a fourth moment

These are the algebraic steps in gtg-energy.md. Interpret the ring as
endomorphisms of the common invariant domain and the additive functional
as the real part of the vacuum expectation. The analytic input bounds,
including spacelike locality and inverse energy estimates, are explicit.
-/

set_option autoImplicit false
noncomputable section

namespace YMMassGap.Shift.GTGEnergy

variable {A : Type*} [Ring A]

def bracket (a b : A) := a*b - b*a
def energyComm (h b : A) := bracket b (bracket h b)

/-- Expansion without commuting the field with its time derivative. -/
theorem squareIdentity (h b : A) :
    energyComm h (b^2) =
      (energyComm h b * b^2 + b^2 * energyComm h b) +
      (energyComm h b * b^2 + b^2 * energyComm h b) -
      bracket b (bracket b (energyComm h b)) := by
  unfold energyComm bracket
  noncomm_ring

/-- Taking the real vacuum expectation of the square identity. -/
theorem vacuumIdentity (h b : A) (ω : A →+ ℝ)
    (adj : ω (b^2 * energyComm h b) = ω (energyComm h b * b^2)) :
    ω (energyComm h (b^2)) = 4 * ω (energyComm h b * b^2) -
      ω (bracket b (bracket b (energyComm h b))) := by
  rw [squareIdentity, map_sub, map_add, map_add, adj]
  ring

/-- X is the square root of the rescaled energy of b² on the vacuum.
The centered pairing costs c X. The other two inputs cost a and d. -/
theorem energyBound (h b : A) (ω : A →+ ℝ) (R X a c d : ℝ)
    (adj : ω (b^2 * energyComm h b) = ω (energyComm h b * b^2))
    (energy : 2*X^2 = R^13 * ω (energyComm h (b^2)))
    (vac : R^13 * (ω (energyComm h b) * ω (b^2)) ≤ a)
    (pair : R^13 * (ω (energyComm h b * b^2) - ω (energyComm h b) * ω (b^2)) ≤ c*X)
    (nested : -d ≤ R^13 * ω (bracket b (bracket b (energyComm h b)))) :
    X^2 ≤ 4*a + 4*c^2 + d := by
  rw [vacuumIdentity h b ω adj] at energy
  linarith only [energy, vac, pair, nested, sq_nonneg (X - 2*c)]

/-- Applying the local variance bound to b² and restoring its mean. -/
theorem fourthMoment (h b : A) (ω : A →+ ℝ) (R X a c d k v : ℝ)
    (adj : ω (b^2 * energyComm h b) = ω (energyComm h b * b^2))
    (energy : 2*X^2 = R^13 * ω (energyComm h (b^2)))
    (vac : R^13 * (ω (energyComm h b) * ω (b^2)) ≤ a)
    (pair : R^13 * (ω (energyComm h b * b^2) - ω (energyComm h b) * ω (b^2)) ≤ c*X)
    (nested : -d ≤ R^13 * ω (bracket b (bracket b (energyComm h b))))
    (hk : 0 ≤ k)
    (localVar : R^12 * (ω (b^4) - ω (b^2)^2) ≤ k*X^2)
    (mean : (R^6 * ω (b^2))^2 ≤ v) :
    R^12 * ω (b^4) ≤ k*(4*a + 4*c^2 + d) + v := by
  have bound := energyBound h b ω R X a c d adj energy vac pair nested
  linarith only [localVar, mean, mul_le_mul_of_nonneg_left bound hk]

/-- Ward lower bound, Cauchy, and the two upper bounds in physical units.
The input s represents the filtered spin-two measure. -/
theorem chargeBound (R mass slope q prod s M C : ℝ)
    (hm : 0 ≤ mass) (hq : 0 ≤ q) (hM : 0 ≤ M)
    (ward : mass ≤ R^7 * slope)
    (pairing : slope^2 ≤ 4 * q * prod)
    (twoEnds : R^12 * prod ≤ M)
    (charge : q ≤ C * R^2 * s) :
    mass^2 ≤ 4 * M * C * R^4 * s := by
  calc
    mass^2 ≤ (R^7 * slope)^2 := by nlinarith only [hm, ward]
    _ = R^14 * slope^2 := by ring
    _ ≤ R^14 * (4 * q * prod) :=
      mul_le_mul_of_nonneg_left pairing (by positivity)
    _ = 4 * R^2 * q * (R^12 * prod) := by ring
    _ ≤ 4 * R^2 * q * M := mul_le_mul_of_nonneg_left twoEnds (by positivity)
    _ = 4 * R^2 * M * q := by ring
    _ ≤ 4 * R^2 * M * (C * R^2 * s) :=
      mul_le_mul_of_nonneg_left charge (by positivity)
    _ = _ := by ring

end YMMassGap.Shift.GTGEnergy

#print axioms YMMassGap.Shift.GTGEnergy.squareIdentity
#print axioms YMMassGap.Shift.GTGEnergy.vacuumIdentity
#print axioms YMMassGap.Shift.GTGEnergy.energyBound
#print axioms YMMassGap.Shift.GTGEnergy.fourthMoment
#print axioms YMMassGap.Shift.GTGEnergy.chargeBound
