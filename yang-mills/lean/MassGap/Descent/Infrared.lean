module

public import MassGap.Descent.Channel
public import MassGap.Descent.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace YMMassGap.Descent.Infrared

def weight (k : ℕ) := ((k:ℝ)+20)^5
def small (k : ℕ) := 1/(2^54 * weight k)
def large (k : ℕ) := 2^k * small k

theorem budget (k : ℕ) : Budget (2*k) (small k) (large k) := by
  constructor
  · unfold small weight
    positivity
  · unfold large small weight
    positivity
  · rw [large,mul_pow,← pow_mul,Nat.mul_comm k 2]
  · have hc : 2097152 * (2 * cost (2*k)) = 2^54 * weight k := by
      unfold cost length weight
      push_cast
      ring
    rw [hc,small]
    have hw : 0 < weight k := by unfold weight; positivity
    exact le_of_eq (by field_simp)


end YMMassGap.Descent.Infrared
