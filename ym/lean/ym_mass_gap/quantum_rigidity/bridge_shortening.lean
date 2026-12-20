module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Scalar steps for the positive bridge argument. Kernel integration,
the marked product bound and the thermal estimates are separate. -/
@[expose] public section
namespace YMMassGap.BridgeShortening
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- At each location shortening has the same expectation. The unnormalized
probability of a local loss is at least δ/2 times the bridge weight. -/
theorem piece {δ total bad short : K} (hd : 0 ≤ δ) (hb : 0 ≤ bad)
    (tail : short ≤ (1-δ)*total)
    (good : (1-δ/2)*(total-bad) ≤ short) :
    δ/2*total ≤ bad := by
  nlinarith [mul_nonneg hd hb]

/-- The expected number of marked pieces forces simultaneous occurrences. -/
theorem many {δ k total large count : K} (hk : 0 < k)
    (lower : k*(δ/2*total) ≤ count)
    (upper : count ≤ k*large + k*δ/4*total) :
    δ/4*total ≤ large := by
  apply le_of_mul_le_mul_left _ hk
  linarith

/-- Operator norm propagation loss and the adverse kernel ratio tail add. -/
theorem far {δ N moved projected loss tail : K}
    (hd : δ ≤ 1) (hs : 0 ≤ loss)
    (propagate : N - loss ≤ moved)
    (compare : (1-δ)*(moved-tail) ≤ projected)
    (ht : 0 ≤ tail) (h0 : 0 ≤ δ) :
    N - projected ≤ δ*N + loss + tail := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr propagate),
    mul_nonneg h0 hs, mul_nonneg h0 ht]

end YMMassGap.BridgeShortening
