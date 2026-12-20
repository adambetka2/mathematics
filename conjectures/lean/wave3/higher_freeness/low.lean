module
public import wave3.higher_freeness.low_indices
public import wave3.higher_freeness.low_cert
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace Wave3.HigherFreeness
open Low

/-- Concrete Fourier representatives for the four low orders.
All determinants and row pairing identities are checked by the kernel. -/
theorem low_free (k : ℕ) (h : 2 ≤ k) (h' : k ≤ 5) : ExistsFree k := by
  interval_cases k
  · exact realize 2 data2 (by decide) indices2 pairs2 det2
  · exact realize 3 data3 (by decide) indices3 pairs3 det3
  · exact realize 4 data4 (by decide) indices4 pairs4 det4
  · exact realize 5 data5 (by decide) indices5 pairs5 det5
end Wave3.HigherFreeness
