module
public import wave3.higher_freeness.high
public import wave3.higher_freeness.low

@[expose] public section
namespace Wave3.HigherFreeness
/-- De Leo, Conjecture 1. The periodic lift has the critical number of
components and independent partial derivatives through every order k. -/
theorem deLeo : DeLeo := by
  intro k hk
  by_cases h : k ≤ 5
  · exact low_free k hk h
  · exact high_free k (by omega)
end Wave3.HigherFreeness
