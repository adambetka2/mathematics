module
public import HigherFreeness.High
public import HigherFreeness.Low

@[expose] public section
namespace Wave3.HigherFreeness

theorem deLeo : DeLeo := by
  intro k hk
  by_cases h : k ≤ 5
  · exact low_free k hk h
  · exact high_free k (by omega)
end Wave3.HigherFreeness
