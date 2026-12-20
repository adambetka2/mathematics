module
public import wave3.higher_freeness.odd
public import wave3.higher_freeness.proof
@[expose] public section
namespace Wave3.HigherFreeness

/-- All orders beyond the range of the original examples, and order six. -/
theorem high_free (k : ℕ) (hk : 6 ≤ k) : ExistsFree k := by
  by_cases h : k = 7
  · subst k; exact Seven.order_seven
  obtain ⟨m,hm|hm⟩ := Nat.even_or_odd' k
  · rw [hm]; exact even_free m (by omega)
  · rw [hm]; exact odd_free m (by omega)
end Wave3.HigherFreeness
