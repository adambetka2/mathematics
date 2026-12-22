module
public import HigherFreeness.Odd
public import HigherFreeness.Proof
@[expose] public section
namespace Wave3.HigherFreeness

theorem high_free (k : ℕ) (hk : 6 ≤ k) : ExistsFree k := by
  by_cases h : k = 7
  · subst k; exact Seven.order_seven
  obtain ⟨m,hm|hm⟩ := Nat.even_or_odd' k
  · rw [hm]; exact even_free m (by omega)
  · rw [hm]; exact odd_free m (by omega)
end Wave3.HigherFreeness
