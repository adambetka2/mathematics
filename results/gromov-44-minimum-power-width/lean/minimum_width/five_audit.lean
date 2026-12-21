import minimum_width.global_five

open Wave3.Width
open scoped ContDiff

example : ∃ H : (ℝ × ℝ) → (Fin 5 → ℝ), ContDiff ℝ ∞ H ∧
    ∀ x y u v : ℝ, ∑ i, (fderiv ℝ H (x, y) (u, v) i) ^ 3 = y * u ^ 3 :=
  five

example : IsLeast
    {q : ℕ | ∃ H : (ℝ × ℝ) → (Fin q → ℝ), ContDiff ℝ ∞ H ∧
      ∀ x y u v : ℝ, ∑ i, (fderiv ℝ H (x, y) (u, v) i) ^ 3 = y * u ^ 3} 5 :=
  minimum_whole_plane

#print axioms Wave3.Width.five
#print axioms Wave3.Width.minimum_whole_plane
