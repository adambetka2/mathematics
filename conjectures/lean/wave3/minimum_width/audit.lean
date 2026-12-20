import wave3.minimum_width.curves
open Wave3.Width
open scoped ContDiff
example (D B : ℝ → Fin 5 → ℝ) (t : ℝ × ℝ → ℝ)
    (hd : ContDiff ℝ ∞ D) (hb : ContDiff ℝ ∞ B) (ht : ContDiff ℝ ∞ t)
    (h : ∀ x y u v : ℝ, (∑ i, (fderiv ℝ
      (fun z : ℝ × ℝ => D z.1 + t z • B z.1) (x,y) (u,v) i)^3) = y*u^3) :
    False := by
  apply no_lines hd hb ht
  intro x y b
  have he := h x y 1 b
  rw [one_pow,mul_one] at he
  exact he
#print axioms Wave3.Width.no_lines
#print axioms Wave3.Width.ruled
