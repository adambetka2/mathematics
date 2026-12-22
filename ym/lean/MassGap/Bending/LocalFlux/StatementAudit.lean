import MassGap.Bending.LocalFlux

set_option autoImplicit false
open scoped RealInnerProductSpace
open YMMassGap.Bending.LocalFlux
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

example (v : H) (g : Fin 8 → H → H) (x : H) (c : Fin 8 → ℝ)
    (h : ∀ i a b, ⟪g i a,g i b⟫ = ⟪a,b⟫)
    (fixed : ∀ i, g i x = x) (zero : ∑ i, c i = 0) :
    ⟪x,∑ i, c i • g i v⟫ = 0 := relative_sign g x v c h fixed zero

example (v : ℤ → H)
    (h : ∀ i j k l : ℤ, -4 ≤ i → i ≤ 4 → -4 ≤ j → j ≤ 4 →
       -4 ≤ k → k ≤ 4 → -4 ≤ l → l ≤ 4 → i + j = k + l → ⟪v i,v j⟫ = ⟪v k,v l⟫) :
    4 * ‖v (0-2) - v 0 + (v (0+2) - v 0)‖ ≤ ‖v (0-4) - v 0 + (v (0+4) - v 0)‖ :=
  double v h

example {n : ℕ} (x : Fin n → H) (y : H) (h : ‖y‖ = 1)
    (f : H) (fixed : ∀ i, ⟪x i,y⟫ = ⟪f,y⟫) :
    (n : ℝ) * |⟪f,y⟫| ≤ ‖∑ i, x i‖ := by
  simpa using translates x f y h (r := 0) (by intro i; simp [fixed])

example (m k e d : ℝ) (hm : 0 ≤ m) (hk : 0 ≤ k) (hd : 0 < d)
    (upper : e^2 ≤ m^2 + k^2) (lower : k + d ≤ e) :
    0 < m ∧ 2*k*d + d^2 ≤ m^2 := excess hm hk hd upper lower

example (q b v c t d : ℝ) (ht : 0 < t) (hd : 0 < d) (hb : b ≤ 1/4)
    (hv : 1 - 2*q - b ≤ v) (hc : t * c ≤ 2*q)
    (lower : 1/2 ≤ v → d * v ≤ c) :
    min (1/8) (t*d/4) ≤ q := bounded_test ht hd hb hv hc lower
