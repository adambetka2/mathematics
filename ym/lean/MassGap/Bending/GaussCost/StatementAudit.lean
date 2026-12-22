import MassGap.Bending.GaussCost

set_option autoImplicit false
open YMMassGap.Bending.GaussCost
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

example (A : Fin 6 → Fin 6 → H) (h : ∀ i j, A i j = -A j i) :
    (∑ i, ‖∑ j, A i j‖^2) / 3 ≤ ∑ i, ∑ j, ‖A i j‖^2 :=
  vertex A _ h (fun _ => rfl)

example (A F Q D B L r d : ℝ) (stars : Q / 3 + 2 * D / 5 ≤ A) (outer : A ≤ 6 * F)
    (poincare : d * Q ≤ L) (bochner : r * Q = L + A + F - B) :
    (7/18 + d - r) * Q + 7/15 * D ≤ B := response stars outer poincare bochner

example (a b e e₀ : ℝ) (ha : 2338/1000 < a) (hb : 40879/10000 < b)
    (hu : e₀ ≤ 81855873/19827520) (hl : min (2*a+b) (a+20/3) / 2 ≤ e) :
    2535/10000 < e - e₀ := matrix_gap hu ha hb hl
