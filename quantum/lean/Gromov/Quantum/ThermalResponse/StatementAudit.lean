import Gromov.Quantum.ThermalResponse

noncomputable section
set_option autoImplicit false
open Real Set Gromov.Quantum.Thermal Gromov.Quantum.ThermalResponse
open scoped RealInnerProductSpace

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U P S D : H) (w v t c₀ c₁ c₂ : ℝ)
    (h : Response U P S D w v t c₀ c₁ c₂) :
    4*v^2 ≤ t^2*(c₀-(c₁-c₀)^2/((c₂-4*c₁+3*c₀)/2)) :=
  speed h.thermal h.top rfl h.centered h.orth h.blind h.first h.second h.third
    h.pos h.unit h.change

example (w v C : ℝ → ℝ) (a b t : ℝ) (hab : a < b)
    (cont : ContinuousOn w (Icc a b))
    (diff : ∀ x ∈ Ioo a b, HasDerivAt w (v x) x)
    (speed_bound : ∀ x ∈ Ioo a b, 4*(v x)^2 ≤ t^2 * C x)
    (small : ∀ x ∈ Ioo a b, (b-a)^2 * t^2 * C x ≤ 1/3025)
    (start : w a ≤ 1/111) : w b ≤ 1/55 := by
  linarith only [move w v C hab cont diff speed_bound small, start]

example (X : ℕ → ℕ → ℕ → ℕ → ℝ) (hb : Box X) (t n : ℕ) (ht : 3 ≤ t)
    (hs : √(1-exp (-X (3*t) (3*t) (3*t) t)) ≤ 1/55)
    (hn : 3*t ≤ n) (a τ E : ℝ) (ha : 0 < a) (hτ : t*a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E)^s ≤ exp (X n n n s) - 1) :
    log (27/7) / τ ≤ E :=
  physical hb ht (small_seed hs) hn ha hτ hE htrace

#check Gromov.Quantum.ThermalResponse.along_actions

example (X : ℕ → ℕ → ℕ → ℕ → ℝ) (hb : ConvexBox X) (t n : ℕ) (ht : 3 ≤ t)
    (hs : √(1 - exp (-X (3*t) (3*t) (3*t) t)) ≤ 1/55)
    (hn : 3*t ≤ n) (a τ E : ℝ) (ha : 0 < a) (hτ : t * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E)^s ≤ exp (X n n n s) - 1) :
    log (189/16) / τ ≤ E :=
  physical_convex_sharp hb ht (small_seed hs) hn ha hτ hE htrace

#check Gromov.Quantum.ThermalResponse.along_actions_convex
