import Gromov.Quantum.FluxPair

set_option autoImplicit false
noncomputable section
open Real Gromov.Quantum.FluxPair

example (Z Z' : Binary.Twist → ℝ) (hz : ∀ B, Z' (Binary.swap B) = Z B) :
    (∑ m, ∑ e, sector Binary.w Z' m e * sector Binary.w Z' e m) =
      (∑ m, ∑ e, sector Binary.w Z m e * sector Binary.w Z e m) :=
  Binary.paired_exchange Z Z' hz

variable {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (h : Law N R c)
include h in
example {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n)
    (hs : 2 * (2 * log (N (3*t) (3*t) (3*t) t) - log (N (3*t) (3*t) (3*t) (2*t))) +
      R (3*t) (3*t) (3*t) t / N (3*t) (3*t) (3*t) t ^ 2 ≤ 1/1000) :
    2 * (N n n n n - 1) + R n n n n ≤ exp (-(log (125/98)) * n / (6 * t)) :=
  h.symmetric ht hn hs

include h in
example {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n) (hs : cost N R t ≤ 1/1000)
    {a τ E : ℝ} (ha : 0 < a) (htime : t * a ≤ τ) (hE : 0 ≤ E)
    (he : ∀ s : ℕ, 3 ≤ s → exp (-a * E)^s ≤ N n n n s - 1) :
    log (125/98) / τ ≤ E :=
  h.physical ht hn hs ha htime hE (fun s sh =>
    (he s sh).trans (le_add_of_nonneg_right (h.pos n n n s (by omega)
      (by omega) (by omega) sh).2))

example {a b c m ε : ℝ} (ha : 0 ≤ a) (hm₀ : 0 ≤ m)
    (h₂ : 1 - a - b + c ≤ 1 + a - b - c)
    (h₃ : 1 - 3*a + 3*b - c ≤ 1 - a - b + c)
    (hm : 1 + a - b - c ≤ 8*m) (hs : 6*a*m ≤ ε) :
    a ≤ 8*ε/3 ∨ 1 + a - b - c ≤ 8*ε/3 :=
  (phase ha hm₀ h₂ h₃ hm hs).imp_left fun hx => hx.2.1

example {s n : ℕ} {r z y η : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (hn : 3*s ≤ n) (he : 0 ≤ η) (hz : 1 - 8*η ≤ z) (hy : y ≤ 1 + 8*η)
    (hf : z ≤ r^(n-s) * y) :
    1 - r^n ≤ 32*η ∧ y - r^s ≤ 24*η := by
  obtain ⟨hl, hm⟩ := isolate hr hu (by omega : 2*s ≤ n) (by positivity) hz hy hf
  constructor <;> linarith
