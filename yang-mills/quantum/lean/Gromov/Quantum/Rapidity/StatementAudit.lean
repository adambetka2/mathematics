import Gromov.Quantum.Rapidity

set_option autoImplicit false
noncomputable section
open Real Gromov.Quantum.Rapidity

example (C D : ℕ → ℝ) (hp : ∀ n, 0 < D n)
    (hm : ∀ n, D (n+1)^2 ≤ D n * D (n+2))
    (hl : ∀ n : ℕ, 0 < n → (n:ℝ) * D (n+1) ≤ (n+1 : ℝ) * C n)
    (hu : ∀ n : ℕ, 0 < n → (n:ℝ) * C n ≤ (n+1 : ℝ) * D (n+1))
    {δ r w : ℝ} (hd : δ ≤ 1) (hw : 0 < w)
    (ha : ∀ k : ℕ, ∃ n ≥ k, δ * D n ≤ D n - C n)
    (hs : ∀ j : ℕ, r^j * w ≤ D j) : r ≤ 1-δ := by
  have H : Comparison D C := ⟨hp, hm, hl, hu⟩
  apply H.band (sub_nonneg.mpr hd) hw _ hs
  intro k
  obtain ⟨n, hn, he⟩ := ha k
  exact ⟨n, hn, by linarith⟩

example {E p M c d : ℝ} (he : 0 < E) (hc : 0 < c)
    (hu : c^2 - d^2 = 1) (hv : E^2 - p^2 = M^2) :
    ((E*c+p*d)⁻¹ + (E*c-p*d)⁻¹) / (2*c) = E / (E^2 + (M*d)^2) :=
  density he hc hu hv
