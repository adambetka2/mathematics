import ym_mass_gap.layer

noncomputable section
set_option autoImplicit false
open MeasureTheory Real YMMassGap.Layer

example {X : Type*} (Z : X → ℝ) (bad : X → ℕ) (flat : X)
    (clean : ∀ x, bad x = 0 → Z x = Z flat)
    (maximum : ∃ x, ∀ y, Z y ≤ Z x)
    (reflect : ∀ x, 0 < bad x → ∃ l r, 2 * Z x ≤ Z l + Z r ∧
      bad l + bad r < 2 * bad x) (y : X) : Z y ≤ Z flat :=
  domination Z bad flat clean maximum reflect y

example {ι : Type*} (s : Finset ι) (x : ι → ℝ) (u : Fin 4 → ℝ)
    {b : ℝ} (hb : 1 ≤ b) (hu : ∀ i, u i ≤ 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (trace : ∑ i ∈ s, x i ≤ 1/4) :
    ((∑ i, -log (1-(1-b⁻¹)*u i)) +
      (∑ i ∈ s, -log (1-(1-b⁻¹)*x i)))/2 ≤ 2*log b+1/4 :=
  determinant s x u hb hu hx trace

example {E : Type*} [Fintype E] (G H : E → E → ℝ) :
    ((∑ i, ∑ j, G i j * H i j)/6 -
      ((∑ i, ∑ j, G i j ^ 2)/6 + (∑ i, ∑ j, H i j ^ 2)/6)/2) =
    -(∑ i, ∑ j, (G i j - H i j)^2)/12 := quartic G H

example {b s D Δ : ℝ} (hb : 1 ≤ b) (hd : 1 ≤ D) (hs : 0 ≤ s)
    (large : ((b-1)/2-4*log b)*s-4*log b ≤ Δ)
    (small : 2048*D^2*s ≤ 1 → (b-1600*D^2)*s ≤ Δ) :
    (b/2-10000*D^2*(1+log b))*s ≤ Δ := YMMassGap.Layer.patch hb hd hs large small
