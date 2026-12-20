import ym_mass_gap.locality

set_option autoImplicit false
open YMMassGap.Vacuum.Magnetic

variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℝ A] (C : Core ι A)

example {w : ι → ℝ} (hw : C.Compatible w) (u : A) :
    ∑ i, C.avg (C.current w i * C.X i u) = 0 :=
  C.current_orthogonal hw u

example : C.E₀ = C.sizeSq C.score + C.avg C.V :=
  C.mean_energy

example (b : ℝ) (L : ι → A) (x f : A) (free : ∑ i, C.X i (L i) = 0) :
    C.avg (x*f) = b/2 * C.dotAvg L (fun i => C.X i f) +
      C.avg ((x + b • (∑ i, L i * C.score i))*f) :=
  C.stein_identity b L x f free

example (v : ι → A) (f : A) :
    C.avg (Core.pairing v (fun i => C.X i f)) =
      - C.avg (C.divergence v * f) - 2 * C.avg (Core.pairing v C.score * f) :=
  C.adaptive_parts v f
