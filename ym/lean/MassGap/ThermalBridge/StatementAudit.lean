import MassGap.ThermalBridge

open Filter Gromov.Quantum.Thermal
namespace YMMassGap.ThermalBridge

variable {D : ℕ → ℕ} {Z : Run}

example (law : Transfer Z) :
    ((thermal D Z).Nonempty ↔ (symmetric D Z).Nonempty) ∧
    ((thermal D Z).Nonempty ↔ (wide D Z).Nonempty) :=
  equivalent law

namespace Wilson

example {k : ℕ} {β : ℕ → ℕ → ℝ} (law : Transfer Z)
    (matchesRun : ∀ᶠ p in atTop, ∀ᶠ N in atTop, Matches (Z p N) k (β p N)) :
    (thermal D Z).Nonempty ↔ (measured D k β).Nonempty :=
  measured_iff law matchesRun

example {k A : ℕ} {β : ℕ → ℕ → ℝ} {Φ v : ℝ → ℝ} {B C : ℝ}
    (h : Calibrated D Z k A β Φ v B C) : (A : ℝ) ∈ thermal D Z :=
  calibrated h

end Wilson
end YMMassGap.ThermalBridge
