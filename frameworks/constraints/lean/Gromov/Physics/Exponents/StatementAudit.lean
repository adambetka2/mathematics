import Gromov.Physics.Exponents

set_option autoImplicit false
noncomputable section
open Gromov.Physics Gromov.Physics.Einstein.FlatCorrection
open Gromov.Physics.Shrinking Gromov.Physics.Exponents

example (f : L2B ℝ × L2B EuclVec) (hf : f ≠ 0) :
    ∃ d : ℕ, d ≤ 8 ∧ d ≠ 7 ∧
      (∀ a : ℝ, (∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
        ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
          ∃ x : H02 Sym2Tensor × H01 Sym2Tensor, L t r x = f ∧ r^a * ‖x‖ ≤ D) ↔ (d:ℝ)/2 ≤ a) ∧
      ∃ j : Fin 3, ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
        ∀ x : H02 Sym2Tensor × H01 Sym2Tensor,
          L (![0,1,Real.sqrt r] j) r x = f → c ≤ r^((d:ℝ)/2) * ‖x‖ :=
  exact_powers hf

example (a : ℝ) (ha : 0 ≤ a) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔ Rate f a) ∧
      Module.finrank ℝ (Y ⧸ S) = (![26,24,16,15,10,8,2,2,0] : Fin 9 → ℕ)
        ⟨min 8 ⌊2*a⌋₊,by omega⟩ :=
  codimension ha

example (d : ℕ) (hd : d ≤ 8) (hn : d ≠ 7) :
    ∃ φ : Fin 4 → CcInfB ℝ, compactLoad φ ≠ 0 ∧
      ∀ a : ℝ, Rate (compactLoad φ) a ↔ (d:ℝ)/2 ≤ a := realized d hd hn
