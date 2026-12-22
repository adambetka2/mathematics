import Gromov.Physics.Fixed

set_option autoImplicit false
noncomputable section
open Gromov.Physics Gromov.Physics.Einstein.FlatCorrection
open Gromov.Physics.Shrinking Gromov.Physics.Fixed

example (a t : ℝ) (ht : |t| ≤ 1) (ha : 0 ≤ a) :
    ∃ S : Submodule ℝ (L2B ℝ × L2B EuclVec), (∀ f, f ∈ S ↔
      ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
        ∀ r : ℝ, 0 < r → r ≤ δ → ∃ x : H02 Sym2Tensor × H01 Sym2Tensor,
          L t r x = f ∧ r^a * ‖x‖ ≤ D) ∧
      Module.finrank ℝ (Y ⧸ S) =
        ((if t = 0 then ![22,22,15,15,8,8,2,2,0]
          else ![19,19,11,11,4,4,0,0,0]) : Fin 9 → ℕ) ⟨min 8 ⌊2*a⌋₊,by omega⟩ :=
  codimension ht ha

example (f : Y) (m : ℕ) (hm : m ≤ 3) :
    (∀ t : ℝ, |t| ≤ 1 → ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → r ≤ δ → ∃ x : X, L t r x = f ∧ (Real.sqrt r)^(2*m)*‖x‖ ≤ D) ↔
    (∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ x : X, L t r x = f ∧ (Real.sqrt r)^(2*m+1)*‖x‖ ≤ D) :=
  pointwise f m hm

example (m : ℕ) (hm : m ≤ 2) :
    ∃ φ : Fin 4 → CcInfB ℝ, Exponents.compactLoad φ ≠ 0 ∧
      (∀ t : ℝ, |t| ≤ 1 → Rate (Exponents.compactLoad φ) t m) ∧
      ∀ a : ℝ, Exponents.Rate (Exponents.compactLoad φ) a ↔ (m:ℝ)+1/2 ≤ a :=
  sharp_loss m hm
