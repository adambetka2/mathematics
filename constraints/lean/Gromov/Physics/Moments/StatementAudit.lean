import Gromov.Physics.Moments

set_option autoImplicit false
noncomputable section
open MeasureTheory Gromov.Physics Gromov.Physics.Einstein.FlatCorrection
open Gromov.Physics.Shrinking Gromov.Physics.Sensors Gromov.Physics.Moments
open Gromov.Physics.Projected

example : ∀ v : Fin 4 → Fin 35 → ℝ, ∃ f : L2B ℝ × L2B EuclVec, table f = v := table_onto

example : ∃ φ : CcInfB ℝ, ∀ i : Fin 35,
    (∫ x, mon i x * φ.1 x) = mon i 0 := centred

example {F : ℝ → ℝ → Y →L[ℝ] (Fin 10 → ℝ)} {ε δ C : ℝ}
    (hm : Bridge.Matches F table ε) (he : 0 < ε) (hd : 0 < δ)
    (hr : ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ → ∀ x i,
      |F t r (L t r x) i| ≤ r^3*(|Channels.weights t i|+r) * (C * ‖x‖)) :
    ∃ η K, 0 < η ∧ 1 ≤ K ∧ Bridge.HasTests L F η K :=
  solve_tests hm he hd hr
