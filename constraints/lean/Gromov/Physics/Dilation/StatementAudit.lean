import Gromov.Physics.Dilation

set_option autoImplicit false
noncomputable section

open Gromov.Physics.Dilation
open Finset MeasureTheory
open Gromov.Physics Einstein
open scoped ContDiff RealInnerProductSpace
open Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Gromov.Lifting ScalarCurvature
open Einstein.Augmented Einstein.FlatCorrection Shrinking

example {n : ℕ} (a : ℝ) (z : Tower n 2 (SMat n × SMat n))
    (hz : z ∈ (einsteinOp n).dom) :
    (einsteinOp n).F (stretch a 2 z) = a^2 • (einsteinOp n).F z :=
  constraint a hz

example :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t r u : ℝ,
      |t| ≤ 1 → |r| ≤ 1/2 → u ∈ Set.Icc (0:ℝ) 1 → ∀ x ∈ closedBallE 1,
      ∀ z w : Data 3, ‖stretch u 2 z‖ ≤ δ → ‖stretch u 2 w‖ ≤ δ →
      base t r x + z ∈ (einsteinOp 3).dom ∧
      u^2 * ‖residual (einsteinOp 3).F (base t r x) z - residual (einsteinOp 3).F (base t r x) w‖ ≤
        C * max ‖stretch u 2 z‖ ‖stretch u 2 w‖ * ‖stretch u 2 (z-w)‖ :=
  pointwise
