import Gromov.Physics.Defect

set_option autoImplicit false
noncomputable section
open Gromov.Physics Gromov.Physics.Einstein.FlatCorrection
open Gromov.Physics.Shrinking Gromov.Physics.Defect
open Gromov.Physics.Projected Gromov.Physics.Frames

example (k : Fin 10) (t r : ℝ) (hr : |r| ≤ 1/2) (x : Vec 3) (hx : x ∈ ball) :
    Einstein.adjEinstein flatMetric (second t r) (N (frame k) t r) (V (frame k) t r) x =
      r^3 • remPair (frame k) (t,r,x) :=
  actual t (regular k) (cancels k) hr hx

example : ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ 1/2 →
    ∀ x : H02 Sym2Tensor × H01 Sym2Tensor, ∀ i,
      |system t r (L t r x) i| ≤
        r^3*(|(![1, 1, 1, 1, 1, 1, t, t, t^2, t^2] : Fin 10 → ℝ) i| + r)*(C*‖x‖) :=
  uniform

example : ∃ η K, 0 < η ∧ 1 ≤ K ∧ Bridge.HasTests L system η K := tests
