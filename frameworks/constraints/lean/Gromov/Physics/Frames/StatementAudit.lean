import Gromov.Physics.Frames

set_option autoImplicit false
noncomputable section
open Gromov.Physics Gromov.Physics.Einstein.FlatCorrection
open Gromov.Physics.Shrinking Gromov.Physics.Sensors Gromov.Physics.Frames
open Gromov.Physics.Projected Gromov.Physics.Projected.Measurements

example (s t : ℝ) (i : Fin 10) (f : L2B ℝ × L2B EuclVec) :
    s^2 * measure (N (frame i) t (s^2)) (V (frame i) t (s^2)) f =
      Dipole.polynomial (raw (Moments.table f)) i s t :=
  matches_field (regular i) (represents i) s t f

example (ε : ℝ) : Bridge.Matches system Moments.table ε := matches_all ε
