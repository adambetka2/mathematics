module

public import Gromov.Physics.Frames.Mode0
public import Gromov.Physics.Frames.Mode1
public import Gromov.Physics.Frames.Mode2
public import Gromov.Physics.Frames.Mode3
public import Gromov.Physics.Frames.Mode4
public import Gromov.Physics.Frames.Mode5
public import Gromov.Physics.Frames.Mode6
public import Gromov.Physics.Frames.Mode7
public import Gromov.Physics.Frames.Mode8
public import Gromov.Physics.Frames.Mode9

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Frames
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors

set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

open Projected.Bridge Projected.Channels

def frame : Fin 10 → Expansion := ![f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]

theorem regular (i : Fin 10) : Regular (frame i) := by
  fin_cases i
  · exact regular0
  · exact regular1
  · exact regular2
  · exact regular3
  · exact regular4
  · exact regular5
  · exact regular6
  · exact regular7
  · exact regular8
  · exact regular9

theorem represents (i : Fin 10) : Represents (frame i) i := by
  fin_cases i
  · exact represents0
  · exact represents1
  · exact represents2
  · exact represents3
  · exact represents4
  · exact represents5
  · exact represents6
  · exact represents7
  · exact represents8
  · exact represents9

def system (t r : ℝ) : Y →L[ℝ] State :=
  ContinuousLinearMap.pi fun i => pairing (frame i) t r

theorem matches_all (ε : ℝ) : Matches system Moments.table ε :=
  fun s _ _ t _ z i => matches_field (regular i) (represents i) s t z

end Gromov.Physics.Frames
