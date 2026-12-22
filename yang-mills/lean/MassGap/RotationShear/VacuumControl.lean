module

public import MassGap.RotationShear.CriticalWindow
public import MassGap.Vacuum.Recovery
public import MassGap.Vacuum.Coherence
public import MassGap.Vacuum.Gauss
public import MassGap.Vacuum.MagneticBounds
public import MassGap.Infrared.Discriminating
public import MassGap.Bending.GaussCost.MatrixValley

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Real Finset
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response
open YMMassGap.Vacuum YMMassGap.Vacuum.Assembly YMMassGap.Vacuum.Magnetic
open YMMassGap.Bending.GaussCost.MatrixValley YMMassGap.Infrared
open scoped RealInnerProductSpace

namespace YMMassGap.RotationShear

def Prediction.toSemigroup_of_coherent {S : Spectrum} {t : ℝ}
    (P : Prediction S t) (hc : P.Coherent) : SemigroupPrediction S t where
  toPrediction := P
  triple := fun h hh => by
    have h2 : P.U h (P.U h P.x) = P.U (2 * h) P.x := by
      rw [hc h h hh hh, two_mul]
    have h3 : P.U h (P.U h (P.U h P.x)) = P.U (3 * h) P.x := by
      rw [h2, hc h (2 * h) hh (by positivity)]
      congr 2; ring
    rw [h3, P.single (3 * h) (by positivity)]
  quad := fun h hh => by
    have h2 : P.U h (P.U h P.x) = P.U (2 * h) P.x := by
      rw [hc h h hh hh, two_mul]
    have h3 : P.U h (P.U h (P.U h P.x)) = P.U (3 * h) P.x := by
      rw [h2, hc h (2 * h) hh (by positivity)]
      congr 2; ring
    have h4 : P.U h (P.U h (P.U h (P.U h P.x))) = P.U (4 * h) P.x := by
      rw [h3, hc h (3 * h) hh (by positivity)]
      congr 2; ring
    rw [h4, P.single (4 * h) (by positivity)]

end YMMassGap.RotationShear
