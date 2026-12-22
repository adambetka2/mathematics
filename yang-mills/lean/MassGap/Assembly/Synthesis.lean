module

public import MassGap.Final
public import MassGap.Vacuum.Assembly.Spacing
public import MassGap.Vacuum.Assembly.BochnerGauss
public import MassGap.SelfRotor.Assembly.Equivalences
public import MassGap.ContinuumTarget.Assembly.LabelsStress
public import MassGap.ContinuumTarget.Assembly.UnboundedEdge
public import MassGap.ContinuumTarget.Assembly.CrossingObstruction
public import MassGap.ContinuumTarget.Assembly.SU2Gauge

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Vacuum
open YMMassGap.Vacuum.Assembly YMMassGap.ContinuumTarget.Assembly

namespace YMMassGap.Assembly

theorem fields_has_excited {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : Gauge} {S : Sector H} (F : Fields g S) :
    ∃ v : H, S.center v ≠ 0 := by
  obtain ⟨i, j, k, l, f, hne⟩ := F.excited
  exact ⟨(F.Φ (g.curvaturePair i j k l) f F.vacuum : H), hne⟩

end YMMassGap.Assembly
