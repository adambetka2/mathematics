module

public import MassGap.Final.Boxes
public import MassGap.ClayTrack.GroupCurvature
public import MassGap.ClayTrack.PolymerCluster
public import MassGap.ClayTrack.GeneralGroupRigidity

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Real Topology Filter Metric
open YMMassGap.ContinuumTarget YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.ClayTrack

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance clayBorelGauge (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance clayBorelSpace (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

theorem strong_coupling_zero_free_and_test (g : Gauge) (D : Action g.G)
    {M : ℝ} (hM_pos : 0 < M) (hM : D.Bound M) :
    (3 ≤ g.d ∧ g.ca / 4 < lichnerowiczGap g ∧ 0 < afBetaSlope g ∧ hkCurvatureDrift g < 0) ∧
    (∀ n : ℕ, ZeroFree (Action.none g.G) D (Torus.haar g.G)
      (1 / (24000 * M)) (1 / (24000 * M)) n) ∧
    (∀ b : ℝ, 0 ≤ b → b ≤ strongCouplingRadius M →
      Test (table (D.at b) (Torus.haar g.G)) 3 ∧
      ∃ f : ℝ, Tendsto (remainder (D.at b) (Torus.haar g.G) f) atTop (𝓝 0) ∧
        ∀ n : ℕ, 9 ≤ n →
          |remainder (D.at b) (Torus.haar g.G) f n| ≤ 27 / 2 * ThermalBridge.fade 3 n) := by
  obtain ⟨hd, hlich, _, haf, hdrift⟩ := gauge_universal_nonabelian_invariants g
  refine ⟨⟨hd, hlich, haf, hdrift⟩, ?_, ?_⟩
  · exact sharp_zero_free_start D hM_pos hM (Torus.haar g.G)
  · exact strong_coupling_rigid_start D hM_pos hM

theorem adjoint_strong_coupling_zero_free_and_test (g : Gauge) :
    ∃ M : ℝ, 1 ≤ M ∧
      (3 ≤ g.d ∧ g.ca / 4 < lichnerowiczGap g ∧ 0 < afBetaSlope g ∧ hkCurvatureDrift g < 0) ∧
      (∀ n : ℕ, ZeroFree (Action.none g.G) (Torus.Lie.adjoint g) (Torus.haar g.G)
        (1 / (24000 * M)) (1 / (24000 * M)) n) ∧
      (∀ b : ℝ, 0 ≤ b → b ≤ strongCouplingRadius M →
        Test (table ((Torus.Lie.adjoint g).at b) (Torus.haar g.G)) 3) := by
  obtain ⟨M, hM1, hM⟩ := (Torus.Lie.adjoint g).bounded
  have hM_pos : 0 < M := one_pos.trans_le hM1
  obtain ⟨hgeom, hzf, hrig⟩ := strong_coupling_zero_free_and_test g (Torus.Lie.adjoint g) hM_pos hM
  exact ⟨M, hM1, hgeom, hzf, fun b hb0 hble => (hrig b hb0 hble).1⟩

end YMMassGap.ClayTrack
