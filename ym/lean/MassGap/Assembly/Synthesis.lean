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

theorem fields_predictionTest_obstructed_of_univ {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {g : Gauge} {S : Sector H}
    (W : Fields g S) (F : Vacuum.Family S) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hk : Tendsto F.κ atTop atTop)
    (hα_ev : ∀ᶠ n in atTop, α ≤ F.κ n * spacing n ^ 2)
    (hprobes : ∀ z : H, z ∈ F.probes) :
    ¬ F.PredictionTest p spacing δ := by
  refine PredictionTest.no_unbounded_probes F p hδ hα hk hα_ev fun M => ?_
  obtain ⟨z, hz, hM⟩ := Fields.unbounded_edge W M
  exact ⟨z, hprobes z, hz, hM⟩

theorem theory_predictionTest_obstructed_of_univ {g : Gauge} {R : Reference g}
    (Q : Theory R) (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hk : Tendsto F.κ atTop atTop)
    (hα_ev : ∀ᶠ n in atTop, α ≤ F.κ n * spacing n ^ 2)
    (hprobes : ∀ z : Q.H, z ∈ F.probes) :
    ¬ F.PredictionTest p spacing δ :=
  fields_predictionTest_obstructed_of_univ Q.fields F p hδ hα hk hα_ev hprobes

theorem theory_predictionTest_obstructed_of_divergent {g : Gauge} {R : Reference g}
    (Q : Theory R) (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} (δ : ℝ)
    (hk : Tendsto F.κ atTop atTop)
    (hdiv : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop atTop) :
    ¬ F.PredictionTest p spacing δ :=
  PredictionTest.not_of_divergent F p δ hk hdiv
    (exists_probe_center_ne_zero F.total (fields_has_excited Q.fields))

theorem theory_gaussTest_obstructed {g : Gauge} {R : Reference g}
    (Q : Theory R) (F : Vacuum.Family Q.sector) (G : F.Blocks)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ6 : γ < 6)
    (hk : Tendsto F.κ atTop atTop)
    (htight : ∀ x hx h n t, 0 < t → (G x hx h).incident n t ≤ γ * (G x hx h).disjoint n t)
    (δ : ℝ) :
    ¬ F.GaussTest G δ :=
  Family.gauss_obstructed F G hγ0 hγ6 hk htight (fields_has_excited Q.fields) δ

theorem problem_of_vacuum_discharged_nonempty (tables : (g : Gauge) → Reference g)
    (build : ∀ a : Gauge, ∃ V : Theory (tables a), ∃ F : Vacuum.Family V.sector,
      ∃ δ > 0, F.Survives δ) :
    Final.Problem tables :=
  Final.problem_of_vacuum tables ContinuumTarget.Assembly.nonempty_gauge build

end YMMassGap.Assembly
