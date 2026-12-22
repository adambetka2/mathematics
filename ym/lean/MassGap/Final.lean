module

public import MassGap.Shared.Target
public import MassGap.Vacuum
public import MassGap.Thermal
public import MassGap.Final.Windows
public import MassGap.Final.Boxes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology YMMassGap.ContinuumTarget
namespace YMMassGap.Final

variable {g : Gauge} {R : Reference g} (Q : Theory R) {δ : ℝ}

theorem vacuum_iff (F : Vacuum.Family Q.sector) :
    Q.sector.OpenGap δ ↔ 0 < δ ∧ F.Survives δ :=
  Q.sector.gap_iff_open.symm.trans F.gap_iff

theorem from_vacuum (F : Vacuum.Family Q.sector) (hδ : 0 < δ) (h : F.Survives δ) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m :=
  lower_bound Q ((vacuum_iff Q F).mpr ⟨hδ,h⟩)

theorem from_flexibility (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} (hδ : 0 < δ) (test : F.PredictionTest p spacing δ) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m :=
  from_vacuum Q F hδ (F.of_prediction p test)

theorem from_gauss (F : Vacuum.Family Q.sector) (G : F.Blocks)
    (hδ : 0 < δ) (test : F.GaussTest G δ) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m :=
  lower_bound Q (Q.sector.gap_iff_open.mp (F.gauss_gap G hδ test))

theorem problem_of_vacuum (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ a : Gauge, ∃ V : Theory (tables a), ∃ F : Vacuum.Family V.sector,
      ∃ δ > 0, F.Survives δ) : Problem tables := by
  refine ⟨present,fun a => ?_⟩
  obtain ⟨V,F,d,hd,hs⟩ := build a
  exact ⟨V,(unique_mass V).mp (V.massive_iff.mpr ⟨d,F.gap_iff.mpr ⟨hd,hs⟩⟩)⟩

theorem from_thermal {I : Type*} [TopologicalSpace I] [MeasurableSpace I]
    {μ : Measure I} [μ.IsOpenPosMeasure] {a : I} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ThermalBridge.Run} {k A : ℕ} {β : ℕ → ℕ → ℝ}
    {Φ v : ℝ → ℝ} {B C : ℝ}
    (data : ThermalBridge.Wilson.Calibrated D Z k A β Φ v B C)
    (link : ∀ h ∈ thermalSteps D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / A ≤ m := by
  have ok : (A:ℝ) ∈ thermalSteps D Z := ThermalBridge.Wilson.calibrated data
  exact from_mixture Q hd ok.1 (link A ok)

end YMMassGap.Final
