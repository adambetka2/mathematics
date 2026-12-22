module

public import MassGap.Shared.Target
public import MassGap.AxisContinuum.Density
public import MassGap.Thermal.Slab
public import MassGap.PeriodicPhase
public import MassGap.ThermalBridge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.Final

variable {g : Gauge} {R : Reference g} (Q : Theory R) {m : ℝ}

abbrev probes : Set Q.H :=
  (Submodule.span ℂ (AxisContinuum.compactStates Q.fields) : Set Q.H)

theorem sharp_three_times {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) :
    AtMass Q m ↔ 0 < m ∧
      (∀ y ∈ probes Q, Periods.loss Q.sector y h (s+h) ≤
        Real.exp (-m*h) * Periods.loss Q.sector y h s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ y ∈ probes Q,
        Real.exp (-(m+ε)*h) * Periods.loss Q.sector y h s <
        Periods.loss Q.sector y h (s+h) := by
  have E := fun {a : ℝ} (ha : 0 < a) =>
    Periods.fixed_iff Q.sector (AxisContinuum.total Q.fields) hs hh ha
  rw [sharp_iff]
  constructor
  · rintro ⟨hm,H⟩
    refine ⟨hm,(E hm).mp (at_supremum Q hm H),fun ε he => ?_⟩
    by_contra! h
    exact (lt_add_of_pos_right m he).not_ge (H.1 ((E (add_pos hm he)).mpr h))
  · rintro ⟨hm,H,Hε⟩
    refine ⟨hm,IsGreatest.isLUB ⟨(E hm).mpr H,?_⟩⟩
    intro b hb
    by_contra! lt
    obtain ⟨y,hy,hw⟩ := Hε (b-m) (sub_pos.mpr lt)
    rw [add_sub_cancel] at hw
    exact hw.not_ge ((E (hm.trans lt)).mp hb y hy)

def thermalSteps (D : ℕ → ℕ) (Z : ℕ → ℕ → RigidityStep.Table) : Set ℝ :=
  ThermalBridge.thermal D Z

end YMMassGap.Final
