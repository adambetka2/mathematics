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

theorem from_refinement {C : ℕ → RigidityStep.Cutoff} {τ : ℝ}
    (scale : RigidityStep.Scaling Q C τ) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / τ ≤ m :=
  lower_bound Q (Q.sector.gap_iff_open.mp (RigidityStep.continuum Q C τ scale))

theorem from_three_times {C : ℕ → RigidityStep.Cutoff} {s τ : ℝ}
    {B : ∀ i, Q.H → (C i).Probe}
    (scale : RigidityStep.ThreeTimes Q.sector C s τ (probes Q) B) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / τ ≤ m :=
  lower_bound Q (RigidityStep.of_differences Q.sector C s τ
    (AxisContinuum.total Q.fields) scale.start.le scale.time
    fun y hy => ⟨_,scale.matchings y hy⟩)

theorem from_periods {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (test : ∀ y ∈ probes Q, Periods.Linked (Periods.loss Q.sector y h s)
      (Periods.loss Q.sector y h (s+h))) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / h ≤ m :=
  lower_bound Q (Periods.fixed Q.sector (AxisContinuum.total Q.fields) hs hh test)

theorem from_periodic {τ : ℝ} (ht : 0 < τ) (h : Periodic.Words Q τ) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / τ ≤ m :=
  lower_bound Q (Periodic.gap Q ht h)

theorem from_mixture {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {a : A} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H)) {h : ℝ} (hh : 0 < h)
    (test : ∀ y ∈ P, Periods.Selected Q.sector μ a (Q.sector.center y) h) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / h ≤ m :=
  lower_bound Q (Periods.selected_gap Q.sector hd hh test)

def thermalSteps (D : ℕ → ℕ) (Z : ℕ → ℕ → RigidityStep.Table) : Set ℝ :=
  ThermalBridge.thermal D Z

theorem thermal_floor {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {a : A} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ℕ → ℕ → RigidityStep.Table}
    (good : (thermalSteps D Z).Nonempty)
    (link : ∀ h ∈ thermalSteps D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h) :
    0 < sInf (thermalSteps D Z) ∧
      ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / sInf (thermalSteps D Z) ≤ m := by
  obtain ⟨b,hb⟩ := good
  obtain ⟨v,hv,_⟩ := from_mixture Q hd hb.1 (link b hb)
  have hlo : Real.log (125/98) / v ≤ sInf (thermalSteps D Z) := by
    refine le_csInf ⟨b,hb⟩ ?_
    intro h hh
    obtain ⟨w,hw,he⟩ := from_mixture Q hd hh.1 (link h hh)
    have eq := ((sharp_iff Q).mp hw).2.unique ((sharp_iff Q).mp hv).2
    rw [eq] at he
    rw [div_le_iff₀ hv.1,mul_comm]
    exact (div_le_iff₀ hh.1).mp he
  have hp := lt_of_lt_of_le (div_pos (Real.log_pos (by norm_num)) hv.1) hlo
  refine ⟨hp,v,hv,?_⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ hv.1).mp hlo

end YMMassGap.Final
