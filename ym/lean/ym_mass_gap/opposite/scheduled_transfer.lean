module

public import ym_mass_gap.opposite.selection
public import ym_mass_gap.opposite.schedule

/-! Spectral conclusion from an explicit sequence of Wilson measurements. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real
open YMMassGap.QuantumRigidity.StrippedContinuumCore

namespace YMMassGap.Opposite.Schedule

theorem physical {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Affordable (b p k) (A*D k))) :
    Recurrent (fun p k => 2000 ≤ A*D k ∧ PassAngles (b p k) (A*D k)) := by
  intro p₀
  obtain ⟨p,hp,w⟩ := cal p₀
  refine ⟨p,hp,fun k₀ => ?_⟩
  obtain ⟨k,hk,h,paid⟩ := w k₀
  exact ⟨k,hk,h,pass paid⟩

theorem scheduled_transfer (C : StrippedContinuum) {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Affordable (b p k) (A*D k)))
    (train : Moments.TrainMatch C A D (Moments.wilson b))
    (link : Subsingleton C.Character → Moments.PeriodicMatch C.spec A D (Moments.wilson b)) :
    Subsingleton C.Character ∧ C.spec.proj (Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 ∧
      ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
        IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧ C.spec.proj (Ioo 0 m) = 0 :=
  Moments.combined C a (Moments.ready_recurrent (physical cal)) train link

end YMMassGap.Opposite.Schedule

namespace YMMassGap.Opposite.Moments
open MeasureTheory Torus

theorem ready_pressure {A : ℕ} {D : ℕ → ℕ} {Z : ℕ → ℕ → RigidityStep.Table}
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧
      ThermalBridge.pressure (Z p k) (A*D k) ≤ 151/100000)) :
    Recurrent (fun p k => 2000 ≤ A*D k ∧ Ready (Z p k) (A*D k)) := by
  intro p₀
  obtain ⟨p,hp,w⟩ := cal p₀
  refine ⟨p,hp,fun k₀ => ?_⟩
  obtain ⟨k,hk,h,small⟩ := w k₀
  exact ⟨k,hk,h,fun H => (pressure_threshold_1900 H (by omega) small).trans (by norm_num)⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

theorem ready_loss {A : ℕ} {D : ℕ → ℕ} {B : ℕ → ℕ → Action G}
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧
      loss (B p k) ν (A*D k) ≤ 101/100000)) :
    Recurrent (fun p k => 2000 ≤ A*D k ∧ Ready (table (B p k) ν) (A*D k)) := by
  intro p₀
  obtain ⟨p,hp,w⟩ := cal p₀
  refine ⟨p,hp,fun k₀ => ?_⟩
  obtain ⟨k,hk,h,small⟩ := w k₀
  exact ⟨k,hk,h,fun H => small_excess H (by omega) small⟩

theorem resolved_transfer [ν.IsMulLeftInvariant] (C : StrippedContinuum) {A : ℕ}
    {D : ℕ → ℕ} {B : ℕ → ℕ → Action G} (a : 0 < A)
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Resolved (B p k) ν (A*D k)))
    (train : TrainMatch C A D (fun p k => table (B p k) ν))
    (link : Subsingleton C.Character → PeriodicMatch C.spec A D (fun p k => table (B p k) ν)) :
    Subsingleton C.Character ∧ C.spec.proj (Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 ∧
      ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
        IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧ C.spec.proj (Ioo 0 m) = 0 := by
  refine combined C a (ready_loss ?_) train link
  intro p₀
  obtain ⟨p,hp,w⟩ := cal p₀
  refine ⟨p,hp,fun k₀ => ?_⟩
  obtain ⟨k,hk,h,small⟩ := w k₀
  exact ⟨k,hk,h,(loss_of_resolved (by omega) small).trans (by norm_num)⟩

end YMMassGap.Opposite.Moments
