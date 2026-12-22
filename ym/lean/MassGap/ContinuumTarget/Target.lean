module

public import MassGap.ContinuumTarget.ShortDistance
public import MassGap.ContinuumTarget.Spectrum
public import MassGap.ContinuumTarget.Category

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace YMMassGap.ContinuumTarget
variable {g : Gauge}

structure Theory (R : Reference g) where
  H : Type
  [normed : NormedAddCommGroup H]
  [hilbert : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  sector : Sector H
  fields : Fields g sector
  stress : Stress fields
  trace_law : stress.TraceLaw
  ultraviolet : UVMatch R fields
  expansion : OPE R fields

attribute [instance] Theory.normed Theory.hilbert Theory.complete

variable {R : Reference g}

def Theory.Massive (Q : Theory R) : Prop :=
  (∃ Δ, Q.sector.OpenGap Δ) ∧
  ∃ m : ℝ, 0 < m ∧ IsLUB {a | Q.sector.OpenGap a} m

def YangMills4D (R : Reference g) : Prop := ∃ Q : Theory R, Q.Massive

def AllGroups (tables : (g : Gauge) → Reference g) : Prop :=
  Nonempty Gauge ∧ ∀ g : Gauge, YangMills4D (tables g)

namespace Theory

theorem massive_iff (Q : Theory R) : Q.Massive ↔ ∃ Δ, Q.sector.HasGap Δ := by
  refine ⟨fun h => ?_,fun ⟨Δ,h⟩ => ⟨⟨Δ,Q.sector.gap_iff_open.mp h⟩,?_⟩⟩
  · obtain ⟨Δ,hΔ⟩ := h.1
    exact ⟨Δ,Q.sector.gap_iff_open.mpr hΔ⟩
  · simp_rw [← Q.sector.gap_iff_open]
    exact Q.fields.positive_finite_mass h

theorem massive_iff_decay (Q : Theory R) : Q.Massive ↔ ∃ Δ, Q.sector.Decay Δ := by
  simp_rw [Q.massive_iff,Q.sector.gap_iff_decay]

theorem massive_iff_words (Q : Theory R) :
    Q.Massive ↔ ∃ Δ : ℝ, 0 < Δ ∧ ∀ n B f,
      Q.sector.Sparse (Q.sector.center (word Q.fields.Φ n B f Q.fields.vacuum : Q.H)) Δ := by
  simp_rw [Q.massive_iff,Q.fields.gap_iff_words]

theorem massive_iff_nonmeagre (Q : Theory R) {E : Type*} [TopologicalSpace E]
    [BaireSpace E] [Nonempty E] {A : E → Q.H} (hA : Continuous A) (ht : LocallyTotal A) :
    Q.Massive ↔ ¬ IsMeagre {u | ∃ Δ : ℝ, 0 < Δ ∧
      Q.sector.Sparse (Q.sector.center (A u)) Δ} :=
  Q.massive_iff.trans (Q.sector.gap_iff_nonmeagre hA ht)

theorem of_gap (Q : Theory R) {Δ : ℝ} (h : Q.sector.HasGap Δ) : YangMills4D R :=
  ⟨Q,Q.massive_iff.mpr ⟨Δ,h⟩⟩

end Theory
end YMMassGap.ContinuumTarget
