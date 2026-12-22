module

public import MassGap.Shared.Target
public import MassGap.AxisContinuum
public import MassGap.SelfRotor

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.Final

variable {g : Gauge} {R : Reference g} (Q : Theory R)

open scoped YMMassGap.AxisContinuum RealInnerProductSpace

theorem from_shear (F : AxisContinuum.Family Q) {d : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j)
    (test : ∀ j, ∀ x y : Q.H, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ a : ℕ → ℝ, SelfRotor.Seen a ⟪y,F.K j x⟫ ∧ ∃ᶠ n in atTop, |a n| ≤ d j)
    (mean : Axis.SmallMean d) :
    ∃ᶠ j : ℕ in atTop, ∃ m : ℝ, AtMass Q m ∧ F.s₀ / 2^j / 2 ≤ m := by
  have hm : Axis.SmallMean (fun j => ‖F.K j‖) :=
    mean.mono fun _ h => (Finset.sum_le_sum
      (fun j _ => SelfRotor.odd_bound (hd j) (test j))).trans h
  exact (F.of_mean hm).mono fun _ h => lower_bound Q h.1

theorem from_returns {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0, SelfRotor.Matches (K u t)
      (SelfRotor.diag Q.sector (Q.sector.center (A u)) t))
    (hr : ∀ u ∈ U, ∃ d > 0, SelfRotor.Drops (K u) d) :
    ∃! m : ℝ, AtMass Q m :=
  (unique_mass Q).mp (SelfRotor.massive_of_returns Q hc ht hu hm hr)

end YMMassGap.Final
