module

public import ym_mass_gap.continuum_bridge.one_frame
public import ym_mass_gap.quantum_rigidity.individual_budgets

/-! The full continuum target with spectral input in just one frame.
The local fields, stress and short-distance prescriptions are unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology YMMassGap.ContinuumTarget
open YMMassGap.QuantumRigidity.ReciprocalRigidity

namespace YMMassGap.ContinuumBridge

variable {g : Gauge} {R : Reference g}

structure RealTimeModel (R : Reference g) where
  H : Type
  [normed : NormedAddCommGroup H]
  [hilbert : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  D : OneFrame H
  Ω : H
  unit : ‖Ω‖ = 1
  invariant : ∀ a, D.U a Ω = Ω
  unique : ∀ x, (∀ a, D.U a x = x) → x = inner ℂ Ω x • Ω
  fields : Fields g (D.toTranslations.toSector unit invariant unique)
  stress : Stress fields
  trace_limit : ∀ f h : Test, HasCompactSupport f → HasCompactSupport h → Spacelike f h →
    Tendsto (fun r : ℝ => (r : ℂ)^8 * (Real.log r⁻¹ : ℂ)^2 *
      stress.connected (shrink 0 r f) (shrink 0 r h)) (𝓝[>] 0) (𝓝 (Stress.leading g f h))
  ultraviolet : UVMatch R fields
  expansion : OPE R fields

attribute [instance] RealTimeModel.normed RealTimeModel.hilbert RealTimeModel.complete

def RealTimeModel.toTheory (M : RealTimeModel R) : Theory R where
  H := M.H
  sector := M.D.toTranslations.toSector M.unit M.invariant M.unique
  fields := M.fields
  stress := M.stress
  trace_law := M.stress.traceLaw_of_asymptotic M.trace_limit
  ultraviolet := M.ultraviolet
  expansion := M.expansion

/-- Only the behavior of the Euclidean operators at negative times can
differ after reconstruction. Fields use the same vacuum and translations. -/
def RealTimeModel.ofTheory (Q : Theory R) : RealTimeModel R where
  H := Q.H
  D := OneFrame.ofFields Q.fields
  Ω := Q.sector.Ω
  unit := Q.sector.unit
  invariant := Q.sector.u_vac
  unique := fun _ h => AxisContinuum.vacuum_line (S := Q.sector) fun t => h (AxisContinuum.time t)
  fields := { Q.fields with }
  stress := { Q.stress with }
  trace_limit := Q.trace_law.2
  ultraviolet := Q.ultraviolet
  expansion := Q.expansion

theorem RealTimeModel.atMass_iff (Q : Theory R) (m : ℝ) :
    Final.AtMass (RealTimeModel.ofTheory Q).toTheory m ↔ Final.AtMass Q m := by
  have he : (ofTheory Q).toTheory.sector.law = Q.sector.law := OneFrame.law_eq Q.fields
  unfold Final.AtMass
  rw [he]
  rfl

theorem problem_iff_real_time (tables : (g : Gauge) → Reference g) :
    Final.Problem tables ↔ ∀ g : Gauge, ∃ M : RealTimeModel (tables g),
      ¬ IsMeagre {x : M.H | IndividualBudget M.toTheory.sector x} := by
  rw [Final.Problem, and_iff_right nonempty_gauge]
  refine forall_congr' fun _ => ⟨?_, fun ⟨M, h⟩ =>
    ⟨M.toTheory, (mass_iff_individual_budgets M.toTheory).mpr h⟩⟩
  rintro ⟨Q,h⟩
  refine ⟨RealTimeModel.ofTheory Q, (mass_iff_individual_budgets (RealTimeModel.ofTheory Q).toTheory).mp ?_⟩
  exact (existsUnique_congr (RealTimeModel.atMass_iff Q)).mpr h

end YMMassGap.ContinuumBridge
