import ShiftRealizes
import ym_mass_gap.shift.tube

/-!
# A complex estimate at precisely the Realizes cutoffs

The action includes the trajectory coupling already. Its scalar
parameter b runs from zero to one. The Fourier test on the physical
step moves one denominator, independent of the period index.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson MeasureTheory Filter Set Real

namespace YMMassGap.Shift.OpenAI

variable {g : GaugeGroup} (C : WilsonFamily g)
    {B : Maxwell.Reference g} {run : Construction g}

theorem rightHaar : C.haar.IsMulRightInvariant := by
  let K : TopologicalSpace.PositiveCompacts g.image :=
    ⟨⟨univ, isCompact_univ⟩, by simp⟩
  have eq : Measure.haarMeasure K = C.haar := (Measure.haarMeasure_eq_iff K _).mpr C.probability.measure_univ
  constructor
  intro x
  refine Eq.trans ?_ eq
  apply Eq.symm
  apply (Measure.haarMeasure_eq_iff K _).mpr
  change Measure.map (fun y => y*x) C.haar univ = 1
  rw [Measure.map_apply (measurable_mul_const x) MeasurableSet.univ]
  simp

def couplingCost (p N : ℕ) (b : ℝ) :=
  defect ((action g (C.beta N p)).at b) C.haar (half C p N) (C.denominator N).val

def TubeTest (δ η A : ℝ) :=
  ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    Compensated (couplingCost C p N) (exp (-δ / (C.denominator N).val))
      (exp (-(η*(C.period p).val)) / A)

def PhaseTest (δ : ℝ) :=
  ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    Aligned (couplingCost C p N) (exp (-δ / (C.denominator N).val))

variable {C} {δ η A : ℝ}

theorem TubeTest.test (traj : WilsonTrajectory B C) (hδ : 0 < δ) (hA : 0 < A)
    (u : TubeTest C δ η A) : Test C (4*δ-η) := by
  have he : EvenPeriods C := fun p => dvd_trans (by decide : 2 ∣ 4) (traj.periodFour p)
  let : C.haar.IsMulRightInvariant := rightHaar C
  refine ⟨4*A,u.mono fun p hp => hp.mono fun N hN => ?_⟩
  have hl := twice C he p N
  have hh : 4 ≤ (C.period p * C.denominator N).val :=
    Nat.le_of_dvd (C.period p * C.denominator N).pos (dvd_mul_of_dvd_left (traj.periodFour p) _)
  have size : 2*(half C p N:ℝ) = (C.period p).val * ((C.denominator N).val:ℝ) := by
    exact_mod_cast hl
  have hd : 0 < ((C.denominator N).val:ℝ) := by exact_mod_cast (C.denominator N).pos
  erw [← cost_eq C he id p N]
  exact Tube.calibrated (ν:=C.haar) (h:=(C.denominator N).val) (A:=action g (C.beta N p)) (fun _ => rfl)
    (by omega : 2 ≤ half C p N) hδ hd hA size hN

theorem PhaseTest.test (traj : WilsonTrajectory B C) (hδ : 0 < δ)
    (u : PhaseTest C δ) : Test C (4*δ) := by
  have v : TubeTest C δ 0 1 :=
    u.mono fun p hp => hp.mono fun N hN => by simpa using hN.unit
  simpa using v.test traj hδ zero_lt_one

theorem tube_gap (r : run.Realizes B)
    (localID : ∀ p h, ForRefinement run p h)
    (hδ : 0 < δ) (hA : 0 < A) (net : η < 4*δ)
    (u : TubeTest run.family δ η A) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p), Edge (run.refine p h).hierarchy (4*δ-η) :=
  realized_gap r localID (sub_pos.mpr net) (u.test r.1 hδ hA)

end YMMassGap.Shift.OpenAI

#print axioms YMMassGap.Shift.OpenAI.TubeTest.test
#print axioms YMMassGap.Shift.OpenAI.PhaseTest.test
#print axioms YMMassGap.Shift.OpenAI.tube_gap
