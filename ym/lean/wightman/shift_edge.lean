import ShiftGlue
import ShiftComplex
import ym_mass_gap.shift.calibration

/-!
# The one shifted partition function theorem

With the published continuum construction as input, a bound on the
single spatially shifted seam suffices. No gluing, identification,
spectral or additional local boundedness hypothesis is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
open YMMassGap.Torus YMMassGap.Shift.Cycle
namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g}
    {run : Construction g} {γ : ℝ} {p : ℕ → ℕ}

theorem cutoff_edge {lat : WilsonData B C} {F : PeriodPointTable C}
    (e : EvenPeriods C) (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit lat F p T) (hγ : 0 < γ)
    (test : Pass (model C e p).R ((model C e p).cost C.haar) γ) :
    Edge T γ :=
  full_edge lim.reconstruction lim.trace lim.vacuumSectors hγ fun k =>
    glued_diagonals e hp fixed lim hγ.le test (gluing e hp lim.adjoints lim.vacuumSectors k)

/-- The rate is a lower bound for the sharp edge on the construction's
own selected phase after its prescribed extra subsequence. -/
theorem seam_edge (r : run.Realizes B) (hγ : 0 < γ) (test : Test run.family γ) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p), (run.refine p h).hierarchy.theory.Axioms ∧
      Edge (run.refine p h).hierarchy γ := by
  obtain ⟨traj,lat,F,fixed,limit⟩ := r
  have e : EvenPeriods run.family :=
    fun p => dvd_trans (by decide : 2 ∣ 4) (traj.periodFour p)
  obtain ⟨p,h,pay⟩ := select run.family e test
  let v := run.refine p h
  have l : ContinuumLimit lat F (p ∘ v.indices) v.hierarchy := limit p h
  exact ⟨p,h,l.reconstruction.axioms,
    cutoff_edge e (h.comp v.increasing) fixed l hγ (pay v.indices)⟩

theorem seam_witness (r : run.Realizes B) (hγ : 0 < γ)
    (bad : ∀ (p : ℕ → ℕ) (h : StrictMono p),
      (run.refine p h).hierarchy.theory.energyMomentum.projection (time ⁻¹' Ioo 0 γ) ≠ 0)
    (A : ℝ) :
    ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      A < exp (γ*(run.family.period p).val) * relative run.family p N := by
  have v : ¬ Test run.family γ := by
    intro test
    obtain ⟨p,h,_,t⟩ := seam_edge r hγ test
    exact bad p h t.1
  unfold Test Pass at v
  push Not at v
  exact v A

theorem tube_edge {δ η A : ℝ} (r : run.Realizes B)
    (hδ : 0 < δ) (hA : 0 < A) (net : η < 4*δ)
    (test : TubeTest run.family δ η A) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p), (run.refine p h).hierarchy.theory.Axioms ∧
      Edge (run.refine p h).hierarchy (4*δ-η) :=
  seam_edge r (sub_pos.mpr net) (test.test r.1 hδ hA)

open YMMassGap.QuantumRigidity.StrippedContinuumCore

/-- Pressure on only the two auxiliary cubes at a fixed physical scale.
The growth and divisibility conditions come from the Wilson trajectory. -/
theorem pressure_test {L : ℕ} (e : EvenPeriods C) (hl : 0 < L)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      ThermalBridge.pressure (table (action g (C.beta N p)) C.haar) (L*den C N) ≤ 151/100000) :
    Test C (log (1900/96)/(2*L)) := by
  let b := model C e id
  have z : Pass b.R (b.cost C.haar) (log (1900/96)/(2*L)) := by
    apply pressure_pass hl (den C)
    refine (test.and_eventually (C.periodStrict.tendsto_atTop.eventually
      (eventually_ge_atTop (6*L)))).mono ?_
    rintro p ⟨a,rp⟩
    refine (a.and_eventually (C.denominatorStrict.tendsto_atTop.eventually
      (eventually_ge_atTop 2000))).mono ?_
    rintro N ⟨s,rn⟩
    have t : 2 * b.t p N = (C.period p).val * den C N := twice C e p N
    have q := Nat.mul_le_mul_right (den C N) rp
    rw [Nat.mul_assoc] at q
    refine ⟨le_trans rn (Nat.le_mul_of_pos_left _ hl),by omega,?_,s⟩
    change 2 * (b.t p N:ℝ) = ((C.period p).val:ℝ) * den C N
    exact_mod_cast t
  rw [show b.cost C.haar = relative C from funext fun p => funext (cost_eq C e id p)] at z
  exact z

theorem pressure_edge {L : ℕ} (r : run.Realizes B) (hl : 0 < L)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      ThermalBridge.pressure (table (action g (run.family.beta N p)) run.family.haar)
        (L*den run.family N) ≤ 151/100000) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p), (run.refine p h).hierarchy.theory.Axioms ∧
      Edge (run.refine p h).hierarchy (log (1900/96)/(2*L)) :=
  seam_edge r (div_pos (log_pos (by norm_num)) (by positivity))
    (pressure_test (fun p => dvd_trans (by decide : 2 ∣ 4) (r.1.periodFour p)) hl test)

end YMMassGap.Shift.OpenAI.TubeWave

#print axioms YMMassGap.Shift.OpenAI.TubeWave.decode_mean
#print axioms YMMassGap.Shift.OpenAI.TubeWave.Covered.ends
#print axioms YMMassGap.Shift.OpenAI.TubeWave.gluing
#print axioms YMMassGap.Shift.OpenAI.TubeWave.cutoff_edge
#print axioms YMMassGap.Shift.OpenAI.TubeWave.seam_edge
#print axioms YMMassGap.Shift.OpenAI.TubeWave.seam_witness
#print axioms YMMassGap.Shift.OpenAI.TubeWave.tube_edge
#print axioms YMMassGap.Shift.OpenAI.TubeWave.pressure_edge
