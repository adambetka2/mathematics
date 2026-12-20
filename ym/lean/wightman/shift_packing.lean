import ShiftStress
import ym_mass_gap.quantum_rigidity.stress_packing_edge

/-!
Sharp edge from packed odd probes, stress-packing.md (2). The success
predicate packages the projection, variance and translated finite Gram
data. The stress readings and their limits are those of this realization.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
namespace YMMassGap.Shift.OpenAI.Ward
open TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g} {D : WilsonData B C} {p : ℕ → ℕ}
    {F : PeriodPointTable C}

theorem packing_edge (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    {a : ℝ} (ha : 0 < a) (hlt : a < 1)
    (hit : StressPacking.Cofinal a (fun n => (stressPair T D hp v n).finite)) :
    Edge T (log ((1+a)/(1-a))/4) := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  obtain ⟨nn,anti⟩ := measured_order lim.reconstruction ph
  have pos := log_pos ((one_lt_div (sub_pos.mpr hlt)).mpr (by linarith : 1-a < 1+a))
  rw [show log ((1+a)/(1-a))/4 = log ((1+a)/(1-a))/2/2 by ring]
  exact stress_edge lim.reconstruction lim.trace ph (half_pos pos)
    (StressPacking.drops ha hlt nn anti (stress_limit hp fixed lim v hv) hit)

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.packing_edge
