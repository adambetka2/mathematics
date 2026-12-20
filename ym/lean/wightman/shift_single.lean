import ShiftPacking
import ym_mass_gap.quantum_rigidity.stress_single

/-!
Equation (8) in stress-divergence.md. The translated odd Gram data
and the actual positive fraction are hypotheses. No spatial packing
or translation orbit is required.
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

theorem divergence_edge (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    {a : ℝ} (ha : 0 < a) (hlt : a < 1)
    (hit : StressSingle.CofinalTrial a (fun n => (stressPair T D hp v n).finite)) :
    Edge T (log ((1+a)/(1-a))/4) :=
  packing_edge hp fixed lim v hv ha hlt (StressSingle.cofinal hit)

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.divergence_edge
