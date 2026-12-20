import ShiftInnovation

/-!
The optimizer in stress-response.md is tested two indices earlier after
translating the odd slab. S n is its score at the original index n+2.
SlabData supplies the finite Gram realizations of these translated trials.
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

theorem response_edge (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (S : ℕ → ℕ × ℕ → ℝ) (data : SlabData (stressPair T D hp v) S)
    {η : ℝ} (he : 0 < η)
    (hit : ∃ᶠ n in atTop, ∃ᶠ j in atTop, ∃ᶠ N in atTop,
      η * (stressPair T D hp v (n+2)).finite (j,N) ≤ S n (j,N)) :
    Edge T (log (1+η)/4) := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  obtain ⟨nn,anti⟩ := measured_order lim.reconstruction ph
  have t := stress_limit hp fixed lim v hv
  let r := log (1+η)/2
  rw [show log (1+η)/4 = r/2 by unfold r; ring]
  apply stress_edge lim.reconstruction lim.trace ph (half_pos (log_pos (by linarith)))
  unfold Drops
  by_contra fail
  push Not at fail
  obtain ⟨n,h,h₀,h₁⟩ := (hit.and_eventually
    (fail.and ((tendsto_add_atTop_nat 1).eventually fail))).exists
  have e : exp r ^ 2 = 1+η := by
    rw [sq, ← exp_add, show r+r = log (1+η) by unfold r; ring, exp_log (by linarith)]
  have l := h₀.trans (mul_lt_mul_of_pos_left h₁ (exp_pos _))
  rw [← mul_assoc, ← sq, e] at l
  let M := measured (label T) lim.reconstruction
  have small : M n - M (n+2) < η * M (n+2) := by unfold M; linarith
  obtain ⟨a,lo,hi⟩ := exists_between small
  have up := StressLimit.eventual (t n) (t (n+2)) (fun q => t (n+2*q))
    (anti (by omega)) (nn n) (fun q => anti (by omega)) (StressBox.estimate (data n)) a lo
  have low := ((t (n+2)).const_mul η).eventually_const_lt hi
  unfold iterated at up low
  rw [eventually_curry_iff] at up low
  obtain ⟨j,hj,hj₁,hj₂⟩ := (h.and_eventually (up.and low)).exists
  obtain ⟨N,hn,hu,hl⟩ := (hj.and_eventually (hj₁.and hj₂)).exists
  exact hl.not_ge (hn.trans hu.le)

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.response_edge
