import ShiftStress
import ym_mass_gap.quantum_rigidity.stress_box

/-!
The varying-slab criterion (stress-innovation.md §1). The finite Gram
realizations and their pairing with the trial are explicit hypotheses.
All three diagonal limits are obtained from the upstream stress theorem.
The final two-step argument only uses the product of successive ratios.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
namespace YMMassGap.Shift.OpenAI.Ward
open TubeWave StressLimit StressBox

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g} {D : WilsonData B C} {p : ℕ → ℕ}
    {F : PeriodPointTable C}

def SlabData (b : ℕ → Formula C p) (S : ℕ → ℕ × ℕ → ℝ) : Prop :=
  ∀ n K : ℕ, 0 < K → ∀ᶠ i in iterated, S n i = 0 ∨
    Witness K (K^2) ((b n).finite i) ((b (n+2)).finite i)
      ((b (n+2*K^2)).finite i) (S n i)

theorem slab_limsup (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (S : ℕ → ℕ × ℕ → ℝ) (pos : ∀ n i, 0 ≤ S n i)
    (data : SlabData (stressPair T D hp v) S) (n : ℕ) :
    limsup (fun j => limsup (fun N => S n (j,N)) atTop) atTop ≤
      measured (label T) lim.reconstruction n - measured (label T) lim.reconstruction (n+2) := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  obtain ⟨nn,anti⟩ := measured_order lim.reconstruction ph
  have t := stress_limit hp fixed lim v hv
  exact nested (t n) (t (n+2)) (fun q => t (n+2*q))
    (anti (by omega)) (nn n) (fun q => anti (by omega)) (estimate (data n)) (pos n)

theorem slab_edge (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (S : ℕ → ℕ × ℕ → ℝ) (data : SlabData (stressPair T D hp v) S)
    {ε : ℝ} (he : 0 < ε) (hlt : ε < 1)
    (hit : ∃ᶠ n in atTop, ∃ᶠ i in iterated, ε * (stressPair T D hp v n).finite i ≤ S n i) :
    Edge T (-log (1-ε)/4) := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  obtain ⟨nn,anti⟩ := measured_order lim.reconstruction ph
  have t := stress_limit hp fixed lim v hv
  rw [show -log (1-ε)/4 = StressLimit.rate ε/2 by unfold StressLimit.rate; ring]
  apply stress_edge lim.reconstruction lim.trace ph (rate_pos he hlt)
  unfold Drops
  by_contra fail
  push Not at fail
  obtain ⟨n,h,h₀,h₁⟩ := (hit.and_eventually
    (fail.and ((tendsto_add_atTop_nat 1).eventually fail))).exists
  have d := StressLimit.drop (t n) (t (n+2)) (fun q => t (n+2*q))
    (anti (by omega)) (nn n) (fun q => anti (by omega)) (estimate (data n)) h
  have r : exp (StressLimit.rate ε)^2 = (1-ε)⁻¹ := by
    rw [sq, ← exp_add, show StressLimit.rate ε + StressLimit.rate ε = -log (1-ε) by unfold StressLimit.rate; ring,
      exp_neg, exp_log (by linarith)]
  have l := h₀.trans (mul_lt_mul_of_pos_left h₁ (exp_pos _))
  rw [← mul_assoc, ← sq, r, lt_inv_mul_iff₀ (by linarith : 0 < 1-ε)] at l
  exact l.not_ge d

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.slab_limsup
#print axioms YMMassGap.Shift.OpenAI.Ward.slab_edge
