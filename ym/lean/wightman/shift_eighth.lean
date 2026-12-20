import ShiftWindow

/-!
The proposed m = floor(R/8) test of shift-bits.md §3. Choose a valid
scale using compactness on each box. The remaining hypothesis is only
the comparison of two sign correlations on an iterated cofinal family.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open YMMassGap.Torus YMMassGap.Shift.Cycle YMMassGap.WilsonWindow
namespace YMMassGap.Shift.OpenAI.Register
open TubeWave Ward

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {γ : ℝ}
    {B : Maxwell.Reference g} {D : WilsonData B C} {p : ℕ → ℕ}
    {F : PeriodPointTable C}

def eighth (C : WilsonFamily g) (p : ℕ → ℕ) (u : ℕ × ℕ) :=
  (C.period (p u.1)).val / 8

theorem eighth_fits (e : EvenPeriods C) (hp : StrictMono p) (K : ℕ) :
    ∀ᶠ u in iterated, K ≤ eighth C p u ∧
      (eighth C p u+1)*den C u.2 + 2*den C u.2 + 2 ≤ ticks C p u := by
  have h : Tendsto (fun i => (C.period (p i)).val) atTop atTop :=
    (C.periodStrict.comp hp).tendsto_atTop
  rw [iterated,eventually_curry_iff]
  filter_upwards [h.eventually (eventually_ge_atTop (8*K+16))] with i hi
  refine Eventually.of_forall fun N => ?_
  change 8*K+16 ≤ (C.period (p i)).val at hi
  have t : 2 * ticks C p (i,N) = (C.period (p i)).val * den C N := twice C e (p i) N
  have a : 2*(eighth C p (i,N)+1)+8 ≤ (C.period (p i)).val := by
    unfold eighth
    dsimp
    omega
  have d : 0 < den C N := (C.denominator N).pos
  have b := Nat.mul_le_mul_right (den C N) a
  rw [Nat.add_mul, Nat.mul_assoc, ← t] at b
  constructor
  · unfold eighth
    dsimp
    omega
  · omega

def signAt (T : Hierarchy C) (D : WilsonData B C) (e : EvenPeriods C)
    (p : ℕ → ℕ) (v : Fin 1 → C.Token) (u : ℕ × ℕ) (i : ℕ) :=
  let := nz e p u
  let f := mark T D e p v u
  let d := den C u.2
  observed C.haar (action g (coupling C p u)) f d (scale_exists f d).choose i

theorem eighth_edge (e : EvenPeriods C) (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T) (hg : 0 < γ)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (test : ∃ᶠ u in iterated, exp (2*γ) * signAt T D e p v u (eighth C p u+1) ≤
      signAt T D e p v u (eighth C p u)) : Edge T (γ/2) := by
  apply sign_edge e hp fixed lim hg v hv
  intro K
  apply (test.and_eventually (eighth_fits e hp K)).mono
  rintro u ⟨drop,hk,fit⟩
  let := nz e p u
  have s := scale_exists (mark T D e p v u) (den C u.2)
  exact ⟨eighth C p u,hk,fit,s.choose,s.choose_spec.1,s.choose_spec.2,drop⟩

end YMMassGap.Shift.OpenAI.Register

#print axioms YMMassGap.Shift.OpenAI.Register.eighth_fits
#print axioms YMMassGap.Shift.OpenAI.Register.eighth_edge
