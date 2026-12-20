import ShiftRegister
import ym_mass_gap.quantum_rigidity.wilson_window

/-!
Moving sign comparisons for the actual stress mark (shift-bits.md §3).
Only the fixed pair of indices K and K+1 needs the quartet identification.
The last comparison can move arbitrarily far on each finite box.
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

abbrev mark (T : Hierarchy C) (D : WilsonData B C) (e : EvenPeriods C)
    (p : ℕ → ℕ) (v : Fin 1 → C.Token) (u : ℕ × ℕ) :=
  fun b => (originPin (T:=T) (label T)).frame.component v e p D b u

def atHeight (T : Hierarchy C) (D : WilsonData B C) (e : EvenPeriods C)
    (p : ℕ → ℕ) (v : Fin 1 → C.Token) (u : ℕ × ℕ) (i : ℕ) :=
  let := nz e p u
  WilsonDetector.reading C.haar (action g (coupling C p u))
    (placed (mark T D e p v u) (den C u.2) i)

theorem identify (T : Hierarchy C) (D : WilsonData B C) (e : EvenPeriods C)
    (hp : StrictMono p) (v : Fin 1 → C.Token) (i : ℕ) :
    ∀ᶠ u in iterated, atHeight T D e p v u i = (stressPair T D hp v (2*i)).finite u := by
  let O := originPin (T:=T) (label T)
  filter_upwards [O.frame.quartet_exact (e:=e) v D hp O.positive (2*i)] with u h
  let := nz e p u
  let s := den C u.2
  let L := placed (mark T D e p v u) s i
  have both (b : Bool) := (L b).continuous.mul ((L b).continuous.comp (back_cont 0))
  refine Eq.trans ?_ h.2
  unfold atHeight WilsonDetector.reading
  rw [add_comm]
  refine (expect_add e p u (both false) (both true)).symm.trans ?_
  refine congrArg (expectation e p u) ?_
  funext U
  have one : (Length.whole C 1).steps u.2 = s := one_mul _
  have zero : (Length.whole C 0).steps u.2 = 0 := zero_mul _
  have lead : (Length.lead C (2*i)).pad.steps u.2 = i*s+1 :=
    congrArg (· + 1) (even_lead i s)
  have id0 (V : Reel C p u) : Cycle.translate 0 V = V := by
    funext j
    simp [Cycle.translate,Cycle.act,sideMove,roll,Equiv.Perm.one_def]
    rfl
  simp only [Frame.squared,Frame.image,Film.os,Film.slide,Film.delay,Pi.mul_apply,Pi.sub_apply,
    one,zero,id0,lead]
  exact Frame.pair_square _ _ _ _

/-- The box may choose its own separation and sign scale. Both components
share that scale. The fit includes both padding links and a width of two
physical units for the stress insertion at time one. -/
def SignWindows (T : Hierarchy C) (D : WilsonData B C) (e : EvenPeriods C)
    (p : ℕ → ℕ) (v : Fin 1 → C.Token) (γ : ℝ) : Prop :=
  ∀ K : ℕ, ∃ᶠ u in iterated,
    let := nz e p u
    let d := den C u.2
    let f := mark T D e p v u
    ∃ m : ℕ, K ≤ m ∧ (m+1)*d+2*d+2 ≤ ticks C p u ∧
      ∃ M : ℝ, 0 < M ∧ (∀ i b U, |placed f d i b U| ≤ M) ∧
      let I := observed C.haar (action g (coupling C p u)) f d M
      exp (2*γ) * I (m+1) ≤ I m

theorem window_drops (e : EvenPeriods C) (hp : StrictMono p)
    (v : Fin 1 → C.Token) (test : SignWindows T D e p v γ) :
    FiniteDrops γ (stressPair T D hp v) := by
  let O := originPin (T:=T) (label T)
  have inside : O.frame.Inside 0 (Length.whole C 2).unit := by
    intro i
    rw [O.frame_time]
    change (1 : ℝ) ∈ Ioo 0 ((2:ℕ):ℝ)
    norm_num
  have loc := O.frame.component_local (p:=p) (e:=e) v D inside
  by_contra fail
  unfold FiniteDrops at fail
  push Not at fail
  obtain ⟨K,hK⟩ := eventually_atTop.1 fail
  obtain ⟨u,win,h₀,h₁,l₀,l₁,lo,hi⟩ := ((test K).and_eventually
    ((identify T D e hp v K).and ((identify T D e hp v (K+1)).and
      ((loc false).and ((loc true).and
        ((hK (2*K) (by omega)).and (hK (2*K+1) (by omega)))))))).exists
  let := nz e p u
  let d := den C u.2
  let f := mark T D e p v u
  let A := action g (coupling C p u)
  obtain ⟨m,hm,fit,M,hM,_,drop⟩ := win
  have localF (b : Bool) : Local (2*d) (f b) := by
    cases b
    · exact l₀
    · exact l₁
  have valid (i : ℕ) (h : i ≤ m+1) := fits f localF d i (by
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right d h) _) _) fit)
  change exp (2*γ) * observed C.haar A f d M (m+1) ≤ observed C.haar A f d M m at drop
  unfold observed at drop
  rw [WilsonCoins.public_component C.haar A M _ (valid _ le_rfl),
    WilsonCoins.public_component C.haar A M _ (valid m (by omega))] at drop
  have r : exp (2*γ) * atHeight T D e p v u (K+1) ≤ atHeight T D e p v u K :=
    WilsonDetector.backward C.haar A (placed f d) m d valid (fun i _ => increment f d i)
      (exp_pos _).le hM drop K hm
  rw [h₀,h₁,show 2*(K+1) = 2*K+1+1 by omega, two_mul γ, exp_add] at r
  linarith only [lo, mul_lt_mul_of_pos_left hi (exp_pos γ), r]

theorem sign_edge (e : EvenPeriods C) (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T) (hg : 0 < γ)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (test : SignWindows T D e p v γ) : Edge T (γ/2) :=
  finite_stress_edge hp fixed lim hg v hv (window_drops e hp v test)

end YMMassGap.Shift.OpenAI.Register

#print axioms YMMassGap.Shift.OpenAI.Register.identify
#print axioms YMMassGap.Shift.OpenAI.Register.window_drops
#print axioms YMMassGap.Shift.OpenAI.Register.sign_edge
