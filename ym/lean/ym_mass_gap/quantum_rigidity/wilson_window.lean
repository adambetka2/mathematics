module

public import ym_mass_gap.quantum_rigidity.wilson_coins

/-!
# Even detector placements on the finite Wilson lattice

Connect the two component readings of Cycle.reading (used by Frame.reading)
to the sign experiment on the same tape. One padding link is kept on the
left and at least one on the right. The entire window uses a single box.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep
open YMMassGap.Shift YMMassGap.Shift.Cycle YMMassGap.WilsonPins
open YMMassGap.WilsonDetector YMMassGap.WilsonCoins
namespace YMMassGap.WilsonWindow

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {t : ℕ} [NeZero t]

theorem even_lead (i d : ℕ) : ⌈((2*i : ℕ):ℝ)/2 * (d:ℝ)⌉₊ = i*d := by
  rw [show ((2*i : ℕ):ℝ)/2 * (d:ℝ) = ((i*d:ℕ):ℝ) by push_cast; ring,Nat.ceil_natCast]

def placed (F : MarkPair G t) (d i : ℕ) : MarkPair G t :=
  fun b => subtract d (Cycle.skip (i*d+1) (F b))

theorem increment (F : MarkPair G t) (d i : ℕ) (b : Bool) (U : Loop G t) :
    placed F d (i+1) b U = placed F d i b (advance d U) := by
  have e (V : Loop G t) : advance ((i+1)*d+1:ℕ) V =
      advance (i*d+1:ℕ) (advance d V) := by
    funext j
    simp only [Cycle.advance,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    congr 1
    ring
  change variation d ((i+1)*d) (F b) U = variation d (i*d) (F b) (advance d U)
  unfold variation
  rw [e,e]
  rfl

theorem fits (F : MarkPair G t) {n : ℕ} (f : ∀ b, Local n (F b))
    (d i : ℕ) (fit : i*d+n+2 ≤ t) (b : Bool) : Local t (placed F d i b) := by
  apply subtract_local
  rw [skip_eq]
  have a : Local (i*d+1+(n+(t-(i*d+1+n)))) (join (i*d+1) 1 (F b)) :=
    (one_local t _).join ((f b).pad _)
  rw [show i*d+1+(n+(t-(i*d+1+n))) = t by omega] at a
  exact a

theorem scale_exists (F : MarkPair G t) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i b U, |placed F d i b U| ≤ M := by
  obtain ⟨B,hB,a⟩ := common_scale F
  refine ⟨B+B,by positivity,?_⟩
  intro i b U
  change |variation d (i*d) (F b) U| ≤ _
  exact (abs_sub _ _).trans (add_le_add (a b _) (a b _))

theorem fair_sign (F : MarkPair G t) (d i : ℕ) (M : ℝ) (b c : Bool) :
    mean ν A (toss c M (placed F d i b)) = 1/2 :=
  fair ν A c M d _

def stackValue (F : MarkPair G t) (n d i j : ℕ) :=
  (stack ν A t d).reading t (marked ν A n (F false)) (i*d) j +
  (stack ν A t d).reading t (marked ν A n (F true)) (i*d) j

theorem stack_eq (F : MarkPair G t) {n : ℕ} (hn : 0 < n) (f : ∀ b, Local n (F b))
    (d i j : ℕ) (len : i*d+j+n+2 = t) :
    stackValue ν A F n d i j = WilsonDetector.reading ν A (placed F d i) := by
  unfold stackValue
  rw [Cycle.reading ν A d hn len (f false),Cycle.reading ν A d hn len (f true),add_comm]
  rfl

def observed (F : MarkPair G t) (d : ℕ) (M : ℝ) (i : ℕ) :=
  (signCorr ν A M (placed F d i true) + signCorr ν A M (placed F d i false))/2

theorem finite_window (F : MarkPair G t) {n : ℕ} (hn : 0 < n)
    (f : ∀ b, Local n (F b)) (d m : ℕ) (fit : (m+1)*d+n+2 ≤ t)
    {w M : ℝ} (hw : 0 ≤ w) (hm : 0 < M)
    (drop : w * observed ν A F d M (m+1) ≤ observed ν A F d M m)
    (i : ℕ) (hi : i ≤ m) (j k : ℕ) (a : i*d+j+n+2=t) (b : (i+1)*d+k+n+2=t) :
    w * stackValue ν A F n d (i+1) k ≤ stackValue ν A F n d i j := by
  have loc (l : ℕ) (hl : l ≤ m+1) := fits F f d l
    (by have := Nat.mul_le_mul_right d hl; omega)
  unfold observed at drop
  rw [public_component ν A M _ (loc _ le_rfl),
    public_component ν A M _ (loc m (by omega))] at drop
  rw [stack_eq ν A F hn f _ _ _ a,stack_eq ν A F hn f _ _ _ b]
  exact backward ν A (placed F d) m d loc (fun l _ => increment F d l) hw hm drop i hi

end YMMassGap.WilsonWindow
