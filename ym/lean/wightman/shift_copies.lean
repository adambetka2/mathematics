import ShiftAccount

/-!
# All fixed endpoint moments are ordinary separated correlations

The repetitions alternate a marked slab and its reflection.
Their limiting time supports lie in adjacent open intervals.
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
    {p : ℕ → ℕ} {m n : ℕ} {D : WilsonData B C}
    {e : EvenPeriods C}

namespace Frame

variable {f : Frame C n} {k : Frame C m} {a b c : ℝ}

theorem Inside.before (h : f.Inside a b) (j : k.Inside b c) : f.Before k :=
  fun i r => (h i).2.trans (j r).1

theorem Inside.append (h : f.Inside a b) (j : k.Inside b c) (ab : a < b) (bc : b < c) :
    (f.append k (h.before j)).Inside a c := by
  intro i
  induction i using Fin.addCases with
  | left i => simp only [Frame.append,Fin.append_left]; exact ⟨(h i).1,(h i).2.trans bc⟩
  | right i => simp only [Frame.append,Fin.append_right]; exact ⟨ab.trans (j i).1,(j i).2⟩

theorem Inside.turn (h : f.Inside a b) : f.turn.Inside (-b) (-a) := by
  intro i
  simp only [Frame.turn,Track.turn,time,WithLp.ofLp_toLp,ite_true]
  exact ⟨neg_lt_neg (h i.rev).2,neg_lt_neg (h i.rev).1⟩

theorem Inside.later (h : f.Inside a b) (d : Length C) :
    (f.later d).Inside (a+d.unit) (b+d.unit) := by
  intro i
  have t : time ((f.later d).x i).z = time (f.x i).z + d.unit := by
    simp [Frame.later,Track.addTime,time,clock]
  rw [t]
  exact ⟨add_lt_add_left (h i).1 _,add_lt_add_left (h i).2 _⟩

theorem Inside.mirror {d : Length C} (h : f.Inside 0 d.unit) :
    (f.turn.later d).Inside 0 d.unit := by simpa using h.turn.later d

end Frame

abbrev RealMark (C : WilsonFamily g) (p : ℕ → ℕ) :=
  ∀ u, Observable g.image (ticks C p u)

def filmed (F : RealMark C p) : Film C p := fun u U => (F u U:ℂ)

def revMark (e : EvenPeriods C) (F : RealMark C p) (d : Length C) : RealMark C p :=
  fun u => let := nz e p u; Cycle.reverse (d.steps u.2) (F u)

def doubleMark (e : EvenPeriods C) (F : RealMark C p) (d : Length C) : RealMark C p :=
  fun u => Cycle.join (d.steps u.2) (F u) (revMark e F d u)

theorem Poly.rev {F : RealMark C p} {f : Frame C n} (h : Poly e p f (filmed F))
    (D : WilsonData B C) (d : Length C) :
    Poly e p (f.turn.later d) (filmed (revMark e F d)) := by
  apply ((h.os D).delay D d).congr
  exact Eventually.of_forall fun u => funext fun U => by
    let := nz e p u
    simp [Film.delay,Film.os,filmed,revMark,Cycle.reverse,back_advance]

def onTape (e : EvenPeriods C) (p : ℕ → ℕ) (u : ℕ × ℕ) (m : ℕ)
    (F : Observable g.image (ticks C p u)) : Sheet (OpenAI.side C p u) :=
  let := nz e p u
  marked C.haar (action g (coupling C p u)) m F

def Covered (e : EvenPeriods C) (W : Placed C p) : Prop :=
  ∃ (F : RealMark C p) (d : Length C) (n : ℕ) (f : Frame C n),
    0 < d.unit ∧ f.Inside 0 d.unit ∧ Poly e p f (filmed F) ∧
    ∀ᶠ u in iterated, W.width u = d.steps u.2 ∧ 0 < d.steps u.2 ∧
      Local (d.steps u.2) (F u) ∧ W.ker u = onTape e p u (d.steps u.2) (F u)

namespace Covered

variable {W : Placed C p}

theorem mirror (h : Covered e W) (D : WilsonData B C) (hp : StrictMono p) :
    Covered e W.mirror := by
  obtain ⟨F,d,n,f,pos,i,a,b⟩ := h
  refine ⟨revMark e F d,d,n,_,pos,i.mirror,a.rev D d,?_⟩
  filter_upwards [b,d.small hp e] with u hu small
  obtain ⟨w,z,loc,eq⟩ := hu
  let := nz e p u
  refine ⟨w,z,loc.back,?_⟩
  change Sheet.flip (W.ker u) = _
  rw [eq]
  exact (marked_reverse C.haar _ z (by omega) (F u)).symm

theorem pad (h : Covered e W) (hp : StrictMono p) : Covered e W.pad := by
  obtain ⟨F,d,n,f,pos,i,a,b⟩ := h
  refine ⟨F,d.pad,n,f,pos,i,a,?_⟩
  filter_upwards [b,d.pad.small hp e] with u hu small
  obtain ⟨w,z,loc,eq⟩ := hu
  let := nz e p u
  refine ⟨congrArg (· + 1) w,Nat.succ_pos _,loc.pad 1,?_⟩
  change d.steps u.2 + 1 < _ at small
  change Sheet.glue (Shift.slices C.haar _) (W.ker u) ((slabs C p u).P 1) = _
  rw [eq]
  exact (marked_after C.haar _ z (show 0 < 1 by decide) (by omega) loc).symm

theorem double (h : Covered e W) (D : WilsonData B C) (hp : StrictMono p) :
    Covered e W.double := by
  obtain ⟨F,d,n,f,pos,i,a,b⟩ := h
  have j : ((f.turn.later d).later d).Inside d.unit (d.unit+d.unit) := by
    simpa only [zero_add] using i.mirror.later d
  have r := i.append j pos (lt_add_of_pos_right _ pos)
  refine ⟨doubleMark e F d,d.double,n+n,f.append _ (i.before j),mul_pos (by norm_num) pos,?_,
    (Poly.product (i.before j) a ((a.rev D d).delay D d)).congr ?_,?_⟩
  · change Frame.Inside _ _ (2*d.unit)
    rw [two_mul d.unit]
    exact r
  · exact Eventually.of_forall fun u => funext fun U => (Complex.ofReal_mul _ _).symm
  filter_upwards [b,d.small hp e] with u hu small
  obtain ⟨w,z,loc,eq⟩ := hu
  let := nz e p u
  refine ⟨congrArg (2*·) w,Nat.mul_pos (by decide) z,?_,?_⟩
  · change Local (2*d.steps u.2) _
    rw [two_mul (d.steps u.2)]
    exact loc.join loc.back
  · change Stack.repeatWord (μ:=Shift.slices C.haar _) (W.ker u) = _
    rw [eq]
    exact marked_repeat C.haar _ z (by omega) loc

theorem closed (h : Covered e W) (D : WilsonData B C) (hp : StrictMono p) : W.closed := by
  obtain ⟨F,d,n,f,_,i,a,b⟩ := h
  have j : (f.turn.later d).turn.Inside (-d.unit) 0 := by
    simpa using i.mirror.turn
  have rev := a.rev D d
  obtain ⟨term,t⟩ := (Poly.product (j.before i.mirror) (rev.os D) rev).accounts D hp
  refine ⟨term,?_⟩
  filter_upwards [b,d.small hp e,t] with u hu small ht
  obtain ⟨w,z,loc,eq⟩ := hu
  let := nz e p u
  rw [w,eq]
  have exp := endpoint C.haar (action g (coupling C p u)) (den C u.2) z small loc
  have cmp (U : Reel C p u) :
      F u (back (d.steps u.2) U) * F u (back (d.steps u.2) (back 0 U)) =
      ((Film.os (filmed (revMark e F d)) * filmed (revMark e F d)) u U).re := by
    have pair (x y : ℝ) : x*y = (star (y:ℂ) * (x:ℂ)).re := by simp [mul_comm]
    exact pair _ _
  have aa := congrArg (expectation e p u) (funext cmp)
  exact ⟨small,exp.trans (aa.trans ht.2)⟩

theorem copies (h : Covered e W) (D : WilsonData B C) (hp : StrictMono p) (k : ℕ) :
    W.copies k := by
  induction k generalizing W with
  | zero => exact h.closed D hp
  | succ k ih => exact ⟨h.closed D hp,ih (h.double D hp)⟩

theorem ends (h : Covered e W) (D : WilsonData B C) (hp : StrictMono p) (k : ℕ) :
    W.ends k :=
  ⟨(h.pad hp).copies D hp k,((h.mirror D hp).pad hp).copies D hp k⟩

end Covered
end YMMassGap.Shift.OpenAI.TubeWave
