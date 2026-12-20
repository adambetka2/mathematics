import ShiftCopies

/-!
# The reflected translated reading as four ordinary moments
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

variable (f : Frame C n) (v : Fin n → C.Token)

def Positive := ∀ i, 0 < time (f.x i).z

def push (r a : ℕ) := (f.later (Length.lead C r).pad).aside (Length.whole C a)

theorem push_pos (h : f.Positive) (r a : ℕ) : (f.push r a).Positive := by
  intro i
  have n : time ((f.push r a).x i).z = time (f.x i).z + r/2 := by
    simp [push,later,aside,Track.addTime,Track.addSpace,time,space,clock,
      show timeAxis ≠ 0 by decide,Length.pad,Length.whole,Length.lead]
  rw [n]
  exact add_pos_of_pos_of_nonneg (h i) (by positivity)

theorem prior (h : f.Positive) (r a b : ℕ) : (f.push r a).turn.Before (f.push r b) := by
  intro i j
  have m : time ((f.push r a).turn.x i).z = -time ((f.push r a).x i.rev).z := by
    simp [turn,Track.turn,time]
  rw [m]
  exact (neg_neg_of_pos (f.push_pos h r a _)).trans (f.push_pos h r b _)

def cross (h : f.Positive) (r a b : ℕ) : Frame C (n+n) :=
  (f.push r a).turn.append (f.push r b) (f.prior h r a b)

def paired (D : WilsonData B C) (v : Fin n → C.Token) :=
  Fin.append (fun i : Fin n => D.starToken (v i.rev)) v

def part (D : WilsonData B C) (hp : StrictMono p) (h : f.Positive)
    (r a b : ℕ) (c : ℂ) : Formula C p :=
  oneTerm ((f.cross h r a b).term hp c (paired D v))

def quartet (D : WilsonData B C) (hp : StrictMono p) (h : f.Positive)
    (r : ℕ) : Formula C p :=
  plus (plus (f.part v D hp h r 1 1 1) (f.part v D hp h r 0 0 1))
    (plus (f.part v D hp h r 1 0 (-1)) (f.part v D hp h r 0 1 (-1)))

def image (A : Film C p) (r a : ℕ) : Film C p :=
  Film.slide (Film.delay A (Length.lead C r).pad) (Length.whole C a)

theorem image_eq (D : WilsonData B C) (r a : ℕ) :
    image (f.showOn v e p) r a = (f.push r a).showOn v e p := by
  rw [image,show_delay _ _ D,show_slide _ _ D]
  rfl

theorem part_exact (D : WilsonData B C) (hp : StrictMono p) (h : f.Positive) (r a b : ℕ)
    (c : ℂ) :
    Accounts e p (Film.scale c (Film.os (image (f.showOn v e p) r a) *
      image (f.showOn v e p) r b)) (f.part v D hp h r a b c) := by
  apply ((f.cross h r a b).accounts D hp c (paired D v)).congr
  rw [image_eq _ _ D,image_eq _ _ D]
  filter_upwards [(f.push r a).show_os (e:=e) (p:=p) v D] with u eq
  funext U
  simp only [cross,paired,show_append,Film.scale,Pi.mul_apply,eq]

def squared (A : Film C p) (r : ℕ) : Film C p :=
  Film.os (image A r 1 - image A r 0) * (image A r 1 - image A r 0)

theorem quartet_exact (D : WilsonData B C) (hp : StrictMono p) (h : f.Positive) (r : ℕ) :
    Accounts e p (squared (f.showOn v e p) r) (f.quartet v D hp h r) := by
  have k := f.part_exact (e:=e) v D hp h r
  apply (((k 1 1 1).add (k 0 0 1)).add ((k 1 0 (-1)).add (k 0 1 (-1)))).congr
  refine Eventually.of_forall fun u => funext fun U => ?_
  simp only [squared,Film.scale,Film.os,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,star_sub]
  ring

end Frame

def placeMark (e : EvenPeriods C) (d : Length C) (F : RealMark C p) : Placed C p where
  width u := d.steps u.2
  ker u := onTape e p u (d.steps u.2) (F u)

def extent (d : Length C) (r : ℕ) : Length C where
  steps N := 2 * (Length.lead C r).steps N + d.steps N + 2
  unit := r + d.unit
  scale := by
    have h := ((Length.lead C r).double.scale.add d.scale).add ((mesh_zero C).mul_const 2)
    simpa [Length.double,Length.lead,mul_add,show 2*((r:ℝ)/2)=r by ring] using h

theorem gaps (d : Length C) (e : EvenPeriods C) (hp : StrictMono p) (r : ℕ) :
    ∀ᶠ u in iterated, ∃ j : ℕ,
    (Length.lead C r).steps u.2+j+d.steps u.2+2=ticks C p u ∧
    (r:ℝ) ≤ ((C.period (p u.1)).val:ℝ) / ticks C p u * (Length.lead C r).steps u.2 ∧
    (r:ℝ) ≤ ((C.period (p u.1)).val:ℝ) / ticks C p u * j := by
  filter_upwards [(extent d r).small hp e] with u hu
  let i := (Length.lead C r).steps u.2
  let j := ticks C p u - (i+d.steps u.2+2)
  change 2*i + d.steps u.2 + 2 < ticks C p u at hu
  have ij : i ≤ j := by unfold j; omega
  have a : (2:ℝ) * ticks C p u = (C.period (p u.1)).val * (den C u.2:ℝ) := by
    exact_mod_cast twice C e (p u.1) u.2
  have tp : (0:ℝ) < ticks C p u := Nat.cast_pos.mpr ((model C e p).tp _ _)
  have rp : (0:ℝ) < (C.period (p u.1)).val := Nat.cast_pos.mpr (C.period _).pos
  have bound : (r:ℝ) ≤ ((C.period (p u.1)).val:ℝ) / ticks C p u * i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ tp]
    have b : (r:ℝ) / 2 * (den C u.2:ℝ) ≤ i := Nat.le_ceil _
    calc
      _ = ((C.period (p u.1)).val:ℝ) * (r/2 * den C u.2) := by
        rw [mul_left_comm,← a]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b rp.le
  exact ⟨j,by unfold j; omega,bound,bound.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ij) (div_pos rp tp).le)⟩

namespace Frame

variable (f : Frame C n) (v : Fin n → C.Token) (D : WilsonData B C)

def component (e : EvenPeriods C) (p : ℕ → ℕ) (D : WilsonData B C) (im : Bool) :
    RealMark C p := fun u =>
  if im then ⟨fun U => (f.showOn v e p u U).im,(f.show_cont v D u).im⟩
  else ⟨fun U => (f.showOn v e p u U).re,(f.show_cont v D u).re⟩

theorem component_local {d : Length C} (h : f.Inside 0 d.unit) (im : Bool) :
    ∀ᶠ u in iterated, Local (d.steps u.2) (f.component v e p D im u) := by
  filter_upwards [f.show_local (e:=e) (p:=p) v D d h] with u hu
  intro U V a b
  cases im
  · exact congrArg Complex.re (hu _ _ a b)
  · exact congrArg Complex.im (hu _ _ a b)

theorem covered {d : Length C} (pos : 0 < d.unit) (h : f.Inside 0 d.unit) (im : Bool) :
    Covered e (placeMark e d (f.component v e p D im)) := by
  refine ⟨f.component v e p D im,d,n,f,pos,h,?_,?_⟩
  · cases im
    · exact (Poly.simple f v).real D
    · exact (Poly.simple f v).imag D
  filter_upwards [f.component_local (e:=e) (p:=p) v D h im,inner
    (d.scale.eventually (lt_mem_nhds pos))] with u hu hp
  exact ⟨rfl,Nat.cast_pos.mp (pos_of_mul_pos_right hp (mesh_pos C u.2).le),hu,rfl⟩

theorem pair_square (x y z w : ℂ) :
    (x.re-y.re)*(z.re-w.re) + (x.im-y.im)*(z.im-w.im) =
      (star (z-w) * (x-y)).re := by
  simp [Complex.mul_re]
  ring

theorem reading {d : Length C} (h : f.Inside 0 d.unit) (pos : 0 < d.unit)
    (hp : StrictMono p) (r : ℕ) :
    ∀ᶠ u in iterated, ∃ i j : ℕ,
      i+j+d.steps u.2+2 = ticks C p u ∧
      (r:ℝ) ≤ ((C.period (p u.1)).val:ℝ) / ticks C p u * i ∧
      (r:ℝ) ≤ ((C.period (p u.1)).val:ℝ) / ticks C p u * j ∧
      (slabs C p u).reading (ticks C p u) ((placeMark e d (f.component v e p D false)).ker u) i j +
      (slabs C p u).reading (ticks C p u) ((placeMark e d (f.component v e p D true)).ker u) i j =
      (f.quartet v D hp (fun i => (h i).1) r).finite u := by
  filter_upwards [gaps d e hp r,inner (d.scale.eventually (lt_mem_nhds pos)),
    f.quartet_exact (e:=e) v D hp (fun i => (h i).1) r,
    f.component_local (p:=p) (e:=e) v D h false,
    f.component_local (p:=p) (e:=e) v D h true] with u hg hd exactQ re im
  let := nz e p u
  let i := (Length.lead C r).steps u.2
  obtain ⟨j,len,li,lj⟩ := hg
  refine ⟨i,j,len,li,lj,?_⟩
  have z : 0 < d.steps u.2 := Nat.cast_pos.mp (pos_of_mul_pos_right hd (mesh_pos C u.2).le)
  let a := action g (coupling C p u)
  let s := den C u.2
  have ev (b : Bool) (hc : Local (d.steps u.2) (f.component v e p D b u)) :=
    Cycle.reading C.haar a s z len hc
  refine (congrArg₂ (· + ·) (ev false re) (ev true im)).trans ?_
  have cont (b : Bool) : Continuous (variation s i (f.component v e p D b u)) := by
    let F := f.component v e p D b u
    exact (F.continuous.comp ((advance_cont _).comp
      (act_cont (move_cont _) (sideMove _ _).continuous))).sub
      (F.continuous.comp (advance_cont _))
  have both (b : Bool) := (cont b).mul ((cont b).comp (back_cont 0))
  refine (expect_add e p u (both false) (both true)).symm.trans ?_
  refine Eq.trans ?_ exactQ.2
  refine congrArg (expectation e p u) ?_
  funext U
  have one : (Length.whole C 1).steps u.2 = s := one_mul _
  have zero : (Length.whole C 0).steps u.2 = 0 := zero_mul _
  have id0 (V : Reel C p u) : Cycle.translate 0 V = V := by
    funext j
    simp [Cycle.translate,Cycle.act,sideMove,roll,Equiv.Perm.one_def]
    rfl
  simp only [squared,image,Film.os,Film.slide,Film.delay,Pi.mul_apply,Pi.sub_apply,one,zero,id0]
  exact pair_square _ _ _ _

def data (e : EvenPeriods C) (hp : StrictMono p) (D : WilsonData B C) {d : Length C}
    (h : f.Inside 0 d.unit) (pos : 0 < d.unit) (k : ℕ) : LocalData C p k where
  re := placeMark e d (f.component v e p D false)
  im := placeMark e d (f.component v e p D true)
  widths := rfl
  left := (f.covered v D pos h false).ends D hp k
  right := (f.covered v D pos h true).ends D hp k
  expr := f.quartet v D hp (fun i => (h i).1)
  glue := f.reading v D h pos hp

end Frame
end YMMassGap.Shift.OpenAI.TubeWave
