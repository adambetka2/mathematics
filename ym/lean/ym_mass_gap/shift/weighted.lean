module

public import ym_mass_gap.shift.reversal

/-!
# Wilson weight on a periodic slab with arbitrary continuous markings

Keep the outgoing group elements until every mark is evaluated.
In the empty case, integration over one link layer gives exactly
the existing one-step transfer kernel.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open MeasureTheory Set Real
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep

namespace YMMassGap.Shift.Cycle

abbrev Rising (G : Type) (t : ℕ) := Verticals G (Grid t)
abbrev Loop (G : Type) (t : ℕ) := Tape (2*t) (Surface G t) (Rising G t)
abbrev Observable (G : Type) [TopologicalSpace G] (t : ℕ) :=
  Mark (2*t) (Surface G t) (Rising G t)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {t m n : ℕ} [NeZero t]

abbrev law (t : ℕ) [NeZero t] := prior (slices ν t) (links ν (Grid t)) (2*t)

def item (U : Loop G t) (i : ZMod (2*t)) :=
  exp (-(stepEnergy A (spatial t) (U i).1 (U (i+1)).1 (U i).2))

def weight (t : ℕ) (n : ℕ) : Observable G t :=
  ⟨fun U => ∏ i ∈ Finset.range n, item A U i,
    continuous_finsetProd _ fun _ _ =>
      (step_cont A (spatial t) (continuous_apply _).fst (continuous_apply _).fst
        (continuous_apply _).snd).neg.rexp⟩

theorem weight_local (t n : ℕ) : Local n (weight A t n) := by
  intro U V a b
  simp only [weight,ContinuousMap.coe_mk]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  have e : (U ((i:ZMod (2*t))+1)).1 = (V ((i:ZMod (2*t))+1)).1 := by
    simp only [← Nat.cast_succ]
    rcases (Nat.succ_le_of_lt h).eq_or_lt with z|z
    · rw [z,b]
    rw [a _ z]
  simp only [item,e,a i h]

theorem weight_add (t m n : ℕ) (U : Loop G t) :
    weight A t (m+n) U = weight A t m U * weight A t n (advance m U) := by
  simp only [weight,ContinuousMap.coe_mk,Finset.prod_range_add,Nat.cast_add,item,advance,add_assoc]

theorem item_back (U : Loop G t) {i : ℕ} (hi : i < n) :
    item A (back n U) i = item A U (n-1-i:ℕ) := by
  have e : ((n-1-i:ℕ):ZMod (2*t)) = (n:ZMod (2*t))-1-i := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  have a : (n:ZMod (2*t))-(i+1) = n-1-i := by abel
  have b : (n:ZMod (2*t))-1-i+1 = n-i := by abel
  unfold item stepEnergy back
  simp only [e,a,b]
  rw [show (U ((n:ZMod (2*t))-1-i)).2⁻¹ = fun j => ((U ((n:ZMod (2*t))-1-i)).2 j)⁻¹
        from rfl,vertical_reverse]
  congr 2
  ring

theorem weight_back (t n : ℕ) [NeZero t] (U : Loop G t) :
    weight A t n (back n U) = weight A t n U := by
  refine (Finset.prod_congr rfl (fun i hi =>
    item_back A U (n:=n) (Finset.mem_range.mp hi))).trans ?_
  exact Finset.prod_range_reflect (fun j => item A U j) n

def sideMove (t h : ℕ) : C(Rising G t,Rising G t) :=
  ⟨fun x j => x ((roll (2*t) (2*t) (2*t) h).symm j),
    continuous_pi fun _ => continuous_apply _⟩

theorem sideMove_pres (t h : ℕ) :
    MeasurePreserving (sideMove (G:=G) t h) (links ν _) (links ν _) :=
  measurePreserving_arrowCongr' (fun _ : Grid t => ν) (fun _ => ν) (roll _ _ _ h)
    (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id ν)

def translate (h : ℕ) (U : Loop G t) :=
  act (move (roll (2*t) (2*t) (2*t) h)) (sideMove t h) U

theorem weight_move (n h : ℕ) (U : Loop G t) :
    weight A t n (translate h U) = weight A t n U := by
  let e := roll (2*t) (2*t) (2*t) h
  have c := roll_commute (2*t) (2*t) (2*t) h
  have v (x : Surface G t) : energy A (spatial t) (move e x) = energy A (spatial t) x :=
    energy_congr A e (Equiv.refl _) c x
  simp only [weight,ContinuousMap.coe_mk]
  refine Finset.prod_congr rfl fun i _ => ?_
  change exp (-(stepEnergy A (spatial t) (move e (U i).1) (move e (U (i+1)).1)
    (fun p => (U i).2 (e.symm p)))) = _
  unfold item stepEnergy
  rw [v,v,vertical_move e c]

def marked (n : ℕ) (F : Observable G t) : Sheet (Surface G t) :=
  sheet (slices ν t) (links ν (Grid t)) n (weight A t n * F)

theorem one_step (ht : 1 < 2*t) :
    marked ν A 1 (1 : Observable G t) = emptySheet ν A t 1 := by
  ext ⟨x,y⟩
  let k := fun u => exp (-stepEnergy A (spatial t) x y u)
  have hc : Continuous k := (step_cont A _ continuous_const continuous_const continuous_id).neg.rexp
  have hm := outgoing_pres (slices ν t) (links ν (Grid t)) (0:ZMod (2*t))
  have a (U : Loop G t) : (pin 1 x y U 1).1 = y := by
    simpa using pin_end (n:=1) zero_lt_one ht.le (x:=x) (y:=y) (by omega) U
  change (∫ U, (weight A t 1 * 1) (pin 1 x y U) ∂law ν t) = ∫ g, k g ∂links ν _
  rw [← subst hm hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp [weight,item,pin_zero,a,k]

theorem marked_join {F G' : Observable G t}
    (hm : 0 < m) (hn : 0 < n) (hl : m+n < 2*t) (f : Local m F) (g : Local n G') :
    marked ν A (m+n) (join m F G') =
      Sheet.glue (slices ν t) (marked ν A m F) (marked ν A n G') := by
  have p := compose (slices ν t) (links ν (Grid t)) (F:=weight A t m * F) (G:=weight A t n * G')
    ((weight_local A _ _).mul f) ((weight_local A _ _).mul g) hm hn hl
  have e : weight A t (m+n) * join m F G' = join m (weight A t m * F) (weight A t n * G') := by
    ext U
    simp only [mul_apply,weight_add,join,ContinuousMap.coe_mk]
    ring
  unfold marked
  rw [e,p]

theorem one_local (t n : ℕ) : Local n (1 : Observable G t) := fun _ _ _ _ => rfl

theorem marked_one (hn : 0 < n) (hl : n < 2*t) :
    marked ν A n (1 : Observable G t) = emptySheet ν A t n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact one_step _ _ hl
    | succ k =>
      have e : join 1 (1 : Observable G t) 1 = 1 := by ext; simp [join]
      have p := marked_join ν A (m:=1) (n:=k+1) zero_lt_one (by omega) (by omega)
        (one_local t 1) (one_local t (k+1))
      rw [e,one_step ν A (by omega),ih (by omega) (by omega),Nat.one_add] at p
      exact p

theorem marked_reverse (hn : 0 < n) (hl : n < 2*t) (F : Observable G t) :
    marked ν A n (reverse n F) = Sheet.flip (marked ν A n F) := by
  let : (links ν (Grid t)).IsInvInvariant :=
    ⟨(measurePreserving_pi _ _ (fun _ : Grid t => Measure.measurePreserving_inv ν)).map_eq⟩
  have e : weight A t n * reverse n F = reverse n (weight A t n * F) := by
    ext U
    simp [reverse,weight_back]
  unfold marked
  rw [e,reverse_sheet _ _ hn hl]

end YMMassGap.Shift.Cycle
