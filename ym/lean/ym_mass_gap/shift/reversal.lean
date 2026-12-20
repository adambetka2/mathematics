module

public import ym_mass_gap.shift.cut

/-!
# Reflection and translation of a marked slab

An outgoing link at j becomes the inverse of the one at m-j-1.
The second cursor of a closed pair therefore gives the reflection
about zero on the original periodic configuration.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep

namespace YMMassGap.Shift.Cycle

variable {L m n : ℕ} [NeZero L] {X Y : Type} [InvolutiveInv Y]

def back (d : ZMod L) (U : Tape L X Y) : Tape L X Y :=
  fun i => ((U (d-i)).1,(U (d-1-i)).2⁻¹)

theorem back_advance (d a : ZMod L) (U : Tape L X Y) :
    back a (advance d U) = back (d+a) U := by
  funext i
  simp only [back,advance,← add_sub_assoc]

theorem back_pin (hm : 0 < m) (hl : m < L) (x y : X) (U : Tape L X Y) :
    back m (pin m x y U) = pin m y x (back m U) := by
  funext i
  have hn := cast_ne hm hl
  have a : (m:ZMod L)-i = m ↔ i=0 := sub_eq_self
  by_cases h : i=0
  · simp [pin,write,back,h,hn]
  by_cases j : i=(m:ZMod L)
  · subst i
    simp [pin,write,back,hn]
  simp [pin,write,back,a,sub_eq_zero,h,j,Ne.symm j]

theorem Local.back {R : Type*} {F : Tape L X Y → R} (f : Local m F) :
    Local m (fun u => F (Cycle.back m u)) := by
  intro U V a b
  apply f
  · intro j hj
    have d : (m:ZMod L)-1-j = ((m-1-j : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    have s : (U ((m:ZMod L)-j)).1 = (V ((m:ZMod L)-j)).1 := by
      by_cases h : j=0
      · simpa [h] using b
      rw [← Nat.cast_sub hj.le,a _ (by omega)]
    unfold Cycle.back
    rw [d,a _ (by omega),s]
  · have s : (U 0).1 = (V 0).1 := by
      by_cases hm : m=0
      · simpa [hm] using b
      simpa using congrArg Prod.fst (a 0 (by omega))
    simpa [Cycle.back] using s

def act (S : X → X) (R : Y → Y) (U : Tape L X Y) : Tape L X Y :=
  fun i => (S (U i).1,R (U i).2)

theorem act_pin (S : X → X) (R : Y → Y) (m : ℕ) (x y : X) (U : Tape L X Y) :
    act S R (pin m x y U) = pin m (S x) (S y) (act S R U) := by
  funext i
  simp only [act,pin,write]
  split_ifs <;> rfl

theorem Local.act {E : Type*} {F : Tape L X Y → E} (f : Local m F) (S : X → X) (R : Y → Y) :
    Local m (fun u => F (Cycle.act S R u)) := by
  intro U V a b
  exact f _ _ (fun j hj => by simp [Cycle.act,a j hj]) (congrArg S b)

variable [TopologicalSpace X] [TopologicalSpace Y] [ContinuousInv Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]

theorem back_cont (d : ZMod L) : Continuous (back (X:=X) (Y:=Y) d) :=
  continuous_pi fun _ => (continuous_apply _).fst.prodMk (continuous_apply _).snd.inv

def reverse (m : ℕ) (F : Mark L X Y) : Mark L X Y :=
  ⟨fun U => F (back m U),F.continuous.comp (back_cont _)⟩

theorem back_pres [ν.IsInvInvariant] (d : ZMod L) :
    MeasurePreserving (back d) (prior μ ν L) (prior μ ν L) := by
  have sx := measurePreserving_arrowCongr' (fun _ : ZMod L => μ) (fun _ => μ)
    (Equiv.subLeft d).symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have sy := measurePreserving_arrowCongr' (fun _ : ZMod L => ν) (fun _ => ν)
    (Equiv.subLeft (d-1)).symm (MeasurableEquiv.inv Y)
    (fun _ => Measure.measurePreserving_inv ν)
  have e := measurePreserving_arrowProdEquivProdArrow X Y (ZMod L) (fun _ => μ) (fun _ => ν)
  exact e.symm.comp ((sx.prod sy).comp e)

theorem act_cont {S : X → X} {R : Y → Y} (s : Continuous S) (r : Continuous R) :
    Continuous (act (L:=L) S R) :=
  continuous_pi fun _ => (s.comp (continuous_apply _).fst).prodMk (r.comp (continuous_apply _).snd)

variable {μ ν} {S : X → X} {R : Y → Y}

theorem act_pres (s : MeasurePreserving S μ μ) (r : MeasurePreserving R ν ν) :
    MeasurePreserving (act S R) (prior μ ν L) (prior μ ν L) :=
  measurePreserving_pi _ _ (f:=fun _ => Prod.map S R) (fun _ => s.prod r)

variable [CompactSpace X] [CompactSpace Y]

theorem slide_sheet (s : Sheet.Move μ) (r : C(Y,Y)) (hr : MeasurePreserving r ν ν)
    (m : ℕ) (F : Mark L X Y) :
    Sheet.changeBoth s (sheet μ ν m F) =
      sheet μ ν m (F.comp ⟨act s.S r,act_cont s.S.continuous r.continuous⟩ - F) := by
  ext ⟨x,y⟩
  let c (a b : X) : Continuous (fun u => F (pin m a b u)) :=
    F.continuous.comp (pin_cont m continuous_const continuous_const continuous_id)
  change (∫ U, F (pin m (s.S x) (s.S y) U) ∂prior μ ν L) -
      (∫ U, F (pin m x y U) ∂prior μ ν L) =
      ∫ U, F (act s.S r (pin m x y U)) - F (pin m x y U) ∂prior μ ν L
  simp only [act_pin]
  rw [← subst (act_pres (L:=L) s.pres hr) (c (s.S x) (s.S y))]
  exact (integral_sub (ci ((c _ _).comp (act_cont s.S.continuous r.continuous))) (ci (c x y))).symm

variable (μ ν) [ν.IsInvInvariant]

theorem reverse_sheet (hm : 0 < m) (hl : m < L) (F : Mark L X Y) :
    sheet μ ν m (reverse m F) = Sheet.flip (sheet μ ν m F) := by
  ext ⟨x,y⟩
  change (∫ U, F (back m (pin m x y U)) ∂prior μ ν L) =
    ∫ U, F (pin m y x U) ∂prior μ ν L
  simp only [back_pin hm hl]
  exact subst (back_pres μ ν m)
    (F.continuous.comp (pin_cont m continuous_const continuous_const continuous_id))

theorem square (hm : 0 < m) (hl : m+m = L) {F : Mark L X Y} (f : Local m F) :
    Sheet.size μ (sheet μ ν m F) = ∫ U, F U * F (back 0 U) ∂prior μ ν L := by
  have b := circle μ ν f (G:=reverse m F) f.back hm hm hl
  rw [reverse_sheet μ ν hm (by omega),Sheet.flip_flip] at b
  refine b.symm.trans (integral_congr_ae (Eventually.of_forall fun U => ?_))
  change F U * F (back m (advance m U)) = _
  rw [back_advance,← Nat.cast_add,hl,ZMod.natCast_self]

end YMMassGap.Shift.Cycle
