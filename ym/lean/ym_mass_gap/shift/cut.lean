module

public import ym_mass_gap.shift.patch

/-!
# Exact multiplication and closure of two marked kernels

Use a fresh spatial slice at the cut. In the remaining product
integral, the two open intervals can take their coordinates from
independent copies. The initial and final endpoints may coincide.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep

namespace YMMassGap.Shift.Cycle

variable {L m n j : ℕ} [NeZero L] {X Y : Type}

def mask (L : ℕ) [NeZero L] (m : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun i => i.val < m

def blend (m : ℕ) (U V : Tape L X Y) : Tape L X Y := (mask L m).piecewise U V

theorem cast_ne (hj : 0 < j) (hl : j < L) : (j:ZMod L) ≠ 0 := by
  intro e
  have v := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hl,ZMod.val_zero] at v
  omega

theorem cast_diff (hj : 0 < j) (hjn : j < n) (hl : n ≤ L) :
    (j:ZMod L) ≠ (n:ZMod L) := by
  rcases hl.eq_or_lt with h|h
  · subst n
    simpa using cast_ne hj hjn
  intro e
  have v := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (hjn.trans h),ZMod.val_natCast_of_lt h] at v
  omega

theorem pin_in (hj : 0 < j) (hjn : j < n) (hl : n ≤ L) (x y : X) (U : Tape L X Y) :
    pin n x y U j = U j := by
  simp [pin,write,cast_ne hj (hjn.trans_le hl),cast_diff hj hjn hl]

theorem pin_zero (n : ℕ) (x y : X) (U : Tape L X Y) :
    pin n x y U 0 = (x,(U 0).2) := by simp [pin,write]

theorem pin_end (hn : 0 < n) (hl : n ≤ L) {x y : X} (h : n=L → x=y)
    (U : Tape L X Y) : (pin n x y U n).1 = y := by
  rcases hl.eq_or_lt with u|u
  · subst n
    simp [pin,write,h rfl]
  simp [pin,write,cast_ne hn u]

theorem blend_left (U V : Tape L X Y) (hj : j < m) (hm : m ≤ L) :
    blend m U V j = U j := by
  have h : (j:ZMod L) ∈ mask L m := by
    simp [mask,ZMod.val_natCast_of_lt (hj.trans_le hm),hj]
  exact Finset.piecewise_eq_of_mem _ _ _ h

theorem blend_right (U V : Tape L X Y) (hj : m ≤ j) (hl : j < L) :
    blend m U V j = V j := by
  have h : (j:ZMod L) ∉ mask L m := by
    simp [mask,ZMod.val_natCast_of_lt hl,hj]
  exact Finset.piecewise_eq_of_notMem _ _ _ h

def stitched (m n : ℕ) (x z y : X) (U V : Tape L X Y) :=
  pin (m+n) x y (write m z (blend m U V))

theorem first_half {F : Tape L X Y → ℝ} (f : Local m F)
    (hm : 0 < m) (hn : 0 < n) (hl : m+n ≤ L)
    (x z y : X) (U V : Tape L X Y) :
    F (stitched m n x z y U V) = F (pin m x z U) := by
  apply f
  · intro j hj
    unfold stitched
    have d := blend_left U V hj (by omega)
    rcases Nat.eq_zero_or_pos j with h|h
    · subst j
      simp only [Nat.cast_zero] at d ⊢
      rw [pin_zero,pin_zero]
      simp only [write,d]
    rw [pin_in h (by omega) hl,pin_in h hj (by omega)]
    simp [write,d,cast_diff h hj (by omega : m ≤ L)]
  · unfold stitched
    rw [pin_in hm (by omega) hl,pin_end hm (by omega) (by omega)]
    simp [write]

theorem second_half {G : Tape L X Y → ℝ} (g : Local n G)
    (hm : 0 < m) (hn : 0 < n) (hl : m+n ≤ L)
    {x y : X} (same : m+n=L → x=y) (z : X) (U V : Tape L X Y) :
    G (advance m (stitched m n x z y U V)) = G (pin n z y (advance m V)) := by
  apply g
  · intro j hj
    unfold stitched advance
    rw [← Nat.cast_add,pin_in (by omega) (by omega) hl]
    have d := blend_right U V (Nat.le_add_right m j) (by omega)
    rcases Nat.eq_zero_or_pos j with h|h
    · subst j
      rw [Nat.add_zero] at d
      simp [write,d,pin]
    rw [pin_in h hj (by omega)]
    have ne := (cast_diff hm (by omega : m < m+j) (by omega : m+j ≤ L)).symm
    rw [← Nat.cast_add]
    simp only [write,ite_eq_right ne,d,Prod.mk.eta]
  · unfold stitched advance
    rw [← Nat.cast_add,pin_end (by omega) hl same,pin_end hn (by omega) (by omega)]

variable [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [CompactSpace X] [CompactSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem split_integral {F G : Mark L X Y} (f : Local m F) (g : Local n G)
    (hm : 0 < m) (hn : 0 < n) (hl : m+n ≤ L)
    {x y : X} (same : m+n=L → x=y) (z : X) :
    (∫ U, join m F G (pin (m+n) x y (write m z U)) ∂prior μ ν L) =
      sheet μ ν m F (x,z) * sheet μ ν n G (z,y) := by
  let a := fun U => F (pin m x z U)
  let b := fun U => G (pin n z y U)
  have cb : Continuous b := G.continuous.comp (pin_cont _ continuous_const continuous_const continuous_id)
  have c := (join m F G).continuous.comp
    (pin_cont (m+n) (continuous_const (y:=x)) (continuous_const (y:=y))
      (write_cont m (continuous_const (y:=z)) continuous_id))
  have p := mixed (ν:=μ.prod ν) (mask L m)
  calc
    _ = ∫ h : Tape L X Y × Tape L X Y, join m F G (stitched m n x z y h.1 h.2)
          ∂(prior μ ν L).prod (prior μ ν L) := by
      refine (subst p c).symm.trans ?_
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      simp only [Function.comp_apply,id_eq,stitched,blend]
      congr 3
      funext i
      by_cases h : i ∈ mask L m <;> simp [Finset.piecewise,h]
    _ = ∫ h : Tape L X Y × Tape L X Y, a h.1 * (b ∘ advance m) h.2
          ∂(prior μ ν L).prod (prior μ ν L) := by
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      exact congrArg₂ (· * ·) (first_half f hm hn hl x z y h.1 h.2)
        (second_half g hm hn hl same z h.1 h.2)
    _ = _ := by
      rw [integral_prod_mul]
      exact congrArg ((∫ U, a U ∂prior μ ν L) * ·) (subst (advance_pres μ ν m) cb)

theorem compose_at {F G : Mark L X Y} (f : Local m F) (g : Local n G)
    (hm : 0 < m) (hn : 0 < n) (hl : m+n ≤ L)
    {x y : X} (same : m+n=L → x=y) :
    sheet μ ν (m+n) (join m F G) (x,y) =
      Sheet.glue μ (sheet μ ν m F) (sheet μ ν n G) (x,y) := by
  let H : Mark L X Y := ⟨fun U => join m F G (pin (m+n) x y U),
    (join m F G).continuous.comp (pin_cont _ continuous_const continuous_const continuous_id)⟩
  change (∫ U, H U ∂prior μ ν L) = _
  rw [resample μ ν m H,Sheet.glue_apply]
  exact integral_congr_ae (Eventually.of_forall (split_integral μ ν f g hm hn hl same))

theorem compose {F G : Mark L X Y} (f : Local m F) (g : Local n G)
    (hm : 0 < m) (hn : 0 < n) (hl : m+n < L) :
    sheet μ ν (m+n) (join m F G) =
      Sheet.glue μ (sheet μ ν m F) (sheet μ ν n G) := by
  ext ⟨x,y⟩
  exact compose_at μ ν f g hm hn hl.le (by omega)

theorem circle {F G : Mark L X Y} (f : Local m F) (g : Local n G)
    (hm : 0 < m) (hn : 0 < n) (hl : m+n = L) :
    (∫ U, join m F G U ∂prior μ ν L) =
      Sheet.scalar μ (sheet μ ν m F) (Sheet.flip (sheet μ ν n G)) := by
  rw [← close,Sheet.scalar_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e := compose_at μ ν f g hm hn hl.le (x:=x) (y:=x) (fun _ => rfl)
  rw [hl] at e
  exact e

end YMMassGap.Shift.Cycle
