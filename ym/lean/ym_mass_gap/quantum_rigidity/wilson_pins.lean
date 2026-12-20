module

public import ym_mass_gap.shift.measurements

/-!
# Disintegration of the Wilson pair on the two pin slices

shift-bits.md §2 and shift-resolvent.md. Work on the actual finite tape.
Each mark is a real continuous observable local to the positive half.
The conditional mean divides the marked half integral by its empty
integral. The joint pin density is the square of the empty integral.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open MeasureTheory Set Real
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep
open YMMassGap.Shift YMMassGap.Shift.Cycle
namespace YMMassGap.WilsonPins

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {t : ℕ} [NeZero t]

abbrev Pins (G : Type) (t : ℕ) := Surface G t × Surface G t

def pins (U : Loop G t) : Pins G t := ((U 0).1,(U t).1)

def read (W : C(Pins G t,ℝ)) : Observable G t :=
  ⟨fun U => W (pins U),W.continuous.comp
    ((continuous_apply _).fst.prodMk (continuous_apply _).fst)⟩

theorem read_local (W : C(Pins G t,ℝ)) : Local t (read W) := by
  intro U V a b
  have z : U 0 = V 0 := by simpa using a 0 (NeZero.pos t)
  simp [read,pins,z,b]

theorem mixed {F H : Observable G t} (f : Local t F) (h : Local t H) :
    Sheet.scalar (slices ν t) (marked ν A t F) (marked ν A t H) =
      ∫ U, weight A t (2*t) U * (F U * H (back 0 U)) ∂law ν t := by
  let : (links ν (Grid t)).IsInvInvariant :=
    ⟨(measurePreserving_pi _ _ (fun _ : Grid t => Measure.measurePreserving_inv ν)).map_eq⟩
  have ht := NeZero.pos t
  have b := circle (slices ν t) (links ν (Grid t)) (F:=weight A t t * F)
    (G:=reverse t (weight A t t * H)) ((weight_local A _ _).mul f)
    ((weight_local A _ _).mul h).back ht ht (two_mul t).symm
  rw [reverse_sheet _ _ ht (by omega),Sheet.flip_flip] at b
  refine b.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  simp only [join,reverse,ContinuousMap.coe_mk,mul_apply,back_advance,← Nat.cast_add,
    ← two_mul t,ZMod.natCast_self,half_weight]
  ring

theorem marked_read (W : C(Pins G t,ℝ)) (F : Observable G t) (p : Pins G t) :
    marked ν A t (read W * F) p = W p * marked ν A t F p := by
  have ht := NeZero.pos t
  have e (U : Loop G t) : pins (pin t p.1 p.2 U) = p := by
    rw [pins,pin_zero,pin_end ht (by omega) (by omega)]
  change (∫ U, (weight A t t * (read W * F)) (pin t p.1 p.2 U) ∂law ν t) =
    W p * ∫ U, (weight A t t * F) (pin t p.1 p.2 U) ∂law ν t
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [mul_apply,read,ContinuousMap.coe_mk,e]
  ring

theorem strictly_positive (n : ℕ) (U : Loop G t) : 0 < weight A t n U := by
  simp only [Cycle.weight,ContinuousMap.coe_mk,item]
  exact Finset.prod_pos fun _ _ => exp_pos _

private theorem positive_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hi : Integrable f μ) (hp : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi).mpr
  rw [show Function.support f = Set.univ by ext x; simp [(hp x).ne'],measure_univ]
  exact zero_lt_one

theorem normalizer (t : ℕ) [NeZero t] : 0 < total ν A t :=
  positive_integral (ci (weight A t (2*t)).continuous) (strictly_positive A _)

def K (p : Pins G t) := marked ν A t 1 p

theorem K_pos (p : Pins G t) : 0 < K ν A p := by
  change 0 < ∫ U, (weight A t t * 1) (pin t p.1 p.2 U) ∂law ν t
  rw [mul_one]
  exact positive_integral (ci ((weight A t t).continuous.comp
    (pin_cont t continuous_const continuous_const continuous_id))) (fun U => strictly_positive A _ _)

def predict (F : Observable G t) (p : Pins G t) := marked ν A t F p / K ν A p
def density (p : Pins G t) := K ν A p ^ 2 / total ν A t
def pinAverage (f : Pins G t → ℝ) :=
  ∫ p, density ν A p * f p ∂(slices ν t).prod (slices ν t)

theorem disintegrate (W : C(Pins G t,ℝ)) {F H : Observable G t}
    (f : Local t F) (h : Local t H) :
    mean ν A (fun U => W (pins U) * F U * H (back 0 U)) =
      pinAverage ν A (fun p => W p * predict ν A F p * predict ν A H p) := by
  have b := mixed ν A (F:=read W * F) ((read_local W).mul f) h
  change (∫ U, weight A t (2*t) U * ((read W * F) U * H (back 0 U)) ∂law ν t) /
    total ν A t = _
  rw [← b]
  unfold Sheet.scalar dot pinAverage
  rw [← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [marked_read]
  unfold predict density
  have hp := K_pos ν A p
  have hz := normalizer ν A t
  field_simp

theorem pin_law (W : C(Pins G t,ℝ)) :
    mean ν A (fun U => W (pins U)) = pinAverage ν A W := by
  have e (p : Pins G t) : predict ν A 1 p = 1 := div_self (K_pos ν A p).ne'
  simpa only [e,one_apply,mul_one] using
    disintegrate ν A W (one_local t t) (one_local t t)

theorem normalized (t : ℕ) [NeZero t] :
    pinAverage ν A (fun _ : Pins G t => 1) = 1 := by
  change pinAverage ν A (1 : C(Pins G t,ℝ)) = _
  rw [← pin_law]
  simp only [mean,one_apply,mul_one]
  exact div_self (normalizer ν A t).ne'

theorem transport (d : ℕ) (U : Loop G t) :
    weight A t (2*t) (advance d U) = weight A t (2*t) U := by
  have h := weight_add A t d (2*t) U
  rw [Nat.add_comm,weight_add, ZMod.natCast_self,show advance 0 U = U by
    funext i; simp [Cycle.advance],mul_comm] at h
  exact mul_left_cancel₀ (strictly_positive A d U).ne' h.symm

theorem translate_mean (d : ℕ) (f : Loop G t → ℝ) (hf : Continuous f) :
    mean ν A (fun U => f (advance d U)) = mean ν A f := by
  unfold mean
  congr 1
  have h := Cycle.subst (advance_pres (slices ν t) (links ν (Grid t))
    (d : ZMod (2*t))) ((weight A t (2*t)).continuous.mul hf)
  simpa only [Pi.mul_apply,transport] using h

theorem reflected_shift (d : ZMod (2*t)) (U : Loop G t) :
    advance d (back 0 (advance d U)) = back 0 U := by
  funext i
  simp only [Cycle.advance,back]
  rw [show d+(0-(d+i)) = 0-i by ring,show d+(0-1-(d+i)) = 0-1-i by ring]

theorem pair_formula {F H : Observable G t} (f : Local t F) (h : Local t H) :
    mean ν A (fun U => F U * H (back 0 U)) =
      pinAverage ν A (fun p => predict ν A F p * predict ν A H p) := by
  simpa only [one_apply,one_mul] using disintegrate ν A 1 f h

/-- Two placements separated by twice d give the diagonal at the intervening
placement. Translation is used before conditioning, so the pins need not move. -/
theorem midpoint {F H J : Observable G t} (f : Local t F) (h : Local t H)
    (j : Local t J) (d : ℕ) (s : ∀ U, H U = F (advance d U))
    (r : ∀ U, J U = H (advance d U)) :
    pinAverage ν A (fun p => predict ν A J p * predict ν A F p) =
      pinAverage ν A (fun p => predict ν A H p ^ 2) := by
  simp only [sq]
  rw [← pair_formula ν A j f,← pair_formula ν A h h]
  have e := translate_mean ν A d (fun U => H U * H (back 0 U))
    (H.continuous.mul (H.continuous.comp (back_cont _)))
  refine Eq.trans ?_ e
  congr 1
  funext U
  rw [r,s (back 0 (advance d U)),reflected_shift]

end YMMassGap.WilsonPins
