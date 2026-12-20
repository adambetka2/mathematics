module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith

/-!
# Four exact finite Wilson variations give a single link rotation

The common link is the far edge of two transverse squares. Its motion
has constant velocity, and the private motions are independent. The
cyclic shifts used to keep the energy under control have the same end
point after an explicit conjugation of the colors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory

namespace YMMassGap.Shift.Turns

abbrev Side (K : Type*) := (K × K) × K
abbrev Pair (K : Type*) := (Side K × Side K) × K

variable {K : Type*} [Group K]

/-- The order of the private edges is ((B,A),C) in the note. -/
def face (g : K) (u : Side K) : Side K :=
  let B := u.1.1
  let A := u.1.2
  let C := u.2
  let k := B * g * B⁻¹
  ((B * g⁻¹, k * A), (A⁻¹ * k * A) * C)

def first (g : K) (u : Pair K) : Pair K :=
  ((face g u.1.1, u.1.2), g⁻¹ * u.2)

def second (g : K) (u : Pair K) : Pair K :=
  ((u.1.1, face g u.1.2), g⁻¹ * u.2)

def tip (u : Side K) (E : K) : K := (u.1.2 * u.2)⁻¹ * (u.1.1 * E)

theorem face_inverse (g : K) (u : Side K) : face g⁻¹ (face g u) = u := by
  rcases u with ⟨⟨B,A⟩,C⟩
  simp only [face, Prod.mk.injEq]
  exact ⟨⟨by group, by group⟩, by group⟩

theorem tip_move (g : K) (u : Side K) (E : K) :
    tip (face g u) (g⁻¹ * E) = (u.1.2 * u.2)⁻¹ * u.1.1 * (g⁻¹)^4 * E := by
  simp only [tip, face]
  group

def target (g h : K) (u : Pair K) : Pair K :=
  (u.1, (h * g * h⁻¹ * g⁻¹) * u.2)

theorem loop (g h : K) (u : Pair K) :
    second h⁻¹ (first g⁻¹ (second h (first g u))) = target g h u := by
  simp only [first, second, face_inverse, inv_inv, target, mul_assoc]

def change (H g : K) := H⁻¹ * g * H

theorem cycle_one (g h : K) (u : Pair K) :
    let a := change g⁻¹ g
    let b := change g⁻¹ h
    first a (second b⁻¹ (first a⁻¹ (second b u))) = target g h u := by
  have ha (a : K) (v : Side K) : face a (face a⁻¹ v) = v := by
    simpa using face_inverse a⁻¹ v
  simp only [first, second, face_inverse, ha, target]
  congr 1
  unfold change
  group

theorem cycle_two (g h : K) (u : Pair K) :
    let a := change (h⁻¹ * g⁻¹) g
    let b := change (h⁻¹ * g⁻¹) h
    second b (first a (second b⁻¹ (first a⁻¹ u))) = target g h u := by
  have ha (a : K) (v : Side K) : face a (face a⁻¹ v) = v := by
    simpa using face_inverse a⁻¹ v
  simp only [first, second, ha, target]
  congr 1
  unfold change
  group

theorem cycle_three (g h : K) (u : Pair K) :
    let a := change (g * h⁻¹ * g⁻¹) g
    let b := change (g * h⁻¹ * g⁻¹) h
    first a⁻¹ (second b (first a (second b⁻¹ u))) = target g h u := by
  have ha (a : K) (v : Side K) : face a (face a⁻¹ v) = v := by
    simpa using face_inverse a⁻¹ v
  simp only [first, second, face_inverse, ha, target]
  congr 1
  unfold change
  group

/-- Some cyclic start has no positive linearized action increase, even
at intermediate points of the four segments. -/
def descent (p q : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    t*p ≤ 0 ∧ p+t*q ≤ 0 ∧ p+q-t*p ≤ 0 ∧ q-t*q ≤ 0

private theorem desc {p q : ℝ} (hp : p ≤ 0) (hq : q ≤ 0) : descent p q := by
  intro t ht ht'
  have ht0 := sub_nonneg.mpr ht'
  exact ⟨mul_nonpos_of_nonneg_of_nonpos ht hp, add_nonpos hp (mul_nonpos_of_nonneg_of_nonpos ht hq),
    by linarith [mul_nonpos_of_nonneg_of_nonpos ht0 hp],
    by linarith [mul_nonpos_of_nonneg_of_nonpos ht0 hq]⟩

theorem cyclic_descent (p q : ℝ) :
    descent p q ∨ descent q (-p) ∨ descent (-p) (-q) ∨ descent (-q) p := by
  rcases le_total p 0 with hp|hp <;> rcases le_total q 0 with hq|hq
  · exact Or.inl (desc hp hq)
  · exact Or.inr (Or.inr (Or.inr (desc (neg_nonpos.mpr hq) hp)))
  · exact Or.inr (Or.inl (desc hq (neg_nonpos.mpr hp)))
  · exact Or.inr (Or.inr (Or.inl (desc (neg_nonpos.mpr hp) (neg_nonpos.mpr hq))))

section Measure

variable [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K] (μ : Measure K)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

abbrev sideLaw := (μ.prod μ).prod μ

abbrev pairLaw := ((sideLaw μ).prod (sideLaw μ)).prod μ

theorem side_haar (g : K) : MeasurePreserving (face g) (sideLaw μ) (sideLaw μ) := by
  have h : MeasurePreserving (fun p : K × K => (p.1 * g⁻¹, p.1 * g * p.1⁻¹ * p.2))
      (μ.prod μ) (μ.prod μ) :=
    (measurePreserving_mul_right μ g⁻¹).skew_product
      (g := fun B A => B * g * B⁻¹ * A) (by unfold Function.uncurry; fun_prop)
      (.of_forall fun _ => (measurePreserving_mul_left μ _).map_eq)
  exact h.skew_product (g := fun p C => (p.2⁻¹ * (p.1 * g * p.1⁻¹) * p.2) * C)
    (by unfold Function.uncurry; fun_prop)
    (.of_forall fun _ => (measurePreserving_mul_left μ _).map_eq)

theorem first_haar (g : K) : MeasurePreserving (first g) (pairLaw μ) (pairLaw μ) :=
  ((side_haar μ g).prod (MeasurePreserving.id (sideLaw μ))).prod (measurePreserving_mul_left μ g⁻¹)

theorem second_haar (g : K) : MeasurePreserving (second g) (pairLaw μ) (pairLaw μ) :=
  ((MeasurePreserving.id (sideLaw μ)).prod (side_haar μ g)).prod (measurePreserving_mul_left μ g⁻¹)

end Measure
end YMMassGap.Shift.Turns

