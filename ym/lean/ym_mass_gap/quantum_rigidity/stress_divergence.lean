module

public import ym_mass_gap.quantum_rigidity.stress_haar
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Pin force identities from stress-divergence.md §1

Each axis of the pin field uses the derivative of the full action.
The supplied minus-half derivative determines the other half by subtraction.
For (2) we assume the two pairings supplied by conditional independence
and reflection. Invariance of the mark in the positive extension is needed
only for the odd response in stress-packing.md.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexInnerProductSpace
namespace YMMassGap.StressDivergence
open StressHaar

variable {G : Type*} [Group G] [TopologicalSpace G] {V : G → ℝ}
  {n m p : ℕ}

structure Trial (V : G → ℝ) (n m p : ℕ) where
  pin : Fin n → Axis V
  neg : Fin m → Axis V
  pos : Fin p → Axis V
  minus : Fin n → G → ℝ
  cont : ∀ i, Continuous (minus i)

namespace Trial
variable (T : Trial V n m p)

def left (x : G) := ∑ i, (-(T.pin i).du x / 2 + T.minus i x * (T.pin i).u x)

def right (x : G) := ∑ i, (-(T.pin i).du x / 2 +
  ((T.pin i).dV x - T.minus i x) * (T.pin i).u x)

def force (x : G) := ∑ i, (T.minus i x - ((T.pin i).dV x - T.minus i x)) * (T.pin i).u x

def minusZ := T.left + divergence V T.neg
def plusZ := T.right + divergence V T.pos
def Z := T.minusZ + T.plusZ
def W := T.minusZ - T.plusZ

theorem split : T.left + T.right = divergence V T.pin := by
  ext x
  rw [Pi.add_apply, left, right, divergence, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold component
  ring

theorem cancel : T.left - T.right = T.force := by
  ext x
  rw [Pi.sub_apply,left,right,force,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem assembled : T.Z = divergence V T.pin + divergence V T.neg + divergence V T.pos := by
  rw [Z,minusZ,plusZ,← T.split]
  abel

theorem cont_left : Continuous T.left := by
  apply continuous_finsetSum
  intro i _
  exact ((T.pin i).cdu.neg.div_const _).add ((T.cont i).mul (T.pin i).cu)

theorem cont_right : Continuous T.right := by
  rw [show T.right = divergence V T.pin - T.left by rw [← T.split]; abel]
  exact (continuous_divergence V T.pin).sub T.cont_left

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

theorem ordinary (hv : Continuous V) (A : G → ℂ) (ha : Continuous A)
    (pin : Away V T.pin A) (neg : Away V T.neg A) (pos : Away V T.pos A) :
    pair μ V A T.Z = 0 := by
  rw [T.assembled, pair_add μ V hv A ha
    ((continuous_divergence V T.pin).add (continuous_divergence V T.neg))
    (continuous_divergence V T.pos), pair_add μ V hv A ha
    (continuous_divergence V T.pin) (continuous_divergence V T.neg),
    away μ V hv _ _ ha pin, away μ V hv _ _ ha neg, away μ V hv _ _ ha pos,add_zero,add_zero]

/-- Equations (2) and (3), without any assumption that the mark is
invariant along the positive extension. -/
theorem response (hv : Continuous V) (A F : G → ℂ) (ha : Continuous A) (hf : Continuous F)
    (pin : Away V T.pin A) (neg : Away V T.neg A)
    (project : pair μ V F T.minusZ = pair μ V A T.minusZ)
    (reflect : pair μ V F T.plusZ = pair μ V F T.minusZ) :
    pair μ V F T.Z = 2 * pair μ V A T.minusZ ∧
    pair μ V F T.Z = 2 * pair μ V A T.left ∧
    pair μ V F T.Z = pair μ V A T.force := by
  have a : pair μ V F T.Z = 2 * pair μ V A T.minusZ := by
    rw [Z,pair_add (z := T.minusZ) (w := T.plusZ) μ V hv F hf (T.cont_left.add (continuous_divergence V T.neg))
      (T.cont_right.add (continuous_divergence V T.pos)),reflect,project,two_mul]
  have b : pair μ V F T.Z = 2 * pair μ V A T.left := by
    rw [a,minusZ,pair_add μ V hv A ha T.cont_left (continuous_divergence V T.neg),
      away μ V hv _ _ ha neg,add_zero]
  have c := away μ V hv _ _ ha pin
  rw [← T.split,pair_add μ V hv A ha T.cont_left T.cont_right] at c
  refine ⟨a,b,?_⟩
  rw [b,← T.cancel,pair_sub μ V hv A ha T.cont_left T.cont_right]
  linear_combination c

/-- The extra separation in packing makes the ordinary odd response equal
to the pin-force pairing. This uses no conditional prediction identities. -/
theorem odd_force (hv : Continuous V) (A : G → ℂ) (ha : Continuous A)
    (neg : Away V T.neg A) (pos : Away V T.pos A) :
    pair μ V A T.W = pair μ V A T.force := by
  rw [W,pair_sub (z := T.minusZ) (w := T.plusZ) μ V hv A ha (T.cont_left.add (continuous_divergence V T.neg))
    (T.cont_right.add (continuous_divergence V T.pos)),minusZ,plusZ,
    pair_add μ V hv A ha T.cont_left (continuous_divergence V T.neg),
    pair_add μ V hv A ha T.cont_right (continuous_divergence V T.pos),
    away μ V hv _ _ ha neg, away μ V hv _ _ ha pos,add_zero,add_zero,
    ← T.cancel,pair_sub μ V hv A ha T.cont_left T.cont_right]

theorem packing (hv : Continuous V) (A F : G → ℂ) (ha : Continuous A) (hf : Continuous F)
    (pin : Away V T.pin A) (neg : Away V T.neg A) (pos : Away V T.pos A)
    (project : pair μ V F T.minusZ = pair μ V A T.minusZ)
    (reflect : pair μ V F T.plusZ = pair μ V F T.minusZ) :
    pair μ V A T.Z = 0 ∧ pair μ V A T.W = pair μ V F T.Z ∧
    pair μ V A T.W = pair μ V A T.force := by
  have eq := T.odd_force μ hv A ha neg pos
  exact ⟨T.ordinary μ hv A ha pin neg pos,eq.trans
    (T.response μ hv A F ha hf pin neg project reflect).2.2.symm,eq⟩

end Trial

/-- Equation (4) in path space, with the overlap from (2) and Lean's
zero convention for division by a zero denominator. -/
theorem fraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F Z : E) (r : ℂ) (response : ⟪F,Z⟫ = 2*r) :
    4*‖r‖^2 / (‖F‖^2*‖Z‖^2) = ‖⟪F,Z⟫‖^2 / (‖F‖^2*‖Z‖^2) ∧
    4*‖r‖^2 / (‖F‖^2*‖Z‖^2) ≤ 1 := by
  have eq : ‖⟪F,Z⟫‖^2 = 4*‖r‖^2 := by rw [response,norm_mul,mul_pow]; norm_num
  rw [← eq]
  refine ⟨rfl,div_le_one_of_le₀ ?_ (by positivity)⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

end YMMassGap.StressDivergence
