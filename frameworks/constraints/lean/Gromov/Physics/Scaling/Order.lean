module

public import Gromov.Physics.Scaling.Weights

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Scaling
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash

variable {u v : Input} {z : BG}
abbrev Rows := Fin 10 → Fin 60

theorem order_three (rows : Rows) (h : Same 3 u v) (z : BG) :
    augEinsteinMachineCoeff rows z u = augEinsteinMachineCoeff rows z v := by
  have he : augRightCLM rows z u = augRightCLM rows z v := by
    funext a
    simp [augRightCLM,
      same_zero h,same_one h (by decide),same_two h (by decide),same_three h]
  exact congrArg (einsteinMetricWeightCLM7 z) he

def MetricOrder (rows : Rows) (z : BG) : Prop :=
  ∀ i j k p a, (augRightOpJet7 rows).c3 i j k z (Sum.inl p) a = 0

private theorem weight_ext {a b : EAdjIdx 3 → ℝ}
    (he : ∀ p : Fin 3 × Fin 3, a (Sum.inl p) = b (Sum.inl p)) (z : BG) :
    (einsteinMetricWeightCLM7 z a).1 = (einsteinMetricWeightCLM7 z b).1 := by
  funext i j
  simp [einsteinMetricWeightCLM7, he]

theorem order_two (rows : Rows) (h : Same 2 u v) (hz : MetricOrder rows z) :
    (augEinsteinMachineCoeff rows z u).1 = (augEinsteinMachineCoeff rows z v).1 := by
  have he (p : Fin 3 × Fin 3) : augRightCLM rows z u (Sum.inl p) =
      augRightCLM rows z v (Sum.inl p) := by
    simp [augRightCLM,
      same_zero h,same_one h (by decide),same_two h (by decide),show ∀ i j k p a, (augRightOpJet7 rows).c3 i j k z (Sum.inl p) a = 0 from hz]
  exact weight_ext he z

theorem metric_order (rows : Rows) {g K : Shrinking.Tensor} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    MetricOrder rows (jet 7 (fun y => (g y, K y)) x) := by
  intro i j k p a
  let z := jet 7 (fun y => (g y, K y)) x
  change ((augLeftInvJet4 rows).adjJet3.c3 i j k z *
    einsteinInMatJet0 (truncateTower (Nat.zero_le 7) z)) (Sum.inl p) a = 0
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun b _ => ?_
  apply mul_eq_zero_of_left
  change -(augLeftInvJet4 rows).c3 k j i
    (truncateTower (by decide : 4 ≤ 7) z) b (Sum.inl p) = 0
  unfold z
  rw [truncate_jet]
  have he := (augLeftInvJet4_eval rows hg hK).2.2.2 k j i
  change (augLeftInvJet4 rows).c3 k j i (jet 4 (fun y => (g y, K y)) x) = _ at he
  rw [he, augLeftInv_c3_inl_zero, neg_zero]

end Gromov.Physics.Scaling
