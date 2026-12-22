module

public import Gromov.Physics.CostLaw.Leading

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.CostLaw
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels

def node (i : Fin 10) (s : ℝ) : ℝ := if MomentTable.power i = 2 then s else 1

variable {s t : ℝ}

theorem node_pos (i : Fin 10) (hs : 0 < s) : 0 < node i s := by
  unfold node; split <;> positivity

theorem node_le (i : Fin 10) (hs : s ≤ 1) : node i s ≤ 1 := by
  unfold node; split <;> simp [hs]

theorem budget (i : Fin 10) (hs : 0 < s) (ht : |t| ≤ 1) :
    |node i s - t| * denom i s 0 + |t| * denom i s (node i s) ≤
      3 * node i s * denom i s t := by
  have ha := node_pos i hs
  have hb : |node i s-t| ≤ node i s + |t| := (abs_sub _ _).trans (by rw [abs_of_pos ha])
  apply (add_le_add_left (mul_le_mul_of_nonneg_right hb (denom_pos i hs 0).le) _).trans
  unfold denom
  rw [abs_zero,abs_of_pos ha]
  have h : MomentTable.power i = 0 ∨ MomentTable.power i = 1 ∨ MomentTable.power i = 2 := by
    unfold MomentTable.power; split_ifs <;> simp
  rcases h with h|h|h
  · simp [node,h]
    nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ s^8*(1+s^2) by positivity)]
  · simp [node,h]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show |t| * s^2 ≤ s^2 by exact mul_le_of_le_one_left (by positivity) ht)
      (show 0 ≤ s^8 by positivity), show 0 ≤ s^8*|t| by positivity]
  · simp only [node,h,ite_true,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
    nlinarith only [mul_nonneg (sq_nonneg (|t|-s)) (show 0 ≤ s^9 by positivity),
      show 0 ≤ s^11 by positivity, show 0 ≤ s^9*|t|^2 by positivity]

theorem interpolate (v : Fin 82 → ℝ) (i : Fin 10) (hs : 0 < s)
    (ht : |t| ≤ 1) {M : ℝ} (hm : 0 ≤ M)
    (h₀ : |short v i s 0| ≤ M * denom i s 0)
    (ha : |short v i s (node i s)| ≤ M * denom i s (node i s)) :
    |short v i s t| ≤ (3*M)*denom i s t := by
  have hp := node_pos i hs
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = |node i s * short v i s t| := by rw [abs_mul,abs_of_pos hp]
    _ ≤ |node i s - t| * |short v i s 0| + |t| * |short v i s (node i s)| := by
      rw [affine, ← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ |node i s - t| * (M*denom i s 0) + |t| * (M*denom i s (node i s)) := by gcongr
    _ = M*(|node i s - t| * denom i s 0 + |t| * denom i s (node i s)) := by ring
    _ ≤ M*(3 * node i s * denom i s t) := mul_le_mul_of_nonneg_left (budget i hs ht) hm
    _ = _ := by ring

end Gromov.Physics.CostLaw
