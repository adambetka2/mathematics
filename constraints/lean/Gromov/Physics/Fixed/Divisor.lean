module

public import Gromov.Physics.Fixed.Scalar

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Fixed
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

def index (i : Fin 10) (t : ℝ) : ℕ := if t = 0 ∧ 6 ≤ i.val then 10 else 8

theorem weight_zero (i : Fin 10) (t : ℝ) :
    |t|^MomentTable.power i = 0 ↔ t = 0 ∧ 6 ≤ i.val := by
  fin_cases i <;> norm_num [MomentTable.power]

theorem divisor (i : Fin 10) (t : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      c*s^(index i t) ≤ denom i s t ∧ denom i s t ≤ C*s^(index i t) := by
  by_cases h : t = 0 ∧ 6 ≤ i.val
  · refine ⟨1,1,one_pos,one_pos,fun s hs _ => ?_⟩
    rw [CostLaw.denom,(weight_zero i t).mpr h,index,ite_eq_left h]
    constructor <;> exact le_of_eq (by ring)
  · let c := |t|^MomentTable.power i
    have hc : 0 < c := lt_of_le_of_ne (by unfold c; positivity) (Ne.symm (mt (weight_zero i t).mp h))
    refine ⟨c,c+1,hc,by positivity,fun s hs hs' => ?_⟩
    rw [index,ite_eq_right h]
    change c*s^8 ≤ s^8*(c+s^2) ∧ s^8*(c+s^2) ≤ (c+1)*s^8
    rw [mul_comm c,mul_comm (c+1)]
    constructor <;> gcongr <;> nlinarith

end Gromov.Physics.Fixed
