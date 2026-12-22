module

public import Gromov.Physics.Exponents.Real

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Exponents
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

def index (a : ℝ) : Fin 9 := ⟨min 8 ⌊2*a⌋₊,by omega⟩

theorem zero_rate (a : ℝ) : Rate 0 a := by
  refine ⟨1,1,one_pos,one_pos,fun _ _ _ _ _ => ⟨0,map_zero _,?_⟩⟩
  simp

theorem rate_index (f : Y) {a : ℝ} (ha : 0 ≤ a) : Rate f a ↔ Order f (index a).val := by
  rw [← rate_half]
  by_cases hf : f = 0
  · subst f; exact iff_of_true (zero_rate _) (zero_rate _)
  obtain ⟨d,hd,_,h,_⟩ := exact_powers hf
  rw [h,h,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2),Nat.cast_le]
  change ((d:ℝ)/2 ≤ a) ↔ d ≤ min 8 ⌊2*a⌋₊
  rw [le_min_iff,and_iff_right hd,Nat.le_floor_iff (by positivity)]
  constructor <;> intro <;> linarith

theorem rate_iff (f : Y) {a : ℝ} (ha : 0 ≤ a) :
    Rate f a ↔ ∀ i : Fin 26, 2*a < level i → basis (Moments.table f) i = 0 := by
  have he (i : Fin 26) : (index a).val < level i ↔ 2*a < level i := by
    have hi : level i ≤ 8 := by fin_cases i <;> decide
    change min 8 ⌊2*a⌋₊ < level i ↔ _
    rw [min_lt_iff,or_iff_right (not_lt.mpr hi),Nat.floor_lt (by positivity)]
  have hi := (index a).isLt
  rw [rate_index f ha,measured f _ (by omega),Profile.classified _ _ (by omega)]
  simp_rw [he]

theorem codimension {a : ℝ} (ha : 0 ≤ a) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔ Rate f a) ∧
      Module.finrank ℝ (Y ⧸ S) = (![26,24,16,15,10,8,2,2,0] : Fin 9 → ℕ) (index a) := by
  obtain ⟨S,hS,hq⟩ := CostLaw.ranks (index a)
  exact ⟨S,fun f => (hS f).trans (rate_index f ha).symm,hq⟩

theorem negative (f : Y) {a : ℝ} (ha : a < 0) : Rate f a ↔ f = 0 := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ zero_rate a⟩
  by_contra hf
  have he := necessary (lower_zero hf) h
  norm_num at he
  exact ha.not_ge he

end Gromov.Physics.Exponents
