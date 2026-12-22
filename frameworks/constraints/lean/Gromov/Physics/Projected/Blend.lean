module

public import Gromov.Physics.Projected.Probe

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Transfer
open Gromov.Physics.Einstein.SharpCost

variable {ι : Type*} [Fintype ι]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r C : ℝ} {w : ι → ℝ}

def scale (r x : ℝ) : ℝ := r^3 * (|x|+r)

theorem scale_pos (hr : 0 < r) (x : ℝ) : 0 < scale r x := by unfold scale; positivity

theorem floor (hr : 0 < r) (x : ℝ) : r^4 ≤ scale r x := by
  have h := mul_nonneg (pow_pos hr 3).le (abs_nonneg x)
  unfold scale
  linarith

def diagonal (w : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) where
  toFun z i := w i * z i
  map_add' u v := by funext i; simp [mul_add]
  map_smul' a v := by funext i; simp [mul_left_comm]
  cont := by apply continuous_pi; intro i; exact continuous_const.mul (continuous_apply i)

def direction (w : ι → ℝ) := diagonal (fun i => if w i < 0 then -1 else 1)

omit [Fintype ι] in
theorem direction_apply (w z : ι → ℝ) (i : ι) :
    w i * direction w z i = |w i| * z i := by
  change w i * ((if w i < 0 then -1 else 1) * z i) = _
  split
  · rename_i h; rw [abs_of_neg h]; ring
  · rename_i h; rw [abs_of_nonneg (not_lt.mp h)]; ring

theorem direction_norm (w z : ι → ℝ) : ‖direction w z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => ?_
  change ‖(if w i < 0 then (-1 : ℝ) else 1) * z i‖ ≤ _
  split <;> simpa using norm_le_pi_norm z i

def normalized (r : ℝ) (w : ι → ℝ) (E : Y →L[ℝ] (ι → ℝ)) :=
  (diagonal (fun i => (scale r (w i))⁻¹)).comp E

omit [Fintype ι] in
theorem read (r : ℝ) (w : ι → ℝ) (E : Y →L[ℝ] (ι → ℝ)) (f : Y) (i : ι) :
    normalized r w E f i = E f i / scale r (w i) := by
  rw [div_eq_inv_mul]
  rfl

omit [Fintype ι] in
theorem scale_read (hr : 0 < r) (w : ι → ℝ) (E : Y →L[ℝ] (ι → ℝ)) (f : Y) (i : ι) :
    scale r (w i) * normalized r w E f i = E f i := by
  rw [read, mul_div_cancel₀ _ (scale_pos hr _).ne']

theorem normalized_bound (hr : 0 < r) (w : ι → ℝ) (E : Y →L[ℝ] (ι → ℝ))
    (f : Y) {M : ℝ} (hM : 0 ≤ M) :
    ‖normalized r w E f‖ ≤ M ↔ ∀ i, |E f i| ≤ scale r (w i) * M := by
  rw [pi_norm_le_iff_of_nonneg hM]
  apply forall_congr'
  intro i
  rw [Real.norm_eq_abs, read, abs_div, abs_of_pos (scale_pos hr _),
    div_le_iff₀ (scale_pos hr _), mul_comm M]

def combine (w : ι → ℝ) (U V : (ι → ℝ) →L[ℝ] X) :=
  U.comp (direction w) + V

theorem combine_bound (w : ι → ℝ) (U V : (ι → ℝ) →L[ℝ] X)
    (hu : ‖U‖ ≤ C) (hv : ‖V‖ ≤ C) : ‖combine w U V‖ ≤ 2*C := by
  have hc := (norm_nonneg U).trans hu
  refine (combine w U V).opNorm_le_bound (by positivity) fun z => ?_
  change ‖U (direction w z) + V z‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [two_mul, add_mul]
  exact add_le_add ((U.le_opNorm _).trans (mul_le_mul hu (direction_norm _ _) (norm_nonneg _) hc))
    ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))

theorem combine_error (hr : 0 < r) (hc : 0 ≤ C) (w : ι → ℝ) (L : X →L[ℝ] Y)
    (E : Y →L[ℝ] (ι → ℝ)) (U V : (ι → ℝ) →L[ℝ] X)
    (hu : ∀ z i, |E (L (U z)) i - r^3 * w i * z i| ≤ C * r^5 * ‖z‖)
    (hv : ∀ z i, |E (L (V z)) i - r^4 * z i| ≤ C * r^5 * ‖z‖) :
    ‖((normalized r w E).comp L).comp (combine w U V) -
      ContinuousLinearMap.id ℝ (ι → ℝ)‖ ≤ 2*C*r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*C*r*‖z‖)).mpr fun i => ?_
  change ‖normalized r w E (L (U (direction w z) + V z)) i - z i‖ ≤ _
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (scale_pos hr (w i))
  have he : scale r (w i) * (normalized r w E (L (U (direction w z) + V z)) i - z i) =
      (E (L (U (direction w z))) i - r^3 * w i * direction w z i) +
      (E (L (V z)) i - r^4 * z i) := by
    rw [mul_sub,scale_read hr,map_add,map_add,Pi.add_apply, mul_assoc (r^3),direction_apply]
    unfold scale
    ring
  conv_lhs => lhs; rw [← abs_of_pos (scale_pos hr (w i))]
  rw [← abs_mul, he]
  apply (abs_add_le _ _).trans
  have hu' := (hu (direction w z) i).trans
    (mul_le_mul_of_nonneg_left (direction_norm w z) (by positivity))
  apply (add_le_add hu' (hv z i)).trans
  calc
    _ = r^4 * (2*C*r*‖z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (floor hr _) (by positivity)

end Gromov.Physics.Projected.Transfer
