module

public import MinimumWidth.GlobalFive
public import MinimumWidth.Powers.Evaluation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open scoped ContDiff
open Wave3.Width.GlobalFive

def weight (p : ℕ) (y : ℝ) : ℝ := (1+y^2)^((1/2:ℝ)*(p:ℝ)⁻¹)

def vertical (p : ℕ) (y : ℝ) : ℝ := weight p y * (1+y^2)^(-(1/2:ℝ))

lemma analytic_s : ContDiff ℝ ω sOfY :=
  contDiff_id.mul ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne one_add_sq_ne_zero)

lemma analytic_weight (p : ℕ) : ContDiff ℝ ω (weight p) :=
  (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne one_add_sq_ne_zero

lemma analytic_vertical (p : ℕ) : ContDiff ℝ ω (vertical p) :=
  (analytic_weight p).mul ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne
    one_add_sq_ne_zero)

lemma weight_p {p : ℕ} (hp : 0 < p) (y : ℝ) : weight p y ^ p * sOfY y = y := by
  have hp' : (p:ℝ) ≠ 0 := by positivity
  rw [weight, sOfY, ← Real.rpow_natCast, ← Real.rpow_mul (one_add_sq_pos y).le,
    mul_left_comm, ← Real.rpow_add (one_add_sq_pos y)]
  rw [mul_assoc, inv_mul_cancel₀ hp', mul_one, add_neg_cancel, Real.rpow_zero, mul_one]

lemma weight_s (p : ℕ) (y : ℝ) :
    weight p y * (1+y^2)^(-(3/2:ℝ)) = vertical p y * (1-sOfY y^2) := by
  rw [one_sub_sOfY_sq, vertical, mul_assoc, ← Real.rpow_neg_one,
    ← Real.rpow_add (one_add_sq_pos y)]
  norm_num

lemma weight_derivative (p : ℕ) (y : ℝ) :
    HasDerivAt (weight p) (vertical p y * ((p:ℝ)⁻¹*sOfY y)) y := by
  have h : HasDerivAt (fun t : ℝ => 1+t^2) (2*y) y := by
    simpa using ((hasDerivAt_id' y).pow 2).const_add (1:ℝ)
  refine (h.rpow_const (p := (1/2:ℝ)*(p:ℝ)⁻¹)
    (Or.inl (one_add_sq_ne_zero y))).congr_deriv ?_
  have hsq : ((1+y^2)^(-(1/2:ℝ)))^2 = (1+y^2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_sq_pos y).le]
    norm_num [Real.rpow_neg_one]
  rw [vertical, sOfY, weight, Real.rpow_sub_one (one_add_sq_ne_zero y),
    div_eq_mul_inv _ (1+y^2), ← hsq]
  ring

end Wave3.Width.Powers
end
