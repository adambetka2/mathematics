module

public import MassGap.AxisContinuum.Boost
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Set Gromov.Physics
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} {x : H}

theorem mink_time (p : X) (t : ℝ) : mink p (time t) = p 0 * t := by
  norm_num [mink, sign, Fin.sum_univ_four, time, eVec, Pi.single_apply]

theorem cos_fixed {t : ℝ} (h : S.U (time t) x = x) :
    ∀ᵐ p ∂S.law x, Real.cos (p 0 * t) = 1 := by
  have := S.finite x
  let f (p : X) := Complex.exp ((↑(p 0 * t) : ℂ) * Complex.I)
  have hf : Integrable f (S.law x) := by
    refine (integrable_const (1:ℝ)).mono' (show Continuous f by unfold f; fun_prop).aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le
  have he : ∫ p, f p ∂S.law x = inner ℂ x x := by
    have e := S.fourier x (time t)
    rw [h] at e
    simpa only [f, mink_time, mul_comm Complex.I] using e.symm
  have hr : (∫ p, Real.cos (p 0 * t) ∂S.law x) = ‖x‖^2 := by
    have e := integral_re hf
    rw [he] at e
    change (∫ p, (f p).re ∂S.law x) = (inner ℂ x x).re at e
    rw [← show (inner ℂ x x).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x]
    simpa only [f, Complex.exp_ofReal_mul_I_re] using e
  have hi : Integrable (fun p : X => Real.cos (p 0 * t)) (S.law x) := by
    refine (integrable_const (1:ℝ)).mono' (show Continuous (fun p : X => Real.cos (p 0 * t)) by
      fun_prop).aestronglyMeasurable ?_
    exact Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
  have hn : 0 ≤ᵐ[S.law x] (fun p => 1 - Real.cos (p 0 * t)) :=
    Eventually.of_forall fun _ => sub_nonneg.mpr (Real.cos_le_one _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const 1).sub hi)).mp
    (by rw [integral_sub (integrable_const _) hi, integral_const, S.mass, hr,
      smul_eq_mul, mul_one, sub_self])
  filter_upwards [hz] with p hp using (sub_eq_zero.mp hp).symm

theorem energy_zero (h : ∀ t, S.U (time t) x = x) :
    ∀ᵐ p ∂S.law x, p 0 = 0 := by
  have hc : ∀ᵐ p ∂S.law x, ∀ n : ℕ, Real.cos (p 0 * (1 / (n:ℝ))) = 1 :=
    ae_all_iff.mpr fun n => cos_fixed (h _)
  filter_upwards [S.cone x, hc] with p hp hm
  obtain ⟨n,hn⟩ := exists_nat_gt (p 0 / (2 * Real.pi))
  have hs : 0 < (n : ℝ) := lt_of_le_of_lt (div_nonneg hp.1 (by positivity)) hn
  have hi : p 0 * (1 / (n:ℝ)) < 2 * Real.pi := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hs, mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hn
  have hl : -(2 * Real.pi) < p 0 * (1 / (n:ℝ)) :=
    lt_of_lt_of_le (by exact neg_neg_of_pos (by positivity))
      (mul_nonneg hp.1 (by positivity))
  exact (mul_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt hl hi).mp (hm n))).resolve_right
    (by positivity)

theorem vacuum_line (h : ∀ t, S.U (time t) x = x) :
    x = inner ℂ S.Ω x • S.Ω := by
  have hc : ∀ t, S.U (time t) (S.center x) = S.center x := by
    intro t
    simp [Sector.center, h, S.u_vac]
  have ha : (univ : Set X) =ᵐ[S.law (S.center x)] {p | p 0 = 0} := by
    filter_upwards [energy_zero hc] with p hp
    exact iff_of_true (mem_univ _) hp
  have he := measureReal_congr ha
  rw [S.mass, S.atom, S.centered, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  exact sub_eq_zero.mp (show S.center x = 0 from norm_eq_zero.mp (sq_eq_zero_iff.mp he))

theorem vacuum_of_space (F : Fields g S) (hx : ∀ z, S.U (space z) x = x) :
    x = inner ℂ S.Ω x • S.Ω :=
  vacuum_line (time_fixed F hx)

end YMMassGap.AxisContinuum
