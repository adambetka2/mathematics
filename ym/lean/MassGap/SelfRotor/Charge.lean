module

public import MassGap.Response.Bridge
public import MassGap.Turning.Link

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

variable {H : Type*} [NormedAddCommGroup H]

theorem star (d : Fin 3 → Fin 6 → H) :
    ∑ i, ‖∑ j, d i j‖^2 ≤ 6 * ∑ i, ∑ j, ‖d i j‖^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin 6 => (1:ℝ)) (fun j => ‖d i j‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_ofNat] at h
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) h

theorem gauss (d : Fin 3 → Fin 6 → H) (x : H) (E : ℝ)
    (action : ∑ i, ‖∑ j, d i j‖^2 = 2*‖x‖^2)
    (electric : ∑ i, ∑ j, ‖d i j‖^2 ≤ E) : ‖x‖^2 / 3 ≤ E := by
  linarith only [star d, action, electric]

theorem color_decay {R : ℝ} (hR : 0 ≤ R) {v : ℝ → H} {E : ℝ → ℝ}
    (hc : ContinuousOn v (Icc 0 R))
    (hf : ∀ s ∈ Ioo 0 R, HasDerivAt (fun t => ‖v t‖^2) (-2*E s) s)
    (hg : ∀ s ∈ Ioo 0 R, ‖v s‖^2 / 3 ≤ E s) :
    ‖v R‖ ≤ exp (-(R/3))*‖v 0‖ := by
  let g (t : ℝ) := exp (2*t/3)*‖v t‖^2
  have hd (s : ℝ) (hs : s ∈ Ioo 0 R) : HasDerivAt g
      (exp (2*s/3)*(2/3)*‖v s‖^2 + exp (2*s/3)*(-2*E s)) s := by
    have hu : HasDerivAt (fun t => 2*t/3) (2/3) s := by
      simpa using ((hasDerivAt_id' s).const_mul 2).div_const 3
    exact hu.exp.mul (hf s hs)
  have hm : AntitoneOn g (Icc 0 R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R)
      ((show ContinuousOn (fun t : ℝ => exp (2*t/3)) (Icc 0 R) by fun_prop).mul
       (hc.norm.pow 2)) (f' := fun s => exp (2*s/3)*(2/3)*‖v s‖^2 + exp (2*s/3)*(-2*E s))
    · rw [interior_Icc]
      exact fun s hs => (hd s hs).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      nlinarith only [mul_le_mul_of_nonneg_left (hg s hs) (exp_pos (2*s/3)).le]
  have h := hm (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR
  simp only [g,mul_zero,zero_div,exp_zero,one_mul] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← Real.exp_natCast_mul,show (↑(2:ℕ):ℝ)* -(R/3) = -(2*R/3) by norm_num; ring,
    Real.exp_neg,← div_eq_inv_mul]
  rw [le_div_iff₀ (exp_pos _),mul_comm]
  exact h

theorem duhamel [NormedSpace ℝ H] [CompleteSpace H] {R M : ℝ} (hR : 0 ≤ R)
    {Y F : ℝ → H} (hc : ContinuousOn Y (Icc 0 R))
    (hd : ∀ s ∈ Ioo 0 R, HasDerivAt Y (-F s) s)
    (hi : IntervalIntegrable F volume 0 R)
    (hb : ‖Y R‖ ≤ exp (-(R/3))*M) :
    ‖Y 0 - ∫ s in (0:ℝ)..R, F s‖ ≤ exp (-(R/3))*M := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc
    (f' := fun s => -F s) hd hi.neg
  rw [intervalIntegral.integral_neg] at h
  rw [show (Y 0 - ∫ s in (0:ℝ)..R, F s) = Y R by
    rw [sub_eq_add_neg, h, add_sub_cancel]]
  exact hb

end YMMassGap.SelfRotor
