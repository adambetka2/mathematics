module

public import MassGap.Response.Dynamics

@[expose] public section
noncomputable section
set_option autoImplicit false
open Gromov.Quantum.Transfer Real Filter Topology YMMassGap.Bending
open scoped RealInnerProductSpace
namespace YMMassGap.Response

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T Q : H →L[ℝ] H} {Ω : H}

theorem estimate (B : Block T Ω) (hq : ∀ x, Q x + T (T (Q x)) = x - T (T x))
    (x : H) (r : ℝ) :
    ‖Q x - fraction r • x‖ ≤ (1+fraction r)*‖T (T x) - r^2 • x‖ := by
  let y := Q x - fraction r • x
  have hl : ‖y‖ ≤ ‖y+T (T y)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,← B.symm,real_inner_self_eq_norm_sq]
    linarith only [sq_nonneg ‖T y‖,sq_nonneg ‖T (T y)‖]
  have hid : (1+fraction r)*r^2 = 1-fraction r := by
    rw [fraction]
    field_simp
    ring
  have he : y + T (T y) = (1+fraction r) • (r^2 • x - T (T x)) := by
    dsimp only [y]
    rw [map_sub,map_sub,map_smul,map_smul,sub_add_sub_comm,hq,
        smul_sub,smul_smul,hid,sub_smul,add_smul,one_smul,one_smul]
    abel
  have hp : 0 ≤ 1+fraction r := by
    unfold fraction
    have hu : 0 < 1+r^2 := by positivity
    field_simp
    linarith
  rw [he,norm_smul,Real.norm_of_nonneg hp,norm_sub_rev (r^2 • x)] at hl
  exact hl

theorem readout (B : Block T Ω) (hq : ∀ x, Q x + T (T (Q x)) = x - T (T x))
    (S : Spectrum) {h : ℝ} (hh : 0 < h) (x : ℝ → H)
    (hy : ∀ᶠ t in atTop, ‖x t‖ = 1 ∧
      ⟪x t,T (T (x t))⟫ = Feedback.corr S (2*h) t ∧
      ‖T (T (x t))‖^2 = Feedback.corr S (4*h) t) :
    Tendsto (fun t => ⟪x t,Q (x t)⟫) atTop (𝓝 (fraction (exp (-h*S.edge)))) := by
  let r := exp (-h*S.edge)
  have h₂ : Tendsto (Feedback.corr S (2*h)) atTop (𝓝 (r^2)) := by
    rw [show r^2 = exp (-(2*h)*S.edge) by unfold r; rw [sq,← exp_add]; congr 1; ring]
    exact Feedback.corr_limit S (by positivity)
  have h₄ : Tendsto (Feedback.corr S (4*h)) atTop (𝓝 ((r^2)^2)) := by
    rw [show (r^2)^2 = exp (-(4*h)*S.edge) by
      unfold r; rw [sq,sq,← exp_add,← exp_add]; congr 1; ring]
    exact Feedback.corr_limit S (by positivity)
  have he : Tendsto (fun t => ‖T (T (x t)) - r^2 • x t‖^2) atTop (𝓝 0) := by
    have hl := (h₄.sub (h₂.const_mul (2*r^2))).add_const ((r^2)^2)
    rw [show (r^2)^2-2*r^2*r^2+(r^2)^2=0 by ring] at hl
    apply hl.congr'
    filter_upwards [hy] with t ht
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (x t),
        norm_smul,Real.norm_of_nonneg (sq_nonneg r),ht.1,ht.2.1,ht.2.2]
    ring
  have hn := he.sqrt
  simp only [sqrt_zero,sqrt_sq (norm_nonneg _)] at hn
  have hs := hn.const_mul (1+fraction r)
  rw [mul_zero] at hs
  have hu : ∀ᶠ t in atTop, |⟪x t,Q (x t)⟫-fraction r| ≤
      (1+fraction r)*‖T (T (x t)) - r^2 • x t‖ := by
    filter_upwards [hy] with t ht
    have hl := abs_real_inner_le_norm (x t) (Q (x t) - fraction r • x t)
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      ht.1,one_pow,mul_one,one_mul] at hl
    exact hl.trans (estimate B hq (x t) r)
  have hp : Tendsto (fun t => ⟪x t,Q (x t)⟫-fraction r) atTop (𝓝 0) := by
    have hz := hs.neg
    rw [neg_zero] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hz hs
      (hu.mono fun _ h => (abs_le.mp h).1) (hu.mono fun _ h => (abs_le.mp h).2)
  simpa only [sub_add_cancel,zero_add] using hp.add_const (fraction r)

end YMMassGap.Response
