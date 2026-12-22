module

public import MassGap.Response.Prediction
public import MassGap.Feedback.Consequences

@[expose] public section
noncomputable section
set_option autoImplicit false
open Gromov.Quantum.Transfer Real
open scoped RealInnerProductSpace
namespace YMMassGap.Response

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {Ω : H} {q : ℝ}

def fraction (q : ℝ) := (1-q^2)/(1+q^2)

def Floor (T : H →L[ℝ] H) (Ω : H) (η : ℝ) : Prop :=
  ∀ x u, ⟪x,Ω⟫ = 0 → ⟪u,Ω⟫ = 0 → η * ‖x‖^2 ≤ loss T x u

theorem certificate (B : Block T Ω) (q : ℝ) (x u : H) :
    q^2*((1+q^2)*loss T x u - (1-q^2)*‖x‖^2) =
      2*‖(q^2:ℝ) • x - (1+q^2:ℝ) • T u‖^2 +
      2*(1+q^2)*(q^2*‖u‖^2-‖T u‖^2) := by
  rw [loss,B.symm,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1+q^2)]
  ring

theorem floor_iff_norm (B : Block T Ω) (hq : 0 < q) :
    Floor T Ω (fraction q) ↔ ∀ u, ⟪u,Ω⟫ = 0 → ‖T u‖ ≤ q*‖u‖ := by
  constructor
  · intro hf u hu
    let x := ((1+q^2)/q^2) • T u
    have hx : ⟪x,Ω⟫ = 0 := by
      unfold x
      rw [real_inner_smul_left,B.symm,B.fixed,hu,mul_zero]
    have h := hf x u hx hu
    rw [fraction,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
    have hc := certificate B q x u
    have he : (q^2:ℝ) • x = (1+q^2:ℝ) • T u := by
      unfold x
      rw [smul_smul,mul_div_cancel₀ _ (by positivity : q^2 ≠ 0)]
    rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hc
    have hr : 0 ≤ 2*(1+q^2)*(q^2*‖u‖^2-‖T u‖^2) := by
      rw [← hc,mul_comm (1+q^2)]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hr (by positivity))
  · intro hc x u _ hu
    have h := pow_le_pow_left₀ (norm_nonneg _) (hc u hu) 2
    rw [mul_pow] at h
    have hh : 0 ≤ q^2*((1+q^2)*loss T x u - (1-q^2)*‖x‖^2) := by
      rw [certificate B]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr h))
    rw [fraction,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (loss _ _ _)]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

theorem floor_iff_form (B : Block T Ω) (hq : 0 < q) :
    Floor T Ω (fraction q) ↔ Coercive T Ω (1-q) := by
  rw [floor_iff_norm B hq]
  constructor
  · intro hn x hx
    have hu := (real_inner_le_norm x (T x)).trans
      (mul_le_mul_of_nonneg_left (hn x hx) (norm_nonneg _))
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
    linarith only [hu]
  · intro hf u hu
    simpa only [sub_sub_cancel] using hf.contract B (by linarith) hu

theorem physical_iff (S : ContinuousOSSystem) {m h : ℝ} (hm : 0 < m) (hh : 0 < h) :
    Floor (osContSemigroup S h) (osContVac S) (fraction (exp (-m*h))) ↔
      HasContinuousGap (osContSemigroup S) (osContVac S) m := by
  rw [floor_iff_form (blockCont S hh.le) (exp_pos _),continuous_iff_block S hm hh]

theorem cylinder {g2 L m h : ℝ} (hg : 0 < g2) (hl : 0 < L)
    (hm : 0 < m) (hh : 0 < h) :
    Floor (osContSemigroup (ym2DCylinderOS g2 L hg hl) h)
      (osContVac (ym2DCylinderOS g2 L hg hl)) (fraction (exp (-m*h))) ↔
      m ≤ (3/8 : ℝ)*g2*L := by
  rw [physical_iff _ hm hh,continuous_iff_repairs _ hm hh (le_refl 0) zero_lt_one]
  exact cylinder_repairs_iff hg hl hm hh (le_refl 0) zero_lt_one

theorem wilson {b : ℝ} (hb : 0 < b ∧ b < 1 / 72) :
    Floor (osTransfer (wilson4DInfiniteOS b hb)) (osVac (wilson4DInfiniteOS b hb))
      (fraction (exp (-Feedback.rate b))) := by
  rw [floor_iff_form (blockOS _) (exp_pos _),← gap_iff_coercive (blockOS _) (Feedback.wilson_gap hb).2]
  exact (Feedback.wilson_gap hb).1

end YMMassGap.Response
