module

public import Gromov.Physics.Sobolev.Weight

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sobolev
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation
open scoped NNReal ENNReal Topology
open Gromov.Physics.Dilation (insert)

def C := supConst + 1
theorem C_ge : 1 ≤ C := le_add_of_nonneg_left sup_nonneg
theorem C_pos : 0 < C := lt_of_lt_of_le one_pos C_ge

def cost := 9 + 3 + ((sconst D * 9)^2 + (sconst M * 3)^2)
theorem cost_pos : 0 < cost := by unfold cost; positivity

theorem single (v : Tests) :
    ∃ w, Controlled w cost ∧ ∀ x ∈ ball, ∀ u : ℝ, 0 ≤ u → u^2 * w x ≤ 1 →
      ‖stretch u 2 (perturb v x)‖ ≤ C * ‖Dilation.insert v‖ := by
  let a := ‖Dilation.insert v‖
  have ha : 0 ≤ a := norm_nonneg _
  obtain ⟨hh,h⟩ := weight1 (jac (jac (mat v.1))) ha (by norm_num) (h_grad v)
  obtain ⟨hk,k⟩ := weight1 (jac (mat v.2)) ha (by norm_num) (k_grad v)
  obtain ⟨hf,f⟩ := weight2 (jac (mat v.1)) (h_four v)
  obtain ⟨hg,g⟩ := weight2 (mat v.2) (k_four v)
  refine ⟨_,(hh.add hk).add (hf.add hg),fun x hx u hu hw => ?_⟩
  have ht : a ≤ C*a := le_mul_of_one_le_left ha C_ge
  simp only [Pi.add_apply] at hw
  have h1 {z b : ℝ} (hz : z = b*a) (hb : u^2 * b ≤ 1) : u^2*z ≤ C*a := by
    rw [hz,← mul_assoc]
    exact (mul_le_of_le_one_left ha hb).trans ht
  have h2 {z b : ℝ} (hz : z^2 = b*a^2) (hb : u^2 * b ≤ 1) : u*z ≤ C*a := by
    refine le_trans (b := a) ?_ ht
    apply le_of_sq_le_sq _ ha
    rw [mul_pow,hz,← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg a) hb
  have hhn := hh.pos x
  have hkn := hk.pos x
  have hfn := hf.pos x
  have hgn := hg.pos x
  have hmono := fun {y : ℝ} (hy : y ≤
      w1 (jac (jac (mat v.1))) a x + w1 (jac (mat v.2)) a x +
      (w2 (jac (mat v.1)) a x + w2 (mat v.2) a x)) =>
    (mul_le_mul_of_nonneg_left hy (sq_nonneg u)).trans hw
  exact norm_bound v x hu
    ((h_sup v hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha))
    (h2 (f x) (hmono (by linarith))) (h2 (g x) (hmono (by linarith)))
    (h1 (h x) (hmono (by linarith))) (h1 (k x) (hmono (by linarith)))

def total := lpNorm (fun _ : E => (1:ℝ)) 2 μB + (cost + cost + cost)
theorem total_pos : 0 < total := add_pos_of_nonneg_of_pos lpNorm_nonneg
  (add_pos (add_pos cost_pos cost_pos) cost_pos)

theorem triple (v w : Tests) :
    ∃ W, Controlled W total ∧ ∀ x ∈ ball,
      ∃ u ∈ Set.Icc (0:ℝ) 1, W x * u^2 = 1 ∧
        ‖stretch u 2 (perturb v x)‖ ≤ C * ‖Dilation.insert v‖ ∧
        ‖stretch u 2 (perturb w x)‖ ≤ C * ‖Dilation.insert w‖ ∧
        ‖stretch u 2 (perturb v x - perturb w x)‖ ≤
          C * ‖Dilation.insert v - Dilation.insert w‖ := by
  obtain ⟨P,hP,hv⟩ := single v
  obtain ⟨Q,hQ,hw⟩ := single w
  obtain ⟨R,hR,hd⟩ := single (v-w)
  have hc : Controlled (fun _ => 1) (lpNorm (fun _ : E => (1:ℝ)) 2 μB) :=
    ⟨fun _ => zero_le_one,memLp_const _,le_rfl⟩
  refine ⟨_,hc.add ((hP.add hQ).add hR),fun x hx => ?_⟩
  let d := 1 + (P x + Q x + R x)
  have hp := hP.pos x
  have hq := hQ.pos x
  have hr := hR.pos x
  have hn : 1 ≤ d := by unfold d; linarith
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hn
  let u := (Real.sqrt d)⁻¹
  have hu : 0 ≤ u := by unfold u; positivity
  have hl : u ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn)
  have he : d * u^2 = 1 := by
    unfold u
    rw [inv_pow,Real.sq_sqrt hd0.le,mul_inv_cancel₀ hd0.ne']
  have hb (z : ℝ) (hz : z ≤ d) : u^2*z ≤ 1 :=
    (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans_eq ((mul_comm _ _).trans he)
  refine ⟨u,⟨hu,hl⟩,he,hv x hx u hu (hb _ (by unfold d; linarith)),
    hw x hx u hu (hb _ (by unfold d; linarith)),?_⟩
  rw [← perturb_sub,← Dilation.insert_sub]
  exact hd x hx u hu (hb _ (by unfold d; linarith))

end Gromov.Physics.Sobolev
