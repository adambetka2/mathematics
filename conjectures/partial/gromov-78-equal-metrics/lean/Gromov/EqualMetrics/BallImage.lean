module

public import Gromov.EqualMetrics.CommonMaps
public import Gromov.Physics.Antipodal.BorsukUlam
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Set Metric MeasureTheory Gromov.Targets

lemma antipodal_bound {H : R n → R n} {x y : R n} {t : ℝ} (ht : |t| ≤ 1)
    (hx : ‖H x - x‖ < 1/4) (hx' : ‖H (-x) - -x‖ < 1/4) (hy : ‖y‖ < 1/4)
    (he : (1+t) • (H x - y) = (1-t) • (H (-x) - y)) :
    ‖x‖ < 1 := by
  let e (z : R n) := (H z - z) - y
  have ha : ‖e x‖ ≤ 1/2 :=
    (norm_sub_le_of_le hx.le hy.le).trans (by norm_num)
  have hb : ‖e (-x)‖ ≤ 1/2 :=
    (norm_sub_le_of_le hx'.le hy.le).trans (by norm_num)
  have hu : (2:ℝ) • x = (1-t) • e (-x) - (1+t) • e x := by
    unfold e
    calc
      _ = (1-t) • ((H (-x) - -x) - y) - (1+t) • ((H x - x) - y) +
          ((1+t) • (H x - y) - (1-t) • (H (-x) - y)) := by module
      _ = _ := by rw [he,sub_self,add_zero]
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have hs : ‖(2:ℝ) • x‖ ≤ (1-t) * (1/2) + (1+t) * (1/2) := by
    rw [hu]
    apply norm_sub_le_of_le <;> rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    · exact mul_le_mul_of_nonneg_left hb (by linarith)
    · exact mul_le_mul_of_nonneg_left ha (by linarith)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
  linarith

lemma ball_image {H : R n → R n} (hc : Continuous H)
    (h : ∀ x : R n, ‖x‖ ≤ 1 → ‖H x - x‖ < 1/4) : ball 0 (1/4) ⊆ range H := by
  intro y hy
  rw [mem_ball,dist_zero_right] at hy
  let F (z : R n × ℝ) := (1+z.2) • (H z.1 - y)
  have hf : Continuous F := by unfold F; fun_prop
  have hr : Module.finrank ℝ (R n × ℝ) = n+1 := by
    rw [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self]
  obtain ⟨⟨x,t⟩,ht,he⟩ := Physics.Antipodal.borsuk_ulam zero_lt_one
    (Module.finBasisOfFinrankEq ℝ _ hr).linearIndependent hf.continuousOn
  change (1+t) • (H x - y) = (1 + -t) • (H (-x) - y) at he
  rw [← sub_eq_add_neg] at he
  change max ‖x‖ ‖t‖ = 1 at ht
  rw [Real.norm_eq_abs] at ht
  obtain ⟨hx,ht'⟩ := max_le_iff.mp ht.le
  have hu := antipodal_bound ht' (h x hx) (h (-x) (by rwa [norm_neg])) hy he
  have hv : |t| = 1 := le_antisymm ht' ((le_max_iff.mp ht.ge).resolve_left hu.not_ge)
  rcases (abs_eq zero_le_one).mp hv with ht|ht
  · subst t
    rw [sub_self,zero_smul] at he
    exact ⟨x,sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))⟩
  · subst t
    rw [add_neg_cancel,zero_smul] at he
    exact ⟨-x,sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_left (by norm_num))⟩

lemma derivative_detects {H : R n → R n} (hc : Differentiable ℝ H)
    (h : ∀ x : R n, ‖x‖ ≤ 1 → ‖H x - x‖ < 1/4) :
    ∃ x, Function.Injective (fderiv ℝ H x) := by
  by_contra! hbad
  have hdet (x : R n) : (fderiv ℝ H x).det = 0 := by
    let L := (fderiv ℝ H x).toLinearMap
    by_contra hh
    have hu : IsUnit L := (LinearMap.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hh)
    exact hbad x ((Module.End.isUnit_iff L).mp hu).1
  let μ : Measure (R n) := Measure.addHaar
  have hz : μ (H '' univ) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x _ => (hc x).hasFDerivAt.hasFDerivWithinAt) (fun x _ => hdet x)
  rw [image_univ] at hz
  exact (measure_ball_pos μ 0 (by norm_num : (0:ℝ) < 1/4)).ne'
    (measure_mono_null (ball_image hc.continuous h) hz)

end Gromov.EqualMetrics.Folding
end
