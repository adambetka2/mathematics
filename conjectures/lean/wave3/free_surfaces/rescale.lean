module
public import wave3.free_surfaces.collar
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

open Asymptotics
variable {B : Plane → Plane} {H : Plane → V} {δ : ℝ} {x : Plane}

def shrink (B : Plane → Plane) (δ : ℝ) (x : Plane) := δ • B (δ⁻¹ • x)

lemma shrink_deriv (hb : ContDiff ℝ ∞ B) (hd : δ ≠ 0) (x : Plane) :
    HasFDerivAt (shrink B δ) (fderiv ℝ B (δ⁻¹ • x)) x := by
  have he := ((hb.differentiable (by simp) (δ⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x (𝕜 := ℝ)).const_smul δ⁻¹)).const_smul δ
  convert! he using 1
  apply ContinuousLinearMap.ext
  intro u
  simp [hd]

lemma first (hb : ContDiff ℝ ∞ B) (hd : δ ≠ 0)
    (hh : DifferentiableAt ℝ H (shrink B δ x)) (u : Plane) :
    D u (H ∘ shrink B δ) x =
      fderiv ℝ H (shrink B δ x) (fderiv ℝ B (δ⁻¹ • x) u) := by
  unfold D
  rw [(hh.hasFDerivAt.comp x (shrink_deriv hb hd x)).fderiv]
  rfl

def second (B : Plane → Plane) (H : Plane → V) (u v : Plane) (δ : ℝ) (z : Plane) :=
  (δ⁻¹ • fderiv ℝ H (δ • B z)) (fderiv ℝ (fderiv ℝ B) z u v) +
  fderiv ℝ (fderiv ℝ H) (δ • B z) (fderiv ℝ B z u) (fderiv ℝ B z v)

lemma twice (hb : ContDiff ℝ ∞ B) (hd : δ ≠ 0)
    (hh : ContDiffAt ℝ ∞ H (shrink B δ x)) (u v : Plane) :
    D u (D v (H ∘ shrink B δ)) x = second B H u v δ (δ⁻¹ • x) := by
  have hB := shrink_deriv hb hd x
  have he : D v (H ∘ shrink B δ) =ᶠ[𝓝 x]
      fun y => fderiv ℝ H (shrink B δ y) (fderiv ℝ B (δ⁻¹ • y) v) := by
    filter_upwards [hB.continuousAt.eventually
      ((hh.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with y hy
    exact first hb hd (hy.differentiableAt (by simp)) v
  have ha := ((hh.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp x hB
  have hg := ((((hb.contDiffAt (x := δ⁻¹ • x)).fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_id x (𝕜 := ℝ)).const_smul δ⁻¹)).clm_apply (hasFDerivAt_const v x)
  rw [(D_eq he u).eq_of_nhds]
  unfold D
  erw [(ha.clm_apply hg).fderiv]
  simp [second,shrink]

lemma little {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : Plane → W}
    (hg : HasFDerivAt G (0 : Plane →L[ℝ] W) 0) (h0 : G 0 = 0)
    (hb : Continuous B) (z : Plane) :
    ContinuousAt (fun p : ℝ × Plane => p.1⁻¹ • G (p.1 • B p.2)) (0,z) := by
  let L := 𝓝 ((0:ℝ),z)
  have he : G =o[𝓝 (0:Plane)] id := by simpa [h0] using! hg.isLittleO
  have ho : (fun p : ℝ × Plane => p.1 • B p.2) =O[L] Prod.fst := by
    apply IsBigO.of_bound (‖B z‖+1)
    have hc : ContinuousAt (fun p : ℝ × Plane => ‖B p.2‖) (0,z) := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds (show ‖B z‖ < ‖B z‖+1 by linarith))] with p hp
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)
  have ht : Tendsto (fun p : ℝ × Plane => p.1 • B p.2) L (𝓝 0) := by
    simpa [L] using (show Continuous (fun p : ℝ × Plane => p.1 • B p.2) by fun_prop).tendsto (0,z)
  have hn := ((he.comp_tendsto ht).trans_isBigO ho).norm_norm.tendsto_div_nhds_zero
  unfold ContinuousAt
  simp only [inv_zero,zero_smul]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_smul,norm_inv,Function.comp_apply,id_eq,div_eq_inv_mul] using hn

end Wave3.FreeSurfaces
