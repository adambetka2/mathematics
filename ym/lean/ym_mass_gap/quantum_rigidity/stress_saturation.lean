module

public import ym_mass_gap.quantum_rigidity.stress_innovation
import Mathlib.Analysis.Real.Sqrt

/-!
# Removing the far pin and attaining the drop, stress-innovation.md §4

The Hilbert space may change at each cutoff and period. The near-slice
approximation, reflected readings and translation identities are inputs.
All estimates use the projected norms, never the ordinary norm of the mark.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter YMMassGap.StressInnovation
open scoped ComplexInnerProductSpace Topology
namespace YMMassGap.StressSaturation

section Estimates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (S : Submodule ℂ E) [S.HasOrthogonalProjection]

theorem projection_error (F f : E) (hf : f ∈ S) :
    ‖S.starProjection F - f‖ ≤ ‖F - f‖ := by
  simpa only [map_sub, Submodule.starProjection_eq_self_iff.mpr hf]
    using S.norm_starProjection_apply_le (F-f)

theorem variance_error (F f H : E) :
    |‖S.starProjection f‖ - ‖H‖| ≤ ‖F-f‖ + ‖H-S.starProjection F‖ := by
  refine (abs_norm_sub_norm_le _ _).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (S.starProjection F) _).trans ?_)
  rw [← map_sub, norm_sub_rev F f, norm_sub_rev H]
  exact add_le_add_left (S.norm_starProjection_apply_le (f-F)) _

theorem difference_error (R : E →ₗᵢ[ℂ] E) (F f : E) (hf : f ∈ S) :
    ‖difference S R F - (f - R f)‖ ≤ 2 * ‖F-f‖ := by
  unfold difference
  rw [sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  rw [← map_sub, R.norm_map, two_mul]
  exact add_le_add (projection_error S F f hf) (projection_error S F f hf)

/-- The projection on both slab pins preserves the pairing against R f.
The two remaining errors each use just one factor of the approximation. -/
theorem cross_error (R : E →ₗᵢ[ℂ] E) (F f K : E) (hf : f ∈ S) (hr : R f ∈ S)
    (shift : (⟪F,R f⟫).re = (⟪K,f⟫).re) :
    |(⟪S.starProjection F,R (S.starProjection F)⟫).re - (⟪K,F⟫).re| ≤
      (‖F‖ + ‖K‖) * ‖F-f‖ := by
  have mid : (⟪S.starProjection F,R f⟫).re = (⟪K,f⟫).re := by
    rw [S.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hr, shift]
  have estimate (x y z : E) :
      |(⟪x,y⟫).re - (⟪x,z⟫).re| ≤ ‖x‖ * ‖y-z‖ := by
    rw [← Complex.sub_re, ← inner_sub_right]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [add_mul]
  apply (abs_sub_le _ (⟪K,f⟫).re _).trans
  apply add_le_add
  · rw [← mid]
    apply (estimate _ _ _).trans
    rw [← map_sub, R.norm_map]
    exact mul_le_mul (S.norm_starProjection_apply_le F) (projection_error S F f hf)
      (norm_nonneg _) (norm_nonneg _)
  · rw [abs_sub_comm]
    exact estimate _ _ _

end Estimates

section Limits
variable {ι : Type*} {l : Filter ι} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  {F f H K : ∀ i, E i} {D D₂ D₄ : ℝ}

private theorem transfer {x y e : ι → ℝ} {a : ℝ} (hy : Tendsto y l (𝓝 a))
    (he : Tendsto e l (𝓝 0)) (h : ∀ᶠ i in l, |x i - y i| ≤ e i) :
    Tendsto x l (𝓝 a) := by
  have low := hy.sub he
  have high := hy.add he
  rw [sub_zero] at low
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [h] with i hi
    linarith only [(abs_le.mp hi).1]
  · filter_upwards [h] with i hi
    linarith only [(abs_le.mp hi).2]

omit [∀ i, InnerProductSpace ℂ (E i)] in
private theorem norm_limit (h : Tendsto (fun i => ‖F i‖^2) l (𝓝 D)) :
    Tendsto (fun i => ‖F i‖) l (𝓝 (Real.sqrt D)) := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt

/-- Equation (8). P represents the earlier single slice and H the translated
two-pin prediction. The variance is the squared projection residual of f. -/
theorem variance_limit (P : ∀ i, Submodule ℂ (E i)) [∀ i, (P i).HasOrthogonalProjection]
    (hF : Tendsto (fun i => ‖F i‖^2) l (𝓝 D))
    (hH : Tendsto (fun i => ‖H i‖^2) l (𝓝 D₂))
    (near : Tendsto (fun i => ‖F i - f i‖) l (𝓝 0))
    (far : Tendsto (fun i => ‖H i - (P i).starProjection (F i)‖) l (𝓝 0)) :
    Tendsto (fun i => ‖f i - (P i).starProjection (f i)‖^2) l (𝓝 (D-D₂)) := by
  have a : Tendsto (fun i => ‖f i‖) l (𝓝 (Real.sqrt D)) := by
    apply transfer (norm_limit hF) near
    filter_upwards with i
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  have e := near.add far
  rw [add_zero] at e
  have b : Tendsto (fun i => ‖(P i).starProjection (f i)‖) l (𝓝 (Real.sqrt D₂)) :=
    transfer (norm_limit hH) e (Eventually.of_forall fun i => variance_error _ _ _ _)
  have out := (a.pow 2).sub (b.pow 2)
  by_cases h : l = ⊥
  · simp [h]
  have : l.NeBot := ⟨h⟩
  rw [Real.sq_sqrt (ge_of_tendsto hF (Eventually.of_forall fun i => sq_nonneg _)),
    Real.sq_sqrt (ge_of_tendsto hH (Eventually.of_forall fun i => sq_nonneg _))] at out
  apply out.congr'
  filter_upwards with i
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (Submodule.starProjection_inner_eq_zero (f i) _ ((P i).starProjection_apply_mem (f i)))
  simp only [sub_add_cancel, ← sq] at h
  linarith only [h]

/-- Saturation of the optimum (3). S represents the two slab endpoints,
R the slab reflection and K the prediction at separation n+4. -/
theorem saturation (S : ∀ i, Submodule ℂ (E i)) [∀ i, (S i).HasOrthogonalProjection]
    (R : ∀ i, E i →ₗᵢ[ℂ] E i)
    (hF : Tendsto (fun i => ‖F i‖^2) l (𝓝 D))
    (hK : Tendsto (fun i => ‖K i‖^2) l (𝓝 D₄))
    (near : Tendsto (fun i => ‖F i - f i‖) l (𝓝 0))
    (pair : Tendsto (fun i => (⟪K i,F i⟫).re) l (𝓝 D₂))
    (pins : ∀ᶠ i in l, f i ∈ S i ∧ R i (f i) ∈ S i ∧
      (⟪F i,R i (f i)⟫).re = (⟪K i,f i⟫).re) :
    Tendsto (fun i => ‖difference (S i) (R i) (F i)‖^2 / 2) l (𝓝 (D-D₂)) := by
  let L := fun i => (S i).starProjection (F i)
  have e := ((norm_limit hF).add (norm_limit hK)).mul near
  rw [mul_zero] at e
  have cross : Tendsto (fun i => (⟪L i,R i (L i)⟫).re) l (𝓝 D₂) := by
    apply transfer pair e
    filter_upwards [pins] with i hi
    exact cross_error (S i) (R i) _ _ _ hi.1 hi.2.1 hi.2.2
  have a : Tendsto (fun i => ‖L i‖) l (𝓝 (Real.sqrt D)) := by
    apply transfer (norm_limit hF) (show Tendsto (fun i => 2 * ‖F i - f i‖) l (𝓝 0) by
      simpa using near.const_mul 2)
    filter_upwards [pins] with i hi
    apply (abs_norm_sub_norm_le _ _).trans
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f i) _).trans
    rw [norm_sub_rev (f i), two_mul]
    exact add_le_add (projection_error _ _ _ hi.1) le_rfl
  by_cases h : l = ⊥
  · simp [h]
  have : l.NeBot := ⟨h⟩
  have out := (a.pow 2).sub cross
  rw [Real.sq_sqrt (ge_of_tendsto hF (Eventually.of_forall fun i => sq_nonneg _))] at out
  apply out.congr'
  filter_upwards with i
  change ‖L i‖^2 - (⟪L i,R i (L i)⟫).re = ‖L i - R i (L i)‖^2 / 2
  rw [norm_sub_sq (𝕜 := ℂ), (R i).norm_map]
  change _ = (‖L i‖^2 - 2 * (⟪L i,R i (L i)⟫).re + ‖L i‖^2) / 2
  ring

end Limits
end YMMassGap.StressSaturation
