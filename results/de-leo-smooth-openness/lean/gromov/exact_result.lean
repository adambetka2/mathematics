module

public import gromov.limit

@[expose] public section

/-! Exact nonlinear inversion for perturbations with fixed compact support. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

variable {m i d : ℕ} {S : Machine n q k} {c : Clock m}
  {X u : R n → R q} {g₀ : R n → Mat n} {Z : Setup S m}

namespace Run

lemma metric_limit (R₀ : Run Z c X g₀) (hx : x ∈ Z.outer) :
    Tendsto (fun i => phi (X + path S c X g₀ i) x) atTop
      (𝓝 (phi (X + solution S c X g₀) x)) := by
  have ha := (R₀.map x hx).atPt.differentiableAt (by simp)
  have he : Tendsto (fun i => fderiv ℝ (X + path S c X g₀ i) x) atTop
      (𝓝 (fderiv ℝ (X + solution S c X g₀) x)) := by
    rw [fderiv_add ha (R₀.limit_smooth.differentiable (by simp) x)]
    exact (tendsto_const_nhds.add (R₀.limit_deriv x)).congr'
      (Eventually.of_forall fun i =>
        (fderiv_add ha ((R₀.valid i).smooth.differentiable (by simp) x)).symm)
  have H : Continuous (fun z : Slope n q => gram n q z z) :=
    (gram n q).continuous.clm_apply continuous_id
  exact H.continuousAt.tendsto.comp he

theorem exact (R₀ : Run Z c X g₀) : phi (X + solution S c X g₀) = g₀ := by
  funext x
  by_cases hx : x ∈ Z.outer
  · have hh : Tendsto (fun i => g₀ x - phi (X + path S c X g₀ i) x) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp c.tends) (fun _ => norm_nonneg _) ?_
      intro i
      refine ((R₀.error i x).val).trans ?_
      rw [Function.comp_apply,← one_div]
      exact one_div_le_one_div_of_le (c.pos _) (le_self_pow₀ (c.one _) (by unfold power; omega))
    exact (sub_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds.sub (R₀.metric_limit hx)) hh)).symm
  · have hc : IsClosed Z.outer := Z.compact.cthickening.isClosed
    have he : X + solution S c X g₀ =ᶠ[𝓝 x] X := by
      filter_upwards [R₀.off_outer.near hc hx] with y hy
      simp [hy]
    rw [R₀.toInput.off x (fun hh => hx (self_subset_cthickening Z.K hh))]
    simp only [phi,pair,he.fderiv_eq]

end Run

/-- Only the displayed finite bounds enter the initial smallness requirement.
The solution is globally smooth and supported in the allowed larger compact set. -/
theorem compact_inversion (Z : Setup S m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : R n → R q} {g₀ : R n → Mat n}, Input Z X g₀ →
    Small k (g₀ - phi X) ε →
    ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off Z.outer u ∧ Small m u Z.δ ∧
      phi (X+u) = g₀ := by
  obtain ⟨c,H⟩ := Z.run
  refine ⟨1 / c.t 0 ^ power m,one_div_pos.mpr (pow_pos (c.pos _) _),?_⟩
  intro X g₀ I h
  have R₀ := H I h
  exact ⟨solution S c X g₀,R₀.limit_smooth,R₀.off_outer,R₀.small,R₀.exact⟩

end Gromov.Nash
end
