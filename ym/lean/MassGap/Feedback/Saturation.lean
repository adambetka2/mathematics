module

public import MassGap.Feedback.Overlap
public import MassGap.Feedback.Infinitesimal

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace YMMassGap.Feedback

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem overlap_lower {τ : X → X} (hm : MeasurePreserving τ μ μ) (he : MeasurableEmbedding τ)
    {W f g : X → ℝ} (hg : ∀ x, g (τ x) = g x)
    {α : ℝ} (ha : ∀ x, α * W x ≤ min (W x) (W (τ x)))
    (hb : ∀ x, α * W (τ x) ≤ min (W x) (W (τ x)))
    (hi : Integrable (fun x => W x * (f x - g x)^2) μ)
    (hj : Integrable (fun x => min (W x) (W (τ x)) * (f (τ x) - f x)^2) μ)
    (hr : Integrable (fun x => W x * (f (τ x) + f x - 2*g x)^2) μ) :
    4 * α * (∫ x, W x * (f x - g x)^2 ∂μ) ≤
      (∫ x, min (W x) (W (τ x)) * (f (τ x) - f x)^2 ∂μ) +
      (∫ x, W x * (f (τ x) + f x - 2*g x)^2 ∂μ) := by
  let d := fun x => W x * (f x - g x)^2
  have ht : Integrable (fun x => d (τ x)) μ := hm.integrable_comp_of_integrable hi
  have hu : (∫ x, 2*α*(d (τ x)+d x) ∂μ) = 4*α*∫ x, d x ∂μ := by
    rw [integral_const_mul,integral_add ht hi,hm.integral_comp he d]
    ring
  rw [← integral_add hj hr]
  refine hu.ge.trans (integral_mono ((ht.add hi).const_mul _) (hj.add hr) ?_)
  intro x
  simp only [d,hg]
  have h₁ := mul_le_mul_of_nonneg_right (ha x) (sq_nonneg (f x - g x))
  have h₂ := mul_le_mul_of_nonneg_right (hb x) (sq_nonneg (f (τ x) - g x))
  have h₃ := mul_le_mul_of_nonneg_right (min_le_left (W x) (W (τ x)))
    (sq_nonneg (f (τ x) + f x - 2*g x))
  linarith only [h₁,h₂,h₃]

theorem saturation {c F J α R : ℝ → ℝ} {E : ℝ}
    (hd : Tendsto (slopeCost c) (𝓝[>] 0) (𝓝 E))
    (ha : Tendsto α (𝓝[>] 0) (𝓝 1))
    (hr : Tendsto (fun h => R h/h) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ),
      4*α h*(3*c 0/2-2*c h+c (2*h)/2) ≤ J h+R h ∧ J h ≤ 4*F h ∧
      F h ≤ 3*c 0/2-2*c h+c (2*h)/2) :
    Tendsto (fun h => J h/(4*h)) (𝓝[>] (0:ℝ)) (𝓝 E) ∧
    Tendsto (fun h => F h/h) (𝓝[>] (0:ℝ)) (𝓝 E) := by
  let B (h : ℝ) := 3*c 0/2-2*c h+c (2*h)/2
  have hu : Tendsto (fun h => B h/h) (𝓝[>] (0:ℝ)) (𝓝 E) :=
    infinitesimal (M:=0) hd (Eventually.of_forall fun h => by simp [Short,B])
  have hl := (ha.mul hu).sub (hr.div_const 4)
  simp only [one_mul,zero_div,sub_zero] at hl
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  have bounds : ∀ᶠ h in 𝓝[>] (0:ℝ),
      α h*(B h/h)-R h/h/4 ≤ J h/(4*h) ∧ J h/(4*h) ≤ F h/h ∧ F h/h ≤ B h/h := by
    filter_upwards [hp,hs] with h hh hshort
    dsimp [B]
    obtain ⟨hl',hm',hu'⟩ := hshort
    refine ⟨?_,?_,div_le_div_of_nonneg_right hu' hh.le⟩
    · field_simp
      linarith only [hl']
    · field_simp
      linarith only [hm']
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (bounds.mono fun _ h => h.1)
    (bounds.mono fun _ h => h.2.1.trans h.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (bounds.mono fun _ h => h.1.trans h.2.1) (bounds.mono fun _ h => h.2.2)⟩

end YMMassGap.Feedback
