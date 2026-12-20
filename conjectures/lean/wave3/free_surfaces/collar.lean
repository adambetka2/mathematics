module
public import wave3.free_surfaces.smooth
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

open Real

theorem ends {a c A C : ℝ → ℝ} (h : Good a c)
    (hA : ContDiff ℝ ∞ A) (hC : ContDiff ℝ ∞ C) (p q : ℝ) (hp : p ≠ q) :
    ∃ b d, Good b d ∧
      (b =ᶠ[𝓝 p] fun u => a u + (u-p)^3*A u) ∧
      (d =ᶠ[𝓝 p] fun u => c u + (u-p)^3*C u) ∧
      b =ᶠ[𝓝 q] a ∧ d =ᶠ[𝓝 q] c := by
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), (q-p)/δ ∉ Icc (-2:ℝ) 2 := by
    have H : 0 < |q-p|/2 := by have := sub_ne_zero.mpr hp.symm; positivity
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds H : ∀ᶠ δ in 𝓝 (0:ℝ), δ < |q-p|/2).filter_mono
      nhdsWithin_le_nhds] with δ hd hδ
    change 0 < δ at hd
    intro ht
    have := (div_le_iff₀ hd).mp ht.2
    have := (le_div_iff₀ hd).mp ht.1
    rcases le_total p q with h'|h'
    · rw [abs_of_nonneg (sub_nonneg.mpr h')] at hδ
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h')] at hδ
      linarith
  obtain ⟨δ,hδ,ho,hd⟩ := ((patch_good h hA hC p).and (he.and self_mem_nhdsWithin)).exists
  exact ⟨_,_,hδ,patch_in _ _ _ hd,patch_in _ _ _ hd,patch_out _ _ _ _ ho,patch_out _ _ _ _ ho⟩

set_option maxHeartbeats 1000000 in
theorem profiles : ∃ a c, Good a c ∧ (a =ᶠ[𝓝 0] fun _ => 1) ∧
    (c =ᶠ[𝓝 0] fun u => -(u^2)/2) ∧ (a =ᶠ[𝓝 1] fun u => 2*u) ∧
    (c =ᶠ[𝓝 1] fun u => 2*u^2) := by
  let A (u : ℝ) := (-508*u^6 - 2909*u^5 - 2292*u^4 - 986*u^3 + 53420*u^2 - 76121*u + 28396)/1000
  let C (u : ℝ) := (-7214*u^6 - 3187*u^5 - 1311*u^4 + 291*u^3 + 144573*u^2 - 223056*u + 87404)/1000
  let B (u : ℝ) := (-508*u^6 - 4433*u^5 - 14067*u^4 - 30396*u^3 + 1000*u + 1000)/1000
  let D (u : ℝ) := (-7214*u^6 - 24829*u^5 - 54156*u^4 - 94904*u^3 - 2500*u^2)/1000
  obtain ⟨a,c,h,ha,hc,ha',hc'⟩ := ends (A := A) (C := C) poly_good
    (by unfold A; fun_prop) (by unfold C; fun_prop) 0 1 zero_ne_one
  obtain ⟨b,d,hh,hb,hd,hb',hd'⟩ := ends (A := B) (C := D) h
    (by unfold B; fun_prop) (by unfold D; fun_prop) 1 0 one_ne_zero
  refine ⟨b,d,hh,?_,?_,?_,?_⟩
  · filter_upwards [hb'.trans ha] with u hu
    rw [hu]; unfold A polyA; ring
  · filter_upwards [hd'.trans hc] with u hu
    rw [hu]; unfold C polyC; ring
  · filter_upwards [hb,ha'] with u hu hv
    rw [hu,hv]; unfold B polyA; ring
  · filter_upwards [hd,hc'] with u hu hv
    rw [hu,hv]; unfold D polyC; ring

def model (x : Plane) : V :=
  ![x.1,x.2,(x.1^2-x.2^2)/2,x.1*x.2,(x.1^2+x.2^2)/2]

def point (r u θ : ℝ) : Plane := (2*r*u*cos θ,2*r*u*sin θ)

lemma polar_model (r u θ : ℝ) :
    scale (weights r) (orbit θ (2*u) (u*(2*u)) (2*u^2)) = model (point r u θ) := by
  ext i
  fin_cases i <;> simp [scale,weights,orbit,model,point,cos_two_mul,sin_two_mul,mul_pow,
    show sin θ ^ 2 = 1 - cos θ ^ 2 by linarith [sin_sq_add_cos_sq θ]] <;> ring

/-- De Leo, Lemma 1, including arbitrary positive anisotropic scale. -/
theorem collar {r : ℝ} (hr : 0 < r) :
    ∃ F : Plane → V, ContDiff ℝ ∞ F ∧ (∀ u θ, F (u,θ+2*π) = F (u,θ)) ∧
      (∀ z : Plane, z.1 ∈ Icc (0:ℝ) 1 → Regular F z) ∧
      (∀ᶠ u in 𝓝 (0:ℝ), ∀ θ, F (u,θ) = cylinder r (u,θ)) ∧
      (∀ᶠ u in 𝓝 (1:ℝ), ∀ θ, F (u,θ) = model (point r u θ)) := by
  obtain ⟨a,c,h,h₀,k₀,h₁,k₁⟩ := profiles
  have ha := h.left
  have hb : ContDiff ℝ ∞ (fun u => u*a u) := by fun_prop
  refine ⟨scale (weights r) ∘ polar a (fun u => u*a u) c,
    (scale _).contDiff.comp (polar_smooth ha hb h.right),?_,?_,?_,?_⟩
  · intro u θ
    simp [polar,orbit,show 2*(θ+2*π) = (2*θ+2*π)+2*π by ring]
  · intro z hz
    exact (h.regular hz).rescale _ (by intro i; fin_cases i <;> simp [weights,hr.ne'])
  · filter_upwards [h₀,k₀] with u hu hv θ
    simp [cylinder,polar,hu,hv]
  · filter_upwards [h₁,k₁] with u hu hv θ
    simp [polar,hu,hv,polar_model]
end Wave3.FreeSurfaces
