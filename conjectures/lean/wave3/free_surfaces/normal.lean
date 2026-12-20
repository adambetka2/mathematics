module
public import wave3.free_surfaces.affine
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

open Metric Real
variable {F : Plane → V}

/-- Freeness is preserved on the full inner disk. Off the disk this
change agrees locally with one affine transform of the original map. -/
theorem disk (hf : Regular F 0) (hs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x) :
    ∃ (A : Mat) (v : V), A.det ≠ 0 ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ G : Plane → V,
      (∀ x, ‖x‖ ≤ 4*δ → Regular G x) ∧
      (∀ x, 4*δ < ‖x‖ → G x = affine A v (F x)) ∧
      (∀ᶠ u in 𝓝 (1:ℝ), ∀ θ, G (point δ u θ) = model (point δ u θ)) := by
  obtain ⟨A,v,ha,hv,hf'⟩ := normalize hf
  let H := affine A v ∘ F - model
  have hh : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ H x := by
    filter_upwards [hs] with x hx
    exact ((affine_smooth A v).contDiffAt.comp x hx).sub model_smooth.contDiffAt
  have he : model + H = affine A v ∘ F := add_sub_cancel _ _
  have h0 : H 0 = 0 := by
    have hm : model 0 = 0 := by ext i; fin_cases i <;> simp [model]
    simp [H,hm,hv]
  have hjet : frame H 0 = 0 := by
    have hu := frame_add (model_smooth.contDiffAt (x := 0)) hh.self_of_nhds
    rw [he,hf'] at hu
    exact add_left_cancel (hu.symm.trans (add_zero _).symm)
  obtain ⟨hu,hw⟩ := flat_jet hh.self_of_nhds hjet
  refine ⟨A,v,ha,?_⟩
  filter_upwards [regular_disk core_smooth model_smooth model_det hh hu hw,
    self_mem_nhdsWithin] with δ hδ hd
  change 0 < δ at hd
  refine ⟨flatten model H δ,fun x hx => ?_,fun x hx => ?_,?_⟩
  · have hy : δ⁻¹ • x ∈ closedBall (0:Plane) 4 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hd,
        ← div_eq_inv_mul]
      exact (div_le_iff₀ hd).mpr hx
    simpa [flatten,hd.ne'] using hδ _ hy
  · rw [flat_out model H hd hx,he]; rfl
  · have ht : Continuous (fun t : ℝ => 4*t^2) := by fun_prop
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
      (show 4*(1:ℝ)^2 < 9 by norm_num))] with u hu θ
    exact flat_in model H h0 hd hu.le θ

abbrev CirclePoint := Quot (fun z w : Plane => w = (z.1,z.2+2*π))
def circ (z : Plane) : CirclePoint := Quot.mk _ z

/-- De Leo, Lemma 2 in a pointed chart. The outer patch and cylinder
agree exactly on an open overlap, on both sides of the cutting circle. -/
theorem normalize_collar (hf : Regular F 0) (hs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x) :
    ∃ (A : Mat) (v : V), A.det ≠ 0 ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∃ (G : Plane → V) (J : CirclePoint → V),
      (∀ x, ‖x‖ ≤ 4*δ → Regular G x) ∧
      (∀ x, 4*δ < ‖x‖ → G x = affine A v (F x)) ∧
      (∀ z : Plane, z.1 ∈ Icc (0:ℝ) 1 → Regular (J ∘ circ) z) ∧
      (∀ᶠ u in 𝓝 (1:ℝ), ∀ θ, J (circ (u,θ)) = G (point δ u θ)) ∧
      (∀ᶠ u in 𝓝 (0:ℝ), ∀ θ, J (circ (u,θ)) = cylinder δ (u,θ)) := by
  obtain ⟨A,v,ha,h⟩ := disk hf hs
  refine ⟨A,v,ha,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with δ hδ hd
  obtain ⟨G,hg,he,hu⟩ := hδ
  obtain ⟨P,_,hp,hr,h₀,h₁⟩ := collar (r := δ) hd
  let J : CirclePoint → V := Quot.lift P (by intro z w hw; rw [hw,hp])
  refine ⟨G,J,hg,he,hr,?_,h₀⟩
  filter_upwards [hu,h₁] with u hgu hpu θ
  exact (hpu θ).trans (hgu θ).symm
end Wave3.FreeSurfaces
