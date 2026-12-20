module
public import wave3.free_surfaces.geometry
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

open Metric Real
variable {F : Plane → V} {x : Plane}

lemma shift_d (a : Plane) (hf : DifferentiableAt ℝ F (a+x)) (v : Plane) :
    D v (fun z => F (a+z)) x = D v F (a+x) := by
  unfold D
  erw [(hf.hasFDerivAt.comp x ((hasFDerivAt_id x (𝕜 := ℝ)).const_add a)).fderiv]
  rfl

lemma shift_dd (a : Plane) (hf : ContDiffAt ℝ ∞ F (a+x)) (u v : Plane) :
    D u (D v (fun z => F (a+z))) x = D u (D v F) (a+x) := by
  have he : D v (fun z => F (a+z)) =ᶠ[𝓝 x] fun z => D v F (a+z) := by
    have hc : ContinuousAt (fun z => a+z) x := by fun_prop
    filter_upwards [hc.eventually
      ((hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with y hy
    exact shift_d a (hy.differentiableAt (by simp)) v
  rw [(D_eq he u).eq_of_nhds,shift_d a ((D_smooth hf v).differentiableAt (by simp))]

lemma translate (a : Plane) (hf : Regular F (a+x)) : Regular (fun z => F (a+z)) x := by
  refine ⟨hf.1.comp x (f := fun z => a+z) (by fun_prop),?_⟩
  unfold frame
  simp only [shift_dd a hf.1,shift_d a (hf.1.differentiableAt (by simp))]
  exact hf.2

lemma point_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in 𝓝 (1:ℝ), ∀ θ, point δ u θ ∈ closedBall (0:Plane) (4*δ) := by
  filter_upwards [Ioo_mem_nhds (show (0:ℝ)<1 by norm_num) (show (1:ℝ)<2 by norm_num)] with u hu θ
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  simp only [point,Real.norm_eq_abs,abs_mul,abs_of_pos hd,abs_of_pos hu.1,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have he : 2*δ*u ≤ 4*δ := by nlinarith [hu.2]
  have hw : 0 ≤ 2*δ*u := by have := hu.1; positivity
  exact max_le ((mul_le_of_le_one_right hw (abs_cos_le_one θ)).trans he)
    ((mul_le_of_le_one_right hw (abs_sin_le_one θ)).trans he)

def Local (f : M → V) (x : M) := ∃ c : Chart M,
  c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M ∧ x ∈ c.source ∧ Regular (f ∘ c.symm) (c x)

lemma Free.localAt {f : M → V} (hf : Free f) (x : M) : Local f x := by
  obtain ⟨c,hc,hx,h⟩ := hf.2 x
  exact ⟨c,hc,hx,patch hf.1 hc (c.map_source hx),h⟩

lemma spot_of_free [Nonempty M] {f : M → V} (hf : Free f) :
    ∃ p : Spot M, Regular (f ∘ p.map) 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨c,hc,hx,h⟩ := hf.localAt x
  refine ⟨⟨c,hc,c x,c.map_source hx⟩,?_⟩
  exact translate (F := f ∘ c.symm) (c x) (x := 0) (by simpa using h)

lemma Spot.small (p : Spot M) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ closedBall (0:Plane) (4*δ), p.center+z ∈ p.chart.target := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (p.chart.open_target.mem_nhds p.inside)
  filter_upwards [(gt_mem_nhds (show (0:ℝ) < r/4 by positivity) :
    ∀ᶠ d in 𝓝 (0:ℝ), d < r/4).filter_mono nhdsWithin_le_nhds] with δ hd z hz
  apply he
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
  rw [mem_closedBall,dist_zero_right] at hz
  linarith

lemma Spot.local_smooth (p : Spot M) {f : M → V} (hf : Free f) :
    ∀ᶠ z in 𝓝 (0:Plane), ContDiffAt ℝ ∞ (f ∘ p.map) z := by
  have ht : Tendsto (fun z => p.center + z) (𝓝 (0:Plane)) (𝓝 p.center) := by
    simpa using! (continuous_const.add continuous_id : Continuous (fun z => p.center+z)).tendsto 0
  filter_upwards [ht.eventually (p.chart.open_target.eventually_mem p.inside)] with z hz
  exact (patch hf.1 p.smooth hz).comp z (f := fun w => p.center + w) (by fun_prop)

end Wave3.FreeSurfaces
