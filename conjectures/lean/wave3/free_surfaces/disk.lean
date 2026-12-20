module
public import wave3.free_surfaces.control
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

open Metric Real
variable {B : Plane → Plane} {H F : Plane → V}
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

theorem regular_disk (hb : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ F)
    (hreg : (frame F 0).det ≠ 0) (hh : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ H y)
    (h0 : fderiv ℝ H 0 = 0) (h1 : fderiv ℝ (fderiv ℝ H) 0 = 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ closedBall (0:Plane) 4,
      Regular (F + H ∘ shrink B δ) (δ • z) := by
  let T (p : ℝ × Plane) := (frame F (p.1 • p.2) + localFrame B H p).det
  have he : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ z ∈ closedBall (0:Plane) 4,
      T (δ,z) ≠ 0 ∧ ContDiffAt ℝ ∞ H (δ • B z) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z _
    have hC : ContinuousAt (fun p : ℝ × Plane => frame F (p.1 • p.2)) (0,z) :=
      (frame_cont hf.contDiffAt).comp (f := fun p : ℝ × Plane => p.1 • p.2)
        (continuousAt_fst.smul continuousAt_snd)
    have hD := hC.add (loc_cont hb hh.self_of_nhds h0 h1 z)
    have ht : ContinuousAt T (0,z) :=
      (show Continuous (fun A : Mat => A.det) from continuous_id.matrix_det).continuousAt.comp
        (f := fun p : ℝ × Plane => frame F (p.1 • p.2) + localFrame B H p) hD
    have hn : T (0,z) ≠ 0 := by simp [T,loc_zero h0 h1,hreg]
    have hy : Tendsto (fun p : ℝ × Plane => p.1 • B p.2) (𝓝 (0,z)) (𝓝 0) := by
      simpa using (show Continuous (fun p : ℝ × Plane => p.1 • B p.2) by fun_prop).tendsto (0,z)
    exact (ht.eventually (eventually_ne_nhds hn)).and (hy.eventually hh)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ hδ hd
  change 0 < δ at hd
  intro z hz
  obtain ⟨ht,hy⟩ := hδ z hz
  have ha : ContDiffAt ℝ ∞ H (shrink B δ (δ • z)) := by simpa [shrink,hd.ne'] using hy
  have hg : ContDiffAt ℝ ∞ (H ∘ shrink B δ) (δ • z) :=
    ha.comp _ (by unfold shrink; fun_prop)
  refine ⟨hf.contDiffAt.add hg,?_⟩
  rw [frame_add hf.contDiffAt hg,loc_eq hb hd.ne' ha,inv_smul_smul₀ hd.ne']
  exact ht

def core (z : Plane) := smoothTransition (z.1^2+z.2^2-9) • z
lemma core_smooth : ContDiff ℝ ∞ core :=
  (smoothTransition.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ (fun z : Plane => z.1^2+z.2^2-9))).smul contDiff_id

lemma core_out {z : Plane} (hz : 4 < ‖z‖) : core z = z := by
  unfold core
  rw [smoothTransition.one_of_one_le,one_smul]
  rw [Prod.norm_def,lt_max_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hz
  rcases hz with h|h
  · rcases lt_abs.mp h with h|h <;> nlinarith [sq_nonneg z.2]
  · rcases lt_abs.mp h with h|h <;> nlinarith [sq_nonneg z.1]

def flatten (F H : Plane → V) (δ : ℝ) := F + H ∘ shrink core δ

lemma flat_out (F H : Plane → V) {δ : ℝ} (hd : 0 < δ) {x : Plane} (hx : 4*δ < ‖x‖) :
    flatten F H δ x = (F+H) x := by
  have hy : 4 < ‖δ⁻¹ • x‖ := by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hd,← div_eq_inv_mul]
    exact (lt_div_iff₀ hd).mpr hx
  simp [flatten,shrink,core_out hy,hd.ne']

lemma flat_in (F H : Plane → V) (hH : H 0 = 0) {δ : ℝ} (hd : 0 < δ) {u : ℝ}
    (hu : 4*u^2 ≤ 9) (θ : ℝ) : flatten F H δ (point δ u θ) = F (point δ u θ) := by
  have he : δ⁻¹ • point δ u θ = point 1 u θ := by
    ext <;> simp [point] <;> field_simp
  have hc : core (point 1 u θ) = 0 := by
    unfold core
    rw [smoothTransition.zero_of_nonpos,zero_smul]
    simp only [point]
    rw [show (2*1*u*cos θ)^2+(2*1*u*sin θ)^2 =
      4*u^2*(sin θ^2+cos θ^2) by ring,sin_sq_add_cos_sq]
    linarith
  simp [flatten,shrink,he,hc,hH]
end Wave3.FreeSurfaces
