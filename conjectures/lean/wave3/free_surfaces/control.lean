module
public import wave3.free_surfaces.rescale
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

variable {B : Plane → Plane} {H F G : Plane → V} {δ : ℝ} {x : Plane}
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

lemma D_add (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) (u : Plane) :
    D u (F+G) x = D u F x + D u G x := by
  unfold D
  rw [fderiv_add hf hg]
  rfl

lemma DD_add (hf : ContDiffAt ℝ ∞ F x) (hg : ContDiffAt ℝ ∞ G x) (u v : Plane) :
    D u (D v (F+G)) x = D u (D v F) x + D u (D v G) x := by
  have he : D v (F+G) =ᶠ[𝓝 x] D v F + D v G := by
    filter_upwards [(hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy hz
    exact D_add (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp)) v
  rw [(D_eq he u).eq_of_nhds,D_add ((D_smooth hf v).differentiableAt (by simp))
    ((D_smooth hg v).differentiableAt (by simp))]

lemma frame_add (hf : ContDiffAt ℝ ∞ F x) (hg : ContDiffAt ℝ ∞ G x) :
    frame (F+G) x = frame F x + frame G x := by
  unfold frame
  simp only [DD_add hf hg,D_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  ext i j
  fin_cases i <;> rfl

lemma frame_cont (hf : ContDiffAt ℝ ∞ F x) : ContinuousAt (frame F) x := by
  refine continuousAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (D_smooth hf (1,0)).continuousAt
  · exact (D_smooth hf (0,1)).continuousAt
  · exact (D_smooth (D_smooth hf (1,0)) (1,0)).continuousAt
  · exact (D_smooth (D_smooth hf (0,1)) (1,0)).continuousAt
  · exact (D_smooth (D_smooth hf (0,1)) (0,1)).continuousAt

abbrev Mat := Matrix (Fin 5) (Fin 5) ℝ
def localFrame (B : Plane → Plane) (H : Plane → V) (p : ℝ × Plane) : Mat :=
  let f (u : Plane) := fderiv ℝ H (p.1 • B p.2) (fderiv ℝ B p.2 u)
  let g (u v : Plane) := second B H u v p.1 p.2
  Matrix.of ![f (1,0), f (0,1), g (1,0) (1,0), g (1,0) (0,1), g (0,1) (0,1)]

lemma loc_eq (hb : ContDiff ℝ ∞ B) (hd : δ ≠ 0)
    (hh : ContDiffAt ℝ ∞ H (shrink B δ x)) :
    frame (H ∘ shrink B δ) x = localFrame B H (δ,δ⁻¹ • x) := by
  unfold frame
  simp only [twice hb hd hh,first hb hd (hh.differentiableAt (by simp))]
  rfl

lemma loc_zero (h0 : fderiv ℝ H 0 = 0) (h1 : fderiv ℝ (fderiv ℝ H) 0 = 0) (z : Plane) :
    localFrame B H (0,z) = 0 := by
  ext i j
  fin_cases i <;> simp [localFrame,second,h0,h1]

lemma loc_cont (hb : ContDiff ℝ ∞ B) (hh : ContDiffAt ℝ ∞ H 0)
    (h0 : fderiv ℝ H 0 = 0) (h1 : fderiv ℝ (fderiv ℝ H) 0 = 0) (z : Plane) :
    ContinuousAt (localFrame B H) (0,z) := by
  have ha := hh.fderiv_right (m := ∞) (by simp)
  have hc := (ha.differentiableAt (by simp)).hasFDerivAt
  rw [h1] at hc
  have hl := little hc h0 hb.continuous z
  have hB := hb.fderiv_right (m := ∞) (by simp)
  have ht : Tendsto (fun p : ℝ × Plane => p.1 • B p.2) (𝓝 (0,z)) (𝓝 0) := by
    simpa using (show Continuous (fun p : ℝ × Plane => p.1 • B p.2) by fun_prop).tendsto (0,z)
  have hF : ContinuousAt (fun p : ℝ × Plane => fderiv ℝ H (p.1 • B p.2)) (0,z) := by
    simpa [ContinuousAt,Function.comp_def] using ha.continuousAt.tendsto.comp ht
  have hG : ContinuousAt (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ H) (p.1 • B p.2)) (0,z) := by
    simpa [ContinuousAt,Function.comp_def] using
      (ha.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp ht
  have hD (u : Plane) : ContinuousAt (fun p : ℝ × Plane => fderiv ℝ B p.2 u) (0,z) :=
    (hB.continuous.continuousAt.comp (f := Prod.snd) continuousAt_snd).clm_apply continuousAt_const
  have hDD (u v : Plane) : ContinuousAt (fun p : ℝ × Plane =>
      fderiv ℝ (fderiv ℝ B) p.2 u v) (0,z) :=
    (((hB.fderiv_right (m := ∞) (by simp)).continuous.continuousAt.comp (f := Prod.snd)
      continuousAt_snd).clm_apply continuousAt_const).clm_apply continuousAt_const
  have hg (u v : Plane) : ContinuousAt (fun p : ℝ × Plane => second B H u v p.1 p.2) (0,z) :=
    (hl.clm_apply (hDD u v)).add ((hG.clm_apply (hD u)).clm_apply (hD v))
  refine continuousAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hF.clm_apply (hD (1,0))
  · exact hF.clm_apply (hD (0,1))
  · exact hg (1,0) (1,0)
  · exact hg (1,0) (0,1)
  · exact hg (0,1) (0,1)
end Wave3.FreeSurfaces
