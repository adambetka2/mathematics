module
public import wave3.free_surfaces.proof
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


lemma derivative_injective {F : Plane → V} {x : Plane} (h : Regular F x) :
    Function.Injective (fderiv ℝ F x) := by
  let t (u : Plane) : V := ![u.1,u.2,0,0,0]
  have he (u : Plane) : Matrix.vecMul (t u) (frame F x) = fderiv ℝ F x u := by
    calc
      _ = u.1 • D (1,0) F x + u.2 • D (0,1) F x := by
        ext i; simp [Matrix.vecMul,dotProduct,t,frame,Fin.sum_univ_succ]
      _ = _ := by unfold D; rw [← map_smul,← map_smul,← map_add]; simp
  intro u v huv
  rw [← he,← he] at huv
  have hh : t u = t v := Matrix.vecMul_injective_iff_isUnit.mpr
    ((frame F x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h.2)) huv
  exact Prod.ext (congrFun hh 0) (congrFun hh 1)

lemma Free.immersive {f : M → V} (h : Free f) (x : M) :
    ∃ c : Chart M, c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M ∧
      x ∈ c.source ∧ Function.Injective (fderiv ℝ (f ∘ c.symm) (c x)) := by
  obtain ⟨c,hc,hx,hf⟩ := h.localAt x
  exact ⟨c,hc,hx,derivative_injective hf⟩

end Wave3.FreeSurfaces
