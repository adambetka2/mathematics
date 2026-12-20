module
public import wave3.free_surfaces.stability
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

variable {F G : Plane → V} {x : Plane}

lemma D_eq (he : G =ᶠ[𝓝 x] F) (u : Plane) :
    D u G =ᶠ[𝓝 x] D u F := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun A : Plane →L[ℝ] V => A u) hy

lemma frame_eq (he : G =ᶠ[𝓝 x] F) : frame G x = frame F x := by
  unfold frame
  rw [(D_eq he (1,0)).eq_of_nhds,(D_eq he (0,1)).eq_of_nhds,
    (D_eq (D_eq he (1,0)) (1,0)).eq_of_nhds,
    (D_eq (D_eq he (0,1)) (1,0)).eq_of_nhds,(D_eq (D_eq he (0,1)) (0,1)).eq_of_nhds]

lemma Regular.congr (hf : Regular F x) (he : G =ᶠ[𝓝 x] F) : Regular G x :=
  ⟨hf.1.congr_of_eventuallyEq he,by rw [frame_eq he]; exact hf.2⟩

lemma D_smooth (hf : ContDiffAt ℝ ∞ F x) (u : Plane) : ContDiffAt ℝ ∞ (D u F) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

def scale (d : V) : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun i => d i • ContinuousLinearMap.proj i

lemma applyD (hf : ContDiffAt ℝ 1 F x) (u : Plane) (d : V) :
    D u (scale d ∘ F) x = scale d (D u F x) := by
  unfold D
  rw [((scale d).hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

lemma applyDD (hf : ContDiffAt ℝ ∞ F x) (u v : Plane) (d : V) :
    D u (D v (scale d ∘ F)) x = scale d (D u (D v F) x) := by
  have he : D v (scale d ∘ F) =ᶠ[𝓝 x] scale d ∘ D v F := by
    filter_upwards [((hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp))).eventually (by simp)] with y hy
    exact applyD hy _ _
  rw [(D_eq he u).eq_of_nhds,applyD ((D_smooth hf v).of_le (by simp))]

lemma Regular.rescale (hf : Regular F x) (d : V) (hd : ∀ i, d i ≠ 0) :
    Regular (scale d ∘ F) x := by
  refine ⟨(scale d).contDiff.contDiffAt.comp x hf.1,?_⟩
  have he : frame (scale d ∘ F) x = frame F x * Matrix.diagonal d := by
    unfold frame
    rw [applyD (hf.1.of_le (by simp)),applyD (hf.1.of_le (by simp)),applyDD hf.1,applyDD hf.1,applyDD hf.1]
    ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    fin_cases i <;> rfl
  rw [he,Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero hf.2 (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)

theorem free_of_charts {f : M → V}
    (h : ∀ x : M, ∃ c : Chart M, c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M ∧
      x ∈ c.source ∧ Regular (f ∘ c.symm) (c x)) : Free f := by
  constructor
  · intro x
    obtain ⟨c,hc,hx,hf⟩ := h x
    have H := (contMDiffAt_iff_contDiffAt.mpr hf.1).comp x (contMDiffAt_of_mem_maximalAtlas hc hx)
    apply H.congr_of_eventuallyEq
    filter_upwards [c.open_source.eventually_mem hx] with y hy
    simp [c.left_inv hy]
  · intro x
    obtain ⟨c,hc,hx,hf⟩ := h x
    exact ⟨c,hc,hx,hf.2⟩
end Wave3.FreeSurfaces
