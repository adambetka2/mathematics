module

public import Gromov.EqualMetrics.CommonMaps
public import Gromov.EqualMetrics.WeightedDistances

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
variable {J : Type} [Fintype J] (ρ : SmoothPartitionOfUnity J 𝓘(ℝ, R n) M univ)


lemma local_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {r : ℕ∞ω} (hr : r ≤ ∞) (h : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, F) r f)
    (c : Chart n M) {x : R n} (hx : x ∈ c.val.target) :
    ContDiffAt ℝ r (f ∘ c.val.symm) x := by
  have hc : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ c.val.symm x :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.property) hx
  exact ((h _).comp x (hc.of_le hr)).contDiffAt

lemma smooth_map {f : M → R q} (h : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ f) : SmoothMap n f :=
  fun c _ hx => (local_smooth le_rfl h c hx).contDiffWithinAt

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma total (x : M) : ∑ i, ρ i x = 1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact ρ.sum_eq_one (mem_univ _)

def blend (v : J → A (Fin q)) (x : M) : R q := ∑ i, ρ i x • (v i).ofLp

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma blend_smooth (v : J → A (Fin q)) :
    ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ (blend ρ v) := by
  exact ContMDiff.sum (f := fun i x => ρ i x • (v i).ofLp)
    fun i _ => (ρ i).contMDiff.smul contMDiff_const

lemma transfer (c : J → ℝ) (v : J → A (Fin q)) :
    ∑ i, c i • (v i).ofLp = (∑ i, c i • v i).ofLp := by
  let L := WithLp.linearEquiv 2 ℝ (R q)
  change ∑ i, c i • L (v i) = L (∑ i, c i • v i)
  rw [map_sum]
  simp only [map_smul]

def speed (c : Chart n M) (x u : R n) (i : J) : ℝ :=
  fderiv ℝ (ρ i ∘ c.val.symm) x u

variable {c : Chart n M} {x : R n}

lemma tangent_sum (hx : x ∈ c.val.target) (u : R n) : ∑ i, speed ρ c x u i = 0 := by
  have hh : HasFDerivAt (fun y => ∑ i, ρ i (c.val.symm y))
      (∑ i, fderiv ℝ (ρ i ∘ c.val.symm) x) x :=
    HasFDerivAt.fun_sum (A := fun i => ρ i ∘ c.val.symm)
      fun i _ => ((local_smooth le_rfl (ρ i).contMDiff c hx).differentiableAt
        (by simp)).hasFDerivAt
  have he : (fun y => ∑ i, ρ i (c.val.symm y)) = Function.const (R n) (1:ℝ) :=
    funext fun _ => total ρ _
  have hu := hh.fderiv
  rw [he,fderiv_const] at hu
  have he' := congrArg (ContinuousLinearMap.apply ℝ ℝ u) hu.symm
  rw [map_sum] at he'
  exact he'

omit [IsManifold 𝓘(ℝ, R n) ∞ M] [Fintype J] in
lemma active (hx : x ∈ c.val.target) {u : R n} {i : J}
    (h : speed ρ c x u i ≠ 0) : c.val.symm x ∈ tsupport (ρ i) := by
  by_contra hn
  have he : (ρ i ∘ c.val.symm) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) :=
    (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
      (c.val.continuousAt_symm hx)
  apply h
  unfold speed
  rw [he.fderiv_eq,show (fun _ : R n => (0:ℝ)) = Function.const (R n) (0:ℝ) from rfl,fderiv_const]
  rfl

lemma blend_deriv (hx : x ∈ c.val.target) (v : J → A (Fin q)) (u : R n) :
    fderiv ℝ (localMap (blend ρ v) c) x u = (∑ i, speed ρ c x u i • v i).ofLp := by
  have hh : HasFDerivAt (localMap (blend ρ v) c)
      (∑ i, (fderiv ℝ (ρ i ∘ c.val.symm) x).smulRight (v i).ofLp) x :=
    HasFDerivAt.fun_sum (A := fun i y => ρ i (c.val.symm y) • (v i).ofLp)
      fun i _ => ((local_smooth le_rfl (ρ i).contMDiff c hx).differentiableAt
        (by simp)).hasFDerivAt.smul_const _
  have he := congrArg (ContinuousLinearMap.apply ℝ (R q) u) hh.fderiv
  rw [map_sum] at he
  exact he.trans (transfer _ _)

lemma blend_metric {v w : J → A (Fin q)}
    (h : ∀ x : M, ∀ i j, x ∈ tsupport (ρ i) → x ∈ tsupport (ρ j) →
      dist (v i) (v j) = dist (w i) (w j)) :
    EqualMetric (n := n) (blend ρ v) (blend ρ w) := by
  intro c x hx
  funext i j
  have he := equal_moments (tangent_sum ρ hx (basisVector i)) (tangent_sum ρ hx (basisVector j))
    (v := v) (w := w) fun a b ha hb => h _ a b (active ρ hx ha) (active ρ hx hb)
  simp only [metric,partialMap,blend_deriv ρ hx]
  simpa only [PiLp.inner_apply,Real.inner_apply] using he

end Gromov.EqualMetrics.Folding
end
