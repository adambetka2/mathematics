module
public import wave3.equal_metrics.statement
@[expose] public section
noncomputable section
namespace Wave3.Equal
open scoped ContDiff
open Set Gromov Gromov.Targets Gromov.EqualMetrics Filter Topology
variable {n d q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {e : M → R d} {f g : R d → R q}

theorem continuous_of_smooth (h : SmoothMap n e) : Continuous e := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let c : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
  have hp : p ∈ c.val.source := mem_chart_source _ _
  have hx := c.val.map_source hp
  have hc := (h c).continuousOn.continuousAt (c.val.open_target.mem_nhds hx)
  apply (hc.comp (c.val.continuousAt hp)).congr
  filter_upwards [c.val.open_source.eventually_mem hp] with x hx'
  simp [localMap,c.val.left_inv hx']

theorem all_vectors (h : EqualMetric (n := d) f g) (x v w : R d) :
    fderiv ℝ f x v ⬝ᵥ fderiv ℝ f x w = fderiv ℝ g x v ⬝ᵥ fderiv ℝ g x w := by
  have he (i j : Fin d) : fderiv ℝ f x (basisVector i) ⬝ᵥ fderiv ℝ f x (basisVector j) =
      fderiv ℝ g x (basisVector i) ⬝ᵥ fderiv ℝ g x (basisVector j) :=
    congrFun (congrFun (h (reflChart d) (x := x) trivial) i) j
  rw [← basis_sum v,← basis_sum w]
  simp only [map_sum,map_smul,sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,he]

theorem restrict_immersion (he : Immersion n e) (hf : Immersion d f) :
    Immersion n (f ∘ e) := by
  have hs := smoothMap_rn_iff.mp hf.1
  refine ⟨fun c => hs.comp_contDiffOn (he.1 c),?_⟩
  intro c x hx
  have hd := ((he.1 c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  change Function.Injective (fderiv ℝ (f ∘ localMap e c) x)
  rw [fderiv_comp _ (hs.differentiable (by simp) _) hd]
  have hi : Function.Injective (fderiv ℝ f (localMap e c x)) :=
    hf.2 (reflChart d) (localMap e c x) trivial
  exact hi.comp (he.2 c x hx)

theorem restrict_metric (he : SmoothMap n e) (hf : SmoothMap d f) (hg : SmoothMap d g)
    (h : EqualMetric (n := d) f g) : EqualMetric (n := n) (f ∘ e) (g ∘ e) := by
  intro c x hx
  have hd := ((he c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  funext i j
  change fderiv ℝ (f ∘ localMap e c) x (basisVector i) ⬝ᵥ
      fderiv ℝ (f ∘ localMap e c) x (basisVector j) =
    fderiv ℝ (g ∘ localMap e c) x (basisVector i) ⬝ᵥ
      fderiv ℝ (g ∘ localMap e c) x (basisVector j)
  rw [fderiv_comp _ ((smoothMap_rn_iff.mp hf).differentiable (by simp) _) hd,
    fderiv_comp _ ((smoothMap_rn_iff.mp hg).differentiable (by simp) _) hd]
  exact all_vectors h _ _ _

theorem embedded [CompactSpace M] (hd : 0 < d) (hq : slots d < q)
    (hi : Function.Injective e) (he : Immersion n e) : Density n M q := by
  intro m F ε hF hε
  have hc := continuous_of_smooth he.1
  choose A ha using fun i => ContinuousMap.exists_extension (hc.isClosedEmbedding hi)
    (⟨F i,hF i⟩ : C(M,R q))
  obtain ⟨B,hb,himm,hmet,hclose⟩ := (gromov78_tuples_above_sn hd hq m).1
    (fun i => A i) (range e) ε (fun i => (A i).continuous) (isCompact_range hc) hε
  refine ⟨fun i => B i ∘ e,fun i => restrict_immersion he (himm i),
    fun i j => restrict_metric he.1 (hb i) (hb j) (hmet i j),?_⟩
  intro i x
  have eq : A i (e x) = F i x := ContinuousMap.congr_fun (ha i) x
  exact eq ▸ hclose i (e x) (mem_range_self x)

theorem gromov78_embedded_surfaces : SurfaceTarget := by
  rintro M _ _ _ ⟨e,hi,he⟩
  exact embedded (by decide : 0 < 3) (by decide : slots 3 < 7) hi he
end Wave3.Equal
