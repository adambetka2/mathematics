module
public import wave3.differential_waring.bump
@[expose] public section
noncomputable section
namespace Wave3.Waring.Patch
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Gromov.Targets
open TopologicalSpace Topology Set Filter Function Strata
open scoped ContDiff Manifold
variable {n m : ℕ} {M ι : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable (b : SmoothBumpCovering ι 𝓘(ℝ,R n) M)
variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M]
local notation "I" => 𝓘(ℝ,R n)

omit [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma z_add (A B : Family ι n m) (j : Fin m) (x : M) :
    z b (A+B) j x = z b A j x + z b B j x := by
  obtain ⟨s,hs⟩ := local_sum (m := m) b x
  simp [hs.self_of_nhds,block,add_mul,Finset.sum_add_distrib]

lemma move [DecidableEq ι] (A : Family ι n m) (i : ι) (V : Param n m)
    (y : M) (hy : b i =ᶠ[𝓝 y] 1) (j : Fin m) :
    let a := b.c i
    gradient (z b (A + Pi.single i V) j) a ((chartAt (R n) a) y) =
      gradient (z b A j) a ((chartAt (R n) a) y) + V j := by
  let c := chartAt (R n) (b.c i)
  have hc : y ∈ c.source := b.mem_chartAt_source_of_eq_one hy.eq_of_nhds
  have ht := c.map_source hc
  have he : z b (A + Pi.single i V) j ∘ c.symm =ᶠ[𝓝 (c y)]
      (fun x => (z b A j ∘ c.symm) x + covector (V j) x) := by
    have hh : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
      simpa [c.left_inv hc] using (c.symm.continuousAt ht).tendsto
    filter_upwards [hh.eventually hy,c.open_target.mem_nhds ht] with x hx hx'
    simp only [Function.comp_apply,z_add]
    congr 1
    unfold z
    rw [finsum_eq_single _ i (fun l hl => by simp [block,Pi.single_eq_of_ne hl])]
    simp [block,basic,hx,covector_apply,← show c = chartAt (R n) (b.c i) from rfl, c.right_inv hx']
  have hg := (chart_ok (z_ok b A j) ht).differentiableAt (by simp)
  funext k
  change fderiv ℝ _ _ (basisVector k) = fderiv ℝ _ _ (basisVector k) + V j k
  rw [he.fderiv_eq,fderiv_fun_add hg ((covector (V j)).differentiable _)]
  exact congrArg (_ + ·) (d_covector (V j) (c y) k)

end Wave3.Waring.Patch
