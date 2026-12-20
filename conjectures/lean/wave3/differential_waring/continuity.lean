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

lemma read_grad (a : M) (x : R n) (hx : x ∈ (chartAt (R n) a).target)
    (s : Finset ι) (hs : ∀ᶠ y in 𝓝 ((chartAt (R n) a).symm x),
      ∀ (A : Family ι n m) j, z b A j y = ∑ i ∈ s, block b A j i y)
    (A : Family ι n m) (j : Fin m) (l : Fin n) :
    gradient (z b A j) a x l = ∑ i ∈ s, ∑ k, A i j k * gradient (basic b i k) a x l := by
  let c := chartAt (R n) a
  let f (i : ι) (k : Fin n) := basic b i k ∘ c.symm
  have hf (i k) : DifferentiableAt ℝ (f i k) x :=
    (chart_ok (basic_ok b i k) hx).differentiableAt (by simp)
  have he : z b A j ∘ c.symm =ᶠ[𝓝 x]
      (fun r => ∑ i ∈ s, ∑ k, A i j k * f i k r) := by
    exact (c.symm.continuousAt hx).eventually (hs.mono fun y hy => hy A j)
  have h (i) (k) : DifferentiableAt ℝ (fun r => A i j k * f i k r) x :=
    (hf i k).const_mul _
  have g (i) : DifferentiableAt ℝ (fun r => ∑ k, A i j k * f i k r) x :=
    DifferentiableAt.fun_sum fun k _ => h i k
  have sm {α : Type} (t : Finset α) (h : α → R n →L[ℝ] ℝ) :
      (∑ i ∈ t, h i) (basisVector l) = ∑ i ∈ t, h i (basisVector l) :=
    map_sum (ContinuousLinearMap.apply ℝ ℝ (basisVector l)) h t
  unfold gradient d1
  rw [he.fderiv_eq,fderiv_fun_sum (fun i _ => g i),sm]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sum (fun k _ => h i k),sm]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_const_mul (hf i k)]
  rfl

lemma continuous_grad (a : M) (x : R n) (hx : x ∈ (chartAt (R n) a).target)
    (A : Family ι n m) :
    ContinuousAt (fun q : Family ι n m × R n =>
      fun j => gradient (z b q.1 j) a q.2) (A,x) := by
  let c := chartAt (R n) a
  obtain ⟨s,hs⟩ := local_sum (m := m) b (c.symm x)
  rw [continuousAt_pi]
  intro j
  rw [continuousAt_pi]
  intro l
  have hh (i k) := (grad_ok (basic_ok b i k) hx).continuousAt
  have hc : ContinuousAt (fun q : Family ι n m × R n =>
      ∑ i ∈ s, ∑ k, q.1 i j k * gradient (basic b i k) a q.2 l) (A,x) := by
    unfold ContinuousAt
    refine tendsto_finsetSum s fun i _ => tendsto_finsetSum Finset.univ fun k _ => ?_
    apply Tendsto.mul
    · exact (show Continuous (fun q : Family ι n m × R n => q.1 i j k) by fun_prop).continuousAt
    · have hq : Tendsto (fun q : Family ι n m × R n => q.2) (𝓝 (A,x)) (𝓝 x) := continuousAt_snd
      exact ((continuous_apply l).tendsto (gradient (basic b i k) a x)).comp ((hh i k).tendsto.comp hq)
  apply hc.congr_of_eventuallyEq
  have ht : Tendsto (fun q : Family ι n m × R n => q.2) (𝓝 (A,x)) (𝓝 x) := continuousAt_snd
  filter_upwards [ht (c.open_target.mem_nhds hx),((c.symm.continuousAt hx).tendsto.comp ht).eventually
    (eventually_eventually_nhds.mpr hs)] with q hq hq'
  exact read_grad b a _ hq s hq' _ j l
end Wave3.Waring.Patch
