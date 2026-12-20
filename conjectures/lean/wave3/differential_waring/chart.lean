module
public import wave3.differential_waring.solver
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Wave3.Global Wave3.Formal Gromov.Targets Matrix
open scoped Manifold ContDiff
open Set Filter Topology
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable [IsManifold 𝓘(ℝ,R n) ∞ M]
local notation "I" => 𝓘(ℝ,R n)

lemma chart_d {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a x : M}
    (hx : x ∈ (chartAt (R n) a).source) (v : TangentSpace I x) :
    d I f ⟨x,v⟩ = covector (gradient f a (chartAt (R n) a x))
      (mfderiv I I (chartAt (R n) a) x v) := by
  let c := chartAt (R n) a
  let F := f ∘ c.symm
  have hc : ContMDiffOn I I ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd : MDifferentiableAt I 𝓘(ℝ) F (c x) :=
    ((hf.comp_contMDiffOn hc).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp)
  have he : ContMDiffOn I I ∞ c c.source := contMDiffOn_chart
  have eq : F ∘ c =ᶠ[𝓝 x] f := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    simp [F,c.left_inv hy]
  have e : mvfderiv I f x = mvfderiv I (F ∘ c) x := by
    unfold mvfderiv
    rw [eq.mfderiv_eq (I' := 𝓘(ℝ))]
    rfl
  change mvfderiv I f x v = _
  rw [e,mvfderiv_comp x hd ((he.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt
    (by simp)),mvfderiv_eq_fderiv]
  let w : R n := mfderiv I I c x v
  change fderiv ℝ F (c x) w = covector (gradient f a (c x)) w
  rw [covector_apply]
  have ew : ∑ i, w i • basisVector i = w := by
    funext l
    simp [Finset.sum_apply,basisVector,Pi.single_apply]
  change fderiv ℝ F (c x) w = ∑ i, fderiv ℝ F (c x) (basisVector i) * w i
  exact (congrArg (fderiv ℝ F (c x)) ew.symm).trans (by
    simp [map_sum,map_smul,mul_comm])

lemma read_solution {z : Fin m → R n} {u : R n} {c : Fin m → ℝ}
    (h : Formal.powers p z *ᵥ c = veronese p u) (v : R n) :
    ∑ i, c i * covector (z i) v ^ p = covector u v ^ p := by
  simp_rw [← Lower.taut_pure]
  rw [← h]
  unfold Lower.taut Lower.eval
  simp only [Lower.full,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,
    Formal.powers,mulVec,dotProduct,of_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
end Wave3.Waring
