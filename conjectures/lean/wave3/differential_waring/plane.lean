module
public import higher_order_pde.waring.exact_result.affine_line

@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Gromov.Targets
open scoped ContDiff

/-- A single global scalar coefficient can be absorbed into 2p powers. -/
theorem global_plane {p : ℕ} (hp : 2 ≤ p) (ho : Odd p) :
    ∃ H : ℝ × ℝ → R (2*p), ContDiff ℝ ∞ H ∧
      ∀ x v, Lower.powerSum p (fderiv ℝ H x v) = x.2 * v.1 ^ p := by
  obtain ⟨H,hH,_,he⟩ := (Lower.affine_line_minimum hp ho).1
  let e := basisVector (0 : Fin 1)
  let a := veronese p e
  let G : (ℝ × ℝ) →L[ℝ] Lower.Bundle 1 p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a)
  have hs := Lower.restrict_reg hH
  refine ⟨Lower.restrict H ∘ G,hs.comp G.contDiff,fun x v => ?_⟩
  rw [fderiv_comp _ (hs.differentiable (by simp) _) G.differentiableAt,
      G.fderiv,ContinuousLinearMap.comp_apply,Lower.induces_of_section (by decide) hH he]
  change Lower.taut (x.2 • a) (v.1 • e) = _
  rw [← Lower.test_apply (v.1 • e) ((0,x.2 • a) : Lower.Bundle 1 p)]
  have hv : ((0,x.2 • a) : Lower.Bundle 1 p) = x.2 • ((0,a) : Lower.Bundle 1 p) := by simp
  rw [hv,map_smul,smul_eq_mul,Lower.test_apply]
  change x.2 * Lower.taut (veronese p e) (v.1 • e) = _
  rw [Lower.taut_pure,covector_apply]
  simp [e,basisVector,Pi.single_apply]
end Wave3.Waring
