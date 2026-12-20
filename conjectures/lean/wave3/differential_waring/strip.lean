module
public import wave3.differential_waring.statement
public import higher_order_pde.waring.cone.sharp
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Wave3.Global Wave3.Formal Gromov.Targets Matrix
open scoped Manifold ContDiff
open Set Filter Topology
open HigherOrderPDE.Waring.Cone HigherOrderPDE.Waring.Exact.Lower
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
local notation "I" => 𝓘(ℝ,R n)

theorem strip_full (hp : 2 ≤ p) (ho : Odd p) :
    ∃ H : Plane → R (p+2), ∀ z : Plane, |z.2| < 1 → ContDiffAt ℝ ∞ H z ∧
      ∀ v, powerSum p (fderiv ℝ H z v) = z.2 * v.1 ^ p := by
  obtain ⟨K⟩ := knots ho
  refine ⟨K.stripMap,fun z hc => ?_⟩
  have hz : (Cone.shift z).2 ≠ 0 := by
    change 1 + z.2 ≠ 0
    linarith [(abs_lt.mp hc).1]
  refine ⟨K.strip_smooth hp hz,fun v => ?_⟩
  have ha := ((K.realize_smooth hp hz).differentiableAt (by simp)).hasFDerivAt.comp z
    (shift_deriv z)
  have hb : HasFDerivAt (fun w : Plane => -w.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
  have hm := hb.finCons (F' := fun _ : Fin (p+2) => ℝ) ha
  have ht := K.identity hp ho hz (fun _ => v)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ht
  change powerSum p (fderiv ℝ (fun w => Fin.cons (α := fun _ : Fin (p+2) => ℝ) (-w.1)
    ((K.realize ∘ Cone.shift) w)) z v) = _
  rw [hm.fderiv,powerSum,Fin.sum_univ_succ]
  simp [ho.neg_pow,ht]
  change -(v.1 ^ p) + (1 + z.2) * v.1 ^ p = _
  ring

lemma chain {f : M → Plane} {g : Plane → ℝ} {x : M}
    (hf : ContMDiff I 𝓘(ℝ,Plane) ∞ f) (hg : ContDiffAt ℝ ∞ g (f x))
    (v : TangentSpace I x) :
    d I (g ∘ f) ⟨x,v⟩ = fderiv ℝ g (f x) (mvfderiv I f x v) := by
  change mvfderiv I (g ∘ f) x v = _
  rw [mvfderiv_comp_apply x (hg.contMDiffAt.mdifferentiableAt (by simp))
    (hf.mdifferentiable (by simp) x),mvfderiv_eq_fderiv]
  rfl
end Wave3.Waring
