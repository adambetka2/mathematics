module

public import gromov.curved.atlas_dense

@[expose] public section

/-! The first variation under a change of source coordinates and finite addition of fields. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Atlas

variable {n q : ℕ}

variable {k b : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {C : Cover n M} {D : Cover q N} {f g : M → N}
    {c : Chart n M} {d : Chart q N} {x : M}
    {O : ℕ → Set (Tower n k (R q))}

lemma expand (m : Mat q) (A B : R n →L[ℝ] R q) (u v : R n) :
    contract m (A u) (B v) =
      ∑ i, ∑ j, u i * v j * contract m (A (basisVector i)) (B (basisVector j)) := by
  conv_lhs => rw [← basis_sum u,← basis_sum v]
  simp only [map_sum,map_smul,contract,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul]
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {X V Y W : R n → R q} {h : R q → Mat q} {u : R n}

lemma germ (hX : X =ᶠ[𝓝 u] Y) (hV : V =ᶠ[𝓝 u] W) :
    change h X V u = change h Y W u := by
  funext i j
  simp only [change,hX.eq_of_nhds,hV.eq_of_nhds,hX.fderiv_eq,hV.fderiv_eq]

lemma source {φ : R n → R n} (hp : DifferentiableAt ℝ φ u)
    (hx : DifferentiableAt ℝ X (φ u)) (hv : DifferentiableAt ℝ V (φ u)) (i j : Fin n) :
    change h (X ∘ φ) (V ∘ φ) u i j =
      ∑ a, ∑ b, fderiv ℝ φ u (basisVector i) a * fderiv ℝ φ u (basisVector j) b *
        change h X V (φ u) a b := by
  simp only [change,Function.comp_apply,fderiv_comp _ hx hp,fderiv_comp _ hv hp,
    ContinuousLinearMap.comp_apply,mul_add,Finset.sum_add_distrib]
  rw [expand,expand (h _) (fderiv ℝ V _),expand (h _) (fderiv ℝ X _)]

lemma finite {ι : Type} (I : Finset ι) (Z : ι → R n → R q)
    (hd : ∀ i ∈ I, ContDiffAt ℝ ∞ (Z i) u) :
    change h X (fun y => ∑ i ∈ I, Z i y) u = ∑ i ∈ I, change h X (Z i) u := by
  have he : fderiv ℝ (fun y => ∑ i ∈ I, Z i y) u = ∑ i ∈ I, fderiv ℝ (Z i) u :=
    (HasFDerivAt.fun_sum fun i hi => ((hd i hi).differentiableAt (by simp)).hasFDerivAt).fderiv
  have eval (v : R n) : (∑ i ∈ I, fderiv ℝ (Z i) u) v =
      ∑ i ∈ I, fderiv ℝ (Z i) u v := map_sum (ContinuousLinearMap.apply ℝ (R q) v) _ _
  funext a b
  simp only [Finset.sum_apply,change,he,map_sum,eval,contract,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_add_distrib]
  have swap (F : ι → Fin q → Fin q → ℝ) :
      ∑ i ∈ I, ∑ j, ∑ l, F i j l = ∑ j, ∑ l, ∑ i ∈ I, F i j l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [swap,swap,swap]

end Gromov.Curved.Atlas
end
