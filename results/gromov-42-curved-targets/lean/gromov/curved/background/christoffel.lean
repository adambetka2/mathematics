module

public import gromov.curved.background.inverse

@[expose] public section

/-! Recover every Levi-Civita connection jet inside one finite differential algebra. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open scoped ContDiff Manifold
open Gromov.Jets Ambient Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {q : ℕ} {m : R q → Mat q} {A : Subalgebra ℝ (R q → ℝ)}

lemma apply_basis (A : Mat q) (i : Fin q) (w : R q) :
    Curved.contract A (basisVector i) w = ∑ j, A i j * w j := by
  simp [Curved.contract,basisVector,Pi.single_apply,ite_mul,mul_ite]

lemma both_basis (A : Mat q) (i j : Fin q) :
    Curved.contract A (basisVector i) (basisVector j) = A i j := by
  rw [apply_basis]
  simp [basisVector,Pi.single_apply,mul_ite]

lemma along_entry (hm : Metric m) (x v : R q) (a b : Fin q) :
    fderiv ℝ m x v a b = ∑ i, partialF i (entry m a b) x * v i := by
  conv_lhs => rw [← basis_sum v]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entry_eq hm]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma christoffel (hm : Metric m) (r i j : Fin q) :
    Ambient.symbol m (r,i,j) =
      algebraMap ℝ (R q → ℝ) (1/2) * ∑ a,
        (partialF i (entry m j a) + partialF j (entry m i a) - partialF a (entry m i j))
          * inverseEntry m (a,r) := by
  funext x
  change koszul m x (basisVector i) (basisVector j) (sharp m x (basisVector r)) / 2 =
    (1/2 : ℝ) * _
  rw [koszul,apply_basis,apply_basis,both_basis,along_entry hm]
  simp only [Finset.sum_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,entry_eq hm,inverseEntry,
    sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

lemma symbol_mem (hm : Metric m) (ha : Closed A) (he : ∀ a b, entry m a b ∈ A)
    (j : Component q) : Ambient.symbol m j ∈ enlargement m A := by
  obtain ⟨r,i,j⟩ := j
  rw [christoffel hm]
  refine mul_mem ((enlargement m A).algebraMap_mem _) ((enlargement m A).sum_mem fun a _ => ?_)
  exact mul_mem (larger m (sub_mem (add_mem (ha.rate _ _ (he _ _)) (ha.rate _ _ (he _ _)))
    (ha.rate _ _ (he _ _)))) (has_inverse _ _)

lemma next_target (hm : Metric m) (j : Component q) (a : MI q) (i : Fin q) :
    atTarget m j (a + unitMI i) = partialF i (atTarget m j a) := by
  funext x
  simp [partialF,target_deriv hm,basisVector,Pi.single_apply,mul_ite]

theorem all_orders (hm : Metric m) (ha : Closed A) (he : ∀ a b, entry m a b ∈ A)
    (j : Component q) (a : MI q) : atTarget m j a ∈ enlargement m A := by
  induction a using mi_induction with
  | base =>
    rw [show atTarget m j 0 = Ambient.symbol m j from funext (target_zero hm j)]
    exact symbol_mem hm ha he j
  | step a i ih =>
    rw [next_target hm]
    exact (closed_larger hm ha he).rate _ _ ih

end Gromov.Curved.Conormal.Background
end
