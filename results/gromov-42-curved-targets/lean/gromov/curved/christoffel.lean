module

public import gromov.curved.two_frame

@[expose] public section

/-! Use only the first derivative of the ambient metric to correct the Hessian. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.FreeMap

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

def kappa (h : R q → Mat q) : Correction q := fun y u v i =>
  koszul h y u v (sharp h y (basisVector i)) / 2

variable {h : R q → Mat q}

lemma kappa_smooth (m : Metric h) : Regular (kappa h) := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ h) := m.smooth.fderiv_right (by simp)
  have hs := m.raise
  unfold Regular
  apply contDiff_pi.mpr
  intro i
  unfold kappa koszul contract
  fun_prop

lemma derivative_symm (m : Metric h) (y w : R q) (i j : Fin q) :
    fderiv ℝ h y w i j = fderiv ℝ h y w j i := by
  have he := ((m.smooth.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line y w) (by simp))
  have a := apply_component (apply_component he i) j
  have b := apply_component (apply_component he j) i
  simp only [Function.comp_apply] at a b
  simp_rw [m.sym _ i j] at a
  exact a.unique b

lemma kappa_symm (m : Metric h) (y u v : R q) : kappa h y u v = kappa h y v u := by
  ext i
  rw [kappa,kappa,koszul,koszul,add_comm,contract_comm (derivative_symm m _ _) u v]

lemma kappa_eq (h : R q → Mat q) (y u a w : R q) :
    koszul h y u a (sharp h y w) = 2 * dot (kappa h y u a) w := by
  let k : R q →ₗ[ℝ] ℝ := {
    toFun := fun v => koszul h y u a (sharp h y v)
    map_add' := by
      intro a b
      simp only [koszul,map_add,contract,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro r a
      simp only [koszul,map_smul,contract,Pi.smul_apply,smul_eq_mul,← mul_assoc,
        mul_left_comm _ r,Finset.mul_sum,mul_add,mul_sub,RingHom.id_apply] }
  have he := congrArg k (basis_sum w).symm
  rw [map_sum] at he
  refine he.trans ?_
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul]
  change w i * k (basisVector i) = 2 * (k (basisVector i) / 2 * w i)
  ring


end Gromov.Curved.FreeMap
end
