module

public import gromov.curved.projective

@[expose] public section

/-! An obstruction to the scalar reduction in fixed coordinates. No assertion against general differential inverses. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

namespace Conformal

def factor (j : Fin q) (y : R q) := 1 + y j + y j ^ 2
def form (j : Fin q) (y : R q) : Mat q := fun a b => if a = b then factor j y else 0
def tensor (j : Fin q) : Tensors q (R q) := fun _ => form j

lemma pos (j : Fin q) (y : R q) : 0 < factor j y := by
  unfold factor
  nlinarith [sq_nonneg (y j + 1/2)]

lemma smooth (j : Fin q) : ContDiff ℝ ∞ (form j) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
  unfold form factor
  split <;> fun_prop

lemma eval (j : Fin q) (y u v : R q) :
    contract (form j y) u v = factor j y * dot u v := by
  simp only [contract,form,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    dot,Finset.mul_sum,mul_assoc]

lemma metric (j : Fin q) : PseudoMetric (tensor j) := by
  refine ⟨⟨fun _ => (smooth j).contDiffOn,?_,?_⟩,?_⟩
  · intro _ _ _ a b
    simp [tensor,form,eq_comm]
  · intro c d y _ _ a b
    rw [Compare.only c,Compare.only d]
    simp only [Compare.jac_id]
    simp [tensor,Compare.std,ite_mul,mul_ite]
  · intro d y _ u hu
    funext a
    have hz : contract (form j y) u (basisVector a) = 0 := hu _
    rw [eval] at hz
    have h := (mul_eq_zero.mp hz).resolve_left (pos j y).ne'
    simpa [dot,basisVector,Pi.single_apply] using h

lemma deriv (j : Fin q) (w u v : R q) :
    contract (fderiv ℝ (form j) 0 w) u v = w j * dot u v := by
  have hh := ((smooth j).differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line 0 w) (by simp)
  have he := contract_deriv hh (hasDerivAt_const (0:ℝ) u) (hasDerivAt_const (0:ℝ) v)
  have h₁ (m : Mat q) : contract m 0 v = 0 := by simp [contract]
  have h₂ (m : Mat q) : contract m u 0 = 0 := by simp [contract]
  simp only [h₁,h₂,add_zero,Function.comp_apply,eval] at he
  have h := apply_component (line 0 w) j
  have hd := ((h.const_add 1).add (h.pow 2)).mul_const (dot u v)
  refine (he.unique hd).trans ?_
  simp

/-- Even positive-definite smooth metrics need not admit the projective cancellation. -/
theorem no_gauge {i j : Fin q} (hne : i ≠ j) : IsEmpty (Gauge (form j)) := by
  refine ⟨fun A => ?_⟩
  have h : A.T 0 (basisVector j) = A.ρ 0 • basisVector j := by
    have he := A.dual 0 (basisVector j)
    funext r
    have hz := congrFun he r
    simpa [lower,form,factor] using hz
  have e := A.trace 0 (basisVector i) (basisVector i) (basisVector j)
  rw [h,koszul,deriv,deriv] at e
  have h₁ : dot (basisVector i) (basisVector j) = 0 := by
    simp [dot,basisVector,Pi.single_apply,hne.symm]
  have h₂ : dot (basisVector i) (basisVector i) = 1 := by
    simp [dot,basisVector,Pi.single_apply]
  rw [h₁,h₂] at e
  exact A.nonzero 0 (by simpa [basisVector,Pi.single_apply,hne,hne.symm] using e)

theorem at_threshold :
    slots 2 < 4 ∧ PseudoMetric (tensor (1 : Fin 4)) ∧ IsEmpty (Gauge (form (1 : Fin 4))) :=
  ⟨by decide,metric _,no_gauge (i := 0) (by decide)⟩

end Conformal

end Gromov.Curved
end
