module

public import gromov.curved.manifold

@[expose] public section

/-! A nonprojective example in the given coordinates. All source manifolds and the sharp upper range. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

namespace Exponential

def factor (j : Fin q) (y : R q) := Real.exp (y j)
def form (j : Fin q) (y : R q) : Mat q := fun a b => if a = b then factor j y else 0
def tensor (j : Fin q) : Tensors q (R q) := fun _ => form j

lemma pos (j : Fin q) (y : R q) : 0 < factor j y := by
  exact Real.exp_pos _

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

lemma deriv (j : Fin q) (y w u v : R q) :
    contract (fderiv ℝ (form j) y w) u v = factor j y * w j * dot u v := by
  have hh := ((smooth j).differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line y w) (by simp)
  have he := contract_deriv hh (hasDerivAt_const (0:ℝ) u) (hasDerivAt_const (0:ℝ) v)
  have h₁ (m : Mat q) : contract m 0 v = 0 := by simp [contract]
  have h₂ (m : Mat q) : contract m u 0 = 0 := by simp [contract]
  simp only [h₁,h₂,add_zero,Function.comp_apply,eval] at he
  have h := apply_component (line y w) j
  have hd := h.exp.mul_const (dot u v)
  refine (he.unique hd).trans ?_
  simp [factor]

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
  exact A.nonzero 0 (by simpa [factor,basisVector,Pi.single_apply,hne,hne.symm] using e)


open MvPolynomial Poly

def coefficients (j : Fin q) : Coeff q := fun r a b =>
  (if a = j then if b = r then 1 else 0 else 0) -
    if r = j then if a = b then C (1/2 : ℝ) else 0 else 0

lemma component (j r : Fin q) (y u v : R q) :
    term (coefficients j) y u v r =
      u j * v r - if r = j then (1/2 : ℝ) * dot u v else 0 := by
  have e (a b : Fin q) : aeval y (coefficients j r a b) =
      (if a = j then if b = r then 1 else 0 else 0) -
        if r = j then if a = b then (1/2:ℝ) else 0 else 0 := by
    unfold coefficients
    split_ifs <;> simp
  simp only [term,e,sub_mul,Finset.sum_sub_distrib]
  by_cases hr : r = j <;> simp [hr,ite_mul,dot,Finset.mul_sum,mul_assoc]

lemma twice (j : Fin q) (y u v w : R q) :
    gammaPair (coefficients j) y u v w =
      u j * dot v w + v j * dot u w - w j * dot u v := by
  have he : dot v u = dot u v := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have aux (r : Fin q) :
      (term (coefficients j) y u v r + term (coefficients j) y v u r) * w r =
        u j * (v r * w r) + v j * (u r * w r) - if r = j then w r * dot u v else 0 := by
    rw [component,component,he]
    split <;> ring
  simp [gammaPair,aux,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,dot]

def connection (j : Fin q) : Connection (form j) where
  Γ := coefficients j
  T y := (factor j y)⁻¹ • ContinuousLinearMap.id ℝ _
  smooth := smooth j
  symmetric := by intros; simp [form,eq_comm]
  regular := by
    have hs : ContDiff ℝ ∞ (factor j) := by unfold factor; fun_prop
    exact (hs.inv (fun y => (pos j y).ne')).smul contDiff_const
  dual := by
    intro y w
    funext a
    simp [lower,form,ite_mul,mul_inv_cancel_left₀ (pos j y).ne']
  law := by
    intro y u v w
    refine Eq.trans ?_ (twice j y u v w).symm
    change koszul (form j) y u v ((factor j y)⁻¹ • w) = _
    simp only [koszul,deriv,
      Curve.dot_smul,Pi.smul_apply,smul_eq_mul]
    have hn := (pos j y).ne'
    field_simp

theorem example_metric {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    (hn : 0 < n) (hq : slots n < q) {i j : Fin q} (hne : i ≠ j) :
    PseudoMetric (tensor j) ∧ IsEmpty (Gauge (form j)) ∧
    ∃ U : Set (M → R q), Generic n q U ∧ Inverts n (tensor j) U :=
  ⟨metric j,no_gauge hne,Poly.manifold hn hq (h := tensor j) (connection j)⟩

theorem four : PseudoMetric (tensor (1 : Fin 4)) ∧ IsEmpty (Gauge (form (1 : Fin 4))) ∧
    ∃ U : Set (R 2 → R 4), Generic 2 4 U ∧ Inverts 2 (tensor (1 : Fin 4)) U :=
  example_metric (by decide) (by decide) (i := 0) (by decide)

end Exponential
end Gromov.Curved
end
