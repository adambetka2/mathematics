module

public import gromov.curved.conormal_bracket
public import gromov.extension

@[expose] public section

/-! Coefficient derivatives commute with momentum derivatives. Evaluation in an extension field also differentiates the covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

variable [Fintype ι] {d : Derivation ℚ R R}

lemma dx_coeff (d : Derivation ℚ R R) (F : MvPolynomial ι R) (m) :
    (dx d F).coeff m = d (F.coeff m) :=
  (coeff_exists d F).choose_spec.1 m

lemma dx_add (d : Derivation ℚ R R) (F G : MvPolynomial ι R) :
    dx d (F+G) = dx d F + dx d G := by
  ext m
  simp [dx_coeff]

lemma dx_mul (d : Derivation ℚ R R) (F G : MvPolynomial ι R) :
    dx d (F*G) = dx d F * G + F * dx d G := by
  classical
  ext m
  rw [dx_coeff,AddMonoidAlgebra.coeff_add,add_apply,coeff_mul,coeff_mul,coeff_mul]
  simp only [dx_coeff,map_sum,Derivation.leibniz,smul_eq_mul,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dx_C (d : Derivation ℚ R R) (x : R) : dx d (C x : MvPolynomial ι R) = C (d x) := by
  classical
  ext m
  rw [dx_coeff,coeff_C,coeff_C]
  split <;> simp

lemma dx_X (d : Derivation ℚ R R) (i : ι) : dx d (X i) = 0 := by
  classical
  ext m
  rw [dx_coeff,coeff_X]
  split <;> simp

lemma dx_pderiv (d : Derivation ℚ R R) (i : ι) (F : MvPolynomial ι R) :
    dx d (pderiv i F) = pderiv i (dx d F) := by
  ext m
  rw [dx_coeff,coeff_pderiv,coeff_pderiv,dx_coeff]
  simp [Derivation.leibniz,mul_comm]

lemma dx_zero (d : Derivation ℚ R R) : dx d (0 : MvPolynomial ι R) = 0 := by
  ext m
  simp [dx_coeff]

def deriv (d : Derivation ℚ R R) : MvPolynomial ι R →+ MvPolynomial ι R :=
  ⟨⟨dx d,dx_zero d⟩,dx_add d⟩

lemma deriv_apply (d : Derivation ℚ R R) (F : MvPolynomial ι R) : deriv d F = dx d F := rfl

variable {K : Type} [Field K] [CharZero K] {p : R →+* K}

lemma at_field {δ : Derivation ℚ K K} (h : ∀ a, δ (p a) = p (d a))
    (ξ : ι → K) (F : MvPolynomial ι R) :
    δ (eval₂Hom p ξ F) = eval₂Hom p ξ (dx d F) +
      ∑ i, eval₂Hom p ξ (pderiv i F) * δ (ξ i) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp only [eval₂Hom_C,h,dx_C,pderiv_C,map_zero,zero_mul,Finset.sum_const_zero,add_zero]
  | add a b ha hb =>
    simp only [dx_add,map_add,ha,hb,add_mul,Finset.sum_add_distrib]
    ring
  | mul_X a i ha =>
    simp only [dx_mul,dx_X,pderiv_X,map_add,map_mul,map_zero,Derivation.leibniz,eval₂Hom_X',ha,
      smul_eq_mul,add_mul,Finset.sum_add_distrib]
    have he : (∑ j, ξ i * eval₂Hom p ξ (pderiv j a) * δ (ξ j)) =
        (∑ j, eval₂Hom p ξ (pderiv j a) * δ (ξ j)) * ξ i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    simp [Pi.single_apply,ite_mul,mul_ite]
    ring

end Gromov.Curved.Conormal
end
