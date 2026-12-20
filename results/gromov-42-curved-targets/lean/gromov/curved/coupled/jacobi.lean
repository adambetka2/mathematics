module

public import gromov.curved.mixed.cross

@[expose] public section

/-! Jacobi identity for the horizontal Poisson bracket with commuting total derivatives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open MvPolynomial
variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
    {D : ι → Derivation ℚ R R}

private def entry (D : ι → Derivation ℚ R R) (F G : MvPolynomial ι R) (i : ι) :=
  pderiv i F * dx (D i) G - pderiv i G * dx (D i) F

private def nestedSum (D : ι → Derivation ℚ R R) (F G H : MvPolynomial ι R) (i j : ι) :=
  entry D F (entry D G H j) i + entry D G (entry D H F j) i + entry D H (entry D F G j) i

private lemma dx2 (hd : Commutes D) (i j : ι) (F : MvPolynomial ι R) :
    dx (D i) (dx (D j) F) = dx (D j) (dx (D i) F) := by
  ext m
  rw [dx_coeff,dx_coeff,dx_coeff,dx_coeff,hd]

private lemma dxSub (d : Derivation ℚ R R) (F G : MvPolynomial ι R) :
    dx d (F-G) = dx d F - dx d G := map_sub (deriv d) F G

private lemma cancel (hd : Commutes D) (F G H : MvPolynomial ι R) (i j : ι) :
    nestedSum D F G H i j + nestedSum D F G H j i = 0 := by
  simp only [nestedSum,entry,dxSub,dx_mul,dx_pderiv,map_sub,Derivation.leibniz,
    smul_eq_mul,dx2 hd j i,pderiv_comm j i]
  ring

private lemma nestedExpand (D : ι → Derivation ℚ R R) (F G H : MvPolynomial ι R) :
    poisson D F (poisson D G H) = ∑ i, ∑ j, entry D F (entry D G H j) i := by
  apply Finset.sum_congr rfl
  intro i _
  have hx : dx (D i) (poisson D G H) = ∑ j, dx (D i) (entry D G H j) :=
    map_sum (deriv (D i)) (entry D G H) _
  rw [hx]
  change _ - pderiv i (∑ j, entry D G H j) * _ = _
  rw [map_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  rfl

theorem jacobi (hd : Commutes D) (F G H : MvPolynomial ι R) :
    poisson D F (poisson D G H) + poisson D G (poisson D H F) +
      poisson D H (poisson D F G) = 0 := by
  simp only [nestedExpand,← Finset.sum_add_distrib]
  let S := nestedSum D F G H
  change (∑ i, ∑ j, S i j) = 0
  have he : (∑ i, ∑ j, S i j) + (∑ i, ∑ j, S i j) = 0 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib,S,cancel hd,Finset.sum_const_zero]
  have hw := congrArg (fun x => (1/2 : ℚ) • x) he
  rw [smul_zero,← two_smul ℚ,smul_smul,show (1/2:ℚ)*2 = 1 by norm_num,one_smul] at hw
  exact hw

end Gromov.Curved.Conormal.Coupled
end
