module

public import gromov.curved.conormal_line

@[expose] public section

/-! The full ideal of equations on horizontal conormals is involutive for commuting total derivatives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

variable [Fintype ι]

theorem coeff_exists (d : Derivation ℚ R R) (F : MvPolynomial ι R) :
    ∃ B : MvPolynomial ι R, (∀ m, B.coeff m = d (F.coeff m)) ∧ ∀ u : ι → R,
      d (eval u F) = eval u B + ∑ j, eval u (pderiv j F) * d (u j) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨C (d a),fun m => by rw [coeff_C,coeff_C]; split <;> simp,fun u => by simp⟩
  | add p q hp hq =>
    obtain ⟨a,hc,ha⟩ := hp
    obtain ⟨b,he,hb⟩ := hq
    refine ⟨a+b,fun m => by simp [hc,he],fun u => ?_⟩
    simp only [map_add,ha,hb,add_mul,Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    obtain ⟨a,hc,ha⟩ := hp
    refine ⟨a*X i,fun m => by rw [coeff_mul_X',coeff_mul_X']; split <;> simp [hc],fun u => ?_⟩
    simp only [pderiv_X,map_add,map_mul,Derivation.leibniz,eval_X,ha,
      smul_eq_mul,add_mul,Finset.sum_add_distrib]
    have he : (∑ j, u i * eval u (pderiv j p) * d (u j)) =
        (∑ j, eval u (pderiv j p) * d (u j)) * u i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    simp [Pi.single_apply,ite_mul,mul_ite]
    ring

def dx (d : Derivation ℚ R R) (F : MvPolynomial ι R) : MvPolynomial ι R :=
  (coeff_exists d F).choose

lemma chain (d : Derivation ℚ R R) (F : MvPolynomial ι R) (u : ι → R) :
    d (eval u F) = eval u (dx d F) + ∑ j, eval u (pderiv j F) * d (u j) :=
  (coeff_exists d F).choose_spec.2 u

def poisson (D : ι → Derivation ℚ R R) (F G : MvPolynomial ι R) :=
  ∑ i, (pderiv i F * dx (D i) G - pderiv i G * dx (D i) F)

def Commutes (D : ι → Derivation ℚ R R) := ∀ i j x, D i (D j x) = D j (D i x)

lemma contraction (hd : Commutes D) (f : R) (F G : MvPolynomial ι R) :
    eval (grad D f) (poisson D F G) =
      (∑ i, eval (grad D f) (pderiv i F) * D i (eval (grad D f) G)) -
      (∑ i, eval (grad D f) (pderiv i G) * D i (eval (grad D f) F)) := by
  simp only [poisson,map_sum,map_sub,map_mul,chain,mul_add,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.mul_sum]
  have he : (∑ i, ∑ j, eval (grad D f) (pderiv i F) * (eval (grad D f) (pderiv j G) *
      D i (grad D f j))) = ∑ i, ∑ j, eval (grad D f) (pderiv i G) *
        (eval (grad D f) (pderiv j F) * D i (grad D f j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold grad
    rw [hd j i]
    ring
  rw [he]
  ring

theorem Vanishes.bracket (h : Vanishes D Q F) (k : Vanishes D Q G) (hq : Q.IsPrime)
    (hd : Commutes D) : Vanishes D Q (poisson D F G) := by
  intro f hf
  rw [contraction hd]
  exact Q.sub_mem (h.tangent hq hf (k f hf)) (k.tangent hq hf (h f hf))

lemma Vanishes.iterate (h : Vanishes D Q F) (k : Vanishes D Q G) (hq : Q.IsPrime)
    (hd : Commutes D) (a : ℕ) : Vanishes D Q ((poisson D F)^[a] G) := by
  induction a with
  | zero => exact k
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact h.bracket ih hq hd

end Gromov.Curved.Conormal
end
