module

public import gromov.curved.stack
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Polynomial equations valid on all horizontal conormals. Differentiate along a line before specialization. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

def grad (D : ι → Derivation ℚ R R) (f : R) (i : ι) := D i f

def Vanishes (D : ι → Derivation ℚ R R) (Q : Ideal R) (F : MvPolynomial ι R) :=
  ∀ f ∈ Q, eval (grad D f) F ∈ Q

def line (u v : ι → R) : MvPolynomial ι R →+* Polynomial R :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i))

omit [Algebra ℚ R] in
lemma line_value (u v : ι → R) (t : R) (F : MvPolynomial ι R) :
    Polynomial.eval t (line u v F) = eval (fun i => u i + t * v i) F := by
  change (Polynomial.evalRingHom t) (line u v F) = _
  rw [line,map_eval₂Hom]
  have h : (Polynomial.evalRingHom t).comp (Polynomial.C : R →+* Polynomial R) = RingHom.id R := by
    ext; simp
  rw [h]
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C]
  rfl

variable [Fintype ι]

omit [Algebra ℚ R] in
lemma line_tangent (u v : ι → R) (F : MvPolynomial ι R) :
    Polynomial.eval 0 (Polynomial.derivative (line u v F)) =
      ∑ i, eval u (pderiv i F) * v i := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,hp,line_value,line_value]
    have he : Polynomial.eval 0 (Polynomial.derivative (line u v (X j))) = v j := by
      simp [line]
    simp only [he,zero_mul,add_zero,eval_X,pderiv_mul,pderiv_X,map_add,map_mul,
      add_mul,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [Pi.single_apply,ite_mul,mul_ite]

omit [Fintype ι] in
lemma vanish_line (hq : Q.IsPrime) (h : Vanishes D Q F) {f g : R} (hf : f ∈ Q) (hg : g ∈ Q) :
    Polynomial.map (Ideal.Quotient.mk Q) (line (grad D f) (grad D g) F) = 0 := by
  let := hq
  let : Infinite (R ⧸ Q) := Infinite.of_injective _ (algebraMap ℚ (R ⧸ Q)).injective
  apply Polynomial.zero_of_eval_zero
  intro t
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [Polynomial.eval_map_apply,line_value,Ideal.Quotient.eq_zero_iff_mem]
  have ht := h (f + a*g) (Q.add_mem hf (Q.mul_mem_left _ hg))
  rw [← Ideal.Quotient.eq_zero_iff_mem] at ht
  change (Ideal.Quotient.mk Q) (eval _ F) = 0 at ht
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  unfold eval at ht ⊢
  rw [map_eval₂Hom] at ht ⊢
  simpa only [grad,map_add,Derivation.leibniz,smul_eq_mul,map_mul,
    (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr hg,zero_mul,add_zero] using ht


lemma Vanishes.tangent (h : Vanishes D Q F) (hq : Q.IsPrime)
    {f g : R} (hf : f ∈ Q) (hg : g ∈ Q) :
    (∑ i, eval (grad D f) (pderiv i F) * D i g) ∈ Q := by
  change (∑ i, eval (grad D f) (pderiv i F) * grad D g i) ∈ Q
  rw [← line_tangent,← Ideal.Quotient.eq_zero_iff_mem,← Polynomial.eval_map_apply,
    ← Polynomial.derivative_map,vanish_line hq h hf hg]
  simp

omit [Fintype ι] in
lemma Vanishes.scaled (h : Vanishes D Q F) (hq : Q.IsPrime)
    {K : Type} [Field K] (p : R →+* K) (hp : RingHom.ker p = Q)
    {f : R} (hf : f ∈ Q) (t : K) :
    eval₂Hom p (fun i => t * p (D i f)) F = 0 := by
  have he := vanish_line hq h (Q.zero_mem) hf
  let k := Ideal.Quotient.lift Q p (fun x hx => show x ∈ RingHom.ker p by rwa [hp])
  have ht := congrArg (Polynomial.eval₂ k t) he
  rw [Polynomial.eval₂_map,Polynomial.eval₂_zero] at ht
  change (Polynomial.eval₂RingHom p t) (line _ _ F) = 0 at ht
  rw [line,map_eval₂Hom] at ht
  have hk : (Polynomial.eval₂RingHom p t).comp (Polynomial.C : R →+* Polynomial R) = p := by
    ext; simp
  rw [hk] at ht
  simpa only [map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    Polynomial.eval₂_X,grad,map_zero,zero_add] using ht

end Gromov.Curved.Conormal
end
