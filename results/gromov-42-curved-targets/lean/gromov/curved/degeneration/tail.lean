module

public import gromov.curved.degeneration.boundary

@[expose] public section

/-! Omit a finite list of jet coordinates. A derivative lifting all the remaining letters has a finite-dimensional error on arbitrary polynomials. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

def tail : Subalgebra ℚ (Pol n q) where
  carrier := {f | ∀ a ∈ E, pderiv a f = 0}
  add_mem' := fun {f g} h k a ha => by rw [map_add,h _ ha,k _ ha,add_zero]
  mul_mem' := fun {f g} h k a ha => by rw [pderiv_mul,h _ ha,k _ ha,mul_zero,zero_mul,add_zero]
  algebraMap_mem' := fun r a _ =>
    Derivation.map_algebraMap ((pderiv a : Derivation ℝ (Pol n q) (Pol n q)).restrictScalars ℚ) r

lemma tail_diff {f : Pol n q} (h : f ∈ tail E) (t : Universal.Index n q) :
    Ambient.diff t f ∈ tail E := by
  intro i hi
  rw [Ambient.diff,pderiv_comm,h _ hi,map_zero]

lemma tail_X {a : Address n q} (ha : a ∉ E) : X a ∈ tail E := by
  intro i hi
  rw [pderiv_X,Pi.single_eq_of_ne (show a ≠ i by rintro rfl; contradiction)]

def gradList (p : Pol n q →+* K) (f : Pol n q) (i : ↥E) := p (pderiv i.val f)

omit [CharZero K] in
private lemma expand_dot {ι : Type} [Fintype ι] (a b : K) (u v w : ι → K) :
    (∑ i, (u i * b + a * v i) * w i) =
      b * (∑ i, u i * w i) + a * (∑ i, v i * w i) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma split_rate (p : Pol n q →+* K) (δ : Derivation ℚ K K) (t : Universal.Index n q)
    (h : ∀ f ∈ tail E, δ (p f) = p (Ambient.diff t f)) (f : Pol n q) :
    δ (p f) = p (Ambient.diff t f) + ∑ i : E, gradList E p f i *
      (δ (p (X i.val)) - p (Ambient.diff t (X i.val))) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [h _ (by intro i _; simp)]
    simp [gradList]
  | add a b ha hb =>
    simp only [Ambient.diff,gradList] at *
    simp only [map_add,ha,hb,add_mul,Finset.sum_add_distrib]
    ring
  | mul_X a i ha =>
    have he : δ (p (X i)) = p (Ambient.diff t (X i)) + ∑ j : E, gradList E p (X i) j *
        (δ (p (X j.val)) - p (Ambient.diff t (X j.val))) := by
      by_cases hi : i ∈ E
      · rw [Finset.sum_eq_single_of_mem (⟨i,hi⟩ : E) (Finset.mem_univ _)]
        · simp [gradList]
        intro j _ hj
        have hn : i ≠ j.val := fun e => hj (Subtype.ext e.symm)
        simp [gradList,pderiv_X,Pi.single_eq_of_ne hn]
      have ht := tail_X E hi
      rw [h _ ht]
      simp only [gradList,show ∀ j : E, pderiv j.val (X i : Pol n q) = 0 from
        fun j => ht _ j.property,map_zero,zero_mul,Finset.sum_const_zero,add_zero]
    rw [map_mul,Derivation.leibniz,he,ha,smul_eq_mul,smul_eq_mul]
    simp only [gradList,Ambient.diff,pderiv_mul,map_add,map_mul]
    have hh := expand_dot (p a) (p (X i)) (gradList E p a) (gradList E p (X i)) (fun j : E =>
      δ (p (X j.val)) - p (Ambient.diff t (X j.val)))
    unfold gradList Ambient.diff at hh
    rw [hh]
    ring

end Gromov.Curved.Conormal.Degeneration
end
