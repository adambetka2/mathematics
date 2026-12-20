module

public import gromov.truncation

@[expose] public section

/-! The singular-minor condition for the actual universal metric equations.
We reconcile the unordered slot pairing with the ordered double sum. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets MvPolynomial

namespace Gromov.Universal

variable {n q k : ℕ}

lemma double_count {A : Type*} [AddCommMonoid A] (w : Fin n → Fin n → A) :
    (∑ p : SymSlot n, (w p.out.1 p.out.2 + w p.out.2 p.out.1)) =
    ∑ i, ∑ j, if i = j then w i j + w i j else w i j := by
  let t (i j : Fin n) := if i = j then w i j + w i j else w i j
  let b (p : SymSlot n) (i j : Fin n) := if Sym2.mk i j = p then t i j else 0
  have he (p : SymSlot n) (i j : Fin n) :
      b p i j = (if i = p.out.1 ∧ j = p.out.2 then w i j else 0) +
                (if i = p.out.2 ∧ j = p.out.1 then w i j else 0) := by
    have hc : Sym2.mk i j = p ↔
        (i = p.out.1 ∧ j = p.out.2) ∨ (i = p.out.2 ∧ j = p.out.1) :=
      (congrArg (Sym2.mk i j = ·) (Sym2.mk_fst_out_snd_out p).symm).to_iff.trans Sym2.eq_iff
    simp only [b, t, hc]
    split_ifs <;> try simp only [add_zero,zero_add]
    all_goals grind
  have hp (p : SymSlot n) : (∑ i, ∑ j, b p i j) =
      w p.out.1 p.out.2 + w p.out.2 p.out.1 := by
    simp [he, ite_and, Finset.sum_add_distrib]
  simp_rw [← hp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp [b, t]

def U (r : Fin q) (i : Fin n) : RingX n q := X (r, unitMI i)

def weighted (q : ℕ) (p : SymSlot n) : Row n q :=
  if p.out.1 = p.out.2 then valueRow q p + valueRow q p else valueRow q p

lemma weighted_mk (q : ℕ) (i j : Fin n) :
    weighted q (Sym2.mk i j) =
      if i = j then valueRow q (Sym2.mk i j) + valueRow q (Sym2.mk i j)
      else valueRow q (Sym2.mk i j) := by
  unfold weighted
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨e,d⟩ | ⟨e,d⟩
  · rw [e,d]
  · simp only [e,d,eq_comm (a := j) (b := i)]

theorem F_div (r : Fin q) :
    F n q r = div (next q) (flux U Sym2.mk (weighted q) r) := by
  let w (i j : Fin n) := summand r (Sym2.mk i j) i j
  have h (p : SymSlot n) :
      summand r p p.out.1 p.out.2 + summand r p p.out.2 p.out.1 =
      w p.out.1 p.out.2 + w p.out.2 p.out.1 := by
    unfold w
    rw [Sym2.mk_fst_out_snd_out, Sym2.eq_swap (a := p.out.2), Sym2.mk_fst_out_snd_out]
  unfold F
  simp_rw [h]
  rw [double_count]
  simp only [div, flux, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i = j <;>
    simp [weighted_mk, e, U, w, summand, valueRow, smul_add, Finsupp.smul_single]


lemma weight_ideal (n q : ℕ) :
    multipliers (equations (F n q)) (weighted q) = ideal n q := by
  ext a
  constructor
  · intro h p
    have e := h p
    unfold weighted at e
    split at e
    · have h' := (equations (F n q)).smul_mem (C (1/2 : ℝ)) e
      rw [smul_add, smul_add, ← add_smul, ← map_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num,
        map_one, one_smul] at h'
      exact h'
    · exact e
  · intro h p
    unfold weighted
    split
    · rw [smul_add]
      exact (equations _).add_mem (h p) (h p)
    · exact h p

lemma first_mem (r : Fin q) (i : Fin n) : U r i ∈ coeffs n q (k+1) := by
  apply coeff_X
  refine ⟨?_, ?_⟩
  · intro e
    have := congrFun e i
    simp [unitMI] at this
  · simp [deg,unitMI]

lemma unit_mem (r s : SymSlot n) :
    unitRows (RingX n q) r s ∈ coeffs n q k := by
  by_cases e : r = s <;> simp [unitRows, e, Ne.symm]

def component (k : ℕ) {K : Type*} [Field K] (p : RingX n q →+* K) :=
  RingHom.ker (p.comp (coeffs n q k).toSubring.subtype)

/-- No auxiliary module hypotheses. The test applies over any field extension
admitting a specialization of the X-jet ring. -/
theorem singular {K : Type*} [Field K] (hk : 1 ≤ k)
    (c d : SymSlot n → Fin q → RingX n q)
    (hc : ∀ s r, c s r ∈ coeffs n q (k+1))
    (hd : ∀ s r, d s r ∈ coeffs n q (k+1))
    (hn : ∀ s i, (∑ r, c s r * U r i) = 0)
    (p : RingX n q →+* K)
    (generic : component k p ∈ (contracted n q k).minimalPrimes)
    (bad : contracted n q (k+1) ≤ component (k+1) p)
    (f : coeffs n q k) (hf : p ↑f = 0) :
    p (stackMatrix (rationalTotal q) (normalMatrix (rationalTotal q) U Sym2.mk c)
      (gradientMatrix U Sym2.mk d) ↑f).det = 0 := by
  have eqs (r : Fin q) :
      div (next q) (flux U Sym2.mk (weighted q) r) ∈ equations (F n q) := by
    rw [← F_div]
    exact word_mem _ r []
  have hU (r : Fin q) (i : Fin n) : U r i ∈ coeffs n q k :=
    coeff_mono hk (first_mem (k := 0) r i)
  apply component_obstruction (equations (F n q)) (rationalTotal q) (next q)
    (next_product q) (equations_closed _) U Sym2.mk (weighted q) eqs c d hn
    (coeffs n q k).toSubring (coeffs n q (k+1)).toSubring
    (coeff_mono (Nat.le_succ k)) (fun i _ h => deriv_raises i h) _ _ p _ _ f hf
  · intro r s
    simp only [normalMatrix, Matrix.of_apply, hessian, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (coeffs n q (k+1)).sum_mem fun a _ => mul_mem (hc r a)
      ((coeffs n q (k+1)).sum_mem fun i _ =>
        (coeffs n q (k+1)).sum_mem fun j _ =>
          mul_mem (deriv_raises i (hU a j)) (unit_mem _ _))
  · intro i r s
    simp only [gradientMatrix, Matrix.of_apply, flux, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (coeffs n q (k+1)).sum_mem fun a _ => mul_mem (hd r a)
      ((coeffs n q (k+1)).sum_mem fun j _ => mul_mem (first_mem a j) (unit_mem _ _))
  · rw [weight_ideal]
    exact generic
  · rw [weight_ideal]
    intro x h hx
    exact bad (x := (⟨x,h⟩ : coeffs n q (k+1))) hx

end Gromov.Universal
end
