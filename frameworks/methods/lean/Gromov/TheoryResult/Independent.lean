module

public import Gromov.TheoryResult.Order

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open MvPolynomial
variable {n k q : ℕ} {S R J K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Matrix
variable [Fintype R] {f : R → S → Poly n K}

def pencil (f : R → S → Poly n K) (ξ : Fin n → K) :=
  Matrix.of fun r s => eval ξ (f r s)

lemma polynomial_rows [DecidableEq R] {ξ : Fin n → K} {j : R → S}
    (h : ((pencil f ξ).submatrix id j).det ≠ 0) : LinearIndependent (Poly n K) f := by
  let M := Matrix.of fun r t => f r (j t)
  have he : M.det ≠ 0 := by
    intro hz
    have hh := congrArg (eval ξ) hz
    rw [RingHom.map_det,map_zero] at hh
    exact h hh
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp (linearIndependent_rows_of_det_ne_zero he) c
  funext i
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,M,row,of_apply] using
    congrFun hc (j i)

lemma mon_independent (n k : ℕ) (K : Type) [Field K] :
    LinearIndependent K (fun a : Box n k => mon K (coord a)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have he := congrArg (fun p : Poly n K => p.coeff (power (coord a))) hc
  simp only [coeff_sum,AddMonoidAlgebra.coeff_smul,smul_apply,mon,coeff_monomial,
    power_inj.eq_iff,coord_injective.eq_iff,smul_eq_mul] at he
  simpa [mul_ite] using he

lemma mon_shifts (h : LinearIndependent (Poly n K) f) (k : ℕ) :
    LinearIndependent K (fun t : R × Box n k => mon K (coord t.2) • f t.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  let a := fun r => ∑ i : Box n k, c (r,i) • mon K (coord i)
  have hz : (∑ r, a r • f r) = 0 := by
    rw [Fintype.sum_prod_type] at hc
    simpa only [a,Finset.sum_smul,smul_assoc] using hc
  exact Fintype.linearIndependent_iff.mp (mon_independent n k K) _
    (Fintype.linearIndependent_iff.mp h _ hz t.1) t.2

namespace System
variable [CharZero K] {A : System n S K V}

lemma independent {d : R → ℕ} {b : R → MI n} {w : R → Row n S K}
    (h : ∀ i, A.Order (b i) (d i) (w i) (f i)) (hi : LinearIndependent K f) :
    LinearIndependent K w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hn
  let s := Finset.univ.filter fun i => c i ≠ 0
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s d ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  let u := fun r => if d r = d j then c r else 0
  have he : (∑ r, u r • f r) = 0 := by
    funext l
    apply MvPolynomial.ext
    intro a
    obtain ⟨a,rfl⟩ := (show Function.Surjective (power (n := n)) from Finsupp.equivFunOnFinite.symm.surjective) a
    simp only [Finset.sum_apply,Pi.smul_apply,coeff_sum,AddMonoidAlgebra.coeff_smul,
      smul_apply,Pi.zero_apply,AddMonoidAlgebra.coeff_zero,zero_apply]
    by_cases hz : deg a + A.weight l = d j
    · have h0 := DFunLike.congr_fun hc (l,a)
      rw [sum_apply,zero_apply] at h0
      refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h0
      rw [smul_apply,(h r).top]
      dsimp only [u]
      by_cases hr : d r = d j
      · simp [hr,hz]
      rw [ite_eq_right hr,zero_smul]
      by_cases hc' : c r = 0
      · rw [hc',zero_smul]
      have := hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc'⟩)
      rw [(h r).high l a (by omega),smul_zero]
    apply Finset.sum_eq_zero
    intro r _
    rw [(h r).top]
    by_cases h' : d r = d j <;> simp [h',u,hz]
  have hu := Fintype.linearIndependent_iff.mp hi _ he j
  exact (Finset.mem_filter.mp hj).2 (by simpa [u] using hu)

end System

end Gromov.Theory
end
