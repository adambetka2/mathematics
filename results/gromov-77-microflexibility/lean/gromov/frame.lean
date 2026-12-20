module

public import gromov.eliminate

@[expose] public section

/-! A finite algebraic cover of the exceptional jets by regular equations.
At every bad point one of finitely many systems has a nonsingular Jacobian
minor of size n+1. The covering equations themselves need not be multipliers. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets MvPolynomial Matrix

namespace Gromov.Universal

variable {K : Type*} [Field K] [Algebra ℝ K] {n q k a d : ℕ}

def jac (p : Point n q K) (g : Fin d → RingX n q) (u : Fin d → Index n q) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => p (pderiv (u j) (g i))

lemma triangular (p : Point n q K) (G : Finset (RingX n q))
    (pool : ∀ B ⊆ level n q k, B.card ≤ n →
      ∃ g ∈ G, g ∈ subringOf (level n q k \ B) ∧ p g = 0 ∧
        ∃ t ∈ level n q k \ B, p (pderiv t g) ≠ 0)
    (d : ℕ) (hd : d ≤ n+1) :
    ∃ (g : Fin d → RingX n q) (u : Fin d → Index n q),
      (∀ i, g i ∈ G ∧ g i ∈ coeffs n q k ∧ p (g i) = 0 ∧ u i ∈ level n q k) ∧
      (∀ i, jac p g u i i ≠ 0) ∧ (jac p g u).IsLowerTriangular := by
  induction d with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨g,u,hg,hne,htri⟩ := ih (by omega)
    let B := Finset.univ.image u
    have hs : B ⊆ level n q k := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact (hg i).2.2.2
    have hb : B.card ≤ n := by
      have hh : B.card ≤ d := by simpa using (Finset.card_image_le (s := Finset.univ) (f := u))
      omega
    obtain ⟨f,hf,hsup,hz,t,ht,hft⟩ := pool B hs hb
    have hm : f ∈ coeffs n q k := by
      rw [← subring_level]
      exact subring_mono Finset.sdiff_subset hsup
    refine ⟨Fin.cons f g, Fin.cons t u, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hf,hm,hz,(Finset.mem_sdiff.mp ht).1⟩
      · simpa only [Fin.cons_succ] using hg j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hft
      · simpa only [jac,Matrix.of_apply,Fin.cons_succ] using hne j
    · intro i j
      change i < j → _
      refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
      · exact fun h => (lt_irrefl _ h).elim
      · intro _
        have hn : u l ∉ f.vars := by
          intro h
          have hx : u l ∈ level n q k \ B := mem_supported.mp hsup h
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem u (Finset.mem_univ _))
        simp [jac,pderiv_eq_zero_of_notMem_vars hn]
      · exact fun h => (Fin.not_lt_zero _ h).elim
      · intro h
        have hrl : r < l := Fin.succ_lt_succ_iff.mp h
        simpa only [jac,Matrix.of_apply,Fin.cons_succ] using htri (i := r) (j := l) hrl

/-- Finite polynomial certificate of codimension at least n+1.
All the equations and all the directions come from finite sets fixed
*before* choosing the bad jet. -/
theorem finite_cover (hn : 0 < n) (hq : slots n < q) :
    ∃ G : Finset (RingX n q), ∀ (L : Type) [Field L] [Algebra ℝ L]
      (p : Point n q L), Bad p (limit n) →
      ∃ (g : Fin (n+1) → RingX n q) (u : Fin (n+1) → Index n q),
        (∀ i, g i ∈ G ∧ g i ∈ coeffs n q (limit n) ∧
          p (g i) = 0 ∧ u i ∈ level n q (limit n)) ∧ (jac p g u).det ≠ 0 := by
  obtain ⟨G,hG⟩ := pool hn hq
  refine ⟨G,?_⟩
  intro L _ _ p hp
  obtain ⟨g,u,hg,hne,htri⟩ := triangular p G (hG L p hp) _ le_rfl
  refine ⟨g,u,hg,?_⟩
  rw [Matrix.det_of_isLowerTriangular _ htri]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hne i

theorem four_bound : limit 4 = 188 := by decide

end Gromov.Universal
end
