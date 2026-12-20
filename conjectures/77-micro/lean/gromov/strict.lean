module

public import gromov.defect
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-! A direct proof of strict loss of algebraically independent coordinates
under a proper specialization of prime ideals. The same polynomial ring
of jet coordinates is used at both points. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets MvPolynomial

namespace Gromov.Universal

variable {K L : Type*} [Field K] [Field L] [Algebra ℝ K] [Algebra ℝ L]
    {n q k : ℕ}

lemma adjoin_one (S : Finset (Index n q)) (t : Index n q)
    {f : RingX n q} (hf : f ∈ subringOf (insert t S)) :
    f ∈ Algebra.adjoin (subringOf S) ({X t} : Set (RingX n q)) := by
  let T := Algebra.adjoin (subringOf S) ({X t} : Set (RingX n q))
  have hs (g : RingX n q) (hg : g ∈ subringOf S) : g ∈ T :=
    T.algebraMap_mem ⟨g,hg⟩
  rw [subringOf,supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨u,h,rfl⟩ := hz
    rcases Finset.mem_insert.mp h with he | h
    · subst u; exact Algebra.subset_adjoin (Set.mem_singleton _)
    · exact hs _ (subring_X h)
  | algebraMap r => exact hs _ ((subringOf S).algebraMap_mem r)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

lemma aeval_mem {S : Finset (Index n q)} (hs : S ⊆ level n q k)
    {f : RingX n q} (hf : f ∈ coeffs n q k) (g : Polynomial (subringOf S)) :
    Polynomial.aeval f g ∈ coeffs n q k := by
  have incl : subringOf S ≤ coeffs n q k := by
    rw [← subring_level]
    exact subring_mono hs
  have hm := Polynomial.aeval_mem_adjoin_singleton (subringOf S) (p := g) f
  generalize Polynomial.aeval f g = z at hm ⊢
  induction hm using Algebra.adjoin_induction with
  | mem z hz => rwa [Set.mem_singleton_iff.mp hz]
  | algebraMap r => exact incl r.property
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- At p the coordinates S are independent. If p specializes the more
generic point y properly, y has room for at least one additional coordinate. -/
theorem enlarge (p : Point n q K) (y : Point n q L)
    (le : ∀ f ∈ coeffs n q k, y f = 0 → p f = 0)
    (proper : ∃ f ∈ coeffs n q k, p f = 0 ∧ y f ≠ 0)
    (S : Finset (Index n q)) (hs : S ⊆ level n q k) (hi : Independent p S) :
    ∃ t ∈ level n q k \ S, Independent y (insert t S) := by
  classical
  by_contra! h
  let A := subringOf S
  let : Algebra A K := (p.comp A.val).toRingHom.toAlgebra
  let : Algebra A L := (y.comp A.val).toRingHom.toAlgebra
  let P : RingX n q →ₐ[A] K := {
    toRingHom := p.toRingHom
    commutes' := fun _ => rfl }
  let Y : RingX n q →ₐ[A] L := {
    toRingHom := y.toRingHom
    commutes' := fun _ => rfl }
  have const (f : RingX n q) (hf : f ∈ A) : IsAlgebraic A (Y f) :=
    isAlgebraic_algebraMap (A := L) (⟨f,hf⟩ : A)
  have gen (t : Index n q) (ht : t ∈ level n q k) : IsAlgebraic A (Y (X t)) := by
    by_cases hm : t ∈ S
    · exact const _ (subring_X hm)
    have dep := h t (Finset.mem_sdiff.mpr ⟨ht,hm⟩)
    unfold Independent at dep
    push Not at dep
    obtain ⟨f,hf,hz,hn⟩ := dep
    have hu := adjoin_one S t hf
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hu
    obtain ⟨g,hg⟩ := hu
    change Polynomial.aeval (X t : RingX n q) g = f at hg
    refine ⟨g,fun he => hn ?_,?_⟩
    · rw [← hg,he,map_zero]
    · rw [Polynomial.aeval_algHom_apply,hg]
      exact hz
  have alg (f : RingX n q) (hf : f ∈ coeffs n q k) : IsAlgebraic A (Y f) := by
    unfold coeffs at hf
    induction hf using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨t,ht,rfl⟩ := hz
      exact gen t (mem_level.mpr ht)
    | algebraMap r => exact const _ (A.algebraMap_mem r)
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
  obtain ⟨f,hf,hz,hn⟩ := proper
  obtain ⟨g,hg,hge⟩ := (alg f hf).exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hn)
  rw [Polynomial.aeval_algHom_apply] at hge
  have hpe : P (Polynomial.aeval f g) = 0 := le _ (aeval_mem hs hf g) hge
  have hpf : P f = 0 := hz
  rw [← Polynomial.aeval_algHom_apply,hpf, ← Polynomial.coeff_zero_eq_aeval_zero'] at hpe
  exact hg (Subtype.ext (hi _ (g.coeff 0).property hpe))

end Gromov.Universal
end
