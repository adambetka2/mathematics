module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Gromov

theorem separate_component {R : Type*} [CommRing R] {I P : Ideal R}
    (hp : P ∈ I.minimalPrimes) {f : R} (hf : f ∈ P) :
    ∃ h ∉ P, ∃ m : ℕ, (f*h)^m ∈ I := by
  have pp := hp.1.1
  let S : Submonoid R := {
    carrier := {u | ∃ d ∉ P, ∃ a : ℕ, u = d * f^a}
    one_mem' := ⟨1, pp.one_notMem, 0, by simp⟩
    mul_mem' := by
      rintro u v ⟨d,hd,a,rfl⟩ ⟨e,he,b,rfl⟩
      exact ⟨d*e, pp.mul_notMem hd he, a+b, by rw [pow_add]; ring⟩ }
  have nd : ¬Disjoint (I : Set R) S := by
    intro dis
    obtain ⟨Q,hq,hl,hdis⟩ := Ideal.exists_le_prime_disjoint I S dis
    have le : Q ≤ P := by
      intro r hr
      by_contra hn
      exact Set.disjoint_left.mp hdis hr ⟨r, hn, 0, by simp⟩
    have rev : P ≤ Q := hp.2 ⟨hq,hl⟩ le
    exact Set.disjoint_left.mp hdis (rev hf) ⟨1, pp.one_notMem, 1, by simp⟩
  obtain ⟨u,hu,d,hd,a,eq⟩ := Set.not_disjoint_iff.mp nd
  refine ⟨d,hd,a+1,?_⟩
  have he : (f*d)^(a+1) = (d^a*f)*u := by rw [eq, mul_pow, pow_succ, pow_succ]; ring
  rw [he]
  exact I.mul_mem_left _ hu

end Gromov
