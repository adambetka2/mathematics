module

public import gromov.curved.graded_cancel

@[expose] public section

/-! If the graded annihilator has no nonzero characteristic covector over a prime, every high monomial lifts up to lower orders and an error in the prime. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded


variable {P : Ideal (Pol n q)}

def fiber (P : Ideal (Pol n q)) : Ideal (Symb n q) :=
  ann n q ⊔ RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk P))

def AtInfinity (P : Ideal (Pol n q)) :=
  ∃ (K : Type) (_ : Field K) (p : Pol n q →+* K) (ξ : Fin n → K),
    RingHom.ker p = P ∧ ξ ≠ 0 ∧ ∀ f ∈ ann n q, eval₂Hom p ξ f = 0

def powers (hp : P.IsPrime) (i : Fin n) : Submonoid (Symb n q) where
  carrier := {u | ∃ c ∉ P, ∃ d : ℕ, u = C c * X i ^ d}
  one_mem' := ⟨1,hp.one_notMem,0,by simp⟩
  mul_mem' := by
    rintro u v ⟨a,ha,k,rfl⟩ ⟨b,hb,l,rfl⟩
    exact ⟨a*b,hp.mul_notMem ha hb,k+l,by rw [map_mul,pow_add]; ring⟩

lemma fraction {R : Type} [CommRing R] (J : Ideal R) (hj : J.IsPrime) :
    ∃ (K : Type) (_ : Field K) (φ : R →+* K), ∀ x, φ x = 0 ↔ x ∈ J := by
  let K := FractionRing (R ⧸ J)
  let φ : R →+* K := (algebraMap (R ⧸ J) K).comp (Ideal.Quotient.mk J)
  exact ⟨K,inferInstance,φ,fun x =>
    (map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ J) K)).trans Ideal.Quotient.eq_zero_iff_mem⟩

theorem power (hp : P.IsPrime) (h : ¬AtInfinity P) (i : Fin n) :
    ∃ c ∉ P, ∃ d : ℕ, C c * X i ^ d ∈ fiber P := by
  by_contra ht
  have hd : Disjoint (fiber P : Set (Symb n q)) (powers hp i) := by
    rw [Set.disjoint_left]
    rintro _ hw ⟨c,hc,d,rfl⟩
    exact ht ⟨c,hc,d,hw⟩
  obtain ⟨J,hj,hl,he⟩ := Ideal.exists_le_prime_disjoint (fiber P) (powers hp i) hd
  obtain ⟨K,hK,φ,hk⟩ := fraction J hj
  refine h ⟨K,hK,φ.comp C,fun j => φ (X j),?_,?_,?_⟩
  · ext a
    rw [RingHom.mem_ker,RingHom.comp_apply,hk]
    refine ⟨fun ha => by
      by_contra hn
      exact Set.disjoint_left.mp he ha ⟨a,hn,0,by simp⟩,fun ha => hl (Submodule.mem_sup_right ?_)⟩
    rw [RingHom.mem_ker,map_C,(Ideal.Quotient.eq_zero_iff_mem.mpr ha),map_zero]
  · intro hn
    exact Set.disjoint_left.mp he ((hk _).mp (congrFun hn i)) ⟨1,hp.one_notMem,1,by simp⟩
  · intro f hf
    have hh : eval₂Hom (φ.comp C) (fun j => φ (X j)) = φ := by
      ext <;> simp
    rw [hh]
    exact (hk _).mpr (hl (Submodule.mem_sup_left hf))

lemma all_powers (hp : P.IsPrime) (h : ¬AtInfinity P) :
    ∃ b : ℕ, ∀ a : MI n, b < deg a → ∃ c ∉ P,
      monomial (idx a) c ∈ fiber P := by
  choose c hc d hd using power hp h
  refine ⟨deg d,fun a ha => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, d i < a i := by
    by_contra! hh
    exact (not_le_of_gt ha) (deg_mono hh)
  have hle : Finsupp.single i (d i) ≤ idx a := Finsupp.single_le_iff.mpr (by simpa using hi.le)
  refine ⟨c i,hc i,?_⟩
  have ht := (fiber P).mul_mem_left (monomial (idx a - Finsupp.single i (d i)) 1) (hd i)
  rwa [C_mul_X_pow_eq_monomial,monomial_mul_monomial,tsub_add_cancel_of_le hle,one_mul] at ht

end Graded

end Ambient

end Gromov.Curved.Conormal
end
