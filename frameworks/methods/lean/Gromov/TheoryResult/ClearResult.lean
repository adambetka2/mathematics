module

public import Gromov.TheoryResult.Fraction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open Curved.Conormal Gromov.Universal MvPolynomial
variable {n q : ℕ} {R K : Type} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    [Field K] [CharZero K] {D : Fin n → Derivation ℚ R R} {P I : Ideal R}

variable (X₀ : RingX n q →ₐ[ℝ] R) (z : R)

def testMonoid (B : Finset (Index n q)) : Submonoid R where
  carrier := {u | ∃ f ∈ supported ℝ (↑B : Set (Index n q))ᶜ, f ≠ 0 ∧ ∃ k : ℕ, u = X₀ f * z^k}
  one_mem' := ⟨1,one_mem _,one_ne_zero,0,by simp⟩
  mul_mem' := by
    rintro u v ⟨f,hf,hn,i,rfl⟩ ⟨g,hg,hm,j,rfl⟩
    exact ⟨f*g,mul_mem hf hg,mul_ne_zero hn hm,i+j,by rw [map_mul,pow_add]; ring⟩

omit [Algebra ℚ R] [CharZero K] in
lemma avoid_input (B : Finset (Index n q)) {Q : Ideal R} (hp : P ≤ Q)
    (hd : Disjoint (Q : Set R) ↑(testMonoid X₀ z B))
    [Algebra ℝ K] (p : R →ₐ[ℝ] K) (he : RingHom.ker p.toRingHom = P) :
    Curved.Poly.Omit (p.comp X₀) B := by
  intro S hs f hf hz
  by_contra hn
  have ha : X₀ f ∈ P := by rw [← he]; exact hz
  have hb : f ∈ supported ℝ (↑B : Set (Index n q))ᶜ :=
    mem_supported.mpr fun _ ht => Finset.disjoint_left.mp hs (mem_supported.mp hf ht)
  exact Set.disjoint_left.mp hd (hp ha) ⟨f,hb,hn,0,by simp⟩

def GenericZero (D : Fin n → Derivation ℚ R R) (I : Ideal R)
    (X₀ : RingX n q →ₐ[ℝ] R) (z : R) :=
  ∀ (L : Type) [Field L] [CharZero L] [Algebra ℝ L]
    (p : R →ₐ[ℝ] L) (F : Frame n L),
    I ≤ RingHom.ker p.toRingHom →
    (∀ i r, F.D i (p r) = p (D i r)) →
    Mobile (fun r a => p (X₀ (X (r,a)))) → p z = 0

theorem clear (i : Fin n) (hc : Commutes D) (hs : Stable D I)
    (hx : ∀ f, D i (X₀ f) = X₀ (total q i f))
    (h : GenericZero D I X₀ z) (B : Finset (Index n q)) :
    ∃ f : RingX n q, f ≠ 0 ∧ Disjoint f.vars B ∧ ∃ k : ℕ, X₀ f * z^k ∈ I := by
  have hn : ¬Disjoint (I : Set R) ↑(testMonoid X₀ z B) := by
    intro hd
    obtain ⟨Q,hQ,hp,hq⟩ := Ideal.exists_le_prime_disjoint I (testMonoid X₀ z B) hd
    obtain ⟨P,hP,hPQ⟩ := Ideal.exists_minimalPrimes_le hp
    obtain ⟨L,hL,hz,ha,p,F,he,hF⟩ := component hc hs hP
    have hu := avoid_input X₀ z B hPQ hq p he
    have hv := mobile_of_omit i hu (fun f hf => by
      change p (X₀ f) = 0 at hf
      change p (X₀ (total q i f)) = 0
      rw [← hx,← hF,hf,map_zero])
    have hm : z ∈ P := by
      rw [← he]
      exact h L p F (by rw [he]; exact hP.1.2) hF hv
    exact Set.disjoint_left.mp hq (hPQ hm) ⟨1,one_mem _,one_ne_zero,1,by simp⟩
  obtain ⟨u,hu,f,hf,h',k,rfl⟩ := Set.not_disjoint_iff.mp hn
  exact ⟨f,h',Finset.disjoint_left.mpr fun _ ht => mem_supported.mp hf ht,k,hu⟩

end Gromov.Theory
end
