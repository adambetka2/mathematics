module

public import gromov.curved.conormal_bracket
public import gromov.curved.conormal_valuation

@[expose] public section

/-! All maximal minors of the augmented adjoint symbol vanish on the horizontal conormals, as do their iterated brackets. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

open Matrix
variable [Fintype ι] {κ σ : Type} [Fintype κ] [Fintype σ] [DecidableEq σ]
    {W : Type} [AddCommGroup W] [Module R W] {L : ι → W →+ W}
    {S : Submodule R W} {U : κ → ι → R} {e : σ → W} {slot : ι → ι → σ}
    {H : κ → ι → ι → R}

def pencil (N : Matrix σ σ R) (B : ι → Matrix σ σ R) : MvPolynomial ι R :=
  (Matrix.of fun r s => C (N r s) + ∑ i, X i * C (B i r s)).det

omit [Algebra ℚ R] in
lemma pencil_value (N : Matrix σ σ R) (B : ι → Matrix σ σ R)
    {K : Type} [CommRing K] (p : R →+* K) (ξ : ι → K) :
    eval₂Hom p ξ (pencil N B) =
      (Matrix.of fun r s => p (N r s) + ∑ i, ξ i * p (B i r s)).det := by
  rw [pencil,RingHom.map_det]
  congr 1
  ext r s
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,map_add,map_sum,map_mul,
    eval₂Hom_C,eval₂Hom_X']

lemma pencil_at (N : Matrix σ σ R) (B : ι → Matrix σ σ R) (f : R) :
    eval (grad D f) (pencil N B) = (stackMatrix D N B f).det := by
  rw [eval,pencil_value]
  congr 1
  ext r s
  rw [stack_entry]
  rfl

def minor (U : κ → ι → R) (H : κ → ι → ι → R) (slot : ι → ι → σ)
    (c d : σ → κ → R) :=
  pencil (Stack.matrix H slot c) (gradientMatrix U slot d)

theorem minor_vanishes (A : Stack.Equations D L S U H slot e) (hq : Q ∈ (multipliers S e).minimalPrimes)
    (c d : σ → κ → R) (hn : ∀ r j, (∑ k, c r k * U k j) = 0) :
    Vanishes D Q (minor U H slot c d) := by
  intro f hf
  rw [minor,pencil_at]
  obtain ⟨a,ha,m,hm⟩ := separate_component hq hf
  have hn' (r : σ) (j : ι) : (∑ k, (a • c) r k * U k j) = 0 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hn,mul_zero]
  have hx := hq.1.1.mem_of_pow_mem (2*m) (hq.1.2 (Stack.minor_power A _ d hn' _ m hm))
  rw [Stack.scale] at hx
  let _ := hq.1.1
  let K := FractionRing (R ⧸ Q)
  let p : R →+* K := (algebraMap (R ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  have he (x : R) : p x = 0 ↔ x ∈ Q :=
    (map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ Q) K)).trans Ideal.Quotient.eq_zero_iff_mem
  have hz := (he _).mpr hx
  rw [stack_specialize D _ _ f a p ((he _).mpr hf)] at hz
  exact (he _).mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (mt (he a).mp ha)))

end Gromov.Curved.Conormal
end
