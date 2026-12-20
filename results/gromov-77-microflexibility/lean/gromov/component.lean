module

public import gromov.normal
public import gromov.prime

@[expose] public section

/-! The component obstruction with contraction to a finite coefficient ring.
T and T' play the roles of the order-k and order-(k+1) polynomial subrings.
Differentiated witnesses still live in the unrestricted differential module. -/

set_option autoImplicit false
noncomputable section

open Matrix

namespace Gromov

variable {R : Type*} [CommRing R] {K : Type*} [Field K]
    {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]

lemma determinant_mem (T : Subring R) (A : Matrix σ σ R)
    (h : ∀ i j, A i j ∈ T) : A.det ∈ T := by
  let B : Matrix σ σ T := Matrix.of fun i j => ⟨A i j, h i j⟩
  have e : T.subtype.mapMatrix B = A := by ext; rfl
  have hd := T.subtype.map_det B
  rw [e] at hd
  rw [← hd]
  exact B.det.property

variable [Algebra ℚ R]

omit [Fintype σ] [DecidableEq σ] in
lemma stack_entry (D : ι → Derivation ℚ R R) (N : Matrix σ σ R)
    (B : ι → Matrix σ σ R) (f : R) (r s : σ) :
    stackMatrix D N B f r s = N r s + ∑ i, D i f * B i r s := by
  simp [stackMatrix, Matrix.sum_apply]

lemma stack_specialize (D : ι → Derivation ℚ R R) (N : Matrix σ σ R)
    (B : ι → Matrix σ σ R) (f h : R) (p : R →+* K) (hp : p f = 0) :
    p (stackMatrix D (h • N) B (f*h)).det =
      p h ^ Fintype.card σ * p (stackMatrix D N B f).det := by
  have eq : p.mapMatrix (stackMatrix D (h • N) B (f*h)) =
      p h • p.mapMatrix (stackMatrix D N B f) := by
    ext r s
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, stack_entry,
      Matrix.smul_apply, smul_eq_mul, Derivation.leibniz, map_add, map_mul, hp,
      zero_mul, zero_add, map_sum, mul_add, Finset.mul_sum, mul_assoc]
  rw [RingHom.map_det, eq, Matrix.det_smul, RingHom.map_det]

omit [Fintype σ] in
lemma scale_normal (D : ι → Derivation ℚ R R) (U : κ → ι → R)
    (slot : ι → ι → σ) (c : σ → κ → R) (h : R) :
    normalMatrix D U slot (h • c) = h • normalMatrix D U slot c := by
  ext i j
  simp [normalMatrix, Finset.sum_apply, Finset.mul_sum, mul_assoc]

variable {W : Type*} [AddCommGroup W] [Module R W]

/-- At a bad extension of a generic point of a component, *every* equation
of that component has singular stacked minors. There is no radicality
hypothesis and no passage to complex points or Nullstellensatz. -/
theorem component_obstruction
    (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (closed : ∀ i x, x ∈ S → nabla i x ∈ S)
    (U : κ → ι → R) (slot : ι → ι → σ) (e : σ → W)
    (eqs : ∀ k, div nabla (flux U slot e k) ∈ S)
    (c d : σ → κ → R) (hn : ∀ r j, (∑ k, c r k * U k j) = 0)
    (T T' : Subring R) (incl : T ≤ T')
    (diff : ∀ i, ∀ x ∈ T, D i x ∈ T')
    (hN : ∀ r s, normalMatrix D U slot c r s ∈ T')
    (hB : ∀ i r s, gradientMatrix U slot d i r s ∈ T')
    (p : R →+* K)
    (generic : RingHom.ker (p.comp T.subtype) ∈
        (Ideal.comap T.subtype (multipliers S e)).minimalPrimes)
    (bad : ∀ x ∈ T', x ∈ multipliers S e → p x = 0)
    (f : T) (hf : p f = 0) :
    p (stackMatrix D (normalMatrix D U slot c) (gradientMatrix U slot d) f).det = 0 := by
  have hfk : f ∈ RingHom.ker (p.comp T.subtype) := hf
  obtain ⟨h,hh,m,hm⟩ := separate_component generic hfk
  have hn' (r : σ) (j : ι) : (∑ k, ((h : R) • c) r k * U k j) = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hn, mul_zero]
  let N := normalMatrix D U slot c
  let B := gradientMatrix U slot d
  let A := stackMatrix D ((h : R) • N) B ((f : R)*h)
  have st : Stacked S D U slot e ((f : R)*h) A := by
    have H := stacked_divergence S D nabla product U slot e eqs ((h : R) • c) d hn'
      ((f : R)*h)
    rw [scale_normal] at H
    exact H
  have hm' : ((f : R)*h)^m ∈ multipliers S e := by
    change T.subtype ((f*h)^m) ∈ multipliers S e at hm
    rw [map_pow, map_mul] at hm
    exact hm
  have hp := minor_power S D nabla product closed U slot e eqs _ A st m hm'
  have ha : A.det ∈ T' := by
    apply determinant_mem
    intro r s
    rw [show A = stackMatrix D ((h : R) • N) B ((f : R)*h) from rfl, stack_entry]
    exact T'.add_mem (T'.mul_mem (incl h.property) (hN r s))
      (T'.sum_mem fun i _ => T'.mul_mem (diff i _ (T.mul_mem f.property h.property)) (hB i r s))
  have hz := bad _ (T'.pow_mem ha (2*m)) hp
  rw [map_pow] at hz
  have zero : p A.det = 0 := by
    by_contra he
    exact (pow_ne_zero _ he) hz
  have hph : p ↑h ≠ 0 := hh
  have ev := stack_specialize D N B (f : R) h p hf
  exact (mul_eq_zero.mp (ev.symm.trans zero)).resolve_left (pow_ne_zero _ hph)

end Gromov
end
