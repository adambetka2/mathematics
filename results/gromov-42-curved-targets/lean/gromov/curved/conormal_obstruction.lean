module

public import gromov.curved.conormal_minor

@[expose] public section

/-! A necessary alternative at every prime containing the multiplier ideal. The non-invariant case retains all iterated bracket equations at one nonzero covector. -/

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

/-- Radical closure and bracket closure take place before passing to the residue field. -/
inductive Test (D : ι → Derivation ℚ R R) (U : κ → ι → R) (H : κ → ι → ι → R)
    (slot : ι → ι → σ) : MvPolynomial ι R → Prop where
  | start (c d : σ → κ → R) (hn : ∀ r j, (∑ k, c r k * U k j) = 0) :
      Test D U H slot (minor U H slot c d)
  | add {F G : MvPolynomial ι R} : Test D U H slot F → Test D U H slot G → Test D U H slot (F + G)
  | mul (A : MvPolynomial ι R) {F : MvPolynomial ι R} : Test D U H slot F → Test D U H slot (A * F)
  | radical (n : ℕ) {F : MvPolynomial ι R} : Test D U H slot (F^n) → Test D U H slot F
  | bracket {F G : MvPolynomial ι R} : Test D U H slot F → Test D U H slot G → Test D U H slot (poisson D F G)

theorem Test.vanishes (h : Test D U H slot F) (A : Stack.Equations D L S U H slot e)
    (hd : Commutes D) (hq : Q ∈ (multipliers S e).minimalPrimes) :
    Vanishes D Q F := by
  induction h with
  | start c d hn => exact minor_vanishes A hq c d hn
  | add _ _ h k =>
    intro f hf
    rw [map_add]
    exact Q.add_mem (h f hf) (k f hf)
  | mul a _ h =>
    intro f hf
    rw [map_mul]
    exact Q.mul_mem_left _ (h f hf)
  | radical n _ h =>
    intro f hf
    exact hq.1.1.mem_of_pow_mem n (by rw [← map_pow]; exact h f hf)
  | bracket _ _ h k => exact h.bracket k hq.1.1 hd

def Characteristic (D : ι → Derivation ℚ R R) (U : κ → ι → R) (H : κ → ι → ι → R)
    (slot : ι → ι → σ) (P : Ideal R) : Prop :=
  ∃ (K : Type) (_ : Field K) (p : R →+* K) (ξ : ι → K),
    RingHom.ker p = P ∧ ξ ≠ 0 ∧ (∃ i, ξ i = 1) ∧ ∀ F, Test D U H slot F → eval₂Hom p ξ F = 0

def Stable (D : ι → Derivation ℚ R R) (Q : Ideal R) :=
  ∀ i f, f ∈ Q → D i f ∈ Q

theorem obstruction (A : Stack.Equations D L S U H slot e) (hd : Commutes D)
    (hp : P.IsPrime) (hb : multipliers S e ≤ P) :
    (∃ Q ∈ (multipliers S e).minimalPrimes, Q ≤ P ∧ Stable D Q) ∨
      Characteristic D U H slot P := by
  obtain ⟨Q,hq,h⟩ := Ideal.exists_minimalPrimes_le hb
  by_cases hs : Stable D Q
  · exact .inl ⟨Q,hq,h,hs⟩
  unfold Stable at hs
  push Not at hs
  obtain ⟨i,f,hf,hi⟩ := hs
  obtain ⟨K,k,p,ξ,hp,hξ,hunit,hz⟩ := specialize hp hq.1.1 h hf hi
  exact .inr ⟨K,k,p,ξ,hp,hξ,hunit,fun F hF => hz F (hF.vanishes A hd hq)⟩

theorem Test.iterate (h : Test D U H slot F) (g : Test D U H slot G) (a : ℕ) :
    Test D U H slot ((poisson D F)^[a] G) := by
  induction a with
  | zero => exact g
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact h.bracket ih

end Gromov.Curved.Conormal
end
