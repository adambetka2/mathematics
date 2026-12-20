module

public import gromov.curved.conormal_detect

@[expose] public section

/-! A necessary alternative for a prime of the untruncated curved adjoint with few independent map-jet conditions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

abbrev Weight (n q : ℕ) := SymSlot n → Fin q → Pol n q

def Normal (c : Weight n q) := ∀ r j, (∑ t, c r t * U t j) = 0

def Slow {K : Type} [Field K] (p : Pol n q →+* K) (ξ : Fin n → K) :=
  ∀ (c d a b : Weight n q) (l : Fin q) (k : SymSlot n),
    Frozen U c → Frozen U d → Frozen U a → Frozen U b → Normal c → Normal a →
    (∀ i, c i l = 0) → (∀ i, i ≠ k → a i l = 0) → p (a k l) ≠ 0 →
    ∀ i j, eval₂Hom p ξ ((symbolMatrix U H Sym2.mk a b).adjugate (Sym2.mk i j) k) ≠ 0 →
      ∀ r, eval₂Hom p ξ (pderiv r (minor U H Sym2.mk c d)) = 0

def Stationary (P : Ideal (Pol n q)) : Prop :=
  ∃ (K : Type) (_ : Field K) (p : Pol n q →+* K) (ξ : Fin n → K),
    RingHom.ker p = P ∧ ξ ≠ 0 ∧ (∃ i, ξ i = 1) ∧ Slow p ξ ∧
      ∀ F, Test (horizontal q) U H Sym2.mk F → eval₂Hom p ξ F = 0

def Invariant (P : Ideal (Pol n q)) :=
  ∃ Q ∈ (I n q).minimalPrimes, Q ≤ P ∧ Stable (horizontal q) Q

theorem reduction {P : Ideal (Pol n q)} (hp : P.IsPrime) (hb : I n q ≤ P) :
    Conditions P (n+1) ∨ Invariant P ∨ Stationary P := by
  by_cases hv : Bounded P
  case neg => exact .inl (many hv _)
  right
  rcases alternative hp hb with hh|⟨K,hK,p,ξ,he,hξ,hunit,hz⟩
  · exact .inl hh
  refine .inr ⟨K,hK,p,ξ,he,hξ,hunit,?_,hz⟩
  intro c d a b l k hc hd ha hb hn hn' h0 h1 hk i j h
  have hm := hv.probe l
  rw [← he] at hm
  exact stationary_minor hz (fun _ _ => Sym2.eq_swap) hm hc hd ha hb hn hn' h0 h1 hk h

end Ambient

end Gromov.Curved.Conormal
end
