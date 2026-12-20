module

public import gromov.curved.graded_stationary
public import gromov.curved.uniform_manifold

@[expose] public section

/-! For q = s+n−2 the only possible obstruction with too few map constraints has a simple characteristic. The same test applies to 3 into 7. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded

open Matrix Adapter

def Border (P : Ideal (Pol n q)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K) (ξ : Fin n → K)
      (ν : Type) (_ : Fintype ν) (A : Adapter p ν) (b c : Sym n K) (t : SymSlot n),
    RingHom.ker p = P ∧ ξ ≠ 0 ∧ (∃ i, ξ i = 1) ∧ Slow p ξ ∧
    (∀ F, Test (horizontal q) U H Sym2.mk F → eval₂Hom p ξ F = 0) ∧
    Budget n A.mat ∧ Pairing A.mat ξ b c t ∧
    (∀ z, A.mat *ᵥ z = 0 → Adapter.contract ξ z = 0 → z t = 0 → z = 0) ∧
    (∀ u, ∃ z, A.mat *ᵥ z = 0 ∧ Adapter.contract ξ z = Adapter.contract u b)

theorem border {P : Ideal (Pol n q)} (hn : 3 ≤ n) (hq : n + slots n = q+2)
    (hp : P.IsPrime) (h : I n q ≤ P) (hb : ¬Tests P) : Border P := by
  have hd : n + 2 ≤ slots n := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n + 1 from by omega)
    unfold slots
    omega
  have hv : Bounded P := by by_contra ht; exact hb (Conditions.tests (many ht _))
  have hs := ((reduction hp h).resolve_left (fun ht => hb ht.tests)).resolve_left
    (no_persistence (by omega) (by omega) (by omega) hp hv)
  obtain ⟨K,hK,p,ξ,rfl,hξ,hunit,hslow,ht⟩ := hs
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt p (Adapter.rank hb (by omega))
  obtain ⟨b,c,t,hbc⟩ := A.pairs (by omega) hξ hslow ht
  have ha := A.affordable hb
  have hz (z) (hm : A.mat *ᵥ z = 0) (hk : Adapter.contract ξ z = 0) (ht' : z t = 0) : z = 0 := by
    by_contra hz
    have hh : Pairing A.mat ξ b z t :=
      ⟨hbc.first,hm,hbc.ker,hbc.pivot,ht',hz,.inl hk⟩
    have := hh.double_bounds hξ ha hk
    have := A.count
    omega
  exact ⟨K,hK,inferInstance,p,ξ,ν,hν,A,b,c,t,rfl,hξ,hunit,hslow,ht,ha,hbc,hz,
    hbc.either.resolve_left (fun hh => hbc.live (hz _ hbc.second hh hbc.zero))⟩

theorem next_case (hn : 3 ≤ n) (hq : n + slots n = q+2)
    (h : ∀ P : Ideal (Pol n q), P.IsPrime → I n q ≤ P → Border P → Tests P) :
    Case42 n q := by
  apply of_tests (by omega)
  apply finite_of
  intro P hp hI
  by_contra ht
  exact ht (h P hp hI (border hn hq hp hI ht))

theorem three_seven (h : ∀ P : Ideal (Pol 3 7), P.IsPrime → I 3 7 ≤ P → Border P → Tests P) :
    Case42 3 7 :=
  next_case (by decide) (by decide) h

end Graded

end Ambient

end Gromov.Curved.Conormal
end
