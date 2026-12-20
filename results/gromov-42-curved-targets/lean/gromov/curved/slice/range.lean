module

public import gromov.curved.slice.cost
public import gromov.curved.graded_three

@[expose] public section

/-! The displaced point rules out every simple characteristic and gives two independent kernel relations at a fixed covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

open Gromov.Jets Ambient
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {ξ : Fin n → K}

open Matrix
variable {P Q : Ideal (Pol n q)}

theorem proper (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (ht : ¬Ambient.Tests P) (hQ : Q ∈ (I n q).minimalPrimes) :
    ProperFiber (horizontal q) Q P := by
  intro K _ _ p hp
  subst P
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt p (Adapter.rank ht hu)
  obtain ⟨η,hη⟩ := Adapter.good hn (hq.trans_le A.count) (A.affordable ht)
  let ξ := TwoJet.embed K η
  by_contra! h
  have hh : SingularTests A.bundle (MvPolynomial.eval₂Hom p ξ) :=
    A.vanish (fun F hF => h F ξ (hF.vanishes system commute hQ))
  obtain ⟨b,hb,hb'⟩ := hh.kernel
  obtain ⟨hm,hk⟩ := A.separate _ hb
  exact hb' (hη _ hm hk)

def Defect (n q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K) (ξ : Fin n → K)
      (ν : Type) (_ : Fintype ν) (A : Adapter p ν) (b c : Adapter.Sym n K) (t : SymSlot n),
    Freedom p ξ ∧ ξ ≠ 0 ∧ Adapter.Pairing A.mat ξ b c t ∧
    Adapter.contract ξ c = 0 ∧
    ∃ Q ∈ (I n q).minimalPrimes, cone (horizontal q) Q ≤ RingHom.ker (MvPolynomial.eval₂Hom p ξ)

theorem displaced (hn : 2 ≤ n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (hb : I n q ≤ P) (ht : ¬Ambient.Tests P) (hi : ¬Invariant P) :
    Defect n q := by
  obtain ⟨Q,hQ,h⟩ := Ideal.exists_minimalPrimes_le hb
  have hs : ¬Stable (horizontal q) Q := fun he => hi ⟨Q,hQ,h,he⟩
  unfold Stable at hs
  push Not at hs
  obtain ⟨i,f,hf,hi⟩ := hs
  have hd := specialize hp hQ.1.1 h hf hi
  obtain ⟨K,hK,_,p,ξ,η,L,hL,_,π,rfl,hx,hz,hv⟩ :=
    pierce commute hQ.1.1 hd (proper (by omega) hq hu ht hQ)
  let w := position π p ξ η
  let z := moved π ξ η
  have hf : Freedom w z :=
    freedom (by by_contra hh; exact ht (Conditions.tests (many hh _))) hx
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt w (Adapter.rank hf.no_tests hu)
  have he (F) (hF : Test (horizontal q) U H Sym2.mk F) :
      MvPolynomial.eval₂Hom w z F = 0 := hv _ (hF.vanishes system commute hQ)
  have ha : Bounded (RingHom.ker w) := by
    by_contra hh; exact hf.no_tests (Conditions.tests (many hh _))
  have hs : Slow w z := by
    intro c d a b l k hc hd ha' hb' hn hn' h0 h1 hk i j h
    exact stationary_minor he (fun _ _ => Sym2.eq_swap) (ha.probe l)
      hc hd ha' hb' hn hn' h0 h1 hk h
  obtain ⟨b,c,t,hbc⟩ := A.pairs hq hz hs he
  exact ⟨L,hL,inferInstance,w,z,ν,hν,A,b,c,t,hf,hz,hbc,
    hbc.either.resolve_right (fun hh => hbc.fixed_simple hz hh (hf.fixed A)
      (hq.trans_le A.count)),Q,hQ,fun F hF => hv F hF⟩

theorem Defect.size (hd : Defect n q) : 2*(q+2) ≤ 2*slots n + n := by
  obtain ⟨K,hK,_,p,ξ,ν,hν,A,b,c,t,h,hξ,hbc,hc,_⟩ := hd
  have := A.count
  have := hbc.fixed_double hξ hc (h.fixed A)
  omega

theorem range42 (hn : 0 < n) (hq : slots n < q)
    (h2 : n + 2 * slots n < 2 * (q+2)) : Case42 n q := by
  by_cases hs : n ≤ 3
  · exact Conormal.range42 hn hq (.inl hs)
  have hu : 2*n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  apply of_tests (by omega)
  apply finite_of
  intro P hp hI
  by_contra ht
  have hb : Bounded P := by by_contra hh; exact ht (Conditions.tests (many hh _))
  have hd := displaced (by omega) hq hu hp hI ht
    (Graded.no_persistence (by omega) hq h2.le hp hb)
  have := hd.size
  omega

theorem four_eleven : Case42 4 11 := range42 (by decide) (by decide) (by decide)

theorem five_sixteen : Case42 5 16 := range42 (by decide) (by decide) (by decide)

theorem reduced42 : Conjecture42 ↔
    ∀ n q, 6 ≤ n → slots n < q → 2*(q+2) ≤ 2*slots n+n → Case42 n q := by
  refine ⟨fun h n q hn hq _ => h n q (by omega) hq,fun h => ?_⟩
  intro n q hn hq
  by_cases h2 : n + 2*slots n < 2*(q+2)
  · exact range42 hn hq h2
  exact h n q (by omega) hq (by omega)

end Gromov.Curved.Conormal.Slice
end
