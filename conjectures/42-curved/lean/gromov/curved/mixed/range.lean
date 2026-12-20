module

public import gromov.curved.mixed.exclusion
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! The range n ≤ 2(q − s + 2) + 2, including eight-dimensional sources in dimension thirty-seven. Extend the displaced evaluation before applying the variation theorem. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Gromov.Jets Ambient Slice
variable {n q : ℕ} {P : Ideal (Pol n q)}

theorem displace_closed (hn : 8 ≤ n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (hb : I n q ≤ P) (ht : ¬Ambient.Tests P) (hi : ¬Invariant P) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (w : Pol n q →+* K) (z : Fin n → K)
      (ν : Type) (_ : Fintype ν) (A : Adapter w ν) (b c : Adapter.Sym n K) (t : SymSlot n),
    Freedom w z ∧ z ≠ 0 ∧ Adapter.Pairing A.mat z b c t ∧
    Adapter.contract z c = 0 ∧
    ∃ Q ∈ (I n q).minimalPrimes, cone (horizontal q) Q ≤ RingHom.ker (MvPolynomial.eval₂Hom w z) := by
  obtain ⟨Q,hQ,h⟩ := Ideal.exists_minimalPrimes_le hb
  have hs : ¬Stable (horizontal q) Q := fun he => hi ⟨Q,hQ,h,he⟩
  unfold Stable at hs
  push Not at hs
  obtain ⟨i,f,hf,hi⟩ := hs
  have hd := Conormal.specialize hp hQ.1.1 h hf hi
  obtain ⟨K,hK,_,p,ξ,η,L,hL,_,π,rfl,hx,hz,hv⟩ :=
    pierce commute hQ.1.1 hd (Slice.proper (by omega) hq hu ht hQ)
  let a := algebraMap L (AlgebraicClosure L)
  let ρ := a.comp π
  let w := position ρ p ξ η
  let z := moved ρ ξ η
  have hx' : ∃ i, ρ (MvPowerSeries.X (some i)) ≠ 0 := by
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,(map_ne_zero_iff a a.injective).mpr hi⟩
  have hz' : z ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact fun ht => (map_ne_zero_iff a a.injective).mpr hi (congrFun ht i)
  have hl : cone (horizontal q) Q ≤ RingHom.ker (MvPolynomial.eval₂Hom w z) := by
    intro F hF
    have hu := congrArg a (hv F hF)
    rw [MvPolynomial.map_eval₂Hom,map_zero] at hu
    exact hu
  have hf : Freedom w z :=
    freedom (by by_contra hh; exact ht (Conditions.tests (many hh _))) hx'
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt w (Adapter.rank hf.no_tests hu)
  have he (F) (hF : Test (horizontal q) U Ambient.H Sym2.mk F) :
      MvPolynomial.eval₂Hom w z F = 0 := hl (hF.vanishes system commute hQ)
  have ha : Bounded (RingHom.ker w) := by
    by_contra hh; exact hf.no_tests (Conditions.tests (many hh _))
  have hs : Slow w z := by
    intro c d a b l k hc hd ha' hb' hn hn' h0 h1 hk i j h
    exact stationary_minor he (fun _ _ => Sym2.eq_swap) (ha.probe l)
      hc hd ha' hb' hn hn' h0 h1 hk h
  obtain ⟨b,c,t,hbc⟩ := A.pairs hq hz' hs he
  have hc := hbc.either.resolve_right (fun hh => hbc.fixed_simple hz' hh (hf.fixed A)
    (hq.trans_le A.count))
  exact ⟨AlgebraicClosure L,inferInstance,inferInstance,inferInstance,w,z,ν,hν,A,b,c,t,hf,hz',
    hbc,hc,Q,hQ,hl⟩

theorem no_displacement (hn : 8 ≤ n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2) + 2) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (hb : I n q ≤ P) (ht : ¬Ambient.Tests P) (hi : ¬Invariant P) :
    False := by
  obtain ⟨K,hK,_,_,w,z,ν,hν,A,b,c,t,hf,hz',hbc,hc,Q,hQ,hl⟩ :=
    displace_closed hn hq hu hp hb ht hi
  have hg := gap hq h2 hbc hc hz' (hf.fixed A)
  obtain ⟨d,⟨B⟩⟩ := hg.board hn
  apply exclude B hn (by omega) hg hf (Slice.prime _ hQ.1.1) hl
  · exact fun _ hF _ hG => Vanishes.bracket hF hG hQ.1.1 commute
  intro s
  rw [A.sub]
  exact minor_vanishes system hQ _ _ (A.normal_c s)

theorem range42 (hn : 0 < n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2) + 2) : Case42 n q := by
  by_cases hs : n ≤ 7
  · exact Pencil.range42 hn hq (by omega)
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
  exact no_displacement (by omega) hq h2 hu hp hI ht (fun h =>
    SymbolPair.no_persistent (by omega) hq h2 (Coisotropic.persistent hn hq hu hp hb h))

theorem eight_thirty_seven : Case42 8 37 := range42 (by decide) (by decide) (by decide)
theorem ten_fifty_seven : Case42 10 57 := range42 (by decide) (by decide) (by decide)

theorem through_eight (hn : 0 < n) (hu : n ≤ 8) (hq : slots n < q) :
    Case42 n q := range42 hn hq (by omega)

theorem reduced42 : Conjecture42 ↔
    ∀ n q, 9 ≤ n → slots n < q → 2*(q+2)+2 < 2*slots n+n → Case42 n q := by
  refine ⟨fun h n q hn hq _ => h n q (by omega) hq,fun h => ?_⟩
  intro n q hn hq
  by_cases h2 : n + 2*slots n ≤ 2*(q+2)+2
  · exact range42 hn hq h2
  exact h n q (by omega) hq (by omega)

end Gromov.Curved.Conormal.Mixed
end
