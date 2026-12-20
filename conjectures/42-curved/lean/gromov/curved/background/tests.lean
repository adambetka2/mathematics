module

public import gromov.curved.background.relative

@[expose] public section

/-! Field variations fixing finitely many observables must detect every high-order loss on a generic component. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}

open Degeneration

/-- At each field point some finite set suffices to determine the variations of all connection jets.
The finite set may depend on the homomorphism. -/
def FiniteRates (J : Ideal (Pol n q)) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (w : Pol n q →+* L), J ≤ RingHom.ker w →
    ∃ E : Finset (Address n q), ∀ δ : Derivation ℚ L L, Holds (E : Set _) w δ →
      ∀ j, δ (w (X (.inr j))) = 0

theorem inherited (hr : FiniteRates J) (hp : P.IsPrime) (hb : Bounded P)
    (hj : J ≤ Q) (hQ : Q.IsPrime) (hl : Q ≤ P) : Bounded Q := by
  obtain ⟨L,hL,w,rfl,_⟩ := fraction_at Q hQ
  have : CharZero L := (RingHom.charZero_iff
    (w.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨E,hE⟩ := hr L w hj
  obtain ⟨S,hS⟩ := maximal E hp
  by_contra hu
  obtain ⟨δ,hδ,j,_,hj⟩ := free_target E S hS.1.2.2 hS.1.1 hp hb hl hu
  exact hj (hE δ (fun f hf => hδ f fun a ha => .inl (hf a ha)) j)

theorem tests (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hd : Stable (horizontal q) J) (hr : FiniteRates J)
    (hp : P.IsPrime) (hi : ideal J ≤ P) : Ambient.Tests P := by
  by_contra ht
  have hb : Bounded P := by by_contra hh; exact ht (Conditions.tests (many hh _))
  obtain ⟨Q,hQ,hl⟩ := Ideal.exists_minimalPrimes_le hi
  exact unbounded hn hq hu hd hp ht hQ hl
    (inherited hr hp hb ((base_le J).trans hQ.1.2) hQ.1.1 hl)

open Filter

def FiniteTests (J : Ideal (Pol n q)) :=
  ∃ (B : Finset ↥(ideal J)) (G : Finset (Piece n q)), ∀ P : Ideal (Pol n q), P.IsPrime →
    (∀ b ∈ B, b.val ∈ P) → ∃ z ∈ G, z.holds P

theorem finite_of (hh : ∀ P : Ideal (Pol n q), P.IsPrime → ideal J ≤ P → Tests P) :
    FiniteTests J := by
  classical
  unfold FiniteTests
  by_contra! h
  let α := Finset ↥(ideal J) × Finset (Piece n q)
  choose p hp ha ht using fun a : α => h a.1 a.2
  let u := Ultrafilter.of (atTop : Filter α)
  have he (a : α) : ∀ᶠ i in (u : Filter α), a ≤ i :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  have hz : ideal J ≤ Surface.lim p u := by
    intro b hb
    let x : ↥(ideal J) := ⟨b,hb⟩
    exact (he ({x},∅)).mono fun i hi => ha i x (hi.1 (Finset.mem_singleton_self _))
  obtain ⟨f,t,hf,hs⟩ := hh _ (Surface.prime_lim p u hp) hz
  let z : Piece n q := ⟨f,t,fun i => (hf i).1⟩
  have hL : z.holds (Surface.lim p u) := ⟨fun i => ⟨(hf i).2.1,(hf i).2.2.1⟩,hs⟩
  obtain ⟨i,hi,hu⟩ := ((he (∅,{z})).and (transfer p u z hL)).exists
  exact ht i z (hi.2 (Finset.mem_singleton_self _)) hu

theorem finite (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hd : Stable (horizontal q) J) (hr : FiniteRates J) : FiniteTests J :=
  finite_of fun _ hp hi => tests hn hq hu hd hr hp hi

end Gromov.Curved.Conormal.Background
end
