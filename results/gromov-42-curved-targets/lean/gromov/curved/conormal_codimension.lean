module

public import gromov.curved.conormal_affordable
public import gromov.curved.surface_compact

@[expose] public section

/-! At q ≥ n+s−1, every bad prime supplies n+1 regular equations in positive map derivatives. Compactness selects finitely many universal data. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

variable {P : Ideal (Pol n q)}

theorem stationary_tests (hn : 2 ≤ n) (hq : n + slots n ≤ q+1)
    (hs : Stationary P) : Tests P := by
  obtain ⟨K,hK,p,ξ,rfl,hξ,_,hslow,ht⟩ := hs
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  have hd : n + 1 ≤ slots n := by
    have := Nat.mul_le_mul_right (n+1) hn
    unfold slots
    omega
  by_contra hb
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt p (Adapter.rank hb (by omega))
  exact A.over_budget hq (by omega) hξ hslow ht (A.affordable hb)

theorem codimension (hn : 2 ≤ n) (hq : n + slots n ≤ q+1)
    (hp : P.IsPrime) (h : I n q ≤ P) : Tests P :=
  (stationary_or_conditions hn hq hp h).elim Conditions.tests (stationary_tests hn hq)

structure Piece (n q : ℕ) where
  f : Fin (n+1) → Pol n q
  t : Fin (n+1) → Index n q
  pos : ∀ i, (t i).2 ≠ 0

def Piece.holds (z : Piece n q) (P : Ideal (Pol n q)) :=
  (∀ i, z.f i ∈ P ∧ diff (z.t i) (z.f i) ∉ P) ∧
  ∀ i j, i < j → diff (z.t j) (z.f i) ∈ P

open Filter

lemma transfer {α : Type} (p : α → Ideal (Pol n q)) (u : Ultrafilter α)
    (z : Piece n q) (h : z.holds (Surface.lim p u)) :
    ∀ᶠ i in (u : Filter α), z.holds (p i) := by
  have ha (j) : ∀ᶠ i in (u : Filter α), z.f j ∈ p i ∧ diff (z.t j) (z.f j) ∉ p i :=
    Eventually.and (h.1 j).1 (Surface.out_lim p u (h.1 j).2)
  have hc (j k) : ∀ᶠ i in (u : Filter α), j < k → diff (z.t k) (z.f j) ∈ p i := by
    by_cases hj : j < k
    · exact (show ∀ᶠ i in (u : Filter α), diff (z.t k) (z.f j) ∈ p i from h.2 j k hj).mono
        (fun _ hi _ => hi)
    exact Eventually.of_forall fun _ h => (hj h).elim
  exact (eventually_all.mpr ha).and (eventually_all.mpr fun j => eventually_all.mpr (hc j))

def FiniteTests (n q : ℕ) :=
  ∃ (B : Finset ↥(I n q)) (G : Finset (Piece n q)), ∀ P : Ideal (Pol n q), P.IsPrime →
    (∀ b ∈ B, b.val ∈ P) → ∃ z ∈ G, z.holds P

theorem finite_of (hh : ∀ P : Ideal (Pol n q), P.IsPrime → I n q ≤ P → Tests P) :
    FiniteTests n q := by
  classical
  unfold FiniteTests
  by_contra! h
  let α := Finset ↥(I n q) × Finset (Piece n q)
  choose p hp ha ht using fun a : α => h a.1 a.2
  let u := Ultrafilter.of (atTop : Filter α)
  have he (a : α) : ∀ᶠ i in (u : Filter α), a ≤ i :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  have hz : I n q ≤ Surface.lim p u := by
    intro b hb
    let x : ↥(I n q) := ⟨b,hb⟩
    exact (he ({x},∅)).mono fun i hi => ha i x (hi.1 (Finset.mem_singleton_self _))
  obtain ⟨f,t,hf,hs⟩ := hh _ (Surface.prime_lim p u hp) hz
  let z : Piece n q := ⟨f,t,fun i => (hf i).1⟩
  have hL : z.holds (Surface.lim p u) := ⟨fun i => ⟨(hf i).2.1,(hf i).2.2.1⟩,hs⟩
  obtain ⟨i,hi,hu⟩ := ((he (∅,{z})).and (transfer p u z hL)).exists
  exact ht i z (hi.2 (Finset.mem_singleton_self _)) hu

theorem finite (hn : 2 ≤ n) (hq : n + slots n ≤ q+1) : FiniteTests n q :=
  finite_of fun _ hp h => codimension hn hq hp h

theorem finite_three_eight : FiniteTests 3 8 :=
  finite (by decide) (by decide)

end Ambient

end Gromov.Curved.Conormal
end
