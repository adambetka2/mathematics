module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A discrete multiplicative weight with no ties. Prime factorization gives
a monomial order whose initial intervals are finite. Its inverse powers
give a cofinal family of polydiscs. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

variable {n : ℕ}

abbrev Multi (n : ℕ) := Fin n →₀ ℕ
abbrev Series (n : ℕ) := MvPowerSeries (Fin n) ℝ

def primes := Set.Infinite.natEmbedding _ Nat.infinite_setOfPred_prime

def base (i : Fin n) : ℕ := (primes i).val

lemma prime (i : Fin n) : Nat.Prime (base i) := (primes i).property

lemma base_inj : Function.Injective (base (n := n)) :=
  fun _ _ h => Fin.ext (primes.injective (Subtype.ext h))

def weight (a : Multi n) : ℕ := ∏ i, base i ^ a i

lemma weight_add (a b : Multi n) : weight (a+b) = weight a * weight b := by
  simp [weight,pow_add,Finset.prod_mul_distrib]

lemma weight_pos (a : Multi n) : 0 < weight a :=
  Finset.prod_pos fun i _ => pow_pos (prime i).pos _

lemma weight_ge (a : Multi n) (i : Fin n) : a i + 1 ≤ weight a := by
  have hh : 2 ^ a i ≤ base i ^ a i := Nat.pow_le_pow_left (prime i).two_le _
  exact (Nat.lt_two_pow_self.trans_le hh).trans_le
    (Finset.single_le_prod (f := fun j => base j ^ a j)
      (fun j _ => Nat.one_le_of_lt (pow_pos (prime j).pos _)) (Finset.mem_univ _))

lemma weight_zero : weight (0 : Multi n) = 1 := by simp [weight]

lemma weight_single (i : Fin n) : weight (Finsupp.single i 1) = base i := by
  simp [weight,Finsupp.single_apply]

lemma recover (a : Multi n) (i : Fin n) : (weight a).factorization (base i) = a i := by
  unfold weight
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero (a j) (prime j).ne_zero),
    sum_apply]
  simp only [fun j => (prime j).factorization_pow,Finsupp.single_apply,base_inj.eq_iff]
  simp

theorem weight_inj : Function.Injective (weight (n := n)) := by
  intro a b h
  ext i
  rw [← recover a,← recover b,h]

/-- Every family of multiindices has a finite subset below all its members. -/
theorem dickson (s : Set (Multi n)) :
    ∃ B : Finset (Multi n), (∀ a ∈ B, a ∈ s) ∧ ∀ a ∈ s, ∃ b ∈ B, b ≤ a := by
  classical
  let e : Multi n ≃o (Fin n → ℕ) := Finsupp.orderIsoFunOnFinite
  let t := e '' s
  let m := {x | Minimal (fun x => x ∈ t) x}
  have ha : IsAntichain (· ≤ ·) m := by
    intro x hx y hy hne h
    exact hne (le_antisymm h (hy.2 hx.1 h))
  have hf := (wellQuasiOrderedLE_iff.mp
    (inferInstance : WellQuasiOrderedLE (Fin n → ℕ))).2 m ha
  refine ⟨hf.toFinset.image e.symm,?_,?_⟩
  · intro a ha'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha'
    have h : x ∈ m := hf.mem_toFinset.mp hx
    obtain ⟨y,hy,rfl⟩ := h.1
    rwa [e.symm_apply_apply]
  · intro a ha'
    obtain ⟨x,hx,hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE t).exists_le_minimal
      (Set.mem_image_of_mem e ha')
    exact ⟨e.symm x,Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hmin),
      by simpa using e.symm.monotone hx⟩

end Gromov.Curved.Convergence
