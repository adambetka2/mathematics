module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Gromov.Quantum.Prolongation

open LinearMap Module

variable {K V Y ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y]

variable (A : V →ₗ[K] Y) (T : ι → V →ₗ[K] V)

def evolve : List ι → V →ₗ[K] V
  | [] => LinearMap.id
  | i :: w => (evolve w).comp (T i)

def readout (k : ℕ) : V →ₗ[K] ({w : List ι // w.length ≤ k} → Y) :=
  LinearMap.pi fun w => A.comp (evolve T w.val)

def allReadout : V →ₗ[K] (List ι → Y) :=
  LinearMap.pi fun w => A.comp (evolve T w)

theorem mem_readout {k : ℕ} {x : V} :
    x ∈ (readout A T k).ker ↔ ∀ w : List ι, w.length ≤ k → A (evolve T w x) = 0 := by
  rw [mem_ker]
  exact ⟨fun h w hw => congrFun h ⟨w, hw⟩, fun h => funext fun w => h w.val w.property⟩

theorem mem_allReadout {x : V} :
    x ∈ (allReadout A T).ker ↔ ∀ w : List ι, A (evolve T w x) = 0 := by
  rw [mem_ker]
  exact ⟨fun h w => congrFun h w, fun h => funext h⟩

theorem ker_zero : (readout A T 0).ker = A.ker := by
  ext x
  rw [mem_readout, mem_ker]
  constructor
  · intro h
    simpa [evolve] using h [] le_rfl
  · intro h w hw
    have e : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    simpa [e, evolve] using h

theorem descent {m n : ℕ} (hmn : m ≤ n) :
    (readout A T n).ker ≤ (readout A T m).ker := by
  intro x hx
  rw [mem_readout] at hx ⊢
  exact fun w hw => hx w (hw.trans hmn)

theorem all_le (k : ℕ) : (allReadout A T).ker ≤ (readout A T k).ker := by
  intro x hx
  rw [mem_allReadout] at hx
  rw [mem_readout]
  exact fun w _ => hx w

theorem next {k : ℕ} {x : V} :
    x ∈ (readout A T (k + 1)).ker ↔
      x ∈ A.ker ∧ ∀ i, T i x ∈ (readout A T k).ker := by
  constructor
  · intro hx
    rw [mem_readout] at hx
    refine ⟨mem_ker.mpr (by simpa [evolve] using hx [] (Nat.zero_le _)), ?_⟩
    intro i
    rw [mem_readout]
    intro w hw
    simpa [evolve] using hx (i :: w) (Nat.succ_le_succ hw)
  · rintro ⟨hx, h⟩
    rw [mem_readout]
    rintro (_ | ⟨i, w⟩) hw
    · simpa [evolve] using mem_ker.mp hx
    · simpa [evolve] using (mem_readout A T).mp (h i) w (Nat.le_of_succ_le_succ hw)

theorem invariant_criterion (W : Submodule K V) (hW : W ≤ A.ker)
    (hi : ∀ i, ∀ x ∈ W, T i x ∈ W) : W ≤ (allReadout A T).ker := by
  intro x hx
  rw [mem_allReadout]
  intro w
  induction w generalizing x with
  | nil => simpa [evolve] using mem_ker.mp (hW hx)
  | cons i w ih => simpa [evolve] using ih (hi i x hx)

theorem all_invariant (i : ι) {x : V} (hx : x ∈ (allReadout A T).ker) :
    T i x ∈ (allReadout A T).ker := by
  rw [mem_allReadout] at hx ⊢
  intro w
  simpa [evolve] using hx (i :: w)

theorem plateau {k : ℕ} (h : (readout A T (k + 1)).ker = (readout A T k).ker) :
    (readout A T k).ker = (allReadout A T).ker := by
  refine le_antisymm (invariant_criterion A T _ ?_ ?_) (all_le A T k)
  · rw [← ker_zero A T]
    exact descent A T (Nat.zero_le k)
  · intro i x hx
    rw [← h] at hx
    exact ((next A T).mp hx).2 i

variable [FiniteDimensional K V]

theorem plateau_of_dimension {k : ℕ}
    (h : finrank K (readout A T k).ker = finrank K (readout A T (k + 1)).ker) :
    (readout A T k).ker = (allReadout A T).ker :=
  plateau A T (Submodule.eq_of_le_of_finrank_le (descent A T (Nat.le_succ k)) h.le)

theorem exists_plateau :
    ∃ k ≤ finrank K A.ker, (readout A T (k + 1)).ker = (readout A T k).ker := by
  by_contra hn
  have bound (k : ℕ) (hk : k ≤ finrank K A.ker + 1) :
      finrank K (readout A T k).ker + k ≤ finrank K A.ker := by
    induction k with
    | zero => rw [ker_zero A T, Nat.add_zero]
    | succ k ih =>
      have lt : (readout A T (k + 1)).ker < (readout A T k).ker :=
        lt_of_le_of_ne (descent A T (Nat.le_succ k)) (fun e => hn ⟨k, by omega, e⟩)
      have := Submodule.finrank_lt_finrank_of_lt lt
      specialize ih (by omega)
      omega
  have := bound (finrank K A.ker + 1) le_rfl
  omega

theorem finite_stopping :
    (readout A T (finrank K A.ker)).ker = (allReadout A T).ker := by
  obtain ⟨k, hk, h⟩ := exists_plateau A T
  exact le_antisymm ((descent A T hk).trans (plateau A T h).le) (all_le A T _)

theorem finite_test (x : V) :
    (∀ w : List ι, w.length ≤ finrank K A.ker → A (evolve T w x) = 0) ↔
      ∀ w : List ι, A (evolve T w x) = 0 := by
  rw [← mem_readout, finite_stopping, mem_allReadout]

theorem select_tests {J : Type*} (f : J → V →ₗ[K] Y) (W : Submodule K V) :
    ∃ D : Finset J, D.card ≤ finrank K W ∧
      ∀ x ∈ W, (∀ j ∈ D, f j x = 0) → ∀ j, f j x = 0 := by
  classical
  suffices ∀ n : ℕ, ∀ U : Submodule K V, finrank K U ≤ n →
      ∃ D : Finset J, D.card ≤ n ∧
        ∀ x ∈ U, (∀ j ∈ D, f j x = 0) → ∀ j, f j x = 0 from this _ W le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hu
    by_cases h : ∀ x ∈ U, ∀ j, f j x = 0
    · exact ⟨∅, Nat.zero_le _, fun x hx _ => h x hx⟩
    push Not at h
    obtain ⟨x, hx, j, hj⟩ := h
    have lt : U ⊓ (f j).ker < U :=
      lt_of_le_not_ge inf_le_left (fun hm => hj (mem_ker.mp (hm hx).2))
    have ld := (Submodule.finrank_lt_finrank_of_lt lt).trans_le hu
    obtain ⟨D, hd, he⟩ := ih _ ld _ le_rfl
    refine ⟨insert j D, (Finset.card_insert_le j D).trans (by omega), ?_⟩
    intro y hy hz
    exact he y ⟨hy, mem_ker.mpr (hz j (Finset.mem_insert_self _ _))⟩
      (fun i hi => hz i (Finset.mem_insert_of_mem hi))

def sampled {k : ℕ} (D : Finset {w : List ι // w.length ≤ k}) :
    V →ₗ[K] (Y × (↥D → Y)) :=
  A.prod (LinearMap.pi fun w => A.comp (evolve T w.val.val))

theorem finite_selection :
    ∃ D : Finset {w : List ι // w.length ≤ finrank K A.ker},
      D.card ≤ finrank K A.ker ∧ (sampled A T D).ker = (allReadout A T).ker := by
  obtain ⟨D, hd, he⟩ := select_tests
    (fun w : {w : List ι // w.length ≤ finrank K A.ker} => A.comp (evolve T w.val)) A.ker
  refine ⟨D, hd, le_antisymm ?_ ?_⟩
  · intro x hx
    rw [← finite_stopping A T, mem_ker]
    rw [mem_ker] at hx
    have h₀ : A x = 0 := congrArg Prod.fst hx
    have hD : ∀ w ∈ D, A (evolve T w.val x) = 0 :=
      fun w hw => congrFun (congrArg Prod.snd hx) ⟨w, hw⟩
    exact funext (he x (mem_ker.mpr h₀) hD)
  · intro x hx
    rw [mem_allReadout] at hx
    rw [mem_ker]
    exact Prod.ext (by simpa [evolve] using! hx []) (funext fun w => hx w.val.val)

namespace Shift

variable (K : Type*) [Field K] (d : ℕ)

def first : (Fin (d + 1) → K) →ₗ[K] K := LinearMap.proj 0

def advance (_ : Unit) : (Fin (d + 1) → K) →ₗ[K] (Fin (d + 1) → K) :=
  LinearMap.pi fun i => LinearMap.proj ⟨min (i.val + 1) d, by omega⟩

theorem nullity : finrank K (first K d).ker = d := by
  have hr : (first K d).range = ⊤ := range_eq_top.mpr (fun x => ⟨fun _ => x, rfl⟩)
  have he := (first K d).finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_self, finrank_pi, Fintype.card_fin] at he
  omega

theorem observes (w : List Unit) (x : Fin (d + 1) → K) :
    first K d (evolve (advance K d) w x) = x ⟨min w.length d, by omega⟩ := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [evolve, comp_apply, ih]
    change x ⟨min (min w.length d + 1) d, _⟩ = _
    apply congrArg x
    ext
    simp only [List.length_cons]
    omega

theorem complete : (allReadout (first K d) (advance K d)).ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [mem_allReadout] at hx
  change x = 0
  funext i
  have he := hx (List.replicate i.val ())
  rw [observes] at he
  convert he using 2
  ext
  simp [min_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem depth_sharp {k : ℕ} (hk : k < d) :
    (readout (first K d) (advance K d) k).ker ≠
      (allReadout (first K d) (advance K d)).ker := by
  rw [complete]
  let x : Fin (d + 1) → K := fun i => if i.val = d then 1 else 0
  have hx : x ∈ (readout (first K d) (advance K d) k).ker := by
    rw [mem_readout]
    intro w hw
    rw [observes]
    simp [x, min_eq_left (hw.trans hk.le), (hw.trans_lt hk).ne]
  intro h
  rw [h] at hx
  have hz : x = 0 := hx
  have := congrFun hz (Fin.last d)
  simp [x] at this

theorem count_sharp {k : ℕ} (D : Finset {w : List Unit // w.length ≤ k})
    (h : (sampled (first K d) (advance K d) D).ker =
      (allReadout (first K d) (advance K d)).ker) : d ≤ D.card := by
  rw [complete, ker_eq_bot] at h
  have he := LinearMap.finrank_le_finrank_of_injective h
  rw [finrank_prod, finrank_self, finrank_pi, finrank_pi, Fintype.card_fin,
    Fintype.card_coe] at he
  omega

end Shift

end Gromov.Quantum.Prolongation
