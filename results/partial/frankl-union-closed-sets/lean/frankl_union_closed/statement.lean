module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Frankl's Union-Closed Sets Conjecture — Problem Statement and Basic Infrastructure

This module defines the core objects for **ProofAtlas Open Problem #301**
(`problem.frankl-union-closed-sets-conjecture`, Frankl 1979):

- `UnionClosed F`: a finite family `F : Finset (Finset α)` closed under pairwise unions.
- `NontrivialUnionClosed F`: a union-closed family containing at least one nonempty set
  (equivalently `F.Nonempty` and `F ≠ {∅}`).
- `countElem F a`: number of sets `S ∈ F` containing `a`.
- `freq F a`: relative frequency `countElem F a / F.card` of `a` in `F`.
- `HasAbundantElement F p`: existence of an element `a : α` occurring in at least a `p`-fraction
  of the sets of `F`.
- `FranklConjecture`: every nontrivial finite union-closed family has an abundant element at
  threshold `p = 1 / 2`.

We also establish basic counting identities (including double counting
`∑ a ∈ F.biUnion id, countElem F a = ∑ S ∈ F, S.card`, closure under taking the full universe
union `F.biUnion id ∈ F`, and the trivial `|F| = 1` base case).
-/

@[expose] public section
set_option autoImplicit false

namespace FranklUnionClosed

open Finset

section Definitions

variable {α : Type*} [DecidableEq α]

/-- A finite family of finite sets is *union-closed* if the union of any two members
belongs to the family. -/
def UnionClosed (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- A finite family of finite sets is *nontrivial union-closed* if it is union-closed
and contains at least one nonempty set. -/
def NontrivialUnionClosed (F : Finset (Finset α)) : Prop :=
  UnionClosed F ∧ ∃ S ∈ F, S.Nonempty

/-- The number of sets in `F` that contain the element `a`. -/
def countElem (F : Finset (Finset α)) (a : α) : ℕ :=
  (F.filter (fun S => a ∈ S)).card

/-- The relative frequency of element `a` in the family `F`. -/
noncomputable def freq (F : Finset (Finset α)) (a : α) : ℝ :=
  ((F.filter (fun S => a ∈ S)).card : ℝ) / (F.card : ℝ)

/-- There exists an element `a : α` occurring in at least a `p`-fraction of sets in `F`. -/
def HasAbundantElement (F : Finset (Finset α)) (p : ℝ) : Prop :=
  ∃ a : α, p * (F.card : ℝ) ≤ ((F.filter (fun S => a ∈ S)).card : ℝ)

end Definitions

/-- **Frankl's Union-Closed Sets Conjecture (1979)** (ProofAtlas #301):
Every nontrivial finite union-closed family of finite sets contains an element belonging
to at least half of the sets in the family. -/
def FranklConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    NontrivialUnionClosed F → HasAbundantElement F (1 / 2)

section BasicLemmas

variable {α : Type*} [DecidableEq α]

lemma freq_eq_countElem_div (F : Finset (Finset α)) (a : α) :
    freq F a = (countElem F a : ℝ) / (F.card : ℝ) := rfl

lemma hasAbundantElement_iff_countElem {F : Finset (Finset α)} {p : ℝ} :
    HasAbundantElement F p ↔ ∃ a : α, p * (F.card : ℝ) ≤ (countElem F a : ℝ) :=
  Iff.rfl

lemma NontrivialUnionClosed.unionClosed {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) : UnionClosed F :=
  hF.1

lemma NontrivialUnionClosed.nonempty {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) : F.Nonempty := by
  rcases hF.2 with ⟨S, hSF, _⟩
  exact ⟨S, hSF⟩

lemma NontrivialUnionClosed.card_pos {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) : 0 < F.card :=
  Finset.card_pos.mpr hF.nonempty

lemma NontrivialUnionClosed.univ_nonempty {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) : (F.biUnion id).Nonempty := by
  rcases hF.2 with ⟨S, hSF, ⟨a, haS⟩⟩
  exact ⟨a, Finset.mem_biUnion.mpr ⟨S, hSF, haS⟩⟩

/-- `NontrivialUnionClosed F` is equivalent to `UnionClosed F ∧ F.Nonempty ∧ F ≠ {∅}`. -/
theorem nontrivialUnionClosed_iff_ne_singleton_empty (F : Finset (Finset α)) :
    NontrivialUnionClosed F ↔ UnionClosed F ∧ F.Nonempty ∧ F ≠ {∅} := by
  constructor
  · rintro ⟨huc, S, hSF, hSne⟩
    refine ⟨huc, ⟨S, hSF⟩, ?_⟩
    intro hEq
    rw [hEq, Finset.mem_singleton] at hSF
    exact hSne.ne_empty hSF
  · rintro ⟨huc, hne, hne_empty⟩
    refine ⟨huc, ?_⟩
    by_contra hno
    push Not at hno
    apply hne_empty
    apply Finset.ext
    intro S
    rw [Finset.mem_singleton]
    constructor
    · intro hSF
      exact hno S hSF
    · rintro rfl
      rcases hne with ⟨T, hTF⟩
      have hT : T = ∅ := hno T hTF
      rwa [← hT]

lemma hasAbundantElement_iff_freq {F : Finset (Finset α)} (hF : F.Nonempty) {p : ℝ} :
    HasAbundantElement F p ↔ ∃ a : α, p ≤ freq F a := by
  have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  simp only [HasAbundantElement, freq, le_div_iff₀ hpos]

lemma hasAbundantElement_mono {F : Finset (Finset α)} {p q : ℝ}
    (hpq : p ≤ q) (hq : HasAbundantElement F q) : HasAbundantElement F p := by
  rcases hq with ⟨a, ha⟩
  refine ⟨a, le_trans ?_ ha⟩
  exact mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg F.card)

lemma countElem_le_card (F : Finset (Finset α)) (a : α) : countElem F a ≤ F.card :=
  Finset.card_filter_le F (fun S => a ∈ S)

lemma freq_nonneg (F : Finset (Finset α)) (a : α) : 0 ≤ freq F a := by
  unfold freq
  positivity

lemma freq_le_one (F : Finset (Finset α)) (a : α) : freq F a ≤ 1 := by
  unfold freq
  by_cases h : F.card = 0
  · simp [h]
  · have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [div_le_one hpos]
    exact_mod_cast countElem_le_card F a

lemma countElem_eq_zero_of_not_mem_biUnion {F : Finset (Finset α)} {a : α}
    (ha : a ∉ F.biUnion id) : countElem F a = 0 := by
  unfold countElem
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hSF haS
  exact ha (Finset.mem_biUnion.mpr ⟨S, hSF, haS⟩)

lemma freq_eq_zero_of_not_mem_biUnion {F : Finset (Finset α)} {a : α}
    (ha : a ∉ F.biUnion id) : freq F a = 0 := by
  rw [freq_eq_countElem_div, countElem_eq_zero_of_not_mem_biUnion ha, Nat.cast_zero, zero_div]

/-- Double counting: summing element multiplicities over the universe `F.biUnion id`
equals summing the cardinalities of all sets in `F`. -/
theorem sum_countElem_eq_sum_card (F : Finset (Finset α)) :
    ∑ a ∈ F.biUnion id, countElem F a = ∑ S ∈ F, S.card := by
  have h1 : ∀ a ∈ F.biUnion id, countElem F a = ∑ S ∈ F, if a ∈ S then 1 else 0 := by
    intro a _
    rw [countElem, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hSF
  have hsub : S ⊆ F.biUnion id := fun a haS => Finset.mem_biUnion.mpr ⟨S, hSF, haS⟩
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext a
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩

/-- Every nonempty union-closed family contains its full universe union `F.biUnion id`. -/
theorem biUnion_mem_of_unionClosed {F : Finset (Finset α)}
    (huc : UnionClosed F) (hne : F.Nonempty) : F.biUnion id ∈ F := by
  have aux : ∀ G : Finset (Finset α), G.Nonempty → G ⊆ F → G.biUnion id ∈ F := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro hne'; exact (Finset.not_nonempty_empty hne').elim
    | @insert S T hST ih =>
      intro _ hsub
      have hSF : S ∈ F := hsub (Finset.mem_insert_self S T)
      rw [Finset.biUnion_insert, id_eq]
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · simpa using hSF
      · have hTF : T.biUnion id ∈ F :=
          ih hTne (fun X hXT => hsub (Finset.mem_insert_of_mem hXT))
        exact huc S hSF (T.biUnion id) hTF
  exact aux F hne (Finset.Subset.refl F)

/-- Base case `|F| = 1`: a singleton nontrivial union-closed family has an element of
frequency `1`. -/
theorem hasAbundantElement_one_of_card_eq_one {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) (hcard : F.card = 1) :
    HasAbundantElement F 1 := by
  rcases hF.2 with ⟨S, hSF, ⟨a, haS⟩⟩
  refine ⟨a, ?_⟩
  have hEq : F = {S} := (Finset.card_eq_one.mp hcard).elim fun T hT => by
    have hST : S = T := Finset.mem_singleton.mp (hT ▸ hSF)
    exact hST ▸ hT
  rw [hEq, Finset.filter_singleton]
  simp [haS]

end BasicLemmas

end FranklUnionClosed
