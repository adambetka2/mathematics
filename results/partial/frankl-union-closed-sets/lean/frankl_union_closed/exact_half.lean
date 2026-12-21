module

public import frankl_union_closed.statement
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-!
# Exact `1/2` Structural Classes and Sharpness for Frankl's Union-Closed Sets Conjecture

This module proves the exact `p = 1 / 2` Frankl Union-Closed Sets Conjecture unconditionally
for a broad suite of classical structural classes, together with sharpness of the constant `1 / 2`:

1. **Singleton family (`frankl_singleton_bound`, `frankl_of_mem_singleton`):**
   If `{a} ∈ F` and `UnionClosed F`, then `F.card ≤ 2 * countElem F a`.
2. **Pair / 2-set family (`frankl_pair_sum_bound`, `frankl_of_mem_pair`):**
   If `{a, b} ∈ F` and `UnionClosed F`, then `F.card ≤ countElem F a + countElem F b`
   (Sarvate–Renaud / Poonen averaging bound), hence either `a` or `b` has frequency `≥ 1 / 2`.
3. **Average-size pigeonhole criterion (`frankl_of_average_size`):**
   If `U.card * F.card ≤ 2 * ∑ S ∈ F, S.card`, then `HasAbundantElement F (1 / 2)`.
4. **Small universe (`frankl_of_card_univ_le_five`, `frankl_of_card_univ_le_four`):**
   Every nontrivial union-closed family on a universe `U = F.biUnion id` of size `|U| ≤ 5`
   (and in particular `|U| ≤ 4`) satisfies the exact `1 / 2` conjecture.
5. **Small family (`frankl_of_card_le_four`):**
   Every nontrivial union-closed family of size `|F| ≤ 4` satisfies the exact `1 / 2` conjecture.
6. **Chains / totally ordered families (`frankl_chain_count_bound`, `frankl_of_chain`):**
   Every totally ordered family is union-closed and has an element in at least `|F| - 1` sets
   (hence frequency `≥ 1 / 2`).
7. **Downward-closed / ideal families (`frankl_of_downward_closed`)** and
   **Upward-closed / filter families (`frankl_of_upward_closed`)**.
8. **Complement-closed families (`frankl_of_closed_under_compl`)**, **Powersets (`frankl_of_powerset`)**,
   and **Sharpness (`frankl_half_is_sharp`)**: for every `p > 1 / 2`, `{∅, {0}}` is a nontrivial
   union-closed family failing `HasAbundantElement F p`.
9. **Empty-set insertion reduction (`nontrivialUnionClosed_insert_empty`,
   `hasAbundantElement_of_insert_empty`)**: inserting `∅` preserves nontrivial union-closure and
   only makes the abundance threshold harder to achieve.
-/

@[expose] public section
set_option autoImplicit false

namespace FranklUnionClosed

open Finset

variable {α : Type*} [DecidableEq α]

/-! ## Helper: Natural-Number Half Bound and Filter Partition -/

private lemma card_filter_add_card_filter_not {β : Type*} [DecidableEq β] (s : Finset β)
    (p : β → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

lemma hasAbundantElement_half_of_two_mul {F : Finset (Finset α)} {a : α}
    (h : F.card ≤ 2 * countElem F a) : HasAbundantElement F (1 / 2) := by
  refine ⟨a, ?_⟩
  have hR : (F.card : ℝ) ≤ 2 * (countElem F a : ℝ) := by exact_mod_cast h
  unfold countElem at hR
  linarith

/-! ## 1. Singleton Family (`{a} ∈ F`) -/

/-- If `F` is union-closed and contains `{a}`, then `a` belongs to at least half of `F`. -/
theorem frankl_singleton_bound {F : Finset (Finset α)} (huc : UnionClosed F) {a : α}
    (ha : ({a} : Finset α) ∈ F) : F.card ≤ 2 * countElem F a := by
  let F0 := F.filter (fun S => a ∉ S)
  let F1 := F.filter (fun S => a ∈ S)
  have hmaps : ∀ S ∈ F0, S ∪ {a} ∈ F1 := by
    intro S hS
    simp only [F0, F1, Finset.mem_filter] at hS ⊢
    exact ⟨huc S hS.1 {a} ha, Finset.mem_union_right S (Finset.mem_singleton_self a)⟩
  have hinj : ∀ S₁ ∈ F0, ∀ S₂ ∈ F0, S₁ ∪ {a} = S₂ ∪ {a} → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ hEq
    simp only [F0, Finset.mem_filter] at hS₁ hS₂
    have h1 : (S₁ ∪ {a}).erase a = S₁ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, hx | rfl⟩
        · exact hx
        · exact (hne rfl).elim
      · intro hx
        exact ⟨fun h => hS₁.2 (h ▸ hx), Or.inl hx⟩
    have h2 : (S₂ ∪ {a}).erase a = S₂ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, hx | rfl⟩
        · exact hx
        · exact (hne rfl).elim
      · intro hx
        exact ⟨fun h => hS₂.2 (h ▸ hx), Or.inl hx⟩
    rw [← h1, ← h2, hEq]
  have hle : F0.card ≤ F1.card := Finset.card_le_card_of_injOn (fun S => S ∪ {a}) hmaps hinj
  have hpart : F1.card + F0.card = F.card :=
    card_filter_add_card_filter_not F (fun S : Finset α => a ∈ S)
  have hF1 : F1.card = countElem F a := rfl
  omega

/-- Exact `1 / 2` Frankl Conjecture for union-closed families containing a singleton `{a}`. -/
theorem frankl_of_mem_singleton {F : Finset (Finset α)} (huc : UnionClosed F) {a : α}
    (ha : ({a} : Finset α) ∈ F) : HasAbundantElement F (1 / 2) :=
  hasAbundantElement_half_of_two_mul (frankl_singleton_bound huc ha)

/-! ## 2. Pair / 2-Set Family (`{a, b} ∈ F`) -/

/-- **Sarvate–Renaud / Poonen Pair Averaging Bound:**
If `F` is union-closed and contains `{a, b}`, then `|F| ≤ count(a) + count(b)`. -/
theorem frankl_pair_sum_bound {F : Finset (Finset α)} (huc : UnionClosed F) {a b : α}
    (hab : ({a, b} : Finset α) ∈ F) :
    F.card ≤ countElem F a + countElem F b := by
  let F00 := F.filter (fun S => a ∉ S ∧ b ∉ S)
  let F10 := F.filter (fun S => a ∈ S ∧ b ∉ S)
  let F01 := F.filter (fun S => a ∉ S ∧ b ∈ S)
  let F11 := F.filter (fun S => a ∈ S ∧ b ∈ S)
  -- Injection S ↦ S ∪ {a, b} from F00 into F11
  have hmaps : ∀ S ∈ F00, S ∪ {a, b} ∈ F11 := by
    intro S hS
    simp only [F00, F11, Finset.mem_filter] at hS ⊢
    refine ⟨huc S hS.1 {a, b} hab, ?_, ?_⟩
    · exact Finset.mem_union_right S (Finset.mem_insert_self a {b})
    · exact Finset.mem_union_right S (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hinj : ∀ S₁ ∈ F00, ∀ S₂ ∈ F00, S₁ ∪ {a, b} = S₂ ∪ {a, b} → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ hEq
    simp only [F00, Finset.mem_filter] at hS₁ hS₂
    have hdisj1 : Disjoint S₁ {a, b} := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hS₁.2.1
      · exact hS₁.2.2
    have hdisj2 : Disjoint S₂ {a, b} := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hS₂.2.1
      · exact hS₂.2.2
    have h1 : (S₁ ∪ {a, b}) \ {a, b} = S₁ := Finset.union_sdiff_cancel_right hdisj1
    have h2 : (S₂ ∪ {a, b}) \ {a, b} = S₂ := Finset.union_sdiff_cancel_right hdisj2
    rw [← h1, ← h2, hEq]
  have h00_le_11 : F00.card ≤ F11.card :=
    Finset.card_le_card_of_injOn (fun S => S ∪ {a, b}) hmaps hinj
  -- Partition identities for F, countElem F a, and countElem F b
  have hFa : countElem F a = F11.card + F10.card := by
    unfold countElem
    have h := card_filter_add_card_filter_not
      (F.filter (fun S => a ∈ S)) (fun S : Finset α => b ∈ S)
    have h11 : (F.filter (fun S => a ∈ S)).filter (fun S => b ∈ S) = F11 := by
      ext S; simp [F11]; tauto
    have h10 : (F.filter (fun S => a ∈ S)).filter (fun S => b ∉ S) = F10 := by
      ext S; simp [F10]; tauto
    rw [h11, h10] at h
    exact h.symm
  have hFb : countElem F b = F11.card + F01.card := by
    unfold countElem
    have h := card_filter_add_card_filter_not
      (F.filter (fun S => b ∈ S)) (fun S : Finset α => a ∈ S)
    have h11 : (F.filter (fun S => b ∈ S)).filter (fun S => a ∈ S) = F11 := by
      ext S; simp [F11]; tauto
    have h01 : (F.filter (fun S => b ∈ S)).filter (fun S => a ∉ S) = F01 := by
      ext S; simp [F01]; tauto
    rw [h11, h01] at h
    exact h.symm
  have hFnot_a : (F.filter (fun S => a ∉ S)).card = F01.card + F00.card := by
    have h := card_filter_add_card_filter_not
      (F.filter (fun S => a ∉ S)) (fun S : Finset α => b ∈ S)
    have h01 : (F.filter (fun S => a ∉ S)).filter (fun S => b ∈ S) = F01 := by
      ext S; simp [F01]; tauto
    have h00 : (F.filter (fun S => a ∉ S)).filter (fun S => b ∉ S) = F00 := by
      ext S; simp [F00]; tauto
    rw [h01, h00] at h
    exact h.symm
  have hFtotal : countElem F a + (F.filter (fun S => a ∉ S)).card = F.card :=
    card_filter_add_card_filter_not F (fun S : Finset α => a ∈ S)
  omega

/-- Exact `1 / 2` Frankl Conjecture for union-closed families containing a 2-element set `{a, b}`. -/
theorem frankl_of_mem_pair {F : Finset (Finset α)} (huc : UnionClosed F) {a b : α}
    (hab : ({a, b} : Finset α) ∈ F) : HasAbundantElement F (1 / 2) := by
  have hsum := frankl_pair_sum_bound huc hab
  by_cases hle : countElem F a ≤ countElem F b
  · exact hasAbundantElement_half_of_two_mul (a := b) (by omega)
  · exact hasAbundantElement_half_of_two_mul (a := a) (by omega)

/-! ## 3. Average-Size Pigeonhole Criterion and Small Universes (`|U| ≤ 5`, `|U| ≤ 4`) -/

/-- Pigeonhole averaging criterion: if `|U| * |F| ≤ 2 * ∑ S ∈ F, |S|` (with `U = F.biUnion id`
nonempty), then some element `a ∈ U` belongs to at least half of `F`. -/
theorem frankl_of_average_size {F : Finset (Finset α)} (hUne : (F.biUnion id).Nonempty)
    (havg : (F.biUnion id).card * F.card ≤ 2 * ∑ S ∈ F, S.card) :
    HasAbundantElement F (1 / 2) := by
  by_contra hno
  have hlt : ∀ a ∈ F.biUnion id, 2 * countElem F a < F.card := by
    intro a _
    by_contra hge
    push Not at hge
    exact hno (hasAbundantElement_half_of_two_mul hge)
  have hsum_lt : ∑ a ∈ F.biUnion id, (2 * countElem F a) <
      ∑ _a ∈ F.biUnion id, F.card :=
    Finset.sum_lt_sum_of_nonempty hUne hlt
  rw [← Finset.mul_sum, sum_countElem_eq_sum_card, Finset.sum_const, smul_eq_mul] at hsum_lt
  omega

/-- Every nontrivial union-closed family on a universe `U = F.biUnion id` of cardinality at most `5`
satisfies the exact `1 / 2` Frankl Conjecture. -/
theorem frankl_of_card_univ_le_five {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) (hU : (F.biUnion id).card ≤ 5) :
    HasAbundantElement F (1 / 2) := by
  -- Case 1: F contains a singleton
  by_cases h1 : ∃ S ∈ F, S.card = 1
  · rcases h1 with ⟨S, hSF, hcard⟩
    rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
    exact frankl_of_mem_singleton hF.unionClosed hSF
  -- Case 2: F contains a 2-element set
  by_cases h2 : ∃ S ∈ F, S.card = 2
  · rcases h2 with ⟨S, hSF, hcard⟩
    rcases Finset.card_eq_two.mp hcard with ⟨a, b, _, rfl⟩
    exact frankl_of_mem_pair hF.unionClosed hSF
  -- Case 3: Every nonempty set in F has cardinality ≥ 3
  push Not at h1 h2
  let Fpos := F.filter (fun S => S.Nonempty)
  have hFpos_ge3 : ∀ S ∈ Fpos, 3 ≤ S.card := by
    intro S hS
    simp only [Fpos, Finset.mem_filter] at hS
    have hpos : 0 < S.card := Finset.card_pos.mpr hS.2
    have hne1 : S.card ≠ 1 := h1 S hS.1
    have hne2 : S.card ≠ 2 := h2 S hS.1
    omega
  have hFpos_ne : Fpos.Nonempty := by
    rcases hF.2 with ⟨S, hSF, hSne⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨hSF, hSne⟩⟩
  have hF_le : F.card ≤ Fpos.card + 1 := by
    have hpart := card_filter_add_card_filter_not F (fun S : Finset α => S.Nonempty)
    have hempty_le : (F.filter (fun S => ¬S.Nonempty)).card ≤ 1 := by
      refine le_trans (Finset.card_le_card (t := {∅}) ?_) (by simp)
      intro S hS
      simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hS
      simp [hS.2]
    change Fpos.card + (F.filter (fun S => ¬S.Nonempty)).card = F.card at hpart
    omega
  -- Subcase 3a: |Fpos| = 1 ⇒ |F| ≤ 2
  by_cases hp1 : Fpos.card = 1
  · rcases hF.2 with ⟨S, hSF, ⟨a, haS⟩⟩
    have hcnt : 1 ≤ countElem F a :=
      Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF, haS⟩⟩
    exact hasAbundantElement_half_of_two_mul (a := a) (by omega)
  -- Subcase 3b: |Fpos| = 2 ⇒ Fpos = {A, B} with A ∪ B ∈ Fpos, so A ⊆ B or B ⊆ A
  by_cases hp2 : Fpos.card = 2
  · rcases Finset.card_eq_two.mp hp2 with ⟨A, B, hAB, hEq⟩
    have hAFpos : A ∈ Fpos := by rw [hEq]; simp
    have hBFpos : B ∈ Fpos := by rw [hEq]; simp
    simp only [Fpos, Finset.mem_filter] at hAFpos hBFpos
    have hUmem : A ∪ B ∈ Fpos := by
      refine Finset.mem_filter.mpr ⟨hF.unionClosed A hAFpos.1 B hBFpos.1, ?_⟩
      exact hAFpos.2.mono Finset.subset_union_left
    rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hUmem
    rcases hUmem with hBA | hAB_sub
    · -- B ⊆ A: any b ∈ B lies in both A and B
      rcases hBFpos.2 with ⟨b, hbB⟩
      have hbA : b ∈ A := by rw [← hBA]; exact Finset.mem_union_right A hbB
      have hsub : ({A, B} : Finset (Finset α)) ⊆ F.filter (fun S => b ∈ S) := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hAFpos.1, hbA⟩
        · exact Finset.mem_filter.mpr ⟨hBFpos.1, hbB⟩
      have hcnt : 2 ≤ countElem F b := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hAB] at hc
        exact hc
      exact hasAbundantElement_half_of_two_mul (a := b) (by omega)
    · -- A ⊆ B: any a ∈ A lies in both A and B
      rcases hAFpos.2 with ⟨a, haA⟩
      have haB : a ∈ B := by rw [← hAB_sub]; exact Finset.mem_union_left B haA
      have hsub : ({A, B} : Finset (Finset α)) ⊆ F.filter (fun S => a ∈ S) := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hAFpos.1, haA⟩
        · exact Finset.mem_filter.mpr ⟨hBFpos.1, haB⟩
      have hcnt : 2 ≤ countElem F a := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hAB] at hc
        exact hc
      exact hasAbundantElement_half_of_two_mul (a := a) (by omega)
  -- Subcase 3c: |Fpos| ≥ 3 ⇒ some T ∈ Fpos has |T| ≥ 4, so ∑ |S| ≥ 3|Fpos| + 1 ≥ (5/2)|F|
  have hp3 : 3 ≤ Fpos.card := by
    have hpos : 0 < Fpos.card := Finset.card_pos.mpr hFpos_ne
    omega
  have h1lt : 1 < Fpos.card := by omega
  rcases Finset.one_lt_card.mp h1lt with ⟨A, hAFpos, B, hBFpos, hAB⟩
  have hTmem : A ∪ B ∈ Fpos := by
    have hA' := Finset.mem_filter.mp hAFpos
    have hB' := Finset.mem_filter.mp hBFpos
    exact Finset.mem_filter.mpr ⟨hF.unionClosed A hA'.1 B hB'.1,
      hA'.2.mono Finset.subset_union_left⟩
  have hTcard : 4 ≤ (A ∪ B).card := by
    have hA3 : 3 ≤ A.card := hFpos_ge3 A hAFpos
    have hB3 : 3 ≤ B.card := hFpos_ge3 B hBFpos
    by_cases hsubA : A ⊆ B
    · have hssub : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hsubA, hAB⟩
      have hlt := Finset.card_lt_card hssub
      have hle : B.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_right
      omega
    · have hne : B ≠ A ∪ B := by
        intro hEq
        exact hsubA (hEq ▸ Finset.subset_union_left)
      have hssub : B ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, hne⟩
      have hlt := Finset.card_lt_card hssub
      omega
  have hsum_pos : 3 * Fpos.card + 1 ≤ ∑ S ∈ Fpos, S.card := by
    rw [← Finset.add_sum_erase _ _ hTmem]
    have hrest : 3 * (Fpos.erase (A ∪ B)).card ≤ ∑ S ∈ Fpos.erase (A ∪ B), S.card := by
      calc 3 * (Fpos.erase (A ∪ B)).card
          = ∑ _S ∈ Fpos.erase (A ∪ B), 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ S ∈ Fpos.erase (A ∪ B), S.card :=
            Finset.sum_le_sum fun S hS => hFpos_ge3 S (Finset.mem_of_mem_erase hS)
    have herase : (Fpos.erase (A ∪ B)).card = Fpos.card - 1 := Finset.card_erase_of_mem hTmem
    omega
  have hsum_F : ∑ S ∈ Fpos, S.card ≤ ∑ S ∈ F, S.card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ F)
  refine frankl_of_average_size hF.univ_nonempty ?_
  have hmul : (F.biUnion id).card * F.card ≤ 5 * F.card := Nat.mul_le_mul_right F.card hU
  omega

/-- Corollary: Every nontrivial union-closed family on a universe `|U| ≤ 4` satisfies
the exact `1 / 2` Frankl Conjecture. -/
theorem frankl_of_card_univ_le_four {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) (hU : (F.biUnion id).card ≤ 4) :
    HasAbundantElement F (1 / 2) :=
  frankl_of_card_univ_le_five hF (by omega)

/-! ## 4. Small Family Size (`|F| ≤ 4`) -/

/-- Every nontrivial union-closed family of cardinality at most `4` satisfies
the exact `1 / 2` Frankl Conjecture. -/
theorem frankl_of_card_le_four {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) (hcard : F.card ≤ 4) :
    HasAbundantElement F (1 / 2) := by
  let Fpos := F.filter (fun S => S.Nonempty)
  have hFpos_ne : Fpos.Nonempty := by
    rcases hF.2 with ⟨S, hSF, hSne⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨hSF, hSne⟩⟩
  by_cases hp1 : Fpos.card = 1
  · -- Only 1 nonempty set ⇒ |F| ≤ 2, any element in it has count ≥ 1 ≥ |F| / 2
    have hF_le2 : F.card ≤ 2 := by
      have hpart := card_filter_add_card_filter_not F (fun S : Finset α => S.Nonempty)
      have hempty_le : (F.filter (fun S => ¬S.Nonempty)).card ≤ 1 := by
        refine le_trans (Finset.card_le_card (t := {∅}) ?_) (by simp)
        intro S hS
        simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hS
        simp [hS.2]
      change Fpos.card + (F.filter (fun S => ¬S.Nonempty)).card = F.card at hpart
      omega
    rcases hF.2 with ⟨S, hSF, ⟨a, haS⟩⟩
    have hcnt : 1 ≤ countElem F a :=
      Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF, haS⟩⟩
    exact hasAbundantElement_half_of_two_mul (a := a) (by omega)
  · -- At least 2 nonempty sets: full union M = F.biUnion id ∈ F and some A ∈ Fpos with A ≠ M
    have h1lt : 1 < Fpos.card := by
      have hpos := Finset.card_pos.mpr hFpos_ne
      omega
    let M : Finset α := F.biUnion id
    have hMF : M ∈ F := biUnion_mem_of_unionClosed hF.unionClosed hF.nonempty
    have hMpos : M ∈ Fpos := Finset.mem_filter.mpr ⟨hMF, hF.univ_nonempty⟩
    have hex : ∃ A ∈ Fpos, A ≠ M := by
      rcases Finset.one_lt_card.mp h1lt with ⟨A, hA, B, hB, hAB⟩
      by_cases hAM : A = M
      · exact ⟨B, hB, fun hBM => hAB (hAM.trans hBM.symm)⟩
      · exact ⟨A, hA, hAM⟩
    rcases hex with ⟨A, hAFpos, hAM⟩
    have hAF := (Finset.mem_filter.mp hAFpos).1
    rcases (Finset.mem_filter.mp hAFpos).2 with ⟨a, haA⟩
    have haM : a ∈ M := Finset.mem_biUnion.mpr ⟨A, hAF, haA⟩
    have hsub : ({A, M} : Finset (Finset α)) ⊆ F.filter (fun S => a ∈ S) := by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hAF, haA⟩
      · exact Finset.mem_filter.mpr ⟨hMF, haM⟩
    have hcnt : 2 ≤ countElem F a := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hAM] at hc
      exact hc
    exact hasAbundantElement_half_of_two_mul (a := a) (by omega)

/-! ## 5. Chains / Totally Ordered Families -/

/-- Any totally ordered family of finite sets is automatically union-closed. -/
theorem unionClosed_of_chain {F : Finset (Finset α)}
    (hchain : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) : UnionClosed F := by
  intro A hA B hB
  rcases hchain A hA B hB with hAB | hBA
  · rwa [Finset.union_eq_right.mpr hAB]
  · rwa [Finset.union_eq_left.mpr hBA]

/-- In a totally ordered family containing a nonempty set, some element belongs to every
nonempty set in `F` (at least `|F| - 1` sets). -/
theorem frankl_chain_count_bound {F : Finset (Finset α)}
    (hne : ∃ S ∈ F, S.Nonempty) (hchain : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) :
    ∃ a : α, F.card - 1 ≤ countElem F a ∧ 1 ≤ countElem F a := by
  let Fpos := F.filter (fun S => S.Nonempty)
  have hFpos_ne : Fpos.Nonempty := by
    rcases hne with ⟨S, hSF, hSne⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨hSF, hSne⟩⟩
  rcases Finset.exists_min_image Fpos Finset.card hFpos_ne with ⟨S, hSFpos, hmin⟩
  have hSF : S ∈ F := (Finset.mem_filter.mp hSFpos).1
  rcases (Finset.mem_filter.mp hSFpos).2 with ⟨a, haS⟩
  have hsub : Fpos ⊆ F.filter (fun T => a ∈ T) := by
    intro T hTFpos
    have hTF : T ∈ F := (Finset.mem_filter.mp hTFpos).1
    refine Finset.mem_filter.mpr ⟨hTF, ?_⟩
    rcases hchain S hSF T hTF with hST | hTS
    · exact hST haS
    · have hEq : T = S := Finset.eq_of_subset_of_card_le hTS (hmin T hTFpos)
      rw [hEq]; exact haS
  have hF_le : F.card ≤ Fpos.card + 1 := by
    have hpart := card_filter_add_card_filter_not F (fun T : Finset α => T.Nonempty)
    have hempty_le : (F.filter (fun T => ¬T.Nonempty)).card ≤ 1 := by
      refine le_trans (Finset.card_le_card (t := {∅}) ?_) (by simp)
      intro T hT
      simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hT
      simp [hT.2]
    change Fpos.card + (F.filter (fun T => ¬T.Nonempty)).card = F.card at hpart
    omega
  have hcnt_ge : Fpos.card ≤ countElem F a := Finset.card_le_card hsub
  have hpos_card : 1 ≤ Fpos.card := Finset.card_pos.mpr hFpos_ne
  exact ⟨a, by omega, by omega⟩

/-- Exact `1 / 2` Frankl Conjecture for totally ordered (chain) families. -/
theorem frankl_of_chain {F : Finset (Finset α)}
    (hne : ∃ S ∈ F, S.Nonempty) (hchain : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) :
    HasAbundantElement F (1 / 2) := by
  rcases frankl_chain_count_bound hne hchain with ⟨a, h1, h2⟩
  exact hasAbundantElement_half_of_two_mul (a := a) (by omega)

/-! ## 6. Downward-Closed (Ideal) and Upward-Closed (Filter) Families -/

/-- Exact `1 / 2` Frankl Conjecture for downward-closed (order-ideal / simplicial)
nontrivial union-closed families. -/
theorem frankl_of_downward_closed {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) (hdown : ∀ A ∈ F, ∀ B, B ⊆ A → B ∈ F) :
    HasAbundantElement F (1 / 2) := by
  rcases hF.2 with ⟨S, hSF, ⟨a, haS⟩⟩
  have hsing : ({a} : Finset α) ∈ F :=
    hdown S hSF {a} (Finset.singleton_subset_iff.mpr haS)
  exact frankl_of_mem_singleton hF.unionClosed hsing

/-- Every upward-closed family in `𝒫(F.biUnion id)` is union-closed and satisfies
`F.card ≤ 2 * countElem F a` for EVERY element `a ∈ F.biUnion id`. -/
theorem frankl_upward_closed_bound {F : Finset (Finset α)}
    (hup : ∀ A ∈ F, ∀ B, A ⊆ B → B ⊆ F.biUnion id → B ∈ F) :
    UnionClosed F ∧ ∀ a ∈ F.biUnion id, F.card ≤ 2 * countElem F a := by
  have huc : UnionClosed F := by
    intro A hA B hB
    refine hup A hA (A ∪ B) Finset.subset_union_left ?_
    refine Finset.union_subset ?_ ?_
    · exact fun x hx => Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
    · exact fun x hx => Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
  refine ⟨huc, fun a haU => ?_⟩
  let F0 := F.filter (fun S => a ∉ S)
  let F1 := F.filter (fun S => a ∈ S)
  have hmaps : ∀ S ∈ F0, insert a S ∈ F1 := by
    intro S hS
    simp only [F0, F1, Finset.mem_filter] at hS ⊢
    have hsubU : insert a S ⊆ F.biUnion id := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact haU
      · exact Finset.mem_biUnion.mpr ⟨S, hS.1, hxS⟩
    exact ⟨hup S hS.1 (insert a S) (Finset.subset_insert a S) hsubU, Finset.mem_insert_self a S⟩
  have hinj : ∀ S₁ ∈ F0, ∀ S₂ ∈ F0, insert a S₁ = insert a S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ hEq
    simp only [F0, Finset.mem_filter] at hS₁ hS₂
    have h1 := Finset.erase_insert hS₁.2
    have h2 := Finset.erase_insert hS₂.2
    rw [← h1, ← h2, hEq]
  have hle : F0.card ≤ F1.card := Finset.card_le_card_of_injOn (insert a) hmaps hinj
  have hpart : F1.card + F0.card = F.card :=
    card_filter_add_card_filter_not F (fun S : Finset α => a ∈ S)
  have hF1 : F1.card = countElem F a := rfl
  omega

/-- Exact `1 / 2` Frankl Conjecture for upward-closed (filter) families. -/
theorem frankl_of_upward_closed {F : Finset (Finset α)} (hne : (F.biUnion id).Nonempty)
    (hup : ∀ A ∈ F, ∀ B, A ⊆ B → B ⊆ F.biUnion id → B ∈ F) :
    HasAbundantElement F (1 / 2) := by
  rcases hne with ⟨a, haU⟩
  exact hasAbundantElement_half_of_two_mul ((frankl_upward_closed_bound hup).2 a haU)

/-! ## 7. Complement-Closed Families, Powersets, and Sharpness of `1 / 2` -/

/-- If `F` is closed under complements inside `U = F.biUnion id`, then every element `a ∈ U`
appears in **exact** half of the sets of `F` (`2 * countElem F a = F.card`). -/
theorem frankl_closed_under_compl_exact {F : Finset (Finset α)}
    (hcompl : ∀ S ∈ F, F.biUnion id \ S ∈ F) {a : α} (haU : a ∈ F.biUnion id) :
    2 * countElem F a = F.card := by
  let U := F.biUnion id
  let F0 := F.filter (fun S => a ∉ S)
  let F1 := F.filter (fun S => a ∈ S)
  have hinv : ∀ S ∈ F, U \ (U \ S) = S := by
    intro S hS
    have hsub : S ⊆ U := fun x hx => Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
    exact Finset.sdiff_sdiff_eq_self hsub
  have h01 : F0.card ≤ F1.card := by
    refine Finset.card_le_card_of_injOn (fun S => U \ S) ?_ ?_
    · intro S hS
      simp only [F0, F1, Finset.mem_coe, Finset.mem_filter] at hS ⊢
      exact ⟨hcompl S hS.1, Finset.mem_sdiff.mpr ⟨haU, hS.2⟩⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      dsimp only at hEq
      have h1 := hinv S₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).1
      have h2 := hinv S₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).1
      rw [← h1, ← h2, hEq]
  have h10 : F1.card ≤ F0.card := by
    refine Finset.card_le_card_of_injOn (fun S => U \ S) ?_ ?_
    · intro S hS
      simp only [F0, F1, Finset.mem_coe, Finset.mem_filter] at hS ⊢
      exact ⟨hcompl S hS.1, fun h => (Finset.mem_sdiff.mp h).2 hS.2⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      dsimp only at hEq
      have h1 := hinv S₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).1
      have h2 := hinv S₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).1
      rw [← h1, ← h2, hEq]
  have hpart : F1.card + F0.card = F.card :=
    card_filter_add_card_filter_not F (fun S : Finset α => a ∈ S)
  have hF1 : F1.card = countElem F a := rfl
  omega

/-- Exact `1 / 2` Frankl Conjecture for complement-closed families. -/
theorem frankl_of_closed_under_compl {F : Finset (Finset α)} (hne : (F.biUnion id).Nonempty)
    (hcompl : ∀ S ∈ F, F.biUnion id \ S ∈ F) : HasAbundantElement F (1 / 2) := by
  rcases hne with ⟨a, haU⟩
  exact hasAbundantElement_half_of_two_mul
    (le_of_eq (frankl_closed_under_compl_exact hcompl haU).symm)

/-- Powersets `U.powerset` (for nonempty `U`) are nontrivial union-closed and have exact
frequency `1 / 2` for every element `a ∈ U`. -/
theorem frankl_of_powerset {U : Finset α} (hUne : U.Nonempty) :
    NontrivialUnionClosed U.powerset ∧
      (∀ a ∈ U, 2 * countElem U.powerset a = U.powerset.card) ∧
      HasAbundantElement U.powerset (1 / 2) := by
  have huc : UnionClosed U.powerset := by
    intro A hA B hB
    rw [Finset.mem_powerset] at hA hB ⊢
    exact Finset.union_subset hA hB
  have hnt : NontrivialUnionClosed U.powerset :=
    ⟨huc, U, Finset.mem_powerset.mpr (Finset.Subset.refl U), hUne⟩
  have hbiU : U.powerset.biUnion id = U := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_powerset, id_eq]
    exact ⟨fun ⟨S, hSU, haS⟩ => hSU haS, fun haU => ⟨U, Finset.Subset.refl U, haU⟩⟩
  have hcompl : ∀ S ∈ U.powerset, U.powerset.biUnion id \ S ∈ U.powerset := by
    intro S _
    rw [hbiU, Finset.mem_powerset]
    exact Finset.sdiff_subset
  have hexact : ∀ a ∈ U, 2 * countElem U.powerset a = U.powerset.card := fun a haU => by
    have haU' : a ∈ U.powerset.biUnion id := by rw [hbiU]; exact haU
    exact frankl_closed_under_compl_exact hcompl haU'
  refine ⟨hnt, hexact, ?_⟩
  rcases hUne with ⟨a, haU⟩
  exact hasAbundantElement_half_of_two_mul (le_of_eq (hexact a haU).symm)

/-- **Sharpness of `1 / 2` in Frankl's Conjecture:**
For every `p > 1 / 2`, there exists a nontrivial union-closed family `F` (namely `{∅, {0}}`
on `Fin 1`) that fails `HasAbundantElement F p`. -/
theorem frankl_half_is_sharp {p : ℝ} (hp : (1 / 2 : ℝ) < p) :
    ∃ F : Finset (Finset (Fin 1)), NontrivialUnionClosed F ∧ ¬ HasAbundantElement F p := by
  let F : Finset (Finset (Fin 1)) := {∅, {0}}
  have hne_sets : (∅ : Finset (Fin 1)) ≠ {0} := by simp
  have hcard : F.card = 2 := Finset.card_pair hne_sets
  have huc : UnionClosed F := by
    intro A hA B hB
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hA hB ⊢
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp
  have hnt : NontrivialUnionClosed F :=
    ⟨huc, {0}, by simp [F], Finset.singleton_nonempty 0⟩
  refine ⟨F, hnt, ?_⟩
  rintro ⟨a, ha⟩
  have ha0 : a = 0 := Subsingleton.elim a 0
  subst ha0
  have hfilt : F.filter (fun S => (0 : Fin 1) ∈ S) = {{0}} := by
    ext S
    simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h0⟩
      · simp at h0
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Finset.mem_singleton_self 0⟩
  rw [hcard, hfilt, Finset.card_singleton] at ha
  norm_num at ha
  linarith

/-! ## 8. Empty-Set Insertion Reduction -/

/-- Inserting `∅` into a nontrivial union-closed family preserves `NontrivialUnionClosed`. -/
theorem nontrivialUnionClosed_insert_empty {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) : NontrivialUnionClosed (insert ∅ F) := by
  constructor
  · intro A hA B hB
    simp only [Finset.mem_insert] at hA hB ⊢
    rcases hA with rfl | hAF <;> rcases hB with rfl | hBF
    · exact Or.inl (Finset.empty_union ∅)
    · exact Or.inr (by simpa using hBF)
    · exact Or.inr (by simpa using hAF)
    · exact Or.inr (hF.unionClosed A hAF B hBF)
  · rcases hF.2 with ⟨S, hSF, hSne⟩
    exact ⟨S, Finset.mem_insert_of_mem hSF, hSne⟩

/-- Adding `∅` only makes achieving an abundance threshold `p ≥ 0` harder:
if `insert ∅ F` has an element of frequency `≥ p`, then so does `F`. -/
theorem hasAbundantElement_of_insert_empty {F : Finset (Finset α)} {p : ℝ} (hp : 0 ≤ p)
    (h : HasAbundantElement (insert ∅ F) p) : HasAbundantElement F p := by
  rcases h with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  have hfilt : (insert ∅ F).filter (fun S => a ∈ S) = F.filter (fun S => a ∈ S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hSF, haS⟩
      · simp at haS
      · exact ⟨hSF, haS⟩
    · rintro ⟨hSF, haS⟩
      exact ⟨Or.inr hSF, haS⟩
  rw [hfilt] at ha
  have hle : (F.card : ℝ) ≤ ((insert ∅ F).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.subset_insert ∅ F)
  have hmul : p * (F.card : ℝ) ≤ p * ((insert ∅ F).card : ℝ) :=
    mul_le_mul_of_nonneg_left hle hp
  exact le_trans hmul ha

end FranklUnionClosed
