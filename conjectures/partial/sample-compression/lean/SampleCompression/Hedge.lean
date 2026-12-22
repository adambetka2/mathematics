module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace SampleCompression

open scoped BigOperators

def mistakes {α X : Type*} (eval : α → X → Bool) (cStar : α) (U : Multiset X) (c : α) : ℕ :=
  U.countP (fun x => decide (eval c x ≠ eval cStar x))

noncomputable def weight {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ)
    (U : Multiset X) (c : α) : ℝ :=
  β ^ (mistakes eval cStar U c)

noncomputable def partFn {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ)
    (P : Finset α) (U : Multiset X) : ℝ :=
  ∑ c ∈ P, weight eval cStar β U c

noncomputable def errMass {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ)
    (P : Finset α) (U : Multiset X) (x : X) : ℝ :=
  ∑ c ∈ P, if eval c x ≠ eval cStar x then weight eval cStar β U c else 0

theorem mistakes_target {α X : Type*} (eval : α → X → Bool) (cStar : α) (U : Multiset X) :
    mistakes eval cStar U cStar = 0 := by
  simp [mistakes]

theorem weight_target {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ)
    (U : Multiset X) : weight eval cStar β U cStar = 1 := by
  simp [weight, mistakes_target]

theorem weight_nonneg {α X : Type*} (eval : α → X → Bool) (cStar : α) {β : ℝ} (hβ : 0 ≤ β)
    (U : Multiset X) (c : α) : 0 ≤ weight eval cStar β U c :=
  pow_nonneg hβ _

theorem partFn_zero {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ) (P : Finset α) :
    partFn eval cStar β P 0 = (P.card : ℝ) := by
  simp [partFn, weight, mistakes]

theorem one_le_partFn {α X : Type*} (eval : α → X → Bool) (cStar : α) {β : ℝ} (hβ : 0 ≤ β)
    {P : Finset α} (hc : cStar ∈ P) (U : Multiset X) :
    1 ≤ partFn eval cStar β P U := by
  calc
    (1 : ℝ) = weight eval cStar β U cStar := (weight_target eval cStar β U).symm
    _ ≤ ∑ c ∈ P, weight eval cStar β U c :=
      Finset.single_le_sum (fun c _ => weight_nonneg eval cStar hβ U c) hc

theorem weight_perm_invariant {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ)
    {xs ys : List X} (hperm : xs.Perm ys) (c : α) :
    weight eval cStar β (xs : Multiset X) c = weight eval cStar β (ys : Multiset X) c := by
  have hEq : (xs : Multiset X) = (ys : Multiset X) := Multiset.coe_eq_coe.mpr hperm
  rw [hEq]

theorem weight_cons {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ)
    (U : Multiset X) (x : X) (c : α) :
    weight eval cStar β (x ::ₘ U) c =
      weight eval cStar β U c -
        (1 - β) * (if eval c x ≠ eval cStar x then weight eval cStar β U c else 0) := by
  unfold weight mistakes
  rw [Multiset.countP_cons]
  by_cases h : eval c x ≠ eval cStar x
  · simp [h, pow_succ]
    ring
  · simp [h]

theorem partFn_cons_eq {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ)
    (P : Finset α) (U : Multiset X) (x : X) :
    partFn eval cStar β P (x ::ₘ U) =
      partFn eval cStar β P U - (1 - β) * errMass eval cStar β P U x := by
  unfold partFn errMass
  have hsum :
      ∑ c ∈ P, weight eval cStar β (x ::ₘ U) c =
        ∑ c ∈ P,
          (weight eval cStar β U c -
            (1 - β) * (if eval c x ≠ eval cStar x then weight eval cStar β U c else 0)) := by
    refine Finset.sum_congr rfl ?_
    intro c _
    exact weight_cons eval cStar β U x c
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem partFn_cons_le {α X : Type*} (eval : α → X → Bool) (cStar : α) {β δ : ℝ}
    (hβ1 : β ≤ 1) (P : Finset α) (U : Multiset X) (x : X)
    (herr : δ * partFn eval cStar β P U ≤ errMass eval cStar β P U x) :
    partFn eval cStar β P (x ::ₘ U) ≤ (1 - (1 - β) * δ) * partFn eval cStar β P U := by
  rw [partFn_cons_eq]
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hmul : (1 - β) * (δ * partFn eval cStar β P U) ≤ (1 - β) * errMass eval cStar β P U x :=
    mul_le_mul_of_nonneg_left herr h1β
  linarith

def GreedyErrorSequence {α X : Type*} (eval : α → X → Bool) (cStar : α) (β δ : ℝ)
    (P : Finset α) (xs : List X) : Prop :=
  ∀ (t : ℕ) (ht : t < xs.length),
    δ * partFn eval cStar β P ((xs.take t : List X) : Multiset X) ≤
      errMass eval cStar β P ((xs.take t : List X) : Multiset X) (xs[t]'ht)

theorem partFn_le_of_greedy {α X : Type*} (eval : α → X → Bool) (cStar : α) {β δ : ℝ}
    (hβ1 : β ≤ 1) (hfac : 0 ≤ 1 - (1 - β) * δ) (P : Finset α) :
    ∀ xs : List X,
      GreedyErrorSequence eval cStar β δ P xs →
      partFn eval cStar β P (xs : Multiset X) ≤ (1 - (1 - β) * δ) ^ xs.length * (P.card : ℝ) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro _
    simp [partFn_zero]
  | append_singleton ys x ih =>
    intro hseq
    have hys : GreedyErrorSequence eval cStar β δ P ys := by
      intro t ht
      have ht' : t < (ys ++ [x]).length := by
        simp [List.length_append]
        omega
      have htake : (ys ++ [x]).take t = ys.take t := by
        rw [List.take_append_of_le_length (Nat.le_of_lt ht)]
      have hget : (ys ++ [x])[t]'ht' = ys[t]'ht := by
        exact List.getElem_append_left ht
      have hstep := hseq t ht'
      simpa [htake, hget] using hstep
    have hlast_lt : ys.length < (ys ++ [x]).length := by simp
    have hlast_take : (ys ++ [x]).take ys.length = ys := by simp
    have hlast_get : (ys ++ [x])[ys.length]'hlast_lt = x := by simp
    have herr_x :
        δ * partFn eval cStar β P (ys : Multiset X) ≤
          errMass eval cStar β P (ys : Multiset X) x := by
      have hstep := hseq ys.length hlast_lt
      simpa [hlast_take, hlast_get] using hstep
    have hcoe : ((ys ++ [x] : List X) : Multiset X) = x ::ₘ (ys : Multiset X) := by
      rw [← Multiset.coe_add, add_comm]
      rfl
    rw [hcoe, List.length_append, List.length_singleton, pow_succ']
    calc
      partFn eval cStar β P (x ::ₘ (ys : Multiset X))
          ≤ (1 - (1 - β) * δ) * partFn eval cStar β P (ys : Multiset X) :=
            partFn_cons_le eval cStar hβ1 P (ys : Multiset X) x herr_x
      _ ≤ (1 - (1 - β) * δ) * ((1 - (1 - β) * δ) ^ ys.length * (P.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih hys) hfac
      _ = (1 - (1 - β) * δ) * (1 - (1 - β) * δ) ^ ys.length * (P.card : ℝ) := by ring

theorem unordered_multiset_hedge_potential {α X : Type*} (eval : α → X → Bool) (cStar : α)
    {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hfac : 0 ≤ 1 - (1 - β) * δ)
    {P : Finset α} (hc : cStar ∈ P) (xs : List X)
    (hseq : GreedyErrorSequence eval cStar β δ P xs) :
    1 ≤ (1 - (1 - β) * δ) ^ xs.length * (P.card : ℝ) :=
  le_trans (one_le_partFn eval cStar hβ0 hc (xs : Multiset X))
    (partFn_le_of_greedy eval cStar hβ1 hfac P xs hseq)

theorem unordered_multiset_hedge_log_bound {α X : Type*} (eval : α → X → Bool) (cStar : α)
    {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hprod : (1 - β) * δ < 1)
    {P : Finset α} (hc : cStar ∈ P) (xs : List X)
    (hseq : GreedyErrorSequence eval cStar β δ P xs) :
    (xs.length : ℝ) ≤ Real.log (P.card : ℝ) / (-Real.log (1 - (1 - β) * δ)) := by
  have hfac_pos : 0 < 1 - (1 - β) * δ := sub_pos.mpr hprod
  have hfac_lt : 1 - (1 - β) * δ < 1 := by
    have hpos : 0 < (1 - β) * δ := mul_pos (sub_pos.mpr hβ1) hδ0
    linarith
  have hcard_pos : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨cStar, hc⟩
  have hpot := unordered_multiset_hedge_potential eval cStar hβ0 (le_of_lt hβ1)
    (le_of_lt hfac_pos) hc xs hseq
  have hlog :
      Real.log 1 ≤ Real.log ((1 - (1 - β) * δ) ^ xs.length * (P.card : ℝ)) :=
    Real.log_le_log zero_lt_one hpot
  rw [Real.log_one, Real.log_mul (pow_ne_zero _ (ne_of_gt hfac_pos)) (ne_of_gt hcard_pos),
      Real.log_pow] at hlog
  have hneg_log_pos : 0 < -Real.log (1 - (1 - β) * δ) :=
    neg_pos.mpr (Real.log_neg hfac_pos hfac_lt)
  rw [le_div_iff₀ hneg_log_pos]
  linarith

noncomputable def weightedMajority {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ)
    (P : Finset α) (U : Multiset X) (x : X) : Bool :=
  decide ((∑ c ∈ P, if eval c x = true then weight eval cStar β U c else 0) >
          (∑ c ∈ P, if eval c x = false then weight eval cStar β U c else 0))

theorem weightedMajority_eq_target {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ)
    (P : Finset α) (U : Multiset X) (x : X)
    (herr : errMass eval cStar β P U x < (1 / 2 : ℝ) * partFn eval cStar β P U) :
    weightedMajority eval cStar β P U x = eval cStar x := by
  have hsplit :
      (∑ c ∈ P, if eval c x = true then weight eval cStar β U c else 0) +
      (∑ c ∈ P, if eval c x = false then weight eval cStar β U c else 0) =
      partFn eval cStar β P U := by
    rw [← Finset.sum_add_distrib]
    unfold partFn
    refine Finset.sum_congr rfl ?_
    intro c _
    cases eval c x <;> simp
  unfold weightedMajority errMass at *
  cases hval : eval cStar x
  ·
    have htrue :
        (∑ c ∈ P, if eval c x = true then weight eval cStar β U c else 0) =
        (∑ c ∈ P, if eval c x ≠ false then weight eval cStar β U c else 0) := by
      refine Finset.sum_congr rfl ?_
      intro c _
      cases eval c x <;> simp
    have hlt :
        (∑ c ∈ P, if eval c x = true then weight eval cStar β U c else 0) <
        (∑ c ∈ P, if eval c x = false then weight eval cStar β U c else 0) := by
      rw [hval] at herr
      linarith
    simp [not_lt.mpr (le_of_lt hlt)]
  ·
    have hfalse :
        (∑ c ∈ P, if eval c x = false then weight eval cStar β U c else 0) =
        (∑ c ∈ P, if eval c x ≠ true then weight eval cStar β U c else 0) := by
      refine Finset.sum_congr rfl ?_
      intro c _
      cases eval c x <;> simp
    have hgt :
        (∑ c ∈ P, if eval c x = false then weight eval cStar β U c else 0) <
        (∑ c ∈ P, if eval c x = true then weight eval cStar β U c else 0) := by
      rw [hval] at herr
      linarith
    simp [hgt]

end SampleCompression
