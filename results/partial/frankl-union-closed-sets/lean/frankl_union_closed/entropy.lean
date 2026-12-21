module

public import frankl_union_closed.statement
public import frankl_union_closed.boppana
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

/-!
# Finite Shannon Entropy Toolkit and the Gilmer–AHS–Boppana `(3 - √5) / 2` Theorem

This module builds a self-contained, reusable finite Shannon entropy library over `Fintype`
probability distributions and uses it together with `boppana_ineq` to prove the unconditional
breakthrough lower bound on Frankl's Union-Closed Sets Conjecture:

- **Finite Shannon Entropy Library:**
  - `IsProbDist p`, `uniformDist s`, `prodDist p q`, pushforward `law μ X`.
  - Shannon entropy `ent p = ∑ a, Real.negMulLog (p a)`, nonnegativity (`ent_nonneg`),
    support upper bound `ent p ≤ log |s|` (`ent_le_log_card`), uniform exact value
    `ent (uniformDist s) = log |s|` (`ent_uniformDist`), and binary identity `ent p = binEnt (p false)`.
  - Conditional law `condLaw μ X Y`, conditional entropy `condEnt μ X Y`, chain rule
    `rvEnt μ (X, Y) = rvEnt μ Y + condEnt μ X Y` (`rvEnt_pair_eq_add_condEnt`),
    data processing / conditioning reduces entropy `condEnt μ X Y ≤ condEnt μ X (f ∘ Y)`
    (`condEnt_le_condEnt_comp`), and binary coordinate chain rule (`rvEnt_fin_bool_eq_sum_condEnt`).
- **Golden-Ratio Union Entropy Inequality (`rvEnt_or_ge_sum_phi_condEnt`):**
  For any probability distribution `μ` on `Fin n → Bool` and independent copies `A, B ~ μ`,
  ```
    ∑ i, φ * (1 - P(A_i = true)) * H(A_i | A_{<i}) ≤ H(A ∨ B).
  ```
- **Main Theorem (`frankl_golden_ratio_bound`):**
  Every nontrivial finite union-closed family `F` contains an element occurring in at least
  `((3 - √5) / 2) * |F| ≈ 0.381966 * |F|` sets of `F`
  (Gilmer 2022; Alweiss–Huang–Sellke 2022; Chase–Lovett 2022; Sawin 2022; Boppana 2023),
  with explicit rational corollaries `frankl_bound_38_percent` (`38/100`) and
  `frankl_bound_3819` (`3819/10000`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace FranklUnionClosed

open Finset Real

/-! ## 1. Finite Probability Distributions and Shannon Entropy -/

/-- A probability mass function on a finite type `α`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

lemma IsProbDist.nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) (a : α) :
    0 ≤ p a :=
  hp.1 a

lemma IsProbDist.sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    ∑ a, p a = 1 :=
  hp.2

lemma IsProbDist.le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) (a : α) :
    p a ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun x _ => hp.nonneg x) (Finset.mem_univ a)

/-- Uniform probability distribution supported on a `Finset s`. -/
def uniformDist {α : Type*} [DecidableEq α] (s : Finset α) (a : α) : ℝ :=
  if a ∈ s then 1 / (s.card : ℝ) else 0

lemma isProbDist_uniformDist {α : Type*} [Fintype α] [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) : IsProbDist (uniformDist s) := by
  constructor
  · intro a
    unfold uniformDist
    split_ifs <;> positivity
  · unfold uniformDist
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun a => a ∈ s) = s := by
      ext a; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
    field_simp [hne]

/-- Independent product of two finite probability distributions. -/
def prodDist {α β : Type*} (p : α → ℝ) (q : β → ℝ) (x : α × β) : ℝ :=
  p x.1 * q x.2

lemma isProbDist_prodDist {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) : IsProbDist (prodDist p q) := by
  constructor
  · intro x
    exact mul_nonneg (hp.nonneg x.1) (hq.nonneg x.2)
  · unfold prodDist
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hq.sum_eq_one, mul_one]
    exact hp.sum_eq_one

/-- Natural-logarithm Shannon entropy `H(p) = ∑ a, -p(a) log p(a)`. -/
def ent {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a)

theorem ent_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    0 ≤ ent p := by
  unfold ent
  exact Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (hp.nonneg a) (hp.le_one a)

/-- Support upper bound: any probability distribution supported on a nonempty `s : Finset α`
satisfies `H(p) ≤ log |s|`. -/
theorem ent_le_log_card {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p)
    {s : Finset α} (hs : s.Nonempty) (hsupp : ∀ a, p a ≠ 0 → a ∈ s) :
    ent p ≤ Real.log s.card := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hsum_p : ∑ a ∈ s, p a = 1 := by
    rw [← hp.sum_eq_one]
    apply Finset.sum_subset (Finset.subset_univ s)
    intro a _ ha
    by_contra hne
    exact ha (hsupp a hne)
  have hsum_ent : ent p = ∑ a ∈ s, Real.negMulLog (p a) := by
    unfold ent
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro a _ ha
    have hp0 : p a = 0 := by
      by_contra hne
      exact ha (hsupp a hne)
    simp [hp0]
  have hw_nonneg : ∀ a ∈ s, (0 : ℝ) ≤ 1 / (s.card : ℝ) := fun _ _ => by positivity
  have hw_sum : ∑ _a ∈ s, (1 / (s.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  have hmem : ∀ a ∈ s, p a ∈ Set.Ici (0 : ℝ) := fun a _ => hp.nonneg a
  have hjensen := Real.concaveOn_negMulLog.le_map_sum hw_nonneg hw_sum hmem
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_p, ← hsum_ent, mul_one] at hjensen
  have hrhs : Real.negMulLog (1 / (s.card : ℝ)) = (1 / (s.card : ℝ)) * Real.log s.card := by
    unfold Real.negMulLog
    rw [one_div, Real.log_inv]
    ring
  rw [hrhs] at hjensen
  have hinv_pos : (0 : ℝ) < 1 / (s.card : ℝ) := by positivity
  exact le_of_mul_le_mul_left hjensen hinv_pos

/-- Exact entropy of the uniform distribution on a nonempty `s : Finset α`: `H(Unif(s)) = log |s|`. -/
theorem ent_uniformDist {α : Type*} [Fintype α] [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) : ent (uniformDist s) = Real.log s.card := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  unfold ent uniformDist
  have h0 : ∀ a, a ∉ s → Real.negMulLog (if a ∈ s then 1 / (s.card : ℝ) else 0) = 0 := by
    intro a ha; simp [ha]
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun a _ ha => h0 a ha)]
  have h1 : ∀ a ∈ s, Real.negMulLog (if a ∈ s then 1 / (s.card : ℝ) else 0) =
      (1 / (s.card : ℝ)) * Real.log s.card := by
    intro a ha
    simp only [ha, ↓reduceIte]
    unfold Real.negMulLog
    rw [one_div, Real.log_inv]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_pos.ne']

/-- Entropy of any Boolean distribution equals `binEnt (p false)`. -/
lemma ent_bool {p : Bool → ℝ} (hp : IsProbDist p) : ent p = binEnt (p false) := by
  unfold ent
  rw [Fintype.sum_bool]
  have hsum : p true + p false = 1 := by
    simpa [Fintype.sum_bool] using hp.sum_eq_one
  have htrue : p true = 1 - p false := by linarith
  rw [htrue, binEnt_eq_negMulLog (hp.nonneg false) (hp.le_one false)]
  ring

/-! ## 2. Pushforward Laws, Conditional Entropy, Chain Rule, and Data Processing -/

/-- Pushforward distribution (law) of a random variable `X : Ω → α` under `μ`. -/
def law {Ω α : Type*} [Fintype Ω] [DecidableEq α] (μ : Ω → ℝ) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => X ω = a), μ ω

lemma law_nonneg {Ω α : Type*} [Fintype Ω] [DecidableEq α] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) (X : Ω → α) (a : α) : 0 ≤ law μ X a :=
  Finset.sum_nonneg fun ω _ => hμ.nonneg ω

lemma isProbDist_law {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) (X : Ω → α) : IsProbDist (law μ X) := by
  constructor
  · exact law_nonneg hμ X
  · unfold law
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    exact hμ.sum_eq_one

lemma law_pair_sum_fst {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a : α, law μ (fun ω => (X ω, Y ω)) (a, b) = law μ Y b := by
  unfold law
  have hsub : ∀ a : α, Finset.univ.filter (fun ω => (X ω, Y ω) = (a, b)) =
      (Finset.univ.filter (fun ω => Y ω = b)).filter (fun ω => X ω = a) := by
    intro a
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    tauto
  simp_rw [hsub]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma law_comp_eq_sum_fiber {Ω β γ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (μ : Ω → ℝ) (Y : Ω → β) (f : β → γ) (c : γ) :
    law μ (f ∘ Y) c = ∑ b ∈ Finset.univ.filter (fun b => f b = c), law μ Y b := by
  unfold law
  have hsub : ∀ b ∈ Finset.univ.filter (fun b => f b = c),
      Finset.univ.filter (fun ω => Y ω = b) =
        (Finset.univ.filter (fun ω => (f ∘ Y) ω = c)).filter (fun ω => Y ω = b) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun h => ⟨by rw [h, hb], h⟩, fun h => h.2⟩
  symm
  rw [Finset.sum_congr rfl fun b hb => by rw [hsub b hb]]
  refine Finset.sum_fiberwise_of_maps_to (g := Y) ?_ μ
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hω ⊢
  exact hω

lemma law_pair_comp_eq_sum_fiber {Ω α β γ : Type*} [Fintype Ω] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (f : β → γ) (a : α) (c : γ) :
    law μ (fun ω => (X ω, f (Y ω))) (a, c) =
      ∑ b ∈ Finset.univ.filter (fun b => f b = c), law μ (fun ω => (X ω, Y ω)) (a, b) := by
  unfold law
  have hsub : ∀ b ∈ Finset.univ.filter (fun b => f b = c),
      Finset.univ.filter (fun ω => (X ω, Y ω) = (a, b)) =
        (Finset.univ.filter (fun ω => (X ω, f (Y ω)) = (a, c))).filter (fun ω => Y ω = b) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, by rw [h2, hb]⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  symm
  rw [Finset.sum_congr rfl fun b hb => by rw [hsub b hb]]
  refine Finset.sum_fiberwise_of_maps_to (g := Y) ?_ μ
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hω ⊢
  exact hω.2

lemma law_pair_eq_zero_of_law_eq_zero {Ω α β : Type*} [Fintype Ω] [Fintype α]
    [DecidableEq α] [DecidableEq β] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    (X : Ω → α) (Y : Ω → β) {b : β} (hb : law μ Y b = 0) (a : α) :
    law μ (fun ω => (X ω, Y ω)) (a, b) = 0 := by
  have hle : law μ (fun ω => (X ω, Y ω)) (a, b) ≤ law μ Y b := by
    rw [← law_pair_sum_fst μ X Y b]
    exact Finset.single_le_sum (fun x _ => law_nonneg hμ (fun ω => (X ω, Y ω)) (x, b))
      (Finset.mem_univ a)
  linarith [law_nonneg hμ (fun ω => (X ω, Y ω)) (a, b)]

/-- Shannon entropy of a random variable `X : Ω → α` under `μ`. -/
def rvEnt {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] (μ : Ω → ℝ) (X : Ω → α) : ℝ :=
  ent (law μ X)

lemma rvEnt_id {α : Type*} [Fintype α] [DecidableEq α] (μ : α → ℝ) :
    rvEnt μ id = ent μ := by
  unfold rvEnt ent
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  unfold law
  have hfilt : Finset.univ.filter (fun ω : α => ω = a) = {a} := by
    ext x; simp
  simp [hfilt]

lemma rvEnt_le_log_card {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (X : Ω → α) {s : Finset α} (hs : s.Nonempty)
    (hsupp : ∀ ω, μ ω ≠ 0 → X ω ∈ s) :
    rvEnt μ X ≤ Real.log s.card := by
  refine ent_le_log_card (isProbDist_law hμ X) hs ?_
  intro a ha
  unfold law at ha
  have hex : ∃ ω ∈ Finset.univ.filter (fun ω => X ω = a), μ ω ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha (Finset.sum_eq_zero hall)
  rcases hex with ⟨ω, hω, hμω⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  rw [← hω]
  exact hsupp ω hμω

lemma rvEnt_comp_equiv {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : Ω → ℝ) (X : Ω → α) (e : α ≃ β) :
    rvEnt μ (e ∘ X) = rvEnt μ X := by
  unfold rvEnt ent
  symm
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  congr 1
  unfold law
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    Equiv.apply_eq_iff_eq]

lemma rvEnt_of_subsingleton {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Subsingleton α] {μ : Ω → ℝ} (hμ : IsProbDist μ) (X : Ω → α) :
    rvEnt μ X = 0 := by
  unfold rvEnt ent
  apply Finset.sum_eq_zero
  intro a _
  have hlaw : law μ X a = 1 := by
    unfold law
    have hfilt : Finset.univ.filter (fun ω => X ω = a) = Finset.univ := by
      ext ω; simp [Subsingleton.elim (X ω) a]
    rw [hfilt]
    exact hμ.sum_eq_one
  rw [hlaw, Real.negMulLog_one]

/-- Conditional probability distribution `P(X = a | Y = b)` (set to `0` when `P(Y = b) = 0`). -/
def condLaw {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (b : β) (a : α) : ℝ :=
  if law μ Y b = 0 then 0 else law μ (fun ω => (X ω, Y ω)) (a, b) / law μ Y b

lemma condLaw_nonneg {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (X : Ω → α) (Y : Ω → β) (b : β) (a : α) :
    0 ≤ condLaw μ X Y b a := by
  unfold condLaw
  split_ifs
  · exact le_rfl
  · exact div_nonneg (law_nonneg hμ _ _) (law_nonneg hμ _ _)

lemma isProbDist_condLaw {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (X : Ω → α) (Y : Ω → β) {b : β} (hb : law μ Y b ≠ 0) :
    IsProbDist (condLaw μ X Y b) := by
  constructor
  · exact condLaw_nonneg hμ X Y b
  · unfold condLaw
    simp only [hb, ↓reduceIte]
    rw [← Finset.sum_div, law_pair_sum_fst, div_self hb]

lemma condLaw_le_one {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (X : Ω → α) (Y : Ω → β) (b : β) (a : α) :
    condLaw μ X Y b a ≤ 1 := by
  by_cases hb : law μ Y b = 0
  · simp [condLaw, hb]
  · exact (isProbDist_condLaw hμ X Y hb).le_one a

lemma law_mul_condLaw {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (X : Ω → α) (Y : Ω → β) (b : β) (a : α) :
    law μ Y b * condLaw μ X Y b a = law μ (fun ω => (X ω, Y ω)) (a, b) := by
  unfold condLaw
  by_cases hb : law μ Y b = 0
  · simp [hb, law_pair_eq_zero_of_law_eq_zero hμ X Y hb a]
  · simp only [hb, ↓reduceIte]
    exact mul_div_cancel₀ _ hb

/-- Conditional Shannon entropy `H(X | Y) = ∑ b, P(Y = b) * H(X | Y = b)`. -/
def condEnt {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ∑ b, law μ Y b * ent (condLaw μ X Y b)

theorem condEnt_nonneg {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {μ : Ω → ℝ} (hμ : IsProbDist μ) (X : Ω → α) (Y : Ω → β) :
    0 ≤ condEnt μ X Y := by
  unfold condEnt
  refine Finset.sum_nonneg fun b _ => ?_
  by_cases hb : law μ Y b = 0
  · simp [hb]
  · exact mul_nonneg (law_nonneg hμ Y b) (ent_nonneg (isProbDist_condLaw hμ X Y hb))

/-- **Chain Rule for Finite Shannon Entropy:** `H(X, Y) = H(Y) + H(X | Y)`. -/
theorem rvEnt_pair_eq_add_condEnt {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {μ : Ω → ℝ} (hμ : IsProbDist μ) (X : Ω → α) (Y : Ω → β) :
    rvEnt μ (fun ω => (X ω, Y ω)) = rvEnt μ Y + condEnt μ X Y := by
  unfold rvEnt condEnt ent
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : law μ Y b = 0
  · have hzero : ∀ a : α, Real.negMulLog (law μ (fun ω => (X ω, Y ω)) (a, b)) = 0 := by
      intro a
      rw [law_pair_eq_zero_of_law_eq_zero hμ X Y hb a, Real.negMulLog_zero]
    simp [hb, hzero]
  · have hsum1 : ∑ a : α, condLaw μ X Y b a = 1 := (isProbDist_condLaw hμ X Y hb).sum_eq_one
    calc
      ∑ a : α, Real.negMulLog (law μ (fun ω => (X ω, Y ω)) (a, b))
          = ∑ a : α, Real.negMulLog (law μ Y b * condLaw μ X Y b a) := by
            simp_rw [law_mul_condLaw hμ X Y b]
      _ = ∑ a : α, (condLaw μ X Y b a * Real.negMulLog (law μ Y b) +
            law μ Y b * Real.negMulLog (condLaw μ X Y b a)) := by
            simp_rw [Real.negMulLog_mul]
      _ = (∑ a : α, condLaw μ X Y b a) * Real.negMulLog (law μ Y b) +
            law μ Y b * ∑ a : α, Real.negMulLog (condLaw μ X Y b a) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = Real.negMulLog (law μ Y b) +
            law μ Y b * ∑ a : α, Real.negMulLog (condLaw μ X Y b a) := by
            rw [hsum1, one_mul]

/-- **Conditioning Reduces Entropy (Data Processing Inequality):**
For any function `f : β → γ`, `H(X | Y) ≤ H(X | f(Y))`. -/
theorem condEnt_le_condEnt_comp {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (X : Ω → α) (Y : Ω → β) (f : β → γ) :
    condEnt μ X Y ≤ condEnt μ X (f ∘ Y) := by
  unfold condEnt
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun c _ => ?_
  set S := Finset.univ.filter (fun b : β => f b = c)
  have hlaw_c : law μ (f ∘ Y) c = ∑ b ∈ S, law μ Y b := law_comp_eq_sum_fiber μ Y f c
  by_cases hc : law μ (f ∘ Y) c = 0
  · have hzero : ∀ b ∈ S, law μ Y b = 0 := by
      intro b hb
      have hle : law μ Y b ≤ ∑ b' ∈ S, law μ Y b' :=
        Finset.single_le_sum (fun b' _ => law_nonneg hμ Y b') hb
      linarith [law_nonneg hμ Y b]
    have hsum0 : ∑ b ∈ S, law μ Y b * ent (condLaw μ X Y b) = 0 :=
      Finset.sum_eq_zero fun b hb => by rw [hzero b hb, zero_mul]
    rw [hc, zero_mul, hsum0]
  · have hc_pos : 0 < law μ (f ∘ Y) c := lt_of_le_of_ne (law_nonneg hμ _ _) (Ne.symm hc)
    let w : β → ℝ := fun b => law μ Y b / law μ (f ∘ Y) c
    have hw_nonneg : ∀ b ∈ S, 0 ≤ w b := fun b _ => div_nonneg (law_nonneg hμ Y b) hc_pos.le
    have hw_sum : ∑ b ∈ S, w b = 1 := by
      simp only [w]
      rw [← Finset.sum_div, ← hlaw_c, div_self hc]
    have hpoint : ∀ a : α,
        ∑ b ∈ S, w b * Real.negMulLog (condLaw μ X Y b a) ≤
          Real.negMulLog (condLaw μ X (f ∘ Y) c a) := by
      intro a
      have hmem : ∀ b ∈ S, condLaw μ X Y b a ∈ Set.Ici (0 : ℝ) :=
        fun b _ => condLaw_nonneg hμ X Y b a
      have hj := Real.concaveOn_negMulLog.le_map_sum hw_nonneg hw_sum hmem
      simp only [smul_eq_mul] at hj
      have havg : ∑ b ∈ S, w b * condLaw μ X Y b a = condLaw μ X (f ∘ Y) c a := by
        have hterm : ∀ b ∈ S, w b * condLaw μ X Y b a =
            law μ (fun ω => (X ω, Y ω)) (a, b) / law μ (f ∘ Y) c := by
          intro b _
          simp only [w]
          rw [div_mul_eq_mul_div, law_mul_condLaw hμ X Y b a]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
        unfold condLaw
        simp only [hc, ↓reduceIte]
        congr 1
        exact (law_pair_comp_eq_sum_fiber μ X Y f a c).symm
      rwa [havg] at hj
    have hsum_a : ∑ a : α, ∑ b ∈ S, w b * Real.negMulLog (condLaw μ X Y b a) ≤
        ent (condLaw μ X (f ∘ Y) c) :=
      Finset.sum_le_sum fun a _ => hpoint a
    rw [Finset.sum_comm] at hsum_a
    have hmul := mul_le_mul_of_nonneg_left hsum_a hc_pos.le
    calc
      ∑ b ∈ S, law μ Y b * ent (condLaw μ X Y b)
          = law μ (f ∘ Y) c * ∑ b ∈ S, ∑ a : α, w b * Real.negMulLog (condLaw μ X Y b a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            unfold ent
            rw [← Finset.mul_sum, ← mul_assoc]
            simp only [w]
            rw [mul_div_cancel₀ _ hc]
      _ ≤ law μ (f ∘ Y) c * ent (condLaw μ X (f ∘ Y) c) := hmul

/-! ## 3. Binary Coordinate Chain Rule on `Fin n → Bool` -/

/-- Prefix of length `k ≤ n` of a Boolean vector `x : Fin n → Bool`. -/
def takeVec {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin n → Bool) : Fin k → Bool :=
  fun j => x ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Equivalence splitting `Fin (k + 1) → Bool` into its last coordinate and its length-`k` prefix. -/
private def splitLastEquiv (k : ℕ) : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) where
  toFun v := (v (Fin.last k), fun j => v j.castSucc)
  invFun p i := if h : i.1 < k then p.2 ⟨i.1, h⟩ else p.1
  left_inv v := by
    funext i
    by_cases h : i.1 < k
    · simp [h]
    · have hi : i = Fin.last k := by
        ext
        simp only [Fin.val_last]
        omega
      simp [hi]
  right_inv p := by
    ext
    · simp
    · rename_i j
      simp [j.2]

private lemma rvEnt_takeVec_eq_sum {Ω : Type*} [Fintype Ω] {n : ℕ} {μ : Ω → ℝ}
    (hμ : IsProbDist μ) (X : Ω → (Fin n → Bool)) :
    ∀ (k : ℕ) (hk : k ≤ n),
      rvEnt μ (fun ω => takeVec k hk (X ω)) =
        ∑ i : Fin k,
          condEnt μ (fun ω => X ω ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
            (fun ω => takeVec i.1 (lt_of_lt_of_le i.2 hk).le (X ω)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : rvEnt μ (fun ω => takeVec 0 hk (X ω)) = 0 := rvEnt_of_subsingleton hμ _
    simp [h0]
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hcomp :
        (splitLastEquiv k ∘ fun ω => takeVec (k + 1) hk (X ω)) =
          fun ω => (X ω ⟨k, hk⟩, takeVec k hk' (X ω)) := by
      funext ω
      exact Prod.ext rfl rfl
    rw [← rvEnt_comp_equiv μ (fun ω => takeVec (k + 1) hk (X ω)) (splitLastEquiv k),
      hcomp, rvEnt_pair_eq_add_condEnt hμ, ih hk', Fin.sum_univ_castSucc]
    rfl

/-- **Binary Coordinate Chain Rule:**
For any `X : Ω → (Fin n → Bool)`, `H(X) = ∑ i : Fin n, H(X_i | X_{<i})`. -/
theorem rvEnt_fin_bool_eq_sum_condEnt {Ω : Type*} [Fintype Ω] {n : ℕ} {μ : Ω → ℝ}
    (hμ : IsProbDist μ) (X : Ω → (Fin n → Bool)) :
    rvEnt μ X =
      ∑ i : Fin n, condEnt μ (fun ω => X ω i) (fun ω => takeVec i.1 i.2.le (X ω)) := by
  have h := rvEnt_takeVec_eq_sum hμ X n le_rfl
  have htake : (fun ω => takeVec n le_rfl (X ω)) = X := by
    funext ω i; rfl
  rw [htake] at h
  exact h

/-! ## 4. Independent Union Entropy Bound via `boppana_ineq` -/

private lemma law_prodDist_pair {α β γ δ : Type*} [Fintype α] [Fintype β]
    [DecidableEq γ] [DecidableEq δ] (μ : α → ℝ) (ν : β → ℝ)
    (Y₁ : α → γ) (Y₂ : β → δ) (c : γ) (d : δ) :
    law (prodDist μ ν) (fun p => (Y₁ p.1, Y₂ p.2)) (c, d) = law μ Y₁ c * law ν Y₂ d := by
  unfold law prodDist
  rw [Finset.sum_mul_sum]
  have hfilt : Finset.univ.filter (fun p : α × β => (Y₁ p.1, Y₂ p.2) = (c, d)) =
      (Finset.univ.filter (fun x : α => Y₁ x = c)) ×ˢ
        (Finset.univ.filter (fun y : β => Y₂ y = d)) := by
    ext ⟨x, y⟩
    simp [Prod.mk.injEq]
  rw [hfilt, Finset.sum_product]

private lemma law_prodDist_or_false {n : ℕ} (μ : (Fin n → Bool) → ℝ) (i : Fin n)
    (a b : Fin i.1 → Bool) :
    law (prodDist μ μ)
      (fun p => (p.1 i || p.2 i, (takeVec i.1 i.2.le p.1, takeVec i.1 i.2.le p.2)))
      (false, (a, b)) =
      law μ (fun x => (x i, takeVec i.1 i.2.le x)) (false, a) *
        law μ (fun x => (x i, takeVec i.1 i.2.le x)) (false, b) := by
  unfold law prodDist
  rw [Finset.sum_mul_sum]
  have hfilt :
      Finset.univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) =>
        (p.1 i || p.2 i, (takeVec i.1 i.2.le p.1, takeVec i.1 i.2.le p.2)) = (false, (a, b))) =
      (Finset.univ.filter (fun x : Fin n → Bool => (x i, takeVec i.1 i.2.le x) = (false, a))) ×ˢ
        (Finset.univ.filter (fun y : Fin n → Bool => (y i, takeVec i.1 i.2.le y) = (false, b))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.mk.injEq,
      Bool.or_eq_false_iff]
    tauto
  rw [hfilt, Finset.sum_product]

/-- **Golden-Ratio Union Entropy Inequality (Boppana 2023 / AHS 2022):**
For any distribution `μ` on `Fin n → Bool` and independent copies `A, B ~ μ`,
```
  ∑ i : Fin n, φ * (1 - P(A_i = true)) * H(A_i | A_{<i}) ≤ H(A ∨ B).
```
-/
theorem rvEnt_or_ge_sum_phi_condEnt {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hμ : IsProbDist μ) :
    ∑ i : Fin n, phi * (1 - law μ (fun x => x i) true) *
        condEnt μ (fun x => x i) (takeVec i.1 i.2.le) ≤
      rvEnt (prodDist μ μ) (fun p => fun i => p.1 i || p.2 i) := by
  have hμ2 : IsProbDist (prodDist μ μ) := isProbDist_prodDist hμ hμ
  rw [rvEnt_fin_bool_eq_sum_condEnt hμ2]
  refine Finset.sum_le_sum fun i _ => ?_
  let T : (Fin n → Bool) → (Fin i.1 → Bool) := takeVec i.1 i.2.le
  let Xi : (Fin n → Bool) → Bool := fun x => x i
  let orPrefix : (Fin i.1 → Bool) × (Fin i.1 → Bool) → (Fin i.1 → Bool) :=
    fun ab j => ab.1 j || ab.2 j
  -- Step 1: Conditioning reduces entropy: H(C_i | A_{<i}, B_{<i}) ≤ H(C_i | C_{<i})
  have hcomp_eq :
      (fun p : (Fin n → Bool) × (Fin n → Bool) => takeVec i.1 i.2.le (fun j => p.1 j || p.2 j)) =
        orPrefix ∘ (fun p => (T p.1, T p.2)) := by
    funext p j; rfl
  have hdata :
      condEnt (prodDist μ μ) (fun p => p.1 i || p.2 i) (fun p => (T p.1, T p.2)) ≤
        condEnt (prodDist μ μ) (fun p => p.1 i || p.2 i)
          (fun p => takeVec i.1 i.2.le (fun j => p.1 j || p.2 j)) := by
    rw [hcomp_eq]
    exact condEnt_le_condEnt_comp hμ2 _ _ orPrefix
  -- Step 2: Apply Boppana's inequality pointwise to conditional probabilities u(a) = P(A_i = false | A_{<i} = a)
  let u : (Fin i.1 → Bool) → ℝ := fun a => condLaw μ Xi T a false
  have hpoint : ∀ a b : Fin i.1 → Bool,
      law μ T a * law μ T b * (cPhi * (u a * binEnt (u b) + u b * binEnt (u a))) ≤
        law (prodDist μ μ) (fun p => (T p.1, T p.2)) (a, b) *
          ent (condLaw (prodDist μ μ) (fun p => p.1 i || p.2 i) (fun p => (T p.1, T p.2)) (a, b)) := by
    intro a b
    have hlaw_ab :
        law (prodDist μ μ) (fun p => (T p.1, T p.2)) (a, b) = law μ T a * law μ T b :=
      law_prodDist_pair μ μ T T a b
    rw [hlaw_ab]
    by_cases hab : law μ T a * law μ T b = 0
    · simp [hab]
    · have ha_ne : law μ T a ≠ 0 := left_ne_zero_of_mul hab
      have hb_ne : law μ T b ≠ 0 := right_ne_zero_of_mul hab
      have hab_pos : 0 < law μ T a * law μ T b :=
        mul_pos (lt_of_le_of_ne (law_nonneg hμ T a) ha_ne.symm)
          (lt_of_le_of_ne (law_nonneg hμ T b) hb_ne.symm)
      have hlaw_ab_ne : law (prodDist μ μ) (fun p => (T p.1, T p.2)) (a, b) ≠ 0 := by
        rwa [hlaw_ab]
      have hent_eq :
          ent (condLaw (prodDist μ μ) (fun p => p.1 i || p.2 i) (fun p => (T p.1, T p.2)) (a, b)) =
            binEnt (u a * u b) := by
        rw [ent_bool (isProbDist_condLaw hμ2 _ _ hlaw_ab_ne)]
        congr 1
        dsimp only [u]
        unfold condLaw
        simp only [hlaw_ab_ne, ha_ne, hb_ne, ↓reduceIte]
        rw [hlaw_ab, law_prodDist_or_false μ i a b]
        dsimp only [Xi, T]
        ring
      rw [hent_eq]
      have hbopp := boppana_ineq
        (condLaw_nonneg hμ Xi T a false) (condLaw_le_one hμ Xi T a false)
        (condLaw_nonneg hμ Xi T b false) (condLaw_le_one hμ Xi T b false)
      exact mul_le_mul_of_nonneg_left hbopp hab_pos.le
  -- Step 3: Sum pointwise inequality over all pairs (a, b)
  have hsum_ab :
      ∑ ab : (Fin i.1 → Bool) × (Fin i.1 → Bool),
        law μ T ab.1 * law μ T ab.2 * (cPhi * (u ab.1 * binEnt (u ab.2) + u ab.2 * binEnt (u ab.1))) ≤
      condEnt (prodDist μ μ) (fun p => p.1 i || p.2 i) (fun p => (T p.1, T p.2)) :=
    Finset.sum_le_sum fun ab _ => hpoint ab.1 ab.2
  -- Evaluate the summed LHS using independence factorization
  have hEu : ∑ a : Fin i.1 → Bool, law μ T a * u a = 1 - law μ Xi true := by
    have h1 : ∀ a, law μ T a * u a = law μ (fun x => (Xi x, T x)) (false, a) :=
      fun a => law_mul_condLaw hμ Xi T a false
    simp_rw [h1]
    have h2 : ∑ a : Fin i.1 → Bool, law μ (fun x => (Xi x, T x)) (false, a) = law μ Xi false := by
      unfold law
      have hsub : ∀ a : Fin i.1 → Bool,
          Finset.univ.filter (fun x : Fin n → Bool => (Xi x, T x) = (false, a)) =
            (Finset.univ.filter (fun x : Fin n → Bool => Xi x = false)).filter (fun x => T x = a) := by
        intro a; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      simp_rw [hsub]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [h2]
    have hprob := (isProbDist_law hμ Xi).sum_eq_one
    rw [Fintype.sum_bool] at hprob
    linarith
  have hEH : ∑ a : Fin i.1 → Bool, law μ T a * binEnt (u a) = condEnt μ Xi T := by
    unfold condEnt
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : law μ T a = 0
    · simp [ha]
    · rw [ent_bool (isProbDist_condLaw hμ Xi T ha)]
  have hlhs_eval :
      ∑ ab : (Fin i.1 → Bool) × (Fin i.1 → Bool),
        law μ T ab.1 * law μ T ab.2 * (cPhi * (u ab.1 * binEnt (u ab.2) + u ab.2 * binEnt (u ab.1))) =
      phi * (1 - law μ Xi true) * condEnt μ Xi T := by
    rw [Fintype.sum_prod_type]
    have hrew : ∀ a b : Fin i.1 → Bool,
        law μ T a * law μ T b * (cPhi * (u a * binEnt (u b) + u b * binEnt (u a))) =
          cPhi * ((law μ T a * u a) * (law μ T b * binEnt (u b)) +
            (law μ T a * binEnt (u a)) * (law μ T b * u b)) := by
      intro a b; ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hEu, hEH]
    calc
      cPhi * ((1 - law μ Xi true) * condEnt μ Xi T + condEnt μ Xi T * (1 - law μ Xi true))
          = (2 * cPhi) * (1 - law μ Xi true) * condEnt μ Xi T := by ring
      _ = phi * (1 - law μ Xi true) * condEnt μ Xi T := by rw [two_mul_cPhi]
  linarith

/-! ## 5. Main Breakthrough Theorem: Frankl's Conjecture with Threshold `(3 - √5) / 2` -/

/-- **Gilmer–Alweiss–Huang–Sellke–Chase–Lovett–Sawin–Boppana Theorem (2022/2023):**
Every nontrivial finite union-closed family `F` contains an element occurring in at least
`((3 - √5) / 2) * |F| ≈ 0.381966 * |F|` sets of `F`. -/
theorem frankl_golden_ratio_bound {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) :
    HasAbundantElement F ((3 - Real.sqrt 5) / 2) := by
  -- Base case |F| = 1
  by_cases hcard1 : F.card = 1
  · refine hasAbundantElement_mono ?_ (hasAbundantElement_one_of_card_eq_one hF hcard1)
    have hlt := goldenThreshold_lt_half
    unfold goldenThreshold at hlt
    linarith
  -- General case |F| ≥ 2
  have hcard2 : 2 ≤ F.card := by
    have hpos := hF.card_pos
    omega
  -- Enumerate the nonempty universe U = F.biUnion id via e : Fin n ≃ U
  let U : Finset α := F.biUnion id
  have hUne : U.Nonempty := hF.univ_nonempty
  let n : ℕ := U.card
  have hn_pos : 0 < n := Finset.card_pos.mpr hUne
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let e : Fin n ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  -- Map sets S ∈ F injectively to Boolean indicator vectors on Fin n
  let toVec : Finset α → (Fin n → Bool) := fun S i => decide ((e i : α) ∈ S)
  have hinj : Set.InjOn toVec F := by
    intro A hAF B hBF hEq
    ext a
    by_cases haU : a ∈ U
    · let i : Fin n := e.symm ⟨a, haU⟩
      have hei : (e i : α) = a := by
        simp [i]
      have hcoord := congrFun hEq i
      simp only [toVec, hei, decide_eq_decide] at hcoord
      exact hcoord
    · have haA : a ∉ A := fun h => haU (Finset.mem_biUnion.mpr ⟨A, hAF, h⟩)
      have haB : a ∉ B := fun h => haU (Finset.mem_biUnion.mpr ⟨B, hBF, h⟩)
      exact ⟨fun h => (haA h).elim, fun h => (haB h).elim⟩
  let G : Finset (Fin n → Bool) := F.image toVec
  have hGcard : G.card = F.card := Finset.card_image_of_injOn hinj
  have hGne : G.Nonempty := Finset.card_pos.mp (by omega)
  have hG_or : ∀ x ∈ G, ∀ y ∈ G, (fun i => x i || y i) ∈ G := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨A, hAF, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨B, hBF, rfl⟩
    refine Finset.mem_image.mpr ⟨A ∪ B, hF.unionClosed A hAF B hBF, ?_⟩
    funext i
    simp [toVec]
  let μ : (Fin n → Bool) → ℝ := uniformDist G
  have hμ : IsProbDist μ := isProbDist_uniformDist hGne
  -- Relate coordinate marginals of μ to element frequencies in F
  have hlaw_freq : ∀ i : Fin n, law μ (fun x => x i) true = freq F (e i : α) := by
    intro i
    unfold law μ uniformDist freq
    have hfilt_eq :
        Finset.univ.filter (fun x : Fin n → Bool => x i = true) ∩ G =
          G.filter (fun x => x i = true) := by
      ext x; simp [and_comm]
    have hsum :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
          (if x ∈ G then 1 / (G.card : ℝ) else 0) =
        ((G.filter (fun x => x i = true)).card : ℝ) / (G.card : ℝ) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun x : Fin n → Bool => x i = true)).filter (fun x => x ∈ G) =
          G.filter (fun x => x i = true) := by
        ext x; simp [and_comm]
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum, hGcard]
    congr 1
    -- Biject F.filter ((e i : α) ∈ ·) with G.filter (· i = true) via toVec
    have himg : (F.filter (fun S => (e i : α) ∈ S)).image toVec =
        G.filter (fun x => x i = true) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, G]
      constructor
      · rintro ⟨S, ⟨hSF, hiS⟩, rfl⟩
        exact ⟨⟨S, hSF, rfl⟩, by simp [toVec, hiS]⟩
      · rintro ⟨⟨S, hSF, rfl⟩, hiS⟩
        refine ⟨S, ⟨hSF, ?_⟩, rfl⟩
        simpa [toVec] using hiS
    rw [← himg]
    exact congrArg (Nat.cast : ℕ → ℝ)
      (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ F)))
  -- Proof by contradiction: assume every element has frequency < (3 - √5) / 2
  by_contra hno
  rw [hasAbundantElement_iff_freq hF.nonempty] at hno
  push Not at hno
  let pMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => law μ (fun x => x i) true)
  have hpMax_lt : pMax < goldenThreshold := by
    rw [Finset.sup'_lt_iff]
    intro i _
    rw [hlaw_freq i]
    exact hno (e i : α)
  have hpMax_ge : ∀ i : Fin n, law μ (fun x => x i) true ≤ pMax :=
    fun i => Finset.le_sup' (f := fun j : Fin n => law μ (fun x => x j) true) (Finset.mem_univ i)
  have hfactor_gt : 1 < phi * (1 - pMax) := by
    have h1 : 1 - goldenThreshold < 1 - pMax := by linarith
    have h2 : phi * (1 - goldenThreshold) < phi * (1 - pMax) :=
      mul_lt_mul_of_pos_left h1 phi_pos
    linarith [phi_mul_one_sub_goldenThreshold]
  -- Upper bound H(A ∨ B) ≤ log |G|
  have hupper : rvEnt (prodDist μ μ) (fun p => fun i => p.1 i || p.2 i) ≤ Real.log G.card := by
    refine rvEnt_le_log_card (isProbDist_prodDist hμ hμ) _ hGne ?_
    intro p hp
    unfold prodDist μ uniformDist at hp
    have hxG : p.1 ∈ G := by
      by_contra h
      simp [h] at hp
    have hyG : p.2 ∈ G := by
      by_contra h
      simp [h] at hp
    exact hG_or p.1 hxG p.2 hyG
  -- Lower bound H(A ∨ B) ≥ φ (1 - pMax) H(A) = φ (1 - pMax) log |G|
  have hlower : phi * (1 - pMax) * Real.log G.card ≤
      rvEnt (prodDist μ μ) (fun p => fun i => p.1 i || p.2 i) := by
    have hchain : ∑ i : Fin n, condEnt μ (fun x => x i) (takeVec i.1 i.2.le) = Real.log G.card := by
      have h := rvEnt_fin_bool_eq_sum_condEnt hμ (id : (Fin n → Bool) → (Fin n → Bool))
      rw [rvEnt_id, ent_uniformDist hGne] at h
      exact h.symm
    calc
      phi * (1 - pMax) * Real.log G.card
          = ∑ i : Fin n, phi * (1 - pMax) * condEnt μ (fun x => x i) (takeVec i.1 i.2.le) := by
            rw [← Finset.mul_sum, hchain]
      _ ≤ ∑ i : Fin n, phi * (1 - law μ (fun x => x i) true) *
            condEnt μ (fun x => x i) (takeVec i.1 i.2.le) := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (condEnt_nonneg hμ _ _)
            exact mul_le_mul_of_nonneg_left (by linarith [hpMax_ge i]) phi_pos.le
      _ ≤ rvEnt (prodDist μ μ) (fun p => fun i => p.1 i || p.2 i) :=
            rvEnt_or_ge_sum_phi_condEnt hμ
  -- Strict contradiction since log |G| > 0
  have hlog_pos : 0 < Real.log G.card := by
    apply Real.log_pos
    have : (1 : ℝ) < (G.card : ℝ) := by
      rw [hGcard]
      exact_mod_cast (by omega : 1 < F.card)
    exact this
  have hstrict : Real.log G.card < phi * (1 - pMax) * Real.log G.card := by
    calc Real.log G.card = 1 * Real.log G.card := (one_mul _).symm
      _ < phi * (1 - pMax) * Real.log G.card := mul_lt_mul_of_pos_right hfactor_gt hlog_pos
  linarith

/-- Explicit 38% rational corollary of `frankl_golden_ratio_bound`. -/
theorem frankl_bound_38_percent {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) :
    HasAbundantElement F (38 / 100) := by
  refine hasAbundantElement_mono ?_ (frankl_golden_ratio_bound hF)
  have h5 : Real.sqrt 5 < 56 / 25 := by
    have hsq : (5 : ℝ) < (56 / 25 : ℝ) ^ 2 := by norm_num
    have := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by norm_num)] at this
  linarith

/-- Explicit `0.3819` rational corollary of `frankl_golden_ratio_bound`. -/
theorem frankl_bound_3819 {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) :
    HasAbundantElement F (3819 / 10000) := by
  refine hasAbundantElement_mono ?_ (frankl_golden_ratio_bound hF)
  have h5 : Real.sqrt 5 < 22362 / 10000 := by
    have hsq : (5 : ℝ) < (22362 / 10000 : ℝ) ^ 2 := by norm_num
    have := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by norm_num)] at this
  linarith

end FranklUnionClosed
