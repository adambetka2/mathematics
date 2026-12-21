module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Computational Complexity and Threshold Theory of the DP Color Function Threshold `N(G)`

Self-contained Lean 4.32 `module` package formalizing the threshold theory and computational
complexity of the DP color function threshold
`N(G) = inf { Q₀ : ℕ | ∀ q ≥ Q₀, P_DP(G, q) = P(G, q) }`.

(See the companion bridge `dp_threshold_bridge.lean` for the direct instantiation on
`DPUndecidability.presGraph (extendPres R g)` proving `N(G) < ∞` is `Π₁⁰`-hard and `N_<(G)` has
Busy-Beaver / uncomputable growth.)

## Main Unconditional Theorems (`namespace DPThreshold`)

1. **Abstract Dichotomy & Busy-Beaver Uncomputability (`ltThreshold_bound_decides_of_dichotomy`,
   `firstDrop_bound_decides_of_dichotomy`)**:
   For any graph family realizing a dichotomy between `EventuallyLtChrom` and an explicit
   Branch-2 equality bound `Q₂`, ANY function `B(|V|)` upper-bounding `ltThreshold` (or even
   the first strict drop `firstDropAfter · Q₂`) yields a single-point finite decision test for
   the underlying predicate.
2. **Exact Inclusion–Exclusion & Chromatic Polynomial Representation (`dpCount_eq_sum_powerset`,
   `chromCount_eq_chromPoly`, `chromPoly_natDegree_le`)**:
   Every finite simple graph `G` has a real chromatic polynomial `chromPoly G` of degree `≤ |V|`
   evaluating to `chromCount G q` at every `q : ℕ`.
3. **Cone-Join Effective Threshold & Unique Extremal Cover Rigidity (`coneJoin_dpCount_rigidity`,
   `coneJoin_eqThreshold_le`, `coneJoin_eqThreshold_lt_top`)**:
   For EVERY finite simple graph `G` on `n` vertices and `E` edges, the cone join `G ∨ K₁`
   satisfies
   - `chromCount (coneJoin G) q < dpCount σ` for every non-canonical-gauge cover `σ` and every
     `q > 2^(|E(coneJoin G)|) * n`,
   - `eqThreshold (coneJoin G) ≤ 2^(|E(coneJoin G)|) * n + 1 < ⊤`,
   - `dpMin (coneJoin G) q = q * chromCount G (q - 1)` for all `q ≥ eqThreshold (coneJoin G)`.
4. **#P-Hardness Polynomial-Interpolation Reduction Above `N(H)` (`coneJoin_reconstructs_chromPoly`,
   `coneJoin_reconstructs_chrom_at_three`)**:
   Evaluating `P_DP(G ∨ K₁, m)` at ANY `|V(G)| + 1` distinct integers `m ≥ N(G ∨ K₁) + 1`
   uniquely reconstructs the entire chromatic polynomial `chromPoly G` (and in particular the
   #P-complete quantity `chromCount G 3` and the chromatic number `χ(G)`).
5. **Unbounded Finite Threshold Family at Constant Chromatic Number `χ = 3`
   (`unbounded_finite_eqThreshold_chi3`)**:
   For every `k ≥ 2`, the explicit cone-join complete bipartite graph
   `G_k = K_{k, (k+1)^k} ∨ K₁` satisfies:
   - `0 < chromCount G_k q` for all `q ≥ 3` (`χ(G_k) ≤ 3`),
   - `dpMin G_k (k + 1) = 0` (explicit cyclic-shift cover with zero proper colorings),
   - `eqThreshold G_k < ⊤` AND `(k + 2 : ℕ∞) ≤ eqThreshold G_k`!
6. **Exact Zero Threshold for Complete Graphs (`eqThreshold_complete_eq_zero`)**:
   For every `n : ℕ` and `q : ℕ`, `dpMin (⊤ : SimpleGraph (Fin n)) q = chromCount ⊤ q`, so
   `eqThreshold (⊤ : SimpleGraph (Fin n)) = 0`.
-/

@[expose] public section
set_option autoImplicit false

namespace DPThreshold

open Finset SimpleGraph Polynomial
open scoped Classical

noncomputable section

/-! ## Section 1: Covers, Gauge Transformations, and DP / Chromatic Counts -/

/-- A `q`-fold DP-cover (correspondence assignment) on a simple graph `G`. -/
structure Cover {V : Type*} (G : SimpleGraph V) (q : ℕ) where
  trans : ∀ {u v : V}, G.Adj u v → Equiv.Perm (Fin q)
  rev : ∀ {u v : V} (h : G.Adj u v), trans h.symm = (trans h)⁻¹

theorem Cover.ext {V : Type*} {G : SimpleGraph V} {q : ℕ} {σ₁ σ₂ : Cover G q}
    (h : ∀ {u v : V} (hadj : G.Adj u v), σ₁.trans hadj = σ₂.trans hadj) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; congr 1
  funext u v hadj; exact h hadj

/-- The canonical (identity) `q`-cover whose proper colorings are ordinary proper `q`-colorings. -/
def canonicalCover {V : Type*} (G : SimpleGraph V) (q : ℕ) : Cover G q where
  trans _ := 1
  rev _ := inv_one.symm

/-- Proper coloring of `G` with respect to a `q`-cover `σ`. -/
def Proper {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ : Cover G q) (c : V → Fin q) : Prop :=
  ∀ {u v : V} (h : G.Adj u v), σ.trans h (c u) ≠ c v

/-- Number of proper `σ`-colorings of `G`. -/
def dpCount {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ : Cover G q) : ℕ :=
  Nat.card { c : V → Fin q // Proper σ c }

/-- Ordinary chromatic count `P(G, q)`. -/
def chromCount {V : Type*} (G : SimpleGraph V) (q : ℕ) : ℕ :=
  dpCount (canonicalCover G q)

/-- DP color function `P_DP(G, q) = min_σ dpCount σ`. -/
def dpMin {V : Type*} (G : SimpleGraph V) (q : ℕ) : ℕ :=
  sInf (Set.range (dpCount (G := G) (q := q)))

theorem dpMin_le {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ : Cover G q) :
    dpMin G q ≤ dpCount σ :=
  Nat.sInf_le ⟨σ, rfl⟩

theorem dpMin_le_chromCount {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    dpMin G q ≤ chromCount G q :=
  dpMin_le (canonicalCover G q)

theorem exists_minimizer {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    ∃ σ : Cover G q, dpCount σ = dpMin G q := by
  have hne : (Set.range (dpCount (G := G) (q := q))).Nonempty :=
    ⟨dpCount (canonicalCover G q), canonicalCover G q, rfl⟩
  exact Nat.sInf_mem hne

/-- An arbitrary partial `q`-fold DP-cover on a simple graph `G` (partial matchings per edge). -/
structure PartialCover {V : Type*} (G : SimpleGraph V) (q : ℕ) where
  matchFun : ∀ {u v : V}, G.Adj u v → Fin q → Option (Fin q)
  symm_match : ∀ {u v : V} (h : G.Adj u v) (a b : Fin q),
    matchFun h a = some b ↔ matchFun h.symm b = some a

def ProperPartial {V : Type*} {G : SimpleGraph V} {q : ℕ}
    (M : PartialCover G q) (c : V → Fin q) : Prop :=
  ∀ {u v : V} (h : G.Adj u v), M.matchFun h (c u) ≠ some (c v)

def dpCountPartial {V : Type*} {G : SimpleGraph V} {q : ℕ} (M : PartialCover G q) : ℕ :=
  Nat.card { c : V → Fin q // ProperPartial M c }

def dpMinPartial {V : Type*} (G : SimpleGraph V) (q : ℕ) : ℕ :=
  sInf (Set.range (dpCountPartial (G := G) (q := q)))

def Cover.toPartial {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ : Cover G q) : PartialCover G q where
  matchFun h a := some (σ.trans h a)
  symm_match h a b := by
    simp only [Option.some.injEq, σ.rev h]
    exact ⟨fun hab => by rw [← hab]; exact (σ.trans h).symm_apply_apply a,
           fun hba => by rw [← hba]; exact (σ.trans h).apply_symm_apply b⟩

private lemma extend_partial_perm {q : ℕ} (f : Fin q → Option (Fin q))
    (hinj : ∀ a b c, f a = some c → f b = some c → a = b) :
    ∃ π : Equiv.Perm (Fin q), ∀ a b, f a = some b → π a = b := by
  let dom : Finset (Fin q) := Finset.univ.filter (fun a => (f a).isSome)
  let rng : Finset (Fin q) := Finset.univ.filter (fun b => ∃ a, f a = some b)
  have hcard : dom.card = rng.card := by
    refine Finset.card_bij (fun a ha => (f a).get (mem_filter.mp ha).2) ?_ ?_ ?_
    · intro a ha
      simp only [rng, mem_filter, mem_univ, true_and]
      exact ⟨a, (Option.some_get (mem_filter.mp ha).2).symm⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Option.some_get (mem_filter.mp ha₁).2).symm
      have h2 := (Option.some_get (mem_filter.mp ha₂).2).symm
      rw [← heq] at h2
      exact hinj a₁ a₂ _ h1 h2
    · intro b hb
      obtain ⟨a, ha⟩ := (mem_filter.mp hb).2
      exact ⟨a, mem_filter.mpr ⟨mem_univ a, by simp [ha]⟩, by simp [ha]⟩
  have heq_card : Fintype.card {a : Fin q // a ∉ dom} = Fintype.card {b : Fin q // b ∉ rng} := by
    have h1 : Fintype.card {a : Fin q // a ∉ dom} = (Finset.univ \ dom).card := by
      rw [Fintype.card_subtype]; congr 1; ext a; simp
    have h2 : Fintype.card {b : Fin q // b ∉ rng} = (Finset.univ \ rng).card := by
      rw [Fintype.card_subtype]; congr 1; ext b; simp
    rw [h1, h2, Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ dom),
        Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ rng), hcard]
  obtain ⟨eRem⟩ := Fintype.card_eq.mp heq_card
  let toFun (a : Fin q) : Fin q :=
    if h : a ∈ dom then (f a).get (mem_filter.mp h).2 else (eRem ⟨a, h⟩).val
  have hto_inj : Function.Injective toFun := by
    intro a₁ a₂ heq
    unfold toFun at heq
    by_cases h1 : a₁ ∈ dom <;> by_cases h2 : a₂ ∈ dom
    · simp only [h1, h2, ↓reduceDIte] at heq
      have e1 := (Option.some_get (mem_filter.mp h1).2).symm
      have e2 := (Option.some_get (mem_filter.mp h2).2).symm
      rw [← heq] at e2
      exact hinj a₁ a₂ _ e1 e2
    · simp only [h1, h2, ↓reduceDIte] at heq
      exfalso
      have hmem : (eRem ⟨a₂, h2⟩).val ∈ rng := by
        rw [← heq]
        exact mem_filter.mpr ⟨mem_univ _, ⟨a₁, (Option.some_get (mem_filter.mp h1).2).symm⟩⟩
      exact (eRem ⟨a₂, h2⟩).property hmem
    · simp only [h1, h2, ↓reduceDIte] at heq
      exfalso
      have hmem : (eRem ⟨a₁, h1⟩).val ∈ rng := by
        rw [heq]
        exact mem_filter.mpr ⟨mem_univ _, ⟨a₂, (Option.some_get (mem_filter.mp h2).2).symm⟩⟩
      exact (eRem ⟨a₁, h1⟩).property hmem
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eRem.injective (Subtype.ext heq))
  refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hto_inj), ?_⟩
  intro a b hab
  change toFun a = b
  have ha : a ∈ dom := mem_filter.mpr ⟨mem_univ a, by simp [hab]⟩
  simp only [toFun, ha, ↓reduceDIte]
  simp [hab]

/-- **Partial-Cover Completion Invariance (`dpMinPartial_eq_dpMin`)**:
minimizing over arbitrary partial matchings yields the exact same DP color function `dpMin G q`. -/
theorem dpMinPartial_eq_dpMin {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (q : ℕ) :
    dpMinPartial G q = dpMin G q := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_minimizer G q
    rw [← hσ]
    have hcount : dpCountPartial σ.toPartial = dpCount σ := by
      unfold dpCountPartial dpCount
      refine Nat.card_congr
        { toFun := fun ⟨c, hc⟩ => ⟨c, fun h hm => hc h (by simp [Cover.toPartial, hm])⟩
          invFun := fun ⟨c, hc⟩ => ⟨c, fun h hm => hc h (Option.some.inj (by simpa [Cover.toPartial] using hm))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [← hcount]
    exact Nat.sInf_le ⟨σ.toPartial, rfl⟩
  · have hne : (Set.range (dpCountPartial (G := G) (q := q))).Nonempty :=
      ⟨dpCountPartial (canonicalCover G q).toPartial, (canonicalCover G q).toPartial, rfl⟩
    obtain ⟨M, hM⟩ := Nat.sInf_mem hne
    unfold dpMinPartial
    rw [← hM]
    have hper : ∀ (u v : V) (h : G.Adj u v), u < v →
        ∃ π : Equiv.Perm (Fin q), ∀ a b, M.matchFun h a = some b → π a = b := by
      intro u v h _
      refine extend_partial_perm (M.matchFun h) fun a b c ha hb => ?_
      have ha' := (M.symm_match h a c).mp ha
      have hb' := (M.symm_match h b c).mp hb
      exact Option.some.inj (ha'.symm.trans hb')
    choose πExt hπExt using hper
    let σ : Cover G q :=
      { trans := fun {u v} h =>
          if hlt : u < v then πExt u v h hlt
          else (πExt v u h.symm (lt_of_le_of_ne (not_lt.mp hlt) (G.ne_of_adj h).symm))⁻¹
        rev := fun {u v} h => by
          by_cases hlt : u < v
          · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hlt)
            simp [hlt, hnot]
          · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) (G.ne_of_adj h).symm
            simp [hlt, hgt] }
    have hle : dpCount σ ≤ dpCountPartial M := by
      unfold dpCount dpCountPartial
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_le_of_injective
        (fun x : {c // Proper σ c} =>
          (⟨x.1, fun {u v} h hm => ?_⟩ : {c // ProperPartial M c}))
        (fun x y h => Subtype.ext (congrArg (fun z : {c // ProperPartial M c} => z.1) h))
      apply x.2 h
      by_cases hlt : u < v
      · simp only [σ, hlt, ↓reduceDIte]
        exact hπExt u v h hlt (x.1 u) (x.1 v) hm
      · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) (G.ne_of_adj h).symm
        simp only [σ, hlt, ↓reduceDIte]
        have hm' := (M.symm_match h (x.1 u) (x.1 v)).mp hm
        have hfw := hπExt v u h.symm hgt (x.1 v) (x.1 u) hm'
        rw [← hfw, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact (dpMin_le σ).trans hle

/-- Vertex gauge transformation of a cover `σ` by `g : V → Perm (Fin q)`. -/
def gaugeTransform {V : Type*} {G : SimpleGraph V} {q : ℕ}
    (σ : Cover G q) (g : V → Equiv.Perm (Fin q)) : Cover G q where
  trans {u v} h := g v * σ.trans h * (g u)⁻¹
  rev {u v} h := by rw [σ.rev h]; group

/-- Two covers are gauge-equivalent if one is a vertex gauge transformation of the other. -/
def GaugeEquiv {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ₁ σ₂ : Cover G q) : Prop :=
  ∃ g : V → Equiv.Perm (Fin q), gaugeTransform σ₁ g = σ₂

/-- **Gauge Invariance of `dpCount`**: vertex relabelings preserve the number of proper colorings. -/
theorem dpCount_gaugeTransform {V : Type*} {G : SimpleGraph V} {q : ℕ}
    (σ : Cover G q) (g : V → Equiv.Perm (Fin q)) :
    dpCount (gaugeTransform σ g) = dpCount σ := by
  unfold dpCount
  refine Nat.card_congr
    { toFun := fun ⟨c, hc⟩ => ⟨fun v => (g v)⁻¹ (c v), fun {u v} h heq => by
        have hbad := hc h
        apply hbad
        change (g v * σ.trans h * (g u)⁻¹) (c u) = c v
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        dsimp only at heq
        rw [heq, Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
      invFun := fun ⟨c, hc⟩ => ⟨fun v => g v (c v), fun {u v} h heq => by
        have hbad := hc h
        apply hbad
        change (g v * σ.trans h * (g u)⁻¹) (g u (c u)) = g v (c v) at heq
        simp only [Equiv.Perm.coe_mul, Function.comp_apply] at heq
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at heq
        exact (g v).injective heq⟩
      left_inv := fun ⟨c, _⟩ => by
        apply Subtype.ext; funext v; simp [Equiv.Perm.inv_def]
      right_inv := fun ⟨c, _⟩ => by
        apply Subtype.ext; funext v; simp [Equiv.Perm.inv_def] }

/-! ## Section 2: Threshold Definitions & Abstract Busy-Beaver Dichotomy -/

/-- Eventual equality with the chromatic polynomial. -/
def EventuallyEqChrom {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ Q₀ : ℕ, ∀ q, Q₀ ≤ q → dpMin G q = chromCount G q

/-- Eventual strict separation below the chromatic polynomial. -/
def EventuallyLtChrom {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ Q₀ : ℕ, ∀ q, Q₀ ≤ q → dpMin G q < chromCount G q

/-- Eventual polynomiality of `dpMin G`. -/
def EventuallyPolynomial {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ Q₀ : ℕ, ∃ P : Polynomial ℝ, ∀ q, Q₀ ≤ q → (dpMin G q : ℝ) = P.eval (q : ℝ)

/-- Exact equality threshold `N(G) = inf { Q₀ | ∀ q ≥ Q₀, P_DP(G, q) = P(G, q) }`. -/
def eqThreshold {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  if h : EventuallyEqChrom G then (Nat.find h : ℕ∞) else ⊤

/-- Exact strict-separation threshold `N_<(G) = inf { Q₀ | ∀ q ≥ Q₀, P_DP(G, q) < P(G, q) }`. -/
def ltThreshold {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  if h : EventuallyLtChrom G then (Nat.find h : ℕ∞) else ⊤

/-- Exact polynomiality threshold `N_poly(G)`. -/
def polyThreshold {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  if h : EventuallyPolynomial G then (Nat.find h : ℕ∞) else ⊤

/-- First palette size `q ≥ Q₀` where `P_DP(G, q) < P(G, q)`. -/
def firstDropAfter {V : Type*} (G : SimpleGraph V) (Q₀ : ℕ) : ℕ∞ :=
  if h : ∃ q : ℕ, Q₀ ≤ q ∧ dpMin G q < chromCount G q then (Nat.find h : ℕ∞) else ⊤

theorem eqThreshold_lt_top_iff {V : Type*} (G : SimpleGraph V) :
    eqThreshold G < ⊤ ↔ EventuallyEqChrom G := by
  unfold eqThreshold
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => WithTop.coe_lt_top _⟩
  · exact ⟨fun hlt => False.elim (lt_irrefl _ hlt), fun he => False.elim (h he)⟩

theorem eqThreshold_le_of_forall {V : Type*} (G : SimpleGraph V) (Q₀ : ℕ)
    (hQ : ∀ q, Q₀ ≤ q → dpMin G q = chromCount G q) :
    eqThreshold G ≤ (Q₀ : ℕ∞) := by
  have h : EventuallyEqChrom G := ⟨Q₀, hQ⟩
  unfold eqThreshold
  simp only [h, ↓reduceDIte]
  exact_mod_cast Nat.find_min' h hQ

theorem dpMin_eq_chrom_of_eqThreshold_le {V : Type*} (G : SimpleGraph V)
    {q : ℕ} (hq : eqThreshold G ≤ (q : ℕ∞)) :
    dpMin G q = chromCount G q := by
  have hfin : EventuallyEqChrom G := by
    rw [← eqThreshold_lt_top_iff]
    exact lt_of_le_of_lt hq (WithTop.coe_lt_top q)
  unfold eqThreshold at hq
  simp only [hfin, ↓reduceDIte] at hq
  have hle : Nat.find hfin ≤ q := by exact_mod_cast hq
  exact Nat.find_spec hfin q hle

theorem le_eqThreshold_of_ne {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (hne : dpMin G q ≠ chromCount G q) :
    ((q + 1 : ℕ) : ℕ∞) ≤ eqThreshold G := by
  unfold eqThreshold
  split_ifs with h
  · have hlt : q < Nat.find h := by
      by_contra hge
      push Not at hge
      exact hne (Nat.find_spec h q hge)
    exact_mod_cast hlt
  · exact le_top

theorem dpMin_lt_chrom_of_ltThreshold_le {V : Type*} (G : SimpleGraph V)
    {q : ℕ} (hq : ltThreshold G ≤ (q : ℕ∞)) :
    dpMin G q < chromCount G q := by
  have hfin : EventuallyLtChrom G := by
    by_contra hno
    unfold ltThreshold at hq
    simp only [hno, ↓reduceDIte] at hq
    exact not_lt_of_ge hq (WithTop.coe_lt_top q)
  unfold ltThreshold at hq
  simp only [hfin, ↓reduceDIte] at hq
  have hle : Nat.find hfin ≤ q := by exact_mod_cast hq
  exact Nat.find_spec hfin q hle

/-- **Abstract Busy-Beaver Uncomputability Principle (`ltThreshold_bound_decides_of_dichotomy`)**:
Given any indexed family of graphs `F i` with a dichotomy between `P i → EventuallyLtChrom (F i)`
and `¬ P i → ∀ q ≥ Q₂ i, dpMin (F i) q = chromCount (F i) q`, ANY bound `B` on `ltThreshold (F i)`
yields a single-point finite decision test `P i ↔ dpMin (F i) q_* < chromCount (F i) q_*`. -/
theorem ltThreshold_bound_decides_of_dichotomy {ι : Type*}
    {V : ι → Type*} (F : ∀ i, SimpleGraph (V i)) (P : ι → Prop)
    (size : ι → ℕ) (Q₂ : ι → ℕ)
    (h1 : ∀ i, P i → EventuallyLtChrom (F i))
    (h2 : ∀ i, ¬ P i → ∀ q, Q₂ i ≤ q → dpMin (F i) q = chromCount (F i) q)
    (B : ℕ → ℕ)
    (hB : ∀ i, EventuallyLtChrom (F i) → ltThreshold (F i) ≤ (B (size i) : ℕ∞)) :
    ∀ i, P i ↔ dpMin (F i) (max (B (size i)) (Q₂ i)) < chromCount (F i) (max (B (size i)) (Q₂ i)) := by
  intro i
  constructor
  · intro hp
    have hlt := h1 i hp
    have hle : ltThreshold (F i) ≤ ((max (B (size i)) (Q₂ i) : ℕ) : ℕ∞) :=
      le_trans (hB i hlt) (by exact_mod_cast le_max_left _ _)
    exact dpMin_lt_chrom_of_ltThreshold_le (F i) hle
  · intro hdrop
    by_contra hnp
    exact (ne_of_lt hdrop) (h2 i hnp _ (le_max_right _ _))

/-- **Abstract No-Bounded-Certification Principle (`firstDrop_bound_decides_of_dichotomy`)**:
Even bounding the FIRST strict drop `firstDropAfter (F i) (Q₂ i)` decides `eqThreshold (F i) < ⊤`
via a bounded check over `[Q₂ i, B (size i)]`. -/
theorem firstDrop_bound_decides_of_dichotomy {ι : Type*}
    {V : ι → Type*} (F : ∀ i, SimpleGraph (V i)) (P : ι → Prop)
    (size : ι → ℕ) (Q₂ : ι → ℕ)
    (h1 : ∀ i, P i → EventuallyLtChrom (F i))
    (h2 : ∀ i, ¬ P i → ∀ q, Q₂ i ≤ q → dpMin (F i) q = chromCount (F i) q)
    (B : ℕ → ℕ)
    (hB : ∀ i, EventuallyLtChrom (F i) → firstDropAfter (F i) (Q₂ i) ≤ (B (size i) : ℕ∞)) :
    ∀ i, eqThreshold (F i) < ⊤ ↔
      ∀ q, Q₂ i ≤ q → q ≤ B (size i) → dpMin (F i) q = chromCount (F i) q := by
  intro i
  rw [eqThreshold_lt_top_iff]
  constructor
  · intro heq
    have hnp : ¬ P i := by
      intro hp
      obtain ⟨M₁, hM₁⟩ := heq
      obtain ⟨M₂, hM₂⟩ := h1 i hp
      exact (ne_of_lt (hM₂ (max M₁ M₂) (le_max_right _ _)))
        (hM₁ (max M₁ M₂) (le_max_left _ _))
    intro q hq _
    exact h2 i hnp q hq
  · intro hall
    have hnp : ¬ P i := by
      intro hp
      have hlt := h1 i hp
      have hbound := hB i hlt
      have hex : ∃ q : ℕ, Q₂ i ≤ q ∧ dpMin (F i) q < chromCount (F i) q := by
        obtain ⟨M, hM⟩ := hlt
        exact ⟨max M (Q₂ i), le_max_right _ _, hM _ (le_max_left _ _)⟩
      unfold firstDropAfter at hbound
      simp only [hex, ↓reduceDIte] at hbound
      have hle : Nat.find hex ≤ B (size i) := by exact_mod_cast hbound
      obtain ⟨hq0, hdrop⟩ := Nat.find_spec hex
      exact (ne_of_lt hdrop) (hall (Nat.find hex) hq0 hle)
    exact ⟨Q₂ i, h2 i hnp⟩

/-! ## Section 3: Spanning Subgraphs, Flat Sections, and Inclusion–Exclusion -/

/-- Spanning subgraph induced by an edge subset `F : Finset (Sym2 V)`. -/
def subGraph {V : Type*} (F : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ F
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma subGraph_adj_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : F ⊆ G.edgeFinset) {u v : V} (h : (subGraph F).Adj u v) : G.Adj u v := by
  have hm := hF h.2
  rw [SimpleGraph.mem_edgeFinset] at hm
  exact hm

lemma subGraph_edgeFinset_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : F ⊆ G.edgeFinset) : (subGraph F).edgeFinset = F := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset]
    change (u ≠ v ∧ s(u, v) ∈ F) ↔ s(u, v) ∈ F
    constructor
    · exact fun h => h.2
    · intro he
      have hadj : G.Adj u v := by
        have hm := hF he
        rw [SimpleGraph.mem_edgeFinset] at hm
        exact hm
      exact ⟨hadj.ne, he⟩

/-- A coloring `c : V → Fin q` is `F`-flat for `σ` if it violates every edge in `F`
(i.e. satisfies the parallel-transport equation `σ(u → v)(c u) = c v` on every edge of `F`). -/
def IsFlatOn {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (σ : Cover G q)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (c : V → Fin q) : Prop :=
  ∀ {u v : V} (h : (subGraph F).Adj u v), σ.trans (subGraph_adj_of_mem hF h) (c u) = c v

/-- Number of `F`-flat colorings `c : V → Fin q`. -/
def flatCount {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (σ : Cover G q)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) : ℕ :=
  Nat.card { c : V → Fin q // IsFlatOn σ hF c }

/-- Edge violation predicate on `Sym2 V` (well-defined by `σ.rev`). -/
def ViolatesEdge {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ : Cover G q)
    (c : V → Fin q) (e : Sym2 V) : Prop :=
  ∃ u v : V, ∃ h : G.Adj u v, e = s(u, v) ∧ σ.trans h (c u) = c v

lemma violatesEdge_iff {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ : Cover G q)
    (c : V → Fin q) {u v : V} (h : G.Adj u v) :
    ViolatesEdge σ c s(u, v) ↔ σ.trans h (c u) = c v := by
  constructor
  · rintro ⟨a, b, hab, heq, htr⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact htr
    · have hrev := σ.rev h
      rw [hrev] at htr
      have h1 := congrArg (σ.trans h) htr
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
      exact h1.symm
  · intro htr; exact ⟨u, v, h, rfl, htr⟩

lemma isFlatOn_iff_subset_bad {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (σ : Cover G q)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (c : V → Fin q) :
    IsFlatOn σ hF c ↔ F ⊆ G.edgeFinset.filter (ViolatesEdge σ c) := by
  constructor
  · intro hfl e he
    have heG : e ∈ G.edgeFinset := hF he
    refine mem_filter.mpr ⟨heG, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      exact (violatesEdge_iff σ c hadj).mpr (hfl ⟨hadj.ne, he⟩)
  · intro hsub u v h
    have he : s(u, v) ∈ G.edgeFinset.filter (ViolatesEdge σ c) := hsub h.2
    exact (violatesEdge_iff σ c (subGraph_adj_of_mem hF h)).mp (mem_filter.mp he).2

lemma proper_iff_bad_empty {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (σ : Cover G q)
    (c : V → Fin q) :
    Proper σ c ↔ G.edgeFinset.filter (ViolatesEdge σ c) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hc e he
    have heG := (mem_filter.mp he).1
    have hviol := (mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      exact hc hadj ((violatesEdge_iff σ c hadj).mp hviol)
  · intro hno u v h heq
    exact hno s(u, v) (mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr h,
      (violatesEdge_iff σ c h).mpr heq⟩)

/-- **Exact Whitney Inclusion–Exclusion for Every DP-Cover**:
`(dpCount σ : ℤ) = ∑ F ∈ G.edgeFinset.powerset, (-1)^|F| * flatCount σ F`. -/
theorem dpCount_eq_sum_powerset {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (σ : Cover G q) :
    (dpCount σ : ℤ) =
      ∑ F ∈ G.edgeFinset.powerset.attach,
        (-1 : ℤ) ^ F.1.card * (flatCount σ (Finset.mem_powerset.mp F.2) : ℤ) := by
  have hflat_card : ∀ F : { F // F ∈ G.edgeFinset.powerset },
      (flatCount σ (Finset.mem_powerset.mp F.2) : ℤ) =
        ∑ c : V → Fin q, if F.1 ⊆ G.edgeFinset.filter (ViolatesEdge σ c) then (1 : ℤ) else 0 := by
    intro F
    unfold flatCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
    congr 2; ext c
    simp only [mem_filter, mem_univ, true_and]
    exact isFlatOn_iff_subset_bad σ (Finset.mem_powerset.mp F.2) c
  simp_rw [hflat_card, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ c : V → Fin q,
      (∑ F ∈ G.edgeFinset.powerset.attach,
          (-1 : ℤ) ^ F.1.card *
            (if F.1 ⊆ G.edgeFinset.filter (ViolatesEdge σ c) then (1 : ℤ) else 0)) =
        if Proper σ c then (1 : ℤ) else 0 := by
    intro c
    let B := G.edgeFinset.filter (ViolatesEdge σ c)
    have hBsub : B ⊆ G.edgeFinset := Finset.filter_subset _ _
    have h1 : (∑ F ∈ G.edgeFinset.powerset.attach,
          (-1 : ℤ) ^ F.1.card * (if F.1 ⊆ B then (1 : ℤ) else 0)) =
        ∑ F ∈ G.edgeFinset.powerset,
          if F ⊆ B then (-1 : ℤ) ^ F.card else 0 := by
      rw [Finset.sum_attach (s := G.edgeFinset.powerset)
        (f := fun F => (-1 : ℤ) ^ F.card * (if F ⊆ B then (1 : ℤ) else 0))]
      refine Finset.sum_congr rfl fun F _ => ?_
      split_ifs <;> simp
    rw [h1, ← Finset.sum_filter]
    have hfilt : G.edgeFinset.powerset.filter (fun F => F ⊆ B) = B.powerset := by
      ext F; simp only [mem_filter, mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hBsub, h⟩⟩
    rw [hfilt]
    have hpow : ∑ F ∈ B.powerset, (-1 : ℤ) ^ F.card = if B = ∅ then 1 else 0 := by
      by_cases hB : B = ∅
      · rw [hB]; simp
      · simp only [hB, ↓reduceIte]
        obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hB
        let B' := B.erase e
        have he' : e ∉ B' := Finset.notMem_erase e B
        have hBeq : insert e B' = B := Finset.insert_erase he
        rw [← hBeq, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · have hpair : ∑ F ∈ B'.powerset, (-1 : ℤ) ^ (insert e F).card =
                -(∑ F ∈ B'.powerset, (-1 : ℤ) ^ F.card) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun F hF => ?_
              have heF : e ∉ F := fun h => he' (Finset.mem_powerset.mp hF h)
              rw [Finset.card_insert_of_notMem heF, pow_succ]
              ring
            rw [hpair]; ring
          · intro F₁ hF₁ F₂ hF₂ hins
            have h1' : e ∉ F₁ := fun h => he' (Finset.mem_powerset.mp hF₁ h)
            have h2' : e ∉ F₂ := fun h => he' (Finset.mem_powerset.mp hF₂ h)
            have := congrArg (fun S => S.erase e) hins
            simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
        · rw [Finset.disjoint_left]
          intro F hF1 hF2
          rcases Finset.mem_image.mp hF2 with ⟨F', _, rfl⟩
          exact he' (Finset.mem_powerset.mp hF1 (Finset.mem_insert_self e F'))
    rw [hpow]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 ((proper_iff_bad_empty σ c).mpr h1))
    · exact False.elim (h1 ((proper_iff_bad_empty σ c).mp h2))
    · rfl
  simp_rw [hinner]
  unfold dpCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- Parallel transport of a cover `σ` along a walk in `subGraph F`. -/
def walkTrans {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (σ : Cover G q)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    ∀ {u v : V}, (subGraph F).Walk u v → Equiv.Perm (Fin q)
  | _, _, .nil => 1
  | _, _, .cons h p => walkTrans σ hF p * σ.trans (subGraph_adj_of_mem hF h)

lemma walkTrans_append {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (σ : Cover G q)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) {u v w : V}
    (p : (subGraph F).Walk u v) (r : (subGraph F).Walk v w) :
    walkTrans σ hF (p.append r) = walkTrans σ hF r * walkTrans σ hF p := by
  induction p with
  | nil => simp [walkTrans]
  | cons h p ih =>
    simp only [SimpleGraph.Walk.cons_append, walkTrans, ih, mul_assoc]

lemma walkTrans_concat {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (σ : Cover G q)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) {u v w : V}
    (p : (subGraph F).Walk u v) (h : (subGraph F).Adj v w) :
    walkTrans σ hF (p.concat h) = σ.trans (subGraph_adj_of_mem hF h) * walkTrans σ hF p := by
  rw [SimpleGraph.Walk.concat_eq_append, walkTrans_append]
  simp [walkTrans]

lemma flat_walkTrans_apply {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (σ : Cover G q)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) {c : V → Fin q}
    (hfl : IsFlatOn σ hF c) {u v : V} (p : (subGraph F).Walk u v) :
    walkTrans σ hF p (c u) = c v := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [walkTrans, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hfl h, ih]

/-- **Universal Upper Bound on `flatCount`**: `flatCount σ F ≤ q ^ compCount F`. -/
theorem flatCount_le_pow_comps {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (σ : Cover G q) {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    flatCount σ hF ≤ q ^ Nat.card (subGraph F).ConnectedComponent := by
  unfold flatCount
  let eval : { c : V → Fin q // IsFlatOn σ hF c } → ((subGraph F).ConnectedComponent → Fin q) :=
    fun ⟨c, _⟩ K => c K.out
  have hinj : Function.Injective eval := by
    rintro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ heq
    apply Subtype.ext; funext v
    let K := (subGraph F).connectedComponentMk v
    have hreach : (subGraph F).Reachable K.out v :=
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq K)
    obtain ⟨p⟩ := hreach
    have h1 := flat_walkTrans_apply σ hF h₁ p
    have h2 := flat_walkTrans_apply σ hF h₂ p
    have hroot : c₁ K.out = c₂ K.out := congrFun heq K
    dsimp only
    rw [← h1, ← h2, hroot]
  have hle := Nat.card_le_card_of_injective eval hinj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin] at hle
  exact hle

/-- **Canonical Exact Formula**: for the canonical cover, `flatCount = q ^ compCount F`. -/
theorem flatCount_canonical {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    flatCount (canonicalCover G q) hF = q ^ Nat.card (subGraph F).ConnectedComponent := by
  apply le_antisymm (flatCount_le_pow_comps (canonicalCover G q) hF)
  unfold flatCount
  let lift : ((subGraph F).ConnectedComponent → Fin q) →
      { c : V → Fin q // IsFlatOn (canonicalCover G q) hF c } :=
    fun f => ⟨fun v => f ((subGraph F).connectedComponentMk v), fun {u v} h => by
      change f ((subGraph F).connectedComponentMk u) = f ((subGraph F).connectedComponentMk v)
      rw [SimpleGraph.ConnectedComponent.sound h.reachable]⟩
  have hinj : Function.Injective lift := by
    intro f₁ f₂ heq
    funext K
    have h1 := congrFun (congrArg Subtype.val heq) K.out
    have hqK : (subGraph F).connectedComponentMk K.out = K := Quot.out_eq K
    dsimp only [lift] at h1
    rw [hqK] at h1
    exact h1
  have hle := Nat.card_le_card_of_injective lift hinj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin] at hle
  exact hle

/-- **Forest Exact Formula**: whenever `subGraph F` is acyclic, `flatCount σ F = q ^ compCount F`. -/
theorem flatCount_of_isAcyclic {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (σ : Cover G q) {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset)
    (hacyc : (subGraph F).IsAcyclic) :
    flatCount σ hF = q ^ Nat.card (subGraph F).ConnectedComponent := by
  apply le_antisymm (flatCount_le_pow_comps σ hF)
  -- Helper: unique path between any two reachable vertices in an acyclic graph
  have huniq : ∀ {a b : V} (p₁ p₂ : (subGraph F).Walk a b), p₁.IsPath → p₂.IsPath → p₁ = p₂ := by
    intro a b p₁ p₂ hp₁ hp₂
    have hreach : (subGraph F).Reachable a b := ⟨p₁⟩
    let K := (subGraph F).connectedComponentMk a
    have haK : a ∈ K.supp := rfl
    have hbK : b ∈ K.supp := (SimpleGraph.ConnectedComponent.sound hreach).symm
    have htree := hacyc.isTree_connectedComponent K
    let f : K.toSimpleGraph →g subGraph F := SimpleGraph.ConnectedComponent.toSimpleGraph_hom K
    let p₁' : K.toSimpleGraph.Walk ⟨a, haK⟩ ⟨b, hbK⟩ := p₁.induce K.supp (fun w hw =>
      (SimpleGraph.ConnectedComponent.sound (p₁.takeUntil w hw).reachable).symm)
    let p₂' : K.toSimpleGraph.Walk ⟨a, haK⟩ ⟨b, hbK⟩ := p₂.induce K.supp (fun w hw =>
      (SimpleGraph.ConnectedComponent.sound (p₂.takeUntil w hw).reachable).symm)
    have hsupp_induce : ∀ {x y : V} (p : (subGraph F).Walk x y)
        (hp : ∀ w ∈ p.support, w ∈ K.supp),
        (p.induce K.supp hp).support.map Subtype.val = p.support := by
      intro x y p hp
      induction p with
      | nil => rfl
      | cons h p ih =>
        simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.support_cons, List.map_cons]
        congr 1
        exact ih _
    have hmap_induce : ∀ {x y : V} (p : (subGraph F).Walk x y)
        (hp : ∀ w ∈ p.support, w ∈ K.supp),
        (p.induce K.supp hp).map f = p := by
      intro x y p hp
      induction p with
      | nil => rfl
      | cons h p ih =>
        change SimpleGraph.Walk.cons h ((p.induce K.supp _).map f) = SimpleGraph.Walk.cons h p
        rw [ih _]
        rfl
    have hpath1 : p₁'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact List.Nodup.of_map Subtype.val ((hsupp_induce p₁ _).symm ▸ hp₁.support_nodup)
    have hpath2 : p₂'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact List.Nodup.of_map Subtype.val ((hsupp_induce p₂ _).symm ▸ hp₂.support_nodup)
    have heq' : p₁' = p₂' := (htree.existsUnique_path ⟨a, haK⟩ ⟨b, hbK⟩).unique hpath1 hpath2
    have hmap := congrArg (SimpleGraph.Walk.map f) heq'
    exact (hmap_induce p₁ _).symm.trans (hmap.trans (hmap_induce p₂ _))
  -- Choose the unique path from each component root `K.out` to `v`
  have hexPath : ∀ v : V, ∃ p : (subGraph F).Walk ((subGraph F).connectedComponentMk v).out v, p.IsPath := by
    intro v
    have hreach : (subGraph F).Reachable ((subGraph F).connectedComponentMk v).out v :=
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
    obtain ⟨w⟩ := hreach
    exact ⟨w.toPath, w.toPath.2⟩
  let rootPath : ∀ v : V, (subGraph F).Walk ((subGraph F).connectedComponentMk v).out v :=
    fun v => Classical.choose (hexPath v)
  have hrootPath_isPath : ∀ v : V, (rootPath v).IsPath :=
    fun v => Classical.choose_spec (hexPath v)
  have hisPath_cast : ∀ {r₁ r₂ v : V} (hr : r₁ = r₂) (p : (subGraph F).Walk r₂ v),
      p.IsPath → (hr.symm ▸ p).IsPath := by
    intro r₁ r₂ v hr p hp; subst hr; exact hp
  have htrans_cast : ∀ {r₁ r₂ v : V} (hr : r₁ = r₂) (p : (subGraph F).Walk r₂ v),
      walkTrans σ hF (hr.symm ▸ p) = walkTrans σ hF p := by
    intro r₁ r₂ v hr p; subst hr; rfl
  -- Transport a root assignment `f : ConnectedComponent → Fin q` along `rootPath`
  let lift : ((subGraph F).ConnectedComponent → Fin q) → { c : V → Fin q // IsFlatOn σ hF c } :=
    fun f => ⟨fun v => walkTrans σ hF (rootPath v) (f ((subGraph F).connectedComponentMk v)),
      fun {u v} h => by
        dsimp only
        have hcomp : (subGraph F).connectedComponentMk u = (subGraph F).connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.sound h.reachable
        let pu := rootPath u
        let pv := rootPath v
        have hpu : pu.IsPath := hrootPath_isPath u
        have hpv : pv.IsPath := hrootPath_isPath v
        have hroot_eq : ((subGraph F).connectedComponentMk u).out =
            ((subGraph F).connectedComponentMk v).out := congrArg Quot.out hcomp
        let pv' : (subGraph F).Walk ((subGraph F).connectedComponentMk u).out v :=
          hroot_eq.symm ▸ pv
        have hpv' : pv'.IsPath := hisPath_cast hroot_eq pv hpv
        have htr_pv : walkTrans σ hF pv' = walkTrans σ hF pv := htrans_cast hroot_eq pv
        change σ.trans (subGraph_adj_of_mem hF h) (walkTrans σ hF pu (f ((subGraph F).connectedComponentMk u))) =
          walkTrans σ hF pv (f ((subGraph F).connectedComponentMk v))
        rw [← htr_pv, ← hcomp]
        by_cases hv : v ∈ pu.support
        · -- `v` lies on `pu`: then `pu = pv'.concat h.symm`
          have htake : pu.takeUntil v hv = pv' :=
            huniq _ _ (hpu.takeUntil hv) hpv'
          have hdrop : pu.dropUntil v hv = SimpleGraph.Walk.cons h.symm .nil :=
            huniq _ _ (hpu.dropUntil hv) (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
              (by simp; exact h.ne.symm))
          have hdecomp : pu = pv'.append (SimpleGraph.Walk.cons h.symm .nil) := by
            rw [← htake, ← hdrop, SimpleGraph.Walk.take_spec]
          change σ.trans (subGraph_adj_of_mem hF h) (walkTrans σ hF pu _) =
            walkTrans σ hF pv' _
          rw [hdecomp, walkTrans_append]
          simp only [walkTrans, one_mul, Equiv.Perm.coe_mul, Function.comp_apply]
          have hrev := σ.rev (subGraph_adj_of_mem hF h)
          change σ.trans (subGraph_adj_of_mem hF h)
            ((σ.trans (subGraph_adj_of_mem hF h).symm) (walkTrans σ hF pv' _)) = _
          rw [hrev, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        · -- `v ∉ pu.support`: then `pv' = pu.concat h`
          have hcat : pu.concat h = pv' := huniq _ _ (hpu.concat hv h) hpv'
          rw [← hcat, walkTrans_concat]
          rfl⟩
  have hinj : Function.Injective lift := by
    intro f₁ f₂ heq
    funext K
    have h1 := congrFun (congrArg Subtype.val heq) K.out
    change walkTrans σ hF (rootPath K.out) (f₁ ((subGraph F).connectedComponentMk K.out)) =
      walkTrans σ hF (rootPath K.out) (f₂ ((subGraph F).connectedComponentMk K.out)) at h1
    have h2 := (walkTrans σ hF (rootPath K.out)).injective h1
    have hqK : (subGraph F).connectedComponentMk K.out = K := Quot.out_eq K
    rw [hqK] at h2
    exact h2
  unfold flatCount
  have hle := Nat.card_le_card_of_injective lift hinj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin] at hle
  exact hle

/-- **Global-Fixed-Point Lower Bound on `flatCount`**:
If `S_fix` is the set of colors fixed by EVERY transition of `σ`, then
`|S_fix| ^ compCount F ≤ flatCount σ F`. -/
theorem pow_globalFix_le_flatCount {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (σ : Cover G q) (S : Finset (Fin q))
    (hS : ∀ a ∈ S, ∀ {u v : V} (h : G.Adj u v), σ.trans h a = a)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    S.card ^ Nat.card (subGraph F).ConnectedComponent ≤ flatCount σ hF := by
  let lift : ((subGraph F).ConnectedComponent → { a : Fin q // a ∈ S }) →
      { c : V → Fin q // IsFlatOn σ hF c } :=
    fun f => ⟨fun v => (f ((subGraph F).connectedComponentMk v)).1, fun {u v} h => by
      have ha := (f ((subGraph F).connectedComponentMk u)).2
      rw [hS _ ha (subGraph_adj_of_mem hF h),
          SimpleGraph.ConnectedComponent.sound h.reachable]⟩
  have hinj : Function.Injective lift := by
    intro f₁ f₂ heq
    funext K
    apply Subtype.ext
    have h1 := congrFun (congrArg Subtype.val heq) K.out
    have hqK : (subGraph F).connectedComponentMk K.out = K := Quot.out_eq K
    dsimp only [lift] at h1
    rw [hqK] at h1
    exact h1
  unfold flatCount
  have hle := Nat.card_le_card_of_injective lift hinj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := { a : Fin q // a ∈ S }), Fintype.card_coe] at hle
  exact hle

/-- Elementary power-difference bound: for all `a ≤ q` and `c : ℕ`,
`q^c - a^c ≤ c * (q - a) * q^(c - 1)`. -/
lemma pow_sub_pow_le {q a : ℕ} (ha : a ≤ q) :
    ∀ c : ℕ, (q : ℤ) ^ c - (a : ℤ) ^ c ≤ (c : ℤ) * ((q : ℤ) - (a : ℤ)) * (q : ℤ) ^ (c - 1)
  | 0 => by simp
  | 1 => by simp
  | c + 2 => by
    have ih := pow_sub_pow_le ha (c + 1)
    have hqa : (0 : ℤ) ≤ (q : ℤ) - (a : ℤ) := by omega
    have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have haq : (a : ℤ) ≤ (q : ℤ) := by exact_mod_cast ha
    have hpow : (a : ℤ) ^ (c + 1) ≤ (q : ℤ) ^ (c + 1) :=
      pow_le_pow_left₀ ha0 haq (c + 1)
    have h1 : (q : ℤ) ^ (c + 2) - (a : ℤ) ^ (c + 2) =
        ((q : ℤ) - (a : ℤ)) * (q : ℤ) ^ (c + 1) + (a : ℤ) * ((q : ℤ) ^ (c + 1) - (a : ℤ) ^ (c + 1)) := by
      ring
    have h2 : (a : ℤ) * ((q : ℤ) ^ (c + 1) - (a : ℤ) ^ (c + 1)) ≤
        (q : ℤ) * (((c + 1 : ℕ) : ℤ) * ((q : ℤ) - (a : ℤ)) * (q : ℤ) ^ c) := by
      calc (a : ℤ) * ((q : ℤ) ^ (c + 1) - (a : ℤ) ^ (c + 1))
          ≤ (a : ℤ) * (((c + 1 : ℕ) : ℤ) * ((q : ℤ) - (a : ℤ)) * (q : ℤ) ^ c) :=
            mul_le_mul_of_nonneg_left (by simpa using ih) ha0
        _ ≤ (q : ℤ) * (((c + 1 : ℕ) : ℤ) * ((q : ℤ) - (a : ℤ)) * (q : ℤ) ^ c) :=
            mul_le_mul_of_nonneg_right haq (by positivity)
    have h3 : ((c + 2 : ℕ) : ℤ) * ((q : ℤ) - (a : ℤ)) * (q : ℤ) ^ (c + 2 - 1) =
        ((q : ℤ) - (a : ℤ)) * (q : ℤ) ^ (c + 1) +
          (q : ℤ) * (((c + 1 : ℕ) : ℤ) * ((q : ℤ) - (a : ℤ)) * (q : ℤ) ^ c) := by
      push_cast; ring
    linarith

/-! ## Section 4: Chromatic Polynomial `chromPoly G` -/

/-- Exact chromatic polynomial `P(G, X) ∈ ℝ[X]` via Whitney's spanning-subgraph expansion. -/
def chromPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : Polynomial ℝ :=
  ∑ F ∈ G.edgeFinset.powerset,
    Polynomial.C ((-1 : ℝ) ^ F.card) *
      Polynomial.X ^ Nat.card (subGraph F).ConnectedComponent

lemma card_connectedComponent_le_card {V : Type*} [Fintype V] (H : SimpleGraph V) :
    Nat.card H.ConnectedComponent ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective H.connectedComponentMk Quot.exists_rep

/-- Degree bound: `deg(chromPoly G) ≤ |V(G)|`. -/
theorem chromPoly_natDegree_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (chromPoly G).natDegree ≤ Fintype.card V := by
  unfold chromPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun F _ => ?_⟩
  calc (Polynomial.C ((-1 : ℝ) ^ F.card) *
          Polynomial.X ^ Nat.card (subGraph F).ConnectedComponent).natDegree
      ≤ (Polynomial.C ((-1 : ℝ) ^ F.card)).natDegree +
          (Polynomial.X ^ Nat.card (subGraph F).ConnectedComponent).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + Nat.card (subGraph F).ConnectedComponent := by simp
    _ = Nat.card (subGraph F).ConnectedComponent := zero_add _
    _ ≤ Fintype.card V := card_connectedComponent_le_card (subGraph F)

/-- Exact evaluation: `(chromCount G q : ℝ) = (chromPoly G).eval (q : ℝ)` for every `q : ℕ`. -/
theorem chromCount_eq_chromPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    (chromCount G q : ℝ) = (chromPoly G).eval (q : ℝ) := by
  have hz := dpCount_eq_sum_powerset (canonicalCover G q)
  have hreal : (chromCount G q : ℝ) =
      ∑ F ∈ G.edgeFinset.powerset.attach,
        (-1 : ℝ) ^ F.1.card * ((q : ℝ) ^ Nat.card (subGraph F.1).ConnectedComponent) := by
    have hcast : ((chromCount G q : ℤ) : ℝ) =
        ((∑ F ∈ G.edgeFinset.powerset.attach,
          (-1 : ℤ) ^ F.1.card * (flatCount (canonicalCover G q) (Finset.mem_powerset.mp F.2) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hz
    rw [Int.cast_natCast] at hcast
    rw [hcast, Int.cast_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [flatCount_canonical G q (Finset.mem_powerset.mp F.2)]
    push_cast; rfl
  rw [hreal, Finset.sum_attach (s := G.edgeFinset.powerset)
    (f := fun F => (-1 : ℝ) ^ F.card * (q : ℝ) ^ Nat.card (subGraph F).ConnectedComponent)]
  unfold chromPoly
  change _ = (Polynomial.evalRingHom (q : ℝ)) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  simp

/-! ## Section 5: Cone Join `G ∨ K₁`, Effective Threshold Bound, Rigidity, and #P-Hardness -/

/-- The cone join `G ∨ K₁` on `Option V`, where `none` is the apex adjacent to every `some u`. -/
def coneJoin {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨fun x y h => by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h => by cases x with | none => exact h | some u => exact G.loopless.irrefl u h⟩

/-- Exact chromatic recursion for the cone join: `P(G ∨ K₁, q) = q * P(G, q - 1)` for `q ≥ 1`. -/
theorem chromCount_coneJoin {V : Type*} (G : SimpleGraph V) {q : ℕ} (_hq : 1 ≤ q) :
    chromCount (coneJoin G) q = q * chromCount G (q - 1) := by
  unfold chromCount dpCount
  -- Bijection between proper colorings of `coneJoin G` and `(a : Fin q) × Proper (canonicalCover G (q-1))`
  let del : ∀ (a : Fin q), { x : Fin q // x ≠ a } ≃ Fin (q - 1) := fun a =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin])
  let e : { c : Option V → Fin q // Proper (canonicalCover (coneJoin G) q) c } ≃
      (Fin q × { c : V → Fin (q - 1) // Proper (canonicalCover G (q - 1)) c }) :=
    { toFun := fun ⟨c, hc⟩ =>
        ⟨c none, ⟨fun v => del (c none) ⟨c (some v), fun heq =>
            hc (u := none) (v := some v) trivial heq.symm⟩,
          fun {u v} h heq => by
            have h1 := (del (c none)).injective heq
            exact hc (u := some u) (v := some v) h (congrArg Subtype.val h1)⟩⟩
      invFun := fun ⟨a, ⟨c, hc⟩⟩ =>
        ⟨fun x => match x with
          | none => a
          | some v => ((del a).symm (c v)).1,
         fun {x y} h heq => by
           cases x with
           | none =>
             cases y with
             | none => exact h
             | some v => exact ((del a).symm (c v)).2 heq.symm
           | some u =>
             cases y with
             | none => exact ((del a).symm (c u)).2 heq
             | some v =>
               have hsub : (del a).symm (c u) = (del a).symm (c v) := Subtype.ext heq
               exact hc h ((del a).symm.injective hsub)⟩
      left_inv := fun ⟨c, _⟩ => by
        apply Subtype.ext; funext x
        cases x with
        | none => rfl
        | some v => simp
      right_inv := fun ⟨a, ⟨c, _⟩⟩ => by
        refine Prod.ext rfl (Subtype.ext ?_)
        funext v; simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Apex-star gauge normalization of any cover `σ` of `coneJoin G`:
forces identity on every apex edge `none — some u`. -/
def apexGauge {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ : Cover (coneJoin G) q) :
    Option V → Equiv.Perm (Fin q)
  | none => 1
  | some u => (σ.trans (u := none) (v := some u) trivial)⁻¹

def apexNormalize {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ : Cover (coneJoin G) q) :
    Cover (coneJoin G) q :=
  gaugeTransform σ (apexGauge σ)

lemma apexNormalize_apex_one {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ : Cover (coneJoin G) q)
    (u : V) :
    (apexNormalize σ).trans (u := none) (v := some u) trivial = 1 := by
  change (σ.trans (u := none) (v := some u) trivial)⁻¹ *
    σ.trans (u := none) (v := some u) trivial * 1⁻¹ = 1
  group

lemma apexNormalize_apex_one' {V : Type*} {G : SimpleGraph V} {q : ℕ} (σ : Cover (coneJoin G) q)
    (u : V) :
    (apexNormalize σ).trans (u := some u) (v := none) trivial = 1 := by
  have h := (apexNormalize σ).rev (u := none) (v := some u) trivial
  rw [apexNormalize_apex_one σ u, inv_one] at h
  exact h

/-- Number of points moved by a permutation `π : Perm (Fin q)`. -/
def movedCount {q : ℕ} (π : Equiv.Perm (Fin q)) : ℕ :=
  (Finset.univ.filter fun a : Fin q => π a ≠ a).card

lemma movedCount_inv {q : ℕ} (π : Equiv.Perm (Fin q)) : movedCount π⁻¹ = movedCount π := by
  unfold movedCount
  congr 1; ext a; simp only [mem_filter, mem_univ, true_and, ne_eq]
  constructor
  · intro h heq; apply h
    have h1 := congrArg (fun z => π⁻¹ z) heq
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
    exact h1.symm
  · intro h heq; apply h
    have h1 := congrArg π heq
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    exact h1.symm

lemma movedCount_eq_zero_iff {q : ℕ} (π : Equiv.Perm (Fin q)) : movedCount π = 0 ↔ π = 1 := by
  unfold movedCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; ext a; by_contra hne
    exact h (mem_univ a) (fun heq => hne (by simp [heq]))
  · intro h a _ hne; subst h; exact hne rfl

/-- Moved count of a `G`-edge `e ∈ G.edgeFinset` under an apex-normalized cover `σ̃`. -/
def edgeMoved {V : Type*} {G : SimpleGraph V} {q : ℕ}
    (σ : Cover (coneJoin G) q) (e : Sym2 V) : ℕ :=
  if _h : e ∈ G.edgeSet then
    Quot.liftOn e
      (fun p => if hp : G.Adj p.1 p.2 then
        movedCount (σ.trans (u := some p.1) (v := some p.2) hp) else 0)
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq => by
        rcases Sym2.rel_iff'.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · dsimp only
          split_ifs with h1 h2 h2
          · rw [σ.rev (u := some a₂) (v := some b₂) h2, movedCount_inv]
          · exact False.elim (h2 h1.symm)
          · exact False.elim (h1 h2.symm)
          · rfl)
  else 0

lemma edgeMoved_mk {V : Type*} {G : SimpleGraph V} {q : ℕ}
    (σ : Cover (coneJoin G) q) {u v : V} (h : G.Adj u v) :
    edgeMoved σ s(u, v) = movedCount (σ.trans (u := some u) (v := some v) h) := by
  unfold edgeMoved
  have hmem : s(u, v) ∈ G.edgeSet := h
  simp only [hmem, ↓reduceDIte]
  change (if hp : G.Adj u v then movedCount (σ.trans (u := some u) (v := some v) hp) else 0) = _
  simp only [h, ↓reduceDIte]

/-- Apex triangle `T_e = { {none, some u}, {none, some v}, {some u, some v} }` for `e = s(u, v)`. -/
def apexTriangle {V : Type*} (e : Sym2 V) : Finset (Sym2 (Option V)) :=
  Quot.liftOn e
    (fun p => {s(none, some p.1), s(none, some p.2), s(some p.1, some p.2)})
    (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq => by
      rcases Sym2.rel_iff'.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext x; simp only [mem_insert, mem_singleton]
        rw [Sym2.eq_swap (a := some a₂) (b := some b₂)]
        tauto)

lemma apexTriangle_mk {V : Type*} (u v : V) :
    apexTriangle s(u, v) = ({s(none, some u), s(none, some v), s(some u, some v)} : Finset (Sym2 (Option V))) :=
  rfl

lemma apexTriangle_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    apexTriangle e ⊆ (coneJoin G).edgeFinset := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    rw [apexTriangle_mk]
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact SimpleGraph.mem_edgeFinset.mpr (show (coneJoin G).Adj none (some u) from trivial)
    · exact SimpleGraph.mem_edgeFinset.mpr (show (coneJoin G).Adj none (some v) from trivial)
    · exact SimpleGraph.mem_edgeFinset.mpr (show (coneJoin G).Adj (some u) (some v) from hadj)

lemma apexTriangle_card {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (apexTriangle s(u, v)).card = 3 := by
  rw [apexTriangle_mk]
  have h12 : (s(none, some u) : Sym2 (Option V)) ≠ s(none, some v) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h.ne (Option.some.inj h2)
    · cases h1
  have h13 : (s(none, some u) : Sym2 (Option V)) ≠ s(some u, some v) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  have h23 : (s(none, some v) : Sym2 (Option V)) ≠ s(some u, some v) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

lemma apexTriangle_injective {V : Type*} [Fintype V] {G : SimpleGraph V} :
    Set.InjOn (apexTriangle (V := V)) (G.edgeFinset : Set (Sym2 V)) := by
  intro e₁ _ e₂ _ heq
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hmem : (s(some u₁, some v₁) : Sym2 (Option V)) ∈ apexTriangle s(u₂, v₂) := by
        rw [← heq, apexTriangle_mk]; simp
      rw [apexTriangle_mk] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
      · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Option.some.inj h1, Option.some.inj h2]
        · rw [Option.some.inj h1, Option.some.inj h2, Sym2.eq_swap]

/-- Exact component count of an apex triangle `T_e` on `Option V` (`|V| = n ≥ 2`): `n - 1`. -/
lemma apexTriangle_compCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (h : G.Adj u v) :
    Nat.card (subGraph (apexTriangle s(u, v))).ConnectedComponent = Fintype.card V - 1 := by
  let T := apexTriangle s(u, v)
  let H := subGraph T
  have hne : u ≠ v := h.ne
  have h1 : H.Adj none (some u) := ⟨(fun h0 => by cases h0), by dsimp only [T]; rw [apexTriangle_mk]; simp⟩
  have h2 : H.Adj none (some v) := ⟨(fun h0 => by cases h0), by dsimp only [T]; rw [apexTriangle_mk]; simp⟩
  have hcu : H.connectedComponentMk (some u) = H.connectedComponentMk none :=
    (SimpleGraph.ConnectedComponent.sound h1.reachable).symm
  have hcv : H.connectedComponentMk (some v) = H.connectedComponentMk none :=
    (SimpleGraph.ConnectedComponent.sound h2.reachable).symm
  -- Any vertex `some w` with `w ∉ {u, v}` is isolated in `H`
  have hiso : ∀ w : V, w ≠ u → w ≠ v → ∀ y : Option V, ¬ H.Adj (some w) y := by
    intro w hwu hwv y hadj
    have hmem : s(some w, y) ∈ apexTriangle s(u, v) := hadj.2
    rw [apexTriangle_mk] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with heq | heq | heq
    · rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, _⟩
      · cases h0
      · exact hwu (Option.some.inj h0)
    · rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, _⟩
      · cases h0
      · exact hwv (Option.some.inj h0)
    · rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact hwu (Option.some.inj h0)
      · exact hwv (Option.some.inj h0)
  have hreach_iso : ∀ w : V, w ≠ u → w ≠ v → ∀ y : Option V, H.Reachable (some w) y → y = some w := by
    intro w hwu hwv y ⟨p⟩
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim (hiso w hwu hwv _ hadj)
  -- Bijection between `H.ConnectedComponent` and `Option { w : V // w ≠ u ∧ w ≠ v }`
  let toComp : Option { w : V // w ≠ u ∧ w ≠ v } → H.ConnectedComponent
    | none => H.connectedComponentMk none
    | some ⟨w, _⟩ => H.connectedComponentMk (some w)
  have hbij : Function.Bijective toComp := by
    constructor
    · intro x y heq
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some wy =>
          rcases wy with ⟨w, hwu, hwv⟩
          have hr : H.Reachable (some w) none :=
            SimpleGraph.ConnectedComponent.exact heq.symm
          have hno := hreach_iso w hwu hwv none hr
          cases hno
      | some wx =>
        rcases wx with ⟨w₁, h1u, h1v⟩
        cases y with
        | none =>
          have hr : H.Reachable (some w₁) none :=
            SimpleGraph.ConnectedComponent.exact heq
          have hno := hreach_iso w₁ h1u h1v none hr
          cases hno
        | some wy =>
          rcases wy with ⟨w₂, h2u, h2v⟩
          have hr : H.Reachable (some w₁) (some w₂) :=
            SimpleGraph.ConnectedComponent.exact heq
          have heqw := Option.some.inj (hreach_iso w₁ h1u h1v (some w₂) hr)
          subst heqw; rfl
    · intro K
      induction K using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        cases x with
        | none => exact ⟨none, rfl⟩
        | some w =>
          by_cases hwu : w = u
          · subst hwu; exact ⟨none, hcu.symm⟩
          · by_cases hwv : w = v
            · subst hwv; exact ⟨none, hcv.symm⟩
            · exact ⟨some ⟨w, hwu, hwv⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective toComp hbij)]
  rw [Nat.card_eq_fintype_card, Fintype.card_option]
  have hsub_card : Fintype.card { w : V // w ≠ u ∧ w ≠ v } = Fintype.card V - 2 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun w : V => w ≠ u ∧ w ≠ v) = (Finset.univ.erase u).erase v := by
      ext w; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ v⟩),
        Finset.card_erase_of_mem (mem_univ u), Finset.card_univ]
    omega
  have hn2 : 2 ≤ Fintype.card V := by
    have hpair : ({u, v} : Finset V).card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
    rw [Finset.card_pair hne, Finset.card_univ] at hpair; exact hpair
  rw [hsub_card]; omega

/-- Exact `flatCount` of an apex triangle `T_e` under an apex-normalized cover `σ̃`:
`q^(n - 1) - flatCount σ̃ T_e = edgeMoved σ̃ e * q^(n - 2)`. -/
lemma apexTriangle_flatCount {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (σ : Cover (coneJoin G) q) {u v : V} (h : G.Adj u v) :
    flatCount (apexNormalize σ)
        (apexTriangle_subset (G := G) (SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ G.edgeSet from h))) =
      (q - edgeMoved (apexNormalize σ) s(u, v)) * q ^ (Fintype.card V - 2) := by
  let σ' := apexNormalize σ
  let T := apexTriangle s(u, v)
  have hTsub : T ⊆ (coneJoin G).edgeFinset :=
    apexTriangle_subset (G := G) (SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ G.edgeSet from h))
  let π := σ'.trans (u := some u) (v := some v) h
  have hne : u ≠ v := h.ne
  -- Bijection between `T`-flat colorings and `(a : {a // π a = a}) × ({w // w ≠ u ∧ w ≠ v} → Fin q)`
  let e : { c : Option V → Fin q // IsFlatOn σ' hTsub c } ≃
      ({ a : Fin q // π a = a } × ({ w : V // w ≠ u ∧ w ≠ v } → Fin q)) :=
    { toFun := fun ⟨c, hfl⟩ =>
        ⟨⟨c none, by
            have h1 : c none = c (some u) := by
              have := hfl (u := none) (v := some u)
                ⟨(fun h0 => by cases h0), by dsimp only [T]; rw [apexTriangle_mk]; simp⟩
              simpa [σ', apexNormalize_apex_one] using this
            have h2 : c none = c (some v) := by
              have := hfl (u := none) (v := some v)
                ⟨(fun h0 => by cases h0), by dsimp only [T]; rw [apexTriangle_mk]; simp⟩
              simpa [σ', apexNormalize_apex_one] using this
            have h3 : π (c (some u)) = c (some v) :=
              hfl (u := some u) (v := some v) ⟨fun h0 => hne (Option.some.inj h0),
                by dsimp only [T]; rw [apexTriangle_mk]; simp⟩
            rw [← h1, ← h2] at h3; exact h3⟩,
         fun w => c (some w.1)⟩
      invFun := fun ⟨⟨a, ha⟩, f⟩ =>
        ⟨fun x => match x with
          | none => a
          | some w => if hw : w ≠ u ∧ w ≠ v then f ⟨w, hw⟩ else a,
         fun {x y} hadj => by
           have hmem : s(x, y) ∈ apexTriangle s(u, v) := hadj.2
           rw [apexTriangle_mk] at hmem
           simp only [mem_insert, mem_singleton] at hmem
           rcases hmem with heq | heq | heq
           · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
             · simp [σ', apexNormalize_apex_one]
             · simp [σ', apexNormalize_apex_one']
           · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
             · simp [σ', apexNormalize_apex_one]
             · simp [σ', apexNormalize_apex_one']
           · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
             · simpa [π] using ha
             · have hrev := σ'.rev (u := some u) (v := some v) h
               have ha' : π⁻¹ a = a := by
                 have h1 := congrArg (fun z => π⁻¹ z) ha
                 rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
                 exact h1.symm
               have hfv : ¬ (v ≠ u ∧ v ≠ v) := fun h0 => h0.2 rfl
               have hfu : ¬ (u ≠ u ∧ u ≠ v) := fun h0 => h0.1 rfl
               change (σ'.trans (u := some v) (v := some u) (show (coneJoin G).Adj (some v) (some u) from h.symm))
                 (if hw : v ≠ u ∧ v ≠ v then f ⟨v, hw⟩ else a) =
                 (if hw : u ≠ u ∧ u ≠ v then f ⟨u, hw⟩ else a)
               simp only [hfv, hfu, ↓reduceDIte]
               rw [hrev]; exact ha'⟩
      left_inv := fun ⟨c, hfl⟩ => by
        apply Subtype.ext; funext x
        have h1 : c none = c (some u) := by
          have := hfl (u := none) (v := some u)
            ⟨(fun h0 => by cases h0), by dsimp only [T]; rw [apexTriangle_mk]; simp⟩
          simpa [σ', apexNormalize_apex_one] using this
        have h2 : c none = c (some v) := by
          have := hfl (u := none) (v := some v)
            ⟨(fun h0 => by cases h0), by dsimp only [T]; rw [apexTriangle_mk]; simp⟩
          simpa [σ', apexNormalize_apex_one] using this
        cases x with
        | none => rfl
        | some w =>
          dsimp only
          split_ifs with hw
          · rfl
          · push Not at hw
            by_cases hwu : w = u
            · subst hwu; exact h1
            · rw [hw hwu]; exact h2
      right_inv := fun ⟨⟨a, ha⟩, f⟩ => by
        refine Prod.ext (Subtype.ext rfl) ?_
        funext ⟨w, hwu, hwv⟩
        simp [hwu, hwv] }
  unfold flatCount
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsub_card : Fintype.card { w : V // w ≠ u ∧ w ≠ v } = Fintype.card V - 2 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun w : V => w ≠ u ∧ w ≠ v) = (Finset.univ.erase u).erase v := by
      ext w; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ v⟩),
        Finset.card_erase_of_mem (mem_univ u), Finset.card_univ]
    omega
  have hfix_card : Fintype.card { a : Fin q // π a = a } = q - edgeMoved σ' s(u, v) := by
    rw [edgeMoved_mk σ' h, Fintype.card_subtype]
    unfold movedCount
    have hdisj : Disjoint (Finset.univ.filter fun a : Fin q => π a = a)
        (Finset.univ.filter fun a : Fin q => π a ≠ a) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : (Finset.univ.filter fun a : Fin q => π a = a) ∪
        (Finset.univ.filter fun a : Fin q => π a ≠ a) = Finset.univ := by
      ext a; simp [em]
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
    change (Finset.univ.filter fun a : Fin q => π a = a).card =
      q - (Finset.univ.filter fun a : Fin q => π a ≠ a).card
    omega
  rw [hsub_card, hfix_card]

/-- **Structural Classification of Non-Forest Subgraphs**:
In any simple graph `H` on `N` vertices (`N ≥ 1`), if `H` is NOT acyclic, then:
1. `Nat.card H.ConnectedComponent ≤ N - 2`, and
2. if `Nat.card H.ConnectedComponent = N - 2`, then `H.edgeFinset.card = 3` (a single triangle!). -/
lemma nonAcyclic_comp_bound {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hnot : ¬ H.IsAcyclic) :
    Nat.card H.ConnectedComponent ≤ Fintype.card W - 2 ∧
    (Nat.card H.ConnectedComponent = Fintype.card W - 2 → H.edgeFinset.card = 3) := by
  unfold SimpleGraph.IsAcyclic at hnot
  push Not at hnot
  obtain ⟨v₀, c, hc⟩ := hnot
  let K₀ := H.connectedComponentMk v₀
  -- Every vertex in `c.support.tail` lies in `K₀`, and there are `c.length ≥ 3` distinct ones!
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hsubK0 : ∀ w ∈ c.support.tail, H.connectedComponentMk w = K₀ := by
    intro w hw
    have hmem : w ∈ c.support := List.mem_of_mem_tail hw
    exact SimpleGraph.ConnectedComponent.sound (c.takeUntil w hmem).reachable.symm
  let S₀ : Finset W := c.support.tail.toFinset
  have hS0_card : 3 ≤ S₀.card := by
    rw [List.toFinset_card_of_nodup hnodup]
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    omega
  -- Sum of component sizes over all `K : H.ConnectedComponent` equals `|W|`
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let fiber : H.ConnectedComponent → Finset W :=
    fun K => Finset.univ.filter fun w => H.connectedComponentMk w = K
  have hsum_card : ∑ K : H.ConnectedComponent, (fiber K).card = Fintype.card W := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk)
      (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset H.ConnectedComponent))
      (fun _ _ => mem_univ _)
    simpa [fiber, Finset.card_univ] using hpart.symm
  have hfiber_pos : ∀ K : H.ConnectedComponent, 1 ≤ (fiber K).card := by
    intro K
    refine Finset.card_pos.mpr ⟨K.out, mem_filter.mpr ⟨mem_univ _, Quot.out_eq K⟩⟩
  have hS0_sub : S₀ ⊆ fiber K₀ := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, hsubK0 w (List.mem_toFinset.mp hw)⟩
  have hK0_ge3 : 3 ≤ (fiber K₀).card := le_trans hS0_card (Finset.card_le_card hS0_sub)
  have hsum_excess : ∑ K : H.ConnectedComponent, ((fiber K).card - 1) +
      Fintype.card H.ConnectedComponent = Fintype.card W := by
    have h1 : ∀ K : H.ConnectedComponent, ((fiber K).card - 1) + 1 = (fiber K).card :=
      fun K => Nat.sub_add_cancel (hfiber_pos K)
    calc ∑ K : H.ConnectedComponent, ((fiber K).card - 1) + Fintype.card H.ConnectedComponent
        = ∑ K : H.ConnectedComponent, (((fiber K).card - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ K : H.ConnectedComponent, (fiber K).card := Finset.sum_congr rfl fun K _ => h1 K
      _ = Fintype.card W := hsum_card
  have hK0_excess : 2 ≤ (fiber K₀).card - 1 := by omega
  have hsum_ge2 : 2 ≤ ∑ K : H.ConnectedComponent, ((fiber K).card - 1) :=
    le_trans hK0_excess
      (Finset.single_le_sum (f := fun K : H.ConnectedComponent => (fiber K).card - 1)
        (fun _ _ => Nat.zero_le _) (mem_univ K₀))
  have hcomp_le : Nat.card H.ConnectedComponent ≤ Fintype.card W - 2 := by
    rw [Nat.card_eq_fintype_card]; omega
  refine ⟨hcomp_le, fun hcomp_eq => ?_⟩
  rw [Nat.card_eq_fintype_card] at hcomp_eq
  have hsum_eq2 : ∑ K : H.ConnectedComponent, ((fiber K).card - 1) = 2 := by omega
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun K : H.ConnectedComponent => (fiber K).card - 1) (mem_univ K₀)
  have hK0_eq3 : (fiber K₀).card = 3 := by omega
  have hrest_zero : ∀ K : H.ConnectedComponent, K ≠ K₀ → (fiber K).card = 1 := by
    intro K hne
    have hle0 : (fiber K).card - 1 ≤ ∑ K' ∈ Finset.univ.erase K₀, ((fiber K').card - 1) :=
      Finset.single_le_sum (f := fun K' : H.ConnectedComponent => (fiber K').card - 1)
        (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, mem_univ K⟩)
    have h1 := hfiber_pos K
    omega
  -- Hence every edge of `H` has both endpoints in `fiber K₀` (size 3)
  have hedge_in_K0 : ∀ {a b : W}, H.Adj a b → a ∈ fiber K₀ ∧ b ∈ fiber K₀ := by
    intro a b hadj
    have hsame : H.connectedComponentMk a = H.connectedComponentMk b :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    by_cases ha : H.connectedComponentMk a = K₀
    · exact ⟨mem_filter.mpr ⟨mem_univ _, ha⟩, mem_filter.mpr ⟨mem_univ _, hsame.symm.trans ha⟩⟩
    · have hcard1 := hrest_zero (H.connectedComponentMk a) ha
      have ha_mem : a ∈ fiber (H.connectedComponentMk a) := mem_filter.mpr ⟨mem_univ _, rfl⟩
      have hb_mem : b ∈ fiber (H.connectedComponentMk a) := mem_filter.mpr ⟨mem_univ _, hsame.symm⟩
      have hpair : ({a, b} : Finset W).card ≤ (fiber (H.connectedComponentMk a)).card :=
        Finset.card_le_card (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      rw [Finset.card_pair hadj.ne, hcard1] at hpair; omega
  -- Lower bound `3 ≤ H.edgeFinset.card`: the cycle `c` has `≥ 3` distinct edges
  have h3_le : 3 ≤ H.edgeFinset.card := by
    have hsub_edges : c.edges.toFinset ⊆ H.edgeFinset := by
      intro e he
      exact SimpleGraph.mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hlen_edges : c.edges.length = c.length := SimpleGraph.Walk.length_edges c
    have hnodup_edges : c.edges.Nodup := hc.edges_nodup
    have hcard_c : 3 ≤ c.edges.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup_edges, hlen_edges]; exact hlen3
    exact le_trans hcard_c (Finset.card_le_card hsub_edges)
  -- Upper bound `H.edgeFinset.card ≤ 3`: all edges lie inside the 3-element set `fiber K₀`
  have hle3 : H.edgeFinset.card ≤ 3 := by
    obtain ⟨x, y, z, hxy, hxz, hyz, hK0_eq⟩ := Finset.card_eq_three.mp hK0_eq3
    have hsub3 : H.edgeFinset ⊆ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 W)) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        obtain ⟨ha, hb⟩ := hedge_in_K0 hadj
        rw [hK0_eq] at ha hb
        simp only [mem_insert, mem_singleton] at ha hb ⊢
        have hab : a ≠ b := hadj.ne
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact False.elim (hab rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Sym2.eq_swap)
        · exact False.elim (hab rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact False.elim (hab rfl)
    calc H.edgeFinset.card
        ≤ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 W)).card := Finset.card_le_card hsub3
      _ ≤ 3 := by
          calc ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 W)).card
              ≤ ({s(x, z), s(y, z)} : Finset (Sym2 W)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({s(y, z)} : Finset (Sym2 W)).card + 1 + 1 := by
                have := Finset.card_insert_le (s(x, z) : Sym2 W) {s(y, z)}; omega
            _ = 3 := by simp
  omega

/-- **Cone-Join Effective Threshold & Unique Extremal Cover Rigidity (`coneJoin_dpCount_rigidity`)**:
For EVERY finite simple graph `G` on `n = |V|` vertices, EVERY cover `σ` of `G ∨ K₁`, and EVERY
`q > 2 ^ |(coneJoin G).edgeFinset| * n`:
1. `chromCount (coneJoin G) q ≤ dpCount σ`, and
2. if `¬ GaugeEquiv σ (canonicalCover (coneJoin G) q)`, then strictly
   `chromCount (coneJoin G) q < dpCount σ`! -/
theorem coneJoin_dpCount_rigidity {V : Type*} [Fintype V] (G : SimpleGraph V) {q : ℕ}
    (hq : 2 ^ (coneJoin G).edgeFinset.card * Fintype.card V < q)
    (σ : Cover (coneJoin G) q) :
    chromCount (coneJoin G) q ≤ dpCount σ ∧
    (¬ GaugeEquiv σ (canonicalCover (coneJoin G) q) → chromCount (coneJoin G) q < dpCount σ) := by
  let H := coneJoin G
  let σ' := apexNormalize σ
  have hdp_eq : dpCount σ = dpCount σ' := (dpCount_gaugeTransform σ (apexGauge σ)).symm
  rw [hdp_eq]
  let n := Fintype.card V
  let M : ℕ := ∑ e ∈ G.edgeFinset, edgeMoved σ' e
  -- Case 1: `M = 0` means `σ' = canonicalCover H q`!
  by_cases hM : M = 0
  · have hcan : σ' = canonicalCover H q := by
      apply Cover.ext; intro x y hadj
      cases x with
      | none =>
        cases y with
        | none => exact False.elim hadj
        | some v => exact apexNormalize_apex_one σ v
      | some u =>
        cases y with
        | none => exact apexNormalize_apex_one' σ u
        | some v =>
          have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
          have h0 : edgeMoved σ' s(u, v) = 0 :=
            (Finset.sum_eq_zero_iff.mp hM) s(u, v) hmem
          rw [edgeMoved_mk σ' hadj] at h0
          exact (movedCount_eq_zero_iff _).mp h0
    have hge : GaugeEquiv σ (canonicalCover H q) := ⟨apexGauge σ, hcan⟩
    rw [hcan]
    exact ⟨le_rfl, fun hno => False.elim (hno hge)⟩
  · -- Case 2: `M ≥ 1`! We prove STRICT inequality `chromCount H q < dpCount σ'`!
    have hMpos : 1 ≤ M := Nat.pos_of_ne_zero hM
    -- In this case `G.edgeFinset` is nonempty, so `n ≥ 2`!
    have hn2 : 2 ≤ n := by
      obtain ⟨e, he, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hpair : ({u, v} : Finset V).card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
        rw [Finset.card_pair hadj.ne, Finset.card_univ] at hpair; exact hpair
    -- Global fixed-point set `S_fix` of `σ'`
    let Sfix : Finset (Fin q) :=
      Finset.univ.filter fun a : Fin q => ∀ {x y : Option V} (h : H.Adj x y), σ'.trans h a = a
    have hSfix_card : q - M ≤ Sfix.card := by
      let Smov : Finset (Fin q) :=
        G.edgeFinset.biUnion fun e =>
          Finset.univ.filter fun a : Fin q =>
            ∃ u v : V, ∃ h : G.Adj u v, e = s(u, v) ∧ σ'.trans (u := some u) (v := some v) h a ≠ a
      have hcompl_sub : Finset.univ \ Sfix ⊆ Smov := by
        intro a ha
        have hnot : ¬ ∀ {x y : Option V} (h : H.Adj x y), σ'.trans h a = a := by
          intro hall; exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ a, hall⟩)
        push Not at hnot
        obtain ⟨x, y, hadj, hne⟩ := hnot
        cases x with
        | none =>
          cases y with
          | none => exact False.elim hadj
          | some v => exact False.elim (hne (by rw [apexNormalize_apex_one]; rfl))
        | some u =>
          cases y with
          | none => exact False.elim (hne (by rw [apexNormalize_apex_one']; rfl))
          | some v =>
            exact mem_biUnion.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj,
              mem_filter.mpr ⟨mem_univ a, u, v, hadj, rfl, hne⟩⟩
      have hSmov_le : Smov.card ≤ M := by
        refine (Finset.card_biUnion_le).trans ?_
        refine Finset.sum_le_sum fun e he => ?_
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          rw [edgeMoved_mk σ' hadj]
          unfold movedCount
          refine Finset.card_le_card fun a ha => ?_
          obtain ⟨u', v', h', heq, hne⟩ := (mem_filter.mp ha).2
          refine mem_filter.mpr ⟨mem_univ a, ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · rw [σ'.rev (u := some u) (v := some v) hadj] at hne
            intro hfix
            apply hne
            have h1 := congrArg (fun z => (σ'.trans (u := some u) (v := some v) hadj)⁻¹ z) hfix
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
            exact h1.symm
      have hsub_card : (Finset.univ \ Sfix).card = q - Sfix.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hle := (Finset.card_le_card hcompl_sub).trans hSmov_le
      omega
    -- Exact difference `dpCount σ' - chromCount H q` via inclusion–exclusion
    let Δ : ∀ F : { F // F ∈ H.edgeFinset.powerset }, ℤ := fun F =>
      (-1 : ℤ) ^ F.1.card *
        ((flatCount σ' (Finset.mem_powerset.mp F.2) : ℤ) -
          (q : ℤ) ^ Nat.card (subGraph F.1).ConnectedComponent)
    have hdiff : (dpCount σ' : ℤ) - (chromCount H q : ℤ) =
        ∑ F ∈ H.edgeFinset.powerset.attach, Δ F := by
      rw [dpCount_eq_sum_powerset σ', show chromCount H q = dpCount (canonicalCover H q) from rfl,
          dpCount_eq_sum_powerset (canonicalCover H q), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [flatCount_canonical H q (Finset.mem_powerset.mp F.2)]
      dsimp only [Δ]; push_cast; ring
    -- Classify `F ∈ H.edgeFinset.powerset.attach` into:
    -- `A` (acyclic, Δ = 0), `T2` (non-acyclic, `comp = n - 1`, Δ ≥ 0), `T3` (non-acyclic, `comp ≤ n - 2`)
    let P_att := H.edgeFinset.powerset.attach
    let S_tri := P_att.filter fun F => ¬ (subGraph F.1).IsAcyclic ∧
      Nat.card (subGraph F.1).ConnectedComponent = n - 1
    let S_low := P_att.filter fun F => ¬ (subGraph F.1).IsAcyclic ∧
      Nat.card (subGraph F.1).ConnectedComponent ≤ n - 2
    have hsplit : ∑ F ∈ P_att, Δ F = ∑ F ∈ S_tri, Δ F + ∑ F ∈ S_low, Δ F := by
      have hdisj : Disjoint S_tri S_low := by
        rw [Finset.disjoint_left]; intro F h1 h2
        have c1 := (mem_filter.mp h1).2.2
        have c2 := (mem_filter.mp h2).2.2
        omega
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        fun F hFP hnot => ?_).symm
      by_cases hacyc : (subGraph F.1).IsAcyclic
      · dsimp only [Δ]
        rw [flatCount_of_isAcyclic σ' (Finset.mem_powerset.mp F.2) hacyc]; push_cast; ring
      · exfalso
        have hbd := (nonAcyclic_comp_bound (subGraph F.1) hacyc).1
        rw [Fintype.card_option] at hbd
        have hcomp_le : Nat.card (subGraph F.1).ConnectedComponent ≤ n - 1 := by
          change Nat.card (subGraph F.1).ConnectedComponent ≤ Fintype.card V - 1; omega
        by_cases heq : Nat.card (subGraph F.1).ConnectedComponent = n - 1
        · exact hnot (Finset.mem_union_left _ (mem_filter.mpr ⟨hFP, hacyc, heq⟩))
        · exact hnot (Finset.mem_union_right _ (mem_filter.mpr ⟨hFP, hacyc, by omega⟩))
    -- 1. Every `F ∈ S_tri` has `Δ F ≥ 0`
    have htri_nonneg : ∀ F ∈ S_tri, 0 ≤ Δ F := by
      intro F hF
      have hna : ¬ (subGraph F.1).IsAcyclic := (mem_filter.mp hF).2.1
      have hce : Nat.card (subGraph F.1).ConnectedComponent = n - 1 := (mem_filter.mp hF).2.2
      have hce' : Nat.card (subGraph F.1).ConnectedComponent = Fintype.card (Option V) - 2 := by
        rw [Fintype.card_option]; change Nat.card _ = n + 1 - 2; omega
      have hcard3 : (subGraph F.1).edgeFinset.card = 3 :=
        (nonAcyclic_comp_bound (subGraph F.1) hna).2 hce'
      rw [subGraph_edgeFinset_eq (Finset.mem_powerset.mp F.2)] at hcard3
      dsimp only [Δ]
      rw [hcard3]
      have hle : flatCount σ' (Finset.mem_powerset.mp F.2) ≤
          q ^ Nat.card (subGraph F.1).ConnectedComponent :=
        flatCount_le_pow_comps σ' (Finset.mem_powerset.mp F.2)
      have hleZ : (flatCount σ' (Finset.mem_powerset.mp F.2) : ℤ) ≤
          (q : ℤ) ^ Nat.card (subGraph F.1).ConnectedComponent := by exact_mod_cast hle
      linarith
    -- 2. Apex triangles form a subset of `S_tri` with total sum `M * q^(n - 2)`!
    let imgApex : Finset { F // F ∈ H.edgeFinset.powerset } :=
      G.edgeFinset.attach.image fun e =>
        ⟨apexTriangle e.1, Finset.mem_powerset.mpr (apexTriangle_subset e.2)⟩
    have himg_sub : imgApex ⊆ S_tri := by
      intro F hF
      rcases Finset.mem_image.mp hF with ⟨⟨e, he⟩, _, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        refine mem_filter.mpr ⟨mem_attach _ _, ?_, apexTriangle_compCount hadj⟩
        -- An apex triangle contains the 3-cycle `none → some u → some v → none`
        intro hacyc
        have h1 : (subGraph (apexTriangle s(u, v))).Adj none (some u) :=
          ⟨(fun h0 => by cases h0), by rw [apexTriangle_mk]; simp⟩
        have h2 : (subGraph (apexTriangle s(u, v))).Adj (some u) (some v) :=
          ⟨fun h0 => hadj.ne (Option.some.inj h0), by rw [apexTriangle_mk]; simp⟩
        have h3 : (subGraph (apexTriangle s(u, v))).Adj (some v) none :=
          ⟨(fun h0 => by cases h0), by rw [apexTriangle_mk, Sym2.eq_swap]; simp⟩
        let cyc : (subGraph (apexTriangle s(u, v))).Walk none none :=
          .cons h1 (.cons h2 (.cons h3 .nil))
        have hcyc : cyc.IsCycle := by
          refine ⟨⟨⟨?_⟩, by simp [cyc]⟩, ?_⟩
          · change ([s(none, some u), s(some u, some v), s(some v, none)] : List (Sym2 (Option V))).Nodup
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro h0; rcases Sym2.eq_iff.mp h0 with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
            · intro h0; rcases Sym2.eq_iff.mp h0 with ⟨h', _⟩ | ⟨_, h'⟩
              · cases h'
              · exact hadj.ne (Option.some.inj h')
            · refine ⟨?_, not_false⟩
              intro h0; rcases Sym2.eq_iff.mp h0 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'
          · change ([some u, some v, none] : List (Option V)).Nodup
            simp [hadj.ne]
        exact hacyc cyc hcyc
    have htri_lower : (M : ℤ) * (q : ℤ) ^ (n - 2) ≤ ∑ F ∈ S_tri, Δ F := by
      calc (M : ℤ) * (q : ℤ) ^ (n - 2)
          = ∑ e ∈ G.edgeFinset.attach, (edgeMoved σ' e.1 : ℤ) * (q : ℤ) ^ (n - 2) := by
              rw [← Finset.sum_mul]
              congr 1
              rw [Nat.cast_sum, Finset.sum_attach (s := G.edgeFinset) (f := fun e => (edgeMoved σ' e : ℤ))]
        _ = ∑ F ∈ imgApex, Δ F := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
                induction e using Sym2.ind with
                | _ u v =>
                  have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
                  dsimp only [Δ]
                  rw [apexTriangle_card hadj, apexTriangle_compCount hadj,
                      apexTriangle_flatCount σ hadj]
                  have hmoved_le : edgeMoved σ' s(u, v) ≤ q := by
                    rw [edgeMoved_mk σ' hadj]
                    exact (Finset.card_le_univ _).trans (by simp)
                  have hn_eq : n - 1 = (n - 2) + 1 := by omega
                  have hpow : (q : ℤ) ^ (n - 1) = (q : ℤ) * (q : ℤ) ^ (n - 2) := by
                    rw [hn_eq, pow_succ']
                  change _ = (-1 : ℤ) ^ 3 * (((q - edgeMoved σ' s(u, v) : ℕ) : ℤ) * (q : ℤ) ^ (n - 2) -
                    (q : ℤ) ^ (n - 1))
                  rw [Nat.cast_sub hmoved_le, hpow]; ring
              · intro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq
                exact Subtype.ext (apexTriangle_injective he₁ he₂ (congrArg Subtype.val heq))
        _ ≤ ∑ F ∈ S_tri, Δ F :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun F hF _ => htri_nonneg F hF
    -- 3. Bound every `F ∈ S_low`: `|Δ F| ≤ n * M * q^(n - 3)` (or `0` when `n = 2`)
    have hlow_term : ∀ F ∈ S_low, -((n : ℤ) * (M : ℤ) * (q : ℤ) ^ (n - 3)) ≤ Δ F := by
      intro F hF
      have hcle : Nat.card (subGraph F.1).ConnectedComponent ≤ n - 2 := (mem_filter.mp hF).2.2
      have hflat_le : flatCount σ' (Finset.mem_powerset.mp F.2) ≤
          q ^ Nat.card (subGraph F.1).ConnectedComponent :=
        flatCount_le_pow_comps σ' (Finset.mem_powerset.mp F.2)
      have hflat_ge : Sfix.card ^ Nat.card (subGraph F.1).ConnectedComponent ≤
          flatCount σ' (Finset.mem_powerset.mp F.2) :=
        pow_globalFix_le_flatCount σ' Sfix (fun a ha _ _ h => (mem_filter.mp ha).2 h)
          (Finset.mem_powerset.mp F.2)
      -- For `n = 2`, `S_low` is empty because `1 ≤ Nat.card ConnectedComponent ≤ 0`!
      have hcpos : 1 ≤ Nat.card (subGraph F.1).ConnectedComponent := by
        have : Fintype (subGraph F.1).ConnectedComponent := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨(subGraph F.1).connectedComponentMk none⟩
      have hn3 : 3 ≤ n := by omega
      have hSfix_le : Sfix.card ≤ q := (Finset.card_le_univ _).trans (by simp)
      have hgap : (q : ℤ) ^ Nat.card (subGraph F.1).ConnectedComponent -
          (flatCount σ' (Finset.mem_powerset.mp F.2) : ℤ) ≤
          (n : ℤ) * (M : ℤ) * (q : ℤ) ^ (n - 3) := by
        let c := Nat.card (subGraph F.1).ConnectedComponent
        have h1 : (q : ℤ) ^ c - (flatCount σ' (Finset.mem_powerset.mp F.2) : ℤ) ≤
            (q : ℤ) ^ c - (Sfix.card : ℤ) ^ c := by
          have : (Sfix.card : ℤ) ^ c ≤ (flatCount σ' (Finset.mem_powerset.mp F.2) : ℤ) := by
            exact_mod_cast hflat_ge
          linarith
        have h2 := pow_sub_pow_le hSfix_le c
        have hqsub : (q : ℤ) - (Sfix.card : ℤ) ≤ (M : ℤ) := by omega
        have hcle_n : (c : ℤ) ≤ (n : ℤ) := by exact_mod_cast (show c ≤ n by omega)
        have hq1 : (1 : ℤ) ≤ (q : ℤ) := by
          have hqpos : 1 ≤ q := by
            have : 1 ≤ 2 ^ H.edgeFinset.card * n := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
            omega
          exact_mod_cast hqpos
        have hpow_le : (q : ℤ) ^ (c - 1) ≤ (q : ℤ) ^ (n - 3) :=
          pow_le_pow_right₀ hq1 (by omega)
        have h3 : (c : ℤ) * ((q : ℤ) - (Sfix.card : ℤ)) * (q : ℤ) ^ (c - 1) ≤
            (n : ℤ) * (M : ℤ) * (q : ℤ) ^ (n - 3) := by
          have hqsub0 : (0 : ℤ) ≤ (q : ℤ) - (Sfix.card : ℤ) := by omega
          calc (c : ℤ) * ((q : ℤ) - (Sfix.card : ℤ)) * (q : ℤ) ^ (c - 1)
              ≤ (n : ℤ) * (M : ℤ) * (q : ℤ) ^ (c - 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul hcle_n hqsub hqsub0 (by positivity)
            _ ≤ (n : ℤ) * (M : ℤ) * (q : ℤ) ^ (n - 3) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
        linarith
      dsimp only [Δ]
      have hsign : (-1 : ℤ) ^ F.1.card = 1 ∨ (-1 : ℤ) ^ F.1.card = -1 := neg_one_pow_eq_or ℤ F.1.card
      have hnonpos : (flatCount σ' (Finset.mem_powerset.mp F.2) : ℤ) -
          (q : ℤ) ^ Nat.card (subGraph F.1).ConnectedComponent ≤ 0 := by
        have : (flatCount σ' (Finset.mem_powerset.mp F.2) : ℤ) ≤
            (q : ℤ) ^ Nat.card (subGraph F.1).ConnectedComponent := by exact_mod_cast hflat_le
        linarith
      rcases hsign with hs | hs <;> rw [hs]
      · linarith
      · have hpos : (0 : ℤ) ≤ (n : ℤ) * (M : ℤ) * (q : ℤ) ^ (n - 3) := by positivity
        linarith
    have hlow_sum : -((S_low.card : ℤ) * ((n : ℤ) * (M : ℤ) * (q : ℤ) ^ (n - 3))) ≤
        ∑ F ∈ S_low, Δ F := by
      calc -((S_low.card : ℤ) * ((n : ℤ) * (M : ℤ) * (q : ℤ) ^ (n - 3)))
          = ∑ _F ∈ S_low, -((n : ℤ) * (M : ℤ) * (q : ℤ) ^ (n - 3)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ F ∈ S_low, Δ F := Finset.sum_le_sum hlow_term
    -- 4. Combine `S_tri` and `S_low` to get strictly positive difference!
    have hstrict : (chromCount H q : ℤ) < (dpCount σ' : ℤ) := by
      by_cases hSlow : S_low = ∅
      · rw [hSlow, Finset.sum_empty, add_zero] at hsplit
        have hqpos : (0 : ℤ) < (q : ℤ) := by
          have : 0 < 2 ^ H.edgeFinset.card * n := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
          exact_mod_cast (show 0 < q by omega)
        have hpos : (0 : ℤ) < (M : ℤ) * (q : ℤ) ^ (n - 2) := by positivity
        linarith
      · obtain ⟨F₀, hF₀⟩ := Finset.ne_empty_iff_nonempty.mp hSlow
        have hcpos : 1 ≤ Nat.card (subGraph F₀.1).ConnectedComponent := by
          have : Fintype (subGraph F₀.1).ConnectedComponent := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_pos_iff.mpr ⟨(subGraph F₀.1).connectedComponentMk none⟩
        have hcle := (mem_filter.mp hF₀).2.2
        have hn3 : 3 ≤ n := by omega
        have hSlow_le : S_low.card ≤ 2 ^ H.edgeFinset.card := by
          calc S_low.card ≤ P_att.card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = H.edgeFinset.powerset.card := Finset.card_attach
            _ = 2 ^ H.edgeFinset.card := Finset.card_powerset _
        have hq_gt : (S_low.card : ℤ) * (n : ℤ) < (q : ℤ) := by
          have h1 : S_low.card * n ≤ 2 ^ H.edgeFinset.card * n := Nat.mul_le_mul_right n hSlow_le
          have hq' : 2 ^ H.edgeFinset.card * n < q := hq
          exact_mod_cast (show S_low.card * n < q by omega)
        have hpow_eq : (q : ℤ) ^ (n - 2) = (q : ℤ) * (q : ℤ) ^ (n - 3) := by
          rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
        have hqpos : (0 : ℤ) < (q : ℤ) := by
          have : 0 < 2 ^ H.edgeFinset.card * n := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
          exact_mod_cast (show 0 < q by omega)
        have hMposZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
        have hpow_pos : (0 : ℤ) < (q : ℤ) ^ (n - 3) := pow_pos hqpos _
        have hnet : (0 : ℤ) < (M : ℤ) * (q : ℤ) ^ (n - 2) -
            (S_low.card : ℤ) * ((n : ℤ) * (M : ℤ) * (q : ℤ) ^ (n - 3)) := by
          rw [hpow_eq]
          have hfac : (M : ℤ) * ((q : ℤ) * (q : ℤ) ^ (n - 3)) -
              (S_low.card : ℤ) * ((n : ℤ) * (M : ℤ) * (q : ℤ) ^ (n - 3)) =
              ((q : ℤ) - (S_low.card : ℤ) * (n : ℤ)) * ((M : ℤ) * (q : ℤ) ^ (n - 3)) := by ring
          rw [hfac]
          exact mul_pos (by linarith) (mul_pos hMposZ hpow_pos)
        linarith
    have hstrictN : chromCount H q < dpCount σ' := by exact_mod_cast hstrict
    exact ⟨hstrictN.le, fun _ => hstrictN⟩

/-- **Effective Cone-Join Equality Theorem**:
`dpMin (G ∨ K₁) q = chromCount (G ∨ K₁) q` for ALL `q ≥ 2^|E(G ∨ K₁)| * |V(G)| + 1`. -/
theorem coneJoin_dpMin_eq_chromCount {V : Type*} [Fintype V] (G : SimpleGraph V) {q : ℕ}
    (hq : 2 ^ (coneJoin G).edgeFinset.card * Fintype.card V < q) :
    dpMin (coneJoin G) q = chromCount (coneJoin G) q := by
  apply le_antisymm (dpMin_le_chromCount (coneJoin G) q)
  obtain ⟨σ, hσ⟩ := exists_minimizer (coneJoin G) q
  rw [← hσ]
  exact (coneJoin_dpCount_rigidity G hq σ).1

/-- **Effective Cone-Join Threshold Upper Bound (`coneJoin_eqThreshold_le`)**:
`N(G ∨ K₁) ≤ 2^|E(G ∨ K₁)| * |V(G)| + 1 < ∞` for EVERY finite simple graph `G`! -/
theorem coneJoin_eqThreshold_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    eqThreshold (coneJoin G) ≤ ((2 ^ (coneJoin G).edgeFinset.card * Fintype.card V + 1 : ℕ) : ℕ∞) :=
  eqThreshold_le_of_forall (coneJoin G) _ fun _ hq => coneJoin_dpMin_eq_chromCount G (by omega)

theorem coneJoin_eqThreshold_lt_top {V : Type*} [Fintype V] (G : SimpleGraph V) :
    eqThreshold (coneJoin G) < ⊤ :=
  lt_of_le_of_lt (coneJoin_eqThreshold_le G) (WithTop.coe_lt_top _)

/-- **#P-Hardness Polynomial-Interpolation Reconstruction Above `N(H)` (`coneJoin_reconstructs_chromPoly`)**:
For ANY finite simple graph `G` on `n = |V(G)|` vertices, let `H = G ∨ K₁`.
If ANY polynomial `P : ℝ[X]` of degree `≤ n` satisfies
`(q + 1) * P(q) = P_DP(G ∨ K₁, q + 1)` on ANY set `S : Finset ℕ` of `n + 1` points
with `N(G ∨ K₁) ≤ q + 1`, then `P = chromPoly G` identically! -/
theorem coneJoin_reconstructs_chromPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ Fintype.card V)
    (S : Finset ℕ) (hcard : Fintype.card V + 1 ≤ S.card)
    (habove : ∀ q ∈ S, eqThreshold (coneJoin G) ≤ ((q + 1 : ℕ) : ℕ∞))
    (hmatch : ∀ q ∈ S, ((q + 1 : ℕ) : ℝ) * P.eval (q : ℝ) = (dpMin (coneJoin G) (q + 1) : ℝ)) :
    P = chromPoly G := by
  by_contra hne
  let D : Polynomial ℝ := P - chromPoly G
  have hDne : D ≠ 0 := sub_ne_zero.mpr hne
  have hDdeg : D.natDegree ≤ Fintype.card V :=
    (Polynomial.natDegree_sub_le P (chromPoly G)).trans (max_le hdeg (chromPoly_natDegree_le G))
  have hroots : ∀ q ∈ S, (q : ℝ) ∈ D.roots := by
    intro q hq
    rw [Polynomial.mem_roots hDne, Polynomial.IsRoot.def, Polynomial.eval_sub]
    have hdp := dpMin_eq_chrom_of_eqThreshold_le (coneJoin G) (habove q hq)
    have hcone := chromCount_coneJoin G (show 1 ≤ q + 1 by omega)
    have hm := hmatch q hq
    rw [hdp, hcone, Nat.add_sub_cancel, Nat.cast_mul, chromCount_eq_chromPoly] at hm
    have hqpos : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : P.eval (q : ℝ) = (chromPoly G).eval (q : ℝ) := mul_left_cancel₀ hqpos hm
    linarith
  let SR : Finset ℝ := S.image (Nat.cast : ℕ → ℝ)
  have hSR_card : SR.card = S.card :=
    Finset.card_image_of_injective S Nat.cast_injective
  have hSR_sub : SR.val ≤ D.roots := by
    rw [Multiset.le_iff_subset SR.nodup]
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨q, hq, rfl⟩
    exact hroots q hq
  have hcard_le : SR.card ≤ D.roots.card := Multiset.card_le_card hSR_sub
  have hroot_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
  omega

/-- **Exact #P-Hardness Corollary at `q = 3` (`coneJoin_reconstructs_chrom_at_three`)**:
Evaluating `P_DP(G ∨ K₁, m)` at `|V(G)| + 1` points above `N(G ∨ K₁)` determines `P(G, 3)`
(whose computation is #P-complete). -/
theorem coneJoin_reconstructs_chrom_at_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ Fintype.card V)
    (S : Finset ℕ) (hcard : Fintype.card V + 1 ≤ S.card)
    (habove : ∀ q ∈ S, eqThreshold (coneJoin G) ≤ ((q + 1 : ℕ) : ℕ∞))
    (hmatch : ∀ q ∈ S, ((q + 1 : ℕ) : ℝ) * P.eval (q : ℝ) = (dpMin (coneJoin G) (q + 1) : ℝ)) :
    P.eval 3 = (chromCount G 3 : ℝ) := by
  rw [coneJoin_reconstructs_chromPoly G P hdeg S hcard habove hmatch]
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, ← chromCount_eq_chromPoly G 3]

/-! ## Section 6: Explicit Infinite Family with Constant `χ = 3`, `N(G_k) < ∞`, and `N(G_k) ≥ k + 2` -/

/-- Complete bipartite graph `K_{k, (k+1)^k}` on `Fin k ⊕ (Fin k → Fin (k + 1))`. -/
def bipartiteTower (k : ℕ) : SimpleGraph (Fin k ⊕ (Fin k → Fin (k + 1))) where
  Adj x y :=
    match x, y with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

/-- The explicit cone-join family `G_k = K_{k, (k+1)^k} ∨ K₁`. -/
def unboundedCone (k : ℕ) : SimpleGraph (Option (Fin k ⊕ (Fin k → Fin (k + 1)))) :=
  coneJoin (bipartiteTower k)

/-- Every `G_k` is 3-colorable, so `0 < chromCount (unboundedCone k) q` for all `q ≥ 3`. -/
theorem chromCount_unboundedCone_pos (k : ℕ) {q : ℕ} (hq : 3 ≤ q) :
    0 < chromCount (unboundedCone k) q := by
  unfold chromCount dpCount
  rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
  let c : Option (Fin k ⊕ (Fin k → Fin (k + 1))) → Fin q
    | none => ⟨0, by omega⟩
    | some (Sum.inl _) => ⟨1, by omega⟩
    | some (Sum.inr _) => ⟨2, by omega⟩
  refine ⟨⟨c, fun {x y} h heq => ?_⟩⟩
  cases x with
  | none =>
    cases y with
    | none => exact h
    | some s => cases s <;> simp [c, canonicalCover] at heq
  | some s₁ =>
    cases y with
    | none => cases s₁ <;> simp [c, canonicalCover] at heq
    | some s₂ =>
      cases s₁ <;> cases s₂ <;> first | exact h | simp [c, canonicalCover] at heq

/-- Cyclic shift permutation `x ↦ x + s (mod m)` on `Fin m` (`m ≥ 1`). -/
def shiftPerm {m : ℕ} (hm : 0 < m) (s : Fin m) : Equiv.Perm (Fin m) where
  toFun x := ⟨(x.val + s.val) % m, Nat.mod_lt _ hm⟩
  invFun y := ⟨(y.val + (m - s.val)) % m, Nat.mod_lt _ hm⟩
  left_inv x := by
    apply Fin.ext; dsimp only
    have hx := x.isLt; have hs := s.isLt
    rw [Nat.mod_add_mod, show x.val + s.val + (m - s.val) = x.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  right_inv y := by
    apply Fin.ext; dsimp only
    have hy := y.isLt; have hs := s.isLt
    rw [Nat.mod_add_mod, show y.val + (m - s.val) + s.val = y.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-- **Explicit Zero-Coloring Shift Cover**: `dpMin (unboundedCone k) (k + 1) = 0` for all `k ≥ 1`! -/
theorem dpMin_unboundedCone_eq_zero (k : ℕ) :
    dpMin (unboundedCone k) (k + 1) = 0 := by
  let σ : Cover (unboundedCone k) (k + 1) :=
    { trans := fun {x y} _ =>
        match x, y with
        | some (Sum.inl i), some (Sum.inr b) => shiftPerm (Nat.succ_pos k) (b i)
        | some (Sum.inr b), some (Sum.inl i) => (shiftPerm (Nat.succ_pos k) (b i))⁻¹
        | _, _ => 1
      rev := fun {x y} h => by
        cases x with
        | none =>
          cases y with
          | none => exact False.elim h
          | some s₂ => cases s₂ <;> exact (inv_one : (1 : Equiv.Perm (Fin (k + 1)))⁻¹ = 1).symm
        | some s₁ =>
          cases y with
          | none => cases s₁ <;> exact (inv_one : (1 : Equiv.Perm (Fin (k + 1)))⁻¹ = 1).symm
          | some s₂ =>
            cases s₁ with
            | inl i =>
              cases s₂ with
              | inl _ => exact False.elim h
              | inr b => rfl
            | inr b =>
              cases s₂ with
              | inl i => exact (inv_inv _).symm
              | inr _ => exact False.elim h }
  have h0 : dpCount σ = 0 := by
    unfold dpCount
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨c, hc⟩ => ?_⟩
    let c₀ : Fin (k + 1) := c none
    -- Construct the adversarial right-side vertex `b*` forbidding EVERY color `c₀ + (i + 1) mod (k + 1)`
    let bStar : Fin k → Fin (k + 1) := fun i =>
      ⟨((c₀.val + (i.val + 1)) + ((k + 1) - (c (some (Sum.inl i))).val)) % (k + 1),
       Nat.mod_lt _ (Nat.succ_pos k)⟩
    let y : Fin (k + 1) := c (some (Sum.inr bStar))
    -- From apex `none`: `y ≠ c₀`
    have hy_ne_c0 : y ≠ c₀ := by
      have hne := hc (u := none) (v := some (Sum.inr bStar)) trivial
      exact fun heq => hne heq.symm
    -- Compute offset `d = (y - c₀) mod (k + 1)`: since `y ≠ c₀`, `1 ≤ d ≤ k`, so `i = d - 1 : Fin k`!
    let d : ℕ := (y.val + ((k + 1) - c₀.val)) % (k + 1)
    have hd_lt : d < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
    have hd_pos : 0 < d := by
      by_contra h0; push Not at h0
      have hd0 : d = 0 := by omega
      have hcy : c₀.val < k + 1 := c₀.isLt
      have hy_lt : y.val < k + 1 := y.isLt
      have hval : y.val = c₀.val := by
        by_cases hle : c₀.val ≤ y.val
        · have : y.val + (k + 1 - c₀.val) = (y.val - c₀.val) + (k + 1) := by omega
          rw [show d = (y.val + (k + 1 - c₀.val)) % (k + 1) from rfl, this,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0
          omega
        · rw [show d = (y.val + (k + 1 - c₀.val)) % (k + 1) from rfl,
              Nat.mod_eq_of_lt (by omega)] at hd0
          omega
      exact hy_ne_c0 (Fin.ext hval)
    let i : Fin k := ⟨d - 1, by omega⟩
    have hbad := hc (u := some (Sum.inl i)) (v := some (Sum.inr bStar)) trivial
    apply hbad
    change shiftPerm (Nat.succ_pos k) (bStar i) (c (some (Sum.inl i))) = y
    apply Fin.ext
    change ((c (some (Sum.inl i))).val + (bStar i).val) % (k + 1) = y.val
    dsimp only [bStar, i]
    have hca_lt := (c (some (Sum.inl ⟨d - 1, by omega⟩))).isLt
    have hc0_lt := c₀.isLt
    have hy_lt := y.isLt
    rw [Nat.add_mod_mod,
        show (c (some (Sum.inl ⟨d - 1, by omega⟩))).val +
          (c₀.val + (d - 1 + 1) + (k + 1 - (c (some (Sum.inl ⟨d - 1, by omega⟩))).val)) =
          (c₀.val + d) + (k + 1) by omega,
        Nat.add_mod_right]
    dsimp only [d]
    rw [Nat.add_mod_mod,
        show c₀.val + (y.val + (k + 1 - c₀.val)) = y.val + (k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hy_lt]
  exact Nat.eq_zero_of_le_zero (h0 ▸ dpMin_le σ)

/-- **Unbounded Finite Threshold Theorem at Constant `χ = 3` (`unbounded_finite_eqThreshold_chi3`)**:
For every `k ≥ 2`, the explicit 3-colorable graph `G_k = K_{k, (k+1)^k} ∨ K₁` has
- finite threshold `N(G_k) < ∞`, AND
- unboundedly large lower bound `k + 2 ≤ N(G_k)`! -/
theorem unbounded_finite_eqThreshold_chi3 (k : ℕ) (hk : 2 ≤ k) :
    eqThreshold (unboundedCone k) < ⊤ ∧
    ((k + 2 : ℕ) : ℕ∞) ≤ eqThreshold (unboundedCone k) := by
  refine ⟨coneJoin_eqThreshold_lt_top (bipartiteTower k), ?_⟩
  have hpos := chromCount_unboundedCone_pos k (q := k + 1) (by omega)
  have hzero := dpMin_unboundedCone_eq_zero k
  have hne : dpMin (unboundedCone k) (k + 1) ≠ chromCount (unboundedCone k) (k + 1) := by omega
  exact le_eqThreshold_of_ne (unboundedCone k) hne

/-- For every `k ≥ 1`, `G_k` contains a triangle (`none - inl 0 - inr 0`), so `chromCount G_k 2 = 0`
(together with `chromCount_unboundedCone_pos`, this proves exact chromatic number `χ(G_k) = 3`). -/
theorem chromCount_unboundedCone_two_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    chromCount (unboundedCone k) 2 = 0 := by
  unfold chromCount dpCount
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨c, hc⟩ => ?_⟩
  let v0 : Option (Fin k ⊕ (Fin k → Fin (k + 1))) := none
  let v1 : Option (Fin k ⊕ (Fin k → Fin (k + 1))) := some (Sum.inl ⟨0, by omega⟩)
  let v2 : Option (Fin k ⊕ (Fin k → Fin (k + 1))) := some (Sum.inr (fun _ => ⟨0, by omega⟩))
  have h01 : c v0 ≠ c v1 := by simpa [canonicalCover] using hc (u := v0) (v := v1) trivial
  have h02 : c v0 ≠ c v2 := by simpa [canonicalCover] using hc (u := v0) (v := v2) trivial
  have h12 : c v1 ≠ c v2 := by simpa [canonicalCover] using hc (u := v1) (v := v2) trivial
  have := (c v0).isLt; have := (c v1).isLt; have := (c v2).isLt
  have hne01 : (c v0).val ≠ (c v1).val := fun h => h01 (Fin.ext h)
  have hne02 : (c v0).val ≠ (c v2).val := fun h => h02 (Fin.ext h)
  have hne12 : (c v1).val ≠ (c v2).val := fun h => h12 (Fin.ext h)
  omega

/-- **Unbounded Finite Threshold Theorem at Exact Constant `χ = 3`**:
For every `k ≥ 2`, `G_k = K_{k, (k+1)^k} ∨ K₁` has exact chromatic number `χ(G_k) = 3`
(`chromCount G_k 2 = 0` and `0 < chromCount G_k 3`), finite threshold `N(G_k) < ∞`, and
unboundedly large lower bound `k + 2 ≤ N(G_k)`. -/
theorem unbounded_finite_eqThreshold_chi3_exact (k : ℕ) (hk : 2 ≤ k) :
    chromCount (unboundedCone k) 2 = 0 ∧
    0 < chromCount (unboundedCone k) 3 ∧
    eqThreshold (unboundedCone k) < ⊤ ∧
    ((k + 2 : ℕ) : ℕ∞) ≤ eqThreshold (unboundedCone k) :=
  ⟨chromCount_unboundedCone_two_eq_zero (by omega),
   chromCount_unboundedCone_pos k (le_refl 3),
   (unbounded_finite_eqThreshold_chi3 k hk).1,
   (unbounded_finite_eqThreshold_chi3 k hk).2⟩

/-! ## Section 7: Exact Zero Threshold for All Complete Graphs `K_n` -/

/-- Exact descending-factorial lower bound for any cover of `K_n`:
every cover has at least `∏_{i < n} (q - i)` proper colorings (greedy choice order). -/
lemma dpCount_complete_ge_desc (n q : ℕ) (σ : Cover (⊤ : SimpleGraph (Fin n)) q) :
    ∏ i : Fin n, (q - i.val) ≤ dpCount σ := by
  induction n with
  | zero =>
    unfold dpCount
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [Nat.card_eq_fintype_card]
    have : 0 < Fintype.card { c : Fin 0 → Fin q // Proper σ c } :=
      Fintype.card_pos_iff.mpr ⟨⟨Fin.elim0, fun {u _} _ => Fin.elim0 u⟩⟩
    omega
  | succ m ih =>
    -- Restrict `σ` to the first `m` vertices `Fin.castSucc : Fin m → Fin (m + 1)`
    let σ' : Cover (⊤ : SimpleGraph (Fin m)) q :=
      { trans := fun {u v} h =>
          σ.trans (u := u.castSucc) (v := v.castSucc) (fun heq => h (Fin.castSucc_injective m heq))
        rev := fun {u v} h =>
          σ.rev (u := u.castSucc) (v := v.castSucc) (fun heq => h (Fin.castSucc_injective m heq)) }
    have hih := ih σ'
    -- Every proper coloring `c` of `σ'` extends to at least `q - m` colors on `Fin.last m`
    let forbid : { c : Fin m → Fin q // Proper σ' c } → Finset (Fin q) := fun ⟨c, _⟩ =>
      Finset.univ.image fun i : Fin m =>
        σ.trans (u := i.castSucc) (v := Fin.last m) (Fin.castSucc_lt_last i).ne (c i)
    let avail : { c : Fin m → Fin q // Proper σ' c } → Finset (Fin q) := fun c =>
      Finset.univ \ forbid c
    have havail_ge : ∀ c, q - m ≤ (avail c).card := by
      intro c
      have hle : (forbid c).card ≤ m :=
        (Finset.card_image_le).trans (by simp)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    -- Injection from `(c : Proper σ') × (avail c)` into `Proper σ`
    let extFun : (c : { c : Fin m → Fin q // Proper σ' c }) × { a : Fin q // a ∈ avail c } →
        { c : Fin (m + 1) → Fin q // Proper σ c } :=
      fun ⟨⟨c, hc⟩, ⟨a, ha⟩⟩ =>
        ⟨Fin.snoc c a, fun {u v} => by
          refine Fin.lastCases ?_ (fun i => ?_) u
          · refine Fin.lastCases (fun h' _ => False.elim (h' rfl)) (fun j h' heq => ?_) v
            have hnot : a ∉ forbid ⟨c, hc⟩ := (mem_sdiff.mp ha).2
            apply hnot
            refine Finset.mem_image.mpr ⟨j, mem_univ j, ?_⟩
            have hrev := σ.rev (u := j.castSucc) (v := Fin.last m) (Fin.castSucc_lt_last j).ne
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
            rw [hrev] at heq
            have h1 := congrArg (σ.trans (u := j.castSucc) (v := Fin.last m) (Fin.castSucc_lt_last j).ne) heq
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
            exact h1.symm
          · refine Fin.lastCases (fun h' heq => ?_) (fun j h' heq => ?_) v
            · have hnot : a ∉ forbid ⟨c, hc⟩ := (mem_sdiff.mp ha).2
              apply hnot
              refine Finset.mem_image.mpr ⟨i, mem_univ i, ?_⟩
              simpa [Fin.snoc_last, Fin.snoc_castSucc] using heq
            · have hij : i ≠ j := fun h0 => h' (congrArg Fin.castSucc h0)
              have hbad := hc hij
              simp only [Fin.snoc_castSucc] at heq
              exact hbad heq⟩
    have hinj : Function.Injective extFun := by
      rintro ⟨⟨c₁, _⟩, ⟨a₁, _⟩⟩ ⟨⟨c₂, _⟩, ⟨a₂, _⟩⟩ heq
      have hfn := congrArg Subtype.val heq
      have hc_eq : c₁ = c₂ := by
        funext i
        have := congrFun hfn i.castSucc
        simpa [extFun, Fin.snoc_castSucc] using this
      have ha_eq : a₁ = a₂ := by
        have := congrFun hfn (Fin.last m)
        simpa [extFun, Fin.snoc_last] using this
      cases hc_eq; cases ha_eq; rfl
    have hcard_le := Nat.card_le_card_of_injective extFun hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at hcard_le
    have hsum_ge : dpCount σ' * (q - m) ≤
        ∑ c : { c : Fin m → Fin q // Proper σ' c }, Fintype.card { a : Fin q // a ∈ avail c } := by
      calc dpCount σ' * (q - m)
          = ∑ _c : { c : Fin m → Fin q // Proper σ' c }, (q - m) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, dpCount, Nat.card_eq_fintype_card]
        _ ≤ ∑ c : { c : Fin m → Fin q // Proper σ' c }, Fintype.card { a : Fin q // a ∈ avail c } :=
              Finset.sum_le_sum fun c _ => by rw [Fintype.card_coe]; exact havail_ge c
    rw [Fin.prod_univ_castSucc]
    calc (∏ i : Fin m, (q - i.val)) * (q - m)
        ≤ dpCount σ' * (q - m) := Nat.mul_le_mul_right _ hih
      _ ≤ dpCount σ := hsum_ge.trans hcard_le

/-- Exact descending-factorial formula for `chromCount K_n q`. -/
lemma chromCount_complete_eq_desc (n q : ℕ) :
    chromCount (⊤ : SimpleGraph (Fin n)) q = ∏ i : Fin n, (q - i.val) := by
  apply le_antisymm _ (dpCount_complete_ge_desc n q (canonicalCover ⊤ q))
  induction n with
  | zero =>
    change dpCount (canonicalCover (⊤ : SimpleGraph (Fin 0)) q) ≤ _
    unfold dpCount
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [Nat.card_eq_fintype_card]
    have : Subsingleton { c : Fin 0 → Fin q // Proper (canonicalCover ⊤ q) c } :=
      ⟨fun ⟨_, _⟩ ⟨_, _⟩ => Subtype.ext (_root_.funext fun x => Fin.elim0 x)⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr this
  | succ m ih =>
    let forbid : { c : Fin m → Fin q // Proper (canonicalCover ⊤ q) c } → Finset (Fin q) :=
      fun ⟨c, _⟩ => Finset.univ.image c
    have hforbid_card : ∀ c, (forbid c).card = m := by
      intro ⟨c, hc⟩
      rw [Finset.card_image_of_injective _ (fun i j heq => by
        by_contra hne; exact hc hne heq), Finset.card_univ, Fintype.card_fin]
    let e : { c : Fin (m + 1) → Fin q // Proper (canonicalCover ⊤ q) c } →
        (c : { c : Fin m → Fin q // Proper (canonicalCover ⊤ q) c }) ×
          { a : Fin q // a ∈ Finset.univ \ forbid c } :=
      fun ⟨c, hc⟩ =>
        ⟨⟨fun i => c i.castSucc, fun {i j} hij => hc (fun h0 => hij (Fin.castSucc_injective m h0))⟩,
         ⟨c (Fin.last m), mem_sdiff.mpr ⟨mem_univ _, fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨i, _, heq⟩
            exact hc (Fin.castSucc_lt_last i).ne heq⟩⟩⟩
    have hinj : Function.Injective e := by
      rintro ⟨c₁, _⟩ ⟨c₂, _⟩ heq
      apply Subtype.ext; funext x
      refine Fin.lastCases ?_ (fun i => ?_) x
      · have h1 := congrArg (fun p => p.2.1) heq
        simpa [e] using h1
      · have h1 := congrFun (congrArg (fun p => p.1.1) heq) i
        simpa [e] using h1
    have hle := Nat.card_le_card_of_injective e hinj
    rw [Nat.card_eq_fintype_card (α := { c : Fin (m + 1) → Fin q // Proper (canonicalCover ⊤ q) c }),
        Nat.card_eq_fintype_card, Fintype.card_sigma] at hle
    have hle' : Fintype.card { c : Fin (m + 1) → Fin q // Proper (canonicalCover ⊤ q) c } ≤
        chromCount (⊤ : SimpleGraph (Fin m)) q * (q - m) := by
      refine hle.trans (le_of_eq ?_)
      refine (Finset.sum_congr (g := fun _ => q - m) rfl fun c _ => ?_).trans ?_
      · rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hforbid_card c]
      · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, chromCount, dpCount,
            Nat.card_eq_fintype_card]
    rw [Fin.prod_univ_castSucc]
    change Nat.card { c : Fin (m + 1) → Fin q // Proper (canonicalCover ⊤ q) c } ≤ _
    rw [Nat.card_eq_fintype_card]
    exact hle'.trans (Nat.mul_le_mul_right _ ih)

/-- **Exact Zero Threshold for All Complete Graphs (`eqThreshold_complete_eq_zero`)**:
`dpMin K_n q = chromCount K_n q` for EVERY `n, q : ℕ`, so `N(K_n) = 0`! -/
theorem dpMin_complete_eq_chromCount (n q : ℕ) :
    dpMin (⊤ : SimpleGraph (Fin n)) q = chromCount (⊤ : SimpleGraph (Fin n)) q := by
  apply le_antisymm (dpMin_le_chromCount ⊤ q)
  obtain ⟨σ, hσ⟩ := exists_minimizer (⊤ : SimpleGraph (Fin n)) q
  rw [← hσ, chromCount_complete_eq_desc]
  exact dpCount_complete_ge_desc n q σ

theorem eqThreshold_complete_eq_zero (n : ℕ) :
    eqThreshold (⊤ : SimpleGraph (Fin n)) = 0 :=
  le_antisymm (eqThreshold_le_of_forall ⊤ 0 fun q _ => dpMin_complete_eq_chromCount n q)
    bot_le

end
end DPThreshold
