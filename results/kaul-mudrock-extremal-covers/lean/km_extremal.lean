module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Even
public import Mathlib.Tactic

/-!
# Kaul–Mudrock Extremal DP-Covers: Asymptotics, Cone Joins, and Non-Adherence

This self-contained Lean 4 module unconditionally resolves the remaining open questions of
Kaul and Mudrock, *On the chromatic polynomial and counting DP-colorings of graphs*,
`arXiv:1904.07697` (v1 & v2 / *Adv. Appl. Math.* 123 (2021) 102131):

1. **Core Extremal-Cover & Gauge-Frame Engine**:
   Full and partial `q`-fold DP-covers (`dpMinPartial_eq_dpMin`), exact gauge invariance
   (`dpCount_gaugeTransform`), Whitney inclusion–exclusion (`dpCount_eq_sum_powerset`,
   `chromCount_eq_sum_powerset`), spanning-tree potentials, exact forest and triangle formulas,
   and union-bound Inequality (1) (`prod_pow_sub_prod_le`, `pow_comps_sub_N_le_sum_edge_moved`).
2. **Kaul–Mudrock v1 Q8 / v2 Q9 & Sharp Girth-`g` Asymptotics**:
   - `kaul_mudrock_q9_asymptotic_bound`: for every `n`-vertex simple graph `G` (`n ≥ 3`) and
     every `q ≥ 1`, `P(G, q) - P_DP(G, q) ≤ 2^|E(G)| * q^(n - 3)`.
   - `odd_girth_asymptotic_bound`: for odd girth `≥ g`, `P(G, q) - P_DP(G, q) ≤ 2^|E(G)| * q^(n - g)`.
   - `even_girth_strict_separation` & `even_girth_dpMin_lt_chromCount`: for even girth `g ≥ 4`
     with a `g`-cycle, `P(G, q) - P_DP(G, q) ≥ q^(n - g + 1) - 2^|E(G)| * q^(n - g)` (`q ≥ 2`),
     hence `P_DP(G, q) < P(G, q)` for all `q > 2^|E(G)|`.
3. **Kaul–Mudrock v1 Q11 / v2 Q12 (Cone Join Exactness & Unique Extremal Cover Rigidity)**:
   For every finite simple graph `G` and every `q ≥ 2^|E(G ∨ K₁)|` (in particular every
   `q > 2^|E(G ∨ K₁)| * |E(G ∨ K₁)|`), `dpMin (coneJoin G) q = chromCount (coneJoin G) q` and
   every full `q`-cover not gauge-equivalent to `canonicalCover` has strictly larger DP count.
4. **Kaul–Mudrock v2 Q15 (Disproof of Chromatic-Adherence via `G₁₀ = Θ(2, 3, 3, 4)`)**:
   Exact generalized theta cover formula for 4-path theta graphs `Theta4`, proving that
   `G₁₀ = Θ(2, 3, 3, 4)` satisfies `chromCount G₁₀ 2 = 0`, `chromCount G₁₀ 3 = dpMin G₁₀ 3 = 414`,
   and `dpMin G₁₀ q < chromCount G₁₀ q` for every `q ≥ 4`.
-/

@[expose] public section
set_option autoImplicit false

namespace KMExtremal

open Finset

/-! ## Section 1: Finite Simple Graphs, Full & Partial DP-Covers, and Gauge Invariance -/

section CoreDefs

/-- An undirected loopless simple graph on vertex type `V`. -/
structure FinGraph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

/-- Color set `{0, …, q - 1}` for a `q`-fold cover. -/
abbrev Lab (q : ℕ) := Fin q

/-- A full `q`-fold DP-cover assigns a permutation to each oriented edge, with reverse
orientation carrying the inverse permutation. -/
structure Cover {V : Type*} (G : FinGraph V) (q : ℕ) where
  trans : ∀ {u v : V}, G.adj u v → Equiv.Perm (Lab q)
  rev : ∀ {u v : V} (h : G.adj u v), trans (G.symm h) = (trans h).symm

/-- A partial `q`-fold DP-cover assigns a symmetric partial matching to each edge. -/
structure PartialCover {V : Type*} (G : FinGraph V) (q : ℕ) where
  matchFun : ∀ {u v : V}, G.adj u v → Lab q → Option (Lab q)
  symm_match : ∀ {u v : V} (h : G.adj u v) (a b : Lab q),
    matchFun h a = some b ↔ matchFun (G.symm h) b = some a

/-- Embed a full cover as a partial cover. -/
def Cover.toPartial {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover G q) : PartialCover G q where
  matchFun h a := some (σ.trans h a)
  symm_match h a b := by
    simp only [Option.some.injEq, σ.rev h]
    exact eq_comm.trans (Equiv.symm_apply_eq (σ.trans h)).symm

/-- Proper coloring of a full DP-cover. -/
def Proper {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover G q) (x : V → Lab q) : Prop :=
  ∀ {u v : V} (h : G.adj u v), σ.trans h (x u) ≠ x v

/-- Proper coloring of a partial DP-cover. -/
def ProperPartial {V : Type*} {G : FinGraph V} {q : ℕ} (M : PartialCover G q) (x : V → Lab q) :
    Prop :=
  ∀ {u v : V} (h : G.adj u v), M.matchFun h (x u) ≠ some (x v)

lemma properPartial_toPartial_iff {V : Type*} {G : FinGraph V} {q : ℕ}
    (σ : Cover G q) (x : V → Lab q) :
    ProperPartial σ.toPartial x ↔ Proper σ x := by
  simp [ProperPartial, Proper, Cover.toPartial]

/-- Canonical (identity) `q`-fold cover, whose proper colorings are ordinary proper `q`-colorings. -/
def canonicalCover {V : Type*} (G : FinGraph V) (q : ℕ) : Cover G q where
  trans _ := 1
  rev _ := rfl

/-- Gauge transformation of a cover `σ` by vertex permutations `g : V → Perm (Fin q)`. -/
def gaugeTransform {V : Type*} {G : FinGraph V} {q : ℕ}
    (σ : Cover G q) (g : V → Equiv.Perm (Lab q)) : Cover G q where
  trans {u v} h := (g v).symm * (σ.trans h * g u)
  rev {u v} h := by
    rw [σ.rev h]
    simp [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]

lemma cover_ext {V : Type*} {G : FinGraph V} {q : ℕ} {σ₁ σ₂ : Cover G q}
    (h : ∀ {u v : V} (hadj : G.adj u v), σ₁.trans hadj = σ₂.trans hadj) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂
  congr
  funext u v hadj
  exact h hadj

lemma gaugeTransform_one {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover G q) :
    gaugeTransform σ (fun _ => 1) = σ := by
  apply cover_ext
  intro u v h
  simp [gaugeTransform, ← Equiv.Perm.inv_def]

lemma gaugeTransform_comp {V : Type*} {G : FinGraph V} {q : ℕ}
    (σ : Cover G q) (g₁ g₂ : V → Equiv.Perm (Lab q)) :
    gaugeTransform (gaugeTransform σ g₁) g₂ = gaugeTransform σ (fun v => g₁ v * g₂ v) := by
  apply cover_ext
  intro u v h
  simp [gaugeTransform, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]

/-- Two full covers are gauge-equivalent if one is a gauge transformation of the other. -/
def GaugeEquiv {V : Type*} {G : FinGraph V} {q : ℕ} (σ₁ σ₂ : Cover G q) : Prop :=
  ∃ g : V → Equiv.Perm (Lab q), σ₂ = gaugeTransform σ₁ g

lemma GaugeEquiv.refl {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover G q) :
    GaugeEquiv σ σ :=
  ⟨fun _ => 1, (gaugeTransform_one σ).symm⟩

lemma GaugeEquiv.symm {V : Type*} {G : FinGraph V} {q : ℕ} {σ₁ σ₂ : Cover G q}
    (h : GaugeEquiv σ₁ σ₂) : GaugeEquiv σ₂ σ₁ := by
  rcases h with ⟨g, rfl⟩
  refine ⟨fun v => (g v).symm, ?_⟩
  rw [gaugeTransform_comp]
  have h1 : (fun v => g v * (g v).symm) = fun _ => 1 := by
    funext v
    exact mul_inv_cancel (g v)
  rw [h1, gaugeTransform_one]

lemma GaugeEquiv.trans {V : Type*} {G : FinGraph V} {q : ℕ} {σ₁ σ₂ σ₃ : Cover G q}
    (h₁₂ : GaugeEquiv σ₁ σ₂) (h₂₃ : GaugeEquiv σ₂ σ₃) : GaugeEquiv σ₁ σ₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩
  rcases h₂₃ with ⟨g₂, rfl⟩
  exact ⟨fun v => g₁ v * g₂ v, gaugeTransform_comp σ₁ g₁ g₂⟩

end CoreDefs

section ClassicalCore

open scoped Classical
noncomputable section

/-- Any injective partial map on `Fin q` extends to a bijection `Equiv.Perm (Fin q)`. -/
lemma extend_partial_matching {q : ℕ} (f : Lab q → Option (Lab q))
    (hinj : ∀ a b c, f a = some c → f b = some c → a = b) :
    ∃ π : Equiv.Perm (Lab q), ∀ a b, f a = some b → π a = b := by
  let dom : Finset (Lab q) := Finset.univ.filter (fun a => (f a).isSome)
  let rng : Finset (Lab q) := Finset.univ.filter (fun b => ∃ a, f a = some b)
  have hcard : dom.card = rng.card := by
    refine Finset.card_bij (fun a ha => (f a).get (mem_filter.mp ha).2) ?_ ?_ ?_
    · intro a ha
      simp only [rng, mem_filter, mem_univ, true_and]
      exact ⟨a, (Option.some_get (mem_filter.mp ha).2).symm⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : f a₁ = some ((f a₁).get (mem_filter.mp ha₁).2) := (Option.some_get _).symm
      have h2 : f a₂ = some ((f a₂).get (mem_filter.mp ha₂).2) := (Option.some_get _).symm
      rw [← heq] at h2
      exact hinj a₁ a₂ _ h1 h2
    · intro b hb
      obtain ⟨a, ha⟩ := (mem_filter.mp hb).2
      refine ⟨a, mem_filter.mpr ⟨mem_univ a, by simp [ha]⟩, ?_⟩
      simp [ha]
  have hcompl : (Finset.univ \ dom).card = (Finset.univ \ rng).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ dom),
        Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ rng), hcard]
  have heq_card : Fintype.card {a : Lab q // a ∉ dom} = Fintype.card {b : Lab q // b ∉ rng} := by
    have h1 : Fintype.card {a : Lab q // a ∉ dom} = (Finset.univ \ dom).card := by
      rw [Fintype.card_subtype]
      congr 1; ext a; simp
    have h2 : Fintype.card {b : Lab q // b ∉ rng} = (Finset.univ \ rng).card := by
      rw [Fintype.card_subtype]
      congr 1; ext b; simp
    omega
  obtain ⟨eRem⟩ := Fintype.card_eq.mp heq_card
  let toFun (a : Lab q) : Lab q :=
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
      have hsub : eRem ⟨a₁, h1⟩ = eRem ⟨a₂, h2⟩ := Subtype.ext heq
      exact congrArg Subtype.val (eRem.injective hsub)
  refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hto_inj), ?_⟩
  intro a b hab
  change toFun a = b
  have ha : a ∈ dom := mem_filter.mpr ⟨mem_univ a, by simp [hab]⟩
  simp only [toFun, ha, ↓reduceDIte]
  simp [hab]

/-- Every partial cover extends to a full cover with no more proper colorings. -/
lemma PartialCover.exists_full_extension {V : Type*} [LinearOrder V] {G : FinGraph V} {q : ℕ}
    (M : PartialCover G q) :
    ∃ σ : Cover G q, ∀ x : V → Lab q, Proper σ x → ProperPartial M x := by
  have hper : ∀ (u v : V) (h : G.adj u v), u < v →
      ∃ π : Equiv.Perm (Lab q), ∀ a b, M.matchFun h a = some b → π a = b := by
    intro u v h _
    apply extend_partial_matching (M.matchFun h)
    intro a b c ha hb
    have ha' := (M.symm_match h a c).mp ha
    have hb' := (M.symm_match h b c).mp hb
    rw [ha'] at hb'
    exact Option.some.inj hb'
  let choosePerm (u v : V) (h : G.adj u v) : Equiv.Perm (Lab q) :=
    if hlt : u < v then Classical.choose (hper u v h hlt)
    else (Classical.choose (hper v u (G.symm h) (lt_of_le_of_ne (le_of_not_gt hlt)
      (fun heq => G.loopless u (heq ▸ h))))).symm
  let σ : Cover G q :=
    { trans := fun {u v} h => choosePerm u v h
      rev := fun {u v} h => by
        dsimp only [choosePerm]
        by_cases hlt : u < v
        · have hgt : ¬ v < u := not_lt_of_gt hlt
          simp [hlt, hgt]
        · have hne : v ≠ u := fun heq => G.loopless u (heq ▸ h)
          have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) hne
          simp [hlt, hgt] }
  refine ⟨σ, fun x hx u v h hmatch => ?_⟩
  apply hx h
  change choosePerm u v h (x u) = x v
  dsimp only [choosePerm]
  by_cases hlt : u < v
  · simp only [hlt, ↓reduceDIte]
    exact Classical.choose_spec (hper u v h hlt) (x u) (x v) hmatch
  · have hne : v ≠ u := fun heq => G.loopless u (heq ▸ h)
    have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) hne
    simp only [hlt, ↓reduceDIte]
    have hrev := (M.symm_match h (x u) (x v)).mp hmatch
    have hspec := Classical.choose_spec (hper v u (G.symm h) hgt) (x v) (x u) hrev
    exact (Equiv.symm_apply_eq _).mpr hspec.symm

def dpCount {V : Type*} [Fintype V] {G : FinGraph V} {q : ℕ} (σ : Cover G q) : ℕ :=
  Fintype.card {x : V → Lab q // Proper σ x}

def dpCountPartial {V : Type*} [Fintype V] {G : FinGraph V} {q : ℕ} (M : PartialCover G q) : ℕ :=
  Fintype.card {x : V → Lab q // ProperPartial M x}

def chromCount {V : Type*} [Fintype V] (G : FinGraph V) (q : ℕ) : ℕ :=
  dpCount (canonicalCover G q)

def dpMin {V : Type*} [Fintype V] (G : FinGraph V) (q : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ σ : Cover G q, dpCount σ = m}

def dpMinPartial {V : Type*} [Fintype V] (G : FinGraph V) (q : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ M : PartialCover G q, dpCountPartial M = m}

lemma dpMin_le {V : Type*} [Fintype V] {G : FinGraph V} {q : ℕ} (σ : Cover G q) :
    dpMin G q ≤ dpCount σ :=
  Nat.sInf_le ⟨σ, rfl⟩

lemma dpMin_le_chromCount {V : Type*} [Fintype V] (G : FinGraph V) (q : ℕ) :
    dpMin G q ≤ chromCount G q :=
  dpMin_le (canonicalCover G q)

lemma exists_minimizer {V : Type*} [Fintype V] (G : FinGraph V) (q : ℕ) :
    ∃ σ : Cover G q, dpCount σ = dpMin G q :=
  Nat.sInf_mem (s := {m : ℕ | ∃ σ : Cover G q, dpCount σ = m})
    ⟨chromCount G q, canonicalCover G q, rfl⟩

/-- Minimizing over partial DP-covers equals minimizing over full DP-covers. -/
theorem dpMinPartial_eq_dpMin {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) (q : ℕ) :
    dpMinPartial G q = dpMin G q := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_minimizer G q
    rw [← hσ]
    refine Nat.sInf_le ⟨σ.toPartial, ?_⟩
    unfold dpCountPartial dpCount
    convert Fintype.card_congr (Equiv.subtypeEquivRight fun x => properPartial_toPartial_iff σ x)
  · obtain ⟨M, hM⟩ : ∃ M : PartialCover G q, dpCountPartial M = dpMinPartial G q :=
      Nat.sInf_mem (s := {m : ℕ | ∃ M : PartialCover G q, dpCountPartial M = m})
        ⟨dpCountPartial (canonicalCover G q).toPartial, (canonicalCover G q).toPartial, rfl⟩
    obtain ⟨σ, hσ⟩ := M.exists_full_extension
    rw [← hM]
    calc dpMin G q ≤ dpCount σ := dpMin_le σ
      _ ≤ dpCountPartial M := by
        unfold dpCount dpCountPartial
        have hle := @Fintype.card_le_of_injective _ _ _ _
          (fun x : {x : V → Lab q // Proper σ x} =>
            (⟨x.val, hσ x.val x.property⟩ : {x : V → Lab q // ProperPartial M x}))
          (fun x y h => Subtype.ext (Subtype.mk.inj h))
        convert hle

/-- Exact gauge invariance of `dpCount`. -/
theorem dpCount_gaugeTransform {V : Type*} [Fintype V] {G : FinGraph V} {q : ℕ}
    (σ : Cover G q) (g : V → Equiv.Perm (Lab q)) :
    dpCount (gaugeTransform σ g) = dpCount σ := by
  unfold dpCount
  refine Fintype.card_congr
    { toFun := fun x => ⟨fun v => g v (x.val v), fun {u v} h hm => by
        apply x.property h
        dsimp only [gaugeTransform, Equiv.Perm.mul_apply]
        rw [hm]
        exact (g v).symm_apply_apply _⟩
      invFun := fun x => ⟨fun v => (g v).symm (x.val v), fun {u v} h hm => by
        apply x.property h
        dsimp only [gaugeTransform, Equiv.Perm.mul_apply] at hm
        have := congrArg (g v) hm
        simpa using this⟩
      left_inv := fun x => Subtype.ext (funext fun v => (g v).symm_apply_apply _)
      right_inv := fun x => Subtype.ext (funext fun v => (g v).apply_symm_apply _) }

lemma dpCount_eq_of_gaugeEquiv {V : Type*} [Fintype V] {G : FinGraph V} {q : ℕ}
    {σ₁ σ₂ : Cover G q} (h : GaugeEquiv σ₁ σ₂) : dpCount σ₁ = dpCount σ₂ := by
  rcases h with ⟨g, rfl⟩
  exact (dpCount_gaugeTransform σ₁ g).symm

/-! ## Section 2: Moved Points, Fixed Sets, Derangements, and Inequality (1) -/

def moved {q : ℕ} (π : Equiv.Perm (Lab q)) : ℕ :=
  (Finset.univ.filter (fun c : Lab q => π c ≠ c)).card

def fixSet {q : ℕ} (F : Finset (Equiv.Perm (Lab q))) : Finset (Lab q) :=
  Finset.univ.filter (fun c : Lab q => ∀ π ∈ F, π c = c)

lemma moved_one {q : ℕ} : moved (1 : Equiv.Perm (Lab q)) = 0 := by
  simp [moved]

lemma moved_le {q : ℕ} (π : Equiv.Perm (Lab q)) : moved π ≤ q := by
  calc moved π ≤ (Finset.univ : Finset (Lab q)).card := card_filter_le _ _
    _ = q := by simp [Lab]

lemma moved_symm {q : ℕ} (π : Equiv.Perm (Lab q)) : moved π.symm = moved π := by
  unfold moved
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and, ne_eq]
  constructor <;> intro h heq <;> apply h
  · exact (Equiv.symm_apply_eq π).mpr heq.symm
  · exact ((Equiv.symm_apply_eq π).mp heq).symm

lemma moved_mul_le {q : ℕ} (π₁ π₂ : Equiv.Perm (Lab q)) :
    moved (π₁ * π₂) ≤ moved π₁ + moved π₂ := by
  unfold moved
  have hsub : Finset.univ.filter (fun c : Lab q => (π₁ * π₂) c ≠ c) ⊆
      Finset.univ.filter (fun c : Lab q => π₁ c ≠ c) ∪
      Finset.univ.filter (fun c : Lab q => π₂ c ≠ c) := by
    intro c hc
    have hc' : π₁ (π₂ c) ≠ c := (mem_filter.mp hc).2
    simp only [mem_union, mem_filter, mem_univ, true_and, ne_eq]
    by_cases h2 : π₂ c = c
    · left; rwa [h2] at hc'
    · right; exact h2
  exact (card_le_card hsub).trans (card_union_le _ _)

lemma moved_eq_zero_iff {q : ℕ} (π : Equiv.Perm (Lab q)) : moved π = 0 ↔ π = 1 := by
  unfold moved
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    apply Equiv.ext
    intro c
    by_contra hne
    exact h (mem_univ c) hne
  · rintro rfl c _
    simp

lemma moved_ge_two_of_ne_one {q : ℕ} {π : Equiv.Perm (Lab q)} (h : π ≠ 1) : 2 ≤ moved π := by
  have hne0 : moved π ≠ 0 := fun h0 => h ((moved_eq_zero_iff π).mp h0)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
  have hmc : π c ≠ c := (mem_filter.mp hc).2
  have hmpc : π (π c) ≠ π c := fun heq => hmc (π.injective heq)
  have hsub : ({c, π c} : Finset (Lab q)) ⊆ Finset.univ.filter (fun x : Lab q => π x ≠ x) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hmc⟩
    · exact mem_filter.mpr ⟨mem_univ _, hmpc⟩
  calc 2 = ({c, π c} : Finset (Lab q)).card := (card_pair hmc.symm).symm
    _ ≤ moved π := card_le_card hsub

lemma fixSet_card_add_moved {q : ℕ} (π : Equiv.Perm (Lab q)) :
    (fixSet {π}).card + moved π = q := by
  have h1 : fixSet {π} = Finset.univ.filter (fun c : Lab q => π c = c) := by
    ext c; simp [fixSet]
  rw [h1, moved]
  simpa [Lab] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Lab q)))
    (fun c : Lab q => π c = c)

lemma fixSet_card_le {q : ℕ} (F : Finset (Equiv.Perm (Lab q))) : (fixSet F).card ≤ q := by
  calc (fixSet F).card ≤ (Finset.univ : Finset (Lab q)).card := card_filter_le _ _
    _ = q := by simp [Lab]

lemma card_sub_fixSet_le_sum_moved {q : ℕ} (F : Finset (Equiv.Perm (Lab q))) :
    q - (fixSet F).card ≤ ∑ π ∈ F, moved π := by
  have hcompl : (Finset.univ \ fixSet F).card = q - (fixSet F).card := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _)]
    simp [Lab]
  rw [← hcompl]
  have hsub : Finset.univ \ fixSet F ⊆
      F.biUnion (fun π => Finset.univ.filter (fun c : Lab q => π c ≠ c)) := by
    intro c hc
    simp only [mem_sdiff, mem_univ, true_and, fixSet, mem_filter, not_forall] at hc
    obtain ⟨π, hπ, hne⟩ := hc
    exact mem_biUnion.mpr ⟨π, hπ, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  exact (card_le_card hsub).trans Finset.card_biUnion_le

/-- Cyclic shift permutation `x ↦ (x + c) mod q` on `Fin q`. -/
def cyclicShift {q : ℕ} (c : Lab q) : Equiv.Perm (Lab q) where
  toFun x := ⟨(x.val + c.val) % q, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro hq; subst hq; exact Fin.elim0 c))⟩
  invFun x := ⟨(x.val + (q - c.val)) % q, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro hq; subst hq; exact Fin.elim0 c))⟩
  left_inv x := by
    apply Fin.ext
    dsimp only
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) x.isLt
    have hc : c.val ≤ q := le_of_lt c.isLt
    rw [Nat.mod_add_mod]
    have hsum : x.val + c.val + (q - c.val) = x.val + q := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  right_inv x := by
    apply Fin.ext
    dsimp only
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) x.isLt
    have hc : c.val ≤ q := le_of_lt c.isLt
    rw [Nat.mod_add_mod]
    have hsum : x.val + (q - c.val) + c.val = x.val + q := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

/-- Explicit fixed-point-free permutation (derangement) on `Fin q` for `q ≥ 2`. -/
def derange (q : ℕ) (hq : 2 ≤ q) : Equiv.Perm (Lab q) :=
  cyclicShift ⟨1, by omega⟩

lemma derange_ne {q : ℕ} (hq : 2 ≤ q) (x : Lab q) : derange q hq x ≠ x := by
  intro heq
  have hval : (x.val + 1) % q = x.val := congrArg Fin.val heq
  by_cases hx : x.val + 1 < q
  · rw [Nat.mod_eq_of_lt hx] at hval; omega
  · have hx' : x.val + 1 = q := by omega
    rw [hx', Nat.mod_self] at hval; omega

lemma derange_symm_ne {q : ℕ} (hq : 2 ≤ q) (x : Lab q) : (derange q hq).symm x ≠ x := by
  intro heq
  apply derange_ne hq x
  exact ((Equiv.symm_apply_eq (derange q hq)).mp heq).symm

lemma moved_derange {q : ℕ} (hq : 2 ≤ q) : moved (derange q hq) = q := by
  unfold moved
  have hfilt : Finset.univ.filter (fun c : Lab q => derange q hq c ≠ c) = Finset.univ := by
    ext c
    simp [derange_ne hq c]
  rw [hfilt]
  simp [Lab]

/-- General product-difference estimate (Inequality (1)):
if `a i ≤ q` and `q - a i ≤ d i`, then `∏ a i ≤ q^|S|` and
`q^|S| - ∏ a i ≤ q^(|S| - 1) * ∑ d i`. -/
lemma prod_pow_sub_prod_le {ι : Type*} (S : Finset ι) (q : ℕ) (a d : ι → ℕ)
    (hle : ∀ i ∈ S, a i ≤ q) (hdiff : ∀ i ∈ S, q - a i ≤ d i) :
    ∏ i ∈ S, a i ≤ q ^ S.card ∧
    q ^ S.card - ∏ i ∈ S, a i ≤ q ^ (S.card - 1) * ∑ i ∈ S, d i := by
  induction S using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have hle_s : ∀ i ∈ s, a i ≤ q := fun i hi => hle i (mem_insert_of_mem hi)
    have hdiff_s : ∀ i ∈ s, q - a i ≤ d i := fun i hi => hdiff i (mem_insert_of_mem hi)
    obtain ⟨hprod_le, hsub_le⟩ := ih hle_s hdiff_s
    have hax : a x ≤ q := hle x (mem_insert_self x s)
    have hdx : q - a x ≤ d x := hdiff x (mem_insert_self x s)
    rw [card_insert_of_notMem hx, Finset.prod_insert hx, Finset.sum_insert hx]
    constructor
    · rw [pow_succ']
      exact Nat.mul_le_mul hax hprod_le
    · rw [Nat.add_sub_cancel, pow_succ']
      have hsplit : q * q ^ s.card - a x * ∏ i ∈ s, a i =
          (q - a x) * q ^ s.card + a x * (q ^ s.card - ∏ i ∈ s, a i) := by
        zify [hax, hprod_le, Nat.mul_le_mul hax hprod_le]
        ring
      rw [hsplit]
      have hterm1 : (q - a x) * q ^ s.card ≤ q ^ s.card * d x := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hdx
      have hterm2 : a x * (q ^ s.card - ∏ i ∈ s, a i) ≤ q ^ s.card * ∑ i ∈ s, d i := by
        by_cases hs0 : s.card = 0
        · have hs_emp : s = ∅ := Finset.card_eq_zero.mp hs0
          subst hs_emp; simp
        · have hpow : q * q ^ (s.card - 1) = q ^ s.card := by
            conv_rhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ']
          calc a x * (q ^ s.card - ∏ i ∈ s, a i)
              ≤ q * (q ^ (s.card - 1) * ∑ i ∈ s, d i) := Nat.mul_le_mul hax hsub_le
            _ = (q * q ^ (s.card - 1)) * ∑ i ∈ s, d i := by ring
            _ = q ^ s.card * ∑ i ∈ s, d i := by rw [hpow]
      calc (q - a x) * q ^ s.card + a x * (q ^ s.card - ∏ i ∈ s, a i)
          ≤ q ^ s.card * d x + q ^ s.card * ∑ i ∈ s, d i := Nat.add_le_add hterm1 hterm2
        _ = q ^ s.card * (d x + ∑ i ∈ s, d i) := by ring

/-! ## Section 3: Whitney Inclusion–Exclusion, Components, Rank, and Exact Subgraph Counts -/

section GraphSetup

variable {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)

/-- Canonical oriented edge set `{ (u, v) | u < v ∧ G.adj u v }`. -/
def edges : Finset (V × V) :=
  Finset.univ.filter (fun e : V × V => e.1 < e.2 ∧ G.adj e.1 e.2)

lemma mem_edges_iff {e : V × V} : e ∈ edges G ↔ e.1 < e.2 ∧ G.adj e.1 e.2 := by
  simp [edges]

lemma adj_of_mem_edges {e : V × V} (he : e ∈ edges G) : G.adj e.1 e.2 :=
  (mem_edges_iff G).mp he |>.2

lemma lt_of_mem_edges {e : V × V} (he : e ∈ edges G) : e.1 < e.2 :=
  (mem_edges_iff G).mp he |>.1

/-- Canonical oriented representation of an undirected pair `{u, v}`. -/
def canonEdge (u v : V) : V × V :=
  if u < v then (u, v) else (v, u)

lemma canonEdge_mem_edges {u v : V} (h : G.adj u v) : canonEdge u v ∈ edges G := by
  unfold canonEdge
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · simp [hlt, mem_edges_iff, h]
  · exact False.elim (G.loopless u h)
  · have hnot : ¬ u < v := not_lt_of_gt hgt
    simp [hnot, mem_edges_iff, hgt, G.symm h]

omit [Fintype V] in
lemma canonEdge_symm (u v : V) : canonEdge u v = canonEdge v u := by
  unfold canonEdge
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hnot : ¬ v < u := not_lt_of_gt hlt
    simp [hlt, hnot]
  · simp
  · have hnot : ¬ u < v := not_lt_of_gt hgt
    simp [hgt, hnot]

def allMatch {q : ℕ} (σ : Cover G q) (A : Finset (V × V)) (x : V → Lab q) : Prop :=
  ∀ e ∈ A, ∀ h : G.adj e.1 e.2, σ.trans h (x e.1) = x e.2

def N {q : ℕ} (σ : Cover G q) (A : Finset (V × V)) : ℕ :=
  Fintype.card {x : V → Lab q // allMatch G σ A x}

lemma proper_iff_no_edge_match {q : ℕ} (σ : Cover G q) (x : V → Lab q) :
    Proper σ x ↔ ∀ e ∈ edges G, ∀ h : G.adj e.1 e.2, σ.trans h (x e.1) ≠ x e.2 := by
  constructor
  · intro hx e _ h; exact hx h
  · intro hx u v h
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact hx (u, v) ((mem_edges_iff G).mpr ⟨hlt, h⟩) h
    · exact False.elim (G.loopless u h)
    · intro hm
      apply hx (v, u) ((mem_edges_iff G).mpr ⟨hgt, G.symm h⟩) (G.symm h)
      rw [σ.rev h]
      exact (Equiv.symm_apply_eq _).mpr hm.symm

/-- Whitney inclusion–exclusion expansion of `dpCount σ` over `A ⊆ edges G`. -/
theorem dpCount_eq_sum_powerset {q : ℕ} (σ : Cover G q) :
    (dpCount σ : ℝ) =
      ∑ A ∈ (edges G).powerset, (-1 : ℝ) ^ A.card * (N G σ A : ℝ) := by
  have hN (A : Finset (V × V)) :
      (N G σ A : ℝ) = ∑ x : V → Lab q, if allMatch G σ A x then (1 : ℝ) else 0 := by
    unfold N
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : allMatch G σ A x <;> simp [hx]
  have hdp : (dpCount σ : ℝ) = ∑ x : V → Lab q, if Proper σ x then (1 : ℝ) else 0 := by
    unfold dpCount
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : Proper σ x <;> simp [hx]
  simp_rw [hN, Finset.mul_sum]
  rw [Finset.sum_comm, hdp]
  apply Finset.sum_congr rfl
  intro x _
  let bad : Finset (V × V) :=
    (edges G).filter (fun e => ∃ h : G.adj e.1 e.2, σ.trans h (x e.1) = x e.2)
  have hmatch_iff (A : Finset (V × V)) (hA : A ⊆ edges G) :
      allMatch G σ A x ↔ A ⊆ bad := by
    constructor
    · intro h e he
      have hadj := adj_of_mem_edges G (hA he)
      exact mem_filter.mpr ⟨hA he, hadj, h e he hadj⟩
    · intro h e he hadj
      obtain ⟨_, _, hm⟩ := mem_filter.mp (h he)
      exact hm
  have hsum_bad :
      (∑ A ∈ (edges G).powerset, (-1 : ℝ) ^ A.card * (if allMatch G σ A x then (1 : ℝ) else 0)) =
      ∑ A ∈ bad.powerset, (-1 : ℝ) ^ A.card := by
    have hsub : bad.powerset ⊆ (edges G).powerset := Finset.powerset_mono.mpr (filter_subset _ _)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro A hA
      have hAsub : A ⊆ bad := mem_powerset.mp hA
      have hAedges : A ⊆ edges G := hAsub.trans (filter_subset _ _)
      have hm : allMatch G σ A x := (hmatch_iff A hAedges).mpr hAsub
      simp only [hm, ↓reduceIte, mul_one]
    · intro A hA hnot
      have hAedges : A ⊆ edges G := mem_powerset.mp hA
      have hnot_sub : ¬ A ⊆ bad := fun h => hnot (mem_powerset.mpr h)
      have hnm : ¬ allMatch G σ A x := fun hm => hnot_sub ((hmatch_iff A hAedges).mp hm)
      simp only [hnm, ↓reduceIte, mul_zero]
  rw [hsum_bad]
  have hproper_iff : Proper σ x ↔ bad = ∅ := by
    rw [proper_iff_no_edge_match G σ x, Finset.filter_eq_empty_iff]
    simp
  by_cases hbad : bad = ∅
  · have hp : Proper σ x := hproper_iff.mpr hbad
    simp only [hp, ↓reduceIte, hbad]
    simp
  · have hnp : ¬ Proper σ x := fun hp => hbad (hproper_iff.mp hp)
    simp only [hnp, ↓reduceIte]
    obtain ⟨e0, he0⟩ := Finset.ne_empty_iff_nonempty.mp hbad
    have hbin : ∑ A ∈ bad.powerset, (-1 : ℝ) ^ A.card = ((-1 : ℝ) + 1) ^ bad.card := by
      have h := Finset.sum_powerset_apply_card (x := bad) (f := fun k => (-1 : ℝ) ^ k)
      rw [h, add_pow]
      apply Finset.sum_congr rfl
      intro k _
      simp [mul_comm]
    rw [hbin, neg_add_cancel, zero_pow (Nat.ne_of_gt (Finset.card_pos.mpr ⟨e0, he0⟩))]

end GraphSetup

section Components

variable {V : Type*}

def adjA (A : Finset (V × V)) (u v : V) : Prop :=
  (u, v) ∈ A ∨ (v, u) ∈ A

def reachA (A : Finset (V × V)) : V → V → Prop :=
  Relation.ReflTransGen (adjA A)

lemma adjA_symm {A : Finset (V × V)} {u v : V} (h : adjA A u v) : adjA A v u :=
  h.symm

lemma reachA_symm {A : Finset (V × V)} {u v : V} (h : reachA A u v) : reachA A v u := by
  unfold reachA at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single (adjA_symm hs)).trans ih

lemma reachA_mono {A₁ A₂ : Finset (V × V)} (hsub : A₁ ⊆ A₂) {u v : V}
    (h : reachA A₁ u v) : reachA A₂ u v := by
  unfold reachA at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    rcases hs with h1 | h2
    · exact ih.tail (Or.inl (hsub h1))
    · exact ih.tail (Or.inr (hsub h2))

def compOf [Fintype V] (A : Finset (V × V)) (v : V) : Finset V :=
  Finset.univ.filter (reachA A v)

def comps [Fintype V] [DecidableEq V] (A : Finset (V × V)) : Finset (Finset V) :=
  Finset.univ.image (compOf A)

def rank [Fintype V] [DecidableEq V] (A : Finset (V × V)) : ℕ :=
  Fintype.card V - (comps A).card

def compEdges [DecidableEq V] (A : Finset (V × V)) (C : Finset V) : Finset (V × V) :=
  A.filter (fun e => e.1 ∈ C)

lemma mem_compOf_iff [Fintype V] {A : Finset (V × V)} {u v : V} :
    v ∈ compOf A u ↔ reachA A u v := by
  simp [compOf]

lemma mem_compOf_self [Fintype V] (A : Finset (V × V)) (v : V) : v ∈ compOf A v :=
  mem_compOf_iff.mpr Relation.ReflTransGen.refl

lemma compOf_eq_iff [Fintype V] {A : Finset (V × V)} {u v : V} :
    compOf A u = compOf A v ↔ reachA A u v := by
  constructor
  · intro h
    have : v ∈ compOf A u := h ▸ mem_compOf_self A v
    exact mem_compOf_iff.mp this
  · intro h
    ext w
    simp only [mem_compOf_iff]
    exact ⟨fun hu => (reachA_symm h).trans hu, fun hv => h.trans hv⟩

end Components

section ComponentsFin

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma comps_disjoint {A : Finset (V × V)} {C₁ C₂ : Finset V}
    (h1 : C₁ ∈ comps A) (h2 : C₂ ∈ comps A) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨u1, _, rfl⟩ := mem_image.mp h1
  obtain ⟨u2, _, rfl⟩ := mem_image.mp h2
  exact hne (compOf_eq_iff.mpr
    ((mem_compOf_iff.mp hv1).trans (reachA_symm (mem_compOf_iff.mp hv2))))

lemma comps_nonempty {A : Finset (V × V)} {C : Finset V} (hC : C ∈ comps A) : 1 ≤ C.card := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hC
  exact Finset.card_pos.mpr ⟨u, mem_compOf_self A u⟩

lemma sum_comps_card (A : Finset (V × V)) : ∑ C ∈ comps A, C.card = Fintype.card V := by
  have hbi : (comps A).biUnion id = Finset.univ := by
    ext v
    simp only [mem_biUnion, id_eq, mem_univ, iff_true]
    exact ⟨compOf A v, mem_image_of_mem _ (mem_univ v), mem_compOf_self A v⟩
  have hcard := Finset.card_biUnion (s := comps A) (t := id) (fun C1 h1 C2 h2 hne =>
    comps_disjoint h1 h2 hne)
  rw [hbi] at hcard
  simpa using hcard.symm

lemma comps_card_le (A : Finset (V × V)) : (comps A).card ≤ Fintype.card V := by
  calc (comps A).card ≤ (Finset.univ : Finset V).card := card_image_le
    _ = Fintype.card V := Finset.card_univ

lemma rank_eq_sum (A : Finset (V × V)) : rank A = ∑ C ∈ comps A, (C.card - 1) := by
  have h1 : ∑ C ∈ comps A, (C.card - 1) + (comps A).card = ∑ C ∈ comps A, C.card := by
    have : (comps A).card = ∑ _C ∈ comps A, 1 := by simp
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    have := comps_nonempty hC
    omega
  rw [sum_comps_card] at h1
  unfold rank
  omega

lemma comps_empty : (comps (∅ : Finset (V × V))).card = Fintype.card V := by
  have hcomp : ∀ v : V, compOf ∅ v = {v} := by
    intro v
    ext w
    simp only [mem_compOf_iff, mem_singleton]
    constructor
    · intro hr
      unfold reachA at hr
      rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨_, hstep, _⟩
      · rfl
      · rcases hstep with h | h <;> simp at h
    · rintro rfl; exact Relation.ReflTransGen.refl
  have h : comps (∅ : Finset (V × V)) = Finset.univ.image (fun v : V => ({v} : Finset V)) := by
    ext C
    simp only [comps, mem_image, mem_univ, true_and, hcomp]
  rw [h, card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

lemma rank_empty : rank (∅ : Finset (V × V)) = 0 := by
  unfold rank
  rw [comps_empty]
  omega

omit [Fintype V] in
lemma reachA_insert_iff (A : Finset (V × V)) (e : V × V) (u v : V) :
    reachA (insert e A) u v ↔
      reachA A u v ∨ (reachA A u e.1 ∧ reachA A e.2 v) ∨ (reachA A u e.2 ∧ reachA A e.1 v) := by
  have hmono : ∀ a b, reachA A a b → reachA (insert e A) a b :=
    fun _ _ h => reachA_mono (subset_insert e A) h
  have he12 : adjA (insert e A) e.1 e.2 := Or.inl (mem_insert_self e A)
  have he21 : adjA (insert e A) e.2 e.1 := Or.inr (mem_insert_self e A)
  constructor
  · intro h
    unfold reachA at h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail _ hs ih =>
      rcases hs with h1 | h2
      · rcases mem_insert.mp h1 with heq | hA
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rcases ih with h0 | ⟨h1', _⟩ | ⟨h1', _⟩
          · exact Or.inr (Or.inl ⟨h0, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨h1', Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1'
        · rcases ih with h0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl (h0.tail (Or.inl hA))
          · exact Or.inr (Or.inl ⟨h1', h2'.tail (Or.inl hA)⟩)
          · exact Or.inr (Or.inr ⟨h1', h2'.tail (Or.inl hA)⟩)
      · rcases mem_insert.mp h2 with heq | hA
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rcases ih with h0 | ⟨h1', _⟩ | ⟨h1', _⟩
          · exact Or.inr (Or.inr ⟨h0, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1'
          · exact Or.inr (Or.inr ⟨h1', Relation.ReflTransGen.refl⟩)
        · rcases ih with h0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl (h0.tail (Or.inr hA))
          · exact Or.inr (Or.inl ⟨h1', h2'.tail (Or.inr hA)⟩)
          · exact Or.inr (Or.inr ⟨h1', h2'.tail (Or.inr hA)⟩)
  · rintro (h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hmono u v h0
    · exact ((hmono u e.1 h1).tail he12).trans (hmono e.2 v h2)
    · exact ((hmono u e.2 h1).tail he21).trans (hmono e.1 v h2)

lemma comps_insert (A : Finset (V × V)) (e : V × V) :
    (reachA A e.1 e.2 → (comps (insert e A)).card = (comps A).card) ∧
    (¬ reachA A e.1 e.2 → (comps (insert e A)).card + 1 = (comps A).card) := by
  constructor
  · intro hreach
    have hcomp : ∀ v, compOf (insert e A) v = compOf A v := by
      intro v
      ext w
      simp only [mem_compOf_iff, reachA_insert_iff]
      constructor
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h
        · exact (h1.trans hreach).trans h2
        · exact (h1.trans (reachA_symm hreach)).trans h2
      · exact Or.inl
    have heq : comps (insert e A) = comps A := by
      ext C; simp [comps, hcomp]
    rw [heq]
  · intro hnot
    let C1 := compOf A e.1
    let C2 := compOf A e.2
    have hne : C1 ≠ C2 := fun h => hnot (compOf_eq_iff.mp h)
    have hC1 : C1 ∈ comps A := mem_image_of_mem _ (mem_univ e.1)
    have hC2 : C2 ∈ comps A := mem_image_of_mem _ (mem_univ e.2)
    have hmerged : compOf (insert e A) e.1 = C1 ∪ C2 := by
      ext w
      simp only [mem_compOf_iff, reachA_insert_iff, mem_union, C1, C2]
      constructor
      · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact Or.inl h
        · exact Or.inr h2
        · exact False.elim (hnot h1)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨Relation.ReflTransGen.refl, h⟩)
    have himg : comps (insert e A) =
        insert (C1 ∪ C2) ((comps A).erase C1 |>.erase C2) := by
      ext C
      simp only [comps, mem_image, mem_univ, true_and, mem_insert, mem_erase]
      constructor
      · rintro ⟨v, rfl⟩
        by_cases h1 : reachA A v e.1
        · left
          rw [← hmerged]
          exact compOf_eq_iff.mpr (reachA_mono (subset_insert e A) h1)
        · by_cases h2 : reachA A v e.2
          · left
            rw [← hmerged]
            have hr : reachA (insert e A) v e.1 :=
              (reachA_mono (subset_insert e A) h2).tail (Or.inr (mem_insert_self e A))
            exact compOf_eq_iff.mpr hr
          · right
            have hcv : compOf (insert e A) v = compOf A v := by
              ext w
              simp only [mem_compOf_iff, reachA_insert_iff]
              constructor
              · rintro (h | ⟨h1', _⟩ | ⟨h2', _⟩)
                · exact h
                · exact False.elim (h1 h1')
                · exact False.elim (h2 h2')
              · exact Or.inl
            rw [hcv]
            refine ⟨fun h => h2 (compOf_eq_iff.mp h), fun h => h1 (compOf_eq_iff.mp h), v, rfl⟩
      · rintro (rfl | ⟨hne2, hne1, v, rfl⟩)
        · exact ⟨e.1, hmerged⟩
        · refine ⟨v, ?_⟩
          ext w
          simp only [mem_compOf_iff, reachA_insert_iff]
          constructor
          · rintro (h | ⟨h1', _⟩ | ⟨h2', _⟩)
            · exact h
            · exact False.elim (hne1 (compOf_eq_iff.mpr h1'))
            · exact False.elim (hne2 (compOf_eq_iff.mpr h2'))
          · exact Or.inl
    have hnotmem : C1 ∪ C2 ∉ ((comps A).erase C1).erase C2 := by
      intro hm
      have hsub := (mem_erase.mp (mem_erase.mp hm).2).2
      have hne1 := (mem_erase.mp (mem_erase.mp hm).2).1
      have hdisj := comps_disjoint hsub hC1 hne1
      exact Finset.disjoint_left.mp hdisj (mem_union_left C2 (mem_compOf_self A e.1))
        (mem_compOf_self A e.1)
    rw [himg, card_insert_of_notMem hnotmem]
    have hC2_in : C2 ∈ (comps A).erase C1 := mem_erase.mpr ⟨hne.symm, hC2⟩
    have h1 := Finset.card_erase_add_one hC2_in
    have h2 := Finset.card_erase_add_one hC1
    omega

lemma rank_insert_le (A : Finset (V × V)) (e : V × V) : rank (insert e A) ≤ rank A + 1 := by
  unfold rank
  have h1 := comps_card_le A
  have h2 := comps_card_le (insert e A)
  by_cases h : reachA A e.1 e.2
  · have := (comps_insert A e).1 h; omega
  · have := (comps_insert A e).2 h; omega

lemma rank_le_card (A : Finset (V × V)) : rank A ≤ A.card := by
  induction A using Finset.induction with
  | empty => simp [rank, comps_empty]
  | insert e A he ih =>
    rw [card_insert_of_notMem he]
    exact (rank_insert_le A e).trans (Nat.add_le_add_right ih 1)

lemma compEdges_both_mem {A : Finset (V × V)} {C : Finset V} (hC : C ∈ comps A)
    {e : V × V} (he : e ∈ compEdges A C) : e.1 ∈ C ∧ e.2 ∈ C := by
  obtain ⟨heA, h1⟩ := mem_filter.mp he
  obtain ⟨u, _, rfl⟩ := mem_image.mp hC
  refine ⟨h1, ?_⟩
  exact mem_compOf_iff.mpr ((mem_compOf_iff.mp h1).tail (Or.inl heA))

lemma compEdges_biUnion (A : Finset (V × V)) : (comps A).biUnion (compEdges A) = A := by
  ext e
  simp only [mem_biUnion, compEdges, mem_filter]
  constructor
  · rintro ⟨_, _, he, _⟩; exact he
  · intro he
    exact ⟨compOf A e.1, mem_image_of_mem _ (mem_univ e.1), he, mem_compOf_self A e.1⟩

lemma compEdges_pairwiseDisjoint (A : Finset (V × V)) :
    Set.PairwiseDisjoint (comps A : Set (Finset V)) (compEdges A) := by
  intro C1 h1 C2 h2 hne
  change Disjoint (compEdges A C1) (compEdges A C2)
  rw [Finset.disjoint_left]
  intro e he1 he2
  exact Finset.disjoint_left.mp (comps_disjoint h1 h2 hne)
    (mem_filter.mp he1).2 (mem_filter.mp he2).2

lemma sum_compEdges_card (A : Finset (V × V)) :
    ∑ C ∈ comps A, (compEdges A C).card = A.card := by
  have hcard := Finset.card_biUnion (compEdges_pairwiseDisjoint A)
  rw [compEdges_biUnion] at hcard
  exact hcard.symm

lemma sum_compEdges_eq {α : Type*} [AddCommMonoid α] (A : Finset (V × V)) (f : V × V → α) :
    ∑ C ∈ comps A, ∑ e ∈ compEdges A C, f e = ∑ e ∈ A, f e := by
  rw [← Finset.sum_biUnion (compEdges_pairwiseDisjoint A), compEdges_biUnion]

end ComponentsFin

section GraphSetup2

variable {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)

lemma two_mul_compEdges_le {A : Finset (V × V)} (hA : A ⊆ edges G) {C : Finset V}
    (hC : C ∈ comps A) :
    2 * (compEdges A C).card ≤ C.card * (C.card - 1) := by
  let A1 := compEdges A C
  let A2 := (compEdges A C).image Prod.swap
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp2
    have hlt1 := lt_of_mem_edges G (hA (mem_filter.mp hp1).1)
    have hlt2 := lt_of_mem_edges G (hA (mem_filter.mp hq).1)
    exact lt_asymm hlt1 hlt2
  have hsub : A1 ∪ A2 ⊆ C.offDiag := by
    intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · obtain ⟨h1, h2⟩ := compEdges_both_mem hC hp1
      exact mem_offDiag.mpr ⟨h1, h2, ne_of_lt (lt_of_mem_edges G (hA (mem_filter.mp hp1).1))⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hp2
      obtain ⟨h1, h2⟩ := compEdges_both_mem hC hq
      exact mem_offDiag.mpr ⟨h2, h1, ne_of_gt (lt_of_mem_edges G (hA (mem_filter.mp hq).1))⟩
  have hc1 : A1.card = (compEdges A C).card := rfl
  have hc2 : A2.card = A1.card := card_image_of_injective _ Prod.swap_injective
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hc2, hc1, Finset.offDiag_card] at hcard
  have hmul : C.card * (C.card - 1) = C.card * C.card - C.card := by
    cases C.card with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  omega

def compMatch {q : ℕ} (σ : Cover G q) (A : Finset (V × V)) (C : Finset V)
    (x : {v : V // v ∈ C} → Lab q) : Prop :=
  ∀ e ∈ compEdges A C, ∀ (h : G.adj e.1 e.2) (h1 : e.1 ∈ C) (h2 : e.2 ∈ C),
    σ.trans h (x ⟨e.1, h1⟩) = x ⟨e.2, h2⟩

def compN {q : ℕ} (σ : Cover G q) (A : Finset (V × V)) (C : Finset V) : ℕ :=
  Fintype.card {x : {v : V // v ∈ C} → Lab q // compMatch G σ A C x}

/-- `N G σ A` factors as the product of `compN` over connected components `C ∈ comps A`. -/
theorem N_eq_prod_compN {q : ℕ} (σ : Cover G q) (A : Finset (V × V)) :
    N G σ A = ∏ C ∈ comps A, compN G σ A C := by
  unfold N compN
  rw [← Finset.prod_coe_sort (comps A), ← Fintype.card_pi]
  refine Fintype.card_congr
    { toFun := fun x C => ⟨fun v => x.val v.val, fun e he h _ _ =>
        x.property e (mem_filter.mp he).1 h⟩
      invFun := fun f =>
        ⟨fun v => (f ⟨compOf A v, mem_image_of_mem _ (mem_univ v)⟩).val ⟨v, mem_compOf_self A v⟩,
         fun e he h => by
           let C : {X : Finset V // X ∈ comps A} :=
             ⟨compOf A e.1, mem_image_of_mem _ (mem_univ e.1)⟩
           have h1 : e.1 ∈ C.val := mem_compOf_self A e.1
           have h2 : e.2 ∈ C.val := mem_compOf_iff.mpr (.single (Or.inl he))
           have hCeq : compOf A e.2 = compOf A e.1 :=
             compOf_eq_iff.mpr (reachA_symm (.single (Or.inl he)))
           have hhe : e ∈ compEdges A C.val := mem_filter.mpr ⟨he, h1⟩
           have hm := (f C).property e hhe h h1 h2
           have hval_eq : ∀ {C₁ C₂ : {X : Finset V // X ∈ comps A}} (_ : C₁ = C₂)
               (x : V) (hx1 : x ∈ C₁.val) (hx2 : x ∈ C₂.val),
               (f C₁).val ⟨x, hx1⟩ = (f C₂).val ⟨x, hx2⟩ := by
             rintro C₁ _ rfl x hx1 hx2; rfl
           have hval2 := hval_eq
             (C₁ := ⟨compOf A e.2, mem_image_of_mem _ (mem_univ e.2)⟩) (C₂ := C)
             (Subtype.ext hCeq) e.2 (mem_compOf_self A e.2) h2
           dsimp only
           rw [hval2]
           exact hm⟩
      left_inv := fun x => Subtype.ext (funext fun v => rfl)
      right_inv := fun f => funext fun C => Subtype.ext (funext fun v => by
        obtain ⟨u, _, hu⟩ := mem_image.mp C.property
        have hv_u : v.val ∈ compOf A u := hu.symm ▸ v.property
        have hce : compOf A v.val = C.val :=
          (compOf_eq_iff.mpr (reachA_symm (mem_compOf_iff.mp hv_u))).trans hu
        have hval_eq : ∀ {C₁ C₂ : {X : Finset V // X ∈ comps A}} (_ : C₁ = C₂)
            (x : V) (hx1 : x ∈ C₁.val) (hx2 : x ∈ C₂.val),
            (f C₁).val ⟨x, hx1⟩ = (f C₂).val ⟨x, hx2⟩ := by
          rintro C₁ _ rfl x hx1 hx2; rfl
        exact hval_eq (Subtype.ext hce) v.val (mem_compOf_self A v.val) v.property) }

/-- Gauge-transport evaluation of a connected component via a rooted potential `φ`. -/
lemma compN_eq_fixSet_of_tree {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) (r : V) (hr : r ∈ C)
    (φ : V → Equiv.Perm (Lab q)) (hφr : φ r = 1)
    (hdet : ∀ x : {v : V // v ∈ C} → Lab q, compMatch G σ A C x →
      ∀ v : {v : V // v ∈ C}, x v = φ v.val (x ⟨r, hr⟩)) :
    compN G σ A C =
      (fixSet ((compEdges A C).attach.image fun e =>
        (φ e.val.2).symm * (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) *
          φ e.val.1))).card := by
  let F := (compEdges A C).attach.image fun e =>
    (φ e.val.2).symm * (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) * φ e.val.1)
  unfold compN
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x => ⟨x.val ⟨r, hr⟩, by
        simp only [fixSet, mem_filter, mem_univ, true_and]
        intro π hπ
        obtain ⟨⟨e, he⟩, _, rfl⟩ := mem_image.mp hπ
        obtain ⟨h1, h2⟩ := compEdges_both_mem hC he
        have hadj := adj_of_mem_edges G (hA (mem_filter.mp he).1)
        have hm := x.property e he hadj h1 h2
        rw [hdet x.val x.property ⟨e.1, h1⟩, hdet x.val x.property ⟨e.2, h2⟩] at hm
        dsimp only [Equiv.Perm.mul_apply]
        rw [hm]
        exact (φ e.2).symm_apply_apply _⟩
      invFun := fun c => ⟨fun v => φ v.val c.val, fun e he hadj _ _ => by
        have hmem : (φ e.2).symm * (σ.trans hadj * φ e.1) ∈ F :=
          mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, rfl⟩
        have hfix := (mem_filter.mp c.property).2 _ hmem
        dsimp only [Equiv.Perm.mul_apply] at hfix
        have := congrArg (φ e.2) hfix
        simpa using this⟩
      left_inv := fun x => Subtype.ext (funext fun v => (hdet x.val x.property v).symm)
      right_inv := fun c => Subtype.ext (by simp [hφr]) }

/-- Constructive rooted spanning-tree potential on any connected component `C ∈ comps A`,
also certifying that the spanning tree `T ⊆ compEdges A C` connects all vertices of `C`. -/
lemma exists_tree_potential {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) (r : V) (hr : r ∈ C) :
    ∃ (φ : V → Equiv.Perm (Lab q)), φ r = 1 ∧
      (∀ x : {v : V // v ∈ C} → Lab q, compMatch G σ A C x →
        ∀ v : {v : V // v ∈ C}, x v = φ v.val (x ⟨r, hr⟩)) ∧
      ∃ (T : Finset (V × V)), T ⊆ compEdges A C ∧ T.card + 1 = C.card ∧
        (∀ u ∈ C, ∀ v ∈ C, reachA T u v) ∧
        ∀ e ∈ T, ∀ h : G.adj e.1 e.2, (φ e.2).symm * (σ.trans h * φ e.1) = 1 := by
  have hgrow : ∀ k : ℕ, k ≤ C.card → 1 ≤ k →
      ∃ (S : Finset V) (T : Finset (V × V)) (φ : V → Equiv.Perm (Lab q)),
        S ⊆ C ∧ r ∈ S ∧ S.card = k ∧ T ⊆ compEdges A C ∧
        (∀ d ∈ T, d.1 ∈ S ∧ d.2 ∈ S) ∧ T.card + 1 = k ∧
        (∀ v ∈ S, reachA T r v) ∧ φ r = 1 ∧
        (∀ x : {v : V // v ∈ C} → Lab q, compMatch G σ A C x →
          ∀ v : {v : V // v ∈ C}, v.val ∈ S → x v = φ v.val (x ⟨r, hr⟩)) ∧
        (∀ e ∈ T, ∀ h : G.adj e.1 e.2, (φ e.2).symm * (σ.trans h * φ e.1) = 1) := by
    intro k hk h1
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨{r}, ∅, fun _ => 1, Finset.singleton_subset_iff.mpr hr, mem_singleton_self r,
          card_singleton r, empty_subset _, by simp, rfl, ?_, rfl, ?_, by simp⟩
        · intro v hv
          rw [mem_singleton.mp hv]
          exact Relation.ReflTransGen.refl
        · intro x _ v hv
          rw [mem_singleton] at hv
          have : v = ⟨r, hr⟩ := Subtype.ext hv
          rw [this]; simp
      · obtain ⟨S, T, φ, hSC, hrS, hScard, hTA, hTS, hTcard, hTreach, hφr, hdet, hTtriv⟩ :=
          ih (by omega) (by omega)
        have hcross : ∃ e ∈ compEdges A C, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S) := by
          have hne : (C \ S).Nonempty := Finset.card_pos.mp (by
            rw [card_sdiff, inter_eq_left.mpr hSC]; omega)
          obtain ⟨w, hw⟩ := hne
          obtain ⟨hwC, hwS⟩ := mem_sdiff.mp hw
          clear hw
          obtain ⟨u0, _, rfl⟩ := mem_image.mp hC
          have hreach : reachA A r w :=
            (reachA_symm (mem_compOf_iff.mp hr)).trans (mem_compOf_iff.mp hwC)
          unfold reachA at hreach
          induction hreach with
          | refl => exact False.elim (hwS hrS)
          | @tail y z hry hyz ih_r =>
            have hyC : y ∈ compOf A u0 :=
              mem_compOf_iff.mpr ((mem_compOf_iff.mp hr).trans hry)
            by_cases hyS : y ∈ S
            · rcases hyz with h1' | h2'
              · exact ⟨(y, z), mem_filter.mpr ⟨h1', hyC⟩, Or.inl ⟨hyS, hwS⟩⟩
              · exact ⟨(z, y), mem_filter.mpr ⟨h2', hwC⟩, Or.inr ⟨hyS, hwS⟩⟩
            · exact ih_r hyS hyC
        obtain ⟨e, he, hdir⟩ := hcross
        obtain ⟨he1C, he2C⟩ := compEdges_both_mem hC he
        have hadj := adj_of_mem_edges G (hA (mem_filter.mp he).1)
        rcases hdir with ⟨h1S, h2nS⟩ | ⟨h2S, h1nS⟩
        · let φ' : V → Equiv.Perm (Lab q) := fun v =>
            if v = e.2 then σ.trans hadj * φ e.1 else φ v
          have hne_r : r ≠ e.2 := fun h => h2nS (h ▸ hrS)
          have hne_12 : e.1 ≠ e.2 := fun h => h2nS (h ▸ h1S)
          have he_nT : e ∉ T := fun hm => h2nS (hTS e hm).2
          refine ⟨insert e.2 S, insert e T, φ',
            insert_subset_iff.mpr ⟨he2C, hSC⟩, mem_insert_of_mem hrS,
            by rw [card_insert_of_notMem h2nS, hScard],
            insert_subset_iff.mpr ⟨he, hTA⟩,
            fun d hd => ?_,
            by rw [card_insert_of_notMem he_nT, hTcard],
            fun v hv => ?_,
            by simp [φ', hne_r, hφr],
            fun x hx v hv => ?_,
            fun d hd hdadj => ?_⟩
          · rcases mem_insert.mp hd with rfl | hdT
            · exact ⟨mem_insert_of_mem h1S, mem_insert_self _ _⟩
            · exact ⟨mem_insert_of_mem (hTS d hdT).1, mem_insert_of_mem (hTS d hdT).2⟩
          · rcases mem_insert.mp hv with rfl | hvS
            · exact (reachA_mono (subset_insert e T) (hTreach e.1 h1S)).tail
                (Or.inl (mem_insert_self e T))
            · exact reachA_mono (subset_insert e T) (hTreach v hvS)
          · rcases mem_insert.mp hv with hv2 | hvS
            · have hv_eq : v = ⟨e.2, he2C⟩ := Subtype.ext hv2
              rw [hv_eq]
              simp only [φ', ↓reduceIte, Equiv.Perm.mul_apply]
              rw [← hdet x hx ⟨e.1, he1C⟩ h1S]
              exact (hx e he hadj he1C he2C).symm
            · have hne : v.val ≠ e.2 := fun h => h2nS (h ▸ hvS)
              simp only [φ', hne, ↓reduceIte]
              exact hdet x hx v hvS
          · rcases mem_insert.mp hd with rfl | hdT
            · simp only [φ', ↓reduceIte, hne_12]
              exact inv_mul_cancel (σ.trans hadj * φ d.1)
            · have hne1 : d.1 ≠ e.2 := fun h => h2nS (h ▸ (hTS d hdT).1)
              have hne2 : d.2 ≠ e.2 := fun h => h2nS (h ▸ (hTS d hdT).2)
              simp only [φ', hne1, hne2, ↓reduceIte]
              exact hTtriv d hdT hdadj
        · let φ' : V → Equiv.Perm (Lab q) := fun v =>
            if v = e.1 then (σ.trans hadj).symm * φ e.2 else φ v
          have hne_r : r ≠ e.1 := fun h => h1nS (h ▸ hrS)
          have hne_21 : e.2 ≠ e.1 := fun h => h1nS (h ▸ h2S)
          have he_nT : e ∉ T := fun hm => h1nS (hTS e hm).1
          refine ⟨insert e.1 S, insert e T, φ',
            insert_subset_iff.mpr ⟨he1C, hSC⟩, mem_insert_of_mem hrS,
            by rw [card_insert_of_notMem h1nS, hScard],
            insert_subset_iff.mpr ⟨he, hTA⟩,
            fun d hd => ?_,
            by rw [card_insert_of_notMem he_nT, hTcard],
            fun v hv => ?_,
            by simp [φ', hne_r, hφr],
            fun x hx v hv => ?_,
            fun d hd hdadj => ?_⟩
          · rcases mem_insert.mp hd with rfl | hdT
            · exact ⟨mem_insert_self _ _, mem_insert_of_mem h2S⟩
            · exact ⟨mem_insert_of_mem (hTS d hdT).1, mem_insert_of_mem (hTS d hdT).2⟩
          · rcases mem_insert.mp hv with rfl | hvS
            · exact (reachA_mono (subset_insert e T) (hTreach e.2 h2S)).tail
                (Or.inr (mem_insert_self e T))
            · exact reachA_mono (subset_insert e T) (hTreach v hvS)
          · rcases mem_insert.mp hv with hv1 | hvS
            · have hv_eq : v = ⟨e.1, he1C⟩ := Subtype.ext hv1
              rw [hv_eq]
              simp only [φ', ↓reduceIte, Equiv.Perm.mul_apply]
              rw [← hdet x hx ⟨e.2, he2C⟩ h2S]
              exact ((Equiv.symm_apply_eq _).mpr (hx e he hadj he1C he2C).symm).symm
            · have hne : v.val ≠ e.1 := fun h => h1nS (h ▸ hvS)
              simp only [φ', hne, ↓reduceIte]
              exact hdet x hx v hvS
          · rcases mem_insert.mp hd with rfl | hdT
            · simp only [φ', ↓reduceIte, hne_21]
              apply Equiv.ext; intro c
              simp [Equiv.Perm.mul_apply]
            · have hne1 : d.1 ≠ e.1 := fun h => h1nS (h ▸ (hTS d hdT).1)
              have hne2 : d.2 ≠ e.1 := fun h => h1nS (h ▸ (hTS d hdT).2)
              simp only [φ', hne1, hne2, ↓reduceIte]
              exact hTtriv d hdT hdadj
  obtain ⟨S, T, φ, hSC, _, hScard, hTA, _, hTcard, hTreach, hφr, hdet, hTtriv⟩ :=
    hgrow C.card le_rfl (comps_nonempty hC)
  have hSCeq : S = C := Finset.eq_of_subset_of_card_le hSC (by omega)
  refine ⟨φ, hφr, fun x hx v => hdet x hx v (hSCeq ▸ v.property), T, hTA, hTcard, ?_, hTtriv⟩
  intro u hu v hv
  exact (reachA_symm (hTreach u (hSCeq ▸ hu))).trans (hTreach v (hSCeq ▸ hv))

lemma comp_card_sub_one_le_edges {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) :
    C.card - 1 ≤ (compEdges A C).card := by
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
  obtain ⟨_, _, _, T, hTA, hTcard, _, _⟩ :=
    exists_tree_potential G (canonicalCover G 1) hA hC r hr
  have hle := card_le_card hTA
  omega

lemma compN_le {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) : compN G σ A C ≤ q := by
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
  obtain ⟨φ, hφr, hdet, _, _, _, _, _⟩ := exists_tree_potential G σ hA hC r hr
  rw [compN_eq_fixSet_of_tree G σ hA hC r hr φ hφr hdet]
  exact fixSet_card_le _

lemma N_le_pow_comps {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G) :
    N G σ A ≤ q ^ (comps A).card := by
  rw [N_eq_prod_compN]
  exact (prod_pow_sub_prod_le (comps A) q (compN G σ A) (fun _ => q)
    (fun C hC => compN_le G σ hA hC) (fun _ _ => Nat.sub_le _ _)).1

lemma compN_canonical {q : ℕ} {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) : compN G (canonicalCover G q) A C = q := by
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
  have hconst : ∀ x : {v : V // v ∈ C} → Lab q, compMatch G (canonicalCover G q) A C x →
      ∀ v : {v : V // v ∈ C}, x v = x ⟨r, hr⟩ := by
    intro x hx ⟨v, hv⟩
    obtain ⟨u0, _, rfl⟩ := mem_image.mp hC
    have hreach : reachA A r v :=
      (reachA_symm (mem_compOf_iff.mp hr)).trans (mem_compOf_iff.mp hv)
    unfold reachA at hreach
    induction hreach with
    | refl => rfl
    | @tail y z hry hyz ih =>
      have hyC : y ∈ compOf A u0 := mem_compOf_iff.mpr ((mem_compOf_iff.mp hr).trans hry)
      have hzC : z ∈ compOf A u0 :=
        mem_compOf_iff.mpr ((mem_compOf_iff.mp hr).trans (hry.tail hyz))
      rcases hyz with h1 | h2
      · have hm := hx (y, z) (mem_filter.mpr ⟨h1, hyC⟩) (adj_of_mem_edges G (hA h1)) hyC hzC
        simp only [canonicalCover, Equiv.Perm.one_apply] at hm
        rw [← hm, ih hyC]
      · have hm := hx (z, y) (mem_filter.mpr ⟨h2, hzC⟩) (adj_of_mem_edges G (hA h2)) hzC hyC
        simp only [canonicalCover, Equiv.Perm.one_apply] at hm
        rw [hm, ih hyC]
  have h1 : compN G (canonicalCover G q) A C =
      (fixSet ((compEdges A C).attach.image fun e =>
        (1 : Equiv.Perm (Lab q)).symm *
          ((canonicalCover G q).trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) *
            1))).card :=
    compN_eq_fixSet_of_tree G (canonicalCover G q) hA hC r hr (fun _ => 1) rfl (by
      intro x hx v; simpa using hconst x hx v)
  rw [h1]
  have hfix : fixSet ((compEdges A C).attach.image fun e =>
      (1 : Equiv.Perm (Lab q)).symm *
        ((canonicalCover G q).trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) * 1)) =
      Finset.univ := by
    ext c
    simp only [fixSet, mem_filter, mem_univ, true_and, iff_true]
    intro π hπ
    obtain ⟨⟨e, he⟩, _, rfl⟩ := mem_image.mp hπ
    simp [canonicalCover, ← Equiv.Perm.inv_def]
  rw [hfix]
  simp [Lab]

lemma N_canonical {q : ℕ} {A : Finset (V × V)} (hA : A ⊆ edges G) :
    N G (canonicalCover G q) A = q ^ (comps A).card := by
  rw [N_eq_prod_compN]
  have hcongr : ∏ C ∈ comps A, compN G (canonicalCover G q) A C = ∏ _C ∈ comps A, q :=
    Finset.prod_congr rfl (fun C hC => compN_canonical G hA hC)
  rw [hcongr, Finset.prod_const]

/-- Chromatic polynomial Whitney expansion. -/
theorem chromCount_eq_sum_powerset (q : ℕ) :
    (chromCount G q : ℝ) =
      ∑ A ∈ (edges G).powerset, (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card := by
  unfold chromCount
  rw [dpCount_eq_sum_powerset]
  apply Finset.sum_congr rfl
  intro A hA
  rw [N_canonical G (mem_powerset.mp hA)]
  simp

lemma compN_eq_of_potential {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) (ψ : V → Equiv.Perm (Lab q))
    (htriv : ∀ e ∈ compEdges A C, ∀ h : G.adj e.1 e.2, (ψ e.2).symm * (σ.trans h * ψ e.1) = 1) :
    compN G σ A C = q := by
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
  let φ : V → Equiv.Perm (Lab q) := fun v => ψ v * (ψ r).symm
  have hφr : φ r = 1 := mul_inv_cancel (ψ r)
  have hφ_triv : ∀ e ∈ compEdges A C, ∀ h : G.adj e.1 e.2,
      (φ e.2).symm * (σ.trans h * φ e.1) = 1 := by
    intro e he h
    have ht := htriv e he h
    apply Equiv.ext
    intro c
    have hc := Equiv.Perm.ext_iff.mp ht ((ψ r).symm c)
    simp only [φ, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at hc ⊢
    change ψ r ((ψ e.2).symm (σ.trans h (ψ e.1 ((ψ r).symm c)))) = c
    rw [hc]
    exact (ψ r).apply_symm_apply c
  have hdet : ∀ x : {v : V // v ∈ C} → Lab q, compMatch G σ A C x →
      ∀ v : {v : V // v ∈ C}, x v = φ v.val (x ⟨r, hr⟩) := by
    intro x hx ⟨v, hv⟩
    obtain ⟨u0, _, rfl⟩ := mem_image.mp hC
    have hreach : reachA A r v :=
      (reachA_symm (mem_compOf_iff.mp hr)).trans (mem_compOf_iff.mp hv)
    unfold reachA at hreach
    induction hreach with
    | refl => simp [hφr]
    | @tail y z hry hyz ih =>
      have hyC : y ∈ compOf A u0 := mem_compOf_iff.mpr ((mem_compOf_iff.mp hr).trans hry)
      have hzC : z ∈ compOf A u0 :=
        mem_compOf_iff.mpr ((mem_compOf_iff.mp hr).trans (hry.tail hyz))
      rcases hyz with h1 | h2
      · have hm := hx (y, z) (mem_filter.mpr ⟨h1, hyC⟩) (adj_of_mem_edges G (hA h1)) hyC hzC
        have ht := hφ_triv (y, z) (mem_filter.mpr ⟨h1, hyC⟩) (adj_of_mem_edges G (hA h1))
        have hstep :
            σ.trans (adj_of_mem_edges G (hA h1)) (φ y (x ⟨r, hr⟩)) = φ z (x ⟨r, hr⟩) := by
          have := Equiv.Perm.ext_iff.mp ht (x ⟨r, hr⟩)
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at this
          have := congrArg (φ z) this
          simpa using this
        rw [← hm, ih hyC, hstep]
      · have hm := hx (z, y) (mem_filter.mpr ⟨h2, hzC⟩) (adj_of_mem_edges G (hA h2)) hzC hyC
        have ht := hφ_triv (z, y) (mem_filter.mpr ⟨h2, hzC⟩) (adj_of_mem_edges G (hA h2))
        have hstep :
            σ.trans (adj_of_mem_edges G (hA h2)) (φ z (x ⟨r, hr⟩)) = φ y (x ⟨r, hr⟩) := by
          have := Equiv.Perm.ext_iff.mp ht (x ⟨r, hr⟩)
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at this
          have := congrArg (φ y) this
          simpa using this
        have h2' : σ.trans (adj_of_mem_edges G (hA h2)) (x ⟨z, hzC⟩) =
            σ.trans (adj_of_mem_edges G (hA h2)) (φ z (x ⟨r, hr⟩)) := by
          rw [hm, ih hyC, hstep]
        exact (σ.trans (adj_of_mem_edges G (hA h2))).injective h2'
  rw [compN_eq_fixSet_of_tree G σ hA hC r hr φ hφr hdet]
  have hfix : fixSet ((compEdges A C).attach.image fun e =>
      (φ e.val.2).symm * (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) *
        φ e.val.1)) = Finset.univ := by
    ext c
    simp only [fixSet, mem_filter, mem_univ, true_and, iff_true]
    intro π hπ
    obtain ⟨⟨e, he⟩, _, rfl⟩ := mem_image.mp hπ
    rw [hφ_triv e he _]
    rfl
  rw [hfix]
  simp [Lab]

/-- Forest exact equality: whenever `rank A = A.card`, `N G σ A = q ^ (comps A).card`. -/
theorem N_forest {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    (hf : rank A = A.card) : N G σ A = q ^ (comps A).card := by
  rw [N_eq_prod_compN]
  have heq_each : ∀ C ∈ comps A, (compEdges A C).card = C.card - 1 := by
    intro C hC
    have hle_all : ∀ X ∈ comps A, X.card - 1 ≤ (compEdges A X).card :=
      fun X hX => comp_card_sub_one_le_edges G hA hX
    have hsum_eq : ∑ X ∈ comps A, (X.card - 1) = ∑ X ∈ comps A, (compEdges A X).card := by
      rw [← rank_eq_sum, sum_compEdges_card, hf]
    have hle := hle_all C hC
    by_contra hne
    have hlt : C.card - 1 < (compEdges A C).card := by omega
    have hstrict : ∑ X ∈ comps A, (X.card - 1) < ∑ X ∈ comps A, (compEdges A X).card :=
      Finset.sum_lt_sum hle_all ⟨C, hC, hlt⟩
    omega
  have hcongr : ∏ C ∈ comps A, compN G σ A C = ∏ _C ∈ comps A, q := by
    apply Finset.prod_congr rfl
    intro C hC
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
    obtain ⟨φ, _, _, T, hTA, hTcard, _, hTtriv⟩ := exists_tree_potential G σ hA hC r hr
    have hTeq : T = compEdges A C :=
      Finset.eq_of_subset_of_card_le hTA (by rw [heq_each C hC]; omega)
    exact compN_eq_of_potential G σ hA hC φ (fun e he h => hTtriv e (hTeq ▸ he) h)
  rw [hcongr, Finset.prod_const]

/-- Exact count for a unicyclic component with fundamental loop permutation `γ`. -/
lemma compN_unicyclic {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) (r : V) (hr : r ∈ C)
    (φ : V → Equiv.Perm (Lab q)) (hφr : φ r = 1)
    (hdet : ∀ x : {v : V // v ∈ C} → Lab q, compMatch G σ A C x →
      ∀ v : {v : V // v ∈ C}, x v = φ v.val (x ⟨r, hr⟩))
    (γ : Equiv.Perm (Lab q))
    (hloop : ∀ e ∈ compEdges A C, ∀ h : G.adj e.1 e.2,
      (φ e.2).symm * (σ.trans h * φ e.1) = 1 ∨ (φ e.2).symm * (σ.trans h * φ e.1) = γ)
    (hex : ∃ e ∈ compEdges A C, ∃ h : G.adj e.1 e.2,
      (φ e.2).symm * (σ.trans h * φ e.1) = γ) :
    compN G σ A C = q - moved γ := by
  rw [compN_eq_fixSet_of_tree G σ hA hC r hr φ hφr hdet]
  have hfix : fixSet ((compEdges A C).attach.image fun e =>
      (φ e.val.2).symm * (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) *
        φ e.val.1)) = fixSet {γ} := by
    ext c
    simp only [fixSet, mem_filter, mem_univ, true_and, mem_singleton, forall_eq]
    constructor
    · intro h
      obtain ⟨e, he, hadj, hγ⟩ := hex
      have hmem : γ ∈ (compEdges A C).attach.image fun d =>
          (φ d.val.2).symm * (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp d.property).1)) *
            φ d.val.1) :=
        mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, hγ⟩
      exact h γ hmem
    · intro hγ π hπ
      obtain ⟨⟨e, he⟩, _, rfl⟩ := mem_image.mp hπ
      rcases hloop e he (adj_of_mem_edges G (hA (mem_filter.mp he).1)) with h1 | h2
      · rw [h1]; rfl
      · rw [h2]; exact hγ
  rw [hfix]
  have hsum := fixSet_card_add_moved γ
  omega

/-- Exact count for a triangle `T = {(a, b), (b, c), (a, c)}` with `a < b < c`. -/
theorem N_triangle {q : ℕ} (σ : Cover G q) {a b c : V}
    (hab : a < b) (hbc : b < c)
    (h1 : G.adj a b) (h2 : G.adj b c) (h3 : G.adj a c) :
    let T : Finset (V × V) := {(a, b), (b, c), (a, c)}
    T ⊆ edges G ∧
    T.card = 3 ∧
    (comps T).card = Fintype.card V - 2 ∧
    rank T = 2 ∧
    N G σ T =
      (q - moved ((σ.trans h3).symm * (σ.trans h2 * σ.trans h1))) * q ^ (Fintype.card V - 3) := by
  intro T
  have hac : a < c := lt_trans hab hbc
  have hTsub : T ⊆ edges G := by
    intro e he
    simp only [T, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact (mem_edges_iff G).mpr ⟨hab, h1⟩
    · exact (mem_edges_iff G).mpr ⟨hbc, h2⟩
    · exact (mem_edges_iff G).mpr ⟨hac, h3⟩
  have hne_ab_bc : (a, b) ≠ (b, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1
  have hne_ab_ac : (a, b) ≠ (a, c) := fun h => ne_of_lt hbc (Prod.mk.inj h).2
  have hne_bc_ac : (b, c) ≠ (a, c) := fun h => ne_of_gt hab (Prod.mk.inj h).1
  have hTcard : T.card = 3 := by
    simp [T, hne_ab_bc, hne_ab_ac, hne_bc_ac]
  have hab_T : (a, b) ∈ T := by simp [T]
  have hbc_T : (b, c) ∈ T := by simp [T]
  have hac_T : (a, c) ∈ T := by simp [T]
  have hreach_ab : reachA T a b := Relation.ReflTransGen.single (Or.inl hab_T)
  have hreach_bc : reachA T b c := Relation.ReflTransGen.single (Or.inl hbc_T)
  have hreach_ac : reachA T a c := Relation.ReflTransGen.single (Or.inl hac_T)
  let C0 : Finset V := {a, b, c}
  have hC0_card : C0.card = 3 := by
    simp [C0, ne_of_lt hab, ne_of_lt hac, ne_of_lt hbc]
  have hcomp_a : compOf T a = C0 := by
    ext w
    simp only [mem_compOf_iff, C0, mem_insert, mem_singleton]
    constructor
    · intro hr
      unfold reachA at hr
      induction hr with
      | refl => exact Or.inl rfl
      | @tail y z _ hyz _ =>
        rcases hyz with h | h <;> simp only [T, mem_insert, mem_singleton, Prod.mk.injEq] at h
        · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
        · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact Relation.ReflTransGen.refl
      · exact hreach_ab
      · exact hreach_ac
  have hcomp_out : ∀ v : V, v ∉ C0 → compOf T v = {v} := by
    intro v hv
    ext w
    simp only [mem_compOf_iff, mem_singleton]
    constructor
    · intro hr
      unfold reachA at hr
      rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨y, hstep, _⟩
      · rfl
      · exfalso
        rcases hstep with h | h <;> simp only [T, mem_insert, mem_singleton, Prod.mk.injEq] at h
        · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [C0] at hv
        · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [C0] at hv
    · rintro rfl; exact Relation.ReflTransGen.refl
  have hC0_mem : C0 ∈ comps T := by
    rw [← hcomp_a]; exact mem_image_of_mem _ (mem_univ a)
  have hcomps_eq : comps T = insert C0 ((Finset.univ \ C0).image fun v => ({v} : Finset V)) := by
    ext X
    simp only [comps, mem_image, mem_univ, true_and, mem_insert, mem_sdiff]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ C0
      · left
        have hrv : reachA T v a := by
          simp only [C0, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact reachA_symm hreach_ab
          · exact reachA_symm hreach_ac
        rw [compOf_eq_iff.mpr hrv, hcomp_a]
      · right
        exact ⟨v, hv, (hcomp_out v hv).symm⟩
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨a, hcomp_a⟩
      · exact ⟨v, hcomp_out v hv⟩
  have hC0_notin : C0 ∉ (Finset.univ \ C0).image (fun v => ({v} : Finset V)) := by
    intro hm
    obtain ⟨v, _, hv⟩ := mem_image.mp hm
    have hcard := congrArg Finset.card hv
    rw [card_singleton, hC0_card] at hcard
    omega
  have hC0_le_V : 3 ≤ Fintype.card V := by
    rw [← hC0_card]
    exact card_le_univ C0
  have hrest_card : ((Finset.univ \ C0).image (fun v => ({v} : Finset V))).card =
      Fintype.card V - 3 := by
    rw [card_image_of_injective _ Finset.singleton_injective, card_sdiff,
      inter_eq_left.mpr (subset_univ C0), card_univ, hC0_card]
  have hcomps_card : (comps T).card = Fintype.card V - 2 := by
    rw [hcomps_eq, card_insert_of_notMem hC0_notin, hrest_card]
    omega
  have hrank : rank T = 2 := by
    unfold rank
    rw [hcomps_card]
    omega
  -- Compute `compN` on `C0` and on every singleton component `{v}`
  have hcompEdges_C0 : compEdges T C0 = T := by
    ext e
    simp only [compEdges, mem_filter, and_iff_left_iff_imp]
    intro he
    simp only [T, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [C0]
  have haC0 : a ∈ C0 := by simp [C0]
  have hbC0 : b ∈ C0 := by simp [C0]
  have hcC0 : c ∈ C0 := by simp [C0]
  let φ : V → Equiv.Perm (Lab q) := fun v =>
    if v = b then σ.trans h1
    else if v = c then σ.trans h2 * σ.trans h1
    else 1
  have hφa : φ a = 1 := by simp [φ, ne_of_lt hab, ne_of_lt hac]
  have hφb : φ b = σ.trans h1 := by simp [φ]
  have hφc : φ c = σ.trans h2 * σ.trans h1 := by simp [φ, ne_of_gt hbc]
  have hdet : ∀ x : {v : V // v ∈ C0} → Lab q, compMatch G σ T C0 x →
      ∀ v : {v : V // v ∈ C0}, x v = φ v.val (x ⟨a, haC0⟩) := by
    intro x hx ⟨v, hv⟩
    have hv' := hv
    simp only [C0, mem_insert, mem_singleton] at hv'
    rcases hv' with hv_eq | hv_eq | hv_eq
    · have : (⟨v, hv⟩ : {w : V // w ∈ C0}) = ⟨a, haC0⟩ := Subtype.ext hv_eq
      rw [this]; simp [hφa]
    · have : (⟨v, hv⟩ : {w : V // w ∈ C0}) = ⟨b, hbC0⟩ := Subtype.ext hv_eq
      rw [this, hφb]
      exact (hx (a, b) (by rw [hcompEdges_C0]; exact hab_T) h1 haC0 hbC0).symm
    · have : (⟨v, hv⟩ : {w : V // w ∈ C0}) = ⟨c, hcC0⟩ := Subtype.ext hv_eq
      rw [this, hφc]
      have hxb := hx (a, b) (by rw [hcompEdges_C0]; exact hab_T) h1 haC0 hbC0
      have hxc := hx (b, c) (by rw [hcompEdges_C0]; exact hbc_T) h2 hbC0 hcC0
      dsimp only [Equiv.Perm.mul_apply]
      rw [hxb, hxc]
  let γ : Equiv.Perm (Lab q) := (σ.trans h2 * σ.trans h1).symm * σ.trans h3
  have hcompN_C0 : compN G σ T C0 = q - moved γ := by
    apply compN_unicyclic G σ hTsub hC0_mem a haC0 φ hφa hdet γ
    · intro e he hadj
      rw [hcompEdges_C0] at he
      simp only [T, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · left; rw [hφa, hφb]; simp [← Equiv.Perm.inv_def]
      · left; rw [hφb, hφc]; simp [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
      · right; rw [hφa, hφc]; simp [γ]
    · refine ⟨(a, c), by rw [hcompEdges_C0]; exact hac_T, h3, ?_⟩
      rw [hφa, hφc]; simp [γ]
  have hmoved_γ : moved γ = moved ((σ.trans h3).symm * (σ.trans h2 * σ.trans h1)) := by
    have hγ_symm : γ.symm = (σ.trans h3).symm * (σ.trans h2 * σ.trans h1) := by
      simp [γ, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
    rw [← moved_symm γ, hγ_symm]
  have hN : N G σ T = (q - moved γ) * q ^ (Fintype.card V - 3) := by
    rw [N_eq_prod_compN, hcomps_eq, Finset.prod_insert hC0_notin, hcompN_C0]
    congr 1
    have hrest : ∏ X ∈ (Finset.univ \ C0).image (fun v => ({v} : Finset V)), compN G σ T X =
        ∏ _X ∈ (Finset.univ \ C0).image (fun v => ({v} : Finset V)), q := by
      apply Finset.prod_congr rfl
      intro X hX
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hX
      have hXmem : ({v} : Finset V) ∈ comps T := by
        rw [hcomps_eq]; exact mem_insert_of_mem hX
      apply compN_eq_of_potential G σ hTsub hXmem (fun _ => 1)
      intro e he _
      have h1v := (mem_filter.mp he).2
      have hv_notin : v ∉ C0 := (mem_sdiff.mp hv).2
      have heT := (mem_filter.mp he).1
      rw [mem_singleton] at h1v
      exfalso
      simp only [T, mem_insert, mem_singleton] at heT
      rcases heT with rfl | rfl | rfl
      · exact hv_notin (h1v ▸ haC0)
      · exact hv_notin (h1v ▸ hbC0)
      · exact hv_notin (h1v ▸ haC0)
    rw [hrest, Finset.prod_const, hrest_card]
  rw [hmoved_γ] at hN
  exact ⟨hTsub, hTcard, hcomps_card, hrank, hN⟩

/-- Component-level lower bound via constant colorings on the joint fixed set of edge transports:
`q - compN G σ A C ≤ ∑ e ∈ compEdges A C, moved (σ e)`. -/
lemma compN_sub_le_sum_edge_moved {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) :
    q - compN G σ A C ≤
      ∑ e ∈ (compEdges A C).attach,
        moved (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1))) := by
  let F : Finset (Equiv.Perm (Lab q)) :=
    (compEdges A C).attach.image (fun e =>
      σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)))
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
  have hfix_le : (fixSet F).card ≤ compN G σ A C := by
    unfold compN
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun c : {x : Lab q // x ∈ fixSet F} =>
        ⟨fun _ => c.val, fun e he hadj _ _ => by
          have hmem : σ.trans hadj ∈ F :=
            mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, rfl⟩
          exact (mem_filter.mp c.property).2 _ hmem⟩) ?_
    intro c₁ c₂ h
    have hfun : (fun _ : {v : V // v ∈ C} => c₁.val) = (fun _ => c₂.val) :=
      congrArg Subtype.val h
    exact Subtype.ext (congrFun hfun ⟨r, hr⟩)
  calc q - compN G σ A C
      ≤ q - (fixSet F).card := Nat.sub_le_sub_left hfix_le q
    _ ≤ ∑ π ∈ F, moved π := card_sub_fixSet_le_sum_moved F
    _ ≤ ∑ e ∈ (compEdges A C).attach,
          moved (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1))) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)

/-- Graph-level Inequality (1) (direct edge-moved union bound):
for any `A ⊆ edges G` and cover `σ`,
`q^(comps A).card - N G σ A ≤ q^((comps A).card - 1) * ∑ e ∈ A, moved (σ e)`. -/
theorem pow_comps_sub_N_le_sum_edge_moved {q : ℕ} (σ : Cover G q) {A : Finset (V × V)}
    (hA : A ⊆ edges G) :
    q ^ (comps A).card - N G σ A ≤
      q ^ ((comps A).card - 1) *
        ∑ e ∈ A.attach, moved (σ.trans (adj_of_mem_edges G (hA e.property))) := by
  let w : V × V → ℕ := fun e =>
    if h : G.adj e.1 e.2 then moved (σ.trans h) else 0
  have hw_eq : ∀ {S : Finset (V × V)} (hS : S ⊆ edges G),
      ∑ e ∈ S.attach, moved (σ.trans (adj_of_mem_edges G (hS e.property))) =
        ∑ e ∈ S, w e := by
    intro S hS
    rw [← Finset.sum_attach S w]
    apply Finset.sum_congr rfl
    intro e _
    simp [w, adj_of_mem_edges G (hS e.property)]
  rw [N_eq_prod_compN, hw_eq hA]
  have hbound := (prod_pow_sub_prod_le (comps A) q (compN G σ A)
    (fun C => ∑ e ∈ compEdges A C, w e)
    (fun C hC => compN_le G σ hA hC)
    (fun C hC => by
      have hsub : compEdges A C ⊆ edges G := (filter_subset _ _).trans hA
      rw [← hw_eq hsub]
      exact compN_sub_le_sum_edge_moved G σ hA hC)).2
  rwa [sum_compEdges_eq] at hbound

/-- Spanning-tree loop version of Inequality (1): given a spanning-tree potential `φ_C` on each
component `C ∈ comps A`, `q^(comps A).card - N G σ A` is bounded by `q^((comps A).card - 1)` times
the sum of moved counts of all fundamental loop permutations `(φ_C e.2)⁻¹ * σ(e) * φ_C e.1`. -/
theorem pow_comps_sub_N_le_sum_tree_loops {q : ℕ} (σ : Cover G q) {A : Finset (V × V)}
    (hA : A ⊆ edges G)
    (r : ∀ C ∈ comps A, V) (hr : ∀ C (hC : C ∈ comps A), r C hC ∈ C)
    (φ : ∀ C ∈ comps A, V → Equiv.Perm (Lab q))
    (hφr : ∀ C (hC : C ∈ comps A), φ C hC (r C hC) = 1)
    (hdet : ∀ C (hC : C ∈ comps A) (x : {v : V // v ∈ C} → Lab q), compMatch G σ A C x →
      ∀ v : {v : V // v ∈ C}, x v = φ C hC v.val (x ⟨r C hC, hr C hC⟩)) :
    q ^ (comps A).card - N G σ A ≤
      q ^ ((comps A).card - 1) *
        ∑ C ∈ (comps A).attach,
          ∑ e ∈ (compEdges A C.val).attach,
            moved ((φ C.val C.property e.val.2).symm *
              (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) *
                φ C.val C.property e.val.1)) := by
  rw [N_eq_prod_compN]
  let d : Finset V → ℕ := fun C =>
    if hC : C ∈ comps A then
      ∑ e ∈ (compEdges A C).attach,
        moved ((φ C hC e.val.2).symm *
          (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) * φ C hC e.val.1))
    else 0
  have hsum_d : ∑ C ∈ comps A, d C =
      ∑ C ∈ (comps A).attach,
        ∑ e ∈ (compEdges A C.val).attach,
          moved ((φ C.val C.property e.val.2).symm *
            (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) *
              φ C.val C.property e.val.1)) := by
    rw [← Finset.sum_attach (comps A) d]
    apply Finset.sum_congr rfl
    intro C _
    simp [d, C.property]
  rw [← hsum_d]
  refine (prod_pow_sub_prod_le (comps A) q (compN G σ A) d
    (fun C hC => compN_le G σ hA hC)
    (fun C hC => ?_)).2
  simp only [d, hC, ↓reduceDIte]
  rw [compN_eq_fixSet_of_tree G σ hA hC (r C hC) (hr C hC) (φ C hC) (hφr C hC) (hdet C hC)]
  exact (card_sub_fixSet_le_sum_moved _).trans (Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _))

/-! ## Section 4: Simple Cycles, Girth Classification, Kaul–Mudrock Q9, and Sharp Girth-`g` Bounds -/

/-- A simple cycle of length `k ≥ 3` inside an edge subset `A`. -/
def IsCycleInEdgeSet {V : Type*} (A : Finset (V × V)) (k : ℕ) (cyc : Fin k → V) : Prop :=
  3 ≤ k ∧ Function.Injective cyc ∧
  ∀ i : Fin k, adjA A (cyc i) (cyc ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro hk; subst hk; exact Fin.elim0 i))⟩)

/-- A simple cycle of length `k ≥ 3` in the graph `G`. -/
def IsCycle {V : Type*} (G : FinGraph V) (k : ℕ) (cyc : Fin k → V) : Prop :=
  3 ≤ k ∧ Function.Injective cyc ∧
  ∀ i : Fin k, G.adj (cyc i) (cyc ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro hk; subst hk; exact Fin.elim0 i))⟩)

/-- `G` has girth at least `g` (no simple cycle of length strictly less than `g`). -/
def HasNoCycleLt {V : Type*} (G : FinGraph V) (g : ℕ) : Prop :=
  ∀ k < g, ∀ cyc : Fin k → V, ¬ IsCycle G k cyc

lemma hasNoCycleLt_three {V : Type*} (G : FinGraph V) : HasNoCycleLt G 3 := by
  intro k hk _ hcyc
  have := hcyc.1
  omega

lemma isCycle_of_edgeSet {A : Finset (V × V)} (hA : A ⊆ edges G) {k : ℕ} {cyc : Fin k → V}
    (h : IsCycleInEdgeSet A k cyc) : IsCycle G k cyc := by
  refine ⟨h.1, h.2.1, fun i => ?_⟩
  rcases h.2.2 i with h1 | h2
  · exact adj_of_mem_edges G (hA h1)
  · exact G.symm (adj_of_mem_edges G (hA h2))

/-- Walk in an edge subset `T` from `u` to `v` represented as a nonempty list of vertices. -/
private def IsWalk (T : Finset (V × V)) (u v : V) (p : List V) : Prop :=
  ∃ hne : p ≠ [], p.head hne = u ∧ p.getLast hne = v ∧
  ∀ (i : ℕ) (hi : i + 1 < p.length), adjA T p[i] p[i + 1]

omit [Fintype V] [LinearOrder V] in
private lemma exists_walk_of_reachA {T : Finset (V × V)} {u v : V} (h : reachA T u v) :
    ∃ p : List V, IsWalk T u v p := by
  unfold reachA at h
  induction h with
  | refl =>
    refine ⟨[u], List.cons_ne_nil _ _, rfl, rfl, fun i hi => ?_⟩
    simp at hi
  | @tail y z _ hyz ih =>
    obtain ⟨p, hne, hhead, hlast, hstep⟩ := ih
    refine ⟨p ++ [z], List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _), ?_, ?_, ?_⟩
    · rw [List.head_append_of_ne_nil hne]; exact hhead
    · simp
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < p.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hstep i hlt
      · have hi_eq : i = p.length - 1 := by omega
        have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hne
        have hleft : (p ++ [z])[i] = p.getLast hne := by
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
          congr 1
        have hright : (p ++ [z])[i + 1] = z := by
          rw [List.getElem_append_right (by omega)]
          have : i + 1 - p.length = 0 := by omega
          simp [this]
        rw [hleft, hlast, hright]
        exact hyz

omit [Fintype V] [LinearOrder V] in
private lemma nodup_of_min_walk {T : Finset (V × V)} {u v : V} {p : List V}
    (hp : IsWalk T u v p)
    (hmin : ∀ q : List V, IsWalk T u v q → p.length ≤ q.length) :
    p.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  dsimp only at heq ⊢
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
  obtain ⟨hne_p, hhead, hlast, hstep⟩ := hp
  let q : List V := p.take (i + 1) ++ p.drop (j + 1)
  have hq_len : q.length = (i + 1) + (p.length - (j + 1)) := by
    simp [q, List.length_take, List.length_drop, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
  have hq_lt : q.length < p.length := by omega
  have hq_ne : q ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp [hq_len] at this
  have hq_head : q.head hq_ne = u := by
    have ht_ne : p.take (i + 1) ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ p.length)] at this
    rw [List.head_append_of_ne_nil ht_ne]
    rw [← hhead, List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
  have hq_last : q.getLast hq_ne = v := by
    by_cases hdrop : p.drop (j + 1) = []
    · have hj_last : j = p.length - 1 := by
        have := congrArg List.length hdrop
        simp [List.length_drop] at this
        omega
      have hq_eq : q = p.take (i + 1) := by simp [q, hdrop]
      have hlast_take : (p.take (i + 1)).getLast (by rw [← hq_eq]; exact hq_ne) = p[i] := by
        rw [List.getLast_eq_getElem, List.getElem_take]
        congr 1
        simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
      have hlast_p : p[j] = v := by
        rw [← hlast, List.getLast_eq_getElem]
        congr 1
      calc q.getLast hq_ne = (p.take (i + 1)).getLast (by rw [← hq_eq]; exact hq_ne) := by
              congr 1
        _ = p[i] := hlast_take
        _ = p[j] := heq
        _ = v := hlast_p
    · rw [List.getLast_append_of_ne_nil _ hdrop, List.getLast_drop hdrop, hlast]
  have hq_step : ∀ (t : ℕ) (ht : t + 1 < q.length), adjA T q[t] q[t + 1] := by
    intro t ht
    have htake_len : (p.take (i + 1)).length = i + 1 := by
      simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
    by_cases ht1 : t + 1 < i + 1
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_take, List.getElem_take]
      exact hstep t (by omega)
    · by_cases ht2 : t < i + 1
      · have hti : t = i := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
          List.getElem_take, List.getElem_drop]
        simp only [hti, htake_len, Nat.sub_self, add_zero]
        rw [heq]
        exact hstep j (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_drop, List.getElem_drop]
        have hidx : j + 1 + (t + 1 - (p.take (i + 1)).length) =
            (j + 1 + (t - (p.take (i + 1)).length)) + 1 := by omega
        simp only [hidx]
        exact hstep (j + 1 + (t - (p.take (i + 1)).length)) (by omega)
  have hle := hmin q ⟨hq_ne, hq_head, hq_last, hq_step⟩
  omega

/-- Every non-forest edge subset `A ⊆ edges G` (`rank A < A.card`) contains a simple cycle
entirely inside one connected component `C ∈ comps A`. -/
lemma exists_cycle_in_comp_of_not_forest {A : Finset (V × V)} (hA : A ⊆ edges G)
    (hnot : rank A < A.card) :
    ∃ C ∈ comps A, ∃ (k : ℕ) (cyc : Fin k → V),
      IsCycleInEdgeSet A k cyc ∧ ∀ i : Fin k, cyc i ∈ C := by
  have hcomp_ex : ∃ C ∈ comps A, C.card - 1 < (compEdges A C).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ C ∈ comps A, (compEdges A C).card ≤ ∑ C ∈ comps A, (C.card - 1) :=
      Finset.sum_le_sum hall
    rw [sum_compEdges_card, ← rank_eq_sum] at hle
    omega
  obtain ⟨C, hC, hCgt⟩ := hcomp_ex
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
  obtain ⟨_, _, _, T, hTA, hTcard, hTreach, _⟩ :=
    exists_tree_potential G (canonicalCover G 1) hA hC r hr
  have hex_edge : ∃ e ∈ compEdges A C, e ∉ T := by
    by_contra hall
    push Not at hall
    have hle := card_le_card hall
    omega
  obtain ⟨e, heC, henT⟩ := hex_edge
  obtain ⟨he1C, he2C⟩ := compEdges_both_mem hC heC
  have heA : e ∈ A := (mem_filter.mp heC).1
  have hreach_e : reachA T e.1 e.2 := hTreach e.1 he1C e.2 he2C
  have hex_len : ∃ n : ℕ, ∃ p : List V, IsWalk T e.1 e.2 p ∧ p.length = n := by
    obtain ⟨p, hp⟩ := exists_walk_of_reachA hreach_e
    exact ⟨p.length, p, hp, rfl⟩
  let m := Nat.find hex_len
  obtain ⟨p, hp, hplen⟩ := Nat.find_spec hex_len
  have hmin : ∀ q : List V, IsWalk T e.1 e.2 q → p.length ≤ q.length := by
    intro q hq
    rw [hplen]
    exact Nat.find_min' hex_len ⟨q, hq, rfl⟩
  have hnodup : p.Nodup := nodup_of_min_walk hp hmin
  obtain ⟨hne_p, hhead, hlast, hstep⟩ := hp
  have hlt_e : e.1 < e.2 := lt_of_mem_edges G (hA heA)
  have hne_e : e.1 ≠ e.2 := ne_of_lt hlt_e
  have hlen_ge3 : 3 ≤ p.length := by
    by_contra hlt3
    have hpos : 0 < p.length := List.length_pos_of_ne_nil hne_p
    have hcases : p.length = 1 ∨ p.length = 2 := by omega
    rcases hcases with h1 | h2
    · have h0 : p.head hne_p = p.getLast hne_p := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
        congr 1; omega
      rw [hhead, hlast] at h0
      exact hne_e h0
    · have hadjT : adjA T p[0] p[1] := hstep 0 (by omega)
      have hp0 : p[0] = e.1 := by rw [← List.head_eq_getElem_zero hne_p, hhead]
      have hp1 : p[1] = e.2 := by
        rw [← hlast, List.getLast_eq_getElem]
        congr 1; omega
      rw [hp0, hp1] at hadjT
      rcases hadjT with hfwd | hrev
      · exact henT hfwd
      · have hrev_A : (e.2, e.1) ∈ A := (mem_filter.mp (hTA hrev)).1
        exact lt_asymm hlt_e (lt_of_mem_edges G (hA hrev_A))
  let cyc : Fin p.length → V := fun i => p[i.val]
  have hinj : Function.Injective cyc := by
    intro i j hij
    exact List.nodup_iff_injective_getElem.mp hnodup hij
  have hT_sub_A : T ⊆ A := hTA.trans (filter_subset _ _)
  have hcyc_adj : ∀ i : Fin p.length,
      adjA A (cyc i) (cyc ⟨(i.val + 1) % p.length, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < p.length
    · have hmod : (i.val + 1) % p.length = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [cyc, hmod]
      rcases hstep i.val hlt with h1 | h2
      · exact Or.inl (hT_sub_A h1)
      · exact Or.inr (hT_sub_A h2)
    · have hi_last : i.val = p.length - 1 := by omega
      have hmod : (i.val + 1) % p.length = 0 := by
        rw [show i.val + 1 = p.length by omega, Nat.mod_self]
      have hcur : cyc i = e.2 := by
        simp only [cyc]
        rw [← hlast, List.getLast_eq_getElem]
        congr 1
      have hnxt : cyc ⟨(i.val + 1) % p.length, Nat.mod_lt _ (by omega)⟩ = e.1 := by
        simp only [cyc, hmod]
        rw [← List.head_eq_getElem_zero hne_p, hhead]
      rw [hcur, hnxt]
      exact Or.inr heA
  have hcyc_in_C : ∀ i : Fin p.length, cyc i ∈ C := by
    intro i
    have hreach_i : ∀ (t : ℕ) (ht : t < p.length), reachA A e.1 p[t] := by
      intro t
      induction t with
      | zero =>
        intro ht
        have hp0 : p[0] = e.1 := by rw [← List.head_eq_getElem_zero hne_p, hhead]
        rw [hp0]; exact Relation.ReflTransGen.refl
      | succ s ih =>
        intro hs
        have hstep_s : adjA A p[s] p[s + 1] := by
          rcases hstep s hs with h1 | h2
          · exact Or.inl (hT_sub_A h1)
          · exact Or.inr (hT_sub_A h2)
        exact (ih (by omega)).tail hstep_s
    obtain ⟨u0, _, rfl⟩ := mem_image.mp hC
    exact mem_compOf_iff.mpr ((mem_compOf_iff.mp he1C).trans (hreach_i i.val i.isLt))
  exact ⟨C, hC, p.length, cyc, ⟨hlen_ge3, hinj, hcyc_adj⟩, hcyc_in_C⟩

/-- In a graph with girth `≥ g`, every non-forest `A ⊆ edges G` has `rank A ≥ g - 1`. -/
lemma rank_ge_of_not_forest_of_girth {g : ℕ} (hg : HasNoCycleLt G g)
    {A : Finset (V × V)} (hA : A ⊆ edges G) (hnot : rank A < A.card) :
    g - 1 ≤ rank A := by
  obtain ⟨C, hC, k, cyc, hcyc, hinC⟩ := exists_cycle_in_comp_of_not_forest G hA hnot
  have hkg : g ≤ k := by
    by_contra hlt
    exact hg k (by omega) cyc (isCycle_of_edgeSet G hA hcyc)
  have hkC : k ≤ C.card := by
    have hsub : Finset.univ.image cyc ⊆ C := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact hinC i
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ hcyc.2.1, card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hCrank : C.card - 1 ≤ rank A := by
    rw [rank_eq_sum]
    exact Finset.single_le_sum (f := fun X : Finset V => X.card - 1) (fun _ _ => Nat.zero_le _) hC
  omega

/-- In a graph with girth `≥ g` (`g ≥ 3`), every non-forest `A ⊆ edges G` with `rank A = g - 1`
has exact cardinality `A.card = g` (it is a single chordless `g`-cycle plus isolated vertices). -/
lemma card_eq_g_of_rank_eq_g_sub_one {g : ℕ} (hg3 : 3 ≤ g) (hg : HasNoCycleLt G g)
    {A : Finset (V × V)} (hA : A ⊆ edges G) (hnot : rank A < A.card) (hrank : rank A = g - 1) :
    A.card = g := by
  obtain ⟨C, hC, k, cyc, hcyc, hinC⟩ := exists_cycle_in_comp_of_not_forest G hA hnot
  have hkg : g ≤ k := by
    by_contra hlt
    exact hg k (by omega) cyc (isCycle_of_edgeSet G hA hcyc)
  have hkC : k ≤ C.card := by
    have hsub : Finset.univ.image cyc ⊆ C := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact hinC i
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ hcyc.2.1, card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hCrank : C.card - 1 ≤ rank A := by
    rw [rank_eq_sum]
    exact Finset.single_le_sum (f := fun X : Finset V => X.card - 1) (fun _ _ => Nat.zero_le _) hC
  have hkeq : k = g := by omega
  subst hkeq
  have hCcard : C.card = k := by omega
  -- `cyc : Fin k → C` is surjective onto `C`
  have himgC : Finset.univ.image cyc = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact hinC i
    · rw [card_image_of_injective _ hcyc.2.1, card_univ, Fintype.card_fin, hCcard]
  -- Every component `X ≠ C` has size 1, hence 0 edges
  have hother : ∀ X ∈ comps A, X ≠ C → (compEdges A X).card = 0 := by
    intro X hX hne
    have hsum : ∑ Y ∈ comps A, (Y.card - 1) = k - 1 := by rw [← rank_eq_sum, hrank]
    have hX1 : X.card - 1 = 0 := by
      have hpair : (C.card - 1) + (X.card - 1) ≤ ∑ Y ∈ comps A, (Y.card - 1) := by
        have hsub : ({C, X} : Finset (Finset V)) ⊆ comps A := by
          intro Y hY
          simp only [mem_insert, mem_singleton] at hY
          rcases hY with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := fun Y : Finset V => Y.card - 1) hsub
        rwa [Finset.sum_pair hne.symm] at hle
      omega
    have h2 := two_mul_compEdges_le G hA hX
    rw [hX1, mul_zero] at h2
    omega
  have hAcard_eq : A.card = (compEdges A C).card := by
    rw [← sum_compEdges_card, Finset.sum_eq_single C]
    · intro X hX hne; exact hother X hX hne
    · intro hnotC; exact False.elim (hnotC hC)
  -- Every edge in `compEdges A C` must be a cycle edge (any chord yields a cycle of length `< k`)
  let cycEdges : Finset (V × V) :=
    Finset.univ.image (fun i : Fin k =>
      canonEdge (cyc i) (cyc ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))
  have hsub_cyc : compEdges A C ⊆ cycEdges := by
    intro e he
    obtain ⟨h1C, h2C⟩ := compEdges_both_mem hC he
    have heA : e ∈ A := (mem_filter.mp he).1
    have hlt_e : e.1 < e.2 := lt_of_mem_edges G (hA heA)
    have hadj_e : G.adj e.1 e.2 := adj_of_mem_edges G (hA heA)
    have he_canon : canonEdge e.1 e.2 = e := by
      unfold canonEdge; simp [hlt_e]
    obtain ⟨i, _, hi⟩ := mem_image.mp (himgC.symm ▸ h1C)
    obtain ⟨j, _, hj⟩ := mem_image.mp (himgC.symm ▸ h2C)
    have hij : i ≠ j := fun h => ne_of_lt hlt_e (by rw [← hi, ← hj, h])
    let d : ℕ := (j.val + k - i.val) % k
    have hd_lt : d < k := Nat.mod_lt _ (by omega)
    have hd_ne0 : d ≠ 0 := by
      intro h0
      dsimp only [d] at h0
      have : j.val % k = i.val % k := by
        by_cases hle : i.val ≤ j.val
        · have h1 : (j.val - i.val) % k = 0 := by
            have heq : j.val + k - i.val = (j.val - i.val) + k := by omega
            rw [heq, Nat.add_mod_right] at h0; exact h0
          rw [Nat.mod_eq_of_lt (by omega : j.val - i.val < k)] at h1
          have : i.val = j.val := by omega
          rw [this]
        · have h1 : j.val + k - i.val < k := by omega
          rw [Nat.mod_eq_of_lt h1] at h0
          omega
      rw [Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt] at this
      exact hij (Fin.ext this.symm)
    have hid_eq : (i.val + d) % k = j.val := by
      dsimp only [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : i.val + (j.val + k - i.val) = j.val + k := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    by_cases hd1 : d = 1
    · have hj_eq : j = ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only; rw [← hd1, hid_eq]
      rw [← he_canon, ← hi, ← hj, hj_eq]
      exact mem_image_of_mem _ (mem_univ i)
    · by_cases hdk : d = k - 1
      · have hi_eq : i = ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only
          have h1 : (j.val + 1) % k = (i.val + d + 1) % k := by
            rw [← hid_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1, hdk, show i.val + (k - 1) + 1 = i.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        rw [← he_canon, canonEdge_symm, ← hi, ← hj, hi_eq]
        exact mem_image_of_mem _ (mem_univ j)
      · -- `2 ≤ d ≤ k - 2`, so taking the arc from `i` to `j` plus chord `e` gives a `(d+1)`-cycle!
        exfalso
        have hd_ge2 : 2 ≤ d := by omega
        have hd_le : d + 1 < k := by omega
        let cyc' : Fin (d + 1) → V := fun t =>
          cyc ⟨(i.val + t.val) % k, Nat.mod_lt _ (by omega)⟩
        have hcyc'_is : IsCycle G (d + 1) cyc' := by
          refine ⟨by omega, ?_, ?_⟩
          · intro t₁ t₂ ht
            have hidx := congrArg Fin.val (hcyc.2.1 ht)
            dsimp only at hidx
            by_contra hne
            have hne_val : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
            wlog hlt_t : t₁.val < t₂.val generalizing t₁ t₂
            · exact this ht.symm hidx.symm (Ne.symm hne) (Ne.symm hne_val) (by omega)
            have ht1 := t₁.isLt
            have ht2 := t₂.isLt
            have hq1 := Nat.div_add_mod (i.val + t₁.val) k
            have hq2 := Nat.div_add_mod (i.val + t₂.val) k
            have hq_le : (i.val + t₁.val) / k ≤ (i.val + t₂.val) / k :=
              Nat.div_le_div_right (by omega)
            rcases eq_or_lt_of_le hq_le with hqeq | hqlt
            · rw [hqeq] at hq1; omega
            · have hstep_k : k * ((i.val + t₁.val) / k + 1) ≤ k * ((i.val + t₂.val) / k) :=
                Nat.mul_le_mul_left k hqlt
              rw [Nat.mul_add, mul_one] at hstep_k
              omega
          · intro t
            by_cases ht_last : t.val + 1 < d + 1
            · have hmod : (t.val + 1) % (d + 1) = t.val + 1 := Nat.mod_eq_of_lt ht_last
              dsimp only [cyc']
              have hstep_mod :
                  (i.val + (t.val + 1) % (d + 1)) % k = ((i.val + t.val) % k + 1) % k := by
                rw [hmod, ← Nat.add_assoc]
                symm
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have hfin : (⟨(i.val + (t.val + 1) % (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                  ⟨((i.val + t.val) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext hstep_mod
              rw [hfin]
              exact (isCycle_of_edgeSet G hA hcyc).2.2
                ⟨(i.val + t.val) % k, Nat.mod_lt _ (by omega)⟩
            · have ht_eq : t.val = d := by omega
              have hmod : (t.val + 1) % (d + 1) = 0 := by
                rw [show t.val + 1 = d + 1 by omega, Nat.mod_self]
              dsimp only [cyc']
              have hcur : cyc ⟨(i.val + t.val) % k, Nat.mod_lt _ (by omega)⟩ = e.2 := by
                have hfin : (⟨(i.val + t.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
                  Fin.ext (by dsimp only; rw [ht_eq, hid_eq])
                rw [hfin, hj]
              have hnxt :
                  cyc ⟨(i.val + (t.val + 1) % (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ = e.1 := by
                have hfin :
                    (⟨(i.val + (t.val + 1) % (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
                  Fin.ext (by dsimp only; rw [hmod, add_zero, Nat.mod_eq_of_lt i.isLt])
                rw [hfin, hi]
              rw [hcur, hnxt]
              exact G.symm hadj_e
        exact hg (d + 1) hd_le cyc' hcyc'_is
  have hle_k : A.card ≤ k := by
    rw [hAcard_eq]
    calc (compEdges A C).card ≤ cycEdges.card := card_le_card hsub_cyc
      _ ≤ (Finset.univ : Finset (Fin k)).card := card_image_le
      _ = k := by simp
  omega

/-- Sharp odd-girth asymptotic bound (Kaul–Mudrock Theorem 5, odd girth case):
if `G` has no cycle of length `< g` (`g ≥ 3` odd, `n ≥ g`), then for every `q ≥ 1`,
`chromCount G q - dpMin G q ≤ 2^|E(G)| * q^(n - g)`. -/
theorem odd_girth_asymptotic_bound {g : ℕ} (hodd : Odd g) (hg3 : 3 ≤ g)
    (hgn : g ≤ Fintype.card V) (hg : HasNoCycleLt G g) {q : ℕ} (hq : 1 ≤ q) :
    (chromCount G q : ℝ) - (dpMin G q : ℝ) ≤
      (2 : ℝ) ^ (edges G).card * (q : ℝ) ^ (Fintype.card V - g) := by
  obtain ⟨σ, hσ⟩ := exists_minimizer G q
  rw [← hσ, chromCount_eq_sum_powerset, dpCount_eq_sum_powerset, ← Finset.sum_sub_distrib]
  have hterm : ∀ A ∈ (edges G).powerset,
      (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card - (-1 : ℝ) ^ A.card * (N G σ A : ℝ) ≤
        (q : ℝ) ^ (Fintype.card V - g) := by
    intro A hA
    have hAsub : A ⊆ edges G := mem_powerset.mp hA
    have hdiff_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (comps A).card - (N G σ A : ℝ) := by
      have hle : N G σ A ≤ q ^ (comps A).card := N_le_pow_comps G σ hAsub
      have hle' : (N G σ A : ℝ) ≤ ((q ^ (comps A).card : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_pow] at hle'
      linarith
    have hfactor :
        (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card - (-1 : ℝ) ^ A.card * (N G σ A : ℝ) =
        (-1 : ℝ) ^ A.card * ((q : ℝ) ^ (comps A).card - (N G σ A : ℝ)) := by ring
    rw [hfactor]
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hrhs_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - g) := pow_nonneg hq_nonneg _
    by_cases hf : rank A = A.card
    · have hN := N_forest G σ hAsub hf
      rw [hN, Nat.cast_pow, sub_self, mul_zero]
      exact hrhs_nonneg
    · have hnot : rank A < A.card := lt_of_le_of_ne (rank_le_card A) hf
      by_cases hlow : rank A = g - 1
      · have hcardg : A.card = g := card_eq_g_of_rank_eq_g_sub_one G hg3 hg hAsub hnot hlow
        rw [hcardg, hodd.neg_one_pow]
        linarith
      · have hr_ge_sub : g - 1 ≤ rank A := rank_ge_of_not_forest_of_girth G hg hAsub hnot
        have hr_ge : g ≤ rank A := by omega
        have hcle : (comps A).card ≤ Fintype.card V - g := by
          have := comps_card_le A
          unfold rank at hr_ge
          omega
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hpow_le : (q : ℝ) ^ (comps A).card ≤ (q : ℝ) ^ (Fintype.card V - g) :=
          pow_le_pow_right₀ hq1 hcle
        have habs_le : (-1 : ℝ) ^ A.card * ((q : ℝ) ^ (comps A).card - (N G σ A : ℝ)) ≤
            (q : ℝ) ^ (comps A).card - (N G σ A : ℝ) := by
          rcases Nat.even_or_odd A.card with hev | hod
          · rw [hev.neg_one_pow, one_mul]
          · rw [hod.neg_one_pow]; linarith
        have hN_nonneg : (0 : ℝ) ≤ (N G σ A : ℝ) := Nat.cast_nonneg _
        linarith
  calc ∑ A ∈ (edges G).powerset,
          ((-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card - (-1 : ℝ) ^ A.card * (N G σ A : ℝ))
      ≤ ∑ _A ∈ (edges G).powerset, (q : ℝ) ^ (Fintype.card V - g) :=
        Finset.sum_le_sum hterm
    _ = ((edges G).powerset.card : ℝ) * (q : ℝ) ^ (Fintype.card V - g) := by
        simp [Finset.sum_const]
    _ = (2 : ℝ) ^ (edges G).card * (q : ℝ) ^ (Fintype.card V - g) := by
        rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]

/-- **Kaul–Mudrock v1 Question 8 / v2 Question 9 (`arXiv:1904.07697`)**:
For every finite simple graph `G` on `n ≥ 3` vertices and every `q ≥ 1`,
`P(G, q) - P_DP(G, q) ≤ 2^|E(G)| * q^(n - 3)`. -/
theorem kaul_mudrock_q9_asymptotic_bound (hn : 3 ≤ Fintype.card V) {q : ℕ} (hq : 1 ≤ q) :
    (chromCount G q : ℝ) - (dpMin G q : ℝ) ≤
      (2 : ℝ) ^ (edges G).card * (q : ℝ) ^ (Fintype.card V - 3) :=
  odd_girth_asymptotic_bound G ⟨1, rfl⟩ le_rfl hn (hasNoCycleLt_three G) hq

/-- Sharp even-girth separation (Kaul–Mudrock Theorem 5 & Corollary 6):
if `G` has no cycle of length `< g` (`g ≥ 4` even, `n ≥ g`) and contains at least one `g`-cycle,
then twisting a single edge of that `g`-cycle by a derangement yields
`chromCount G q - dpMin G q ≥ q^(n - g + 1) - 2^|E(G)| * q^(n - g)` for every `q ≥ 2`. -/
theorem even_girth_strict_separation {g : ℕ} (heven : Even g) (hg4 : 4 ≤ g)
    (hgn : g ≤ Fintype.card V) (hg : HasNoCycleLt G g)
    {cyc : Fin g → V} (hcyc : IsCycle G g cyc) {q : ℕ} (hq : 2 ≤ q) :
    (q : ℝ) ^ (Fintype.card V - g + 1) -
        (2 : ℝ) ^ (edges G).card * (q : ℝ) ^ (Fintype.card V - g) ≤
      (chromCount G q : ℝ) - (dpMin G q : ℝ) := by
  let idx : Fin g → Fin g := fun i => ⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩
  let edgeOf : Fin g → V × V := fun i => canonEdge (cyc i) (cyc (idx i))
  have hedge_inj : Function.Injective edgeOf := by
    intro i j hij
    have hne_i : cyc i ≠ cyc (idx i) := fun h => G.loopless _ (h ▸ hcyc.2.2 i)
    have hne_j : cyc j ≠ cyc (idx j) := fun h => G.loopless _ (h ▸ hcyc.2.2 j)
    have hpair : (cyc i = cyc j ∧ cyc (idx i) = cyc (idx j)) ∨
        (cyc i = cyc (idx j) ∧ cyc (idx i) = cyc j) := by
      unfold edgeOf canonEdge at hij
      split_ifs at hij with h1 h2 h2
      · left; exact Prod.mk.inj hij
      · right; exact ⟨(Prod.mk.inj hij).1, (Prod.mk.inj hij).2⟩
      · right; exact ⟨(Prod.mk.inj hij).2, (Prod.mk.inj hij).1⟩
      · left; exact ⟨(Prod.mk.inj hij).2, (Prod.mk.inj hij).1⟩
    rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hcyc.2.1 h1
    · exfalso
      have hi_eq : i.val = (j.val + 1) % g := congrArg Fin.val (hcyc.2.1 h1)
      have hj_eq : (i.val + 1) % g = j.val := congrArg Fin.val (hcyc.2.1 h2)
      have h2mod : (j.val + 2) % g = j.val := by
        calc (j.val + 2) % g = ((j.val + 1) + 1) % g := by congr 1
          _ = ((j.val + 1) % g + 1) % g := by
                symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (i.val + 1) % g := by rw [hi_eq]
          _ = j.val := hj_eq
      by_cases hj : j.val + 2 < g
      · rw [Nat.mod_eq_of_lt hj] at h2mod; omega
      · have hlt : j.val + 2 - g < g := by omega
        have hsub : (j.val + 2) % g = j.val + 2 - g := by
          conv_lhs => rw [show j.val + 2 = (j.val + 2 - g) + g by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [hsub] at h2mod
        omega
  let e0 : V × V := edgeOf ⟨0, by omega⟩
  have he0_mem : e0 ∈ edges G := canonEdge_mem_edges G (hcyc.2.2 ⟨0, by omega⟩)
  have he0_lt : e0.1 < e0.2 := lt_of_mem_edges G he0_mem
  let τ : Equiv.Perm (Lab q) := derange q hq
  -- Cover `σ` twisting only `e0` by `τ` and identity everywhere else
  let σ : Cover G q :=
    { trans := fun {u v} _ =>
        if (u, v) = e0 then τ
        else if (v, u) = e0 then τ.symm
        else 1
      rev := fun {u v} _ => by
        by_cases h1 : (u, v) = e0
        · have h2 : (v, u) ≠ e0 := by
            intro h2
            have heq : u = e0.1 ∧ v = e0.2 := Prod.mk.inj h1
            have heq2 : v = e0.1 ∧ u = e0.2 := Prod.mk.inj h2
            exact ne_of_lt he0_lt (heq.1.symm.trans heq2.2)
          simp [h1, h2]
        · by_cases h2 : (v, u) = e0
          · simp [h1, h2]
          · simp [h1, h2, ← Equiv.Perm.inv_def] }
  -- The `g`-cycle edge subset `AC`
  let AC : Finset (V × V) := Finset.univ.image edgeOf
  have hAC_sub : AC ⊆ edges G := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact canonEdge_mem_edges G (hcyc.2.2 i)
  have hAC_card : AC.card = g := by
    rw [card_image_of_injective _ hedge_inj, card_univ, Fintype.card_fin]
  -- Compute `(comps AC).card = Fintype.card V - g + 1`
  let VC : Finset V := Finset.univ.image cyc
  have hVC_card : VC.card = g := by
    rw [card_image_of_injective _ hcyc.2.1, card_univ, Fintype.card_fin]
  have hedge_adjA : ∀ i : Fin g, adjA AC (cyc i) (cyc (idx i)) := by
    intro i
    have hmem : edgeOf i ∈ AC := mem_image_of_mem _ (mem_univ i)
    unfold edgeOf canonEdge at hmem
    split_ifs at hmem
    · exact Or.inl hmem
    · exact Or.inr hmem
  have hreach_cyc : ∀ (t : ℕ) (ht : t < g), reachA AC (cyc ⟨0, by omega⟩) (cyc ⟨t, ht⟩) := by
    intro t
    induction t with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ s ih =>
      intro hs
      have hstep := hedge_adjA ⟨s, by omega⟩
      have hidx_eq : idx ⟨s, by omega⟩ = ⟨s + 1, hs⟩ := by
        apply Fin.ext; exact Nat.mod_eq_of_lt hs
      rw [hidx_eq] at hstep
      exact (ih (by omega)).tail hstep
  have hcomp_0 : compOf AC (cyc ⟨0, by omega⟩) = VC := by
    ext w
    simp only [mem_compOf_iff, VC, mem_image, mem_univ, true_and]
    constructor
    · intro hr
      unfold reachA at hr
      induction hr with
      | refl => exact ⟨⟨0, by omega⟩, rfl⟩
      | @tail y z _ hyz _ =>
        rcases hyz with h | h <;> obtain ⟨i, _, hi⟩ := mem_image.mp h
        · unfold edgeOf canonEdge at hi
          split_ifs at hi
          · exact ⟨idx i, (Prod.mk.inj hi).2⟩
          · exact ⟨i, (Prod.mk.inj hi).2⟩
        · unfold edgeOf canonEdge at hi
          split_ifs at hi
          · exact ⟨i, (Prod.mk.inj hi).1⟩
          · exact ⟨idx i, (Prod.mk.inj hi).1⟩
    · rintro ⟨i, rfl⟩
      exact hreach_cyc i.val i.isLt
  have hcomp_out : ∀ v : V, v ∉ VC → compOf AC v = {v} := by
    intro v hv
    ext w
    simp only [mem_compOf_iff, mem_singleton]
    constructor
    · intro hr
      unfold reachA at hr
      rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨y, hstep, _⟩
      · rfl
      · exfalso
        rcases hstep with h | h <;> obtain ⟨i, _, hi⟩ := mem_image.mp h <;>
          unfold edgeOf canonEdge at hi <;> split_ifs at hi
        · exact hv (mem_image.mpr ⟨i, mem_univ _, (Prod.mk.inj hi).1⟩)
        · exact hv (mem_image.mpr ⟨idx i, mem_univ _, (Prod.mk.inj hi).1⟩)
        · exact hv (mem_image.mpr ⟨idx i, mem_univ _, (Prod.mk.inj hi).2⟩)
        · exact hv (mem_image.mpr ⟨i, mem_univ _, (Prod.mk.inj hi).2⟩)
    · rintro rfl; exact Relation.ReflTransGen.refl
  have hcomps_AC : comps AC = insert VC ((Finset.univ \ VC).image fun v => ({v} : Finset V)) := by
    ext X
    simp only [comps, mem_image, mem_univ, true_and, mem_insert, mem_sdiff]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ VC
      · left
        obtain ⟨i, _, rfl⟩ := mem_image.mp hv
        rw [compOf_eq_iff.mpr (reachA_symm (hreach_cyc i.val i.isLt)), hcomp_0]
      · right
        exact ⟨v, hv, (hcomp_out v hv).symm⟩
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨cyc ⟨0, by omega⟩, hcomp_0⟩
      · exact ⟨v, hcomp_out v hv⟩
  have hVC_notin : VC ∉ (Finset.univ \ VC).image (fun v => ({v} : Finset V)) := by
    intro hm
    obtain ⟨v, _, hv⟩ := mem_image.mp hm
    have hcard := congrArg Finset.card hv
    rw [card_singleton, hVC_card] at hcard
    omega
  have hAC_comps_card : (comps AC).card = Fintype.card V - g + 1 := by
    rw [hcomps_AC, card_insert_of_notMem hVC_notin,
      card_image_of_injective _ Finset.singleton_injective, card_sdiff,
      inter_eq_left.mpr (subset_univ VC), card_univ, hVC_card]
  -- Prove `N G σ AC = 0`: transporting along the `g - 1` untwisted edges forces `x(cyc 0) = x(cyc 1)`,
  -- contradicting the derangement on `e0`!
  have hNAC_zero : N G σ AC = 0 := by
    unfold N
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    have hstep_eq : ∀ i : Fin g, i.val ≠ 0 → x (cyc i) = x (cyc (idx i)) := by
      intro i hi0
      have hne_e0 : edgeOf i ≠ e0 := fun heq =>
        hi0 (congrArg Fin.val (hedge_inj heq))
      have hmem : edgeOf i ∈ AC := mem_image_of_mem _ (mem_univ i)
      have hadj := adj_of_mem_edges G (hAC_sub hmem)
      have hm := hx (edgeOf i) hmem hadj
      have hne_swap : (edgeOf i).2 ≠ e0.1 ∨ (edgeOf i).1 ≠ e0.2 := by
        have hlt_i := lt_of_mem_edges G (hAC_sub hmem)
        by_contra h
        push Not at h
        have : e0.2 < e0.1 := h.2 ▸ h.1 ▸ hlt_i
        exact lt_asymm he0_lt this
      have hnot_rev : ((edgeOf i).2, (edgeOf i).1) ≠ e0 := by
        intro hrev
        rcases Prod.mk.inj hrev with ⟨h1, h2⟩
        rcases hne_swap with h | h <;> exact h (by assumption)
      have htr : σ.trans hadj = 1 := by
        simp only [σ, hne_e0, hnot_rev, ↓reduceIte]
      rw [htr, Equiv.Perm.one_apply] at hm
      unfold edgeOf canonEdge at hm
      split_ifs at hm
      · exact hm
      · exact hm.symm
    have hall_eq : ∀ t : ℕ, 1 ≤ t → t ≤ g →
        x (cyc ⟨t % g, Nat.mod_lt _ (by omega)⟩) = x (cyc ⟨1, by omega⟩) := by
      intro t ht1 htg
      induction t with
      | zero => omega
      | succ s ih =>
        by_cases hs0 : s = 0
        · subst hs0
          have h1 : 1 % g = 1 := Nat.mod_eq_of_lt (by omega)
          simp [h1]
        · have hs_lt : s < g := by omega
          have hprev := ih (by omega) (by omega)
          have hmod_s : s % g = s := Nat.mod_eq_of_lt hs_lt
          have hstep := hstep_eq ⟨s, hs_lt⟩ hs0
          have hidx_s : idx ⟨s, hs_lt⟩ = ⟨(s + 1) % g, Nat.mod_lt _ (by omega)⟩ := rfl
          rw [hidx_s] at hstep
          rw [← hstep]
          simpa [hmod_s] using hprev
    have h01 : x (cyc ⟨0, by omega⟩) = x (cyc ⟨1, by omega⟩) := by
      have hg_eq := hall_eq g (by omega) le_rfl
      simpa [Nat.mod_self] using hg_eq
    have he0_AC : e0 ∈ AC := mem_image_of_mem _ (mem_univ (⟨0, by omega⟩ : Fin g))
    have he0_adj := adj_of_mem_edges G he0_mem
    have hm0 := hx e0 he0_AC he0_adj
    have htr0 : σ.trans he0_adj = τ := by simp [σ]
    rw [htr0] at hm0
    have hidx0 : idx ⟨0, by omega⟩ = (⟨1, by omega⟩ : Fin g) := by
      apply Fin.ext; dsimp only [idx]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only [e0, edgeOf, canonEdge] at hm0
    rw [hidx0] at hm0
    split_ifs at hm0
    · rw [h01] at hm0
      exact derange_ne hq _ hm0
    · rw [← h01] at hm0
      exact derange_ne hq _ hm0
  -- Compare `chromCount G q - dpCount σ` using Whitney inclusion–exclusion
  have hmin_le : (dpMin G q : ℝ) ≤ (dpCount σ : ℝ) := by exact_mod_cast dpMin_le σ
  suffices hsep :
      (q : ℝ) ^ (Fintype.card V - g + 1) -
          (2 : ℝ) ^ (edges G).card * (q : ℝ) ^ (Fintype.card V - g) ≤
        (chromCount G q : ℝ) - (dpCount σ : ℝ) by
    linarith
  rw [chromCount_eq_sum_powerset, dpCount_eq_sum_powerset, ← Finset.sum_sub_distrib]
  -- Split into `{AC}` and `(edges G).powerset.erase AC`
  have hAC_mem : AC ∈ (edges G).powerset := mem_powerset.mpr hAC_sub
  rw [← Finset.add_sum_erase _ _ hAC_mem]
  have hAC_term :
      (-1 : ℝ) ^ AC.card * (q : ℝ) ^ (comps AC).card - (-1 : ℝ) ^ AC.card * (N G σ AC : ℝ) =
        (q : ℝ) ^ (Fintype.card V - g + 1) := by
    rw [hAC_card, heven.neg_one_pow, hAC_comps_card, hNAC_zero]
    simp
  rw [hAC_term]
  have hrest_lower : ∀ A ∈ (edges G).powerset.erase AC,
      -((q : ℝ) ^ (Fintype.card V - g)) ≤
        (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card - (-1 : ℝ) ^ A.card * (N G σ A : ℝ) := by
    intro A hA
    have hAsub : A ⊆ edges G := mem_powerset.mp (mem_erase.mp hA).2
    have hdiff_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (comps A).card - (N G σ A : ℝ) := by
      have hle : N G σ A ≤ q ^ (comps A).card := N_le_pow_comps G σ hAsub
      have hle' : (N G σ A : ℝ) ≤ ((q ^ (comps A).card : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_pow] at hle'
      linarith
    have hfactor :
        (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card - (-1 : ℝ) ^ A.card * (N G σ A : ℝ) =
        (-1 : ℝ) ^ A.card * ((q : ℝ) ^ (comps A).card - (N G σ A : ℝ)) := by ring
    rw [hfactor]
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hrhs_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - g) := pow_nonneg hq_nonneg _
    by_cases hf : rank A = A.card
    · rw [N_forest G σ hAsub hf, Nat.cast_pow, sub_self, mul_zero]
      linarith
    · have hnot : rank A < A.card := lt_of_le_of_ne (rank_le_card A) hf
      by_cases hlow : rank A = g - 1
      · have hcardg : A.card = g :=
          card_eq_g_of_rank_eq_g_sub_one G (by omega) hg hAsub hnot hlow
        rw [hcardg, heven.neg_one_pow, one_mul]
        linarith
      · have hr_ge_sub : g - 1 ≤ rank A := rank_ge_of_not_forest_of_girth G hg hAsub hnot
        have hr_ge : g ≤ rank A := by omega
        have hcle : (comps A).card ≤ Fintype.card V - g := by
          have := comps_card_le A
          unfold rank at hr_ge
          omega
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        have hpow_le : (q : ℝ) ^ (comps A).card ≤ (q : ℝ) ^ (Fintype.card V - g) :=
          pow_le_pow_right₀ hq1 hcle
        have hN_nonneg : (0 : ℝ) ≤ (N G σ A : ℝ) := Nat.cast_nonneg _
        rcases Nat.even_or_odd A.card with hev | hod
        · rw [hev.neg_one_pow, one_mul]; linarith
        · rw [hod.neg_one_pow]; linarith
  have hsum_lower :
      -((2 : ℝ) ^ (edges G).card * (q : ℝ) ^ (Fintype.card V - g)) ≤
        ∑ A ∈ (edges G).powerset.erase AC,
          ((-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card - (-1 : ℝ) ^ A.card * (N G σ A : ℝ)) := by
    have h1 := Finset.sum_le_sum hrest_lower
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_le : ((edges G).powerset.erase AC).card ≤ 2 ^ (edges G).card := by
      calc ((edges G).powerset.erase AC).card
          ≤ (edges G).powerset.card := card_erase_le
        _ = 2 ^ (edges G).card := Finset.card_powerset _
    have hcard_le' : (((edges G).powerset.erase AC).card : ℝ) ≤ (2 : ℝ) ^ (edges G).card := by
      exact_mod_cast hcard_le
    have hpow_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - g) :=
      pow_nonneg (Nat.cast_nonneg q) _
    nlinarith
  linarith

/-- Corollary (Kaul–Mudrock Corollary 6): any graph of even girth `g ≥ 4` containing a `g`-cycle
satisfies `dpMin G q < chromCount G q` for all `q > 2^|E(G)|`. -/
theorem even_girth_dpMin_lt_chromCount {g : ℕ} (heven : Even g) (hg4 : 4 ≤ g)
    (hgn : g ≤ Fintype.card V) (hg : HasNoCycleLt G g)
    {cyc : Fin g → V} (hcyc : IsCycle G g cyc) {q : ℕ} (hq : 2 ^ (edges G).card < q) :
    dpMin G q < chromCount G q := by
  have hpow1 : 1 ≤ 2 ^ (edges G).card := Nat.one_le_two_pow
  have hq2 : 2 ≤ q := by omega
  have hsep := even_girth_strict_separation G heven hg4 hgn hg hcyc hq2
  have hq_gt : (2 : ℝ) ^ (edges G).card < (q : ℝ) := by exact_mod_cast hq
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (Fintype.card V - g) :=
    pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  have hsucc : (q : ℝ) ^ (Fintype.card V - g + 1) = (q : ℝ) * (q : ℝ) ^ (Fintype.card V - g) := by
    rw [pow_succ']
  have hpos : (0 : ℝ) < (chromCount G q : ℝ) - (dpMin G q : ℝ) := by
    rw [hsucc] at hsep
    nlinarith
  have hlt : (dpMin G q : ℝ) < (chromCount G q : ℝ) := by linarith
  exact_mod_cast hlt

end GraphSetup2

/-! ## Section 5: Cone Join Exactness and Unique Extremal Cover Rigidity (Kaul–Mudrock Q12) -/

section ConeJoin

/-- The cone join `G ∨ K₁` on `Option V`, adjoining an apex `none` adjacent to every `some v`. -/
def coneJoin {V : Type*} (G : FinGraph V) : FinGraph (Option V) where
  adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.adj u v
  symm := by
    intro u v h
    cases u <;> cases v <;> first | exact h | exact G.symm h
  loopless := by
    intro u h
    cases u with
    | none => exact h
    | some v => exact G.loopless v h

lemma coneJoin_adj_apex {V : Type*} (G : FinGraph V) (v : V) :
    (coneJoin G).adj none (some v) :=
  trivial

lemma coneJoin_adj_base {V : Type*} (G : FinGraph V) {u v : V} (h : G.adj u v) :
    (coneJoin G).adj (some u) (some v) :=
  h

/-- Apex star gauge fixing: every cover of `coneJoin G` is gauge-equivalent to one whose apex
star edges `(none, some v)` all carry the identity permutation `1`. -/
def apexGauge {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover (coneJoin G) q) :
    Option V → Equiv.Perm (Lab q)
  | none => 1
  | some v => σ.trans (coneJoin_adj_apex G v)

/-- The apex-gauge representative of a cover `σ` of `coneJoin G`. -/
def apexNormalize {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover (coneJoin G) q) :
    Cover (coneJoin G) q :=
  gaugeTransform σ (apexGauge σ)

lemma apexNormalize_gaugeEquiv {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover (coneJoin G) q) :
    GaugeEquiv σ (apexNormalize σ) :=
  ⟨apexGauge σ, rfl⟩

lemma dpCount_apexNormalize {V : Type*} [Fintype V] {G : FinGraph V} {q : ℕ}
    (σ : Cover (coneJoin G) q) :
    dpCount (apexNormalize σ) = dpCount σ :=
  dpCount_gaugeTransform σ (apexGauge σ)

lemma apexNormalize_apex_one {V : Type*} {G : FinGraph V} {q : ℕ}
    (σ : Cover (coneJoin G) q) (v : V) :
    (apexNormalize σ).trans (coneJoin_adj_apex G v) = 1 := by
  simp [apexNormalize, gaugeTransform, apexGauge, ← Equiv.Perm.inv_def]

lemma apexNormalize_eq_canonical_iff {V : Type*} {G : FinGraph V} {q : ℕ}
    (σ : Cover (coneJoin G) q) :
    (∀ {u v : V} (h : G.adj u v), (apexNormalize σ).trans (coneJoin_adj_base G h) = 1) ↔
      GaugeEquiv σ (canonicalCover (coneJoin G) q) := by
  constructor
  · intro hbase
    have heq : apexNormalize σ = canonicalCover (coneJoin G) q := by
      apply cover_ext
      intro x y h
      cases x with
      | none =>
        cases y with
        | none => exact False.elim h
        | some v => exact apexNormalize_apex_one σ v
      | some u =>
        cases y with
        | none =>
          have hrev := (apexNormalize σ).rev (coneJoin_adj_apex G u)
          have h1 := apexNormalize_apex_one σ u
          rw [h1] at hrev
          simpa [canonicalCover, ← Equiv.Perm.inv_def] using hrev
        | some v => exact hbase h
    exact heq ▸ apexNormalize_gaugeEquiv σ
  · rintro ⟨g, hg⟩ u v h
    have hσ : σ = gaugeTransform (canonicalCover (coneJoin G) q) (fun x => (g x).symm) := by
      have h' := congrArg (fun τ => gaugeTransform τ (fun x => (g x).symm)) hg
      rw [gaugeTransform_comp] at h'
      have h1 : (fun x => g x * (g x).symm) = fun _ => 1 := by
        funext x; exact mul_inv_cancel (g x)
      rw [h1, gaugeTransform_one] at h'
      exact h'.symm
    have hapex : ∀ w : V, σ.trans (coneJoin_adj_apex G w) = g w * (g none).symm := by
      intro w
      rw [hσ]
      simp [gaugeTransform, canonicalCover, ← Equiv.Perm.inv_def]
    have hbase_σ : σ.trans (coneJoin_adj_base G h) = g (some v) * (g (some u)).symm := by
      rw [hσ]
      simp [gaugeTransform, canonicalCover, ← Equiv.Perm.inv_def]
    simp only [apexNormalize, gaugeTransform, apexGauge]
    rw [hapex u, hapex v, hbase_σ]
    simp [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]

/-- Twice the number of canonical edges equals the number of ordered adjacent pairs. -/
lemma two_mul_card_edges {W : Type*} [Fintype W] [LinearOrder W] (H : FinGraph W) :
    2 * (edges H).card = (Finset.univ.filter (fun p : W × W => H.adj p.1 p.2)).card := by
  let E1 := edges H
  let E2 := (edges H).image Prod.swap
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp2
    exact lt_asymm (lt_of_mem_edges H hp1) (lt_of_mem_edges H hq)
  have hunion : E1 ∪ E2 = Finset.univ.filter (fun p : W × W => H.adj p.1 p.2) := by
    ext ⟨u, v⟩
    simp only [mem_union, E1, E2, mem_edges_iff, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨⟨a, b⟩, ⟨_, h⟩, heq⟩)
      · exact h
      · cases heq; exact H.symm h
    · intro h
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact False.elim (H.loopless u h)
      · exact Or.inr ⟨(v, u), ⟨hgt, H.symm h⟩, rfl⟩
  have hcard := congrArg Finset.card hunion
  have hE1 : E1.card = (edges H).card := rfl
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective, hE1] at hcard
  omega

/-- The number of edges of `coneJoin G` equals `|V| + |E(G)|` under any linear order on
`Option V`. -/
lemma card_edges_coneJoin {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (Option V)]
    (G : FinGraph V) :
    (edges (coneJoin G)).card = Fintype.card V + (edges G).card := by
  have h1 := two_mul_card_edges (coneJoin G)
  have h2 := two_mul_card_edges G
  let S1 : Finset (Option V × Option V) := Finset.univ.image (fun v : V => (none, some v))
  let S2 : Finset (Option V × Option V) := Finset.univ.image (fun v : V => (some v, none))
  let S3 : Finset (Option V × Option V) :=
    (Finset.univ.filter (fun p : V × V => G.adj p.1 p.2)).image (fun p => (some p.1, some p.2))
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨u, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨v, _, hv⟩ := mem_image.mp hp2
    cases (Prod.mk.inj hv).1
  have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp3
    rcases mem_union.mp hp12 with hp1 | hp2
    · obtain ⟨u, _, hu⟩ := mem_image.mp hp1
      cases (Prod.mk.inj hu).1
    · obtain ⟨u, _, hu⟩ := mem_image.mp hp2
      cases (Prod.mk.inj hu).2
  have hunion : Finset.univ.filter (fun p : Option V × Option V => (coneJoin G).adj p.1 p.2) =
      (S1 ∪ S2) ∪ S3 := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_union, S1, S2, S3, mem_image, mem_univ, true_and]
    cases x with
    | none =>
      cases y with
      | none =>
        simp [coneJoin]
      | some v =>
        simp only [coneJoin, true_iff]
        exact Or.inl (Or.inl ⟨v, rfl⟩)
    | some u =>
      cases y with
      | none =>
        simp only [coneJoin, true_iff]
        exact Or.inl (Or.inr ⟨u, rfl⟩)
      | some v =>
        simp only [coneJoin]
        constructor
        · intro h
          exact Or.inr ⟨(u, v), h, rfl⟩
        · rintro ((⟨w, hw⟩ | ⟨w, hw⟩) | ⟨⟨a, b⟩, h, hab⟩)
          · cases (Prod.mk.inj hw).1
          · cases (Prod.mk.inj hw).2
          · cases (Prod.mk.inj hab).1; cases (Prod.mk.inj hab).2; exact h
  have hcard1 : S1.card = Fintype.card V := by
    rw [card_image_of_injective _ (fun u v h => Option.some.inj (Prod.mk.inj h).2), card_univ]
  have hcard2 : S2.card = Fintype.card V := by
    rw [card_image_of_injective _ (fun u v h => Option.some.inj (Prod.mk.inj h).1), card_univ]
  have hcard3 : S3.card = (Finset.univ.filter (fun p : V × V => G.adj p.1 p.2)).card := by
    apply card_image_of_injective
    intro p₁ p₂ h
    exact Prod.ext (Option.some.inj (Prod.mk.inj h).1) (Option.some.inj (Prod.mk.inj h).2)
  rw [hunion, card_union_of_disjoint hdisj12_3, card_union_of_disjoint hdisj12,
    hcard1, hcard2, hcard3] at h1
  omega

/-- **Core Cone-Join Rigidity Inequality**:
For any finite simple graph `G`, any `q ≥ 2^(|V| + |E(G)|)`, and any full `q`-cover `σ` of
`coneJoin G`, we have `chromCount (coneJoin G) q ≤ dpCount σ`, with strict inequality whenever
`σ` is not gauge-equivalent to `canonicalCover (coneJoin G) q`. -/
theorem coneJoin_dpCount_rigidity {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    {q : ℕ} (hq : 2 ^ (Fintype.card V + (edges G).card) ≤ q) (σ : Cover (coneJoin G) q) :
    chromCount (coneJoin G) q ≤ dpCount σ ∧
    (¬ GaugeEquiv σ (canonicalCover (coneJoin G) q) → chromCount (coneJoin G) q < dpCount σ) := by
  let _ : Fintype (WithBot V) := inferInstanceAs (Fintype (Option V))
  let G' : FinGraph (WithBot V) := coneJoin G
  let σ' : Cover G' q := apexNormalize σ
  have hapex_adj : ∀ v : V, G'.adj (⊥ : WithBot V) (v : WithBot V) := fun _ => trivial
  have hbase_adj : ∀ {u v : V}, G.adj u v → G'.adj (u : WithBot V) (v : WithBot V) := fun h => h
  have hapex_one : ∀ v : V, σ'.trans (hapex_adj v) = 1 := fun v => apexNormalize_apex_one σ v
  have hdp_eq : dpCount σ = dpCount σ' := (dpCount_apexNormalize σ).symm
  have hchrom_eq : chromCount (coneJoin G) q = chromCount G' q := rfl
  rw [hdp_eq, hchrom_eq]
  have hE_eq : (edges G').card = Fintype.card V + (edges G).card :=
    @card_edges_coneJoin V _ _ WithBot.linearOrder G
  let D : ℕ :=
    ∑ e ∈ (edges G).attach,
      moved (σ'.trans (hbase_adj (adj_of_mem_edges G e.property)))
  have hD_zero_iff : D = 0 ↔ GaugeEquiv σ (canonicalCover (coneJoin G) q) := by
    rw [← apexNormalize_eq_canonical_iff σ]
    constructor
    · intro hD0 u v hadj
      have h0 : ∀ e ∈ (edges G).attach,
          moved (σ'.trans (coneJoin_adj_base G (adj_of_mem_edges G e.property))) = 0 :=
        Finset.sum_eq_zero_iff.mp hD0
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have hmem : (u, v) ∈ edges G := (mem_edges_iff G).mpr ⟨huv, hadj⟩
        have hm0 := h0 ⟨(u, v), hmem⟩ (mem_attach _ _)
        exact (moved_eq_zero_iff _).mp hm0
      · exact False.elim (G.loopless u hadj)
      · have hmem : (v, u) ∈ edges G := (mem_edges_iff G).mpr ⟨hvu, G.symm hadj⟩
        have hm0 := h0 ⟨(v, u), hmem⟩ (mem_attach _ _)
        have hvu1 : σ'.trans (coneJoin_adj_base G (G.symm hadj)) = 1 :=
          (moved_eq_zero_iff _).mp hm0
        have hrev := σ'.rev (coneJoin_adj_base G (G.symm hadj))
        rw [hvu1] at hrev
        simpa [← Equiv.Perm.inv_def] using hrev
    · intro hall
      apply Finset.sum_eq_zero
      intro e _
      have h1 : σ'.trans (hbase_adj (adj_of_mem_edges G e.property)) = 1 :=
        hall (adj_of_mem_edges G e.property)
      rw [h1, moved_one]
  by_cases hflat : GaugeEquiv σ (canonicalCover (coneJoin G) q)
  · have hcc : dpCount σ' = chromCount G' q := by
      rw [← hdp_eq, ← hchrom_eq]
      exact dpCount_eq_of_gaugeEquiv hflat
    exact ⟨le_of_eq hcc.symm, fun hnot => False.elim (hnot hflat)⟩
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (fun h0 => hflat (hD_zero_iff.mp h0))
  have hcardV_ge2 : 2 ≤ Fintype.card V := by
    by_contra hlt2
    have hE0 : edges G = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hne : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges G he)
      have h2 : ({e.1, e.2} : Finset V).card ≤ Fintype.card V := card_le_univ _
      rw [card_pair hne] at h2
      omega
    have hD0 : D = 0 := by simp [D, hE0]
    omega
  have hNV_eq : Fintype.card (WithBot V) = Fintype.card V + 1 := Fintype.card_option
  have hsum_all_moved :
      ∑ e ∈ (edges G').attach,
        moved (σ'.trans (adj_of_mem_edges G' e.property)) = D := by
    let w : WithBot V × WithBot V → ℕ := fun e =>
      if h : G'.adj e.1 e.2 then moved (σ'.trans h) else 0
    have hlhs :
        ∑ e ∈ (edges G').attach,
          moved (σ'.trans (adj_of_mem_edges G' e.property)) =
          ∑ e ∈ edges G', w e := by
      rw [← Finset.sum_attach (edges G') w]
      apply Finset.sum_congr rfl
      intro e _
      simp [w, adj_of_mem_edges G' e.property]
    have hrhs : D = ∑ e ∈ edges G, w ((e.1 : WithBot V), (e.2 : WithBot V)) := by
      unfold D
      rw [← Finset.sum_attach (edges G) (fun e => w ((e.1 : WithBot V), (e.2 : WithBot V)))]
      apply Finset.sum_congr rfl
      intro e _
      simp [w, hbase_adj (adj_of_mem_edges G e.property)]
    rw [hlhs, hrhs]
    let baseImg : Finset (WithBot V × WithBot V) :=
      (edges G).image (fun e => ((e.1 : WithBot V), (e.2 : WithBot V)))
    have hsub : baseImg ⊆ edges G' := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := mem_image.mp hp
      exact (mem_edges_iff G').mpr
        ⟨WithBot.coe_lt_coe.mpr (lt_of_mem_edges G he),
          hbase_adj (adj_of_mem_edges G he)⟩
    have hzero : ∀ p ∈ edges G', p ∉ baseImg → w p = 0 := by
      intro p hp hnot
      rcases p with ⟨x, y⟩
      obtain ⟨hlt, hadj⟩ := (mem_edges_iff G').mp hp
      cases x with
      | bot =>
        cases y with
        | bot => exact False.elim hadj
        | coe v =>
          simp only [w, hadj, ↓reduceDIte]
          rw [hapex_one v, moved_one]
      | coe u =>
        cases y with
        | bot => exact False.elim (lt_asymm hlt (WithBot.bot_lt_coe u))
        | coe v =>
          exfalso
          apply hnot
          refine mem_image.mpr
            ⟨(u, v), (mem_edges_iff G).mpr ⟨WithBot.coe_lt_coe.mp hlt, hadj⟩, rfl⟩
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image]
    intro e₁ _ e₂ _ he
    exact Prod.ext (WithBot.coe_injective (Prod.mk.inj he).1)
      (WithBot.coe_injective (Prod.mk.inj he).2)
  let triOf : V × V → Finset (WithBot V × WithBot V) := fun e =>
    {((⊥ : WithBot V), (e.1 : WithBot V)), ((e.1 : WithBot V), (e.2 : WithBot V)),
      ((⊥ : WithBot V), (e.2 : WithBot V))}
  have htri_inj : ∀ e₁ ∈ edges G, ∀ e₂ ∈ edges G, triOf e₁ = triOf e₂ → e₁ = e₂ := by
    intro e₁ _ e₂ _ heq
    have hmem : ((e₁.1 : WithBot V), (e₁.2 : WithBot V)) ∈ triOf e₂ := by
      rw [← heq]; simp [triOf]
    simp only [triOf, mem_insert, mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases h1
    · exact Prod.ext (WithBot.coe_injective h1) (WithBot.coe_injective h2)
    · cases h1
  suffices hstrict : (chromCount G' q : ℝ) < (dpCount σ' : ℝ) by
    have hlt : chromCount G' q < dpCount σ' := by exact_mod_cast hstrict
    exact ⟨le_of_lt hlt, fun _ => hlt⟩
  suffices hpos : (0 : ℝ) < (dpCount σ' : ℝ) - (chromCount G' q : ℝ) by linarith
  rw [dpCount_eq_sum_powerset, chromCount_eq_sum_powerset, ← Finset.sum_sub_distrib]
  let low : Finset (Finset (WithBot V × WithBot V)) :=
    (edges G').powerset.filter (fun A => rank A ≤ 2)
  let high : Finset (Finset (WithBot V × WithBot V)) :=
    (edges G').powerset.filter (fun A => ¬ rank A ≤ 2)
  have hsplit :
      ∑ A ∈ (edges G').powerset,
          ((-1 : ℝ) ^ A.card * (N G' σ' A : ℝ) -
            (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card) =
        (∑ A ∈ low,
          ((-1 : ℝ) ^ A.card * (N G' σ' A : ℝ) -
            (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card)) +
        (∑ A ∈ high,
          ((-1 : ℝ) ^ A.card * (N G' σ' A : ℝ) -
            (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card)) :=
    (Finset.sum_filter_add_sum_filter_not (edges G').powerset (fun A => rank A ≤ 2) _).symm
  rw [hsplit]
  have hlow_nonneg : ∀ A ∈ low,
      (0 : ℝ) ≤ (-1 : ℝ) ^ A.card * (N G' σ' A : ℝ) -
        (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card := by
    intro A hA
    obtain ⟨hApow, hArank⟩ := mem_filter.mp hA
    have hAsub : A ⊆ edges G' := mem_powerset.mp hApow
    have hfactor :
        (-1 : ℝ) ^ A.card * (N G' σ' A : ℝ) -
          (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card =
        -((-1 : ℝ) ^ A.card) * ((q : ℝ) ^ (comps A).card - (N G' σ' A : ℝ)) := by ring
    rw [hfactor]
    by_cases hf : rank A = A.card
    · rw [N_forest G' σ' hAsub hf, Nat.cast_pow, sub_self, mul_zero]
    · have hnot : rank A < A.card := lt_of_le_of_ne (rank_le_card A) hf
      have hr2 : 2 ≤ rank A := rank_ge_of_not_forest_of_girth G'
        (hasNoCycleLt_three G') hAsub hnot
      have hcard3 : A.card = 3 := card_eq_g_of_rank_eq_g_sub_one G' le_rfl
        (hasNoCycleLt_three G') hAsub hnot (by omega)
      have hle : (N G' σ' A : ℝ) ≤ (q : ℝ) ^ (comps A).card := by
        have := N_le_pow_comps G' σ' hAsub
        exact_mod_cast this
      rw [hcard3]
      norm_num
      linarith
  let triSet : Finset (Finset (WithBot V × WithBot V)) := (edges G).image triOf
  have htri_sub_low : triSet ⊆ low := by
    intro T hT
    obtain ⟨e, he, rfl⟩ := mem_image.mp hT
    have htri := N_triangle G' σ' (WithBot.bot_lt_coe e.1)
      (WithBot.coe_lt_coe.mpr (lt_of_mem_edges G he))
      (hapex_adj e.1) (hbase_adj (adj_of_mem_edges G he)) (hapex_adj e.2)
    exact mem_filter.mpr ⟨mem_powerset.mpr htri.1, by rw [htri.2.2.2.1]⟩
  have hlow_ge : (D : ℝ) * (q : ℝ) ^ (Fintype.card (WithBot V) - 3) ≤
      ∑ A ∈ low,
        ((-1 : ℝ) ^ A.card * (N G' σ' A : ℝ) -
          (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg htri_sub_low (fun A hA _ => hlow_nonneg A hA)
    have htri_sum :
        ∑ A ∈ triSet,
          ((-1 : ℝ) ^ A.card * (N G' σ' A : ℝ) -
            (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card) =
          (D : ℝ) * (q : ℝ) ^ (Fintype.card (WithBot V) - 3) := by
      rw [Finset.sum_image htri_inj]
      unfold D
      rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_attach (edges G)]
      apply Finset.sum_congr rfl
      intro e _
      have he := e.property
      have htri := N_triangle G' σ' (WithBot.bot_lt_coe e.val.1)
        (WithBot.coe_lt_coe.mpr (lt_of_mem_edges G he))
        (hapex_adj e.val.1) (hbase_adj (adj_of_mem_edges G he)) (hapex_adj e.val.2)
      dsimp only [triOf]
      rw [htri.2.1, htri.2.2.1, htri.2.2.2.2]
      have hhol : (σ'.trans (hapex_adj e.val.2)).symm *
          (σ'.trans (hbase_adj (adj_of_mem_edges G he)) * σ'.trans (hapex_adj e.val.1)) =
          σ'.trans (hbase_adj (adj_of_mem_edges G he)) := by
        rw [hapex_one e.val.1, hapex_one e.val.2]
        simp [← Equiv.Perm.inv_def]
      rw [hhol]
      have hm_le : moved (σ'.trans (hbase_adj (adj_of_mem_edges G he))) ≤ q :=
        moved_le _
      have hpow_succ : (q : ℝ) ^ (Fintype.card (WithBot V) - 2) =
          (q : ℝ) * (q : ℝ) ^ (Fintype.card (WithBot V) - 3) := by
        have h3 : 3 ≤ Fintype.card (WithBot V) := by omega
        conv_lhs =>
          rw [show Fintype.card (WithBot V) - 2 = (Fintype.card (WithBot V) - 3) + 1 by omega]
        rw [pow_succ']
      rw [Nat.cast_mul, Nat.cast_sub hm_le, Nat.cast_pow, hpow_succ]
      ring
    linarith
  by_cases hhigh_empty : high = ∅
  · rw [hhigh_empty, Finset.sum_empty, add_zero]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have h2pow : 1 ≤ 2 ^ (Fintype.card V + (edges G).card) := Nat.one_le_two_pow
      exact_mod_cast (by omega : 0 < q)
    have hD_pos' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (Fintype.card (WithBot V) - 3) := pow_pos hq_pos _
    nlinarith
  · obtain ⟨A0, hA0⟩ := Finset.ne_empty_iff_nonempty.mp hhigh_empty
    have hA0_rank : 3 ≤ rank A0 := by
      have := (mem_filter.mp hA0).2; omega
    have hcomps_pos : ∀ A : Finset (WithBot V × WithBot V), 1 ≤ (comps A).card := fun A =>
      Finset.card_pos.mpr ⟨compOf A ⊥, mem_image_of_mem _ (mem_univ (⊥ : WithBot V))⟩
    have hNV_ge4 : 4 ≤ Fintype.card (WithBot V) := by
      have h1 := hcomps_pos A0
      unfold rank at hA0_rank
      omega
    have hq_ge1 : 1 ≤ q := le_trans Nat.one_le_two_pow hq
    have hq_ge1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
    have hhigh_term : ∀ A ∈ high,
        -((D : ℝ) * (q : ℝ) ^ (Fintype.card (WithBot V) - 4)) ≤
          (-1 : ℝ) ^ A.card * (N G' σ' A : ℝ) -
            (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card := by
      intro A hA
      obtain ⟨hApow, hArank⟩ := mem_filter.mp hA
      have hAsub : A ⊆ edges G' := mem_powerset.mp hApow
      have hrank3 : 3 ≤ rank A := by omega
      have hc1 : 1 ≤ (comps A).card := hcomps_pos A
      have hcle : (comps A).card - 1 ≤ Fintype.card (WithBot V) - 4 := by
        have := comps_card_le A
        unfold rank at hrank3
        omega
      have hineq1 := pow_comps_sub_N_le_sum_edge_moved G' σ' hAsub
      have hsum_A_le :
          ∑ e ∈ A.attach, moved (σ'.trans (adj_of_mem_edges G' (hAsub e.property))) ≤ D := by
        rw [← hsum_all_moved]
        let w : WithBot V × WithBot V → ℕ := fun e =>
          if h : G'.adj e.1 e.2 then moved (σ'.trans h) else 0
        have h1 :
            ∑ e ∈ A.attach, moved (σ'.trans (adj_of_mem_edges G' (hAsub e.property))) =
              ∑ e ∈ A, w e := by
          rw [← Finset.sum_attach A w]
          apply Finset.sum_congr rfl; intro e _
          simp [w, adj_of_mem_edges G' (hAsub e.property)]
        have h2 :
            ∑ e ∈ (edges G').attach,
              moved (σ'.trans (adj_of_mem_edges G' e.property)) =
              ∑ e ∈ edges G', w e := by
          rw [← Finset.sum_attach (edges G') w]
          apply Finset.sum_congr rfl; intro e _
          simp [w, adj_of_mem_edges G' e.property]
        rw [h1, h2]
        exact Finset.sum_le_sum_of_subset hAsub
      have hdiff_nat : q ^ (comps A).card - N G' σ' A ≤ q ^ ((comps A).card - 1) * D :=
        hineq1.trans (Nat.mul_le_mul_left _ hsum_A_le)
      have hN_le : N G' σ' A ≤ q ^ (comps A).card := N_le_pow_comps G' σ' hAsub
      have hdiff_real :
          (q : ℝ) ^ (comps A).card - (N G' σ' A : ℝ) ≤
            (D : ℝ) * (q : ℝ) ^ (Fintype.card (WithBot V) - 4) := by
        have hcast : ((q ^ (comps A).card - N G' σ' A : ℕ) : ℝ) ≤
            ((q ^ ((comps A).card - 1) * D : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
        rw [Nat.cast_sub hN_le, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow] at hcast
        have hpow_le : (q : ℝ) ^ ((comps A).card - 1) ≤ (q : ℝ) ^ (Fintype.card (WithBot V) - 4) :=
          pow_le_pow_right₀ hq_ge1' hcle
        have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
        nlinarith
      have hdiff_nn : (0 : ℝ) ≤ (q : ℝ) ^ (comps A).card - (N G' σ' A : ℝ) := by
        have hN_le' : (N G' σ' A : ℝ) ≤ ((q ^ (comps A).card : ℕ) : ℝ) := by
          exact_mod_cast hN_le
        rw [Nat.cast_pow] at hN_le'; linarith
      have hfactor :
          (-1 : ℝ) ^ A.card * (N G' σ' A : ℝ) -
            (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card =
          -((-1 : ℝ) ^ A.card) * ((q : ℝ) ^ (comps A).card - (N G' σ' A : ℝ)) := by ring
      rw [hfactor]
      rcases Nat.even_or_odd A.card with hev | hod
      · rw [hev.neg_one_pow]; linarith
      · rw [hod.neg_one_pow]; linarith
    have hhigh_card : high.card + 1 ≤ 2 ^ (Fintype.card V + (edges G).card) := by
      have hemp_in : (∅ : Finset (WithBot V × WithBot V)) ∈ (edges G').powerset :=
        mem_powerset.mpr (empty_subset _)
      have hemp_not : (∅ : Finset (WithBot V × WithBot V)) ∉ high := by
        intro hm
        have hnot := (mem_filter.mp hm).2
        rw [rank_empty] at hnot
        exact hnot (by omega)
      have hsub : insert ∅ high ⊆ (edges G').powerset :=
        insert_subset_iff.mpr ⟨hemp_in, filter_subset _ _⟩
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hemp_not, Finset.card_powerset, hE_eq] at hle
      exact hle
    have hhigh_sum :
        -(high.card : ℝ) * ((D : ℝ) * (q : ℝ) ^ (Fintype.card (WithBot V) - 4)) ≤
          ∑ A ∈ high,
            ((-1 : ℝ) ^ A.card * (N G' σ' A : ℝ) -
              (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card) := by
      have h1 := Finset.sum_le_sum hhigh_term
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      linarith
    have hpow_succ : (q : ℝ) ^ (Fintype.card (WithBot V) - 3) =
        (q : ℝ) * (q : ℝ) ^ (Fintype.card (WithBot V) - 4) := by
      conv_lhs =>
        rw [show Fintype.card (WithBot V) - 3 = (Fintype.card (WithBot V) - 4) + 1 by omega]
      rw [pow_succ']
    have hhigh_lt_q : (high.card : ℝ) < (q : ℝ) := by
      have hlt : high.card < q := by omega
      exact_mod_cast hlt
    have hD_pos' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (Fintype.card (WithBot V) - 4) :=
      pow_pos (by linarith) _
    have hDp : (0 : ℝ) < (D : ℝ) * (q : ℝ) ^ (Fintype.card (WithBot V) - 4) :=
      mul_pos hD_pos' hpow_pos
    have hgap : (0 : ℝ) <
        ((q : ℝ) - (high.card : ℝ)) * ((D : ℝ) * (q : ℝ) ^ (Fintype.card (WithBot V) - 4)) :=
      mul_pos (by linarith) hDp
    rw [hpow_succ] at hlow_ge
    linarith

/-- **Kaul–Mudrock v1 Question 11 / v2 Question 12 (Strengthened to `p = 1`)**:
For every finite simple graph `G` and every `q ≥ 2^(|V| + |E(G)|)`,
`dpMin (coneJoin G) q = chromCount (coneJoin G) q`. -/
theorem kaul_mudrock_q12_cone_join_exact {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    {q : ℕ} (hq : 2 ^ (Fintype.card V + (edges G).card) ≤ q) :
    dpMin (coneJoin G) q = chromCount (coneJoin G) q := by
  apply le_antisymm (dpMin_le_chromCount (coneJoin G) q)
  obtain ⟨σ, hσ⟩ := exists_minimizer (coneJoin G) q
  rw [← hσ]
  exact (coneJoin_dpCount_rigidity G hq σ).1

/-- **Unique Extremal Cover Rigidity for Cone Joins (`G ∨ K₁`)**:
For every finite simple graph `G` and every `q ≥ 2^(|V| + |E(G)|)`, every full `q`-cover `σ`
of `coneJoin G` that is not gauge-equivalent to `canonicalCover (coneJoin G) q` satisfies
`chromCount (coneJoin G) q < dpCount σ`. -/
theorem kaul_mudrock_q12_unique_extremal {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    {q : ℕ} (hq : 2 ^ (Fintype.card V + (edges G).card) ≤ q)
    (σ : Cover (coneJoin G) q) (hnot : ¬ GaugeEquiv σ (canonicalCover (coneJoin G) q)) :
    chromCount (coneJoin G) q < dpCount σ :=
  (coneJoin_dpCount_rigidity G hq σ).2 hnot

/-- Threshold corollary stated directly in terms of `|E(coneJoin G)|` for any linear order on
`Option V`: whenever `q > 2^|E(G ∨ K₁)| * |E(G ∨ K₁)|`, both exactness and unique extremal
cover rigidity hold. -/
theorem kaul_mudrock_q12_cone_join_gt_bound {V : Type*} [Fintype V] [LinearOrder V]
    [LinearOrder (Option V)] (G : FinGraph V) {q : ℕ}
    (hq : 2 ^ (edges (coneJoin G)).card * (edges (coneJoin G)).card < q) :
    dpMin (coneJoin G) q = chromCount (coneJoin G) q ∧
    ∀ σ : Cover (coneJoin G) q,
      ¬ GaugeEquiv σ (canonicalCover (coneJoin G) q) → chromCount (coneJoin G) q < dpCount σ := by
  have hE := card_edges_coneJoin G
  have hq' : 2 ^ (Fintype.card V + (edges G).card) ≤ q := by
    rw [← hE]
    by_cases h0 : (edges (coneJoin G)).card = 0
    · rw [h0] at hq ⊢; simp at hq ⊢; omega
    · have h1 : 1 ≤ (edges (coneJoin G)).card := by omega
      have hmul : 2 ^ (edges (coneJoin G)).card ≤
          2 ^ (edges (coneJoin G)).card * (edges (coneJoin G)).card :=
        Nat.le_mul_of_pos_right _ h1
      omega
  exact ⟨kaul_mudrock_q12_cone_join_exact G hq', fun σ hnot =>
    kaul_mudrock_q12_unique_extremal G hq' σ hnot⟩

end ConeJoin

end
end ClassicalCore

/-! ## Section 6: Generalized Theta Graphs and Disproof of Kaul–Mudrock v2 Q15 -/

section ThetaComputable

/-- Computable simultaneous recurrence `(D(l, q), O(l, q))` for the number of proper canonical
`q`-colorings of the internal vertices of a path of length `l` with equal (`D`) or distinct (`O`)
endpoint colors. -/
def pathDO : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | l + 1, q =>
    let p := pathDO l q
    ((q - 1) * p.2, p.1 + (q - 2) * p.2)

def pathD (l q : ℕ) : ℕ := (pathDO l q).1
def pathO (l q : ℕ) : ℕ := (pathDO l q).2

def pathW (l q : ℕ) (same : Bool) : ℕ :=
  if same then pathD l q else pathO l q

lemma pathD_zero (q : ℕ) : pathD 0 q = 1 := rfl
lemma pathO_zero (q : ℕ) : pathO 0 q = 0 := rfl
lemma pathD_succ (l q : ℕ) : pathD (l + 1) q = (q - 1) * pathO l q := rfl
lemma pathO_succ (l q : ℕ) : pathO (l + 1) q = pathD l q + (q - 2) * pathO l q := rfl

lemma pathD_one (q : ℕ) : pathD 1 q = 0 := by simp [pathD, pathDO]
lemma pathO_one (q : ℕ) : pathO 1 q = 1 := by simp [pathO, pathDO]

/-- Exact signed difference: `D(l, q) - O(l, q) = (-1)^l` for every `q ≥ 2`. -/
lemma pathD_sub_pathO_int (l q : ℕ) (hq : 2 ≤ q) :
    (pathD l q : ℤ) - (pathO l q : ℤ) = (-1 : ℤ) ^ l := by
  induction l with
  | zero => simp [pathD_zero, pathO_zero]
  | succ n ih =>
    rw [pathD_succ, pathO_succ]
    have hq1 : 1 ≤ q := by omega
    push_cast [Nat.cast_sub hq1, Nat.cast_sub hq]
    rw [pow_succ]
    linarith

/-- Exact closed form for `D(l, q)` and `O(l, q)` (`q ≥ 2`):
`q * D(l, q) = (q - 1)^l + (-1)^l * (q - 1)` and `q * O(l, q) = (q - 1)^l - (-1)^l`. -/
theorem pathDO_closed_int (l q : ℕ) (hq : 2 ≤ q) :
    (q : ℤ) * (pathD l q : ℤ) = ((q : ℤ) - 1) ^ l + (-1 : ℤ) ^ l * ((q : ℤ) - 1) ∧
    (q : ℤ) * (pathO l q : ℤ) = ((q : ℤ) - 1) ^ l - (-1 : ℤ) ^ l := by
  induction l with
  | zero =>
    simp [pathD_zero, pathO_zero]
  | succ n ih =>
    obtain ⟨ihD, ihO⟩ := ih
    rw [pathD_succ, pathO_succ]
    have hq1 : 1 ≤ q := by omega
    push_cast [Nat.cast_sub hq1, Nat.cast_sub hq]
    constructor
    · calc (q : ℤ) * (((q : ℤ) - 1) * (pathO n q : ℤ))
          = ((q : ℤ) - 1) * ((q : ℤ) * (pathO n q : ℤ)) := by ring
        _ = ((q : ℤ) - 1) * (((q : ℤ) - 1) ^ n - (-1 : ℤ) ^ n) := by rw [ihO]
        _ = ((q : ℤ) - 1) ^ (n + 1) + (-1 : ℤ) ^ (n + 1) * ((q : ℤ) - 1) := by
            rw [pow_succ, pow_succ]; ring
    · calc (q : ℤ) * ((pathD n q : ℤ) + ((q : ℤ) - 2) * (pathO n q : ℤ))
          = (q : ℤ) * (pathD n q : ℤ) + ((q : ℤ) - 2) * ((q : ℤ) * (pathO n q : ℤ)) := by ring
        _ = (((q : ℤ) - 1) ^ n + (-1 : ℤ) ^ n * ((q : ℤ) - 1)) +
              ((q : ℤ) - 2) * (((q : ℤ) - 1) ^ n - (-1 : ℤ) ^ n) := by rw [ihD, ihO]
        _ = ((q : ℤ) - 1) ^ (n + 1) - (-1 : ℤ) ^ (n + 1) := by
            rw [pow_succ, pow_succ]; ring

/-- Single-color contribution `thetaF` for a 4-path theta graph `Θ(l₁, l₂, l₃, l₄)`. -/
def thetaF (l₁ l₂ l₃ l₄ q : ℕ) (y₁ y₂ y₃ y₄ : Fin q) : ℕ :=
  ∑ b : Fin q,
    pathW l₁ q (y₁ == b) * pathW l₂ q (y₂ == b) *
    pathW l₃ q (y₃ == b) * pathW l₄ q (y₄ == b)

/-- `thetaF` is invariant under simultaneous color permutation `τ ∈ S_q`. -/
lemma thetaF_perm_invariant (l₁ l₂ l₃ l₄ q : ℕ) (τ : Equiv.Perm (Fin q))
    (y₁ y₂ y₃ y₄ : Fin q) :
    thetaF l₁ l₂ l₃ l₄ q (τ y₁) (τ y₂) (τ y₃) (τ y₄) =
      thetaF l₁ l₂ l₃ l₄ q y₁ y₂ y₃ y₄ := by
  unfold thetaF
  rw [← Equiv.sum_comp τ]
  apply Finset.sum_congr rfl
  intro b _
  have hbeq : ∀ a : Fin q, (τ a == τ b) = (a == b) := by
    intro a
    by_cases h : a = b
    · subst h; simp
    · have h' : τ a ≠ τ b := fun heq => h (τ.injective heq)
      simp [h, h']
  rw [hbeq y₁, hbeq y₂, hbeq y₃, hbeq y₄]

/-- Exact finite verification of `thetaF 2 3 3 4` at `q = 2, 3, 4` (pure kernel `decide`,
checked directly in the Lean kernel). -/
lemma thetaF_2334_2_canonical : thetaF 2 3 3 4 2 0 0 0 0 = 0 := by decide
lemma thetaF_2334_3_canonical : thetaF 2 3 3 4 3 0 0 0 0 = 138 := by decide
lemma thetaF_2334_3_ge_138 : ∀ y₂ y₃ y₄ : Fin 3, 138 ≤ thetaF 2 3 3 4 3 0 y₂ y₃ y₄ := by
  decide
lemma thetaF_2334_4_canonical : thetaF 2 3 3 4 4 0 0 0 0 = 8148 := by decide
lemma thetaF_2334_4_shift : thetaF 2 3 3 4 4 0 0 0 1 = 8138 := by decide

/-- Exact algebraic separation for `Θ(2, 3, 3, 4)`: for EVERY `q ≥ 4`, the single-path shift
`(0, 0, 0, 1)` strictly beats the canonical tuple `(0, 0, 0, 0)`. -/
theorem thetaF_2334_shift_lt {q : ℕ} (hq : 4 ≤ q) :
    thetaF 2 3 3 4 q ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ <
      thetaF 2 3 3 4 q ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  let z0 : Fin q := ⟨0, by omega⟩
  let z1 : Fin q := ⟨1, by omega⟩
  change thetaF 2 3 3 4 q z0 z0 z0 z1 < thetaF 2 3 3 4 q z0 z0 z0 z0
  have h01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  have hmem0 : z0 ∈ (Finset.univ : Finset (Fin q)) := mem_univ z0
  have hmem1 : z1 ∈ (Finset.univ : Finset (Fin q)).erase z0 :=
    mem_erase.mpr ⟨h01.symm, mem_univ z1⟩
  let rest : Finset (Fin q) := ((Finset.univ : Finset (Fin q)).erase z0).erase z1
  have hsplit : ∀ f : Fin q → ℕ, ∑ b : Fin q, f b = f z0 + f z1 + ∑ b ∈ rest, f b := by
    intro f
    rw [← Finset.add_sum_erase _ f hmem0, ← Finset.add_sum_erase _ f hmem1, add_assoc]
  unfold thetaF
  rw [hsplit, hsplit]
  have hrest_eq :
      ∑ b ∈ rest,
        pathW 2 q (z0 == b) * pathW 3 q (z0 == b) * pathW 3 q (z0 == b) * pathW 4 q (z1 == b) =
      ∑ b ∈ rest,
        pathW 2 q (z0 == b) * pathW 3 q (z0 == b) * pathW 3 q (z0 == b) * pathW 4 q (z0 == b) := by
    apply Finset.sum_congr rfl
    intro b hb
    have hb1 : b ≠ z1 := (mem_erase.mp hb).1
    have hb0 : b ≠ z0 := (mem_erase.mp (mem_erase.mp hb).2).1
    have h0b : (z0 == b) = false := beq_false_of_ne hb0.symm
    have h1b : (z1 == b) = false := beq_false_of_ne hb1.symm
    rw [h0b, h1b]
  rw [hrest_eq]
  have h00 : (z0 == z0) = true := beq_self_eq_true z0
  have h11 : (z1 == z1) = true := beq_self_eq_true z1
  have h01b : (z0 == z1) = false := beq_false_of_ne h01
  have h10b : (z1 == z0) = false := beq_false_of_ne h01.symm
  simp only [h00, h11, h01b, h10b, pathW, ↓reduceIte, Bool.false_eq_true]
  suffices hlt :
      pathD 2 q * pathD 3 q * pathD 3 q * pathO 4 q +
          pathO 2 q * pathO 3 q * pathO 3 q * pathD 4 q <
        pathD 2 q * pathD 3 q * pathD 3 q * pathD 4 q +
          pathO 2 q * pathO 3 q * pathO 3 q * pathO 4 q by
    omega
  zify
  have hq2 : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hD4_sub : (pathD 4 q : ℤ) - (pathO 4 q : ℤ) = 1 := by
    have := pathD_sub_pathO_int 4 q hq2
    norm_num at this
    exact this
  have hD2 : (pathD 2 q : ℤ) = (q : ℤ) - 1 := by
    simp [pathD, pathDO, Nat.cast_sub hq1]
  have hO2 : (pathO 2 q : ℤ) = (q : ℤ) - 2 := by
    simp [pathO, pathDO, Nat.cast_sub hq2]
  have hD3 : (pathD 3 q : ℤ) = ((q : ℤ) - 1) * ((q : ℤ) - 2) := by
    simp [pathD, pathDO, Nat.cast_sub hq1, Nat.cast_sub hq2]
  have hO3 : (pathO 3 q : ℤ) = ((q : ℤ) - 1) + ((q : ℤ) - 2) * ((q : ℤ) - 2) := by
    simp [pathO, pathDO, Nat.cast_sub hq1, Nat.cast_sub hq2]
  have hdiff :
      ((pathD 2 q : ℤ) * (pathD 3 q : ℤ) * (pathD 3 q : ℤ) * (pathD 4 q : ℤ) +
        (pathO 2 q : ℤ) * (pathO 3 q : ℤ) * (pathO 3 q : ℤ) * (pathO 4 q : ℤ)) -
      ((pathD 2 q : ℤ) * (pathD 3 q : ℤ) * (pathD 3 q : ℤ) * (pathO 4 q : ℤ) +
        (pathO 2 q : ℤ) * (pathO 3 q : ℤ) * (pathO 3 q : ℤ) * (pathD 4 q : ℤ)) =
      ((pathD 2 q : ℤ) * (pathD 3 q : ℤ) ^ 2 - (pathO 2 q : ℤ) * (pathO 3 q : ℤ) ^ 2) *
        ((pathD 4 q : ℤ) - (pathO 4 q : ℤ)) := by ring
  let r : ℤ := (q : ℤ) - 4
  have hr : 0 ≤ r := by omega
  have hq_eq : (q : ℤ) = r + 4 := by omega
  have hpoly :
      (pathD 2 q : ℤ) * (pathD 3 q : ℤ) ^ 2 - (pathO 2 q : ℤ) * (pathO 3 q : ℤ) ^ 2 =
        r ^ 4 + 8 * r ^ 3 + 23 * r ^ 2 + 27 * r + 10 := by
    rw [hD2, hO2, hD3, hO3, hq_eq]
    ring
  rw [hD4_sub, mul_one, hpoly] at hdiff
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr 3
  have hr4 : 0 ≤ r ^ 4 := pow_nonneg hr 4
  linarith

/-- Length lookup for the 4 paths of `Theta4 l₁ l₂ l₃ l₄`. -/
def thetaLen (l₁ l₂ l₃ l₄ : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => l₁
  | ⟨1, _⟩ => l₂
  | ⟨2, _⟩ => l₃
  | ⟨3, _⟩ => l₄

/-- Vertex type of the generalized 4-path theta graph `Θ(l₁, l₂, l₃, l₄)`:
two poles `u, v` joined by 4 internally disjoint paths of lengths `l₁, l₂, l₃, l₄ ≥ 2`. -/
inductive Theta4V (l₁ l₂ l₃ l₄ : ℕ) where
  | u : Theta4V l₁ l₂ l₃ l₄
  | v : Theta4V l₁ l₂ l₃ l₄
  | mid (i : Fin 4) (k : Fin (thetaLen l₁ l₂ l₃ l₄ i - 1)) : Theta4V l₁ l₂ l₃ l₄
  deriving DecidableEq

/-- Equivalence between `Theta4V` and `Bool ⊕ Σ i : Fin 4, Fin (thetaLen i - 1)`. -/
def theta4VEquiv (l₁ l₂ l₃ l₄ : ℕ) :
    Theta4V l₁ l₂ l₃ l₄ ≃ Bool ⊕ (Σ i : Fin 4, Fin (thetaLen l₁ l₂ l₃ l₄ i - 1)) where
  toFun
    | .u => Sum.inl false
    | .v => Sum.inl true
    | .mid i k => Sum.inr ⟨i, k⟩
  invFun
    | Sum.inl false => .u
    | Sum.inl true => .v
    | Sum.inr ⟨i, k⟩ => .mid i k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with b | ⟨i, k⟩
    · cases b <;> rfl
    · rfl

instance (l₁ l₂ l₃ l₄ : ℕ) : Fintype (Theta4V l₁ l₂ l₃ l₄) :=
  Fintype.ofEquiv _ (theta4VEquiv l₁ l₂ l₃ l₄).symm

lemma card_Theta4V (l₁ l₂ l₃ l₄ : ℕ) :
    Fintype.card (Theta4V l₁ l₂ l₃ l₄) =
      2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1) + (l₄ - 1) := by
  rw [Fintype.card_congr (theta4VEquiv l₁ l₂ l₃ l₄), Fintype.card_sum, Fintype.card_bool,
    Fintype.card_sigma, Fin.sum_univ_four]
  simp only [Fintype.card_fin]
  change 2 + ((l₁ - 1) + (l₂ - 1) + (l₃ - 1) + (l₄ - 1)) =
    2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1) + (l₄ - 1)
  omega

/-- Explicit injective `ℕ`-encoding of `Theta4V`, inducing a canonical `LinearOrder`. -/
def theta4VToNat {l₁ l₂ l₃ l₄ : ℕ} : Theta4V l₁ l₂ l₃ l₄ → ℕ
  | .u => 0
  | .v => 1
  | .mid i k => 2 + i.val * (l₁ + l₂ + l₃ + l₄ + 1) + k.val

lemma theta4VToNat_injective (l₁ l₂ l₃ l₄ : ℕ) :
    Function.Injective (@theta4VToNat l₁ l₂ l₃ l₄) := by
  let B := l₁ + l₂ + l₃ + l₄ + 1
  have hk_lt : ∀ (i : Fin 4) (k : Fin (thetaLen l₁ l₂ l₃ l₄ i - 1)), k.val < B := by
    intro i k
    have hk := k.isLt
    fin_cases i <;> simp [thetaLen] at hk <;> omega
  intro x y hxy
  cases x with
  | u =>
    cases y with
    | u => rfl
    | v => simp [theta4VToNat] at hxy
    | mid j k => simp [theta4VToNat] at hxy; omega
  | v =>
    cases y with
    | u => simp [theta4VToNat] at hxy
    | v => rfl
    | mid j k => simp [theta4VToNat] at hxy; omega
  | mid i k₁ =>
    cases y with
    | u => simp [theta4VToNat] at hxy
    | v => simp [theta4VToNat] at hxy; omega
    | mid j k₂ =>
      simp only [theta4VToNat] at hxy
      have h1 := hk_lt i k₁
      have h2 := hk_lt j k₂
      have hij : i.val = j.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i.val + 1) * B ≤ j.val * B := Nat.mul_le_mul_right B hlt
          rw [Nat.add_mul, one_mul] at this
          dsimp only [B] at this h1 h2
          omega
        · have : (j.val + 1) * B ≤ i.val * B := Nat.mul_le_mul_right B hgt
          rw [Nat.add_mul, one_mul] at this
          dsimp only [B] at this h1 h2
          omega
      have hi_eq : i = j := Fin.ext hij
      subst hi_eq
      have hk_eq : k₁.val = k₂.val := by omega
      exact congrArg (Theta4V.mid i) (Fin.ext hk_eq)

instance (l₁ l₂ l₃ l₄ : ℕ) : LinearOrder (Theta4V l₁ l₂ l₃ l₄) :=
  LinearOrder.lift' theta4VToNat (theta4VToNat_injective l₁ l₂ l₃ l₄)

/-- Adjacency relation of the generalized 4-path theta graph `Θ(l₁, l₂, l₃, l₄)`. -/
def theta4Adj {l₁ l₂ l₃ l₄ : ℕ} : Theta4V l₁ l₂ l₃ l₄ → Theta4V l₁ l₂ l₃ l₄ → Prop
  | .u, .mid _ k => k.val = 0
  | .mid _ k, .u => k.val = 0
  | .v, .mid i k => k.val + 1 = thetaLen l₁ l₂ l₃ l₄ i - 1
  | .mid i k, .v => k.val + 1 = thetaLen l₁ l₂ l₃ l₄ i - 1
  | .mid i k₁, .mid j k₂ => i = j ∧ (k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val)
  | _, _ => False

/-- The generalized 4-path theta graph `Θ(l₁, l₂, l₃, l₄)`. -/
def Theta4 (l₁ l₂ l₃ l₄ : ℕ) : FinGraph (Theta4V l₁ l₂ l₃ l₄) where
  adj := theta4Adj
  symm := by
    intro x y h
    cases x <;> cases y <;> simp only [theta4Adj] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    intro x h
    cases x <;> simp only [theta4Adj] at h
    omega

end ThetaComputable

section ThetaProofs

open scoped Classical
noncomputable section

/-- Recursive proper-coloring predicate for the `m` internal vertices of a path of length `m + 1`
with fixed endpoint colors `y` (start) and `b` (end). -/
def PathProper : ∀ (m : ℕ) {q : ℕ}, Lab q → Lab q → (Fin m → Lab q) → Prop
  | 0, _, y, b, _ => y ≠ b
  | m + 1, _, y, b, f =>
      y ≠ f ⟨0, Nat.zero_lt_succ m⟩ ∧
      PathProper m (f ⟨0, Nat.zero_lt_succ m⟩) b (fun k => f k.succ)

/-- Characterization of `PathProper` for `m ≥ 1` internal vertices. -/
lemma pathProper_iff_edges : ∀ (m : ℕ) (_ : 1 ≤ m) {q : ℕ} (y b : Lab q) (f : Fin m → Lab q),
    PathProper m y b f ↔
      y ≠ f ⟨0, by omega⟩ ∧
      (∀ (k : ℕ) (hk : k + 1 < m), f ⟨k, by omega⟩ ≠ f ⟨k + 1, hk⟩) ∧
      f ⟨m - 1, by omega⟩ ≠ b := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ r ih =>
    intro _ q y b f
    cases r with
    | zero =>
      simp only [PathProper, Nat.add_sub_cancel]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨h1, fun k hk => by omega, h2⟩
      · intro ⟨h1, _, h3⟩
        exact ⟨h1, h3⟩
    | succ s =>
      change (y ≠ f ⟨0, Nat.zero_lt_succ (s + 1)⟩ ∧
        PathProper (s + 1) (f ⟨0, Nat.zero_lt_succ (s + 1)⟩) b (fun k => f k.succ)) ↔ _
      rw [ih (by omega) (f ⟨0, Nat.zero_lt_succ (s + 1)⟩) b (fun k => f k.succ)]
      constructor
      · rintro ⟨hstart, h01, hmid, hend⟩
        refine ⟨hstart, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => exact h01
          | succ k' => exact hmid k' (by omega)
        · exact hend
      · rintro ⟨hstart, hall, hend⟩
        refine ⟨hstart, hall 0 (by omega), fun k hk => hall (k + 1) (by omega), hend⟩

/-- Exact path counting theorem: the number of proper canonical `q`-colorings of the `m` internal
vertices of a path of length `m + 1` between colors `y` and `b` equals `pathW (m + 1) q (y == b)`. -/
theorem card_pathProper : ∀ (m q : ℕ) (y b : Lab q),
    Fintype.card {f : Fin m → Lab q // PathProper m y b f} = pathW (m + 1) q (y == b) := by
  intro m
  induction m with
  | zero =>
    intro q y b
    by_cases h : y = b
    · subst h
      rw [pathW, beq_self_eq_true, ite_eq_left_iff.mpr (fun hn => False.elim (hn rfl)), pathD_one]
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨_, hf⟩ => hf rfl⟩
    · rw [pathW, beq_false_of_ne h, ite_eq_right_iff.mpr (fun hn => False.elim (Bool.false_ne_true hn)),
        pathO_one]
      have huniq : Unique {f : Fin 0 → Lab q // PathProper 0 y b f} :=
        { default := ⟨Fin.elim0, h⟩
          uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
      exact Fintype.card_unique
  | succ r ih =>
    intro q y b
    let e : {f : Fin (r + 1) → Lab q // PathProper (r + 1) y b f} ≃
        Σ c : {c : Lab q // y ≠ c}, {g : Fin r → Lab q // PathProper r c.val b g} :=
      { toFun := fun f => ⟨⟨f.val 0, f.property.1⟩, ⟨fun k => f.val k.succ, f.property.2⟩⟩
        invFun := fun p => ⟨Fin.cons p.1.val p.2.val, ⟨p.1.property, by simpa using p.2.property⟩⟩
        left_inv := fun f => Subtype.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i)
        right_inv := fun p => by
          rcases p with ⟨⟨c, hc⟩, ⟨g, hg⟩⟩
          ext
          · rfl
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hsum :
        ∑ c : {c : Lab q // y ≠ c}, Fintype.card {g : Fin r → Lab q // PathProper r c.val b g} =
          ∑ c ∈ Finset.univ.filter (fun c : Lab q => y ≠ c), pathW (r + 1) q (c == b) := by
      have h1 :
          ∑ c : {c : Lab q // y ≠ c}, Fintype.card {g : Fin r → Lab q // PathProper r c.val b g} =
            ∑ c : {c : Lab q // y ≠ c}, pathW (r + 1) q (c.val == b) := by
        apply Finset.sum_congr rfl
        intro c _
        exact ih q c.val b
      rw [h1]
      exact (Finset.sum_subtype (Finset.univ.filter (fun c : Lab q => y ≠ c))
        (fun c => by simp) (fun c => pathW (r + 1) q (c == b))).symm
    rw [hsum]
    by_cases hyb : y = b
    · subst hyb
      rw [pathW, beq_self_eq_true, ite_eq_left_iff.mpr (fun hn => False.elim (hn rfl))]
      conv_rhs => rw [pathD_succ]
      have hconst :
          ∑ c ∈ Finset.univ.filter (fun c : Lab q => y ≠ c), pathW (r + 1) q (c == y) =
            ∑ _c ∈ Finset.univ.filter (fun c : Lab q => y ≠ c), pathO (r + 1) q := by
        apply Finset.sum_congr rfl
        intro c hc
        have hne : c ≠ y := (mem_filter.mp hc).2.symm
        simp [pathW, beq_false_of_ne hne]
      rw [hconst, Finset.sum_const, smul_eq_mul]
      have hcard : (Finset.univ.filter (fun c : Lab q => y ≠ c)).card = q - 1 := by
        have hfilt : Finset.univ.filter (fun c : Lab q => y ≠ c) = Finset.univ.erase y := by
          ext c; simp [ne_comm]
        rw [hfilt, card_erase_of_mem (mem_univ y), card_univ, Fintype.card_fin]
      rw [hcard]
    · rw [pathW, beq_false_of_ne hyb,
        ite_eq_right_iff.mpr (fun hn => False.elim (Bool.false_ne_true hn))]
      conv_rhs => rw [pathO_succ]
      have hb_mem : b ∈ Finset.univ.filter (fun c : Lab q => y ≠ c) :=
        mem_filter.mpr ⟨mem_univ b, hyb⟩
      rw [← Finset.add_sum_erase _ _ hb_mem]
      have hbt : pathW (r + 1) q (b == b) = pathD (r + 1) q := by simp [pathW]
      rw [hbt]
      have hrest :
          ∑ c ∈ (Finset.univ.filter (fun c : Lab q => y ≠ c)).erase b, pathW (r + 1) q (c == b) =
            ∑ _c ∈ (Finset.univ.filter (fun c : Lab q => y ≠ c)).erase b, pathO (r + 1) q := by
        apply Finset.sum_congr rfl
        intro c hc
        have hne : c ≠ b := (mem_erase.mp hc).1
        simp [pathW, beq_false_of_ne hne]
      rw [hrest, Finset.sum_const, smul_eq_mul]
      have hcard : ((Finset.univ.filter (fun c : Lab q => y ≠ c)).erase b).card = q - 2 := by
        have hfilt : Finset.univ.filter (fun c : Lab q => y ≠ c) = Finset.univ.erase y := by
          ext c; simp [ne_comm]
        rw [hfilt, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hyb, mem_univ b⟩),
          card_erase_of_mem (mem_univ y), card_univ, Fintype.card_fin]
        omega
      rw [hcard]

/-- Helper cover of `Theta4 l₁ l₂ l₃ l₄` that puts permutations `π i` on the first edge
`(u, mid i 0)` of each path `i : Fin 4` and identity `1` on every other edge. -/
def theta4Cover {l₁ l₂ l₃ l₄ q : ℕ} (π : Fin 4 → Equiv.Perm (Lab q)) :
    Cover (Theta4 l₁ l₂ l₃ l₄) q where
  trans {x y} _ :=
    match x, y with
    | .u, .mid i _ => π i
    | .mid i _, .u => (π i).symm
    | _, _ => 1
  rev {x y} h := by
    cases x <;> cases y <;> simp [← Equiv.Perm.inv_def]

/-- Exact counting formula for a normalized cover `theta4Cover π`:
`dpCount (theta4Cover π) = ∑ a : Fin q, thetaF l₁ l₂ l₃ l₄ q (π 0 a) (π 1 a) (π 2 a) (π 3 a)`. -/
theorem dpCount_theta4Cover {l₁ l₂ l₃ l₄ q : ℕ}
    (hl₁ : 2 ≤ l₁) (hl₂ : 2 ≤ l₂) (hl₃ : 2 ≤ l₃) (hl₄ : 2 ≤ l₄)
    (π : Fin 4 → Equiv.Perm (Lab q)) :
    dpCount (theta4Cover (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) π) =
      ∑ a : Lab q, thetaF l₁ l₂ l₃ l₄ q (π 0 a) (π 1 a) (π 2 a) (π 3 a) := by
  have hL : ∀ i : Fin 4, 2 ≤ thetaLen l₁ l₂ l₃ l₄ i := by
    intro i; fin_cases i <;> simp [thetaLen, hl₁, hl₂, hl₃, hl₄]
  have hproper_iff : ∀ x : Theta4V l₁ l₂ l₃ l₄ → Lab q,
      Proper (theta4Cover π) x ↔
        ∀ i : Fin 4, PathProper (thetaLen l₁ l₂ l₃ l₄ i - 1) (π i (x .u)) (x .v)
          (fun k => x (.mid i k)) := by
    intro x
    constructor
    · intro hx i
      have hLi := hL i
      rw [pathProper_iff_edges (thetaLen l₁ l₂ l₃ l₄ i - 1) (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · exact hx (u := .u) (v := .mid i ⟨0, by omega⟩) (by simp [Theta4, theta4Adj])
      · intro k hk
        have hstep := hx (u := .mid i ⟨k, by omega⟩) (v := .mid i ⟨k + 1, hk⟩)
          (by simp [Theta4, theta4Adj])
        simpa [theta4Cover] using hstep
      · have hlast := hx (u := .mid i ⟨thetaLen l₁ l₂ l₃ l₄ i - 2, by omega⟩) (v := .v)
          (by simp [Theta4, theta4Adj]; omega)
        have hidx : (⟨thetaLen l₁ l₂ l₃ l₄ i - 1 - 1, by omega⟩ :
            Fin (thetaLen l₁ l₂ l₃ l₄ i - 1)) = ⟨thetaLen l₁ l₂ l₃ l₄ i - 2, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hidx]
        simpa [theta4Cover] using hlast
    · intro hpath w₁ w₂ hadj
      cases w₁ with
      | u =>
        cases w₂ with
        | u => exact False.elim hadj
        | v => exact False.elim hadj
        | mid i k =>
          have hk0 : k.val = 0 := hadj
          have hLi := hL i
          have hp := (pathProper_iff_edges (thetaLen l₁ l₂ l₃ l₄ i - 1) (by omega) _ _ _).mp
            (hpath i)
          have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
          change π i (x .u) ≠ x (.mid i k)
          rw [hkeq]
          exact hp.1
      | v =>
        cases w₂ with
        | u => exact False.elim hadj
        | v => exact False.elim hadj
        | mid i k =>
          have hklast : k.val + 1 = thetaLen l₁ l₂ l₃ l₄ i - 1 := hadj
          have hLi := hL i
          have hp := (pathProper_iff_edges (thetaLen l₁ l₂ l₃ l₄ i - 1) (by omega) _ _ _).mp
            (hpath i)
          have hkeq : k = ⟨thetaLen l₁ l₂ l₃ l₄ i - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          change (1 : Equiv.Perm (Lab q)) (x .v) ≠ x (.mid i k)
          rw [hkeq, Equiv.Perm.one_apply]
          exact hp.2.2.symm
      | mid i k =>
        cases w₂ with
        | u =>
          have hk0 : k.val = 0 := hadj
          have hLi := hL i
          have hp := (pathProper_iff_edges (thetaLen l₁ l₂ l₃ l₄ i - 1) (by omega) _ _ _).mp
            (hpath i)
          have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
          change (π i).symm (x (.mid i k)) ≠ x .u
          rw [hkeq]
          intro hm
          apply hp.1
          exact ((Equiv.symm_apply_eq (π i)).mp hm).symm
        | v =>
          have hklast : k.val + 1 = thetaLen l₁ l₂ l₃ l₄ i - 1 := hadj
          have hLi := hL i
          have hp := (pathProper_iff_edges (thetaLen l₁ l₂ l₃ l₄ i - 1) (by omega) _ _ _).mp
            (hpath i)
          have hkeq : k = ⟨thetaLen l₁ l₂ l₃ l₄ i - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          change (1 : Equiv.Perm (Lab q)) (x (.mid i k)) ≠ x .v
          rw [hkeq, Equiv.Perm.one_apply]
          exact hp.2.2
        | mid j k₂ =>
          rcases hadj with ⟨rfl, hstep | hstep⟩
          · have hLi := hL i
            have hp := (pathProper_iff_edges (thetaLen l₁ l₂ l₃ l₄ i - 1) (by omega) _ _ _).mp
              (hpath i)
            have hne := hp.2.1 k.val (by omega)
            have hk2 : (⟨k.val + 1, by omega⟩ : Fin (thetaLen l₁ l₂ l₃ l₄ i - 1)) = k₂ :=
              Fin.ext hstep
            rw [hk2] at hne
            simpa [theta4Cover] using hne
          · have hLi := hL i
            have hp := (pathProper_iff_edges (thetaLen l₁ l₂ l₃ l₄ i - 1) (by omega) _ _ _).mp
              (hpath i)
            have hne := hp.2.1 k₂.val (by omega)
            have hk1 : (⟨k₂.val + 1, by omega⟩ : Fin (thetaLen l₁ l₂ l₃ l₄ i - 1)) = k :=
              Fin.ext hstep
            rw [hk1] at hne
            simpa [theta4Cover] using hne.symm
  unfold dpCount
  let mkFun : (Σ a : Lab q, Σ b : Lab q,
      ∀ i : Fin 4, {f : Fin (thetaLen l₁ l₂ l₃ l₄ i - 1) → Lab q //
        PathProper (thetaLen l₁ l₂ l₃ l₄ i - 1) (π i a) b f}) →
      (Theta4V l₁ l₂ l₃ l₄ → Lab q) := fun p w =>
    match w with
    | .u => p.1
    | .v => p.2.1
    | .mid i k => (p.2.2 i).val k
  let e : {x : Theta4V l₁ l₂ l₃ l₄ → Lab q // Proper (theta4Cover π) x} ≃
      Σ a : Lab q, Σ b : Lab q,
        ∀ i : Fin 4, {f : Fin (thetaLen l₁ l₂ l₃ l₄ i - 1) → Lab q //
          PathProper (thetaLen l₁ l₂ l₃ l₄ i - 1) (π i a) b f} :=
    { toFun := fun x =>
        ⟨x.val .u, x.val .v, fun i => ⟨fun k => x.val (.mid i k), (hproper_iff x.val).mp x.property i⟩⟩
      invFun := fun p => ⟨mkFun p, (hproper_iff (mkFun p)).mpr (fun i => (p.2.2 i).property)⟩
      left_inv := fun x => Subtype.ext (funext fun w => by cases w <;> rfl)
      right_inv := fun p => by
        rcases p with ⟨a, b, f⟩
        rfl }
  trans Fintype.card (Σ a : Lab q, Σ b : Lab q,
    ∀ i : Fin 4, {f : Fin (thetaLen l₁ l₂ l₃ l₄ i - 1) → Lab q //
      PathProper (thetaLen l₁ l₂ l₃ l₄ i - 1) (π i a) b f})
  · convert Fintype.card_congr e
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.card_sigma]
  unfold thetaF
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.card_pi, Fin.prod_univ_four]
  have h0 := card_pathProper (thetaLen l₁ l₂ l₃ l₄ 0 - 1) q (π 0 a) b
  have h1 := card_pathProper (thetaLen l₁ l₂ l₃ l₄ 1 - 1) q (π 1 a) b
  have h2 := card_pathProper (thetaLen l₁ l₂ l₃ l₄ 2 - 1) q (π 2 a) b
  have h3 := card_pathProper (thetaLen l₁ l₂ l₃ l₄ 3 - 1) q (π 3 a) b
  rw [h0, h1, h2, h3]
  simp only [thetaLen, Nat.sub_add_cancel (by omega : 1 ≤ l₁),
    Nat.sub_add_cancel (by omega : 1 ≤ l₂), Nat.sub_add_cancel (by omega : 1 ≤ l₃),
    Nat.sub_add_cancel (by omega : 1 ≤ l₄)]

/-- Backward gauge transport along path `i` from pole `v` to vertex `thetaLen i - 2 - d`. -/
private def thetaPathGauge {l₁ l₂ l₃ l₄ q : ℕ}
    (hL : ∀ i : Fin 4, 2 ≤ thetaLen l₁ l₂ l₃ l₄ i)
    (σ : Cover (Theta4 l₁ l₂ l₃ l₄) q) (i : Fin 4) :
    ∀ (d : ℕ), d < thetaLen l₁ l₂ l₃ l₄ i - 1 → Equiv.Perm (Lab q)
  | 0, _ =>
    (σ.trans (u := .mid i ⟨thetaLen l₁ l₂ l₃ l₄ i - 2, by have := hL i; omega⟩) (v := .v)
      (by simp [Theta4, theta4Adj]; have := hL i; omega)).symm
  | d + 1, hd =>
    let k := thetaLen l₁ l₂ l₃ l₄ i - 2 - (d + 1)
    (σ.trans (u := .mid i ⟨k, by have := hL i; omega⟩)
      (v := .mid i ⟨k + 1, by have := hL i; omega⟩)
      (by simp [Theta4, theta4Adj])).symm * thetaPathGauge hL σ i d (by omega)

/-- **Exact Generalized Theta Cover Theorem**:
Every full `q`-cover `σ` of `Theta4 l₁ l₂ l₃ l₄` (`l_i ≥ 2`) is gauge-equivalent to a normalized
cover `theta4Cover π` (identity on all internal and `v`-incident edges), so
`dpCount σ = ∑ a : Fin q, thetaF l₁ l₂ l₃ l₄ q (π 0 a) (π 1 a) (π 2 a) (π 3 a)`. -/
theorem theta4_gauge_normalize {l₁ l₂ l₃ l₄ q : ℕ}
    (hl₁ : 2 ≤ l₁) (hl₂ : 2 ≤ l₂) (hl₃ : 2 ≤ l₃) (hl₄ : 2 ≤ l₄)
    (σ : Cover (Theta4 l₁ l₂ l₃ l₄) q) :
    ∃ π : Fin 4 → Equiv.Perm (Lab q),
      GaugeEquiv σ (theta4Cover π) ∧
      dpCount σ = ∑ a : Lab q, thetaF l₁ l₂ l₃ l₄ q (π 0 a) (π 1 a) (π 2 a) (π 3 a) := by
  have hL : ∀ i : Fin 4, 2 ≤ thetaLen l₁ l₂ l₃ l₄ i := by
    intro i; fin_cases i <;> simp [thetaLen, hl₁, hl₂, hl₃, hl₄]
  let g : Theta4V l₁ l₂ l₃ l₄ → Equiv.Perm (Lab q) := fun w =>
    match w with
    | .u => 1
    | .v => 1
    | .mid i k => thetaPathGauge hL σ i (thetaLen l₁ l₂ l₃ l₄ i - 2 - k.val)
        (by have := hL i; have := k.isLt; omega)
  let σ' := gaugeTransform σ g
  let π : Fin 4 → Equiv.Perm (Lab q) := fun i =>
    σ'.trans (u := .u) (v := .mid i ⟨0, by have := hL i; omega⟩) (by simp [Theta4, theta4Adj])
  have htrans_congr : ∀ {τ : Cover (Theta4 l₁ l₂ l₃ l₄) q}
      {a₁ a₂ b₁ b₂ : Theta4V l₁ l₂ l₃ l₄} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (h₁ : (Theta4 l₁ l₂ l₃ l₄).adj a₁ b₁) (h₂ : (Theta4 l₁ l₂ l₃ l₄).adj a₂ b₂),
      τ.trans h₁ = τ.trans h₂ := by
    rintro τ a₁ _ b₁ _ rfl rfl h₁ h₂; rfl
  have hσ'_eq : σ' = theta4Cover π := by
    apply cover_ext
    intro x y hadj
    cases x with
    | u =>
      cases y with
      | u => exact False.elim hadj
      | v => exact False.elim hadj
      | mid i k =>
        have hk0 : k.val = 0 := hadj
        have hkeq : Theta4V.mid (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) i k =
            .mid i ⟨0, by have := hL i; omega⟩ := congrArg (Theta4V.mid i) (Fin.ext hk0)
        exact htrans_congr rfl hkeq hadj _
    | v =>
      cases y with
      | u => exact False.elim hadj
      | v => exact False.elim hadj
      | mid i k =>
        have hklast : k.val + 1 = thetaLen l₁ l₂ l₃ l₄ i - 1 := hadj
        have hLi := hL i
        have hkeq : Theta4V.mid (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) i k =
            .mid i ⟨thetaLen l₁ l₂ l₃ l₄ i - 2, by omega⟩ :=
          congrArg (Theta4V.mid i) (Fin.ext (by dsimp; omega))
        have hfwd : σ'.trans (u := .mid i ⟨thetaLen l₁ l₂ l₃ l₄ i - 2, by omega⟩) (v := .v)
            (by simp [Theta4, theta4Adj]; omega) = 1 := by
          simp only [σ', gaugeTransform, g]
          have hgp : thetaPathGauge hL σ i
              (thetaLen l₁ l₂ l₃ l₄ i - 2 - (thetaLen l₁ l₂ l₃ l₄ i - 2)) (by omega) =
              thetaPathGauge hL σ i 0 (by omega) := by congr 1; exact Nat.sub_self _
          rw [hgp]
          simp [thetaPathGauge, ← Equiv.Perm.inv_def]
        have hrev := σ'.rev (u := .mid i ⟨thetaLen l₁ l₂ l₃ l₄ i - 2, by omega⟩) (v := .v)
          (by simp [Theta4, theta4Adj]; omega)
        rw [hfwd] at hrev
        have heq := htrans_congr (τ := σ') rfl hkeq hadj
          (by simp [Theta4, theta4Adj]; omega)
        rw [heq, hrev]
        simp [theta4Cover, ← Equiv.Perm.inv_def]
    | mid i k =>
      cases y with
      | u =>
        have hk0 : k.val = 0 := hadj
        have hLi := hL i
        have hkeq : Theta4V.mid (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) i k =
            .mid i ⟨0, by omega⟩ := congrArg (Theta4V.mid i) (Fin.ext hk0)
        have heq := htrans_congr (τ := σ') hkeq rfl hadj (by simp [Theta4, theta4Adj])
        rw [heq]
        exact σ'.rev (u := .u) (v := .mid i ⟨0, by omega⟩) (by simp [Theta4, theta4Adj])
      | v =>
        have hklast : k.val + 1 = thetaLen l₁ l₂ l₃ l₄ i - 1 := hadj
        have hLi := hL i
        have hkeq : Theta4V.mid (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) i k =
            .mid i ⟨thetaLen l₁ l₂ l₃ l₄ i - 2, by omega⟩ :=
          congrArg (Theta4V.mid i) (Fin.ext (by dsimp; omega))
        have heq := htrans_congr (τ := σ') hkeq rfl hadj
          (by simp [Theta4, theta4Adj]; omega)
        rw [heq]
        simp only [σ', gaugeTransform, g, theta4Cover]
        have hgp : thetaPathGauge hL σ i
            (thetaLen l₁ l₂ l₃ l₄ i - 2 - (thetaLen l₁ l₂ l₃ l₄ i - 2)) (by omega) =
            thetaPathGauge hL σ i 0 (by omega) := by congr 1; exact Nat.sub_self _
        rw [hgp]
        simp [thetaPathGauge, ← Equiv.Perm.inv_def]
      | mid j k₂ =>
        rcases hadj with ⟨rfl, hstep | hstep⟩
        · have hLi := hL i
          have hk2_lt := k₂.isLt
          have hd_eq : thetaLen l₁ l₂ l₃ l₄ i - 2 - k.val =
              (thetaLen l₁ l₂ l₃ l₄ i - 2 - k₂.val) + 1 := by omega
          simp only [σ', gaugeTransform, g, theta4Cover]
          let d := thetaLen l₁ l₂ l₃ l₄ i - 2 - k₂.val
          have hgp : thetaPathGauge hL σ i (thetaLen l₁ l₂ l₃ l₄ i - 2 - k.val) (by omega) =
              thetaPathGauge hL σ i (d + 1) (by omega) := by congr 1
          rw [hgp]
          dsimp only [thetaPathGauge]
          have hidx1 : Theta4V.mid (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) i
              ⟨thetaLen l₁ l₂ l₃ l₄ i - 2 - (d + 1), by omega⟩ = .mid i k :=
            congrArg (Theta4V.mid i) (Fin.ext (by dsimp [d]; omega))
          have hidx2 : Theta4V.mid (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) i
              ⟨thetaLen l₁ l₂ l₃ l₄ i - 2 - (d + 1) + 1, by omega⟩ = .mid i k₂ :=
            congrArg (Theta4V.mid i) (Fin.ext (by dsimp [d]; omega))
          have htr_eq := htrans_congr (τ := σ) hidx1 hidx2
            (by simp [Theta4, theta4Adj]) (by simp [Theta4, theta4Adj, hstep])
          rw [htr_eq]
          simp [d, ← Equiv.Perm.inv_def]
        · have hLi := hL i
          have hk1_lt := k.isLt
          have hfwd : σ'.trans (u := .mid i k₂) (v := .mid i k)
              (by simp [Theta4, theta4Adj, hstep]) = 1 := by
            simp only [σ', gaugeTransform, g]
            let d := thetaLen l₁ l₂ l₃ l₄ i - 2 - k.val
            have hd_eq : thetaLen l₁ l₂ l₃ l₄ i - 2 - k₂.val = d + 1 := by omega
            have hgp : thetaPathGauge hL σ i (thetaLen l₁ l₂ l₃ l₄ i - 2 - k₂.val) (by omega) =
                thetaPathGauge hL σ i (d + 1) (by omega) := by congr 1
            rw [hgp]
            dsimp only [thetaPathGauge]
            have hidx1 : Theta4V.mid (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) i
                ⟨thetaLen l₁ l₂ l₃ l₄ i - 2 - (d + 1), by omega⟩ = .mid i k₂ :=
              congrArg (Theta4V.mid i) (Fin.ext (by dsimp [d]; omega))
            have hidx2 : Theta4V.mid (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) i
                ⟨thetaLen l₁ l₂ l₃ l₄ i - 2 - (d + 1) + 1, by omega⟩ = .mid i k :=
              congrArg (Theta4V.mid i) (Fin.ext (by dsimp [d]; omega))
            have htr_eq := htrans_congr (τ := σ) hidx1 hidx2
              (by simp [Theta4, theta4Adj]) (by simp [Theta4, theta4Adj, hstep])
            rw [htr_eq]
            simp [d, ← Equiv.Perm.inv_def]
          have hrev := σ'.rev (u := .mid i k₂) (v := .mid i k)
            (by simp [Theta4, theta4Adj, hstep])
          rw [hfwd] at hrev
          simpa [theta4Cover, ← Equiv.Perm.inv_def] using hrev
  refine ⟨π, ⟨g, hσ'_eq.symm⟩, ?_⟩
  rw [← dpCount_gaugeTransform σ g]
  change dpCount σ' = _
  rw [hσ'_eq]
  exact dpCount_theta4Cover hl₁ hl₂ hl₃ hl₄ π

/-- Cyclic-shift cover of `Theta4 l₁ l₂ l₃ l₄` with shifts `(0, y₂, y₃, y₄)`. -/
def theta4ShiftCover {l₁ l₂ l₃ l₄ q : ℕ} (y₂ y₃ y₄ : Lab q) :
    Cover (Theta4 l₁ l₂ l₃ l₄) q :=
  theta4Cover (fun i =>
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => cyclicShift y₂
    | ⟨2, _⟩ => cyclicShift y₃
    | ⟨3, _⟩ => cyclicShift y₄)

/-- Exact DP count of a cyclic-shift cover: `q * thetaF l₁ l₂ l₃ l₄ q 0 y₂ y₃ y₄`. -/
theorem dpCount_theta4ShiftCover {l₁ l₂ l₃ l₄ q : ℕ}
    (hl₁ : 2 ≤ l₁) (hl₂ : 2 ≤ l₂) (hl₃ : 2 ≤ l₃) (hl₄ : 2 ≤ l₄)
    (hq : 1 ≤ q) (y₂ y₃ y₄ : Lab q) :
    dpCount (theta4ShiftCover (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) y₂ y₃ y₄) =
      q * thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ y₂ y₃ y₄ := by
  rw [theta4ShiftCover, dpCount_theta4Cover hl₁ hl₂ hl₃ hl₄]
  have hconst : ∀ a : Lab q,
      thetaF l₁ l₂ l₃ l₄ q ((1 : Equiv.Perm (Lab q)) a)
          (cyclicShift y₂ a) (cyclicShift y₃ a) (cyclicShift y₄ a) =
        thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ y₂ y₃ y₄ := by
    intro a
    have hshift : ∀ y : Lab q, cyclicShift y a = cyclicShift a y := by
      intro y; apply Fin.ext; simp [cyclicShift, Nat.add_comm]
    have ha0 : (1 : Equiv.Perm (Lab q)) a = cyclicShift a ⟨0, by omega⟩ := by
      apply Fin.ext; simp [cyclicShift, Nat.mod_eq_of_lt a.isLt]
    rw [← thetaF_perm_invariant l₁ l₂ l₃ l₄ q (cyclicShift a) ⟨0, by omega⟩ y₂ y₃ y₄]
    rw [ha0, hshift y₂, hshift y₃, hshift y₄]
  have hsum :
      ∑ a : Lab q, thetaF l₁ l₂ l₃ l₄ q ((1 : Equiv.Perm (Lab q)) a)
          (cyclicShift y₂ a) (cyclicShift y₃ a) (cyclicShift y₄ a) =
        ∑ _a : Lab q, thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ y₂ y₃ y₄ := by
    apply Finset.sum_congr rfl
    intro a _
    exact hconst a
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact canonical chromatic count of `Theta4 l₁ l₂ l₃ l₄`. -/
theorem chromCount_theta4 {l₁ l₂ l₃ l₄ q : ℕ}
    (hl₁ : 2 ≤ l₁) (hl₂ : 2 ≤ l₂) (hl₃ : 2 ≤ l₃) (hl₄ : 2 ≤ l₄) (hq : 1 ≤ q) :
    chromCount (Theta4 l₁ l₂ l₃ l₄) q =
      q * thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  unfold chromCount
  have hcan : canonicalCover (Theta4 l₁ l₂ l₃ l₄) q =
      theta4ShiftCover ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    apply cover_ext
    intro x y h
    have h0 : cyclicShift (⟨0, by omega⟩ : Lab q) = 1 := by
      ext c; simp [cyclicShift, Nat.mod_eq_of_lt c.isLt]
    cases x <;> cases y <;> simp only [canonicalCover, theta4ShiftCover, theta4Cover]
    · rename_i i _; fin_cases i <;> simp [h0]
    · rename_i i _; fin_cases i <;> simp [h0, ← Equiv.Perm.inv_def]
  rw [hcan]
  exact dpCount_theta4ShiftCover hl₁ hl₂ hl₃ hl₄ hq _ _ _

/-- **Exact Generalized Theta Minimum Theorem**:
For `q ≥ 1` and `l_i ≥ 2`, `dpMin (Theta4 l₁ l₂ l₃ l₄) q` equals `q` times the minimum of
`thetaF l₁ l₂ l₃ l₄ q 0 y₂ y₃ y₄` over all `(y₂, y₃, y₄) : (Fin q)³`, attained by cyclic shifts. -/
theorem theta4_dpMin_eq {l₁ l₂ l₃ l₄ q : ℕ}
    (hl₁ : 2 ≤ l₁) (hl₂ : 2 ≤ l₂) (hl₃ : 2 ≤ l₃) (hl₄ : 2 ≤ l₄) (hq : 1 ≤ q) :
    ∃ y₂ y₃ y₄ : Lab q,
      dpMin (Theta4 l₁ l₂ l₃ l₄) q = q * thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ y₂ y₃ y₄ ∧
      ∀ z₂ z₃ z₄ : Lab q,
        thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ y₂ y₃ y₄ ≤
          thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ z₂ z₃ z₄ := by
  let S : Set ℕ := {v : ℕ | ∃ z₂ z₃ z₄ : Lab q, thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ z₂ z₃ z₄ = v}
  have hne : S.Nonempty := ⟨_, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  obtain ⟨y₂, y₃, y₄, hy⟩ := Nat.sInf_mem hne
  have hmin : ∀ z₂ z₃ z₄ : Lab q,
      thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ y₂ y₃ y₄ ≤
        thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ z₂ z₃ z₄ := by
    intro z₂ z₃ z₄
    rw [hy]
    exact Nat.sInf_le ⟨z₂, z₃, z₄, rfl⟩
  refine ⟨y₂, y₃, y₄, ?_, hmin⟩
  apply le_antisymm
  · rw [← dpCount_theta4ShiftCover hl₁ hl₂ hl₃ hl₄ hq y₂ y₃ y₄]
    exact dpMin_le _
  · obtain ⟨σ, hσ⟩ := exists_minimizer (Theta4 l₁ l₂ l₃ l₄) q
    rw [← hσ]
    obtain ⟨π, _, hcount⟩ := theta4_gauge_normalize hl₁ hl₂ hl₃ hl₄ σ
    rw [hcount]
    have hterm : ∀ a : Lab q,
        thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ y₂ y₃ y₄ ≤
          thetaF l₁ l₂ l₃ l₄ q (π 0 a) (π 1 a) (π 2 a) (π 3 a) := by
      intro a
      let τ : Equiv.Perm (Lab q) := (cyclicShift (π 0 a)).symm
      conv_rhs => rw [← thetaF_perm_invariant l₁ l₂ l₃ l₄ q τ]
      have hτ0 : τ (π 0 a) = ⟨0, by omega⟩ := by
        apply Fin.ext
        dsimp only [τ, cyclicShift]
        have hlt := (π 0 a).isLt
        have hsum : (π 0 a).val + (q - (π 0 a).val) = q := by omega
        simp [hsum]
      rw [hτ0]
      exact hmin _ _ _
    calc q * thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ y₂ y₃ y₄
        = ∑ _a : Lab q, thetaF l₁ l₂ l₃ l₄ q ⟨0, by omega⟩ y₂ y₃ y₄ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ a : Lab q, thetaF l₁ l₂ l₃ l₄ q (π 0 a) (π 1 a) (π 2 a) (π 3 a) :=
            Finset.sum_le_sum (fun a _ => hterm a)

/-! ### Explicit 10-Vertex Counterexample `G₁₀ = Θ(2, 3, 3, 4)` to Kaul–Mudrock v2 Q15 -/

abbrev G10V := Theta4V 2 3 3 4
abbrev G10 : FinGraph G10V := Theta4 2 3 3 4

theorem card_G10V : Fintype.card G10V = 10 := by
  rw [card_Theta4V]

/-- Explicit 5-cycle in `G₁₀ = Θ(2, 3, 3, 4)` formed by the length-2 and length-3 paths. -/
theorem G10_has_five_cycle : ∃ cyc : Fin 5 → G10V, IsCycle G10 5 cyc := by
  let cyc : Fin 5 → G10V
    | ⟨0, _⟩ => .u
    | ⟨1, _⟩ => .mid 0 ⟨0, by decide⟩
    | ⟨2, _⟩ => .v
    | ⟨3, _⟩ => .mid 1 ⟨1, by decide⟩
    | ⟨4, _⟩ => .mid 1 ⟨0, by decide⟩
  refine ⟨cyc, by omega, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cyc] at hij ⊢
  · intro i
    fin_cases i <;> simp [cyc, G10, Theta4, theta4Adj, thetaLen]

theorem chromCount_G10_two : chromCount G10 2 = 0 := by
  rw [chromCount_theta4 (by omega) (by omega) (by omega) (by omega) (by omega)]
  change 2 * thetaF 2 3 3 4 2 0 0 0 0 = 0
  rw [thetaF_2334_2_canonical]

theorem chromCount_G10_three : chromCount G10 3 = 414 := by
  rw [chromCount_theta4 (by omega) (by omega) (by omega) (by omega) (by omega)]
  change 3 * thetaF 2 3 3 4 3 0 0 0 0 = 414
  rw [thetaF_2334_3_canonical]

theorem dpMin_G10_three : dpMin G10 3 = 414 := by
  apply le_antisymm
  · rw [← chromCount_G10_three]
    exact dpMin_le_chromCount G10 3
  · obtain ⟨y₂, y₃, y₄, hdp, _⟩ :=
      theta4_dpMin_eq (l₁ := 2) (l₂ := 3) (l₃ := 3) (l₄ := 4) (q := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hdp]
    have hge := thetaF_2334_3_ge_138 y₂ y₃ y₄
    change 414 ≤ 3 * thetaF 2 3 3 4 3 0 y₂ y₃ y₄
    omega

theorem chromCount_G10_four : chromCount G10 4 = 32592 := by
  rw [chromCount_theta4 (by omega) (by omega) (by omega) (by omega) (by omega)]
  change 4 * thetaF 2 3 3 4 4 0 0 0 0 = 32592
  rw [thetaF_2334_4_canonical]

theorem dpMin_G10_four_le : dpMin G10 4 ≤ 32552 := by
  have hle := dpMin_le (theta4ShiftCover (l₁ := 2) (l₂ := 3) (l₃ := 3) (l₄ := 4) (q := 4) 0 0 1)
  rw [dpCount_theta4ShiftCover (by omega) (by omega) (by omega) (by omega) (by omega)] at hle
  change dpMin G10 4 ≤ 4 * thetaF 2 3 3 4 4 0 0 0 1 at hle
  rw [thetaF_2334_4_shift] at hle
  exact hle

theorem dpMin_G10_lt_chromCount_of_ge_four {q : ℕ} (hq : 4 ≤ q) :
    dpMin G10 q < chromCount G10 q := by
  have hshift := dpMin_le (theta4ShiftCover (l₁ := 2) (l₂ := 3) (l₃ := 3) (l₄ := 4) (q := q)
    ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩)
  rw [dpCount_theta4ShiftCover (by omega) (by omega) (by omega) (by omega) (by omega)] at hshift
  rw [chromCount_theta4 (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hlt := thetaF_2334_shift_lt hq
  have hmul :
      q * thetaF 2 3 3 4 q ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ <
        q * thetaF 2 3 3 4 q ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  exact lt_of_le_of_lt hshift hmul

/-- **Kaul–Mudrock v2 Question 15 (Concrete 10-Vertex Non-Chromatic-Adherence Theorem)**:
`G₁₀ = Θ(2, 3, 3, 4)` has chromatic number `3` (`chromCount G₁₀ 2 = 0` and
`chromCount G₁₀ 3 = 414 > 0`), satisfies `dpMin G₁₀ 3 = chromCount G₁₀ 3`, and yet
`dpMin G₁₀ q < chromCount G₁₀ q` for every `q ≥ 4`. -/
theorem kaul_mudrock_q15_not_chromatic_adherent :
    Fintype.card G10V = 10 ∧
    chromCount G10 2 = 0 ∧
    chromCount G10 3 = 414 ∧
    dpMin G10 3 = chromCount G10 3 ∧
    dpMin G10 4 ≤ 32552 ∧
    chromCount G10 4 = 32592 ∧
    ∀ q ≥ 4, dpMin G10 q < chromCount G10 q :=
  ⟨card_G10V, chromCount_G10_two, chromCount_G10_three,
    dpMin_G10_three.trans chromCount_G10_three.symm,
    dpMin_G10_four_le, chromCount_G10_four, fun _ hq => dpMin_G10_lt_chromCount_of_ge_four hq⟩

/-- **Kaul–Mudrock v2 Question 15 (Existential Disproof of Chromatic-Adherence)**:
There exists a finite simple graph `G` and an integer `m₀` with `0 < chromCount G m₀`
(so `m₀ ≥ χ(G)`) such that `dpMin G m₀ = chromCount G m₀`, while `dpMin G m < chromCount G m`
for every `m ≥ m₀ + 1`. -/
theorem kaul_mudrock_q15_disproof :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (G : FinGraph V) (m₀ : ℕ),
      0 < chromCount G m₀ ∧
      dpMin G m₀ = chromCount G m₀ ∧
      ∀ m ≥ m₀ + 1, dpMin G m < chromCount G m :=
  ⟨G10V, inferInstance, inferInstance, G10, 3,
    by rw [chromCount_G10_three]; omega,
    dpMin_G10_three.trans chromCount_G10_three.symm,
    fun _ hm => dpMin_G10_lt_chromCount_of_ge_four hm⟩

/-- `G₁₀ = Θ(2, 3, 3, 4)` is connected (`∀ x y, Relation.ReflTransGen G10.adj x y`). -/
theorem G10_connected : ∀ x y : G10V, Relation.ReflTransGen G10.adj x y := by
  have reach_u : ∀ x : G10V, Relation.ReflTransGen G10.adj .u x := by
    intro x
    cases x with
    | u => exact Relation.ReflTransGen.refl
    | v =>
      let m0 : G10V := .mid 0 ⟨0, by decide⟩
      exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (show G10.adj .u m0 from rfl))
        (show G10.adj m0 .v from rfl)
    | mid i k =>
      have hk_step : ∀ (m : ℕ) (hm : m < thetaLen 2 3 3 4 i - 1),
          Relation.ReflTransGen G10.adj .u (.mid i ⟨m, hm⟩) := by
        intro m
        induction m with
        | zero =>
          intro hm
          exact Relation.ReflTransGen.single (show theta4Adj .u (.mid i ⟨0, hm⟩) from rfl)
        | succ m ih =>
          intro hm
          exact Relation.ReflTransGen.tail (ih (by omega))
            (show theta4Adj (.mid i ⟨m, by omega⟩) (.mid i ⟨m + 1, hm⟩) from ⟨rfl, Or.inl rfl⟩)
      exact hk_step k.val k.isLt
  have symm_reach : ∀ {x y : G10V}, Relation.ReflTransGen G10.adj x y →
      Relation.ReflTransGen G10.adj y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (G10.symm hstep) ih
  intro x y
  exact (symm_reach (reach_u x)).trans (reach_u y)

/-- **Kaul–Mudrock v2 Question 15 (Connected Exact-`χ = 3` Disproof over Full & Partial Covers)**:
There exists a finite connected simple graph `G` with exact chromatic number `χ(G) = 3`
(`chromCount G 2 = 0` and `0 < chromCount G 3`) such that `dpMinPartial G 3 = dpMin G 3 = chromCount G 3`,
while `dpMinPartial G m = dpMin G m < chromCount G m` for every `m ≥ 4`. -/
theorem kaul_mudrock_q15_disproof_connected :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (G : FinGraph V) (m₀ : ℕ),
      (∀ x y : V, Relation.ReflTransGen G.adj x y) ∧
      chromCount G (m₀ - 1) = 0 ∧
      0 < chromCount G m₀ ∧
      dpMinPartial G m₀ = chromCount G m₀ ∧
      dpMin G m₀ = chromCount G m₀ ∧
      ∀ m ≥ m₀ + 1, dpMinPartial G m < chromCount G m ∧ dpMin G m < chromCount G m :=
  ⟨G10V, inferInstance, inferInstance, G10, 3,
    G10_connected,
    chromCount_G10_two,
    by rw [chromCount_G10_three]; omega,
    (dpMinPartial_eq_dpMin G10 3).trans (dpMin_G10_three.trans chromCount_G10_three.symm),
    dpMin_G10_three.trans chromCount_G10_three.symm,
    fun m hm => ⟨(dpMinPartial_eq_dpMin G10 m).symm ▸ dpMin_G10_lt_chromCount_of_ge_four hm,
      dpMin_G10_lt_chromCount_of_ge_four hm⟩⟩

end
end ThetaProofs

end KMExtremal
