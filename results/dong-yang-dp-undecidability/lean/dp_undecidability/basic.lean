import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Even

namespace DPUndecidability

open Finset
open scoped Classical
noncomputable section

/-!
# General DP-Coloring Infrastructure on Finite Simple Graphs

Provides:
1. Finite simple graphs `FinGraph V`, partial and full `q`-fold DP-covers, and the proof
   `dpMinPartial_eq_dpMin` that completing partial matchings to permutations preserves the minimum.
2. Gauge invariance of `dpCount`, inclusion–exclusion, and the canonical chromatic count `chromCount`.
3. Moved-point algebra (`moved`), union-bound product estimates (Inequality (1)), connected
   components, spanning-tree fundamental loops, and exact counts for forests, triangles,
   4-cycles, diamonds, and 7-cycles.
4. General uniform nonflat exclusion (Inequality (2)) for `K₄`-free graphs with at most one
   essential 4-cycle, plus asymptotic polynomial/quasipolynomial separation lemmas.
-/

/-! ## Section 1: Finite simple graphs and DP-coloring covers -/

structure FinGraph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

abbrev Lab (q : ℕ) := Fin q

/-- A full `q`-fold DP-cover assigns a bijection (permutation) to each oriented edge,
with reverse orientation carrying the inverse permutation. -/
structure Cover {V : Type*} (G : FinGraph V) (q : ℕ) where
  trans : ∀ {u v : V}, G.adj u v → Equiv.Perm (Lab q)
  rev : ∀ {u v : V} (h : G.adj u v), trans (G.symm h) = (trans h).symm

/-- A partial `q`-fold DP-cover assigns a partial matching (injective partial map) to each edge. -/
structure PartialCover {V : Type*} (G : FinGraph V) (q : ℕ) where
  matchFun : ∀ {u v : V}, G.adj u v → Lab q → Option (Lab q)
  symm_match : ∀ {u v : V} (h : G.adj u v) (a b : Lab q),
    matchFun h a = some b ↔ matchFun (G.symm h) b = some a

/-- Every partial cover embeds a full cover naturally. -/
def Cover.toPartial {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover G q) : PartialCover G q where
  matchFun h a := some (σ.trans h a)
  symm_match h a b := by
    simp only [Option.some.injEq, σ.rev h]
    exact eq_comm.trans (Equiv.symm_apply_eq (σ.trans h)).symm

def Proper {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover G q) (x : V → Lab q) : Prop :=
  ∀ {u v : V} (h : G.adj u v), σ.trans h (x u) ≠ x v

def ProperPartial {V : Type*} {G : FinGraph V} {q : ℕ} (M : PartialCover G q) (x : V → Lab q) : Prop :=
  ∀ {u v : V} (h : G.adj u v), M.matchFun h (x u) ≠ some (x v)

lemma properPartial_toPartial_iff {V : Type*} {G : FinGraph V} {q : ℕ}
    (σ : Cover G q) (x : V → Lab q) :
    ProperPartial σ.toPartial x ↔ Proper σ x := by
  simp [ProperPartial, Proper, Cover.toPartial]

/-- Any injective partial map on `Fin q` extends to a bijection `Equiv.Perm (Fin q)`. -/
lemma extend_partial_matching {q : ℕ} (f : Lab q → Option (Lab q))
    (hinj : ∀ a b c, f a = some c → f b = some c → a = b) :
    ∃ π : Equiv.Perm (Lab q), ∀ a b, f a = some b → π a = b := by
  let dom : Finset (Lab q) := Finset.univ.filter (fun a => (f a).isSome)
  let rng : Finset (Lab q) := Finset.univ.filter (fun b => ∃ a, f a = some b)
  have hcard : dom.card = rng.card := by
    have hbij : Finset.card dom = Finset.card rng := by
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
    exact hbij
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

/-- Every partial cover can be completed to a full cover, preserving or reducing proper colorings. -/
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

def canonicalCover {V : Type*} (G : FinGraph V) (q : ℕ) : Cover G q where
  trans _ := 1
  rev _ := rfl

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
  Nat.sInf_mem (s := {m : ℕ | ∃ σ : Cover G q, dpCount σ = m}) ⟨chromCount G q, canonicalCover G q, rfl⟩

/-- Minimizing over partial DP-covers yields the exact same DP color function as full covers. -/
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

/-! ## Section 2: Gauge invariance and asymptotic predicates -/

def gaugeTransform {V : Type*} {G : FinGraph V} {q : ℕ}
    (σ : Cover G q) (g : V → Equiv.Perm (Lab q)) : Cover G q where
  trans {u v} h := (g v).symm * (σ.trans h * g u)
  rev {u v} h := by
    rw [σ.rev h]
    simp [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]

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

def EventuallyPolynomial (f : ℕ → ℕ) : Prop :=
  ∃ P : Polynomial ℝ, ∃ Q₀ : ℕ, ∀ q ≥ Q₀, (f q : ℝ) = P.eval (q : ℝ)

def EventuallyEqChrom {V : Type*} [Fintype V] (G : FinGraph V) : Prop :=
  ∃ Q₀ : ℕ, ∀ q ≥ Q₀, dpMin G q = chromCount G q

def EventuallyLtChrom {V : Type*} [Fintype V] (G : FinGraph V) : Prop :=
  ∃ Q₀ : ℕ, ∀ q ≥ Q₀, dpMin G q < chromCount G q

def EventuallyQuasipolynomial (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ hd : 0 < d, ∃ Ps : Fin d → Polynomial ℝ, ∃ Q₀ : ℕ,
    ∀ q ≥ Q₀, (f q : ℝ) = (Ps ⟨q % d, Nat.mod_lt q hd⟩).eval (q : ℝ)

/-! ## Section 3: Moved points, fixed sets, and product-difference inequality (1) -/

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

lemma moved_conj {q : ℕ} (τ π : Equiv.Perm (Lab q)) : moved (τ * π * τ.symm) = moved π := by
  unfold moved
  refine Finset.card_bij (fun c _ => τ.symm c) ?_ ?_ ?_
  · intro c hc
    have hc' : (τ * π * τ.symm) c ≠ c := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_univ _, fun h => hc' ?_⟩
    simp only [Equiv.Perm.mul_apply, h, τ.apply_symm_apply]
  · intro c₁ _ c₂ _ h
    exact τ.symm.injective h
  · intro c hc
    have hc' : π c ≠ c := (mem_filter.mp hc).2
    refine ⟨τ c, mem_filter.mpr ⟨mem_univ _, ?_⟩, τ.symm_apply_apply c⟩
    simp only [Equiv.Perm.mul_apply, τ.symm_apply_apply]
    intro h
    exact hc' (τ.injective h)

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

/-- General product-difference estimate (Inequality (1)):
if `0 ≤ a i ≤ q` and `q - a i ≤ d i`, then `q^|S| - ∏ a i ≤ q^(|S|-1) * ∑ d i`. -/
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

/-! ## Section 4: Edge subsets, inclusion–exclusion, components, and rank -/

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

/-- Inclusion–exclusion expansion of `dpCount σ` over all subsets `A ⊆ edges G`. -/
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

/-! Connected components and rank of an edge subset `A ⊆ edges G` -/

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

lemma mem_compOf_iff [Fintype V] {A : Finset (V × V)} {u v : V} : v ∈ compOf A u ↔ reachA A u v := by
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
  exact hne (compOf_eq_iff.mpr ((mem_compOf_iff.mp hv1).trans (reachA_symm (mem_compOf_iff.mp hv2))))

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

lemma sum_compEdges_card (A : Finset (V × V)) :
    ∑ C ∈ comps A, (compEdges A C).card = A.card := by
  have hbi : (comps A).biUnion (compEdges A) = A := by
    ext e
    simp only [mem_biUnion, compEdges, mem_filter]
    constructor
    · rintro ⟨_, _, he, _⟩; exact he
    · intro he
      exact ⟨compOf A e.1, mem_image_of_mem _ (mem_univ e.1), he, mem_compOf_self A e.1⟩
  have hdisj : Set.PairwiseDisjoint (comps A : Set (Finset V)) (compEdges A) := by
    intro C1 h1 C2 h2 hne
    change Disjoint (compEdges A C1) (compEdges A C2)
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact Finset.disjoint_left.mp (comps_disjoint h1 h2 hne)
      (mem_filter.mp he1).2 (mem_filter.mp he2).2
  have hcard := Finset.card_biUnion hdisj
  rw [hbi] at hcard
  exact hcard.symm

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

/-! ## Section 5: Factoring `N G σ A` over connected components and spanning-tree loops -/

/-- Assignments restricted to a component `C` matching all edges in `compEdges A C`. -/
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
           have hval2 := hval_eq (C₁ := ⟨compOf A e.2, mem_image_of_mem _ (mem_univ e.2)⟩) (C₂ := C)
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

/-- Gauge-transport evaluation of a component: given any root `r ∈ C` and any potential
`φ : V → Equiv.Perm (Lab q)` with `φ r = 1` such that for every `v ∈ C`, `x v` is determined
as `φ v (x r)` along some path in `compEdges A C`, `compN` equals the joint fixed set of the
conjugated edge transports `(φ e.2)⁻¹ * σ(e) * φ e.1`. -/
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

/-- Constructive rooted spanning tree potential on any connected component `C ∈ comps A`:
builds `φ : V → Equiv.Perm (Lab q)` with `φ r = 1` transporting along a tree `T ⊆ compEdges A C`
(so every edge `e ∈ T` has trivial conjugated transport `(φ e.2)⁻¹ * σ(e) * φ e.1 = 1` and
every `compMatch` assignment satisfies `x v = φ v (x r)`). -/
lemma exists_tree_potential {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) (r : V) (hr : r ∈ C) :
    ∃ (φ : V → Equiv.Perm (Lab q)), φ r = 1 ∧
      (∀ x : {v : V // v ∈ C} → Lab q, compMatch G σ A C x →
        ∀ v : {v : V // v ∈ C}, x v = φ v.val (x ⟨r, hr⟩)) ∧
      ∃ (T : Finset (V × V)), T ⊆ compEdges A C ∧ T.card + 1 = C.card ∧
        ∀ e ∈ T, ∀ h : G.adj e.1 e.2, (φ e.2).symm * (σ.trans h * φ e.1) = 1 := by
  have hgrow : ∀ k : ℕ, k ≤ C.card → 1 ≤ k →
      ∃ (S : Finset V) (T : Finset (V × V)) (φ : V → Equiv.Perm (Lab q)),
        S ⊆ C ∧ r ∈ S ∧ S.card = k ∧ T ⊆ compEdges A C ∧
        (∀ d ∈ T, d.1 ∈ S ∧ d.2 ∈ S) ∧ T.card + 1 = k ∧ φ r = 1 ∧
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
          card_singleton r, empty_subset _, by simp, rfl, rfl, ?_, by simp⟩
        intro x _ v hv
        rw [mem_singleton] at hv
        have : v = ⟨r, hr⟩ := Subtype.ext hv
        rw [this]; simp
      · obtain ⟨S, T, φ, hSC, hrS, hScard, hTA, hTS, hTcard, hφr, hdet, hTtriv⟩ :=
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
            by simp [φ', hne_r, hφr],
            fun x hx v hv => ?_,
            fun d hd hdadj => ?_⟩
          · rcases mem_insert.mp hd with rfl | hdT
            · exact ⟨mem_insert_of_mem h1S, mem_insert_self _ _⟩
            · exact ⟨mem_insert_of_mem (hTS d hdT).1, mem_insert_of_mem (hTS d hdT).2⟩
          · rcases mem_insert.mp hv with hv2 | hvS
            · have hv_eq : v = ⟨e.2, he2C⟩ := Subtype.ext hv2
              rw [hv_eq]
              simp only [φ', ↓reduceIte, Equiv.Perm.mul_apply]
              rw [← hdet x hx ⟨e.1, h1S |> fun _ => he1C⟩ h1S]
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
            by simp [φ', hne_r, hφr],
            fun x hx v hv => ?_,
            fun d hd hdadj => ?_⟩
          · rcases mem_insert.mp hd with rfl | hdT
            · exact ⟨mem_insert_self _ _, mem_insert_of_mem h2S⟩
            · exact ⟨mem_insert_of_mem (hTS d hdT).1, mem_insert_of_mem (hTS d hdT).2⟩
          · rcases mem_insert.mp hv with hv1 | hvS
            · have hv_eq : v = ⟨e.1, he1C⟩ := Subtype.ext hv1
              rw [hv_eq]
              simp only [φ', ↓reduceIte, Equiv.Perm.mul_apply]
              rw [← hdet x hx ⟨e.2, he2C⟩ h2S]
              exact (Equiv.symm_apply_eq _).mpr (hx e he hadj he1C he2C).symm |>.symm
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
  obtain ⟨S, T, φ, hSC, _, hScard, hTA, _, hTcard, hφr, hdet, hTtriv⟩ :=
    hgrow C.card le_rfl (comps_nonempty hC)
  have hSCeq : S = C := Finset.eq_of_subset_of_card_le hSC (by omega)
  exact ⟨φ, hφr, fun x hx v => hdet x hx v (hSCeq ▸ v.property), T, hTA, hTcard, hTtriv⟩

lemma comp_card_sub_one_le_edges {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) :
    C.card - 1 ≤ (compEdges A C).card := by
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
  obtain ⟨_, _, _, T, hTA, hTcard, _⟩ := exists_tree_potential G (canonicalCover G 1) hA hC r hr
  have hle := card_le_card hTA
  omega

lemma compN_le {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) : compN G σ A C ≤ q := by
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
  obtain ⟨φ, hφr, hdet, _, _, _, _⟩ := exists_tree_potential G σ hA hC r hr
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
  obtain ⟨φ, hφr, hdet, _, _, _, _⟩ := exists_tree_potential G (canonicalCover G q) hA hC r hr
  -- Wait: on canonicalCover, every constant assignment matches all edges!
  -- Better: directly show `compN = q` since `x v = x r` for all `v ∈ C`!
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
          ((canonicalCover G q).trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) * 1))).card :=
    compN_eq_fixSet_of_tree G (canonicalCover G q) hA hC r hr (fun _ => 1) rfl (by
      intro x hx v; simpa using hconst x hx v)
  rw [h1]
  have hfix : fixSet ((compEdges A C).attach.image fun e =>
      (1 : Equiv.Perm (Lab q)).symm *
        ((canonicalCover G q).trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) * 1)) =
      Finset.univ := by
    ext c
    simp [fixSet, canonicalCover]
    intro _ _ _; rfl
  rw [hfix]
  simp [Lab]

lemma N_canonical {q : ℕ} {A : Finset (V × V)} (hA : A ⊆ edges G) :
    N G (canonicalCover G q) A = q ^ (comps A).card := by
  rw [N_eq_prod_compN]
  have hcongr : ∏ C ∈ comps A, compN G (canonicalCover G q) A C = ∏ _C ∈ comps A, q :=
    Finset.prod_congr rfl (fun C hC => compN_canonical G hA hC)
  rw [hcongr, Finset.prod_const]

/-- Chromatic polynomial identity: `chromCount G q = ∑ A ⊆ edges G, (-1)^|A| q^(comps A).card`. -/
theorem chromCount_eq_sum_powerset (q : ℕ) :
    (chromCount G q : ℝ) =
      ∑ A ∈ (edges G).powerset, (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card := by
  unfold chromCount
  rw [dpCount_eq_sum_powerset]
  apply Finset.sum_congr rfl
  intro A hA
  rw [N_canonical G (mem_powerset.mp hA)]
  simp

/-- Any component admitting a local gauge trivialization `ψ : V → Perm (Lab q)` on `C`
has `compN = q`. -/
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
        have hstep : σ.trans (adj_of_mem_edges G (hA h1)) (φ y (x ⟨r, hr⟩)) = φ z (x ⟨r, hr⟩) := by
          have := Equiv.Perm.ext_iff.mp ht (x ⟨r, hr⟩)
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at this
          have := congrArg (φ z) this
          simpa using this
        rw [← hm, ih hyC, hstep]
      · have hm := hx (z, y) (mem_filter.mpr ⟨h2, hzC⟩) (adj_of_mem_edges G (hA h2)) hzC hyC
        have ht := hφ_triv (z, y) (mem_filter.mpr ⟨h2, hzC⟩) (adj_of_mem_edges G (hA h2))
        have hstep : σ.trans (adj_of_mem_edges G (hA h2)) (φ z (x ⟨r, hr⟩)) = φ y (x ⟨r, hr⟩) := by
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
      (φ e.val.2).symm * (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) * φ e.val.1)) =
      Finset.univ := by
    ext c
    simp only [fixSet, mem_filter, mem_univ, true_and, iff_true]
    intro π hπ
    obtain ⟨⟨e, he⟩, _, rfl⟩ := mem_image.mp hπ
    rw [hφ_triv e he _]
    rfl
  rw [hfix]
  simp [Lab]

/-- Forest theorem: whenever `rank A = A.card`, `N G σ A = q ^ (comps A).card`. -/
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
    obtain ⟨φ, _, _, T, hTA, hTcard, hTtriv⟩ := exists_tree_potential G σ hA hC r hr
    have hTeq : T = compEdges A C :=
      Finset.eq_of_subset_of_card_le hTA (by rw [heq_each C hC]; omega)
    exact compN_eq_of_potential G σ hA hC φ (fun e he h => hTtriv e (hTeq ▸ he) h)
  rw [hcongr, Finset.prod_const]

/-! ## Section 6: Exact cyclic component formulas and asymptotic polynomial lemmas -/

/-- Exact count for any single component `C ∈ comps A` whose edges are a spanning tree plus
one closing edge `e₀` whose fundamental loop permutation is `γ`: `compN = q - moved γ`. -/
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
      (φ e.val.2).symm * (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) * φ e.val.1)) =
      fixSet {γ} := by
    ext c
    simp only [fixSet, mem_filter, mem_univ, true_and, mem_singleton, forall_eq]
    constructor
    · intro h
      obtain ⟨e, he, hadj, hγ⟩ := hex
      have hmem : γ ∈ (compEdges A C).attach.image fun d =>
          (φ d.val.2).symm * (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp d.property).1)) * φ d.val.1) := by
        refine mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, hγ⟩
      exact h γ hmem
    · intro hγ π hπ
      obtain ⟨⟨e, he⟩, _, rfl⟩ := mem_image.mp hπ
      rcases hloop e he (adj_of_mem_edges G (hA (mem_filter.mp he).1)) with h1 | h2
      · rw [h1]; rfl
      · rw [h2]; exact hγ
  rw [hfix]
  have hsum := fixSet_card_add_moved γ
  omega

/-- If `P` and `Q` are real polynomials agreeing on an infinite subset of `ℕ`, then `P = Q`. -/
lemma poly_eq_of_infinitely_many_nat {P Q : Polynomial ℝ}
    (hinf : ∀ M : ℕ, ∃ q ≥ M, P.eval (q : ℝ) = Q.eval (q : ℝ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let R : Finset ℝ := (P - Q).roots.toFinset
  have hfin : ∀ q : ℕ, P.eval (q : ℝ) = Q.eval (q : ℝ) → (q : ℝ) ∈ R := by
    intro q hq
    simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot,
      Polynomial.eval_sub, hq, sub_self]
  -- Pick `M` strictly above every root in `R`
  obtain ⟨M, hM⟩ := exists_nat_gt (R.sum (fun r => |r|))
  obtain ⟨q, hqM, hqeq⟩ := hinf M
  have hqR : (q : ℝ) ∈ R := hfin q hqeq
  have hle : |(q : ℝ)| ≤ R.sum (fun r => |r|) :=
    Finset.single_le_sum (f := fun r : ℝ => |r|) (fun _ _ => abs_nonneg _) hqR
  have hq_abs : |(q : ℝ)| = (q : ℝ) := abs_of_nonneg (Nat.cast_nonneg q)
  have hqM' : (M : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqM
  linarith

/-- Key polynomial degree bound: if `|P.eval q| ≤ C * q^k` on an infinite set of `q : ℕ`,
then `P.natDegree ≤ k`, and in particular `P.eval q` cannot grow like `c * q^(k+1)` (`c > 0`)
on another infinite set of `q : ℕ`! -/
lemma not_poly_of_two_asymptotics {f : ℕ → ℕ} {B : Polynomial ℝ} {k : ℕ}
    {C : ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ M : ℕ, ∃ q ≥ M, |(f q : ℝ) - B.eval (q : ℝ)| ≤ C * (q : ℝ) ^ k)
    (hhigh : ∀ M : ℕ, ∃ q ≥ M, c * (q : ℝ) ^ (k + 1) ≤ (f q : ℝ) - B.eval (q : ℝ)) :
    ¬ EventuallyPolynomial f := by
  rintro ⟨P, Q₀, hP⟩
  let D : Polynomial ℝ := P - B
  -- Every term of `D` above degree `k` must vanish, because `|D.eval q| ≤ C * q^k` infinitely often!
  have hdeg : D.natDegree ≤ k := by
    by_contra hgt
    have hd_ge : k + 1 ≤ D.natDegree := by omega
    have hlc : D.leadingCoeff ≠ 0 := by
      intro h0
      have hD0 : D = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
      rw [hD0, Polynomial.natDegree_zero] at hd_ge
      omega
    -- Bound lower-degree terms of `D.eval q` by `A * q^(d-1)` for `q ≥ 1`
    let d := D.natDegree
    let A : ℝ := ∑ i ∈ Finset.range d, |D.coeff i|
    have hlower : ∀ q : ℕ, 1 ≤ q →
        |D.leadingCoeff| * (q : ℝ) ^ d - A * (q : ℝ) ^ (d - 1) ≤ |D.eval (q : ℝ)| := by
      intro q hq1
      have hqpos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hdecomp : D.eval (q : ℝ) =
          D.leadingCoeff * (q : ℝ) ^ d + ∑ i ∈ Finset.range d, D.coeff i * (q : ℝ) ^ i := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
        rfl
      have htail : |∑ i ∈ Finset.range d, D.coeff i * (q : ℝ) ^ i| ≤ A * (q : ℝ) ^ (d - 1) := by
        calc |∑ i ∈ Finset.range d, D.coeff i * (q : ℝ) ^ i|
            ≤ ∑ i ∈ Finset.range d, |D.coeff i * (q : ℝ) ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range d, |D.coeff i| * (q : ℝ) ^ (d - 1) := by
            apply Finset.sum_le_sum
            intro i hi
            have hqi : |(q : ℝ) ^ i| = (q : ℝ) ^ i :=
              abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q) i)
            rw [abs_mul, hqi]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact pow_le_pow_right₀ hqpos (by have := Finset.mem_range.mp hi; omega)
          _ = A * (q : ℝ) ^ (d - 1) := by rw [← Finset.sum_mul]
      have htri := abs_sub_abs_le_abs_add (D.leadingCoeff * (q : ℝ) ^ d)
        (∑ i ∈ Finset.range d, D.coeff i * (q : ℝ) ^ i)
      have hqd : |(q : ℝ) ^ d| = (q : ℝ) ^ d :=
        abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q) d)
      rw [← hdecomp, abs_mul, hqd] at htri
      linarith
    have hlc_pos : 0 < |D.leadingCoeff| := abs_pos.mpr hlc
    -- Pick `M` large enough that `|lc| * q - A > max C 0`
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((A + max C 0 + 1) / |D.leadingCoeff|)
    let M : ℕ := max Q₀ (N0 + 2)
    obtain ⟨q, hqM, hqlow⟩ := hlow M
    have hqQ : q ≥ Q₀ := le_trans (le_max_left _ _) hqM
    have hq1 : 1 ≤ q := by omega
    have hqpos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hqbig : (A + max C 0 + 1) / |D.leadingCoeff| < (q : ℝ) := by
      have h1 : N0 + 2 ≤ q := le_trans (le_max_right _ _) hqM
      have h3 : (N0 : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : A + max C 0 + 1 < |D.leadingCoeff| * (q : ℝ) := by
      have := (div_lt_iff₀ hlc_pos).mp hqbig
      linarith
    have hev : (f q : ℝ) - B.eval (q : ℝ) = D.eval (q : ℝ) := by
      rw [hP q hqQ]; simp [D]
    rw [hev] at hqlow
    have hlb := hlower q hq1
    have hpow_le : (q : ℝ) ^ k ≤ (q : ℝ) ^ (d - 1) :=
      pow_le_pow_right₀ hqpos (by omega)
    have hpow_d : (q : ℝ) ^ d = (q : ℝ) * (q : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (d - 1) := pow_pos (by linarith) _
    have hC_le : C * (q : ℝ) ^ k ≤ max C 0 * (q : ℝ) ^ (d - 1) := by
      calc C * (q : ℝ) ^ k ≤ max C 0 * (q : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (by linarith) _)
        _ ≤ max C 0 * (q : ℝ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hpow_le (le_max_right C 0)
    rw [hpow_d] at hlb
    nlinarith
  -- Now `D.natDegree ≤ k`, so `|D.eval q| ≤ S * q^k`, contradicting `c * q^(k+1) ≤ D.eval q`!
  let S : ℝ := ∑ i ∈ Finset.range (k + 1), |D.coeff i|
  have hupper : ∀ q : ℕ, 1 ≤ q → D.eval (q : ℝ) ≤ S * (q : ℝ) ^ k := by
    intro q hq1
    have hqpos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have heq : D.eval (q : ℝ) = ∑ i ∈ Finset.range (k + 1), D.coeff i * (q : ℝ) ^ i := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    rw [heq]
    calc ∑ i ∈ Finset.range (k + 1), D.coeff i * (q : ℝ) ^ i
        ≤ ∑ i ∈ Finset.range (k + 1), |D.coeff i * (q : ℝ) ^ i| :=
          Finset.sum_le_sum (fun i _ => le_abs_self _)
      _ ≤ ∑ i ∈ Finset.range (k + 1), |D.coeff i| * (q : ℝ) ^ k := by
          apply Finset.sum_le_sum
          intro i hi
          have hqi : |(q : ℝ) ^ i| = (q : ℝ) ^ i :=
            abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q) i)
          rw [abs_mul, hqi]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hqpos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (abs_nonneg _)
      _ = S * (q : ℝ) ^ k := by rw [← Finset.sum_mul]
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((S + 1) / c)
  let M : ℕ := max Q₀ (N0 + 2)
  obtain ⟨q, hqM, hqhigh⟩ := hhigh M
  have hqQ : q ≥ Q₀ := le_trans (le_max_left _ _) hqM
  have hq1 : 1 ≤ q := by omega
  have hev : (f q : ℝ) - B.eval (q : ℝ) = D.eval (q : ℝ) := by
    rw [hP q hqQ]; simp [D]
  rw [hev] at hqhigh
  have hub := hupper q hq1
  have hqbig : (S + 1) / c < (q : ℝ) := by
    have h1 : N0 + 2 ≤ q := le_trans (le_max_right _ _) hqM
    have h3 : (N0 : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast h1
    linarith
  have hmul : S + 1 < c * (q : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp hqbig
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  have hpow_succ : (q : ℝ) ^ (k + 1) = (q : ℝ) * (q : ℝ) ^ k := by rw [pow_succ']
  rw [hpow_succ] at hqhigh
  nlinarith

/-- Eventual ordering of a finite nonempty list of real polynomials: one polynomial eventually
achieves the minimum at all sufficiently large `q : ℕ`. -/
lemma eventually_min_poly_list (Ps : List (Polynomial ℝ)) (hne : Ps ≠ []) :
    ∃ P ∈ Ps, ∃ Q₀ : ℕ, ∀ q ≥ Q₀, ∀ Q ∈ Ps, P.eval (q : ℝ) ≤ Q.eval (q : ℝ) := by
  have hpair : ∀ P Q : Polynomial ℝ,
      ∃ Q₀ : ℕ, (∀ q ≥ Q₀, P.eval (q : ℝ) ≤ Q.eval (q : ℝ)) ∨
                (∀ q ≥ Q₀, Q.eval (q : ℝ) ≤ P.eval (q : ℝ)) := by
    intro P Q
    by_cases h0 : Q - P = 0
    · refine ⟨0, Or.inl fun q _ => ?_⟩
      have heq : Q = P := sub_eq_zero.mp h0
      rw [heq]
    · let D := Q - P
      let d := D.natDegree
      let A : ℝ := ∑ i ∈ Finset.range d, |D.coeff i|
      have hlc : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
      have hlc_pos : 0 < |D.leadingCoeff| := abs_pos.mpr hlc
      obtain ⟨N0, hN0⟩ := exists_nat_gt ((A + 1) / |D.leadingCoeff|)
      let Q₀ : ℕ := N0 + 2
      have hsign : ∀ q ≥ Q₀,
          (0 < D.leadingCoeff → 0 ≤ D.eval (q : ℝ)) ∧
          (D.leadingCoeff < 0 → D.eval (q : ℝ) ≤ 0) := by
        intro q hq
        have hqpos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        have hdecomp : D.eval (q : ℝ) =
            D.leadingCoeff * (q : ℝ) ^ d + ∑ i ∈ Finset.range d, D.coeff i * (q : ℝ) ^ i := by
          rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
          rfl
        have htail : |∑ i ∈ Finset.range d, D.coeff i * (q : ℝ) ^ i| ≤ A * (q : ℝ) ^ (d - 1) := by
          calc |∑ i ∈ Finset.range d, D.coeff i * (q : ℝ) ^ i|
              ≤ ∑ i ∈ Finset.range d, |D.coeff i * (q : ℝ) ^ i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.range d, |D.coeff i| * (q : ℝ) ^ (d - 1) := by
              apply Finset.sum_le_sum
              intro i hi
              have hqi : |(q : ℝ) ^ i| = (q : ℝ) ^ i :=
                abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q) i)
              rw [abs_mul, hqi]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hqpos (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)
            _ = A * (q : ℝ) ^ (d - 1) := by rw [← Finset.sum_mul]
        have hqbig : A + 1 < |D.leadingCoeff| * (q : ℝ) := by
          have h1 : (A + 1) / |D.leadingCoeff| < (q : ℝ) := by
            have h3 : (N0 : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast hq
            linarith
          rw [mul_comm]
          exact (div_lt_iff₀ hlc_pos).mp h1
        rcases eq_or_ne d 0 with hd0 | hdne
        · have hA0 : A = 0 := by simp [A, hd0]
          have hsum0 : ∑ i ∈ Finset.range d, D.coeff i * (q : ℝ) ^ i = 0 := by simp [hd0]
          rw [hdecomp, hsum0, add_zero, hd0, pow_zero, mul_one]
          exact ⟨fun h => h.le, fun h => h.le⟩
        · have hpow_d : (q : ℝ) ^ d = (q : ℝ) * (q : ℝ) ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
          have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (d - 1) := pow_pos (by linarith) _
          have htail_bounds := abs_le.mp htail
          rw [hdecomp, hpow_d]
          constructor
          · intro hpos
            rw [abs_of_pos hpos] at hqbig
            nlinarith
          · intro hneg
            rw [abs_of_neg hneg] at hqbig
            nlinarith
      refine ⟨Q₀, ?_⟩
      rcases lt_or_gt_of_ne hlc with hneg | hpos
      · right; intro q hq
        have := (hsign q hq).2 hneg
        simp only [D, Polynomial.eval_sub] at this
        linarith
      · left; intro q hq
        have := (hsign q hq).1 hpos
        simp only [D, Polynomial.eval_sub] at this
        linarith
  induction Ps with
  | nil => exact False.elim (hne rfl)
  | cons P rest ih =>
    cases rest with
    | nil => exact ⟨P, by simp, 0, fun _ _ Q hQ => by simp at hQ; rw [hQ]⟩
    | cons P2 tail =>
      obtain ⟨Pm, hPm, Q1, hQ1⟩ := ih (by simp)
      obtain ⟨Q2, hord⟩ := hpair P Pm
      rcases hord with hle | hge
      · refine ⟨P, by simp, max Q1 Q2, fun q hq Q hQ => ?_⟩
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact le_rfl
        · exact (hle q (le_trans (le_max_right _ _) hq)).trans
            (hQ1 q (le_trans (le_max_left _ _) hq) Q hQr)
      · refine ⟨Pm, List.mem_cons_of_mem P hPm, max Q1 Q2, fun q hq Q hQ => ?_⟩
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact hge q (le_trans (le_max_right _ _) hq)
        · exact hQ1 q (le_trans (le_max_left _ _) hq) Q hQr

end GraphSetup2

end
end DPUndecidability

