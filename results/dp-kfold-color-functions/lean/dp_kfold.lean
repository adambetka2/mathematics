module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify

/-!
# $k$-Fold DP Color Functions: Extremal Covers, Holonomy Defect, and Non-Polynomiality

This self-contained module develops the theory of $k$-fold (multiple) DP color functions
$P_{\mathrm{DP}, k}(G, m)$ (`(m:k)`-DP colorings) for all multiplicities $k \ge 1$, extending
extremal-cover, gauge-frame, and holonomy-defect theory from classical $1$-fold DP coloring
to arbitrary $k \ge 1$.
-/

@[expose] public section
set_option autoImplicit false

namespace DPKFold

open Finset
open scoped Classical

/-! ## Section 1: Core $k$-Fold DP Cover Theory -/

/-- A finite simple undirected loopless graph on vertex type `V`. -/
@[ext]
structure FinGraph (V : Type*) where
  /-- Adjacency relation. -/
  Adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : ∀ ⦃u v : V⦄, Adj u v → Adj v u
  /-- Adjacency is irreflexive. -/
  loopless : ∀ u : V, ¬ Adj u u

namespace FinGraph

variable {V W : Type*}

lemma adj_comm (G : FinGraph V) (u v : V) : G.Adj u v ↔ G.Adj v u :=
  ⟨fun h => G.symm h, fun h => G.symm h⟩

lemma ne_of_adj (G : FinGraph V) {u v : V} (h : G.Adj u v) : u ≠ v := by
  rintro rfl
  exact G.loopless u h

/-- Transport a graph along a bijection `e : V ≃ W`. -/
def mapEquiv (G : FinGraph V) (e : V ≃ W) : FinGraph W where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm _ _ h := G.symm h
  loopless x := G.loopless (e.symm x)

/-- Graph isomorphism between `G : FinGraph V` and `H : FinGraph W`. -/
structure Iso (G : FinGraph V) (H : FinGraph W) where
  toEquiv : V ≃ W
  map_adj_iff : ∀ u v, H.Adj (toEquiv u) (toEquiv v) ↔ G.Adj u v

/-- Every bijection yields an isomorphism onto `G.mapEquiv e`. -/
def isoMapEquiv (G : FinGraph V) (e : V ≃ W) : Iso G (G.mapEquiv e) where
  toEquiv := e
  map_adj_iff u v := by simp [mapEquiv]

end FinGraph

/-- A full $m$-fold DP cover on `G`: each oriented edge `(u, v)` carries a permutation
`perm u v : Equiv.Perm (Fin m)` with `perm v u = (perm u v).symm`. -/
structure Cover {V : Type*} (G : FinGraph V) (m : ℕ) where
  perm : V → V → Equiv.Perm (Fin m)
  symm_inv : ∀ ⦃u v : V⦄, G.Adj u v → perm v u = (perm u v).symm

/-- The canonical (identity) $m$-fold cover of `G`. -/
def canonicalCover {V : Type*} (G : FinGraph V) (m : ℕ) : Cover G m where
  perm _ _ := 1
  symm_inv _ _ _ := rfl

/-- A partial $m$-fold DP cover on `G`: each adjacent pair `(u, v)` carries an injective
partial matching relation `matchRel u v : Fin m → Fin m → Prop`. -/
structure PartialCover {V : Type*} (G : FinGraph V) (m : ℕ) where
  matchRel : V → V → Fin m → Fin m → Prop
  symm_rel : ∀ ⦃u v : V⦄, G.Adj u v → ∀ a b, matchRel u v a b ↔ matchRel v u b a
  right_unique : ∀ ⦃u v : V⦄, G.Adj u v → ∀ a b₁ b₂,
    matchRel u v a b₁ → matchRel u v a b₂ → b₁ = b₂

lemma PartialCover.left_unique {V : Type*} {G : FinGraph V} {m : ℕ}
    (π : PartialCover G m) {u v : V} (h : G.Adj u v) {a₁ a₂ b : Fin m}
    (h₁ : π.matchRel u v a₁ b) (h₂ : π.matchRel u v a₂ b) : a₁ = a₂ := by
  have hvu := G.symm h
  exact π.right_unique hvu b a₁ a₂ ((π.symm_rel h a₁ b).mp h₁) ((π.symm_rel h a₂ b).mp h₂)

/-- A $k$-element subset of `Fin m`. -/
abbrev KSet (m k : ℕ) := {S : Finset (Fin m) // S.card = k}

/-- A $k$-fold color assignment assigning a $k$-subset of `Fin m` to each vertex. -/
abbrev KAssign (V : Type*) (m k : ℕ) := V → KSet m k

/-- Properness of a $k$-fold assignment `c` with respect to a full cover `σ`. -/
def ProperK {V : Type*} (G : FinGraph V) {m k : ℕ} (σ : Cover G m) (c : KAssign V m k) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → Disjoint ((c u).1.image (σ.perm u v)) (c v).1

lemma properK_iff {V : Type*} (G : FinGraph V) {m k : ℕ} (σ : Cover G m) (c : KAssign V m k) :
    ProperK G σ c ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∀ a ∈ (c u).1, σ.perm u v a ∉ (c v).1 := by
  constructor
  · intro h u v huv a ha hb
    exact Finset.disjoint_left.mp (h huv) (Finset.mem_image_of_mem _ ha) hb
  · intro h u v huv
    rw [Finset.disjoint_left]
    intro b hb hb'
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact h huv a ha hb'

/-- Number of proper $k$-fold colorings for a full cover `σ`. -/
noncomputable def dpKCount {V : Type*} [Fintype V] (G : FinGraph V) {m : ℕ}
    (σ : Cover G m) (k : ℕ) : ℕ :=
  Fintype.card {c : KAssign V m k // ProperK G σ c}

/-- The $k$-fold chromatic polynomial value $P_k(G, m)$ (count for the canonical cover). -/
noncomputable def chromKCount {V : Type*} [Fintype V] (G : FinGraph V) (m k : ℕ) : ℕ :=
  dpKCount G (canonicalCover G m) k

/-- The $k$-fold DP color function $P_{\mathrm{DP}, k}(G, m) = \min_\sigma Z_k(G, \sigma)$. -/
noncomputable def dpKMin {V : Type*} [Fintype V] (G : FinGraph V) (m k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ σ : Cover G m, dpKCount G σ k = n}

lemma dpKMin_le {V : Type*} [Fintype V] (G : FinGraph V) {m : ℕ} (σ : Cover G m) (k : ℕ) :
    dpKMin G m k ≤ dpKCount G σ k :=
  Nat.sInf_le ⟨σ, rfl⟩

lemma dpKMin_exists {V : Type*} [Fintype V] (G : FinGraph V) (m k : ℕ) :
    ∃ σ : Cover G m, dpKCount G σ k = dpKMin G m k :=
  Nat.sInf_mem (s := {n : ℕ | ∃ σ : Cover G m, dpKCount G σ k = n}) ⟨_, canonicalCover G m, rfl⟩

lemma dpKMin_le_chromKCount {V : Type*} [Fintype V] (G : FinGraph V) (m k : ℕ) :
    dpKMin G m k ≤ chromKCount G m k :=
  dpKMin_le G (canonicalCover G m) k

/-- Properness of a $k$-fold assignment with respect to a partial cover `π`. -/
def ProperKPartial {V : Type*} (G : FinGraph V) {m k : ℕ} (π : PartialCover G m)
    (c : KAssign V m k) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ a ∈ (c u).1, ∀ b ∈ (c v).1, ¬ π.matchRel u v a b

/-- Number of proper $k$-fold colorings for a partial cover `π`. -/
noncomputable def dpKCountPartial {V : Type*} [Fintype V] (G : FinGraph V) {m : ℕ}
    (π : PartialCover G m) (k : ℕ) : ℕ :=
  Fintype.card {c : KAssign V m k // ProperKPartial G π c}

/-- Minimum $k$-fold coloring count over all partial $m$-fold covers. -/
noncomputable def dpKMinPartial {V : Type*} [Fintype V] (G : FinGraph V) (m k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ π : PartialCover G m, dpKCountPartial G π k = n}

/-- Embed a full cover as a partial cover. -/
def Cover.toPartial {V : Type*} {G : FinGraph V} {m : ℕ} (σ : Cover G m) : PartialCover G m where
  matchRel u v a b := σ.perm u v a = b
  symm_rel u v huv a b := by
    rw [σ.symm_inv huv]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
           fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  right_unique _ _ _ _ _ _ h₁ h₂ := h₁.symm.trans h₂

/-- Extend any partial bijection relation on `Fin m` to a full permutation of `Fin m`. -/
noncomputable def extendPartialPerm {m : ℕ} (R : Fin m → Fin m → Prop)
    (hR_right : ∀ a b₁ b₂, R a b₁ → R a b₂ → b₁ = b₂)
    (hR_left : ∀ a₁ a₂ b, R a₁ b → R a₂ b → a₁ = a₂) :
    {p : Equiv.Perm (Fin m) // ∀ a b, R a b → p a = b} := by
  let dom : Finset (Fin m) := univ.filter (fun a => ∃ b, R a b)
  let cod : Finset (Fin m) := univ.filter (fun b => ∃ a, R a b)
  let fDom : {a // a ∈ dom} → {b // b ∈ cod} := fun ⟨a, ha⟩ =>
    let hb : ∃ b, R a b := (mem_filter.mp ha).2
    ⟨Classical.choose hb, mem_filter.mpr ⟨mem_univ _, a, Classical.choose_spec hb⟩⟩
  have hfDom_bij : Function.Bijective fDom := by
    constructor
    · rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ h
      have h1 := Classical.choose_spec (mem_filter.mp ha₁).2
      have h2 := Classical.choose_spec (mem_filter.mp ha₂).2
      have hval : Classical.choose (mem_filter.mp ha₁).2 =
          Classical.choose (mem_filter.mp ha₂).2 := congrArg Subtype.val h
      rw [hval] at h1
      exact Subtype.ext (hR_left a₁ a₂ _ h1 h2)
    · rintro ⟨b, hb⟩
      obtain ⟨a, hab⟩ := (mem_filter.mp hb).2
      have ha : a ∈ dom := mem_filter.mpr ⟨mem_univ _, b, hab⟩
      refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
      exact hR_right a _ b (Classical.choose_spec (mem_filter.mp ha).2) hab
  let eDom : {a // a ∈ dom} ≃ {b // b ∈ cod} := Equiv.ofBijective fDom hfDom_bij
  have hcard : dom.card = cod.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr eDom
  have hcompl_card : (univ \ dom).card = (univ \ cod).card := by
    rw [card_sdiff_of_subset (subset_univ dom), card_sdiff_of_subset (subset_univ cod), hcard]
  have hcompl_fintype : Fintype.card {a // a ∉ dom} = Fintype.card {b // b ∉ cod} := by
    have h1 : Fintype.card {a // a ∉ dom} = (univ \ dom).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        (Equiv.subtypeEquivRight (fun a => by simp [Finset.mem_sdiff]))
    have h2 : Fintype.card {b // b ∉ cod} = (univ \ cod).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        (Equiv.subtypeEquivRight (fun b => by simp [Finset.mem_sdiff]))
    rw [h1, h2, hcompl_card]
  let eCompl : {a // a ∉ dom} ≃ {b // b ∉ cod} := Fintype.equivOfCardEq hcompl_fintype
  let p : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ dom)).symm.trans ((Equiv.sumCongr eDom eCompl).trans (Equiv.sumCompl (· ∈ cod)))
  refine ⟨p, fun a b hab => ?_⟩
  have ha : a ∈ dom := mem_filter.mpr ⟨mem_univ _, b, hab⟩
  have hp : p a = (fDom ⟨a, ha⟩).1 := by
    simp [p, eDom, Equiv.sumCompl_symm_apply_of_pos ha]
  rw [hp]
  exact hR_right a _ b (Classical.choose_spec (mem_filter.mp ha).2) hab

/-- Partial $m$-fold covers minimize to the exact same value as full $m$-fold covers. -/
theorem dpKMinPartial_eq_dpKMin {V : Type*} [Fintype V] (G : FinGraph V) (m k : ℕ) :
    dpKMinPartial G m k = dpKMin G m k := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := dpKMin_exists G m k
    rw [← hσ]
    have hEq : dpKCountPartial G σ.toPartial k = dpKCount G σ k := by
      unfold dpKCountPartial dpKCount
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun c => ?_)
      rw [properK_iff]
      constructor
      · intro h u v huv a ha hb
        exact h huv a ha (σ.perm u v a) hb rfl
      · intro h u v huv a ha b hb hrel
        subst hrel
        exact h huv a ha hb
    rw [← hEq]
    exact Nat.sInf_le ⟨σ.toPartial, rfl⟩
  · have hne : {n : ℕ | ∃ π : PartialCover G m, dpKCountPartial G π k = n}.Nonempty :=
      ⟨_, (canonicalCover G m).toPartial, rfl⟩
    obtain ⟨π, hπ⟩ := Nat.sInf_mem hne
    change dpKMin G m k ≤ sInf {n : ℕ | ∃ π : PartialCover G m, dpKCountPartial G π k = n}
    rw [← hπ]
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let extPerm : ∀ u v : V, Equiv.Perm (Fin m) := fun u v =>
      if h : G.Adj u v then
        if eV u < eV v then
          (extendPartialPerm (π.matchRel u v)
            (fun a b₁ b₂ => π.right_unique h a b₁ b₂)
            (fun a₁ a₂ b => π.left_unique h)).1
        else
          ((extendPartialPerm (π.matchRel v u)
            (fun a b₁ b₂ => π.right_unique (G.symm h) a b₁ b₂)
            (fun a₁ a₂ b => π.left_unique (G.symm h))).1).symm
      else 1
    let σ : Cover G m := {
      perm := extPerm
      symm_inv := by
        intro u v huv
        have hvu := G.symm huv
        have hne_uv : eV u ≠ eV v := fun h => G.ne_of_adj huv (eV.injective h)
        by_cases hlt : eV u < eV v
        · have hnot : ¬ eV v < eV u := not_lt.mpr hlt.le
          simp [extPerm, huv, hvu, hlt, hnot]
        · have hgt : eV v < eV u := lt_of_le_of_ne (not_lt.mp hlt) hne_uv.symm
          simp [extPerm, huv, hvu, hlt, hgt]
    }
    have hle : dpKCount G σ k ≤ dpKCountPartial G π k := by
      unfold dpKCount dpKCountPartial
      refine Fintype.card_le_of_injective
        (fun x : {c : KAssign V m k // ProperK G σ c} => (⟨x.1, ?_⟩ : {c : KAssign V m k // ProperKPartial G π c}))
        (by intro x y h; exact Subtype.ext (Subtype.mk.inj h))
      intro u v huv a ha b hb hrel
      have hprop := (properK_iff G σ x.1).mp x.2 huv a ha
      have hmatch : σ.perm u v a = b := by
        have hvu := G.symm huv
        have hne_uv : eV u ≠ eV v := fun h => G.ne_of_adj huv (eV.injective h)
        by_cases hlt : eV u < eV v
        · simp only [σ, extPerm, dite_eq_left huv, ite_eq_left hlt]
          exact (extendPartialPerm (π.matchRel u v)
            (fun a b₁ b₂ => π.right_unique huv a b₁ b₂)
            (fun a₁ a₂ b => π.left_unique huv)).2 a b hrel
        · have hgt : eV v < eV u := lt_of_le_of_ne (not_lt.mp hlt) hne_uv.symm
          simp only [σ, extPerm, dite_eq_left huv, ite_eq_right hlt]
          rw [Equiv.symm_apply_eq]
          exact ((extendPartialPerm (π.matchRel v u)
            (fun a b₁ b₂ => π.right_unique hvu a b₁ b₂)
            (fun a₁ a₂ b => π.left_unique hvu)).2 b a ((π.symm_rel huv a b).mp hrel)).symm
      rw [hmatch] at hprop
      exact hprop hb
    exact (dpKMin_le G σ k).trans hle

/-- Vertex gauge transformation of a full cover `σ` by `g : V → Equiv.Perm (Fin m)`:
`(gaugeTransform σ g).perm u v = (g v).symm * σ.perm u v * g u`. -/
def gaugeTransform {V : Type*} {G : FinGraph V} {m : ℕ}
    (σ : Cover G m) (g : V → Equiv.Perm (Fin m)) : Cover G m where
  perm u v := (g v).symm * σ.perm u v * g u
  symm_inv u v huv := by
    rw [σ.symm_inv huv]
    change (g u)⁻¹ * (σ.perm u v)⁻¹ * g v = ((g v)⁻¹ * σ.perm u v * g u)⁻¹
    simp [mul_assoc]

/-- Exact invariance of `dpKCount` under vertex gauge transformations. -/
theorem dpKCount_gaugeTransform {V : Type*} [Fintype V] (G : FinGraph V) {m : ℕ}
    (σ : Cover G m) (g : V → Equiv.Perm (Fin m)) (k : ℕ) :
    dpKCount G (gaugeTransform σ g) k = dpKCount G σ k := by
  unfold dpKCount
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨c, hc⟩ =>
        ⟨fun v => ⟨(c v).1.image (g v), by
            rw [Finset.card_image_of_injective _ (g v).injective, (c v).2]⟩, ?_⟩
      invFun := fun ⟨c, hc⟩ =>
        ⟨fun v => ⟨(c v).1.image (g v).symm, by
            rw [Finset.card_image_of_injective _ (g v).symm.injective, (c v).2]⟩, ?_⟩
      left_inv := fun ⟨c, _⟩ => by
        apply Subtype.ext; funext v; apply Subtype.ext
        ext a; simp
      right_inv := fun ⟨c, _⟩ => by
        apply Subtype.ext; funext v; apply Subtype.ext
        ext a; simp }
  · rw [properK_iff] at hc ⊢
    intro u v huv a ha hb
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', hEq⟩
    have h' : (gaugeTransform σ g).perm u v a' = b' := by
      simp only [gaugeTransform, Equiv.Perm.mul_apply]
      rw [← hEq, Equiv.symm_apply_apply]
    exact hc huv a' ha' (h' ▸ hb')
  · rw [properK_iff] at hc ⊢
    intro u v huv a ha hb
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', hEq⟩
    have h1 : σ.perm u v a' = b' := by
      have h2 := congrArg (g v) hEq
      have h3 : σ.perm u v a' = b' := by
        simpa [gaugeTransform, Equiv.Perm.mul_apply] using h2.symm
      exact h3
    exact hc huv a' ha' (h1 ▸ hb')

/-- Transport a cover backwards along a graph isomorphism `φ : G.Iso H`. -/
def Cover.pullback {V W : Type*} {G : FinGraph V} {H : FinGraph W} {m : ℕ}
    (φ : G.Iso H) (σ : Cover H m) : Cover G m where
  perm u v := σ.perm (φ.toEquiv u) (φ.toEquiv v)
  symm_inv u v huv := σ.symm_inv ((φ.map_adj_iff u v).mpr huv)

/-- Transport a cover forwards along a graph isomorphism `φ : G.Iso H`. -/
def Cover.pushforward {V W : Type*} {G : FinGraph V} {H : FinGraph W} {m : ℕ}
    (φ : G.Iso H) (σ : Cover G m) : Cover H m where
  perm x y := σ.perm (φ.toEquiv.symm x) (φ.toEquiv.symm y)
  symm_inv x y hxy := by
    apply σ.symm_inv
    rw [← φ.map_adj_iff]
    simpa using hxy

theorem dpKCount_iso_pullback {V W : Type*} [Fintype V] [Fintype W]
    {G : FinGraph V} {H : FinGraph W} (φ : G.Iso H) {m : ℕ} (σ : Cover H m) (k : ℕ) :
    dpKCount G (σ.pullback φ) k = dpKCount H σ k := by
  unfold dpKCount
  refine Fintype.card_congr
    { toFun := fun ⟨c, hc⟩ => ⟨fun w => c (φ.toEquiv.symm w), by
        rw [properK_iff] at hc ⊢
        intro x y hxy a ha hb
        have h' : G.Adj (φ.toEquiv.symm x) (φ.toEquiv.symm y) := by
          rw [← φ.map_adj_iff]; simpa using hxy
        have hstep := hc h' a ha
        simp only [Cover.pullback, Equiv.apply_symm_apply] at hstep
        exact hstep hb⟩
      invFun := fun ⟨c, hc⟩ => ⟨fun v => c (φ.toEquiv v), by
        rw [properK_iff] at hc ⊢
        intro u v huv a ha hb
        exact hc ((φ.map_adj_iff u v).mpr huv) a ha hb⟩
      left_inv := fun ⟨c, _⟩ => by apply Subtype.ext; funext v; simp
      right_inv := fun ⟨c, _⟩ => by apply Subtype.ext; funext w; simp }

theorem chromKCount_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : FinGraph V} {H : FinGraph W} (φ : G.Iso H) (m k : ℕ) :
    chromKCount G m k = chromKCount H m k :=
  dpKCount_iso_pullback φ (canonicalCover H m) k

theorem dpKMin_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : FinGraph V} {H : FinGraph W} (φ : G.Iso H) (m k : ℕ) :
    dpKMin G m k = dpKMin H m k := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := dpKMin_exists H m k
    rw [← hσ, ← dpKCount_iso_pullback φ σ k]
    exact dpKMin_le G (σ.pullback φ) k
  · obtain ⟨σ, hσ⟩ := dpKMin_exists G m k
    rw [← hσ]
    have hEq : dpKCount G σ k = dpKCount H (σ.pushforward φ) k := by
      have hpb : (σ.pushforward φ).pullback φ = σ := by
        cases σ; simp [Cover.pushforward, Cover.pullback]
      rw [← dpKCount_iso_pullback φ (σ.pushforward φ) k, hpb]
    rw [hEq]
    exact dpKMin_le H (σ.pushforward φ) k

/-- Classical 1-fold proper DP coloring. -/
def Proper1 {V : Type*} (G : FinGraph V) {m : ℕ} (σ : Cover G m) (f : V → Fin m) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → σ.perm u v (f u) ≠ f v

/-- Classical 1-fold DP coloring count. -/
noncomputable def dpCount {V : Type*} [Fintype V] (G : FinGraph V) {m : ℕ}
    (σ : Cover G m) : ℕ :=
  Fintype.card {f : V → Fin m // Proper1 G σ f}

/-- Classical 1-fold DP color function $P_{\mathrm{DP}}(G, m)$. -/
noncomputable def dpMin {V : Type*} [Fintype V] (G : FinGraph V) (m : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ σ : Cover G m, dpCount G σ = n}

/-- Exact equivalence between 1-fold `dpKCount` and classical `dpCount`. -/
theorem dpKCount_one_eq_dpCount {V : Type*} [Fintype V] (G : FinGraph V) {m : ℕ}
    (σ : Cover G m) : dpKCount G σ 1 = dpCount G σ := by
  unfold dpKCount dpCount
  refine Fintype.card_congr
    { toFun := fun ⟨c, hc⟩ =>
        ⟨fun v => Classical.choose (Finset.card_eq_one.mp (c v).2), by
          intro u v huv heq
          set a := Classical.choose (Finset.card_eq_one.mp (c u).2)
          set b := Classical.choose (Finset.card_eq_one.mp (c v).2)
          have hu : (c u).1 = {a} := Classical.choose_spec (Finset.card_eq_one.mp (c u).2)
          have hv : (c v).1 = {b} := Classical.choose_spec (Finset.card_eq_one.mp (c v).2)
          have hmem_u : a ∈ (c u).1 := by rw [hu]; exact Finset.mem_singleton_self a
          have hmem_v : b ∈ (c v).1 := by rw [hv]; exact Finset.mem_singleton_self b
          exact (properK_iff G σ c).mp hc huv a hmem_u (heq ▸ hmem_v)⟩
      invFun := fun ⟨f, hf⟩ =>
        ⟨fun v => ⟨{f v}, Finset.card_singleton _⟩, by
          rw [properK_iff]
          intro u v huv a ha hb
          rw [Finset.mem_singleton] at ha hb
          subst ha
          exact hf huv hb⟩
      left_inv := fun ⟨c, _⟩ => by
        apply Subtype.ext; funext v; apply Subtype.ext
        exact (Classical.choose_spec (Finset.card_eq_one.mp (c v).2)).symm
      right_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext; funext v
        have h := Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton (f v)))
        exact (Finset.singleton_injective h).symm }

/-- Exact equality of $1$-fold DP color function and classical DP color function. -/
theorem dpKMin_one_eq_dpMin {V : Type*} [Fintype V] (G : FinGraph V) (m : ℕ) :
    dpKMin G m 1 = dpMin G m := by
  unfold dpKMin dpMin
  congr 1; ext n
  simp [dpKCount_one_eq_dpCount]

/-! ## Section 2: Acyclic Graphs, Forests, and Trees -/

/-- `G` is acyclic (a forest) if it has no simple cycle of length $\ge 3$. -/
def IsAcyclic {V : Type*} (G : FinGraph V) : Prop :=
  ∀ (L : ℕ) (hL : 3 ≤ L) (v : Fin L → V), Function.Injective v →
    ¬ (∀ i : Fin L, G.Adj (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩))

/-- `G` is connected if `V` is nonempty and any two vertices are connected by a path. -/
def IsConnected {V : Type*} (G : FinGraph V) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen G.Adj u v

/-- `G` is a tree if it is acyclic and connected. -/
def IsTree {V : Type*} (G : FinGraph V) : Prop :=
  IsAcyclic G ∧ IsConnected G

/-- A list of vertices forms a walk in `G` when consecutive entries are adjacent. -/
def IsWalk {V : Type*} (G : FinGraph V) (p : List V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < p.length), G.Adj (p[i]'(by omega)) (p[i + 1]'hi)

lemma isWalk_singleton {V : Type*} (G : FinGraph V) (u : V) : IsWalk G [u] := by
  intro i hi; simp at hi

lemma isWalk_cons {V : Type*} {G : FinGraph V} {w u : V} {rest : List V}
    (h1 : G.Adj w u) (h2 : IsWalk G (u :: rest)) : IsWalk G (w :: u :: rest) := by
  intro i hi
  cases i with
  | zero => exact h1
  | succ j => exact h2 j (by simpa using hi)

/-- Every nonempty finite subset `S` of an acyclic graph has a vertex with at most one neighbor in `S`. -/
lemma acyclic_exists_leaf {V : Type*} [DecidableEq V] (G : FinGraph V) (hA : IsAcyclic G)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ 1 := by
  have hP : ∃ n, ∃ p : List V, p.length = n ∧ 1 ≤ p.length ∧ p.Nodup ∧
      IsWalk G p ∧ ∀ x ∈ p, x ∈ S := by
    obtain ⟨u, hu⟩ := hS
    exact ⟨1, [u], rfl, le_rfl, List.nodup_singleton u, isWalk_singleton G u, by simp [hu]⟩
  have hBdd : ∀ n, (∃ p : List V, p.length = n ∧ 1 ≤ p.length ∧ p.Nodup ∧
      IsWalk G p ∧ ∀ x ∈ p, x ∈ S) → n ≤ S.card := by
    rintro n ⟨p, rfl, _, hnd, _, hsub⟩
    have hle : p.toFinset.card ≤ S.card :=
      Finset.card_le_card (fun x hx => hsub x (List.mem_toFinset.mp hx))
    rwa [List.toFinset_card_of_nodup hnd] at hle
  let lens : Finset ℕ := (Finset.range (S.card + 1)).filter fun n =>
    ∃ p : List V, p.length = n ∧ 1 ≤ p.length ∧ p.Nodup ∧ IsWalk G p ∧ ∀ x ∈ p, x ∈ S
  have hlens_ne : lens.Nonempty := by
    obtain ⟨n, hn⟩ := hP
    exact ⟨n, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hBdd n hn)), hn⟩⟩
  let mLen := lens.max' hlens_ne
  have hm_mem : mLen ∈ lens := Finset.max'_mem lens hlens_ne
  obtain ⟨p, hplen, hp1, hnd, hch, hsub⟩ := (mem_filter.mp hm_mem).2
  cases p with
  | nil => simp at hp1
  | cons u rest =>
    have huS : u ∈ S := hsub u (by simp)
    refine ⟨u, huS, ?_⟩
    have hNbr_mem : ∀ w ∈ S, G.Adj u w → w ∈ u :: rest := by
      intro w hwS huw
      by_contra hnot
      let p' : List V := w :: u :: rest
      have hp'_len : p'.length = mLen + 1 := by simp [p', hplen]
      have hp'_nd : p'.Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
      have hp'_ch : IsWalk G p' := isWalk_cons (G.symm huw) hch
      have hp'_sub : ∀ x ∈ p', x ∈ S := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hwS
        · exact hsub x hx'
      have hgt : mLen + 1 ∈ lens := by
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hBdd (mLen + 1) ?_)), ?_⟩
        · exact ⟨p', hp'_len, by omega, hp'_nd, hp'_ch, hp'_sub⟩
        · exact ⟨p', hp'_len, by omega, hp'_nd, hp'_ch, hp'_sub⟩
      have hle_max := Finset.le_max' lens (mLen + 1) hgt
      omega
    cases rest with
    | nil =>
      have hemp : S.filter (G.Adj u) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hwS, huw⟩ := mem_filter.mp hw
        have hmem := hNbr_mem w hwS huw
        simp only [List.mem_singleton] at hmem
        exact G.loopless u (hmem ▸ huw)
      simp [hemp]
    | cons u1 tail =>
      have hsub_sing : S.filter (G.Adj u) ⊆ {u1} := by
        intro w hw
        obtain ⟨hwS, huw⟩ := mem_filter.mp hw
        have hmem := hNbr_mem w hwS huw
        simp only [List.mem_cons] at hmem
        rcases hmem with hwu | hwu1 | htail
        · exact absurd (hwu ▸ huw) (G.loopless w)
        · exact hwu1 ▸ Finset.mem_singleton_self u1
        · obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp htail
          let L := j + 3
          let lst := u :: u1 :: tail
          let cyc : Fin L → V := fun i =>
            lst[i.val]'(by
              have : i.val < L := i.isLt
              simp only [lst, List.length_cons]
              omega)
          have hcyc_inj : Function.Injective cyc := by
            intro a b hab
            have := (List.Nodup.getElem_inj_iff hnd).mp hab
            exact Fin.ext this
          exfalso
          apply hA L (by omega) cyc hcyc_inj
          intro i
          by_cases hlast : i.val + 1 = L
          · have hmod : (i.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
            have hi_eq : i.val = j + 2 := by omega
            have h1 : cyc i = w := by
              simp only [cyc, lst, hi_eq]
              exact hj_eq
            have h2 : cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = u := by
              simp [cyc, lst, hmod]
            rw [h1, h2]
            exact G.symm huw
          · have hlt_L : i.val + 1 < L := by omega
            have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt_L
            simp only [cyc, lst, hmod]
            exact hch i.val (by simp only [List.length_cons]; omega)
      exact (Finset.card_le_card hsub_sing).trans (by simp)

/-- On an acyclic graph, every cover can be gauge-transformed to the canonical cover. -/
theorem acyclic_cover_gauge_canonical {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V) (hA : IsAcyclic G) {m : ℕ} (σ : Cover G m) :
    ∃ g : V → Equiv.Perm (Fin m),
      ∀ ⦃u v : V⦄, G.Adj u v → (gaugeTransform σ g).perm u v = 1 := by
  suffices h : ∀ (S : Finset V), ∃ g : V → Equiv.Perm (Fin m),
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (gaugeTransform σ g).perm u v = 1 by
    obtain ⟨g, hg⟩ := h univ
    exact ⟨g, fun u v huv => hg u (mem_univ u) v (mem_univ v) huv⟩
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨u, huS, hdeg⟩ := acyclic_exists_leaf G hA S hS
      let S' := S.erase u
      have hcard' : S'.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem huS
      obtain ⟨g, hg⟩ := ih S'.card hcard' S' rfl
      by_cases hnbr : (S'.filter (G.Adj u)).Nonempty
      · obtain ⟨w, hw⟩ := hnbr
        obtain ⟨hwS', huw⟩ := mem_filter.mp hw
        have hw_uniq : ∀ x ∈ S', G.Adj u x → x = w := by
          intro x hxS' hux
          have hxS : x ∈ S := mem_of_mem_erase hxS'
          have hwS : w ∈ S := mem_of_mem_erase hwS'
          exact Finset.card_le_one.mp hdeg x (mem_filter.mpr ⟨hxS, hux⟩) w
            (mem_filter.mpr ⟨hwS, huw⟩)
        let g' : V → Equiv.Perm (Fin m) := fun x =>
          if x = u then (σ.perm u w).symm * g w else g x
        refine ⟨g', fun x hxS y hyS hxy => ?_⟩
        by_cases hxu : x = u
        · subst hxu
          have hyne : y ≠ x := (G.ne_of_adj hxy).symm
          have hyS' : y ∈ S' := mem_erase.mpr ⟨hyne, hyS⟩
          have hyw : y = w := hw_uniq y hyS' hxy
          subst hyw
          change (g' y)⁻¹ * σ.perm x y * g' x = 1
          simp only [g', ite_eq_right hyne, ↓reduceIte]
          change (g y)⁻¹ * σ.perm x y * ((σ.perm x y)⁻¹ * g y) = 1
          simp [mul_assoc]
        · by_cases hyu : y = u
          · subst hyu
            have hxS' : x ∈ S' := mem_erase.mpr ⟨hxu, hxS⟩
            have hxw : x = w := hw_uniq x hxS' (G.symm hxy)
            subst hxw
            change (g' y)⁻¹ * σ.perm x y * g' x = 1
            have hinv : σ.perm y x = (σ.perm x y)⁻¹ := σ.symm_inv hxy
            simp [g', hxu, hinv, mul_assoc]
          · have hxS' : x ∈ S' := mem_erase.mpr ⟨hxu, hxS⟩
            have hyS' : y ∈ S' := mem_erase.mpr ⟨hyu, hyS⟩
            have hstep := hg x hxS' y hyS' hxy
            simpa [gaugeTransform, g', hxu, hyu] using hstep
      · refine ⟨g, fun x hxS y hyS hxy => ?_⟩
        have hxu : x ≠ u := by
          rintro rfl
          have hyS' : y ∈ S' := mem_erase.mpr ⟨(G.ne_of_adj hxy).symm, hyS⟩
          exact hnbr ⟨y, mem_filter.mpr ⟨hyS', hxy⟩⟩
        have hyu : y ≠ u := by
          rintro rfl
          have hxS' : x ∈ S' := mem_erase.mpr ⟨G.ne_of_adj hxy, hxS⟩
          exact hnbr ⟨x, mem_filter.mpr ⟨hxS', G.symm hxy⟩⟩
        exact hg x (mem_erase.mpr ⟨hxu, hxS⟩) y (mem_erase.mpr ⟨hyu, hyS⟩) hxy
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨fun _ => 1, fun x hx => (Finset.notMem_empty x hx).elim⟩

/-- Every cover on an acyclic graph has the same $k$-fold DP count as the canonical cover. -/
theorem dpKCount_acyclic_eq_chromKCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V) (hA : IsAcyclic G) {m : ℕ} (σ : Cover G m) (k : ℕ) :
    dpKCount G σ k = chromKCount G m k := by
  obtain ⟨g, hg⟩ := acyclic_cover_gauge_canonical G hA σ
  rw [← dpKCount_gaugeTransform G σ g k]
  unfold chromKCount dpKCount
  have heq : ∀ c : KAssign V m k, ProperK G (gaugeTransform σ g) c ↔ ProperK G (canonicalCover G m) c := by
    intro c
    simp only [properK_iff, canonicalCover]
    constructor <;> intro h u v huv a ha
    · simpa [hg huv] using h huv a ha
    · simpa [hg huv] using h huv a ha
  convert Fintype.card_congr (Equiv.subtypeEquivRight heq)

/-- For every acyclic graph (forest), $P_{\mathrm{DP}, k}(G, m) = P_k(G, m)$ for all $m, k$. -/
theorem dpKMin_acyclic_eq_chromKCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V) (hA : IsAcyclic G) (m k : ℕ) :
    dpKMin G m k = chromKCount G m k := by
  obtain ⟨σ, hσ⟩ := dpKMin_exists G m k
  rw [← hσ, dpKCount_acyclic_eq_chromKCount G hA σ k]

/-- For every tree $T$, $P_{\mathrm{DP}, k}(T, m) = P_k(T, m)$ for all $m, k$. -/
theorem dpKMin_tree_eq_chromKCount {V : Type*} [Fintype V] [DecidableEq V]
    (T : FinGraph V) (hT : IsTree T) (m k : ℕ) :
    dpKMin T m k = chromKCount T m k :=
  dpKMin_acyclic_eq_chromKCount T hT.1 m k

/-- Number of $k$-subsets of `Fin m` disjoint from a fixed subset `A` is `(m - A.card).choose k`. -/
lemma card_kset_disjoint {m k : ℕ} (A : Finset (Fin m)) :
    Fintype.card {S : KSet m k // Disjoint S.1 A} = (m - A.card).choose k := by
  have h1 : Fintype.card {S : KSet m k // Disjoint S.1 A} =
      ((univ \ A).powersetCard k).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨S, hS⟩, hdisj⟩ =>
          ⟨S, Finset.mem_powersetCard.mpr ⟨fun x hx =>
            Finset.mem_sdiff.mpr ⟨mem_univ x, Finset.disjoint_left.mp hdisj hx⟩, hS⟩⟩
        invFun := fun ⟨S, hS⟩ =>
          let ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
          ⟨⟨S, hcard⟩, Finset.disjoint_left.mpr fun x hx hxA =>
            (Finset.mem_sdiff.mp (hsub hx)).2 hxA⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_sdiff_of_subset (subset_univ A),
      card_univ, Fintype.card_fin]

/-- Number of $k$-subsets of `Fin m` is `m.choose k`. -/
lemma card_kset (m k : ℕ) : Fintype.card (KSet m k) = m.choose k := by
  have h := card_kset_disjoint (m := m) (k := k) ∅
  simp only [Finset.disjoint_empty_right, Fintype.card_subtype_true, card_empty, Nat.sub_zero] at h
  exact h

/-- A leaf of a connected subset leaves a connected subset when erased. -/
lemma connected_erase_leaf {V : Type*} [DecidableEq V] (G : FinGraph V)
    (S : Finset V) (u : V) (_hu : u ∈ S) (hdeg : (S.filter (G.Adj u)).card ≤ 1)
    (hconn : ∀ a ∈ S, ∀ b ∈ S,
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ G.Adj x y) a b) :
    ∀ a ∈ S.erase u, ∀ b ∈ S.erase u,
      Relation.ReflTransGen (fun x y => x ∈ S.erase u ∧ y ∈ S.erase u ∧ G.Adj x y) a b := by
  intro a ha b hb
  have hex : ∃ p : List V, p.head? = some a ∧ p.getLast? = some b ∧
      IsWalk G p ∧ ∀ x ∈ p, x ∈ S := by
    have hreach := hconn a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    have haS : a ∈ S := mem_of_mem_erase ha
    clear hb
    induction hreach with
    | refl => exact ⟨[a], rfl, rfl, isWalk_singleton G a, by simp [haS]⟩
    | @tail y z _ hyz ih =>
      obtain ⟨p, hhd, hlast, hch, hsub⟩ := ih
      refine ⟨p ++ [z], ?_, ?_, ?_, ?_⟩
      · cases p with
        | nil => simp at hhd
        | cons x xs => simpa using hhd
      · simp
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < p.length
        · have hi1 : (p ++ [z])[i]'(by simp; omega) = p[i]'(by omega) :=
            List.getElem_append_left (by omega)
          have hi2 : (p ++ [z])[i + 1]'(by simp; omega) = p[i + 1]'hilt :=
            List.getElem_append_left hilt
          rw [hi1, hi2]
          exact hch i hilt
        · have heq_i : i = p.length - 1 := by omega
          have hp_ne : p ≠ [] := by intro h; subst h; simp at hlast
          have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
          have hi1 : (p ++ [z])[i]'(by simp; omega) = p[p.length - 1]'(by omega) := by
            rw [List.getElem_append_left (by omega)]
            congr 1
          have hi2 : (p ++ [z])[i + 1]'(by simp; omega) = z := by
            rw [List.getElem_append_right (by omega)]
            simp [show i + 1 - p.length = 0 by omega]
          have hpy : p[p.length - 1]'(by omega) = y := by
            rw [← List.getLast_eq_getElem hp_ne]
            rw [List.getLast?_eq_some_getLast hp_ne] at hlast
            exact Option.some.inj hlast
          rw [hi1, hi2, hpy]
          exact hyz.2.2
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hsub x hx1
        · simp only [List.mem_singleton] at hx2; subst hx2; exact hyz.2.1
  have hmin : ∃ n, ∃ p : List V, p.length = n ∧ p.head? = some a ∧ p.getLast? = some b ∧
      IsWalk G p ∧ ∀ x ∈ p, x ∈ S := by
    obtain ⟨p, hp⟩ := hex; exact ⟨p.length, p, rfl, hp⟩
  obtain ⟨p, hplen, hhd, hlast, hch, hsub⟩ := Nat.find_spec hmin
  have hnd : p.Nodup := by
    by_contra hnot
    obtain ⟨i, j, hij, hj_lt, heq⟩ : ∃ (i j : ℕ) (hij : i < j) (hj_lt : j < p.length),
        p[i]'(by omega) = p[j]'hj_lt := by
      rw [List.nodup_iff_injective_getElem] at hnot
      simp only [Function.Injective] at hnot
      push Not at hnot
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnot
      have hne' : i ≠ j := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact ⟨i, j, hlt, hj, heq⟩
      · exact ⟨j, i, hgt, hi, heq.symm⟩
    let p' := p.take i ++ p.drop j
    have hp'_lt : p'.length < Nat.find hmin := by
      simp only [p', List.length_append, List.length_take, List.length_drop, hplen]
      omega
    have hdrop_ne : p.drop j ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hdrop_hd : (p.drop j).head? = some (p[j]'hj_lt) := by
      rw [List.head?_drop, List.getElem?_eq_getElem hj_lt]
    have hp'_hd : p'.head? = some a := by
      by_cases hi0 : i = 0
      · subst hi0
        simp only [p', List.take_zero, List.nil_append, hdrop_hd, ← heq]
        rw [← List.getElem?_eq_getElem (by omega : 0 < p.length), ← List.head?_eq_getElem?]
        exact hhd
      · have htake_ne : p.take i ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take, List.length_nil] at this; omega
        rw [List.head?_append_of_ne_nil _ htake_ne]
        cases p with
        | nil => simp at hj_lt
        | cons x xs =>
          cases i with
          | zero => contradiction
          | succ i' => simpa using hhd
    have hp'_last : p'.getLast? = some b := by
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
      rw [List.getLast?_drop]
      simp only [Nat.not_le.mpr hj_lt, ↓reduceIte]
      exact hlast
    have hp'_ch : IsWalk G p' := by
      intro r hr
      have htake_len : (p.take i).length = i := by simp; omega
      have hr' : r + 1 < i + (p.length - j) := by
        simpa [p', List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega : i ≤ p.length)] using hr
      by_cases hr1 : r + 1 < i
      · have h1 : p'[r]'(by omega) = p[r]'(by omega) := by
          simp only [p', List.getElem_append_left (by omega : r < (p.take i).length),
            List.getElem_take]
        have h2 : p'[r + 1]'(by omega) = p[r + 1]'(by omega) := by
          simp only [p', List.getElem_append_left (by omega : r + 1 < (p.take i).length),
            List.getElem_take]
        rw [h1, h2]
        exact hch r (by omega)
      · by_cases hr2 : r + 1 = i
        · have h1 : p'[r]'(by omega) = p[r]'(by omega) := by
            simp only [p', List.getElem_append_left (by omega : r < (p.take i).length),
              List.getElem_take]
          have h2 : p'[r + 1]'(by omega) = p[j]'hj_lt := by
            simp only [p', List.getElem_append_right (by omega : (p.take i).length ≤ r + 1),
              List.getElem_drop, htake_len]
            congr 1; omega
          rw [h1, h2, ← heq]
          have := hch r (by omega)
          simpa [hr2] using this
        · have hge : i ≤ r := by omega
          have h1 : p'[r]'(by omega) = p[j + (r - i)]'(by omega) := by
            simp only [p', List.getElem_append_right (by omega : (p.take i).length ≤ r),
              List.getElem_drop, htake_len]
          have h2 : p'[r + 1]'(by omega) = p[j + (r - i) + 1]'(by omega) := by
            simp only [p', List.getElem_append_right (by omega : (p.take i).length ≤ r + 1),
              List.getElem_drop, htake_len]
            congr 1; omega
          rw [h1, h2]
          exact hch (j + (r - i)) (by omega)
    have hp'_sub : ∀ x ∈ p', x ∈ S := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hsub x (List.mem_of_mem_take hx1)
      · exact hsub x (List.mem_of_mem_drop hx2)
    exact Nat.find_min hmin hp'_lt ⟨p', rfl, hp'_hd, hp'_last, hp'_ch, hp'_sub⟩
  have hu_not_mem : u ∉ p := by
    intro hup
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hup
    have hidx_ne0 : idx ≠ 0 := by
      rintro rfl
      have : p.head? = some u := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hidx_lt, hidx_eq]
      rw [hhd] at this
      exact (mem_erase.mp ha).1 (Option.some.inj this)
    have hidx_ne_last : idx + 1 ≠ p.length := by
      intro hlast_eq
      have hp_ne : p ≠ [] := by intro h; subst h; simp at hidx_lt
      have : p.getLast? = some u := by
        rw [List.getLast?_eq_some_getLast hp_ne, List.getLast_eq_getElem]
        congr 1
        simpa [show p.length - 1 = idx by omega] using hidx_eq
      rw [hlast] at this
      exact (mem_erase.mp hb).1 (Option.some.inj this)
    have hprev_adj : G.Adj u (p[idx - 1]'(by omega)) := by
      have h1 := hch (idx - 1) (by omega)
      have h2 : idx - 1 + 1 = idx := by omega
      simp only [h2, hidx_eq] at h1
      exact G.symm h1
    have hnext_adj : G.Adj u (p[idx + 1]'(by omega)) := by
      have h1 := hch idx (by omega)
      simpa [hidx_eq] using h1
    have hprev_mem : p[idx - 1]'(by omega) ∈ S.filter (G.Adj u) :=
      mem_filter.mpr ⟨hsub _ (List.getElem_mem _), hprev_adj⟩
    have hnext_mem : p[idx + 1]'(by omega) ∈ S.filter (G.Adj u) :=
      mem_filter.mpr ⟨hsub _ (List.getElem_mem _), hnext_adj⟩
    have heq_nbr : p[idx - 1]'(by omega) = p[idx + 1]'(by omega) :=
      Finset.card_le_one.mp hdeg _ hprev_mem _ hnext_mem
    have := (List.Nodup.getElem_inj_iff hnd).mp heq_nbr
    omega
  have hsub' : ∀ x ∈ p, x ∈ S.erase u := fun x hx =>
    mem_erase.mpr ⟨fun h => hu_not_mem (h ▸ hx), hsub x hx⟩
  clear hplen hnd hu_not_mem hsub hdeg hconn hmin hex
  induction p generalizing a with
  | nil => simp at hhd
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact Relation.ReflTransGen.refl
    | cons y ys =>
      have hxy : G.Adj x y := hch 0 (by simp)
      have hch' : IsWalk G (y :: ys) := fun i hi => hch (i + 1) (by simpa using hi)
      have hrest := ih y (hsub' y (by simp)) rfl (by simpa using hlast) hch'
        (fun z hz => hsub' z (List.mem_cons_of_mem x hz))
      exact Relation.ReflTransGen.head ⟨hsub' x (by simp), hsub' y (by simp), hxy⟩ hrest

/-- Exact closed formula for the $k$-fold chromatic polynomial of any tree $T$. -/
theorem chromKCount_tree_formula {V : Type*} [Fintype V] [DecidableEq V]
    (T : FinGraph V) (hT : IsTree T) (m k : ℕ) :
    chromKCount T m k = m.choose k * ((m - k).choose k) ^ (Fintype.card V - 1) := by
  suffices h : ∀ (S : Finset V), S.Nonempty →
      (∀ a ∈ S, ∀ b ∈ S,
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ T.Adj x y) a b) →
      Fintype.card {c : {v // v ∈ S} → KSet m k //
        ∀ u v : {v // v ∈ S}, T.Adj u.1 v.1 → Disjoint (c u).1 (c v).1} =
      m.choose k * ((m - k).choose k) ^ (S.card - 1) by
    have huniv_ne : (univ : Finset V).Nonempty := by
      obtain ⟨v0⟩ := hT.2.1; exact ⟨v0, mem_univ v0⟩
    have huniv_conn : ∀ a ∈ (univ : Finset V), ∀ b ∈ (univ : Finset V),
        Relation.ReflTransGen (fun x y => x ∈ univ ∧ y ∈ univ ∧ T.Adj x y) a b := by
      intro a _ b _
      have hr := hT.2.2 a b
      clear ‹a ∈ univ› ‹b ∈ univ›
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ⟨mem_univ _, mem_univ _, hstep⟩
    have hmain := h univ huniv_ne huniv_conn
    rw [card_univ] at hmain
    rw [← hmain]
    unfold chromKCount dpKCount
    let eAll : {c : KAssign V m k // ProperK T (canonicalCover T m) c} ≃
        {c : {v // v ∈ (univ : Finset V)} → KSet m k //
          ∀ u v : {v // v ∈ (univ : Finset V)}, T.Adj u.1 v.1 → Disjoint (c u).1 (c v).1} :=
      { toFun := fun ⟨c, hc⟩ =>
          ⟨fun v => c v.1, fun u v huv => by
            have := hc huv
            simpa [canonicalCover] using this⟩
        invFun := fun ⟨c, hc⟩ =>
          ⟨fun v => c ⟨v, mem_univ v⟩, fun u v huv => by
            have := hc ⟨u, mem_univ u⟩ ⟨v, mem_univ v⟩ huv
            simpa [canonicalCover] using this⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    convert Fintype.card_congr eAll
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    intro hSne hSconn
    by_cases h1 : S.card = 1
    · obtain ⟨v0, rfl⟩ := Finset.card_eq_one.mp h1
      rw [← hn]
      simp only [card_singleton, Nat.sub_self, pow_zero, mul_one]
      have hcard_eq : Fintype.card {c : {v // v ∈ ({v0} : Finset V)} → KSet m k //
          ∀ u v : {v // v ∈ ({v0} : Finset V)}, T.Adj u.1 v.1 → Disjoint (c u).1 (c v).1} =
          Fintype.card (KSet m k) := by
        refine Fintype.card_congr
          { toFun := fun ⟨c, _⟩ => c ⟨v0, mem_singleton_self v0⟩
            invFun := fun s => ⟨fun _ => s, fun u v huv => by
              have hu : u.1 = v0 := mem_singleton.mp u.2
              have hv : v.1 = v0 := mem_singleton.mp v.2
              rw [hu, hv] at huv
              exact absurd huv (T.loopless v0)⟩
            left_inv := fun ⟨c, _⟩ => by
              apply Subtype.ext; funext ⟨v, hv⟩
              have hv0 : v = v0 := mem_singleton.mp hv
              subst hv0; rfl
            right_inv := fun _ => rfl }
      rw [hcard_eq, card_kset]
    · have hge2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hSne; omega
      obtain ⟨u, huS, hdeg⟩ := acyclic_exists_leaf T hT.1 S hSne
      let S' := S.erase u
      have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem huS
      have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hwS', huw⟩ : ∃ w ∈ S', T.Adj u w := by
        obtain ⟨b, hbS'⟩ := hS'_ne
        have hr := hSconn u huS b (mem_of_mem_erase hbS')
        have hne_ub : u ≠ b := (mem_erase.mp hbS').1.symm
        cases hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact absurd rfl hne_ub
        | @head a c hac _ _ =>
          exact ⟨c, mem_erase.mpr ⟨(T.ne_of_adj hac.2.2).symm, hac.2.1⟩, hac.2.2⟩
      have hw_uniq : ∀ x ∈ S', T.Adj u x → x = w := by
        intro x hxS' hux
        exact Finset.card_le_one.mp hdeg x
          (mem_filter.mpr ⟨mem_of_mem_erase hxS', hux⟩) w
          (mem_filter.mpr ⟨mem_of_mem_erase hwS', huw⟩)
      have hS'_conn := connected_erase_leaf T S u huS hdeg hSconn
      have hih := ih S'.card (by omega) S' rfl hS'_ne hS'_conn
      let GoodS' := {c' : {v // v ∈ S'} → KSet m k //
        ∀ x y : {v // v ∈ S'}, T.Adj x.1 y.1 → Disjoint (c' x).1 (c' y).1}
      have hbij : Fintype.card {c : {v // v ∈ S} → KSet m k //
          ∀ x y : {v // v ∈ S}, T.Adj x.1 y.1 → Disjoint (c x).1 (c y).1} =
          Fintype.card (Σ c' : GoodS', {s : KSet m k // Disjoint s.1 (c'.1 ⟨w, hwS'⟩).1}) := by
        refine Fintype.card_congr
          { toFun := fun ⟨c, hc⟩ =>
              ⟨⟨fun v => c ⟨v.1, mem_of_mem_erase v.2⟩,
                fun x y hxy => hc ⟨x.1, mem_of_mem_erase x.2⟩ ⟨y.1, mem_of_mem_erase y.2⟩ hxy⟩,
               ⟨c ⟨u, huS⟩, hc ⟨u, huS⟩ ⟨w, mem_of_mem_erase hwS'⟩ huw⟩⟩
            invFun := fun ⟨⟨c', hc'⟩, ⟨su, hsu⟩⟩ =>
              ⟨fun v => if hv : v.1 = u then su else c' ⟨v.1, mem_erase.mpr ⟨hv, v.2⟩⟩,
               fun x y hxy => by
                by_cases hxu : x.1 = u
                · have hyu : y.1 ≠ u := fun h => by
                    rw [hxu, h] at hxy; exact T.loopless u hxy
                  have hyS' : y.1 ∈ S' := mem_erase.mpr ⟨hyu, y.2⟩
                  have hyw : y.1 = w := hw_uniq y.1 hyS' (hxu ▸ hxy)
                  simp only [dite_eq_left hxu, dite_eq_right hyu]
                  have heq_y : (⟨y.1, hyS'⟩ : {v // v ∈ S'}) = ⟨w, hwS'⟩ := Subtype.ext hyw
                  rw [heq_y]; exact hsu
                · by_cases hyu : y.1 = u
                  · have hxS' : x.1 ∈ S' := mem_erase.mpr ⟨hxu, x.2⟩
                    have hxw : x.1 = w := hw_uniq x.1 hxS' (T.symm (hyu ▸ hxy))
                    simp only [dite_eq_right hxu, dite_eq_left hyu]
                    have heq_x : (⟨x.1, hxS'⟩ : {v // v ∈ S'}) = ⟨w, hwS'⟩ := Subtype.ext hxw
                    rw [heq_x]; exact hsu.symm
                  · simp only [dite_eq_right hxu, dite_eq_right hyu]
                    exact hc' ⟨x.1, mem_erase.mpr ⟨hxu, x.2⟩⟩ ⟨y.1, mem_erase.mpr ⟨hyu, y.2⟩⟩ hxy⟩
            left_inv := fun ⟨c, _⟩ => by
              apply Subtype.ext; funext ⟨v, hv⟩
              by_cases hvu : v = u
              · subst hvu; simp
              · simp [hvu]
            right_inv := fun ⟨⟨c', _⟩, ⟨su, _⟩⟩ => by
              refine Sigma.ext ?_ ?_
              · apply Subtype.ext; funext ⟨v, hv⟩
                have hvu : v ≠ u := (mem_erase.mp hv).1
                simp [hvu]
              · refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
                · intro s
                  have hwu : w ≠ u := (mem_erase.mp hwS').1
                  simp [hwu]
                · simp }
      rw [hbij, Fintype.card_sigma]
      have hfib : ∀ c' : GoodS',
          Fintype.card {s : KSet m k // Disjoint s.1 (c'.1 ⟨w, hwS'⟩).1} = (m - k).choose k := by
        intro c'
        rw [card_kset_disjoint, (c'.1 ⟨w, hwS'⟩).2]
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [hih, hS'_card]
      have hexp : n - 1 = (S.card - 1 - 1) + 1 := by omega
      rw [hexp, pow_succ]
      ring

/-- Exact closed formula for the $k$-fold DP color function of any tree $T$. -/
theorem dpKMin_tree_formula {V : Type*} [Fintype V] [DecidableEq V]
    (T : FinGraph V) (hT : IsTree T) (m k : ℕ) :
    dpKMin T m k = m.choose k * ((m - k).choose k) ^ (Fintype.card V - 1) := by
  rw [dpKMin_tree_eq_chromKCount T hT m k, chromKCount_tree_formula T hT m k]

/-! ## Section 3: Exact Bilinear Formula & Cauchy–Schwarz Separation on $C_4$ -/

/-- The 4-cycle graph $C_4$ on `Fin 4` with edges `0-1`, `1-2`, `2-3`, `3-0`. -/
def C4 : FinGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm _ _ h := h.symm
  loopless u h := by omega

lemma C4_adj_01 : C4.Adj 0 1 := by simp [C4]
lemma C4_adj_12 : C4.Adj 1 2 := by simp [C4]
lemma C4_adj_23 : C4.Adj 2 3 := by simp [C4]
lemma C4_adj_03 : C4.Adj 0 3 := by simp [C4]

/-- Exact bilinear formula for $Z_k(C_4, \sigma)$ in terms of the 4-cycle holonomy `π`,
when edges `0-1`, `1-2`, `2-3` carry identity permutations. -/
lemma dpKCount_C4_of_norm {m : ℕ} (σ : Cover C4 m)
    (h01 : σ.perm 0 1 = 1) (h12 : σ.perm 1 2 = 1) (h23 : σ.perm 2 3 = 1) (k : ℕ) :
    dpKCount C4 σ k =
      ∑ S0 : KSet m k, ∑ S2 : KSet m k,
        (m - (S0.1 ∪ S2.1).card).choose k *
        (m - (S0.1.image (σ.perm 0 3) ∪ S2.1).card).choose k := by
  let π := σ.perm 0 3
  have h10 : σ.perm 1 0 = 1 := by rw [σ.symm_inv C4_adj_01, h01]; rfl
  have h21 : σ.perm 2 1 = 1 := by rw [σ.symm_inv C4_adj_12, h12]; rfl
  have h32 : σ.perm 3 2 = 1 := by rw [σ.symm_inv C4_adj_23, h23]; rfl
  have h30 : σ.perm 3 0 = π.symm := σ.symm_inv C4_adj_03
  have hprop_iff : ∀ c : KAssign (Fin 4) m k,
      ProperK C4 σ c ↔
        Disjoint (c 1).1 ((c 0).1 ∪ (c 2).1) ∧
        Disjoint (c 3).1 ((c 0).1.image π ∪ (c 2).1) := by
    intro c
    constructor
    · intro h
      have d01 : Disjoint (c 0).1 (c 1).1 := by simpa [h01] using h C4_adj_01
      have d12 : Disjoint (c 1).1 (c 2).1 := by simpa [h12] using h C4_adj_12
      have d23 : Disjoint (c 2).1 (c 3).1 := by simpa [h23] using h C4_adj_23
      have d03 : Disjoint ((c 0).1.image π) (c 3).1 := h C4_adj_03
      exact ⟨Finset.disjoint_union_right.mpr ⟨d01.symm, d12⟩,
             Finset.disjoint_union_right.mpr ⟨d03.symm, d23.symm⟩⟩
    · rintro ⟨h1, h3⟩
      obtain ⟨d10, d12⟩ := Finset.disjoint_union_right.mp h1
      obtain ⟨d30, d32⟩ := Finset.disjoint_union_right.mp h3
      intro u v huv
      fin_cases u <;> fin_cases v
      · simp [C4] at huv
      · simpa [h01] using d10.symm
      · simp [C4] at huv
      · exact d30.symm
      · simpa [h10] using d10
      · simp [C4] at huv
      · simpa [h12] using d12
      · simp [C4] at huv
      · simp [C4] at huv
      · simpa [h21] using d12.symm
      · simp [C4] at huv
      · simpa [h23] using d32.symm
      · change Disjoint ((c 3).1.image (σ.perm 3 0)) (c 0).1
        rw [h30, Finset.disjoint_left]
        intro a ha ha0
        rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
        exact Finset.disjoint_left.mp d30 hb
          (Finset.mem_image.mpr ⟨π.symm b, ha0, Equiv.apply_symm_apply π b⟩)
      · simp [C4] at huv
      · simpa [h32] using d32
      · simp [C4] at huv
  unfold dpKCount
  have hcard : Fintype.card {c : KAssign (Fin 4) m k // ProperK C4 σ c} =
      Fintype.card (Σ p : KSet m k × KSet m k,
        {S1 : KSet m k // Disjoint S1.1 (p.1.1 ∪ p.2.1)} ×
        {S3 : KSet m k // Disjoint S3.1 (p.1.1.image π ∪ p.2.1)}) := by
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ =>
          let ⟨h1, h3⟩ := (hprop_iff c).mp hc
          ⟨(c 0, c 2), ⟨c 1, h1⟩, ⟨c 3, h3⟩⟩
        invFun := fun ⟨(S0, S2), ⟨S1, h1⟩, ⟨S3, h3⟩⟩ =>
          ⟨fun i => match i.val with
            | 0 => S0 | 1 => S1 | 2 => S2 | _ => S3,
           (hprop_iff _).mpr ⟨h1, h3⟩⟩
        left_inv := fun ⟨c, _⟩ => by
          apply Subtype.ext; funext i; fin_cases i <;> rfl
        right_inv := fun ⟨(_, _), ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  convert hcard.trans ?_
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, card_kset_disjoint]
  rw [Fintype.sum_prod_type]

/-- Exact bilinear formula for $Z_k(C_4, \sigma)$ in terms of the 4-cycle holonomy `π`. -/
theorem dpKCount_C4_eq {m : ℕ} (σ : Cover C4 m) (k : ℕ) :
    ∃ π : Equiv.Perm (Fin m),
      dpKCount C4 σ k =
        ∑ S0 : KSet m k, ∑ S2 : KSet m k,
          (m - (S0.1 ∪ S2.1).card).choose k *
          (m - (S0.1.image π ∪ S2.1).card).choose k := by
  let g : Fin 4 → Equiv.Perm (Fin m) := fun i =>
    match i.val with
    | 0 => 1
    | 1 => σ.perm 0 1
    | 2 => σ.perm 1 2 * σ.perm 0 1
    | _ => σ.perm 2 3 * (σ.perm 1 2 * σ.perm 0 1)
  let σ' := gaugeTransform σ g
  have h01 : σ'.perm 0 1 = 1 := by
    change (σ.perm 0 1)⁻¹ * σ.perm 0 1 * 1 = 1; simp
  have h12 : σ'.perm 1 2 = 1 := by
    change (σ.perm 1 2 * σ.perm 0 1)⁻¹ * σ.perm 1 2 * σ.perm 0 1 = 1; simp [mul_assoc]
  have h23 : σ'.perm 2 3 = 1 := by
    change (σ.perm 2 3 * (σ.perm 1 2 * σ.perm 0 1))⁻¹ * σ.perm 2 3 * (σ.perm 1 2 * σ.perm 0 1) = 1
    simp [mul_assoc]
  refine ⟨σ'.perm 0 3, ?_⟩
  rw [← dpKCount_gaugeTransform C4 σ g k]
  exact dpKCount_C4_of_norm σ' h01 h12 h23 k

/-- Exact bilinear sum for $P_k(C_4, m)$. -/
theorem chromKCount_C4_eq (m k : ℕ) :
    chromKCount C4 m k =
      ∑ S0 : KSet m k, ∑ S2 : KSet m k,
        (m - (S0.1 ∪ S2.1).card).choose k * (m - (S0.1 ∪ S2.1).card).choose k := by
  unfold chromKCount
  simpa [canonicalCover] using dpKCount_C4_of_norm (canonicalCover C4 m) rfl rfl rfl k

/-- Bijection on `KSet m k` induced by a permutation `π : Equiv.Perm (Fin m)`. -/
def ksetPerm {m k : ℕ} (π : Equiv.Perm (Fin m)) : KSet m k ≃ KSet m k where
  toFun S := ⟨S.1.image π, by rw [Finset.card_image_of_injective _ π.injective, S.2]⟩
  invFun S := ⟨S.1.image π.symm, by rw [Finset.card_image_of_injective _ π.symm.injective, S.2]⟩
  left_inv S := by apply Subtype.ext; ext a; simp
  right_inv S := by apply Subtype.ext; ext a; simp

/-- Discrete Cauchy–Schwarz inequality on $C_4$: $Z_k(C_4, \sigma) \le P_k(C_4, m)$ for all $\sigma, m, k$. -/
theorem dpKCount_C4_le_chromKCount {m : ℕ} (σ : Cover C4 m) (k : ℕ) :
    dpKCount C4 σ k ≤ chromKCount C4 m k := by
  obtain ⟨π, hπ⟩ := dpKCount_C4_eq σ k
  have hchr := chromKCount_C4_eq m k
  let A : KSet m k × KSet m k → ℤ := fun p => ((m - (p.1.1 ∪ p.2.1).card).choose k : ℤ)
  let B : KSet m k × KSet m k → ℤ := fun p => ((m - (p.1.1.image π ∪ p.2.1).card).choose k : ℤ)
  have hsumB : ∑ p : KSet m k × KSet m k, B p * B p =
      ∑ p : KSet m k × KSet m k, A p * A p := by
    let e : KSet m k × KSet m k ≃ KSet m k × KSet m k := Equiv.prodCongr (ksetPerm π) (Equiv.refl _)
    exact Fintype.sum_equiv e (fun p => B p * B p) (fun p => A p * A p) (fun p => rfl)
  have hdiff : 2 * (chromKCount C4 m k : ℤ) - 2 * (dpKCount C4 σ k : ℤ) =
      ∑ p : KSet m k × KSet m k, (A p - B p) ^ 2 := by
    have h1 : (chromKCount C4 m k : ℤ) = ∑ p : KSet m k × KSet m k, A p * A p := by
      rw [hchr, Fintype.sum_prod_type]; push_cast; rfl
    have h2 : (dpKCount C4 σ k : ℤ) = ∑ p : KSet m k × KSet m k, A p * B p := by
      rw [hπ, Fintype.sum_prod_type]; push_cast; rfl
    rw [h1, h2]
    have hsq : ∑ p : KSet m k × KSet m k, (A p - B p) ^ 2 =
        (∑ p, A p * A p) + (∑ p, B p * B p) - 2 * (∑ p, A p * B p) := by
      have hterm : ∀ p : KSet m k × KSet m k, (A p - B p) ^ 2 = A p * A p + B p * B p - 2 * (A p * B p) :=
        fun p => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsq, hsumB]; ring
  have hnn : 0 ≤ ∑ p : KSet m k × KSet m k, (A p - B p) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  omega

/-- Strict even-cycle separation on $C_4$ for ALL $k \ge 1$ and ALL $m \ge 2k$:
$P_{\mathrm{DP}, k}(C_4, m) < P_k(C_4, m)$. -/
theorem dpKMin_C4_lt_chromKCount {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m) :
    dpKMin C4 m k < chromKCount C4 m k := by
  let a0 : Fin m := ⟨0, by omega⟩
  let ak : Fin m := ⟨k, by omega⟩
  let τ : Equiv.Perm (Fin m) := Equiv.swap a0 ak
  let σ : Cover C4 m := {
    perm := fun u v =>
      if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then τ else 1
    symm_inv := by
      intro u v _
      by_cases h : (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
      · have h' : (v = 0 ∧ u = 3) ∨ (v = 3 ∧ u = 0) := by tauto
        simp [h, h', τ, Equiv.symm_swap]
      · have h' : ¬ ((v = 0 ∧ u = 3) ∨ (v = 3 ∧ u = 0)) := by tauto
        simp [h, h']; rfl
  }
  have hσ_eq : dpKCount C4 σ k =
      ∑ S0 : KSet m k, ∑ S2 : KSet m k,
        (m - (S0.1 ∪ S2.1).card).choose k * (m - (S0.1.image τ ∪ S2.1).card).choose k := by
    have h := dpKCount_C4_of_norm σ (by simp [σ]) (by simp [σ]) (by simp [σ]) k
    simpa [σ] using h
  let S0_set : Finset (Fin m) := univ.filter (fun x : Fin m => x.val < k)
  have hS0_card : S0_set.card = k := by
    have hbij : S0_set = (Finset.range k).attach.image (fun ⟨i, hi⟩ =>
        (⟨i, by have := Finset.mem_range.mp hi; omega⟩ : Fin m)) := by
      ext x
      simp only [S0_set, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
      constructor
      · intro hx; exact ⟨x.val, Finset.mem_range.mpr hx, Fin.ext rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact Finset.mem_range.mp hi
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · rintro ⟨i, _⟩ ⟨j, _⟩ h; exact Subtype.ext (congrArg Fin.val h)
  let S0 : KSet m k := ⟨S0_set, hS0_card⟩
  have hunion_eq : S0.1.image τ ∪ S0.1 = insert ak S0.1 := by
    ext x
    simp only [mem_union, mem_image, mem_insert]
    constructor
    · rintro (⟨y, hy, rfl⟩ | hx)
      · by_cases hy0 : y = a0
        · left; rw [hy0]; exact Equiv.swap_apply_left a0 ak
        · have hyk : y ≠ ak := by
            intro h; have := (mem_filter.mp hy).2; rw [h] at this; simp [ak] at this
          right
          rw [Equiv.swap_apply_of_ne_of_ne hy0 hyk]; exact hy
      · right; exact hx
    · rintro (rfl | hx)
      · left
        exact ⟨a0, mem_filter.mpr ⟨mem_univ _, by simp [a0]; omega⟩, Equiv.swap_apply_left a0 ak⟩
      · right; exact hx
  have hak_not_mem : ak ∉ S0.1 := by simp [S0, S0_set, ak]
  have hcard_union : (S0.1.image τ ∪ S0.1).card = k + 1 := by
    rw [hunion_eq, Finset.card_insert_of_notMem hak_not_mem, S0.2]
  let A : KSet m k × KSet m k → ℤ := fun p => ((m - (p.1.1 ∪ p.2.1).card).choose k : ℤ)
  let B : KSet m k × KSet m k → ℤ := fun p => ((m - (p.1.1.image τ ∪ p.2.1).card).choose k : ℤ)
  have hsumB : ∑ p : KSet m k × KSet m k, B p * B p =
      ∑ p : KSet m k × KSet m k, A p * A p := by
    let e : KSet m k × KSet m k ≃ KSet m k × KSet m k := Equiv.prodCongr (ksetPerm τ) (Equiv.refl _)
    exact Fintype.sum_equiv e (fun p => B p * B p) (fun p => A p * A p) (fun p => rfl)
  have hdiff : 2 * (chromKCount C4 m k : ℤ) - 2 * (dpKCount C4 σ k : ℤ) =
      ∑ p : KSet m k × KSet m k, (A p - B p) ^ 2 := by
    have h1 : (chromKCount C4 m k : ℤ) = ∑ p : KSet m k × KSet m k, A p * A p := by
      rw [chromKCount_C4_eq, Fintype.sum_prod_type]; push_cast; rfl
    have h2 : (dpKCount C4 σ k : ℤ) = ∑ p : KSet m k × KSet m k, A p * B p := by
      rw [hσ_eq, Fintype.sum_prod_type]; push_cast; rfl
    rw [h1, h2]
    have hsq : ∑ p : KSet m k × KSet m k, (A p - B p) ^ 2 =
        (∑ p, A p * A p) + (∑ p, B p * B p) - 2 * (∑ p, A p * B p) := by
      have hterm : ∀ p : KSet m k × KSet m k, (A p - B p) ^ 2 = A p * A p + B p * B p - 2 * (A p * B p) :=
        fun p => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsq, hsumB]; ring
  have hstrict_term : B (S0, S0) < A (S0, S0) := by
    simp only [A, B, Finset.union_self, S0.2, hcard_union]
    have hchoose : (m - (k + 1)).choose k < (m - k).choose k := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hsub : m - (k' + 1) = (m - (k' + 2)) + 1 := by omega
      have hsub2 : m - (k' + 1 + 1) = m - (k' + 2) := by omega
      rw [hsub, hsub2, Nat.choose_succ_succ]
      have hpos : 0 < (m - (k' + 2)).choose k' := Nat.choose_pos (by omega)
      omega
    exact_mod_cast hchoose
  have hterm_pos : 0 < (A (S0, S0) - B (S0, S0)) ^ 2 := by nlinarith
  have hsum_pos : 0 < ∑ p : KSet m k × KSet m k, (A p - B p) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun p => (A p - B p) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ (S0, S0)))
  have hlt : dpKCount C4 σ k < chromKCount C4 m k := by omega
  exact lt_of_le_of_lt (dpKMin_le C4 σ k) hlt

/-! ## Section 4: General $k$-Fold Inclusion-Exclusion & Cover-Subgraph Rank Engine -/

/-- Oriented edge representative `(u, v)` with `u < v` in `Fin n`. -/
abbrev DirEdge (n : ℕ) := Fin n × Fin n

/-- Finset of canonically oriented edges `(u, v)` (`u < v`) of `G : FinGraph (Fin n)`. -/
noncomputable def dirEdges {n : ℕ} (G : FinGraph (Fin n)) : Finset (DirEdge n) :=
  univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

/-- Finset of all cover-edges `(e, a) ∈ E(G) × Fin m`. -/
noncomputable def covEdges {n : ℕ} (G : FinGraph (Fin n)) (m : ℕ) : Finset (DirEdge n × Fin m) :=
  dirEdges G ×ˢ univ

/-- Source cover-vertex `(u, a)` of a cover-edge `((u, v), a)`. -/
def covSrc {n m : ℕ} (p : DirEdge n × Fin m) : Fin n × Fin m := (p.1.1, p.2)

/-- Target cover-vertex `(v, σ_{uv}(a))` of a cover-edge `((u, v), a)`. -/
def covDst {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m) (p : DirEdge n × Fin m) :
    Fin n × Fin m := (p.1.2, σ.perm p.1.1 p.1.2 p.2)

lemma mem_dirEdges_iff {n : ℕ} {G : FinGraph (Fin n)} {e : DirEdge n} :
    e ∈ dirEdges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  simp [dirEdges]

lemma mem_covEdges_iff {n m : ℕ} {G : FinGraph (Fin n)} {p : DirEdge n × Fin m} :
    p ∈ covEdges G m ↔ p.1 ∈ dirEdges G := by
  simp [covEdges]

lemma covSrc_ne_covDst {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {p : DirEdge n × Fin m} (hp : p ∈ covEdges G m) :
    covSrc p ≠ covDst σ p := by
  intro h
  have h1 : p.1.1 = p.1.2 := congrArg Prod.fst h
  have hlt : p.1.1 < p.1.2 := (mem_dirEdges_iff.mp (mem_covEdges_iff.mp hp)).1
  exact lt_irrefl _ (h1 ▸ hlt)

lemma covEdge_eq_of_pair_eq {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {p₁ p₂ : DirEdge n × Fin m} (hp₁ : p₁ ∈ covEdges G m) (hp₂ : p₂ ∈ covEdges G m)
    (h : ({covSrc p₁, covDst σ p₁} : Finset (Fin n × Fin m)) = {covSrc p₂, covDst σ p₂}) :
    p₁ = p₂ := by
  have hlt₁ : p₁.1.1 < p₁.1.2 := (mem_dirEdges_iff.mp (mem_covEdges_iff.mp hp₁)).1
  have hlt₂ : p₂.1.1 < p₂.1.2 := (mem_dirEdges_iff.mp (mem_covEdges_iff.mp hp₂)).1
  have hsrc_mem : covSrc p₁ ∈ ({covSrc p₂, covDst σ p₂} : Finset _) := by
    rw [← h]; simp
  have hdst_mem : covDst σ p₁ ∈ ({covSrc p₂, covDst σ p₂} : Finset _) := by
    rw [← h]; simp
  simp only [mem_insert, mem_singleton] at hsrc_mem hdst_mem
  have hsrc : covSrc p₁ = covSrc p₂ := by
    rcases hsrc_mem with h1 | h2
    · exact h1
    · exfalso
      have h12 : p₁.1.1 = p₂.1.2 := congrArg Prod.fst h2
      rcases hdst_mem with h3 | h4
      · have h3' : p₁.1.2 = p₂.1.1 := congrArg Prod.fst h3
        exact lt_asymm hlt₁ (by rw [h12, h3']; exact hlt₂)
      · have h4' : p₁.1.2 = p₂.1.2 := congrArg Prod.fst h4
        exact lt_irrefl _ (by rw [← h12] at h4'; exact h4' ▸ hlt₁)
  have hdst : covDst σ p₁ = covDst σ p₂ := by
    rcases hdst_mem with h3 | h4
    · exfalso
      have h1' : p₁.1.1 = p₂.1.1 := congrArg (Prod.fst : Fin n × Fin m → Fin n) hsrc
      have h3' : p₁.1.2 = p₂.1.1 := congrArg (Prod.fst : Fin n × Fin m → Fin n) h3
      exact lt_irrefl _ (by rw [h1', ← h3'] at hlt₁; exact hlt₁)
    · exact h4
  have hu : p₁.1.1 = p₂.1.1 := congrArg (Prod.fst : Fin n × Fin m → Fin n) hsrc
  have ha : p₁.2 = p₂.2 := congrArg (Prod.snd : Fin n × Fin m → Fin m) hsrc
  have hv : p₁.1.2 = p₂.1.2 := congrArg (Prod.fst : Fin n × Fin m → Fin n) hdst
  exact Prod.ext (Prod.ext hu hv) ha

/-- Bad event `B_{e, a}(c)`: color `a ∈ c(u)` collides with `σ_{uv}(a) ∈ c(v)`. -/
def BadEvent {n m k : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (p : DirEdge n × Fin m) (c : KAssign (Fin n) m k) : Prop :=
  p.2 ∈ (c p.1.1).1 ∧ σ.perm p.1.1 p.1.2 p.2 ∈ (c p.1.2).1

lemma properK_iff_not_badEvent {n m k : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (c : KAssign (Fin n) m k) :
    ProperK G σ c ↔ ∀ p ∈ covEdges G m, ¬ BadEvent σ p c := by
  rw [properK_iff]
  constructor
  · intro h p hp ⟨ha, hb⟩
    have hadj : G.Adj p.1.1 p.1.2 := (mem_dirEdges_iff.mp (mem_covEdges_iff.mp hp)).2
    exact h hadj p.2 ha hb
  · intro h u v huv a ha hb
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact h ((u, v), a) (mem_covEdges_iff.mpr (mem_dirEdges_iff.mpr ⟨hlt, huv⟩)) ⟨ha, hb⟩
    · exact G.loopless u huv
    · have hvu : G.Adj v u := G.symm huv
      have hb' : σ.perm v u (σ.perm u v a) = a := by
        rw [σ.symm_inv huv, Equiv.symm_apply_apply]
      exact h ((v, u), σ.perm u v a)
        (mem_covEdges_iff.mpr (mem_dirEdges_iff.mpr ⟨hgt, hvu⟩))
        ⟨hb, hb'.symm ▸ ha⟩

/-- Cover-vertices touched by a cover-edge subset `M`. -/
noncomputable def covVerts {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) : Finset (Fin n × Fin m) :=
  M.biUnion (fun p => {covSrc p, covDst σ p})

/-- Forced colors at vertex `w` induced by a cover-edge subset `M`. -/
noncomputable def fiberColors {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) (w : Fin n) : Finset (Fin m) :=
  ((covVerts σ M).filter (fun x => x.1 = w)).image Prod.snd

lemma mem_fiberColors_iff {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) (w : Fin n) (a : Fin m) :
    a ∈ fiberColors σ M w ↔ (w, a) ∈ covVerts σ M := by
  simp only [fiberColors, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨w', a'⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨(w, a), ⟨h, rfl⟩, rfl⟩

lemma sum_card_fiberColors {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) :
    ∑ w : Fin n, (fiberColors σ M w).card = (covVerts σ M).card := by
  have h1 : ∀ w : Fin n, (fiberColors σ M w).card = ((covVerts σ M).filter (fun x => x.1 = w)).card := by
    intro w
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    exact Prod.ext (hx'.trans hy'.symm) hxy
  simp_rw [h1]
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)

lemma allBadEvent_iff_fiberColors {n m k : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) (c : KAssign (Fin n) m k) :
    (∀ p ∈ M, BadEvent σ p c) ↔ (∀ w : Fin n, fiberColors σ M w ⊆ (c w).1) := by
  constructor
  · intro h w a ha
    rw [mem_fiberColors_iff] at ha
    rcases mem_biUnion.mp ha with ⟨p, hpM, hmem⟩
    simp only [mem_insert, mem_singleton] at hmem
    obtain ⟨hsrc, hdst⟩ := h p hpM
    rcases hmem with h1 | h2
    · cases h1; exact hsrc
    · have h1' : w = p.1.2 := congrArg Prod.fst h2
      have h2' : a = σ.perm p.1.1 p.1.2 p.2 := congrArg Prod.snd h2
      rw [h1', h2']; exact hdst
  · intro h p hpM
    constructor
    · apply h p.1.1
      rw [mem_fiberColors_iff]
      exact mem_biUnion.mpr ⟨p, hpM, by simp [covSrc]⟩
    · apply h p.1.2
      rw [mem_fiberColors_iff]
      exact mem_biUnion.mpr ⟨p, hpM, by simp [covDst]⟩

/-- Number of $k$-subsets of `Fin m` containing a fixed $s$-subset. -/
def cnt (m k s : ℕ) : ℕ :=
  if s ≤ k then (m - s).choose (k - s) else 0

lemma card_kset_superset (m k : ℕ) (S : Finset (Fin m)) :
    Fintype.card {T : KSet m k // S ⊆ T.1} = cnt m k S.card := by
  unfold cnt
  by_cases hle : S.card ≤ k
  · rw [ite_eq_left hle]
    have h1 : Fintype.card {T : KSet m k // S ⊆ T.1} =
        ((univ \ S).powersetCard (k - S.card)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨T, hT⟩, hST⟩ =>
            ⟨T \ S, Finset.mem_powersetCard.mpr
              ⟨fun x hx => Finset.mem_sdiff.mpr ⟨mem_univ x, (Finset.mem_sdiff.mp hx).2⟩,
               by rw [Finset.card_sdiff_of_subset hST, hT]⟩⟩
          invFun := fun ⟨U, hU⟩ =>
            let ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
            have hdisj : Disjoint U S := Finset.disjoint_left.mpr fun x hxU hxS =>
              (Finset.mem_sdiff.mp (hUsub hxU)).2 hxS
            ⟨⟨U ∪ S, by rw [Finset.card_union_of_disjoint hdisj, hUcard, Nat.sub_add_cancel hle]⟩,
             Finset.subset_union_right⟩
          left_inv := fun ⟨⟨T, _⟩, hST⟩ => by
            apply Subtype.ext; apply Subtype.ext
            exact Finset.sdiff_union_of_subset hST
          right_inv := fun ⟨U, hU⟩ => by
            apply Subtype.ext
            have hdisj : Disjoint U S := Finset.disjoint_left.mpr fun x hxU hxS =>
              (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hU).1 hxU)).2 hxS
            exact Finset.union_sdiff_cancel_right hdisj }
    rw [h1, Finset.card_powersetCard, Finset.card_sdiff_of_subset (subset_univ S),
        card_univ, Fintype.card_fin]
  · rw [ite_eq_right hle]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨T, hT⟩, hST⟩ => ?_⟩
    have hle' : S.card ≤ T.card := Finset.card_le_card hST
    omega

/-- Weight $\Phi_\sigma(M) = \prod_{w} \mathrm{cnt}(m, k, |S_w(M)|)$ of a cover-edge subset `M`. -/
noncomputable def weightΦ {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m) (k : ℕ)
    (M : Finset (DirEdge n × Fin m)) : ℕ :=
  ∏ w : Fin n, cnt m k (fiberColors σ M w).card

lemma card_assign_allBadEvent {n m k : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) :
    Fintype.card {c : KAssign (Fin n) m k // ∀ p ∈ M, BadEvent σ p c} = weightΦ G σ k M := by
  have h1 : Fintype.card {c : KAssign (Fin n) m k // ∀ p ∈ M, BadEvent σ p c} =
      Fintype.card (∀ w : Fin n, {T : KSet m k // fiberColors σ M w ⊆ T.1}) := by
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ w => ⟨c w, (allBadEvent_iff_fiberColors σ M c).mp hc w⟩
        invFun := fun f => ⟨fun w => (f w).1,
          (allBadEvent_iff_fiberColors σ M _).mpr fun w => (f w).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Fintype.card_pi]
  simp_rw [card_kset_superset]
  rfl

/-- Abstract exact inclusion-exclusion over a finite set of events. -/
lemma finset_inclusion_exclusion {α : Type*} [DecidableEq α] (U : Finset α) (P : α → Prop) :
    ∑ M ∈ U.powerset, (-1 : ℝ) ^ M.card * (if ∀ p ∈ M, P p then (1 : ℝ) else 0) =
      if ∀ p ∈ U, ¬ P p then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun M₁ hM₁ M₂ hM₂ hEq => by
        have ha₁ : a ∉ M₁ := fun h => ha (Finset.mem_powerset.mp hM₁ h)
        have ha₂ : a ∉ M₂ := fun h => ha (Finset.mem_powerset.mp hM₂ h)
        have := congrArg (fun t => t.erase a) hEq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this)]
      have hterm : ∀ M ∈ s.powerset,
          (-1 : ℝ) ^ (insert a M).card * (if ∀ p ∈ insert a M, P p then (1 : ℝ) else 0) =
          if P a then -((-1 : ℝ) ^ M.card * (if ∀ p ∈ M, P p then (1 : ℝ) else 0)) else 0 := by
        intro M hM
        have haM : a ∉ M := fun h => ha (Finset.mem_powerset.mp hM h)
        rw [Finset.card_insert_of_notMem haM, pow_succ]
        by_cases hPa : P a
        · by_cases hPM : ∀ p ∈ M, P p
          · have h1 : ∀ p ∈ insert a M, P p := fun p hp => by
              rcases mem_insert.mp hp with rfl | hp'
              · exact hPa
              · exact hPM p hp'
            rw [ite_eq_left h1, ite_eq_left hPa, ite_eq_left hPM]
            ring
          · have h1 : ¬ ∀ p ∈ insert a M, P p := fun h => hPM (fun p hp => h p (mem_insert_of_mem hp))
            rw [ite_eq_right h1, ite_eq_left hPa, ite_eq_right hPM]
            ring
        · have h1 : ¬ ∀ p ∈ insert a M, P p := fun h => hPa (h a (mem_insert_self a M))
          rw [ite_eq_right h1, ite_eq_right hPa]
          ring
      rw [Finset.sum_congr rfl hterm]
      by_cases hPa : P a
      · simp [hPa, Finset.sum_neg_distrib]
      · simp only [ite_eq_right hPa, Finset.sum_const_zero, add_zero]
        rw [ih]
        simp [hPa]
    · rw [Finset.disjoint_left]
      intro M hM hM'
      rcases mem_image.mp hM' with ⟨N, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hM (mem_insert_self a N))

/-- Exact $k$-fold bad-event inclusion-exclusion expansion of $Z_k(G, \sigma)$. -/
theorem dpKCount_eq_inclusion_exclusion {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m) (k : ℕ) :
    (dpKCount G σ k : ℝ) =
      ∑ M ∈ (covEdges G m).powerset, (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ) := by
  have h1 : (dpKCount G σ k : ℝ) =
      ∑ c : KAssign (Fin n) m k, (if ∀ p ∈ covEdges G m, ¬ BadEvent σ p c then (1 : ℝ) else 0) := by
    unfold dpKCount
    rw [Finset.sum_boole]
    norm_cast
    rw [← Fintype.card_subtype]
    convert Fintype.card_congr (Equiv.subtypeEquivRight (properK_iff_not_badEvent G σ))
  rw [h1]
  have h2 : (∑ c : KAssign (Fin n) m k, if ∀ p ∈ covEdges G m, ¬ BadEvent σ p c then (1 : ℝ) else 0) =
      ∑ c : KAssign (Fin n) m k, ∑ M ∈ (covEdges G m).powerset,
        (-1 : ℝ) ^ M.card * (if ∀ p ∈ M, BadEvent σ p c then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun c _ => by
      convert (finset_inclusion_exclusion (covEdges G m) (fun p => BadEvent σ p c)).symm
  rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_boole]
  norm_cast
  rw [← Fintype.card_subtype, card_assign_allBadEvent]

/-! ### Cover-Subgraph Components and Rank -/

/-- Adjacency in the lifted cover-subgraph `M ⊆ E × Fin m`. -/
def covAdj {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) (x y : Fin n × Fin m) : Prop :=
  ∃ p ∈ M, (covSrc p = x ∧ covDst σ p = y) ∨ (covSrc p = y ∧ covDst σ p = x)

lemma covAdj_symm {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) {x y : Fin n × Fin m} :
    covAdj σ M x y → covAdj σ M y x := by
  rintro ⟨p, hp, h | h⟩
  · exact ⟨p, hp, Or.inr h⟩
  · exact ⟨p, hp, Or.inl h⟩

/-- Reachability (connected component equivalence) in `M`. -/
def covReach {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) : (Fin n × Fin m) → (Fin n × Fin m) → Prop :=
  Relation.ReflTransGen (covAdj σ M)

lemma covReach_refl {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) (x : Fin n × Fin m) : covReach σ M x x :=
  Relation.ReflTransGen.refl

lemma covReach_symm {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) {x y : Fin n × Fin m} (h : covReach σ M x y) :
    covReach σ M y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (covAdj_symm σ M hstep) ih

lemma covReach_trans {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) {x y z : Fin n × Fin m}
    (h1 : covReach σ M x y) (h2 : covReach σ M y z) : covReach σ M x z :=
  Relation.ReflTransGen.trans h1 h2

lemma covReach_mono {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M₁ M₂ : Finset (DirEdge n × Fin m)} (hsub : M₁ ⊆ M₂) {x y : Fin n × Fin m}
    (h : covReach σ M₁ x y) : covReach σ M₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rcases hab with ⟨p, hp, h'⟩
    exact Relation.ReflTransGen.tail ih ⟨p, hsub hp, h'⟩

/-- Connected component of `x` in `covVerts σ M`. -/
noncomputable def covCompOf {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) (x : Fin n × Fin m) : Finset (Fin n × Fin m) :=
  (covVerts σ M).filter (covReach σ M x)

/-- Set of connected components of `covVerts σ M`. -/
noncomputable def covComps {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) : Finset (Finset (Fin n × Fin m)) :=
  (covVerts σ M).image (covCompOf σ M)

/-- Number of connected components of `M` in the cover graph. -/
noncomputable def compCount {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) : ℕ :=
  (covComps σ M).card

/-- Cover-subgraph rank $r(M) = |V_{\mathrm{cov}}(M)| - c(M)$. -/
noncomputable def coverRank {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) : ℕ :=
  (covVerts σ M).card - compCount σ M

lemma covCompOf_eq_of_reach {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) {x y : Fin n × Fin m} (h : covReach σ M x y) :
    covCompOf σ M x = covCompOf σ M y := by
  ext z
  simp only [covCompOf, mem_filter]
  exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, covReach_trans σ M (covReach_symm σ M h) hxz⟩,
         fun ⟨hz, hyz⟩ => ⟨hz, covReach_trans σ M h hyz⟩⟩

lemma mem_covCompOf_self {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) {x : Fin n × Fin m} (hx : x ∈ covVerts σ M) :
    x ∈ covCompOf σ M x :=
  mem_filter.mpr ⟨hx, covReach_refl σ M x⟩

lemma covComps_pairwiseDisjoint {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) :
    (covComps σ M : Set (Finset (Fin n × Fin m))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
  rcases mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have hr1 : covReach σ M x₁ z := (mem_filter.mp hz1).2
  have hr2 : covReach σ M x₂ z := (mem_filter.mp hz2).2
  exact hne (covCompOf_eq_of_reach σ M (covReach_trans σ M hr1 (covReach_symm σ M hr2)))

lemma covComps_biUnion_eq {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) :
    (covComps σ M).biUnion id = covVerts σ M := by
  ext x
  simp only [mem_biUnion, id_eq, covComps, mem_image]
  constructor
  · rintro ⟨_, ⟨y, _, rfl⟩, hx⟩; exact (mem_filter.mp hx).1
  · intro hx; exact ⟨covCompOf σ M x, ⟨x, hx, rfl⟩, mem_covCompOf_self σ M hx⟩

lemma sum_card_covComps {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) :
    ∑ C ∈ covComps σ M, C.card = (covVerts σ M).card := by
  rw [← covComps_biUnion_eq σ M, Finset.card_biUnion (covComps_pairwiseDisjoint σ M)]
  rfl

lemma two_le_card_of_mem_covComps {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ covEdges G m)
    {C : Finset (Fin n × Fin m)} (hC : C ∈ covComps σ M) : 2 ≤ C.card := by
  rcases mem_image.mp hC with ⟨x, hx, rfl⟩
  rcases mem_biUnion.mp hx with ⟨p, hpM, hxp⟩
  have hsrc_mem : covSrc p ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hpM, by simp⟩
  have hdst_mem : covDst σ p ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hpM, by simp⟩
  have hadj : covAdj σ M (covSrc p) (covDst σ p) := ⟨p, hpM, Or.inl ⟨rfl, rfl⟩⟩
  have hsub : ({covSrc p, covDst σ p} : Finset _) ⊆ covCompOf σ M x := by
    simp only [mem_insert, mem_singleton] at hxp
    rcases hxp with rfl | rfl
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_covCompOf_self σ M hsrc_mem
      · exact mem_filter.mpr ⟨hdst_mem, Relation.ReflTransGen.single hadj⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hsrc_mem, Relation.ReflTransGen.single (covAdj_symm σ M hadj)⟩
      · exact mem_covCompOf_self σ M hdst_mem
  have h2 : ({covSrc p, covDst σ p} : Finset _).card = 2 :=
    Finset.card_pair (covSrc_ne_covDst σ (hM hpM))
  exact h2 ▸ Finset.card_le_card hsub

lemma coverRank_eq_sum {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ covEdges G m) :
    coverRank σ M = ∑ C ∈ covComps σ M, (C.card - 1) := by
  have hsum : (∑ C ∈ covComps σ M, (C.card - 1)) + compCount σ M = (covVerts σ M).card := by
    rw [show compCount σ M = ∑ _C ∈ covComps σ M, 1 by simp [compCount],
        ← Finset.sum_add_distrib, ← sum_card_covComps σ M]
    refine Finset.sum_congr rfl fun C hC => ?_
    have h2 := two_le_card_of_mem_covComps σ hM hC
    omega
  unfold coverRank
  omega

lemma coverRank_add_compCount {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ covEdges G m) :
    coverRank σ M + compCount σ M = (covVerts σ M).card := by
  have h1 : compCount σ M ≤ (covVerts σ M).card := by
    rw [← sum_card_covComps σ M]
    unfold compCount
    calc (covComps σ M).card = ∑ _C ∈ covComps σ M, 1 := by simp
      _ ≤ ∑ C ∈ covComps σ M, C.card := Finset.sum_le_sum fun C hC =>
          by have := two_le_card_of_mem_covComps σ hM hC; omega
  unfold coverRank
  omega

lemma coverRank_empty {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m) :
    coverRank σ ∅ = 0 := by
  simp [coverRank, compCount, covComps, covVerts]

lemma compCount_pos_of_nonempty {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} (hM : M.Nonempty) : 1 ≤ compCount σ M := by
  obtain ⟨p, hp⟩ := hM
  have hx : covSrc p ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hp, by simp⟩
  exact Finset.card_pos.mpr ⟨covCompOf σ M (covSrc p), mem_image.mpr ⟨covSrc p, hx, rfl⟩⟩

lemma coverRank_pos_of_nonempty {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ covEdges G m) (hne : M.Nonempty) :
    1 ≤ coverRank σ M := by
  rw [coverRank_eq_sum σ hM]
  obtain ⟨p, hp⟩ := hne
  have hx : covSrc p ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hp, by simp⟩
  have hC : covCompOf σ M (covSrc p) ∈ covComps σ M := mem_image.mpr ⟨covSrc p, hx, rfl⟩
  have h2 := two_le_card_of_mem_covComps σ hM hC
  calc 1 ≤ (covCompOf σ M (covSrc p)).card - 1 := by omega
    _ ≤ ∑ C ∈ covComps σ M, (C.card - 1) :=
        Finset.single_le_sum (f := fun C : Finset (Fin n × Fin m) => C.card - 1)
          (fun _ _ => Nat.zero_le _) hC

lemma compCount_le_card {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} : compCount σ M ≤ M.card := by
  have hsub : covComps σ M ⊆ M.image (fun p => covCompOf σ M (covSrc p)) := by
    intro C hC
    rcases mem_image.mp hC with ⟨x, hx, rfl⟩
    rcases mem_biUnion.mp hx with ⟨p, hpM, hxp⟩
    refine mem_image.mpr ⟨p, hpM, ?_⟩
    simp only [mem_insert, mem_singleton] at hxp
    rcases hxp with rfl | rfl
    · rfl
    · exact covCompOf_eq_of_reach σ M (Relation.ReflTransGen.single ⟨p, hpM, Or.inl ⟨rfl, rfl⟩⟩)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Edges in `M` belonging to component `C`. -/
noncomputable def compEdges {n m : ℕ} {G : FinGraph (Fin n)} (_σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) (C : Finset (Fin n × Fin m)) :
    Finset (DirEdge n × Fin m) :=
  M.filter (fun p => covSrc p ∈ C)

lemma card_compEdges_le_choose_two {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ covEdges G m)
    {C : Finset (Fin n × Fin m)} (hC : C ∈ covComps σ M) :
    (compEdges σ M C).card ≤ C.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 C]
  refine Finset.card_le_card_of_injOn (fun p => ({covSrc p, covDst σ p} : Finset _)) ?_ ?_
  · intro p hp
    obtain ⟨hpM, hsrcC⟩ := mem_filter.mp hp
    rcases mem_image.mp hC with ⟨x, _, rfl⟩
    have hrx : covReach σ M x (covSrc p) := (mem_filter.mp hsrcC).2
    have hdst_v : covDst σ p ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hpM, by simp⟩
    have hdstC : covDst σ p ∈ covCompOf σ M x :=
      mem_filter.mpr ⟨hdst_v, covReach_trans σ M hrx
        (Relation.ReflTransGen.single ⟨p, hpM, Or.inl ⟨rfl, rfl⟩⟩)⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (covSrc_ne_covDst σ (hM hpM))⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hsrcC
    · exact hdstC
  · intro p₁ hp₁ p₂ hp₂ hEq
    exact covEdge_eq_of_pair_eq σ (hM (mem_filter.mp hp₁).1) (hM (mem_filter.mp hp₂).1) hEq

lemma sum_card_compEdges {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) :
    ∑ C ∈ covComps σ M, (compEdges σ M C).card = M.card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [mem_biUnion, compEdges, mem_filter]
    constructor
    · rintro ⟨_, _, hpM, _⟩; exact hpM
    · intro hpM
      have hsrc : covSrc p ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hpM, by simp⟩
      exact ⟨covCompOf σ M (covSrc p), mem_image.mpr ⟨covSrc p, hsrc, rfl⟩,
        hpM, mem_covCompOf_self σ M hsrc⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp (covComps_pairwiseDisjoint σ M hC₁ hC₂ hne)
      (mem_filter.mp hp1).2 (mem_filter.mp hp2).2

lemma card_le_sum_choose_two {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ covEdges G m) :
    M.card ≤ ∑ C ∈ covComps σ M, C.card.choose 2 := by
  rw [← sum_card_compEdges σ M]
  exact Finset.sum_le_sum fun C hC => card_compEdges_le_choose_two σ hM hC

/-- Every cover-subgraph of rank $\le 2$ has at most 3 edges, and has 3 edges iff it is a
connected 3-vertex cover-triangle. -/
lemma card_le_three_of_coverRank_le_two {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ covEdges G m) (hr : coverRank σ M ≤ 2) :
    M.card ≤ 3 ∧ (M.card = 3 → (covVerts σ M).card = 3 ∧ compCount σ M = 1) := by
  have hsum := coverRank_eq_sum σ hM
  have hle_ch := card_le_sum_choose_two σ hM
  -- Every component `C` has `2 ≤ C.card` and `C.card - 1 ≤ coverRank σ M ≤ 2`, so `C.card ∈ {2, 3}`.
  have hC_le3 : ∀ C ∈ covComps σ M, C.card ≤ 3 := by
    intro C hC
    have h1 : C.card - 1 ≤ ∑ D ∈ covComps σ M, (D.card - 1) :=
      Finset.single_le_sum (f := fun D : Finset (Fin n × Fin m) => D.card - 1)
        (fun _ _ => Nat.zero_le _) hC
    omega
  have hch_bound : ∀ C ∈ covComps σ M, C.card.choose 2 ≤ 2 * (C.card - 1) - 1 := by
    intro C hC
    have h2 := two_le_card_of_mem_covComps σ hM hC
    have h3 := hC_le3 C hC
    interval_cases C.card <;> decide
  have h3 : M.card ≤ 3 := by
    by_cases hex3 : ∃ C ∈ covComps σ M, C.card = 3
    · obtain ⟨C0, hC0, hC0_card⟩ := hex3
      have hsing : covComps σ M = {C0} := by
        ext C
        constructor
        · intro hC
          by_contra hne
          have hne' : C ≠ C0 := by simpa using hne
          have h2C := two_le_card_of_mem_covComps σ hM hC
          have hpair : (C.card - 1) + (C0.card - 1) ≤ ∑ D ∈ covComps σ M, (D.card - 1) := by
            have hsub : ({C, C0} : Finset _) ⊆ covComps σ M := by
              intro D hD; simp only [mem_insert, mem_singleton] at hD; rcases hD with rfl | rfl <;> assumption
            calc (C.card - 1) + (C0.card - 1)
                = ∑ D ∈ ({C, C0} : Finset _), (D.card - 1) := by rw [Finset.sum_pair hne']
              _ ≤ ∑ D ∈ covComps σ M, (D.card - 1) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          omega
        · intro hC; simp only [mem_singleton] at hC; exact hC ▸ hC0
      rw [hsing, Finset.sum_singleton, hC0_card] at hle_ch
      simpa using hle_ch
    · push Not at hex3
      have hall2 : ∀ C ∈ covComps σ M, C.card = 2 := by
        intro C hC
        have h2 := two_le_card_of_mem_covComps σ hM hC
        have h3' := hC_le3 C hC
        have hne3 := hex3 C hC
        omega
      have hsum_eq : ∑ C ∈ covComps σ M, C.card.choose 2 = ∑ C ∈ covComps σ M, (C.card - 1) :=
        Finset.sum_congr rfl fun C hC => by rw [hall2 C hC]; decide
      omega
  refine ⟨h3, fun hcard3 => ?_⟩
  have hex3 : ∃ C ∈ covComps σ M, C.card = 3 := by
    by_contra hno
    push Not at hno
    have hall2 : ∀ C ∈ covComps σ M, C.card = 2 := by
      intro C hC
      have h2 := two_le_card_of_mem_covComps σ hM hC
      have h3' := hC_le3 C hC
      have hne3 := hno C hC
      omega
    have hsum_eq : ∑ C ∈ covComps σ M, C.card.choose 2 = ∑ C ∈ covComps σ M, (C.card - 1) :=
      Finset.sum_congr rfl fun C hC => by rw [hall2 C hC]; decide
    omega
  obtain ⟨C0, hC0, hC0_card⟩ := hex3
  have hsing : covComps σ M = {C0} := by
    ext C
    constructor
    · intro hC
      by_contra hne
      have hne' : C ≠ C0 := by simpa using hne
      have h2C := two_le_card_of_mem_covComps σ hM hC
      have hsub : ({C, C0} : Finset _) ⊆ covComps σ M := by
        intro D hD; simp only [mem_insert, mem_singleton] at hD; rcases hD with rfl | rfl <;> assumption
      have hpair : (C.card - 1) + (C0.card - 1) ≤ ∑ D ∈ covComps σ M, (D.card - 1) := by
        calc (C.card - 1) + (C0.card - 1)
            = ∑ D ∈ ({C, C0} : Finset _), (D.card - 1) := by rw [Finset.sum_pair hne']
          _ ≤ ∑ D ∈ covComps σ M, (D.card - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      omega
    · intro hC; simp only [mem_singleton] at hC; exact hC ▸ hC0
  constructor
  · rw [← sum_card_covComps σ M, hsing, Finset.sum_singleton, hC0_card]
  · simp [compCount, hsing]

lemma coverRank_eq_one_of_card_eq_one {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ covEdges G m) (hc : M.card = 1) :
    coverRank σ M = 1 := by
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc
  have hV : covVerts σ {p} = {covSrc p, covDst σ p} := by simp [covVerts]
  have hVcard : (covVerts σ {p}).card = 2 := by
    rw [hV, Finset.card_pair (covSrc_ne_covDst σ (hM (mem_singleton_self p)))]
  have hc1 : compCount σ {p} = 1 := by
    have h1 := compCount_pos_of_nonempty σ (Finset.singleton_nonempty p)
    have h2 : compCount σ {p} ≤ 1 := by simpa using compCount_le_card σ (M := {p})
    omega
  rw [coverRank, hVcard, hc1]

lemma coverRank_eq_two_of_card_eq_two {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ covEdges G m) (hc : M.card = 2) :
    coverRank σ M = 2 := by
  obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hc
  have hp₁ : p₁ ∈ covEdges G m := hM (by simp)
  have hp₂ : p₂ ∈ covEdges G m := hM (by simp)
  have hpair_ne : ({covSrc p₁, covDst σ p₁} : Finset _) ≠ {covSrc p₂, covDst σ p₂} :=
    fun h => hne (covEdge_eq_of_pair_eq σ hp₁ hp₂ h)
  have hV : covVerts σ {p₁, p₂} = {covSrc p₁, covDst σ p₁} ∪ {covSrc p₂, covDst σ p₂} := by
    simp [covVerts]
  have h1 : ({covSrc p₁, covDst σ p₁} : Finset _).card = 2 := Finset.card_pair (covSrc_ne_covDst σ hp₁)
  have h2 : ({covSrc p₂, covDst σ p₂} : Finset _).card = 2 := Finset.card_pair (covSrc_ne_covDst σ hp₂)
  by_cases hdisj : Disjoint ({covSrc p₁, covDst σ p₁} : Finset _) {covSrc p₂, covDst σ p₂}
  · -- Disjoint edges: 4 vertices, 2 components, rank 2.
    have hVcard : (covVerts σ {p₁, p₂}).card = 4 := by
      rw [hV, Finset.card_union_of_disjoint hdisj, h1, h2]
    have hreach_sep : ¬ covReach σ {p₁, p₂} (covSrc p₁) (covSrc p₂) := by
      intro hr
      have hinv : ∀ x y, covReach σ {p₁, p₂} x y →
          x ∈ ({covSrc p₁, covDst σ p₁} : Finset _) → y ∈ ({covSrc p₁, covDst σ p₁} : Finset _) := by
        intro x y hxy hx
        induction hxy with
        | refl => exact hx
        | @tail a b _ hab ih =>
          rcases hab with ⟨q, hq, hq1 | hq2⟩
          · simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · rw [← hq1.2]; simp
            · exfalso
              exact Finset.disjoint_left.mp hdisj ih (hq1.1 ▸ by simp)
          · simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · rw [← hq2.1]; simp
            · exfalso
              exact Finset.disjoint_left.mp hdisj ih (hq2.2 ▸ by simp)
      exact Finset.disjoint_left.mp hdisj (hinv _ _ hr (by simp)) (by simp)
    have hcc_ge : 2 ≤ compCount σ {p₁, p₂} := by
      have hC1 : covCompOf σ {p₁, p₂} (covSrc p₁) ∈ covComps σ {p₁, p₂} :=
        mem_image.mpr ⟨covSrc p₁, mem_biUnion.mpr ⟨p₁, by simp, by simp⟩, rfl⟩
      have hC2 : covCompOf σ {p₁, p₂} (covSrc p₂) ∈ covComps σ {p₁, p₂} :=
        mem_image.mpr ⟨covSrc p₂, mem_biUnion.mpr ⟨p₂, by simp, by simp⟩, rfl⟩
      have hCne : covCompOf σ {p₁, p₂} (covSrc p₁) ≠ covCompOf σ {p₁, p₂} (covSrc p₂) := by
        intro heq
        have hmem : covSrc p₂ ∈ covCompOf σ {p₁, p₂} (covSrc p₁) := by
          rw [heq]; exact mem_covCompOf_self σ _ (mem_biUnion.mpr ⟨p₂, by simp, by simp⟩)
        exact hreach_sep (mem_filter.mp hmem).2
      have hsub : ({covCompOf σ {p₁, p₂} (covSrc p₁), covCompOf σ {p₁, p₂} (covSrc p₂)} : Finset _) ⊆
          covComps σ {p₁, p₂} := by
        intro C hC; simp only [mem_insert, mem_singleton] at hC; rcases hC with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hCne] at this
    have hcc_le : compCount σ {p₁, p₂} ≤ 2 := by
      simpa [Finset.card_pair hne] using compCount_le_card σ (M := {p₁, p₂})
    rw [coverRank, hVcard]; omega
  · -- Sharing a vertex: cannot share both (by `hpair_ne`), so 3 vertices, 1 component, rank 2.
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨z, hz1, hz2⟩ := hdisj
    have hinter_le : (({covSrc p₁, covDst σ p₁} : Finset _) ∩ {covSrc p₂, covDst σ p₂}).card ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (({covSrc p₁, covDst σ p₁} : Finset _) ∩ {covSrc p₂, covDst σ p₂}).card := by omega
      have hle1 : (({covSrc p₁, covDst σ p₁} : Finset _) ∩ {covSrc p₂, covDst σ p₂}).card ≤
          ({covSrc p₁, covDst σ p₁} : Finset _).card := Finset.card_le_card Finset.inter_subset_left
      have heq1 : ({covSrc p₁, covDst σ p₁} : Finset _) ∩ {covSrc p₂, covDst σ p₂} =
          {covSrc p₁, covDst σ p₁} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq2 : ({covSrc p₁, covDst σ p₁} : Finset _) ∩ {covSrc p₂, covDst σ p₂} =
          {covSrc p₂, covDst σ p₂} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hpair_ne (heq1.symm.trans heq2)
    have hinter_pos : 1 ≤ (({covSrc p₁, covDst σ p₁} : Finset _) ∩ {covSrc p₂, covDst σ p₂}).card :=
      Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
    have hVcard : (covVerts σ {p₁, p₂}).card = 3 := by
      have hu := Finset.card_union_add_card_inter ({covSrc p₁, covDst σ p₁} : Finset _)
        {covSrc p₂, covDst σ p₂}
      rw [← hV, h1, h2] at hu
      omega
    -- All vertices in `covVerts σ {p₁, p₂}` are reachable from `z`.
    have hall_reach : ∀ x ∈ covVerts σ {p₁, p₂}, covReach σ {p₁, p₂} z x := by
      intro x hx
      rw [hV, mem_union] at hx
      rcases hx with hx1 | hx2
      · simp only [mem_insert, mem_singleton] at hz1 hx1
        rcases hz1 with rfl | rfl <;> rcases hx1 with rfl | rfl
        · exact covReach_refl _ _ _
        · exact Relation.ReflTransGen.single ⟨p₁, by simp, Or.inl ⟨rfl, rfl⟩⟩
        · exact Relation.ReflTransGen.single ⟨p₁, by simp, Or.inr ⟨rfl, rfl⟩⟩
        · exact covReach_refl _ _ _
      · simp only [mem_insert, mem_singleton] at hz2 hx2
        rcases hz2 with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exact covReach_refl _ _ _
        · exact Relation.ReflTransGen.single ⟨p₂, by simp, Or.inl ⟨rfl, rfl⟩⟩
        · exact Relation.ReflTransGen.single ⟨p₂, by simp, Or.inr ⟨rfl, rfl⟩⟩
        · exact covReach_refl _ _ _
    have hcc1 : compCount σ {p₁, p₂} = 1 := by
      have hsub : covComps σ {p₁, p₂} ⊆ {covCompOf σ {p₁, p₂} z} := by
        intro C hC
        rcases mem_image.mp hC with ⟨x, hx, rfl⟩
        rw [mem_singleton]
        exact covCompOf_eq_of_reach σ _ (covReach_symm σ _ (hall_reach x hx))
      have hle1 : compCount σ {p₁, p₂} ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      have hge1 := compCount_pos_of_nonempty σ (M := {p₁, p₂}) (by simp)
      omega
    rw [coverRank, hVcard, hcc1]

/-! ### Validity Bounds and Disjoint Color-Invariant Splits -/

/-- A cover-edge subset `M` is $k$-valid if every vertex receives at most $k$ forced colors. -/
def IsValid {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m) (k : ℕ)
    (M : Finset (DirEdge n × Fin m)) : Prop :=
  ∀ w : Fin n, (fiberColors σ M w).card ≤ k

lemma weightΦ_eq_zero_of_not_isValid {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {k : ℕ} {M : Finset (DirEdge n × Fin m)} (h : ¬ IsValid σ k M) :
    weightΦ G σ k M = 0 := by
  unfold IsValid at h
  push Not at h
  obtain ⟨w, hw⟩ := h
  unfold weightΦ
  refine Finset.prod_eq_zero (mem_univ w) ?_
  simp [cnt, Nat.not_le.mpr hw]

lemma card_le_of_isValid {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m) {k : ℕ}
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ covEdges G m) (hv : IsValid σ k M) :
    M.card ≤ k * (dirEdges G).card := by
  have hsub : M ⊆ (dirEdges G).biUnion (fun e => (fiberColors σ M e.1).image (fun a => (e, a))) := by
    intro p hpM
    refine mem_biUnion.mpr ⟨p.1, mem_covEdges_iff.mp (hM hpM), mem_image.mpr ⟨p.2, ?_, rfl⟩⟩
    rw [mem_fiberColors_iff]
    exact mem_biUnion.mpr ⟨p, hpM, by simp [covSrc]⟩
  calc M.card
      ≤ ((dirEdges G).biUnion (fun e => (fiberColors σ M e.1).image (fun a => (e, a)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ e ∈ dirEdges G, ((fiberColors σ M e.1).image (fun a => (e, a))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ e ∈ dirEdges G, (fiberColors σ M e.1).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _e ∈ dirEdges G, k := Finset.sum_le_sum fun e _ => hv e.1
    _ = k * (dirEdges G).card := by simp [mul_comm]

lemma card_covVerts_le_of_isValid {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m) {k : ℕ}
    {M : Finset (DirEdge n × Fin m)} (hv : IsValid σ k M) :
    (covVerts σ M).card ≤ k * n := by
  rw [← sum_card_fiberColors σ M]
  calc ∑ w : Fin n, (fiberColors σ M w).card
      ≤ ∑ _w : Fin n, k := Finset.sum_le_sum fun w _ => hv w
    _ = k * n := by simp [mul_comm]

/-- A color subset `A ⊆ Fin m` is `σ`-invariant if every edge permutation maps `A` into `A`. -/
def ColorInvariant {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m) (A : Finset (Fin m)) : Prop :=
  ∀ ⦃e : DirEdge n⦄, e ∈ dirEdges G → ∀ a ∈ A, σ.perm e.1 e.2 a ∈ A

lemma colorInvariant_compl {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m) {A : Finset (Fin m)}
    (hA : ColorInvariant σ A) : ColorInvariant σ (univ \ A) := by
  intro e he a ha
  refine Finset.mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
  have hcard : (A.image (σ.perm e.1 e.2)).card = A.card :=
    Finset.card_image_of_injective A (σ.perm e.1 e.2).injective
  have himg_eq : A.image (σ.perm e.1 e.2) = A :=
    Finset.eq_of_subset_of_card_le
      (fun b hb => by rcases mem_image.mp hb with ⟨x, hx, rfl⟩; exact hA he x hx)
      hcard.ge
  rw [← himg_eq] at hmem
  rcases mem_image.mp hmem with ⟨x, hxA, hxEq⟩
  have hax : x = a := (σ.perm e.1 e.2).injective hxEq
  exact (Finset.mem_sdiff.mp ha).2 (hax ▸ hxA)

lemma covVerts_subset_of_colorInvariant {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {A : Finset (Fin m)} (hA : ColorInvariant σ A)
    {M : Finset (DirEdge n × Fin m)} (hM : M ⊆ dirEdges G ×ˢ A) :
    ∀ x ∈ covVerts σ M, x.2 ∈ A := by
  intro x hx
  rcases mem_biUnion.mp hx with ⟨p, hpM, hxp⟩
  have hp := Finset.mem_product.mp (hM hpM)
  simp only [mem_insert, mem_singleton] at hxp
  rcases hxp with rfl | rfl
  · exact hp.2
  · exact hA hp.1 p.2 hp.2

lemma coverRank_union_colorInvariant {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {A : Finset (Fin m)} (hA : ColorInvariant σ A)
    {M₁ M₂ : Finset (DirEdge n × Fin m)}
    (hM₁ : M₁ ⊆ dirEdges G ×ˢ A) (hM₂ : M₂ ⊆ dirEdges G ×ˢ (univ \ A)) :
    (∀ w : Fin n, (fiberColors σ (M₁ ∪ M₂) w).card =
      (fiberColors σ M₁ w).card + (fiberColors σ M₂ w).card) ∧
    compCount σ (M₁ ∪ M₂) = compCount σ M₁ + compCount σ M₂ ∧
    coverRank σ (M₁ ∪ M₂) = coverRank σ M₁ + coverRank σ M₂ := by
  have hAc := colorInvariant_compl σ hA
  have hV₁ := covVerts_subset_of_colorInvariant σ hA hM₁
  have hV₂ := covVerts_subset_of_colorInvariant σ hAc hM₂
  have hVdisj : Disjoint (covVerts σ M₁) (covVerts σ M₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (hV₂ x hx2)).2 (hV₁ x hx1)
  have hVunion : covVerts σ (M₁ ∪ M₂) = covVerts σ M₁ ∪ covVerts σ M₂ := by
    ext x
    simp only [covVerts, mem_biUnion, mem_union]
    constructor
    · rintro ⟨a, h1 | h2, hx⟩
      · exact Or.inl ⟨a, h1, hx⟩
      · exact Or.inr ⟨a, h2, hx⟩
    · rintro (⟨a, h1, hx⟩ | ⟨a, h2, hx⟩)
      · exact ⟨a, Or.inl h1, hx⟩
      · exact ⟨a, Or.inr h2, hx⟩
  have hfib : ∀ w : Fin n, (fiberColors σ (M₁ ∪ M₂) w).card =
      (fiberColors σ M₁ w).card + (fiberColors σ M₂ w).card := by
    intro w
    have hu : fiberColors σ (M₁ ∪ M₂) w = fiberColors σ M₁ w ∪ fiberColors σ M₂ w := by
      ext a
      simp only [mem_fiberColors_iff, hVunion, mem_union]
    have hd : Disjoint (fiberColors σ M₁ w) (fiberColors σ M₂ w) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rw [mem_fiberColors_iff] at ha1 ha2
      exact Finset.disjoint_left.mp hVdisj ha1 ha2
    rw [hu, Finset.card_union_of_disjoint hd]
  -- Reachability does not cross between `A` and `univ \ A`.
  have hno_cross_A : ∀ x y, covReach σ (M₁ ∪ M₂) x y → x.2 ∈ A →
      y.2 ∈ A ∧ covReach σ M₁ x y := by
    intro x y hr hxA
    induction hr with
    | refl => exact ⟨hxA, Relation.ReflTransGen.refl⟩
    | @tail a b _ hab ih =>
      rcases hab with ⟨p, hp, h1 | h2⟩
      · rcases mem_union.mp hp with hp1 | hp2
        · have hbA : b.2 ∈ A := by
            have := hV₁ b (mem_biUnion.mpr ⟨p, hp1, by simp [h1.2]⟩); exact this
          exact ⟨hbA, Relation.ReflTransGen.tail ih.2 ⟨p, hp1, Or.inl h1⟩⟩
        · exfalso
          have haAc : a.2 ∈ univ \ A := hV₂ a (mem_biUnion.mpr ⟨p, hp2, by simp [h1.1]⟩)
          exact (Finset.mem_sdiff.mp haAc).2 ih.1
      · rcases mem_union.mp hp with hp1 | hp2
        · have hbA : b.2 ∈ A := hV₁ b (mem_biUnion.mpr ⟨p, hp1, by simp [h2.1]⟩)
          exact ⟨hbA, Relation.ReflTransGen.tail ih.2 ⟨p, hp1, Or.inr h2⟩⟩
        · exfalso
          have haAc : a.2 ∈ univ \ A := hV₂ a (mem_biUnion.mpr ⟨p, hp2, by simp [h2.2]⟩)
          exact (Finset.mem_sdiff.mp haAc).2 ih.1
  have hno_cross_Ac : ∀ x y, covReach σ (M₁ ∪ M₂) x y → x.2 ∈ univ \ A →
      y.2 ∈ univ \ A ∧ covReach σ M₂ x y := by
    intro x y hr hxAc
    induction hr with
    | refl => exact ⟨hxAc, Relation.ReflTransGen.refl⟩
    | @tail a b _ hab ih =>
      rcases hab with ⟨p, hp, h1 | h2⟩
      · rcases mem_union.mp hp with hp1 | hp2
        · exfalso
          have haA : a.2 ∈ A := hV₁ a (mem_biUnion.mpr ⟨p, hp1, by simp [h1.1]⟩)
          exact (Finset.mem_sdiff.mp ih.1).2 haA
        · have hbAc : b.2 ∈ univ \ A := hV₂ b (mem_biUnion.mpr ⟨p, hp2, by simp [h1.2]⟩)
          exact ⟨hbAc, Relation.ReflTransGen.tail ih.2 ⟨p, hp2, Or.inl h1⟩⟩
      · rcases mem_union.mp hp with hp1 | hp2
        · exfalso
          have haA : a.2 ∈ A := hV₁ a (mem_biUnion.mpr ⟨p, hp1, by simp [h2.2]⟩)
          exact (Finset.mem_sdiff.mp ih.1).2 haA
        · have hbAc : b.2 ∈ univ \ A := hV₂ b (mem_biUnion.mpr ⟨p, hp2, by simp [h2.1]⟩)
          exact ⟨hbAc, Relation.ReflTransGen.tail ih.2 ⟨p, hp2, Or.inr h2⟩⟩
  have hreach_mono₁ : ∀ x y, covReach σ M₁ x y → covReach σ (M₁ ∪ M₂) x y := fun _ _ h =>
    covReach_mono σ Finset.subset_union_left h
  have hreach_mono₂ : ∀ x y, covReach σ M₂ x y → covReach σ (M₁ ∪ M₂) x y := fun _ _ h =>
    covReach_mono σ Finset.subset_union_right h
  have hcomp_eq₁ : ∀ x ∈ covVerts σ M₁, covCompOf σ (M₁ ∪ M₂) x = covCompOf σ M₁ x := by
    intro x hx
    ext y
    simp only [covCompOf, mem_filter, hVunion, mem_union]
    constructor
    · rintro ⟨hy1 | hy2, hr⟩
      · exact ⟨hy1, (hno_cross_A x y hr (hV₁ x hx)).2⟩
      · exfalso
        exact (Finset.mem_sdiff.mp (hV₂ y hy2)).2 (hno_cross_A x y hr (hV₁ x hx)).1
    · rintro ⟨hy1, hr⟩
      exact ⟨Or.inl hy1, hreach_mono₁ x y hr⟩
  have hcomp_eq₂ : ∀ x ∈ covVerts σ M₂, covCompOf σ (M₁ ∪ M₂) x = covCompOf σ M₂ x := by
    intro x hx
    ext y
    simp only [covCompOf, mem_filter, hVunion, mem_union]
    constructor
    · rintro ⟨hy1 | hy2, hr⟩
      · exfalso
        exact (Finset.mem_sdiff.mp (hno_cross_Ac x y hr (hV₂ x hx)).1).2 (hV₁ y hy1)
      · exact ⟨hy2, (hno_cross_Ac x y hr (hV₂ x hx)).2⟩
    · rintro ⟨hy2, hr⟩
      exact ⟨Or.inr hy2, hreach_mono₂ x y hr⟩
  have hcomps_union : covComps σ (M₁ ∪ M₂) = covComps σ M₁ ∪ covComps σ M₂ := by
    ext C
    simp only [covComps, hVunion, Finset.image_union, mem_union, mem_image]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact Or.inl ⟨x, hx, (hcomp_eq₁ x hx).symm⟩
      · exact Or.inr ⟨x, hx, (hcomp_eq₂ x hx).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact Or.inl ⟨x, hx, hcomp_eq₁ x hx⟩
      · exact Or.inr ⟨x, hx, hcomp_eq₂ x hx⟩
  have hcomps_disj : Disjoint (covComps σ M₁) (covComps σ M₂) := by
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    rcases mem_image.mp hC1 with ⟨x₁, hx₁, rfl⟩
    rcases mem_image.mp hC2 with ⟨x₂, hx₂, heq⟩
    have hx₁_mem : x₁ ∈ covCompOf σ M₂ x₂ := by rw [heq]; exact mem_covCompOf_self σ M₁ hx₁
    exact Finset.disjoint_left.mp hVdisj hx₁ (mem_filter.mp hx₁_mem).1
  have hcc : compCount σ (M₁ ∪ M₂) = compCount σ M₁ + compCount σ M₂ := by
    unfold compCount
    rw [hcomps_union, Finset.card_union_of_disjoint hcomps_disj]
  have hM₁' : M₁ ⊆ covEdges G m := hM₁.trans (Finset.product_subset_product_right (subset_univ A))
  have hM₂' : M₂ ⊆ covEdges G m := hM₂.trans (Finset.product_subset_product_right (subset_univ _))
  have hM₁₂' : M₁ ∪ M₂ ⊆ covEdges G m := Finset.union_subset hM₁' hM₂'
  have hr : coverRank σ (M₁ ∪ M₂) = coverRank σ M₁ + coverRank σ M₂ := by
    have h1 := coverRank_add_compCount σ hM₁'
    have h2 := coverRank_add_compCount σ hM₂'
    have h12 := coverRank_add_compCount σ hM₁₂'
    have hVc : (covVerts σ (M₁ ∪ M₂)).card = (covVerts σ M₁).card + (covVerts σ M₂).card := by
      rw [hVunion, Finset.card_union_of_disjoint hVdisj]
    omega
  exact ⟨hfib, hcc, hr⟩

/-! ### Exact Binomial Ratio & Universal Dirty-Root Tail Bound -/

/-- Exact falling-factorial identity `(m - s).choose (k - s) * m.descFactorial s = m.choose k * k.descFactorial s`. -/
lemma choose_sub_mul_descFactorial (m k s : ℕ) (hs : s ≤ k) (hk : k ≤ m) :
    (m - s).choose (k - s) * m.descFactorial s = m.choose k * k.descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : s ≤ k := by omega
    have h1 : (m - (s + 1)).choose (k - (s + 1)) * (m - s) =
        (m - s).choose (k - s) * (k - s) := by
      have hm_eq : m - s = (m - (s + 1)) + 1 := by omega
      have hk_eq : k - s = (k - (s + 1)) + 1 := by omega
      rw [hm_eq, hk_eq]
      have hsucc := Nat.add_one_mul_choose_eq (m - (s + 1)) (k - (s + 1))
      linarith
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc (m - (s + 1)).choose (k - (s + 1)) * ((m - s) * m.descFactorial s)
        = ((m - (s + 1)).choose (k - (s + 1)) * (m - s)) * m.descFactorial s := by ring
      _ = ((m - s).choose (k - s) * (k - s)) * m.descFactorial s := by rw [h1]
      _ = ((m - s).choose (k - s) * m.descFactorial s) * (k - s) := by ring
      _ = (m.choose k * k.descFactorial s) * (k - s) := by rw [ih hs']
      _ = m.choose k * ((k - s) * k.descFactorial s) := by ring

/-- Exact `ℕ`-inequality: `(m - s).choose (k - s) * m ^ s ≤ m.choose k * k ^ s` for `s ≤ k ≤ m`. -/
lemma choose_sub_mul_pow_le {m k s : ℕ} (hs : s ≤ k) (hk : k ≤ m) :
    (m - s).choose (k - s) * m ^ s ≤ m.choose k * k ^ s := by
  have hdesc : k.descFactorial s * m ^ s ≤ k ^ s * m.descFactorial s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hstep : (k - s) * m ≤ k * (m - s) := by
        have h1 : (k - s) * m + s * m = k * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : s ≤ k)]
        have h2 : k * (m - s) + k * s = k * m := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : s ≤ m)]
        have h3 : k * s ≤ s * m := by
          rw [mul_comm k s]; exact Nat.mul_le_mul_left s hk
        omega
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc (k - s) * k.descFactorial s * (m ^ s * m)
          = ((k - s) * m) * (k.descFactorial s * m ^ s) := by ring
        _ ≤ (k * (m - s)) * (k ^ s * m.descFactorial s) :=
            Nat.mul_le_mul hstep (ih (by omega))
        _ = k ^ s * k * ((m - s) * m.descFactorial s) := by ring
  have hm_desc_pos : 0 < m.descFactorial s := Nat.descFactorial_pos.mpr (by omega)
  have hmul : ((m - s).choose (k - s) * m ^ s) * m.descFactorial s ≤
      (m.choose k * k ^ s) * m.descFactorial s := by
    calc ((m - s).choose (k - s) * m ^ s) * m.descFactorial s
        = ((m - s).choose (k - s) * m.descFactorial s) * m ^ s := by ring
      _ = (m.choose k * k.descFactorial s) * m ^ s := by
          rw [choose_sub_mul_descFactorial m k s hs hk]
      _ = m.choose k * (k.descFactorial s * m ^ s) := by ring
      _ ≤ m.choose k * (k ^ s * m.descFactorial s) := Nat.mul_le_mul_left _ hdesc
      _ = (m.choose k * k ^ s) * m.descFactorial s := by ring
  exact Nat.le_of_mul_le_mul_right hmul hm_desc_pos

/-- Exact identity `m * (m - 1).choose (k - 1) = k * m.choose k` for `1 ≤ k, 1 ≤ m`. -/
lemma mul_choose_sub_one_eq {m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (m : ℝ) * ((m - 1).choose (k - 1) : ℝ) = (k : ℝ) * (m.choose k : ℝ) := by
  have hnat : m * (m - 1).choose (k - 1) = k * m.choose k := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa [mul_comm] using Nat.add_one_mul_choose_eq m' k'
  exact_mod_cast hnat

/-- Upper bound on `weightΦ G σ k M` in terms of `|V_cov(M)|`. -/
lemma weightΦ_le_choose_pow {n m k : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (hk : 1 ≤ k) (hm : k ≤ m) (M : Finset (DirEdge n × Fin m)) :
    (weightΦ G σ k M : ℝ) ≤
      ((m.choose k : ℝ) ^ n) * ((k : ℝ) / (m : ℝ)) ^ (covVerts σ M).card := by
  by_cases hv : IsValid σ k M
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmul_nat : weightΦ G σ k M * m ^ (covVerts σ M).card ≤
        (m.choose k) ^ n * k ^ (covVerts σ M).card := by
      rw [← sum_card_fiberColors σ M]
      unfold weightΦ
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
      have hcard_fin : (m.choose k) ^ n = ∏ _w : Fin n, m.choose k := by simp
      rw [hcard_fin, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun w _ => ?_
      simp only [cnt, ite_eq_left (hv w)]
      exact choose_sub_mul_pow_le (hv w) hm
    have hmul_real : (weightΦ G σ k M : ℝ) * (m : ℝ) ^ (covVerts σ M).card ≤
        ((m.choose k : ℝ) ^ n) * (k : ℝ) ^ (covVerts σ M).card := by
      exact_mod_cast hmul_nat
    rw [div_pow, mul_div_assoc']
    rw [le_div_iff₀ (pow_pos hm_pos _)]
    exact hmul_real
  · rw [weightΦ_eq_zero_of_not_isValid σ hv]
    simp only [Nat.cast_zero]
    positivity

/-- A cover-edge `p` touches `Dirty` if either endpoint's color lies in `Dirty`. -/
def EdgeTouches {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (Dirty : Finset (Fin m)) (p : DirEdge n × Fin m) : Prop :=
  p.2 ∈ Dirty ∨ σ.perm p.1.1 p.1.2 p.2 ∈ Dirty

/-- A cover-edge subset `M` touches `Dirty` if some edge of `M` touches `Dirty`. -/
def SubgraphTouches {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (Dirty : Finset (Fin m)) (M : Finset (DirEdge n × Fin m)) : Prop :=
  ∃ p ∈ M, EdgeTouches σ Dirty p

/-- Growing edge-lists of length `t` rooted at `Dirty` inside `covEdges G m`. -/
noncomputable def growLists {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (Dirty : Finset (Fin m)) : ℕ → Finset (List (DirEdge n × Fin m))
  | 0 => ∅
  | 1 => ((covEdges G m).filter (EdgeTouches σ Dirty)).image (fun p => [p])
  | t + 2 =>
      (growLists G σ Dirty (t + 1)).biUnion fun L =>
        ((covEdges G m).filter fun p =>
          covSrc p ∈ covVerts σ L.toFinset ∨ covDst σ p ∈ covVerts σ L.toFinset).image
          (fun p => p :: L)

lemma growLists_length {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (Dirty : Finset (Fin m)) :
    ∀ t, ∀ L ∈ growLists G σ Dirty t, L.length = t := by
  intro t
  induction t with
  | zero => intro L hL; simp [growLists] at hL
  | succ t ih =>
    cases t with
    | zero =>
      intro L hL
      rcases mem_image.mp hL with ⟨p, _, rfl⟩
      rfl
    | succ t =>
      intro L hL
      rcases mem_biUnion.mp hL with ⟨L', hL', hmem⟩
      rcases mem_image.mp hmem with ⟨p, _, rfl⟩
      simp [ih L' hL']

lemma card_dirtyCovEdges_le {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (Dirty : Finset (Fin m)) :
    ((covEdges G m).filter (EdgeTouches σ Dirty)).card ≤
      2 * (dirEdges G).card * Dirty.card := by
  let S1 := (covEdges G m).filter (fun p => p.2 ∈ Dirty)
  let S2 := (covEdges G m).filter (fun p => σ.perm p.1.1 p.1.2 p.2 ∈ Dirty)
  have hsub : (covEdges G m).filter (EdgeTouches σ Dirty) ⊆ S1 ∪ S2 := by
    intro p hp
    obtain ⟨hpE, ht⟩ := mem_filter.mp hp
    rcases ht with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hpE, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hpE, h2⟩)
  have h1 : S1.card ≤ (dirEdges G).card * Dirty.card := by
    have hsub1 : S1 ⊆ dirEdges G ×ˢ Dirty := by
      intro p hp
      obtain ⟨hpE, hpD⟩ := mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨mem_covEdges_iff.mp hpE, hpD⟩
    exact (Finset.card_le_card hsub1).trans (by rw [Finset.card_product])
  have h2 : S2.card ≤ (dirEdges G).card * Dirty.card := by
    have hinj : S2.card ≤ (dirEdges G ×ˢ Dirty).card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, σ.perm p.1.1 p.1.2 p.2)) ?_ ?_
      · intro p hp
        obtain ⟨hpE, hpD⟩ := mem_filter.mp hp
        have hp1 : p.1 ∈ dirEdges G := mem_covEdges_iff.mp hpE
        exact Finset.mem_product.mpr ⟨hp1, hpD⟩
      · intro p₁ _ p₂ _ hEq
        have he : p₁.1 = p₂.1 := (Prod.mk.inj hEq).1
        have ha : σ.perm p₁.1.1 p₁.1.2 p₁.2 = σ.perm p₂.1.1 p₂.1.2 p₂.2 := (Prod.mk.inj hEq).2
        rw [← he] at ha
        exact Prod.ext he ((σ.perm p₁.1.1 p₁.1.2).injective ha)
    exact hinj.trans (by rw [Finset.card_product])
  calc ((covEdges G m).filter (EdgeTouches σ Dirty)).card
      ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ (dirEdges G).card * Dirty.card + (dirEdges G).card * Dirty.card := Nat.add_le_add h1 h2
    _ = 2 * (dirEdges G).card * Dirty.card := by ring

lemma card_incidentCovEdges_le {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (U : Finset (Fin n × Fin m)) :
    ((covEdges G m).filter (fun p => covSrc p ∈ U ∨ covDst σ p ∈ U)).card ≤
      2 * (dirEdges G).card * U.card := by
  let S1 := (covEdges G m).filter (fun p => covSrc p ∈ U)
  let S2 := (covEdges G m).filter (fun p => covDst σ p ∈ U)
  have hsub : (covEdges G m).filter (fun p => covSrc p ∈ U ∨ covDst σ p ∈ U) ⊆ S1 ∪ S2 := by
    intro p hp
    obtain ⟨hpE, h1 | h2⟩ := mem_filter.mp hp
    · exact mem_union_left _ (mem_filter.mpr ⟨hpE, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hpE, h2⟩)
  have h1 : S1.card ≤ (dirEdges G).card * U.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p => (p.1, covSrc p)) ?_ ?_
    · intro p hp
      obtain ⟨hpE, hpU⟩ := mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨mem_covEdges_iff.mp hpE, hpU⟩
    · intro p₁ _ p₂ _ hEq
      have he : p₁.1 = p₂.1 := congrArg (Prod.fst : DirEdge n × (Fin n × Fin m) → DirEdge n) hEq
      have ha : p₁.2 = p₂.2 := congrArg (fun x : DirEdge n × (Fin n × Fin m) => x.2.2) hEq
      exact Prod.ext he ha
  have h2 : S2.card ≤ (dirEdges G).card * U.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p => (p.1, covDst σ p)) ?_ ?_
    · intro p hp
      obtain ⟨hpE, hpU⟩ := mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨mem_covEdges_iff.mp hpE, hpU⟩
    · intro p₁ _ p₂ _ hEq
      have he : p₁.1 = p₂.1 := congrArg (Prod.fst : DirEdge n × (Fin n × Fin m) → DirEdge n) hEq
      have ha : σ.perm p₁.1.1 p₁.1.2 p₁.2 = σ.perm p₂.1.1 p₂.1.2 p₂.2 :=
        congrArg (fun x : DirEdge n × (Fin n × Fin m) => x.2.2) hEq
      rw [← he] at ha
      exact Prod.ext he ((σ.perm p₁.1.1 p₁.1.2).injective ha)
  calc ((covEdges G m).filter (fun p => covSrc p ∈ U ∨ covDst σ p ∈ U)).card
      ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ (dirEdges G).card * U.card + (dirEdges G).card * U.card := Nat.add_le_add h1 h2
    _ = 2 * (dirEdges G).card * U.card := by ring

lemma card_covVerts_le_two_mul_card {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (M : Finset (DirEdge n × Fin m)) : (covVerts σ M).card ≤ 2 * M.card := by
  calc (covVerts σ M).card
      ≤ ∑ p ∈ M, ({covSrc p, covDst σ p} : Finset _).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ M, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * M.card := by simp [mul_comm]

lemma card_growLists_le {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (Dirty : Finset (Fin m)) (t : ℕ) (ht : 1 ≤ t) :
    (growLists G σ Dirty t).card ≤
      2 * (dirEdges G).card * Dirty.card * (4 * t * (dirEdges G).card) ^ (t - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  clear ht
  induction r with
  | zero =>
    show (growLists G σ Dirty 1).card ≤
      2 * (dirEdges G).card * Dirty.card * (4 * 1 * (dirEdges G).card) ^ 0
    simp only [growLists, pow_zero, mul_one]
    exact Finset.card_image_le.trans (card_dirtyCovEdges_le G σ Dirty)
  | succ r ih =>
    have hstep : (growLists G σ Dirty (r + 2)).card ≤
        (growLists G σ Dirty (r + 1)).card * (4 * (r + 1) * (dirEdges G).card) := by
      simp only [growLists]
      calc ((growLists G σ Dirty (r + 1)).biUnion _).card
          ≤ ∑ L ∈ growLists G σ Dirty (r + 1),
              (((covEdges G m).filter fun p =>
                covSrc p ∈ covVerts σ L.toFinset ∨ covDst σ p ∈ covVerts σ L.toFinset).image
                (fun p => p :: L)).card := Finset.card_biUnion_le
        _ ≤ ∑ L ∈ growLists G σ Dirty (r + 1), (4 * (r + 1) * (dirEdges G).card) := by
            refine Finset.sum_le_sum fun L hL => ?_
            have hLlen := growLists_length G σ Dirty (r + 1) L hL
            have hVle : (covVerts σ L.toFinset).card ≤ 2 * (r + 1) := by
              calc (covVerts σ L.toFinset).card
                  ≤ 2 * L.toFinset.card := card_covVerts_le_two_mul_card σ L.toFinset
                _ ≤ 2 * L.length := Nat.mul_le_mul_left 2 (List.toFinset_card_le L)
                _ = 2 * (r + 1) := by rw [hLlen]
            calc (((covEdges G m).filter _).image _).card
                ≤ ((covEdges G m).filter _).card := Finset.card_image_le
              _ ≤ 2 * (dirEdges G).card * (covVerts σ L.toFinset).card :=
                  card_incidentCovEdges_le G σ _
              _ ≤ 2 * (dirEdges G).card * (2 * (r + 1)) := Nat.mul_le_mul_left _ hVle
              _ = 4 * (r + 1) * (dirEdges G).card := by ring
        _ = (growLists G σ Dirty (r + 1)).card * (4 * (r + 1) * (dirEdges G).card) := by
            simp
    have hpow : (4 * (r + 1) * (dirEdges G).card) ^ r * (4 * (r + 1) * (dirEdges G).card) ≤
        (4 * (r + 2) * (dirEdges G).card) ^ (r + 1) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_left (by nlinarith) (r + 1)
    calc (growLists G σ Dirty (r + 2)).card
        ≤ (growLists G σ Dirty (r + 1)).card * (4 * (r + 1) * (dirEdges G).card) := hstep
      _ ≤ (2 * (dirEdges G).card * Dirty.card * (4 * (r + 1) * (dirEdges G).card) ^ r) *
            (4 * (r + 1) * (dirEdges G).card) :=
          Nat.mul_le_mul_right _ (by simpa using ih)
      _ = 2 * (dirEdges G).card * Dirty.card *
            ((4 * (r + 1) * (dirEdges G).card) ^ r * (4 * (r + 1) * (dirEdges G).card)) := by ring
      _ ≤ 2 * (dirEdges G).card * Dirty.card * (4 * (r + 2) * (dirEdges G).card) ^ (r + 1) :=
          Nat.mul_le_mul_left _ hpow

/-- Every connected cover-subgraph `M` of size `t ≥ 1` touching `Dirty` is produced by `growLists t`. -/
lemma connected_mem_growLists_image {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (Dirty : Finset (Fin m)) {M : Finset (DirEdge n × Fin m)}
    (hM : M ⊆ covEdges G m) (ht : 1 ≤ M.card) (hconn : compCount σ M = 1)
    (htouch : SubgraphTouches σ Dirty M) :
    M ∈ (growLists G σ Dirty M.card).image List.toFinset := by
  -- Every two cover-vertices of `M` are reachable from each other since `compCount σ M = 1`.
  have hall_reach : ∀ x ∈ covVerts σ M, ∀ y ∈ covVerts σ M, covReach σ M x y := by
    intro x hx y hy
    have hC1 : covCompOf σ M x ∈ covComps σ M := mem_image.mpr ⟨x, hx, rfl⟩
    have hC2 : covCompOf σ M y ∈ covComps σ M := mem_image.mpr ⟨y, hy, rfl⟩
    have heq : covCompOf σ M x = covCompOf σ M y :=
      Finset.card_le_one.mp (by unfold compCount at hconn; omega) _ hC1 _ hC2
    have hy_mem : y ∈ covCompOf σ M x := by rw [heq]; exact mem_covCompOf_self σ M hy
    exact (mem_filter.mp hy_mem).2
  -- By induction on `s` (`1 ≤ s ≤ M.card`), build a Nodup list `L ∈ growLists s` with `L.toFinset ⊆ M`.
  have hbuild : ∀ s, 1 ≤ s → s ≤ M.card →
      ∃ L ∈ growLists G σ Dirty s, L.Nodup ∧ L.toFinset ⊆ M := by
    intro s hs1 hsM
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    clear hs1
    induction r with
    | zero =>
      obtain ⟨p, hpM, hpt⟩ := htouch
      refine ⟨[p], mem_image.mpr ⟨p, mem_filter.mpr ⟨hM hpM, hpt⟩, rfl⟩,
        List.nodup_singleton p, by simpa using hpM⟩
    | succ r ih =>
      obtain ⟨L, hLmem, hLnd, hLsub⟩ := ih (by omega)
      have hLcard : L.toFinset.card = r + 1 := by
        rw [List.toFinset_card_of_nodup hLnd, growLists_length G σ Dirty (r + 1) L hLmem]
      have hdiff_ne : (M \ L.toFinset).Nonempty := by
        have hlt : L.toFinset.card < M.card := by omega
        exact Finset.sdiff_nonempty.mpr fun hsub => absurd (Finset.card_le_card hsub) (by omega)
      -- Find an edge `p ∈ M \ L.toFinset` incident to `covVerts σ L.toFinset`.
      obtain ⟨p, hpM, hpNotL, hpInc⟩ :
          ∃ p ∈ M, p ∉ L.toFinset ∧
            (covSrc p ∈ covVerts σ L.toFinset ∨ covDst σ p ∈ covVerts σ L.toFinset) := by
        obtain ⟨q, hq⟩ := hdiff_ne
        obtain ⟨hqM, hqNotL⟩ := Finset.mem_sdiff.mp hq
        by_cases hqsrc : covSrc q ∈ covVerts σ L.toFinset
        · exact ⟨q, hqM, hqNotL, Or.inl hqsrc⟩
        · have hLne : L.toFinset.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨p0, hp0L⟩ := hLne
          have hx0 : covSrc p0 ∈ covVerts σ L.toFinset := mem_biUnion.mpr ⟨p0, hp0L, by simp⟩
          have hx0M : covSrc p0 ∈ covVerts σ M := mem_biUnion.mpr ⟨p0, hLsub hp0L, by simp⟩
          have hyM : covSrc q ∈ covVerts σ M := mem_biUnion.mpr ⟨q, hqM, by simp⟩
          have hr := hall_reach (covSrc p0) hx0M (covSrc q) hyM
          -- Walk along `hr` to find the first step exiting `covVerts σ L.toFinset`.
          have hexit : ∀ u v, covReach σ M u v →
              u ∈ covVerts σ L.toFinset → v ∉ covVerts σ L.toFinset →
              ∃ a b, covAdj σ M a b ∧ a ∈ covVerts σ L.toFinset ∧ b ∉ covVerts σ L.toFinset := by
            intro u v huv
            induction huv with
            | refl => intro hu hnu; exact absurd hu hnu
            | @tail a b _ hab ih_r =>
              intro hu hnb
              by_cases ha : a ∈ covVerts σ L.toFinset
              · exact ⟨a, b, hab, ha, hnb⟩
              · exact ih_r hu ha
          obtain ⟨a, b, ⟨p, hpM, hdir⟩, haIn, hbOut⟩ := hexit _ _ hr hx0 hqsrc
          have hpNotL : p ∉ L.toFinset := fun hpL => by
            rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hbOut (mem_biUnion.mpr ⟨p, hpL, by simp⟩)
            · exact hbOut (mem_biUnion.mpr ⟨p, hpL, by simp⟩)
          rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact ⟨p, hpM, hpNotL, Or.inl haIn⟩
          · exact ⟨p, hpM, hpNotL, Or.inr haIn⟩
      refine ⟨p :: L, ?_, List.nodup_cons.mpr ⟨fun h => hpNotL (List.mem_toFinset.mpr h), hLnd⟩, ?_⟩
      · exact mem_biUnion.mpr ⟨L, hLmem,
          mem_image.mpr ⟨p, mem_filter.mpr ⟨hM hpM, hpInc⟩, rfl⟩⟩
      · intro e he
        simp only [List.toFinset_cons, mem_insert] at he
        rcases he with rfl | heL
        · exact hpM
        · exact hLsub heL
  obtain ⟨L, hLmem, hLnd, hLsub⟩ := hbuild M.card ht le_rfl
  have hLeq : L.toFinset = M := Finset.eq_of_subset_of_card_le hLsub
    (by rw [List.toFinset_card_of_nodup hLnd, growLists_length G σ Dirty M.card L hLmem])
  exact mem_image.mpr ⟨L, hLmem, hLeq⟩

/-- Connected cover-subgraph counting bound touching `Dirty`. -/
lemma card_connected_touching_dirty {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (Dirty : Finset (Fin m)) (t : ℕ) (ht : 1 ≤ t) :
    ((covEdges G m).powerset.filter fun M =>
        M.card = t ∧ compCount σ M = 1 ∧ SubgraphTouches σ Dirty M).card ≤
      2 * (dirEdges G).card * Dirty.card * (4 * t * (dirEdges G).card) ^ (t - 1) := by
  have hsub : (covEdges G m).powerset.filter (fun M =>
      M.card = t ∧ compCount σ M = 1 ∧ SubgraphTouches σ Dirty M) ⊆
      (growLists G σ Dirty t).image List.toFinset := by
    intro M hM
    obtain ⟨hMpow, hcard, hcc, htouch⟩ := mem_filter.mp hM
    rw [← hcard]
    exact connected_mem_growLists_image G σ Dirty (Finset.mem_powerset.mp hMpow)
      (by omega) hcc htouch
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (card_growLists_le G σ Dirty t ht))

/-- Explicit recursive upper bound `compBound Ecard t c` on the number of cover-subgraphs with
`t` edges and `c` components (factoring out `|Dirty| * m^(c - 1)`). -/
def compBound (Ecard : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | t, 1 => 2 * Ecard * (4 * t * Ecard) ^ (t - 1)
  | t, c + 2 =>
      ∑ t1 ∈ Finset.range (t + 1),
        (2 * Ecard * (4 * t1 * Ecard) ^ (t1 - 1)) * compBound Ecard (t - t1) (c + 1)

/-- Splitting off a single connected component `C ∈ covComps σ M` into `M₁ = compEdges σ M C`
and `M₂ = M \ M₁`. -/
lemma split_component {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    {M : Finset (DirEdge n × Fin m)}
    {C : Finset (Fin n × Fin m)} (hC : C ∈ covComps σ M) :
    let M₁ := compEdges σ M C
    let M₂ := M \ M₁
    M₁.Nonempty ∧ M = M₁ ∪ M₂ ∧ Disjoint M₁ M₂ ∧
    compCount σ M₁ = 1 ∧ compCount σ M₂ = compCount σ M - 1 ∧
    covVerts σ M₁ = C := by
  intro M₁ M₂
  rcases mem_image.mp hC with ⟨x0, hx0, rfl⟩
  have hsub : M₁ ⊆ M := Finset.filter_subset _ M
  have hMunion : M = M₁ ∪ M₂ := (Finset.union_sdiff_of_subset hsub).symm
  have hMdisj : Disjoint M₁ M₂ := Finset.disjoint_sdiff
  have hV₁ : covVerts σ M₁ = covCompOf σ M x0 := by
    ext z
    constructor
    · intro hz
      rcases mem_biUnion.mp hz with ⟨p, hp1, hzp⟩
      obtain ⟨hpM, hsrcC⟩ := mem_filter.mp hp1
      simp only [mem_insert, mem_singleton] at hzp
      rcases hzp with rfl | rfl
      · exact hsrcC
      · have hrx := (mem_filter.mp hsrcC).2
        have hdstV : covDst σ p ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hpM, by simp⟩
        exact mem_filter.mpr ⟨hdstV, covReach_trans σ M hrx
          (Relation.ReflTransGen.single ⟨p, hpM, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · intro hz
      obtain ⟨hzV, hrxz⟩ := mem_filter.mp hz
      rcases mem_biUnion.mp hzV with ⟨p, hpM, hzp⟩
      have hsrcC : covSrc p ∈ covCompOf σ M x0 := by
        simp only [mem_insert, mem_singleton] at hzp
        rcases hzp with rfl | rfl
        · exact hz
        · have hsrcV : covSrc p ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hpM, by simp⟩
          exact mem_filter.mpr ⟨hsrcV, covReach_trans σ M hrxz
            (Relation.ReflTransGen.single ⟨p, hpM, Or.inr ⟨rfl, rfl⟩⟩)⟩
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpM, hsrcC⟩, hzp⟩
  have hM₁_ne : M₁.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hVempty : covVerts σ M₁ = ∅ := by simp [hne, covVerts]
    have hx0_mem : x0 ∈ covVerts σ M₁ := hV₁.symm ▸ mem_covCompOf_self σ M hx0
    rw [hVempty] at hx0_mem
    exact Finset.notMem_empty x0 hx0_mem
  have hV₂ : covVerts σ M₂ = covVerts σ M \ covCompOf σ M x0 := by
    ext z
    constructor
    · intro hz
      rcases mem_biUnion.mp hz with ⟨p, hp2, hzp⟩
      obtain ⟨hpM, hpNot1⟩ := Finset.mem_sdiff.mp hp2
      have hsrcNotC : covSrc p ∉ covCompOf σ M x0 := fun h => hpNot1 (mem_filter.mpr ⟨hpM, h⟩)
      have hzV : z ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hpM, hzp⟩
      refine Finset.mem_sdiff.mpr ⟨hzV, fun hzC => ?_⟩
      simp only [mem_insert, mem_singleton] at hzp
      rcases hzp with rfl | rfl
      · exact hsrcNotC hzC
      · have hsrcV : covSrc p ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hpM, by simp⟩
        exact hsrcNotC (mem_filter.mpr ⟨hsrcV, covReach_trans σ M (mem_filter.mp hzC).2
          (Relation.ReflTransGen.single ⟨p, hpM, Or.inr ⟨rfl, rfl⟩⟩)⟩)
    · intro hz
      obtain ⟨hzV, hzNotC⟩ := Finset.mem_sdiff.mp hz
      rcases mem_biUnion.mp hzV with ⟨p, hpM, hzp⟩
      have hpNot1 : p ∉ M₁ := fun hp1 => hzNotC (hV₁ ▸ mem_biUnion.mpr ⟨p, hp1, hzp⟩)
      exact mem_biUnion.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpM, hpNot1⟩, hzp⟩
  -- Reachability in `M₁` coincides with reachability in `M` on `covCompOf σ M x0`,
  -- and reachability in `M₂` coincides with reachability in `M` on `covVerts σ M \ covCompOf σ M x0`.
  have hreach₁ : ∀ u v, covReach σ M u v → u ∈ covCompOf σ M x0 → covReach σ M₁ u v := by
    intro u v hr hu
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hr_ua hab ih =>
      have haC : a ∈ covCompOf σ M x0 := by
        have haV : a ∈ covVerts σ M := by
          rcases hab with ⟨p, hpM, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ <;> exact mem_biUnion.mpr ⟨p, hpM, by simp⟩
        exact mem_filter.mpr ⟨haV, covReach_trans σ M (mem_filter.mp hu).2 hr_ua⟩
      rcases hab with ⟨p, hpM, h1 | h2⟩
      · exact Relation.ReflTransGen.tail ih ⟨p, mem_filter.mpr ⟨hpM, h1.1 ▸ haC⟩, Or.inl h1⟩
      · have hsrcC : covSrc p ∈ covCompOf σ M x0 := by
          have hsrcV : covSrc p ∈ covVerts σ M := mem_biUnion.mpr ⟨p, hpM, by simp⟩
          exact mem_filter.mpr ⟨hsrcV, covReach_trans σ M (mem_filter.mp haC).2
            (Relation.ReflTransGen.single ⟨p, hpM, Or.inr ⟨rfl, h2.2⟩⟩)⟩
        exact Relation.ReflTransGen.tail ih ⟨p, mem_filter.mpr ⟨hpM, hsrcC⟩, Or.inr h2⟩
  have hreach₂ : ∀ u v, covReach σ M u v → u ∉ covCompOf σ M x0 → covReach σ M₂ u v := by
    intro u v hr hu
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hr_ua hab ih =>
      have haNotC : a ∉ covCompOf σ M x0 := fun haC =>
        hu (mem_filter.mpr ⟨(by
          by_cases huv : u = a
          · exact huv ▸ (mem_filter.mp haC).1
          · cases hr_ua using Relation.ReflTransGen.head_induction_on with
            | refl => exact absurd rfl huv
            | @head u' w' huw _ _ =>
              rcases huw with ⟨q, hqM, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ <;> exact mem_biUnion.mpr ⟨q, hqM, by simp⟩),
          covReach_trans σ M (mem_filter.mp haC).2 (covReach_symm σ M hr_ua)⟩)
      rcases hab with ⟨p, hpM, h1 | h2⟩
      · have hpNot1 : p ∉ M₁ := fun hp1 => haNotC (h1.1 ▸ (mem_filter.mp hp1).2)
        exact Relation.ReflTransGen.tail ih ⟨p, Finset.mem_sdiff.mpr ⟨hpM, hpNot1⟩, Or.inl h1⟩
      · have hpNot1 : p ∉ M₁ := fun hp1 =>
          haNotC (hV₁ ▸ mem_biUnion.mpr ⟨p, hp1, by simp [h2.2]⟩)
        exact Relation.ReflTransGen.tail ih ⟨p, Finset.mem_sdiff.mpr ⟨hpM, hpNot1⟩, Or.inr h2⟩
  have hcc₁ : compCount σ M₁ = 1 := by
    have hcomps1 : covComps σ M₁ = {covCompOf σ M x0} := by
      ext D
      simp only [covComps, mem_image, mem_singleton]
      constructor
      · rintro ⟨y, hy1, rfl⟩
        ext z
        change z ∈ (covVerts σ M₁).filter (covReach σ M₁ y) ↔ z ∈ covCompOf σ M x0
        rw [mem_filter, hV₁]
        constructor
        · intro ⟨hzC, _⟩; exact hzC
        · intro hzC
          have hyC : y ∈ covCompOf σ M x0 := hV₁ ▸ hy1
          exact ⟨hzC, hreach₁ y z (covReach_trans σ M (covReach_symm σ M (mem_filter.mp hyC).2)
            (mem_filter.mp hzC).2) hyC⟩
      · rintro rfl
        refine ⟨x0, hV₁.symm ▸ mem_covCompOf_self σ M hx0, ?_⟩
        ext z
        change z ∈ (covVerts σ M₁).filter (covReach σ M₁ x0) ↔ z ∈ covCompOf σ M x0
        rw [mem_filter, hV₁]
        constructor
        · intro ⟨hzC, _⟩; exact hzC
        · intro hzC
          exact ⟨hzC, hreach₁ x0 z (mem_filter.mp hzC).2 (mem_covCompOf_self σ M hx0)⟩
    simp [compCount, hcomps1]
  have hcc₂ : compCount σ M₂ = compCount σ M - 1 := by
    have hcomps2 : covComps σ M₂ = (covComps σ M).erase (covCompOf σ M x0) := by
      ext D
      simp only [covComps, mem_image, mem_erase]
      constructor
      · rintro ⟨y, hy2, rfl⟩
        obtain ⟨hyV, hyNotC⟩ := Finset.mem_sdiff.mp (hV₂ ▸ hy2)
        have hEqD : covCompOf σ M₂ y = covCompOf σ M y := by
          ext z
          change z ∈ (covVerts σ M₂).filter (covReach σ M₂ y) ↔
            z ∈ (covVerts σ M).filter (covReach σ M y)
          rw [mem_filter, mem_filter, hV₂, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hzV, _⟩, hr2⟩
            exact ⟨hzV, covReach_mono σ Finset.sdiff_subset hr2⟩
          · rintro ⟨hzV, hr⟩
            have hzNotC : z ∉ covCompOf σ M x0 := fun hzC =>
              hyNotC (mem_filter.mpr ⟨hyV, covReach_trans σ M (mem_filter.mp hzC).2 (covReach_symm σ M hr)⟩)
            exact ⟨⟨hzV, hzNotC⟩, hreach₂ y z hr hyNotC⟩
        refine ⟨?_, y, hyV, hEqD.symm⟩
        intro hEq
        have hyIn : y ∈ covCompOf σ M x0 := by rw [← hEq, hEqD]; exact mem_covCompOf_self σ M hyV
        exact hyNotC hyIn
      · rintro ⟨hDne, y, hyV, rfl⟩
        have hyNotC : y ∉ covCompOf σ M x0 := fun hyC =>
          hDne (covCompOf_eq_of_reach σ M (covReach_symm σ M (mem_filter.mp hyC).2))
        refine ⟨y, hV₂.symm ▸ Finset.mem_sdiff.mpr ⟨hyV, hyNotC⟩, ?_⟩
        ext z
        change z ∈ (covVerts σ M₂).filter (covReach σ M₂ y) ↔
          z ∈ (covVerts σ M).filter (covReach σ M y)
        rw [mem_filter, mem_filter, hV₂, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hzV, _⟩, hr2⟩
          exact ⟨hzV, covReach_mono σ Finset.sdiff_subset hr2⟩
        · rintro ⟨hzV, hr⟩
          have hzNotC : z ∉ covCompOf σ M x0 := fun hzC =>
            hyNotC (mem_filter.mpr ⟨hyV, covReach_trans σ M (mem_filter.mp hzC).2 (covReach_symm σ M hr)⟩)
          exact ⟨⟨hzV, hzNotC⟩, hreach₂ y z hr hyNotC⟩
    unfold compCount
    rw [hcomps2, Finset.card_erase_of_mem hC]
  exact ⟨hM₁_ne, hMunion, hMdisj, hcc₁, hcc₂, hV₁⟩

/-- General multi-component dirty-root counting bound:
`#{M ⊆ covEdges | |M| = t, compCount M = c, M touches Dirty} ≤ compBound |E| t c * |Dirty| * m^(c - 1)`. -/
lemma card_comps_touching_dirty {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (c : ℕ) (hc : 1 ≤ c) :
    ∀ (t : ℕ) (Dirty : Finset (Fin m)),
      ((covEdges G m).powerset.filter fun M =>
          M.card = t ∧ compCount σ M = c ∧ SubgraphTouches σ Dirty M).card ≤
        compBound (dirEdges G).card t c * Dirty.card * m ^ (c - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  clear hc
  induction r with
  | zero =>
    intro t Dirty
    show ((covEdges G m).powerset.filter fun M =>
        M.card = t ∧ compCount σ M = 1 ∧ SubgraphTouches σ Dirty M).card ≤
      compBound (dirEdges G).card t 1 * Dirty.card * m ^ 0
    by_cases ht : 1 ≤ t
    · simp only [compBound, pow_zero, mul_one]
      have h := card_connected_touching_dirty G σ Dirty t ht
      calc _ ≤ 2 * (dirEdges G).card * Dirty.card * (4 * t * (dirEdges G).card) ^ (t - 1) := h
        _ = 2 * (dirEdges G).card * (4 * t * (dirEdges G).card) ^ (t - 1) * Dirty.card := by ring
    · have ht0 : t = 0 := by omega
      subst ht0
      have hemp : (covEdges G m).powerset.filter (fun M =>
          M.card = 0 ∧ compCount σ M = 1 ∧ SubgraphTouches σ Dirty M) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro M hM
        obtain ⟨_, hc0, hcc1, _⟩ := mem_filter.mp hM
        rw [Finset.card_eq_zero.mp hc0] at hcc1
        simp [compCount, covComps, covVerts] at hcc1
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  | succ r ih =>
    intro t Dirty
    let S1 (t1 : ℕ) := (covEdges G m).powerset.filter fun M1 =>
      M1.card = t1 ∧ compCount σ M1 = 1 ∧ SubgraphTouches σ Dirty M1
    let S2 (t1 : ℕ) := (covEdges G m).powerset.filter fun M2 =>
      M2.card = t - t1 ∧ compCount σ M2 = r + 1 ∧ SubgraphTouches σ univ M2
    have hsub : (covEdges G m).powerset.filter (fun M =>
        M.card = t ∧ compCount σ M = r + 2 ∧ SubgraphTouches σ Dirty M) ⊆
        (Finset.range (t + 1)).biUnion fun t1 =>
          (S1 t1 ×ˢ S2 t1).image fun p => p.1 ∪ p.2 := by
      intro M hM
      obtain ⟨hMpow, hMcard, hMcc, ⟨p0, hp0M, hp0t⟩⟩ := mem_filter.mp hM
      have hMsub := Finset.mem_powerset.mp hMpow
      have hsrcV : covSrc p0 ∈ covVerts σ M := mem_biUnion.mpr ⟨p0, hp0M, by simp⟩
      have hC : covCompOf σ M (covSrc p0) ∈ covComps σ M := mem_image.mpr ⟨covSrc p0, hsrcV, rfl⟩
      obtain ⟨hM₁_ne, hMunion, hMdisj, hcc₁, hcc₂, _⟩ := split_component σ hC
      set M₁ := compEdges σ M (covCompOf σ M (covSrc p0))
      set M₂ := M \ M₁
      have hp0_M₁ : p0 ∈ M₁ := mem_filter.mpr ⟨hp0M, mem_covCompOf_self σ M hsrcV⟩
      have hM₁_sub : M₁ ⊆ M := Finset.filter_subset _ M
      have hM₂_sub : M₂ ⊆ M := Finset.sdiff_subset
      have ht1_le : M₁.card ≤ t := by rw [← hMcard]; exact Finset.card_le_card hM₁_sub
      have hM₂_card : M₂.card = t - M₁.card := by
        have hadd := Finset.card_union_of_disjoint hMdisj
        rw [← hMunion, hMcard] at hadd
        omega
      have hM₂_cc : compCount σ M₂ = r + 1 := by
        change compCount σ M₂ = compCount σ M - 1 at hcc₂
        omega
      have hM₂_ne : M₂.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne] at hM₂_cc
        simp [compCount, covComps, covVerts] at hM₂_cc
      obtain ⟨q0, hq0⟩ := hM₂_ne
      refine mem_biUnion.mpr ⟨M₁.card, mem_range.mpr (by omega),
        mem_image.mpr ⟨(M₁, M₂), Finset.mem_product.mpr ⟨?_, ?_⟩, hMunion.symm⟩⟩
      · exact mem_filter.mpr ⟨Finset.mem_powerset.mpr (hM₁_sub.trans hMsub), rfl, hcc₁,
          ⟨p0, hp0_M₁, hp0t⟩⟩
      · exact mem_filter.mpr ⟨Finset.mem_powerset.mpr (hM₂_sub.trans hMsub), hM₂_card,
          hM₂_cc, ⟨q0, hq0, Or.inl (mem_univ _)⟩⟩
    calc ((covEdges G m).powerset.filter _).card
        ≤ ((Finset.range (t + 1)).biUnion fun t1 =>
            (S1 t1 ×ˢ S2 t1).image fun p => p.1 ∪ p.2).card := Finset.card_le_card hsub
      _ ≤ ∑ t1 ∈ Finset.range (t + 1), ((S1 t1 ×ˢ S2 t1).image fun p => p.1 ∪ p.2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t1 ∈ Finset.range (t + 1), (S1 t1).card * (S2 t1).card := by
          refine Finset.sum_le_sum fun t1 _ => Finset.card_image_le.trans (by rw [Finset.card_product])
      _ ≤ ∑ t1 ∈ Finset.range (t + 1),
            (2 * (dirEdges G).card * (4 * t1 * (dirEdges G).card) ^ (t1 - 1) * Dirty.card) *
            (compBound (dirEdges G).card (t - t1) (r + 1) * m * m ^ r) := by
          refine Finset.sum_le_sum fun t1 _ => Nat.mul_le_mul ?_ ?_
          · by_cases ht1 : 1 ≤ t1
            · have h := card_connected_touching_dirty G σ Dirty t1 ht1
              calc (S1 t1).card
                  ≤ 2 * (dirEdges G).card * Dirty.card * (4 * t1 * (dirEdges G).card) ^ (t1 - 1) := h
                _ = 2 * (dirEdges G).card * (4 * t1 * (dirEdges G).card) ^ (t1 - 1) * Dirty.card := by ring
            · have ht10 : t1 = 0 := by omega
              subst ht10
              have hemp : S1 0 = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro M hM
                obtain ⟨_, hc0, hcc1, _⟩ := mem_filter.mp hM
                rw [Finset.card_eq_zero.mp hc0] at hcc1
                simp [compCount, covComps, covVerts] at hcc1
              simp [hemp]
          · simpa [Finset.card_univ, Fintype.card_fin] using ih (t - t1) univ
      _ = compBound (dirEdges G).card t (r + 2) * Dirty.card * m ^ (r + 1) := by
          simp only [compBound, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t1 _ => ?_
          rw [pow_succ]; ring

/-- Explicit tail constant `tailConst G k` (independent of `m`, `σ`, `Dirty`, `R`). -/
noncomputable def tailConst {n : ℕ} (G : FinGraph (Fin n)) (k : ℕ) : ℝ :=
  (∑ t ∈ Finset.range (k * (dirEdges G).card + 1),
    ∑ c ∈ Finset.range (k * (dirEdges G).card + 1),
      (compBound (dirEdges G).card t c : ℝ)) * (k : ℝ) ^ (k * n)

lemma tailConst_nonneg {n : ℕ} (G : FinGraph (Fin n)) (k : ℕ) : 0 ≤ tailConst G k := by
  unfold tailConst
  positivity

/-- **Master Dirty-Root Tail Bound**: for ANY graph `G` on `Fin n`, `1 ≤ k ≤ m`, cover `σ`,
color subset `Dirty`, and rank threshold `R`, the total weight of all cover-subgraphs with
`coverRank ≥ R`, `compCount ≥ 1`, and touching `Dirty` is bounded by
`tailConst G k * Dirty.card * (m.choose k)^n / m^(R + 1)`. -/
theorem dirty_tail_bound {n m k : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (hk : 1 ≤ k) (hm : k ≤ m) (Dirty : Finset (Fin m)) (R : ℕ) :
    ∑ M ∈ (covEdges G m).powerset.filter (fun M =>
        R ≤ coverRank σ M ∧ 1 ≤ compCount σ M ∧ SubgraphTouches σ Dirty M),
        (weightΦ G σ k M : ℝ) ≤
      tailConst G k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ (R + 1) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- Drop invalid terms (they have weight 0).
  let Tset := (covEdges G m).powerset.filter (fun M =>
    R ≤ coverRank σ M ∧ 1 ≤ compCount σ M ∧ SubgraphTouches σ Dirty M ∧ IsValid σ k M)
  have hdrop : ∑ M ∈ (covEdges G m).powerset.filter (fun M =>
        R ≤ coverRank σ M ∧ 1 ≤ compCount σ M ∧ SubgraphTouches σ Dirty M),
        (weightΦ G σ k M : ℝ) = ∑ M ∈ Tset, (weightΦ G σ k M : ℝ) := by
    symm
    refine Finset.sum_subset (fun M hM => by
      obtain ⟨h1, h2, h3, h4, _⟩ := mem_filter.mp hM
      exact mem_filter.mpr ⟨h1, h2, h3, h4⟩) ?_
    intro M hM hnotT
    obtain ⟨hMpow, h1, h2, h3⟩ := mem_filter.mp hM
    have hnotV : ¬ IsValid σ k M := fun hv => hnotT (mem_filter.mpr ⟨hMpow, h1, h2, h3, hv⟩)
    simp [weightΦ_eq_zero_of_not_isValid σ hnotV]
  rw [hdrop]
  -- Group `Tset` by `(M.card, compCount σ M)` inside `range (k * |E| + 1) × range (k * |E| + 1)`.
  let B := k * (dirEdges G).card + 1
  let fiber (t c : ℕ) := Tset.filter (fun M => M.card = t ∧ compCount σ M = c)
  have hpart : Tset = (Finset.range B ×ˢ Finset.range B).biUnion (fun tc => fiber tc.1 tc.2) := by
    ext M
    simp only [mem_biUnion, Finset.mem_product, mem_range, fiber, mem_filter]
    constructor
    · intro hM
      obtain ⟨hMpow, _, _, _, hv⟩ := mem_filter.mp hM
      have ht := card_le_of_isValid σ (Finset.mem_powerset.mp hMpow) hv
      have hc := (compCount_le_card σ (M := M)).trans ht
      exact ⟨(M.card, compCount σ M), ⟨by omega, by omega⟩, hM, rfl, rfl⟩
    · rintro ⟨_, _, hM, _, _⟩; exact hM
  have hdisj : ((Finset.range B ×ˢ Finset.range B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun tc => fiber tc.1 tc.2) := by
    intro a _ b _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro M hMa hMb
    obtain ⟨_, h1a, h2a⟩ := mem_filter.mp hMa
    obtain ⟨_, h1b, h2b⟩ := mem_filter.mp hMb
    exact hne (Prod.ext (h1a.symm.trans h1b) (h2a.symm.trans h2b))
  rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_product]
  have hterm : ∀ t ∈ Finset.range B, ∀ c ∈ Finset.range B,
      ∑ M ∈ fiber t c, (weightΦ G σ k M : ℝ) ≤
        (compBound (dirEdges G).card t c : ℝ) * (k : ℝ) ^ (k * n) *
          (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ (R + 1) := by
    intro t _ c _
    by_cases hc : 1 ≤ c
    · -- Each `M ∈ fiber t c` has `(covVerts σ M).card = coverRank σ M + c ≥ R + c` and `≤ k * n`.
      have heach : ∀ M ∈ fiber t c,
          (weightΦ G σ k M : ℝ) ≤
            ((m.choose k : ℝ) ^ n) * (k : ℝ) ^ (k * n) / (m : ℝ) ^ (R + c) := by
        intro M hM
        obtain ⟨hMT, _, hMcc⟩ := mem_filter.mp hM
        obtain ⟨hMpow, hMr, _, _, hMv⟩ := mem_filter.mp hMT
        have hV_le : (covVerts σ M).card ≤ k * n := card_covVerts_le_of_isValid σ hMv
        have hV_ge : R + c ≤ (covVerts σ M).card := by
          have := coverRank_add_compCount σ (Finset.mem_powerset.mp hMpow); omega
        have hw := weightΦ_le_choose_pow G σ hk hm M
        rw [div_pow, mul_div_assoc'] at hw
        have hk_pow : (k : ℝ) ^ (covVerts σ M).card ≤ (k : ℝ) ^ (k * n) :=
          pow_le_pow_right₀ hk_ge1 hV_le
        have hm_pow : (m : ℝ) ^ (R + c) ≤ (m : ℝ) ^ (covVerts σ M).card :=
          pow_le_pow_right₀ hm_ge1 hV_ge
        have hch_nn : (0 : ℝ) ≤ (m.choose k : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) _
        have hkn_nn : (0 : ℝ) ≤ (k : ℝ) ^ (k * n) := pow_nonneg (Nat.cast_nonneg _) _
        have hmV_nn : (0 : ℝ) ≤ (m : ℝ) ^ (covVerts σ M).card := pow_nonneg hm_pos.le _
        have hmR_pos : (0 : ℝ) < (m : ℝ) ^ (R + c) := pow_pos hm_pos _
        calc (weightΦ G σ k M : ℝ)
            ≤ ((m.choose k : ℝ) ^ n) * (k : ℝ) ^ (covVerts σ M).card / (m : ℝ) ^ (covVerts σ M).card := hw
          _ ≤ ((m.choose k : ℝ) ^ n) * (k : ℝ) ^ (k * n) / (m : ℝ) ^ (covVerts σ M).card :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_pow hch_nn) hmV_nn
          _ ≤ ((m.choose k : ℝ) ^ n) * (k : ℝ) ^ (k * n) / (m : ℝ) ^ (R + c) :=
              div_le_div_of_nonneg_left (mul_nonneg hch_nn hkn_nn) hmR_pos hm_pow
      have hcard_f : (fiber t c).card ≤ compBound (dirEdges G).card t c * Dirty.card * m ^ (c - 1) := by
        have hsub_f : fiber t c ⊆ (covEdges G m).powerset.filter (fun M =>
            M.card = t ∧ compCount σ M = c ∧ SubgraphTouches σ Dirty M) := by
          intro M hM
          obtain ⟨hMT, hMt, hMc⟩ := mem_filter.mp hM
          obtain ⟨hMpow, _, _, hMtouch, _⟩ := mem_filter.mp hMT
          exact mem_filter.mpr ⟨hMpow, hMt, hMc, hMtouch⟩
        exact (Finset.card_le_card hsub_f).trans (card_comps_touching_dirty G σ c hc t Dirty)
      have hcard_r : ((fiber t c).card : ℝ) ≤
          (compBound (dirEdges G).card t c : ℝ) * (Dirty.card : ℝ) * (m : ℝ) ^ (c - 1) := by
        exact_mod_cast hcard_f
      have hfac_nn : (0 : ℝ) ≤ ((m.choose k : ℝ) ^ n) * (k : ℝ) ^ (k * n) / (m : ℝ) ^ (R + c) :=
        div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
          (pow_nonneg hm_pos.le _)
      calc ∑ M ∈ fiber t c, (weightΦ G σ k M : ℝ)
          ≤ ∑ _M ∈ fiber t c, (((m.choose k : ℝ) ^ n) * (k : ℝ) ^ (k * n) / (m : ℝ) ^ (R + c)) :=
            Finset.sum_le_sum heach
        _ = ((fiber t c).card : ℝ) * (((m.choose k : ℝ) ^ n) * (k : ℝ) ^ (k * n) / (m : ℝ) ^ (R + c)) := by
            simp
        _ ≤ ((compBound (dirEdges G).card t c : ℝ) * (Dirty.card : ℝ) * (m : ℝ) ^ (c - 1)) *
              (((m.choose k : ℝ) ^ n) * (k : ℝ) ^ (k * n) / (m : ℝ) ^ (R + c)) :=
            mul_le_mul_of_nonneg_right hcard_r hfac_nn
        _ = (compBound (dirEdges G).card t c : ℝ) * (k : ℝ) ^ (k * n) *
              (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ (R + 1) := by
            have hexp : R + c = (R + 1) + (c - 1) := by omega
            rw [hexp, pow_add]
            have hm1 : (m : ℝ) ^ (c - 1) ≠ 0 := pow_ne_zero _ hm_pos.ne'
            field_simp [hm1]
    · have hemp : fiber t c = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro M hM
        obtain ⟨hMT, _, hMc⟩ := mem_filter.mp hM
        have h1 := (mem_filter.mp hMT).2.2.1
        omega
      rw [hemp, Finset.sum_empty]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
          (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hm_pos.le _)
  calc ∑ t ∈ Finset.range B, ∑ c ∈ Finset.range B, ∑ M ∈ fiber t c, (weightΦ G σ k M : ℝ)
      ≤ ∑ t ∈ Finset.range B, ∑ c ∈ Finset.range B,
          ((compBound (dirEdges G).card t c : ℝ) * (k : ℝ) ^ (k * n) *
            (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ (R + 1)) :=
        Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun c hc => hterm t ht c hc
    _ = tailConst G k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ (R + 1) := by
        unfold tailConst
        simp_rw [← Finset.sum_div, ← Finset.sum_mul]
        ring

/-! ### Exact Rank $\le 2$ Triangle Holonomy-Defect Formula -/

/-- Canonically oriented triangles `(u, v, w)` (`u < v < w`) of `G : FinGraph (Fin n)`. -/
noncomputable def dirTriangles {n : ℕ} (G : FinGraph (Fin n)) :
    Finset (Fin n × Fin n × Fin n) :=
  univ.filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2

/-- Color `a` closes the holonomy around triangle `t = (u, v, w)`. -/
def triOk {n m : ℕ} {G : FinGraph (Fin n)} (σ : Cover G m)
    (t : Fin n × Fin n × Fin n) (a : Fin m) : Prop :=
  σ.perm t.2.1 t.2.2 (σ.perm t.1 t.2.1 a) = σ.perm t.1 t.2.2 a

/-- Total triangle holonomy defect $D(G, \sigma) = \sum_{T} (m - |\mathrm{Fix}(h_T(\sigma))|)$. -/
noncomputable def triangleDefect {n m : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m) : ℕ :=
  ∑ t ∈ dirTriangles G, (univ.filter fun a : Fin m => ¬ triOk σ t a).card

lemma triangleDefect_canonical {n m : ℕ} (G : FinGraph (Fin n)) :
    triangleDefect G (canonicalCover G m) = 0 := by
  unfold triangleDefect
  refine Finset.sum_eq_zero fun t _ => ?_
  simp [triOk, canonicalCover]

/-- The sum of `weightΦ G σ k M` over all 2-edge subsets `M ⊆ covEdges G m` is independent of `σ`. -/
lemma sum_card_two_indep {n m k : ℕ} (G : FinGraph (Fin n)) (σ₁ σ₂ : Cover G m) :
    ∑ M ∈ (covEdges G m).powersetCard 2, (weightΦ G σ₁ k M : ℝ) =
    ∑ M ∈ (covEdges G m).powersetCard 2, (weightΦ G σ₂ k M : ℝ) := by
  -- Compare doubled ordered sums `∑ p₁ ∈ covEdges, ∑ p₂ ∈ covEdges \ {p₁}, weightΦ {p₁, p₂}`.
  have hdouble : ∀ σ : Cover G m,
      2 * ∑ M ∈ (covEdges G m).powersetCard 2, (weightΦ G σ k M : ℝ) =
      ∑ e₁ ∈ dirEdges G, ∑ e₂ ∈ dirEdges G,
        ∑ a₁ : Fin m, ∑ a₂ : Fin m,
          if (e₁, a₁) ≠ (e₂, a₂) then (weightΦ G σ k {(e₁, a₁), (e₂, a₂)} : ℝ) else 0 := by
    intro σ
    let ord := (covEdges G m ×ˢ covEdges G m).filter (fun q => q.1 ≠ q.2)
    have h1 : ∑ q ∈ ord, (weightΦ G σ k {q.1, q.2} : ℝ) =
        ∑ e₁ ∈ dirEdges G, ∑ e₂ ∈ dirEdges G,
          ∑ a₁ : Fin m, ∑ a₂ : Fin m,
            if (e₁, a₁) ≠ (e₂, a₂) then (weightΦ G σ k {(e₁, a₁), (e₂, a₂)} : ℝ) else 0 := by
      rw [Finset.sum_filter, Finset.sum_product]
      simp only [covEdges, Finset.sum_product]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.sum_comm]
    rw [← h1]
    -- Each `{p₁, p₂} ∈ powersetCard 2` has exactly 2 ordered pairs `(p₁, p₂)` and `(p₂, p₁)` in `ord`.
    have hfib : ∀ M ∈ (covEdges G m).powersetCard 2,
        ∑ q ∈ ord.filter (fun q => ({q.1, q.2} : Finset _) = M), (weightΦ G σ k {q.1, q.2} : ℝ) =
        2 * (weightΦ G σ k M : ℝ) := by
      intro M hM
      obtain ⟨hMsub, hMcard⟩ := Finset.mem_powersetCard.mp hM
      obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hMcard
      have hp₁ : p₁ ∈ covEdges G m := hMsub (by simp)
      have hp₂ : p₂ ∈ covEdges G m := hMsub (by simp)
      have hset : ord.filter (fun q => ({q.1, q.2} : Finset _) = {p₁, p₂}) = {(p₁, p₂), (p₂, p₁)} := by
        ext ⟨q₁, q₂⟩
        simp only [ord, mem_filter, Finset.mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hqne⟩, hEq⟩
          have h1m : q₁ ∈ ({p₁, p₂} : Finset _) := by rw [← hEq]; simp
          have h2m : q₂ ∈ ({p₁, p₂} : Finset _) := by rw [← hEq]; simp
          simp only [mem_insert, mem_singleton] at h1m h2m
          rcases h1m with rfl | rfl <;> rcases h2m with rfl | rfl
          · exact absurd rfl hqne
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hqne
        · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
          · subst h1' h2'; exact ⟨⟨⟨hp₁, hp₂⟩, hne⟩, rfl⟩
          · subst h1' h2'; exact ⟨⟨⟨hp₂, hp₁⟩, hne.symm⟩, Finset.pair_comm _ _⟩
      rw [hset, Finset.sum_pair (fun h => hne (congrArg Prod.fst h)),
          Finset.pair_comm p₂ p₁]
      ring
    have hmap : ∀ q ∈ ord, ({q.1, q.2} : Finset _) ∈ (covEdges G m).powersetCard 2 := by
      intro q hq
      obtain ⟨hqprod, hqne⟩ := mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqprod
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hqne⟩
      intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun q : (DirEdge n × Fin m) × (DirEdge n × Fin m) => ({q.1, q.2} : Finset _)) hmap]
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  suffices h : 2 * ∑ M ∈ (covEdges G m).powersetCard 2, (weightΦ G σ₁ k M : ℝ) =
      2 * ∑ M ∈ (covEdges G m).powersetCard 2, (weightΦ G σ₂ k M : ℝ) by linarith
  rw [hdouble σ₁, hdouble σ₂]
  refine Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => ?_
  have hlt₁ : e₁.1 < e₁.2 := (mem_dirEdges_iff.mp he₁).1
  have hlt₂ : e₂.1 < e₂.2 := (mem_dirEdges_iff.mp he₂).1
  -- Case split on whether `e₁ = e₂`, or they share a vertex, or are vertex-disjoint.
  by_cases heq : e₁ = e₂
  · subst heq
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    by_cases ha : a₁ = a₂
    · simp [ha]
    · have hne : (e₁, a₁) ≠ (e₁, a₂) := fun h => ha (congrArg Prod.snd h)
      simp only [ite_eq_left hne]
      congr 1; unfold weightΦ
      refine Finset.prod_congr rfl fun w _ => ?_
      congr 1
      have hcard : ∀ σ : Cover G m, (fiberColors σ {(e₁, a₁), (e₁, a₂)} w).card =
          if w = e₁.1 ∨ w = e₁.2 then 2 else 0 := by
        intro σ
        by_cases hw1 : w = e₁.1
        · subst hw1
          have hset : fiberColors σ {(e₁, a₁), (e₁, a₂)} e₁.1 = {a₁, a₂} := by
            ext c
            simp only [mem_fiberColors_iff, covVerts, mem_biUnion, mem_insert, mem_singleton,
              covSrc, covDst, Prod.mk.injEq]
            constructor
            · rintro ⟨p, rfl | rfl, ⟨_, rfl⟩ | ⟨hbad, _⟩⟩
              · exact Or.inl rfl
              · exact absurd hbad (ne_of_lt hlt₁)
              · exact Or.inr rfl
              · exact absurd hbad (ne_of_lt hlt₁)
            · rintro (hc1 | hc2)
              · exact ⟨(e₁, a₁), Or.inl rfl, Or.inl ⟨rfl, hc1⟩⟩
              · exact ⟨(e₁, a₂), Or.inr rfl, Or.inl ⟨rfl, hc2⟩⟩
          rw [hset, Finset.card_pair ha]; simp
        · by_cases hw2 : w = e₁.2
          · subst hw2
            have hset : fiberColors σ {(e₁, a₁), (e₁, a₂)} e₁.2 =
                {σ.perm e₁.1 e₁.2 a₁, σ.perm e₁.1 e₁.2 a₂} := by
              ext c
              simp only [mem_fiberColors_iff, covVerts, mem_biUnion, mem_insert, mem_singleton,
                covSrc, covDst, Prod.mk.injEq]
              constructor
              · rintro ⟨p, rfl | rfl, ⟨hbad, _⟩ | ⟨_, rfl⟩⟩
                · exact absurd hbad (ne_of_gt hlt₁)
                · exact Or.inl rfl
                · exact absurd hbad (ne_of_gt hlt₁)
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨(e₁, a₁), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
                · exact ⟨(e₁, a₂), Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩
            rw [hset, Finset.card_pair (fun h => ha ((σ.perm e₁.1 e₁.2).injective h))]; simp
          · have hemp : fiberColors σ {(e₁, a₁), (e₁, a₂)} w = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro c hc
              rw [mem_fiberColors_iff] at hc
              rcases mem_biUnion.mp hc with ⟨p, hp, hcp⟩
              simp only [mem_insert, mem_singleton, covSrc, covDst, Prod.mk.injEq] at hp hcp
              rcases hp with rfl | rfl <;> rcases hcp with ⟨h1, _⟩ | ⟨h2, _⟩ <;> contradiction
            simp [hemp, hw1, hw2]
      rw [hcard σ₁, hcard σ₂]
  · -- `e₁ ≠ e₂`: every `(e₁, a₁) ≠ (e₂, a₂)`.
    have hne : ∀ a₁ a₂ : Fin m, (e₁, a₁) ≠ (e₂, a₂) := fun _ _ h => heq (congrArg Prod.fst h)
    simp only [ite_eq_left (hne _ _)]
    -- Reindex `(a₁, a₂)` by the color put on the shared vertex (if any) via bijections `φ₁, φ₂`.
    have hbij : ∃ (ψ₁ : Equiv.Perm (Fin m)) (ψ₂ : Equiv.Perm (Fin m)),
        ∀ a₁ a₂ : Fin m,
          weightΦ G σ₁ k {(e₁, a₁), (e₂, a₂)} = weightΦ G σ₂ k {(e₁, ψ₁ a₁), (e₂, ψ₂ a₂)} := by
      -- For any `σ`, the cardinality of `fiberColors σ {(e₁, a₁), (e₂, a₂)} w` depends ONLY on
      -- whether `e₁` and `e₂` match colors at their unique shared vertex (if any).
      have hcard_disj : ∀ (σ : Cover G m) (a₁ a₂ : Fin m) (w : Fin n),
          (w ∈ ({e₁.1, e₁.2} : Finset _) → w ∉ ({e₂.1, e₂.2} : Finset _)) →
          (fiberColors σ {(e₁, a₁), (e₂, a₂)} w).card =
            if w ∈ ({e₁.1, e₁.2} : Finset _) ∨ w ∈ ({e₂.1, e₂.2} : Finset _) then 1 else 0 := by
        intro σ a₁ a₂ w hnotboth
        by_cases h1 : w = e₁.1
        · subst h1
          have h2 : e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 := by
            have := hnotboth (by simp); simp only [mem_insert, mem_singleton, not_or] at this; exact this
          have hset : fiberColors σ {(e₁, a₁), (e₂, a₂)} e₁.1 = {a₁} := by
            ext c; simp only [mem_fiberColors_iff, covVerts, mem_biUnion, mem_insert, mem_singleton,
              covSrc, covDst, Prod.mk.injEq]
            constructor
            · rintro ⟨p, rfl | rfl, ⟨h1', h2'⟩ | ⟨hbad, _⟩⟩
              · exact h2'
              · exact absurd hbad (ne_of_lt hlt₁)
              · exact absurd h1' h2.1
              · exact absurd hbad h2.2
            · intro hc; exact ⟨(e₁, a₁), Or.inl rfl, Or.inl ⟨rfl, hc⟩⟩
          simp [hset]
        · by_cases h2 : w = e₁.2
          · subst h2
            have h2' : e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
              have := hnotboth (by simp); simp only [mem_insert, mem_singleton, not_or] at this; exact this
            have hset : fiberColors σ {(e₁, a₁), (e₂, a₂)} e₁.2 = {σ.perm e₁.1 e₁.2 a₁} := by
              ext c; simp only [mem_fiberColors_iff, covVerts, mem_biUnion, mem_insert, mem_singleton,
                covSrc, covDst, Prod.mk.injEq]
              constructor
              · rintro ⟨p, rfl | rfl, ⟨hbad, _⟩ | ⟨h1', h2''⟩⟩
                · exact absurd hbad (ne_of_gt hlt₁)
                · exact h2''
                · exact absurd hbad h2'.1
                · exact absurd h1' h2'.2
              · intro hc; exact ⟨(e₁, a₁), Or.inl rfl, Or.inr ⟨rfl, hc⟩⟩
            simp [hset]
          · by_cases h3 : w = e₂.1
            · subst h3
              have hset : fiberColors σ {(e₁, a₁), (e₂, a₂)} e₂.1 = {a₂} := by
                ext c; simp only [mem_fiberColors_iff, covVerts, mem_biUnion, mem_insert, mem_singleton,
                  covSrc, covDst, Prod.mk.injEq]
                constructor
                · rintro ⟨p, rfl | rfl, ⟨hbad, hval⟩ | ⟨hbad, _⟩⟩
                  · exact absurd hbad h1
                  · exact absurd hbad h2
                  · exact hval
                  · exact absurd hbad (ne_of_lt hlt₂)
                · intro hc; exact ⟨(e₂, a₂), Or.inr rfl, Or.inl ⟨rfl, hc⟩⟩
              simp [hset]
            · by_cases h4 : w = e₂.2
              · subst h4
                have hset : fiberColors σ {(e₁, a₁), (e₂, a₂)} e₂.2 = {σ.perm e₂.1 e₂.2 a₂} := by
                  ext c; simp only [mem_fiberColors_iff, covVerts, mem_biUnion, mem_insert, mem_singleton,
                    covSrc, covDst, Prod.mk.injEq]
                  constructor
                  · rintro ⟨p, rfl | rfl, ⟨hbad, _⟩ | ⟨hbad, hval⟩⟩
                    · exact absurd hbad h1
                    · exact absurd hbad h2
                    · exact absurd hbad (ne_of_gt hlt₂)
                    · exact hval
                  · intro hc; exact ⟨(e₂, a₂), Or.inr rfl, Or.inr ⟨rfl, hc⟩⟩
                simp [hset]
              · have hemp : fiberColors σ {(e₁, a₁), (e₂, a₂)} w = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro c hc; rw [mem_fiberColors_iff] at hc
                  rcases mem_biUnion.mp hc with ⟨p, hp, hcp⟩
                  simp only [mem_insert, mem_singleton, covSrc, covDst, Prod.mk.injEq] at hp hcp
                  rcases hp with rfl | rfl <;> rcases hcp with ⟨hb, _⟩ | ⟨hb, _⟩ <;> contradiction
                simp [hemp, h1, h2, h3, h4]
      -- Helper to pick the color placed by edge `e` at one of its endpoints `w`.
      let colAt (σ : Cover G m) (e : DirEdge n) (w : Fin n) : Equiv.Perm (Fin m) :=
        if w = e.1 then 1 else σ.perm e.1 e.2
      have hfiber_at_shared : ∀ (σ : Cover G m) (w : Fin n) (a₁ a₂ : Fin m),
          (w = e₁.1 ∨ w = e₁.2) → (w = e₂.1 ∨ w = e₂.2) →
          fiberColors σ {(e₁, a₁), (e₂, a₂)} w =
            {colAt σ e₁ w a₁, colAt σ e₂ w a₂} := by
        intro σ w a₁ a₂ hw1 hw2
        ext c
        simp only [mem_fiberColors_iff, covVerts, mem_biUnion, mem_insert, mem_singleton,
          covSrc, covDst, Prod.mk.injEq, colAt]
        rcases hw1 with rfl | rfl <;> rcases hw2 with h2' | h2'
        · constructor
          · rintro ⟨p, rfl | rfl, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
            · exact Or.inl (by simp)
            · exact absurd h1 (ne_of_lt hlt₁)
            · exact Or.inr (by simp [h2'])
            · exact absurd (h2'.symm.trans h1) (ne_of_lt hlt₂)
          · rintro (rfl | rfl)
            · exact ⟨(e₁, a₁), Or.inl rfl, Or.inl ⟨rfl, by simp⟩⟩
            · exact ⟨(e₂, a₂), Or.inr rfl, Or.inl ⟨h2', by simp [h2']⟩⟩
        · have hne2 : e₁.1 ≠ e₂.1 := by rw [h2']; exact ne_of_gt hlt₂
          constructor
          · rintro ⟨p, rfl | rfl, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
            · exact Or.inl (by simp)
            · exact absurd h1 (ne_of_lt hlt₁)
            · exact absurd h1 hne2
            · exact Or.inr (by simp [hne2])
          · rintro (rfl | rfl)
            · exact ⟨(e₁, a₁), Or.inl rfl, Or.inl ⟨rfl, by simp⟩⟩
            · exact ⟨(e₂, a₂), Or.inr rfl, Or.inr ⟨h2', by simp [hne2]⟩⟩
        · have hne1 : e₁.2 ≠ e₁.1 := ne_of_gt hlt₁
          constructor
          · rintro ⟨p, rfl | rfl, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
            · exact absurd h1 hne1
            · exact Or.inl (by simp [hne1])
            · exact Or.inr (by simp [h2'])
            · exact absurd (h2'.symm.trans h1) (ne_of_lt hlt₂)
          · rintro (rfl | rfl)
            · exact ⟨(e₁, a₁), Or.inl rfl, Or.inr ⟨rfl, by simp [hne1]⟩⟩
            · exact ⟨(e₂, a₂), Or.inr rfl, Or.inl ⟨h2', by simp [h2']⟩⟩
        · have hne1 : e₁.2 ≠ e₁.1 := ne_of_gt hlt₁
          have hne2 : e₁.2 ≠ e₂.1 := by rw [h2']; exact ne_of_gt hlt₂
          constructor
          · rintro ⟨p, rfl | rfl, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
            · exact absurd h1 hne1
            · exact Or.inl (by simp [hne1])
            · exact absurd h1 hne2
            · exact Or.inr (by simp [hne2])
          · rintro (rfl | rfl)
            · exact ⟨(e₁, a₁), Or.inl rfl, Or.inr ⟨rfl, by simp [hne1]⟩⟩
            · exact ⟨(e₂, a₂), Or.inr rfl, Or.inr ⟨h2', by simp [hne2]⟩⟩
      by_cases hsh : ∃ w : Fin n, (w = e₁.1 ∨ w = e₁.2) ∧ (w = e₂.1 ∨ w = e₂.2)
      · obtain ⟨w0, hw01, hw02⟩ := hsh
        -- `w0` is the UNIQUE shared vertex of `e₁ ≠ e₂` (since `e₁.1 < e₁.2` and `e₂.1 < e₂.2`).
        have hw0_uniq : ∀ w : Fin n, (w = e₁.1 ∨ w = e₁.2) → (w = e₂.1 ∨ w = e₂.2) → w = w0 := by
          intro w hw1 hw2
          by_contra hne_w
          rcases hw01 with rfl | rfl <;> rcases hw1 with rfl | rfl
          · exact hne_w rfl
          · rcases hw02 with h0 | h0 <;> rcases hw2 with h1 | h1
            · exact hne_w (h1.trans h0.symm)
            · exact heq (Prod.ext h0 h1)
            · exact lt_asymm hlt₁ (by rw [h0, h1]; exact hlt₂)
            · exact hne_w (h1.trans h0.symm)
          · rcases hw02 with h0 | h0 <;> rcases hw2 with h1 | h1
            · exact hne_w (h1.trans h0.symm)
            · exact lt_asymm hlt₁ (by rw [h0, h1]; exact hlt₂)
            · exact heq (Prod.ext h1 h0)
            · exact hne_w (h1.trans h0.symm)
          · exact hne_w rfl
        refine ⟨(colAt σ₂ e₁ w0).symm * colAt σ₁ e₁ w0,
                (colAt σ₂ e₂ w0).symm * colAt σ₁ e₂ w0, fun a₁ a₂ => ?_⟩
        unfold weightΦ
        refine Finset.prod_congr rfl fun w _ => ?_
        congr 1
        by_cases hww0 : w = w0
        · subst hww0
          rw [hfiber_at_shared σ₁ w a₁ a₂ hw01 hw02,
              hfiber_at_shared σ₂ w _ _ hw01 hw02]
          simp [Equiv.Perm.mul_apply]
        · have hnotboth : w ∈ ({e₁.1, e₁.2} : Finset _) → w ∉ ({e₂.1, e₂.2} : Finset _) := by
            intro h1 h2
            simp only [mem_insert, mem_singleton] at h1 h2
            exact hww0 (hw0_uniq w h1 h2)
          rw [hcard_disj σ₁ a₁ a₂ w hnotboth, hcard_disj σ₂ _ _ w hnotboth]
      · push Not at hsh
        refine ⟨1, 1, fun a₁ a₂ => ?_⟩
        unfold weightΦ
        refine Finset.prod_congr rfl fun w _ => ?_
        congr 1
        have hnotboth : w ∈ ({e₁.1, e₁.2} : Finset _) → w ∉ ({e₂.1, e₂.2} : Finset _) := by
          intro h1 h2
          simp only [mem_insert, mem_singleton] at h1 h2
          have hshw := hsh w h1
          rcases h2 with rfl | rfl
          · exact hshw.1 rfl
          · exact hshw.2 rfl
        simp only [Equiv.Perm.coe_one, id_eq]
        rw [hcard_disj σ₁ a₁ a₂ w hnotboth, hcard_disj σ₂ a₁ a₂ w hnotboth]
    obtain ⟨ψ₁, ψ₂, hψ⟩ := hbij
    refine Fintype.sum_equiv ψ₁ _ _ fun a₁ => ?_
    refine Fintype.sum_equiv ψ₂ _ _ fun a₂ => ?_
    exact_mod_cast hψ a₁ a₂

/-- Bijection between 3-edge rank-$\le 2$ cover-subgraphs and closed cover-triangles `(t, a)`. -/
lemma sum_rank_le_two_card_three {n m k : ℕ} (G : FinGraph (Fin n)) (σ : Cover G m)
    (_hn : 3 ≤ n) (hk : 1 ≤ k) :
    ∑ M ∈ (covEdges G m).powerset.filter (fun M => coverRank σ M ≤ 2 ∧ M.card = 3),
        (weightΦ G σ k M : ℝ) =
      (((dirTriangles G).card * m - triangleDefect G σ : ℕ) : ℝ) *
        (((m - 1).choose (k - 1) : ℝ) ^ 3 * ((m.choose k : ℝ) ^ (n - 3))) := by
  let okPairs := (dirTriangles G ×ˢ (univ : Finset (Fin m))).filter (fun ta => triOk σ ta.1 ta.2)
  let mkTri (ta : (Fin n × Fin n × Fin n) × Fin m) : Finset (DirEdge n × Fin m) :=
    {((ta.1.1, ta.1.2.1), ta.2),
     ((ta.1.2.1, ta.1.2.2), σ.perm ta.1.1 ta.1.2.1 ta.2),
     ((ta.1.1, ta.1.2.2), ta.2)}
  have hS_eq : (covEdges G m).powerset.filter (fun M => coverRank σ M ≤ 2 ∧ M.card = 3) =
      okPairs.image mkTri := by
    ext M
    simp only [mem_filter, Finset.mem_powerset, mem_image, okPairs, Finset.mem_product, mem_univ,
      and_true]
    constructor
    · rintro ⟨hMsub, hr2, hcard3⟩
      obtain ⟨hV3, hcc1⟩ := (card_le_three_of_coverRank_le_two σ hMsub hr2).2 hcard3
      -- The 3 cover-vertices in `covVerts σ M` have 3 distinct first coordinates (forming a triangle).
      have hinj_fst : ∀ x ∈ covVerts σ M, ∀ y ∈ covVerts σ M, x.1 = y.1 → x = y := by
        intro x hx y hy hfst
        by_contra hne
        -- Map `M` into `(covVerts σ M).powersetCard 2`: both have card 3, so it is surjective!
        have hsurj : M.image (fun p => ({covSrc p, covDst σ p} : Finset _)) =
            (covVerts σ M).powersetCard 2 := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro P hP
            rcases mem_image.mp hP with ⟨p, hpM, rfl⟩
            refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (covSrc_ne_covDst σ (hMsub hpM))⟩
            intro z hz; exact mem_biUnion.mpr ⟨p, hpM, hz⟩
          · rw [Finset.card_powersetCard, hV3, Finset.card_image_of_injOn]
            · simp [hcard3]
            · intro p₁ hp₁ p₂ hp₂ hEq
              exact covEdge_eq_of_pair_eq σ (hMsub hp₁) (hMsub hp₂) hEq
        have hxy_mem : ({x, y} : Finset _) ∈ M.image (fun p => ({covSrc p, covDst σ p} : Finset _)) := by
          rw [hsurj]
          refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        rcases mem_image.mp hxy_mem with ⟨p, hpM, hpEq⟩
        have hx_in : x ∈ ({covSrc p, covDst σ p} : Finset _) := by rw [hpEq]; simp
        have hy_in : y ∈ ({covSrc p, covDst σ p} : Finset _) := by rw [hpEq]; simp
        simp only [mem_insert, mem_singleton] at hx_in hy_in
        have hltp : p.1.1 < p.1.2 := (mem_dirEdges_iff.mp (mem_covEdges_iff.mp (hMsub hpM))).1
        rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
        · exact hne rfl
        · exact ne_of_lt hltp hfst
        · exact ne_of_gt hltp hfst
        · exact hne rfl
      -- Extract the 3 distinct vertices `u < v < w` from `(covVerts σ M).image Prod.fst`.
      let V3 := (covVerts σ M).image Prod.fst
      have hV3_card : V3.card = 3 := by
        rw [Finset.card_image_of_injOn (fun x hx y hy h => hinj_fst x hx y hy h), hV3]
      obtain ⟨x₁, x₂, x₃, h12, h13, h23, hV3_eq⟩ := Finset.card_eq_three.mp hV3_card
      -- Sort `{x₁, x₂, x₃}` into `u < v < w`.
      have hsort : ∃ u v w : Fin n, u < v ∧ v < w ∧ V3 = {u, v, w} := by
        rcases lt_or_gt_of_ne h12 with h | h
        · rcases lt_or_gt_of_ne h23 with h' | h'
          · exact ⟨x₁, x₂, x₃, h, h', hV3_eq⟩
          · rcases lt_or_gt_of_ne h13 with h'' | h''
            · exact ⟨x₁, x₃, x₂, h'', h', by rw [hV3_eq]; ext z; simp; tauto⟩
            · exact ⟨x₃, x₁, x₂, h'', h, by rw [hV3_eq]; ext z; simp; tauto⟩
        · rcases lt_or_gt_of_ne h13 with h' | h'
          · exact ⟨x₂, x₁, x₃, h, h', by rw [hV3_eq]; ext z; simp; tauto⟩
          · rcases lt_or_gt_of_ne h23 with h'' | h''
            · exact ⟨x₂, x₃, x₁, h'', h', by rw [hV3_eq]; ext z; simp; tauto⟩
            · exact ⟨x₃, x₂, x₁, h'', h, by rw [hV3_eq]; ext z; simp; tauto⟩
      obtain ⟨u, v, w, huv, hvw, hV3_sort⟩ := hsort
      have huw : u < w := huv.trans hvw
      have hV3_mem : ∀ z ∈ ({u, v, w} : Finset (Fin n)), ∃ a : Fin m, (z, a) ∈ covVerts σ M := by
        intro z hz
        rw [← hV3_sort] at hz
        rcases mem_image.mp hz with ⟨⟨z', a⟩, hza, rfl⟩
        exact ⟨a, hza⟩
      obtain ⟨au, hau⟩ := hV3_mem u (by simp)
      obtain ⟨av, hav⟩ := hV3_mem v (by simp)
      obtain ⟨aw, haw⟩ := hV3_mem w (by simp)
      have hcov_eq : covVerts σ M = {(u, au), (v, av), (w, aw)} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          have hxf : x.1 ∈ V3 := mem_image.mpr ⟨x, hx, rfl⟩
          rw [hV3_sort] at hxf
          simp only [mem_insert, mem_singleton] at hxf ⊢
          rcases hxf with h1 | h2 | h3
          · exact Or.inl (hinj_fst x hx (u, au) hau h1)
          · exact Or.inr (Or.inl (hinj_fst x hx (v, av) hav h2))
          · exact Or.inr (Or.inr (hinj_fst x hx (w, aw) haw h3))
        · have hne_uv : (u, au) ≠ (v, av) := fun h => ne_of_lt huv (congrArg Prod.fst h)
          have hne_uw : (u, au) ≠ (w, aw) := fun h => ne_of_lt huw (congrArg Prod.fst h)
          have hne_vw : (v, av) ≠ (w, aw) := fun h => ne_of_lt hvw (congrArg Prod.fst h)
          rw [hV3, Finset.card_insert_of_notMem (by simp [hne_uv, hne_uw]),
              Finset.card_pair hne_vw]
      -- Again, `M.image {src, dst} = (covVerts σ M).powersetCard 2`, so all 3 pairs are edges in `M`!
      have hsurj : M.image (fun p => ({covSrc p, covDst σ p} : Finset _)) =
          (covVerts σ M).powersetCard 2 := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro P hP
          rcases mem_image.mp hP with ⟨p, hpM, rfl⟩
          refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (covSrc_ne_covDst σ (hMsub hpM))⟩
          intro z hz; exact mem_biUnion.mpr ⟨p, hpM, hz⟩
        · rw [Finset.card_powersetCard, hV3, Finset.card_image_of_injOn]
          · simp [hcard3]
          · intro p₁ hp₁ p₂ hp₂ hEq
            exact covEdge_eq_of_pair_eq σ (hMsub hp₁) (hMsub hp₂) hEq
      have hpair_edge : ∀ x y : Fin n, ∀ ax ay : Fin m, x < y →
          (x, ax) ∈ covVerts σ M → (y, ay) ∈ covVerts σ M →
          ((x, y), ax) ∈ M ∧ G.Adj x y ∧ σ.perm x y ax = ay := by
        intro x y ax ay hxy hx hy
        have hne : (x, ax) ≠ (y, ay) := fun h => ne_of_lt hxy (congrArg Prod.fst h)
        have hmem : ({(x, ax), (y, ay)} : Finset _) ∈ M.image (fun p => ({covSrc p, covDst σ p} : Finset _)) := by
          rw [hsurj]
          refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        rcases mem_image.mp hmem with ⟨p, hpM, hpEq⟩
        have hltp : p.1.1 < p.1.2 := (mem_dirEdges_iff.mp (mem_covEdges_iff.mp (hMsub hpM))).1
        have hadjp : G.Adj p.1.1 p.1.2 := (mem_dirEdges_iff.mp (mem_covEdges_iff.mp (hMsub hpM))).2
        have hx_in : (x, ax) ∈ ({covSrc p, covDst σ p} : Finset _) := by rw [hpEq]; simp
        have hy_in : (y, ay) ∈ ({covSrc p, covDst σ p} : Finset _) := by rw [hpEq]; simp
        simp only [mem_insert, mem_singleton, covSrc, covDst, Prod.mk.injEq] at hx_in hy_in
        rcases hx_in with ⟨hx1, hx2⟩ | ⟨hx1, _⟩
        · rcases hy_in with ⟨hy1, _⟩ | ⟨hy1, hy2⟩
          · exact absurd (hx1.trans hy1.symm) (ne_of_lt hxy)
          · have hp_eq : p = ((x, y), ax) := Prod.ext (Prod.ext hx1.symm hy1.symm) hx2.symm
            subst hp_eq
            exact ⟨hpM, hadjp, hy2.symm⟩
        · rcases hy_in with ⟨hy1, _⟩ | ⟨hy1, _⟩
          · exact absurd hxy (not_lt.mpr (le_of_lt (by rw [hx1, hy1]; exact hltp)))
          · exact absurd (hx1.trans hy1.symm) (ne_of_lt hxy)
      obtain ⟨he1, hadj1, hperm1⟩ := hpair_edge u v au av huv hau hav
      obtain ⟨he2, hadj2, hperm2⟩ := hpair_edge v w av aw hvw hav haw
      obtain ⟨he3, hadj3, hperm3⟩ := hpair_edge u w au aw huw hau haw
      have htri : (u, v, w) ∈ dirTriangles G :=
        mem_filter.mpr ⟨mem_univ _, huv, hvw, hadj1, hadj2, hadj3⟩
      have hok : triOk σ (u, v, w) au := by
        unfold triOk; rw [hperm1, hperm2, hperm3]
      refine ⟨((u, v, w), au), ⟨htri, hok⟩, ?_⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro p hp
        simp only [mkTri, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact he1
        · simpa [hperm1] using he2
        · exact he3
      · have hne12 : ((u, v), au) ≠ ((v, w), σ.perm u v au) := fun h =>
          ne_of_lt huv (congrArg (Prod.fst ∘ Prod.fst) h)
        have hne13 : ((u, v), au) ≠ ((u, w), au) := fun h =>
          ne_of_lt hvw (congrArg (Prod.snd ∘ Prod.fst) h)
        have hne23 : ((v, w), σ.perm u v au) ≠ ((u, w), au) := fun h =>
          ne_of_gt huv (congrArg (Prod.fst ∘ Prod.fst) h)
        rw [hcard3]
        dsimp only [mkTri]
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
    · rintro ⟨⟨⟨u, v, w⟩, a⟩, ⟨htri, hok⟩, rfl⟩
      obtain ⟨huv, hvw, hadj1, hadj2, hadj3⟩ := (mem_filter.mp htri).2
      have huw : u < w := huv.trans hvw
      have hsub : mkTri ((u, v, w), a) ⊆ covEdges G m := by
        intro p hp
        simp only [mkTri, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact mem_covEdges_iff.mpr (mem_dirEdges_iff.mpr ⟨huv, hadj1⟩)
        · exact mem_covEdges_iff.mpr (mem_dirEdges_iff.mpr ⟨hvw, hadj2⟩)
        · exact mem_covEdges_iff.mpr (mem_dirEdges_iff.mpr ⟨huw, hadj3⟩)
      have hne12 : ((u, v), a) ≠ ((v, w), σ.perm u v a) := fun h =>
        ne_of_lt huv (congrArg (Prod.fst ∘ Prod.fst) h)
      have hne13 : ((u, v), a) ≠ ((u, w), a) := fun h =>
        ne_of_lt hvw (congrArg (Prod.snd ∘ Prod.fst) h)
      have hne23 : ((v, w), σ.perm u v a) ≠ ((u, w), a) := fun h =>
        ne_of_gt huv (congrArg (Prod.fst ∘ Prod.fst) h)
      have hcard : (mkTri ((u, v, w), a)).card = 3 := by
        dsimp only [mkTri]
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
      have hV_eq : covVerts σ (mkTri ((u, v, w), a)) =
          {(u, a), (v, σ.perm u v a), (w, σ.perm u w a)} := by
        ext x
        simp only [covVerts, mkTri, mem_biUnion, mem_insert, mem_singleton, covSrc, covDst]
        unfold triOk at hok
        constructor
        · rintro ⟨p, rfl | rfl | rfl, rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (by rw [hok]))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨((u, v), a), Or.inl rfl, Or.inl rfl⟩
          · exact ⟨((u, v), a), Or.inl rfl, Or.inr rfl⟩
          · exact ⟨((u, w), a), Or.inr (Or.inr rfl), Or.inr rfl⟩
      have hV_le : (covVerts σ (mkTri ((u, v, w), a))).card ≤ 3 := by
        rw [hV_eq]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      have hcc_ge : 1 ≤ compCount σ (mkTri ((u, v, w), a)) :=
        compCount_pos_of_nonempty σ (by simp [mkTri])
      refine ⟨hsub, ?_, hcard⟩
      unfold coverRank; omega
  rw [hS_eq, Finset.sum_image]
  · -- Each `mkTri ta` has exact weight `((m - 1).choose (k - 1))^3 * (m.choose k)^(n - 3)`.
    have hw_each : ∀ ta ∈ okPairs, (weightΦ G σ k (mkTri ta) : ℝ) =
        (((m - 1).choose (k - 1) : ℝ) ^ 3 * ((m.choose k : ℝ) ^ (n - 3))) := by
      rintro ⟨⟨u, v, w⟩, a⟩ hta
      have htri : (u, v, w) ∈ dirTriangles G := (Finset.mem_product.mp (mem_filter.mp hta).1).1
      have hok : triOk σ (u, v, w) a := (mem_filter.mp hta).2
      obtain ⟨huv, hvw, _, _, _⟩ := (mem_filter.mp htri).2
      have huw : u < w := huv.trans hvw
      have hV_eq : covVerts σ (mkTri ((u, v, w), a)) =
          {(u, a), (v, σ.perm u v a), (w, σ.perm u w a)} := by
        ext x
        simp only [covVerts, mkTri, mem_biUnion, mem_insert, mem_singleton, covSrc, covDst]
        unfold triOk at hok
        constructor
        · rintro ⟨p, rfl | rfl | rfl, rfl | rfl⟩ <;> simp [hok]
        · rintro (rfl | rfl | rfl)
          · exact ⟨((u, v), a), Or.inl rfl, Or.inl rfl⟩
          · exact ⟨((u, v), a), Or.inl rfl, Or.inr rfl⟩
          · exact ⟨((u, w), a), Or.inr (Or.inr rfl), Or.inr rfl⟩
      have hfib_card : ∀ z : Fin n, (fiberColors σ (mkTri ((u, v, w), a)) z).card =
          if z ∈ ({u, v, w} : Finset (Fin n)) then 1 else 0 := by
        intro z
        by_cases hzu : z = u
        · rw [hzu]
          have hset : fiberColors σ (mkTri ((u, v, w), a)) u = {a} := by
            ext c; rw [mem_fiberColors_iff, hV_eq]
            simp only [mem_insert, mem_singleton, Prod.mk.injEq]
            constructor
            · rintro (⟨_, hc⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hc
              · exact absurd h1 (ne_of_lt huv)
              · exact absurd h1 (ne_of_lt huw)
            · intro hc; exact Or.inl ⟨trivial, hc⟩
          rw [hset, Finset.card_singleton]; simp
        · by_cases hzv : z = v
          · rw [hzv]
            have hset : fiberColors σ (mkTri ((u, v, w), a)) v = {σ.perm u v a} := by
              ext c; rw [mem_fiberColors_iff, hV_eq]
              simp only [mem_insert, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro (⟨h1, _⟩ | ⟨_, hc⟩ | ⟨h1, _⟩)
                · exact absurd h1 (ne_of_gt huv)
                · exact hc
                · exact absurd h1 (ne_of_lt hvw)
              · intro hc; exact Or.inr (Or.inl ⟨trivial, hc⟩)
            rw [hset, Finset.card_singleton]; simp
          · by_cases hzw : z = w
            · rw [hzw]
              have hset : fiberColors σ (mkTri ((u, v, w), a)) w = {σ.perm u w a} := by
                ext c; rw [mem_fiberColors_iff, hV_eq]
                simp only [mem_insert, mem_singleton, Prod.mk.injEq]
                constructor
                · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hc⟩)
                  · exact absurd h1 (ne_of_gt huw)
                  · exact absurd h1 (ne_of_gt hvw)
                  · exact hc
                · intro hc; exact Or.inr (Or.inr ⟨trivial, hc⟩)
              rw [hset, Finset.card_singleton]; simp
            · have hemp : fiberColors σ (mkTri ((u, v, w), a)) z = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro c hc; rw [mem_fiberColors_iff, hV_eq] at hc
                simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hc
                rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> contradiction
              simp [hemp, hzu, hzv, hzw]
      unfold weightΦ
      simp_rw [hfib_card]
      let T3 : Finset (Fin n) := {u, v, w}
      have hT3_card : T3.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt huv, ne_of_lt huw]),
            Finset.card_pair (ne_of_lt hvw)]
      have hprod : (∏ z : Fin n, cnt m k (if z ∈ T3 then 1 else 0)) =
          cnt m k 1 ^ 3 * cnt m k 0 ^ (n - 3) := by
        rw [← Finset.prod_mul_prod_compl T3]
        have h1 : ∏ z ∈ T3, cnt m k (if z ∈ T3 then 1 else 0) = cnt m k 1 ^ 3 := by
          rw [Finset.prod_congr rfl (fun z hz => by rw [ite_eq_left hz]), Finset.prod_const, hT3_card]
        have h2 : ∏ z ∈ T3ᶜ, cnt m k (if z ∈ T3 then 1 else 0) = cnt m k 0 ^ (n - 3) := by
          rw [Finset.prod_congr rfl (fun z hz => by rw [ite_eq_right (Finset.mem_compl.mp hz)]),
              Finset.prod_const, Finset.card_compl, Fintype.card_fin, hT3_card]
        rw [h1, h2]
      rw [hprod]
      simp only [cnt, ite_eq_left hk, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      push_cast; rfl
    rw [Finset.sum_congr rfl hw_each, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Show `okPairs.card = (dirTriangles G).card * m - triangleDefect G σ`.
    have hcard_ok : okPairs.card + triangleDefect G σ = (dirTriangles G).card * m := by
      have h1 : okPairs.card = ∑ t ∈ dirTriangles G, (univ.filter fun a : Fin m => triOk σ t a).card := by
        unfold okPairs
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.card_filter]
      rw [h1, triangleDefect, ← Finset.sum_add_distrib]
      have h2 : ∀ t ∈ dirTriangles G,
          (univ.filter fun a : Fin m => triOk σ t a).card +
          (univ.filter fun a : Fin m => ¬ triOk σ t a).card = m := fun t _ => by
        simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
          (p := fun a => triOk σ t a)
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
    have hsub_ok : okPairs.card = (dirTriangles G).card * m - triangleDefect G σ := by omega
    rw [hsub_ok]
  · -- Injectivity of `mkTri` on `okPairs`.
    rintro ⟨⟨u₁, v₁, w₁⟩, a₁⟩ h1 ⟨⟨u₂, v₂, w₂⟩, a₂⟩ h2 hEq
    have ht1 : (u₁, v₁, w₁) ∈ dirTriangles G := (Finset.mem_product.mp (mem_filter.mp h1).1).1
    have ht2 : (u₂, v₂, w₂) ∈ dirTriangles G := (Finset.mem_product.mp (mem_filter.mp h2).1).1
    obtain ⟨hu1v1, hv1w1, _, _, _⟩ := (mem_filter.mp ht1).2
    obtain ⟨hu2v2, hv2w2, _, _, _⟩ := (mem_filter.mp ht2).2
    have hu1w1 : u₁ < w₁ := hu1v1.trans hv1w1
    have hu2w2 : u₂ < w₂ := hu2v2.trans hv2w2
    -- The set of first-vertex-pair projections `{u, v, w}` matches.
    have hfirst : ({u₁, v₁, w₁} : Finset (Fin n)) = {u₂, v₂, w₂} := by
      have hproj := congrArg (fun S : Finset (DirEdge n × Fin m) =>
        S.biUnion fun p => ({p.1.1, p.1.2} : Finset (Fin n))) hEq
      have hsimp : ∀ u v w : Fin n, ∀ a : Fin m,
          (mkTri ((u, v, w), a)).biUnion (fun p => ({p.1.1, p.1.2} : Finset (Fin n))) = {u, v, w} := by
        intro u v w a; ext z; simp [mkTri]
      simpa [hsimp] using hproj
    have hu_eq : u₁ = u₂ := by
      have hmin1 : ({u₁, v₁, w₁} : Finset (Fin n)).min' (by simp) = u₁ := by
        apply le_antisymm (Finset.min'_le _ _ (by simp))
        refine Finset.le_min' _ _ _ fun z hz => ?_
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact le_rfl
        · exact hu1v1.le
        · exact hu1w1.le
      have hmin2 : ({u₂, v₂, w₂} : Finset (Fin n)).min' (by simp) = u₂ := by
        apply le_antisymm (Finset.min'_le _ _ (by simp))
        refine Finset.le_min' _ _ _ fun z hz => ?_
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact le_rfl
        · exact hu2v2.le
        · exact hu2w2.le
      rw [← hmin1, ← hmin2]
      congr 1
    have hw_eq : w₁ = w₂ := by
      have hmax1 : ({u₁, v₁, w₁} : Finset (Fin n)).max' (by simp) = w₁ := by
        apply le_antisymm _ (Finset.le_max' _ _ (by simp))
        refine Finset.max'_le _ _ _ fun z hz => ?_
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hu1w1.le
        · exact hv1w1.le
        · exact le_rfl
      have hmax2 : ({u₂, v₂, w₂} : Finset (Fin n)).max' (by simp) = w₂ := by
        apply le_antisymm _ (Finset.le_max' _ _ (by simp))
        refine Finset.max'_le _ _ _ fun z hz => ?_
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hu2w2.le
        · exact hv2w2.le
        · exact le_rfl
      rw [← hmax1, ← hmax2]
      congr 1
    have hv_eq : v₁ = v₂ := by
      have hv1_in : v₁ ∈ ({u₂, v₂, w₂} : Finset (Fin n)) := by rw [← hfirst]; simp
      simp only [mem_insert, mem_singleton] at hv1_in
      rcases hv1_in with h | h | h
      · exact absurd (hu_eq.trans h.symm) (ne_of_lt hu1v1)
      · exact h
      · exact absurd (h.trans hw_eq.symm) (ne_of_lt hv1w1)
    subst hu_eq hv_eq hw_eq
    have ha_in : ((u₁, v₁), a₁) ∈ mkTri ((u₁, v₁, w₁), a₂) := by rw [← hEq]; simp [mkTri]
    simp only [mkTri, mem_insert, mem_singleton, Prod.mk.injEq] at ha_in
    rcases ha_in with ⟨_, rfl⟩ | ⟨⟨h1', _⟩, _⟩ | ⟨⟨_, h2'⟩, _⟩
    · rfl
    · exact absurd h1' (ne_of_lt hu1v1)
    · exact absurd h2' (ne_of_lt hv1w1)

/-- **Exact Rank $\le 2$ Holonomy-Defect Difference Formula**: for any graph `G` on `Fin n`
(`n ≥ 3`), `k ≥ 1`, and any two covers `σ₁, σ₂`, all rank $\le 2$ terms cancel identically
except the triangle holonomy defect! -/
theorem rank_le_two_diff_eq_defect {n m k : ℕ} (G : FinGraph (Fin n))
    (σ₁ σ₂ : Cover G m) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (∑ M ∈ (covEdges G m).powerset.filter (fun M => coverRank σ₁ M ≤ 2),
        (-1 : ℝ) ^ M.card * (weightΦ G σ₁ k M : ℝ)) -
    (∑ M ∈ (covEdges G m).powerset.filter (fun M => coverRank σ₂ M ≤ 2),
        (-1 : ℝ) ^ M.card * (weightΦ G σ₂ k M : ℝ)) =
      ((triangleDefect G σ₁ : ℝ) - (triangleDefect G σ₂ : ℝ)) *
        (((m - 1).choose (k - 1) : ℝ) ^ 3 * ((m.choose k : ℝ) ^ (n - 3))) := by
  have hsplit : ∀ σ : Cover G m,
      ∑ M ∈ (covEdges G m).powerset.filter (fun M => coverRank σ M ≤ 2),
        (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ) =
      (weightΦ G σ k ∅ : ℝ)
      - ∑ p ∈ covEdges G m, (weightΦ G σ k {p} : ℝ)
      + ∑ M ∈ (covEdges G m).powersetCard 2, (weightΦ G σ k M : ℝ)
      - ∑ M ∈ (covEdges G m).powerset.filter (fun M => coverRank σ M ≤ 2 ∧ M.card = 3),
          (weightΦ G σ k M : ℝ) := by
    intro σ
    let S := (covEdges G m).powerset.filter (fun M => coverRank σ M ≤ 2)
    have hcard_le3 : ∀ M ∈ S, M.card ∈ Finset.range 4 := by
      intro M hM
      obtain ⟨hMpow, hMr⟩ := mem_filter.mp hM
      have h3 := (card_le_three_of_coverRank_le_two σ (Finset.mem_powerset.mp hMpow) hMr).1
      exact mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hcard_le3]
    rw [show Finset.range 4 = {0, 1, 2, 3} by decide]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton]
    have h0 : S.filter (fun M => M.card = 0) = {∅} := by
      ext M; simp only [S, mem_filter, Finset.mem_powerset, mem_singleton]
      constructor
      · rintro ⟨_, hc⟩; exact Finset.card_eq_zero.mp hc
      · rintro rfl; exact ⟨⟨Finset.empty_subset _, by simp [coverRank_empty]⟩, rfl⟩
    have h1 : S.filter (fun M => M.card = 1) = (covEdges G m).image (fun p => {p}) := by
      ext M; simp only [S, mem_filter, Finset.mem_powerset, mem_image]
      constructor
      · rintro ⟨⟨hsub, _⟩, hc⟩
        obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc
        exact ⟨p, hsub (mem_singleton_self p), rfl⟩
      · rintro ⟨p, hp, rfl⟩
        have hsub : ({p} : Finset _) ⊆ covEdges G m := Finset.singleton_subset_iff.mpr hp
        exact ⟨⟨hsub, by rw [coverRank_eq_one_of_card_eq_one σ hsub (Finset.card_singleton p)]; omega⟩,
          Finset.card_singleton p⟩
    have h2 : S.filter (fun M => M.card = 2) = (covEdges G m).powersetCard 2 := by
      ext M; simp only [S, mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _⟩, hc⟩; exact ⟨hsub, hc⟩
      · rintro ⟨hsub, hc⟩
        exact ⟨⟨hsub, by rw [coverRank_eq_two_of_card_eq_two σ hsub hc]⟩, hc⟩
    have h3 : S.filter (fun M => M.card = 3) =
        (covEdges G m).powerset.filter (fun M => coverRank σ M ≤ 2 ∧ M.card = 3) := by
      ext M; simp [S, and_assoc]
    rw [h0, h1, h2, h3]
    have hsum0 : ∑ M ∈ ({∅} : Finset (Finset (DirEdge n × Fin m))),
        (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ) = (weightΦ G σ k ∅ : ℝ) := by simp
    have hsum1 : ∑ M ∈ (covEdges G m).image (fun p => ({p} : Finset _)),
        (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ) =
        -(∑ p ∈ covEdges G m, (weightΦ G σ k {p} : ℝ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
      simp [Finset.sum_neg_distrib]
    have hsum2 : ∑ M ∈ (covEdges G m).powersetCard 2,
        (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ) =
        ∑ M ∈ (covEdges G m).powersetCard 2, (weightΦ G σ k M : ℝ) :=
      Finset.sum_congr rfl fun M hM => by
        rw [(Finset.mem_powersetCard.mp hM).2]; norm_num
    have hsum3 : ∑ M ∈ (covEdges G m).powerset.filter (fun M => coverRank σ M ≤ 2 ∧ M.card = 3),
        (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ) =
        -(∑ M ∈ (covEdges G m).powerset.filter (fun M => coverRank σ M ≤ 2 ∧ M.card = 3),
          (weightΦ G σ k M : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun M hM => ?_
      rw [(mem_filter.mp hM).2.2]; norm_num
    rw [hsum0, hsum1, hsum2, hsum3]; ring
  -- Card 0 and Card 1 weights are identically equal for `σ₁` and `σ₂`.
  have h0_eq : weightΦ G σ₁ k ∅ = weightΦ G σ₂ k ∅ := by
    simp [weightΦ, fiberColors, covVerts]
  have h1_eq : ∀ p ∈ covEdges G m, weightΦ G σ₁ k {p} = weightΦ G σ₂ k {p} := by
    intro p hp
    have hlt : p.1.1 < p.1.2 := (mem_dirEdges_iff.mp (mem_covEdges_iff.mp hp)).1
    unfold weightΦ
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
    have hfc : ∀ σ : Cover G m, (fiberColors σ {p} w).card =
        if w = p.1.1 ∨ w = p.1.2 then 1 else 0 := by
      intro σ
      by_cases hw1 : w = p.1.1
      · subst hw1
        have hset : fiberColors σ {p} p.1.1 = {p.2} := by
          ext c; simp only [mem_fiberColors_iff, covVerts, mem_biUnion,
            mem_insert, mem_singleton, covSrc, covDst, Prod.mk.injEq]
          constructor
          · rintro ⟨q, rfl, ⟨_, rfl⟩ | ⟨hb, _⟩⟩
            · rfl
            · exact absurd hb (ne_of_lt hlt)
          · rintro rfl; exact ⟨p, rfl, Or.inl ⟨rfl, rfl⟩⟩
        simp [hset]
      · by_cases hw2 : w = p.1.2
        · subst hw2
          have hset : fiberColors σ {p} p.1.2 = {σ.perm p.1.1 p.1.2 p.2} := by
            ext c; simp only [mem_fiberColors_iff, covVerts, mem_biUnion,
              mem_insert, mem_singleton, covSrc, covDst, Prod.mk.injEq]
            constructor
            · rintro ⟨q, rfl, ⟨hb, _⟩ | ⟨_, rfl⟩⟩
              · exact absurd hb (ne_of_gt hlt)
              · rfl
            · rintro rfl; exact ⟨p, rfl, Or.inr ⟨rfl, rfl⟩⟩
          simp [hset]
        · have hemp : fiberColors σ {p} w = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro c hc; rw [mem_fiberColors_iff] at hc
            simp only [covVerts, mem_biUnion, mem_insert, mem_singleton,
              covSrc, covDst, Prod.mk.injEq] at hc
            rcases hc with ⟨q, rfl, ⟨hb, _⟩ | ⟨hb, _⟩⟩ <;> contradiction
          simp [hemp, hw1, hw2]
    rw [hfc σ₁, hfc σ₂]
  rw [hsplit σ₁, hsplit σ₂, h0_eq, Finset.sum_congr rfl (fun p hp => by rw [h1_eq p hp]),
      sum_card_two_indep G σ₁ σ₂,
      sum_rank_le_two_card_three G σ₁ hn hk,
      sum_rank_le_two_card_three G σ₂ hn hk]
  have hdef_le : ∀ σ : Cover G m, triangleDefect G σ ≤ (dirTriangles G).card * m := by
    intro σ
    unfold triangleDefect
    calc ∑ t ∈ dirTriangles G, (univ.filter fun a : Fin m => ¬ triOk σ t a).card
        ≤ ∑ _t ∈ dirTriangles G, m := Finset.sum_le_sum fun t _ =>
            (Finset.card_le_univ _).trans (by simp)
      _ = (dirTriangles G).card * m := by simp
  have hcast1 : (((dirTriangles G).card * m - triangleDefect G σ₁ : ℕ) : ℝ) =
      ((dirTriangles G).card * m : ℝ) - (triangleDefect G σ₁ : ℝ) := by
    rw [Nat.cast_sub (hdef_le σ₁), Nat.cast_mul]
  have hcast2 : (((dirTriangles G).card * m - triangleDefect G σ₂ : ℕ) : ℝ) =
      ((dirTriangles G).card * m : ℝ) - (triangleDefect G σ₂ : ℝ) := by
    rw [Nat.cast_sub (hdef_le σ₂), Nat.cast_mul]
  rw [hcast1, hcast2]
  ring

/-! ## Section 5: Master Theorem 1 — $k$-Fold Kaul–Mudrock Q9 Asymptotic Bound -/

/-- Any graph on fewer than 3 vertices is acyclic. -/
lemma isAcyclic_of_card_lt_three {V : Type*} [Fintype V] (G : FinGraph V)
    (h : Fintype.card V < 3) : IsAcyclic G := by
  intro L hL v hv _
  have hle : L ≤ Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective v hv
  omega

/-- Elementary binomial upper bound `m.choose k ≤ m ^ k`. -/
lemma choose_le_pow_self (m k : ℕ) : m.choose k ≤ m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) := Nat.choose_succ_right_eq m k
    calc m.choose (k + 1)
        ≤ m.choose (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      _ = m.choose k * (m - k) := h1
      _ ≤ m ^ k * m := Nat.mul_le_mul ih (Nat.sub_le m k)
      _ = m ^ (k + 1) := (pow_succ m k).symm

/-- **Clean/Dirty Cancellation Lemma**: if `σ₁, σ₂` leave `Dirty` invariant and agree on
`univ \ Dirty`, then all clean cover-subgraphs cancel identically at every rank, yielding an
exact defect term plus an `O(|Dirty| * (m.choose k)^n / m^4)` remainder. -/
theorem clean_dirty_diff_bound {n m k : ℕ} (G : FinGraph (Fin n))
    (σ₁ σ₂ : Cover G m) (hn : 3 ≤ n) (hk : 1 ≤ k) (hm : k ≤ m)
    (Dirty : Finset (Fin m))
    (hInv₁ : ColorInvariant σ₁ Dirty) (_hInv₂ : ColorInvariant σ₂ Dirty)
    (hAgree : ∀ e ∈ dirEdges G, ∀ a ∈ univ \ Dirty, σ₁.perm e.1 e.2 a = σ₂.perm e.1 e.2 a) :
    |((dpKCount G σ₁ k : ℝ) - (dpKCount G σ₂ k : ℝ)) -
        ((triangleDefect G σ₁ : ℝ) - (triangleDefect G σ₂ : ℝ)) *
          (((k : ℝ) / (m : ℝ)) ^ 3 * ((m.choose k : ℝ) ^ n))| ≤
      2 * tailConst G k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hClean₁ := colorInvariant_compl σ₁ hInv₁
  -- Rewrite the binomial coefficient factor as `(k / m)^3 * (m.choose k)^n`.
  have hbinom_eq : (((m - 1).choose (k - 1) : ℝ) ^ 3 * ((m.choose k : ℝ) ^ (n - 3))) =
      ((k : ℝ) / (m : ℝ)) ^ 3 * ((m.choose k : ℝ) ^ n) := by
    have h1 := mul_choose_sub_one_eq hk (show 1 ≤ m by omega)
    have h2 : ((m - 1).choose (k - 1) : ℝ) = ((k : ℝ) / (m : ℝ)) * (m.choose k : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hm_pos.ne']
      linarith
    rw [h2, mul_pow, mul_assoc, ← pow_add, show 3 + (n - 3) = n by omega]
  -- Split `dpKCount` into `coverRank ≤ 2`, clean `3 ≤ coverRank`, and dirty `3 ≤ coverRank`.
  have hdecomp : ∀ σ : Cover G m,
      (dpKCount G σ k : ℝ) =
        (∑ M ∈ (covEdges G m).powerset.filter (fun M => coverRank σ M ≤ 2),
          (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)) +
        (∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M ∧ ¬ SubgraphTouches σ Dirty M),
          (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)) +
        (∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M ∧ SubgraphTouches σ Dirty M),
          (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)) := by
    intro σ
    rw [dpKCount_eq_inclusion_exclusion]
    rw [← Finset.sum_filter_add_sum_filter_not (covEdges G m).powerset (fun M => coverRank σ M ≤ 2)]
    have hge3 : (covEdges G m).powerset.filter (fun M => ¬ coverRank σ M ≤ 2) =
        (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M) := by
      ext M; simp only [mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [hge3, ← Finset.sum_filter_add_sum_filter_not
      ((covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M))
      (fun M => ¬ SubgraphTouches σ Dirty M)]
    have hf1 : ((covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M)).filter
        (fun M => ¬ SubgraphTouches σ Dirty M) =
        (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M ∧ ¬ SubgraphTouches σ Dirty M) := by
      ext M; simp [and_assoc]
    have hf2 : ((covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M)).filter
        (fun M => ¬ ¬ SubgraphTouches σ Dirty M) =
        (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M ∧ SubgraphTouches σ Dirty M) := by
      ext M; simp [and_assoc]
    rw [hf1, hf2, add_assoc]
  -- For any `M ⊆ covEdges G m` with `¬ SubgraphTouches σ₁ Dirty M`, `σ₁` and `σ₂` agree on every edge in `M`.
  have hclean_agree : ∀ M ⊆ covEdges G m, ¬ SubgraphTouches σ₁ Dirty M →
      (¬ SubgraphTouches σ₂ Dirty M) ∧
      (∀ p ∈ M, covDst σ₁ p = covDst σ₂ p) ∧
      covVerts σ₁ M = covVerts σ₂ M ∧
      weightΦ G σ₁ k M = weightΦ G σ₂ k M ∧
      coverRank σ₁ M = coverRank σ₂ M := by
    intro M hMsub hnot1
    have hsrc_clean : ∀ p ∈ M, p.2 ∈ univ \ Dirty := by
      intro p hpM
      refine Finset.mem_sdiff.mpr ⟨mem_univ _, fun hD => hnot1 ⟨p, hpM, Or.inl hD⟩⟩
    have hdst_eq : ∀ p ∈ M, covDst σ₁ p = covDst σ₂ p := by
      intro p hpM
      unfold covDst
      congr 1
      exact hAgree p.1 (mem_covEdges_iff.mp (hMsub hpM)) p.2 (hsrc_clean p hpM)
    have hnot2 : ¬ SubgraphTouches σ₂ Dirty M := by
      rintro ⟨p, hpM, h1 | h2⟩
      · exact hnot1 ⟨p, hpM, Or.inl h1⟩
      · have heq : σ₁.perm p.1.1 p.1.2 p.2 = σ₂.perm p.1.1 p.1.2 p.2 :=
          congrArg Prod.snd (hdst_eq p hpM)
        exact hnot1 ⟨p, hpM, Or.inr (heq.symm ▸ h2)⟩
    have hV_eq : covVerts σ₁ M = covVerts σ₂ M := by
      ext x
      simp only [covVerts, mem_biUnion]
      constructor <;> rintro ⟨p, hpM, hx⟩
      · exact ⟨p, hpM, by rwa [← hdst_eq p hpM]⟩
      · exact ⟨p, hpM, by rwa [hdst_eq p hpM]⟩
    have hW_eq : weightΦ G σ₁ k M = weightΦ G σ₂ k M := by
      unfold weightΦ fiberColors
      rw [hV_eq]
    have hadj_eq : ∀ x y, covAdj σ₁ M x y ↔ covAdj σ₂ M x y := by
      intro x y
      constructor <;> rintro ⟨p, hpM, h1 | h2⟩
      · exact ⟨p, hpM, Or.inl ⟨h1.1, (hdst_eq p hpM).symm.trans h1.2⟩⟩
      · exact ⟨p, hpM, Or.inr ⟨h2.1, (hdst_eq p hpM).symm.trans h2.2⟩⟩
      · exact ⟨p, hpM, Or.inl ⟨h1.1, (hdst_eq p hpM).trans h1.2⟩⟩
      · exact ⟨p, hpM, Or.inr ⟨h2.1, (hdst_eq p hpM).trans h2.2⟩⟩
    have hreach_eq : ∀ x y, covReach σ₁ M x y ↔ covReach σ₂ M x y := by
      intro x y
      have hfun : covAdj σ₁ M = covAdj σ₂ M := funext fun a => funext fun b => propext (hadj_eq a b)
      simp [covReach, hfun]
    have hcomp_eq : compCount σ₁ M = compCount σ₂ M := by
      unfold compCount covComps covCompOf
      have hfun : covReach σ₁ M = covReach σ₂ M := funext fun a => funext fun b => propext (hreach_eq a b)
      rw [hV_eq, hfun]
    have hrank_eq : coverRank σ₁ M = coverRank σ₂ M := by
      unfold coverRank; rw [hV_eq, hcomp_eq]
    exact ⟨hnot2, hdst_eq, hV_eq, hW_eq, hrank_eq⟩
  have hclean_agree_symm : ∀ M ⊆ covEdges G m, ¬ SubgraphTouches σ₂ Dirty M →
      ¬ SubgraphTouches σ₁ Dirty M := by
    intro M hMsub hnot2
    rintro ⟨p, hpM, h1 | h2⟩
    · exact hnot2 ⟨p, hpM, Or.inl h1⟩
    · have hp_clean : p.2 ∈ univ \ Dirty :=
        Finset.mem_sdiff.mpr ⟨mem_univ _, fun hD => hnot2 ⟨p, hpM, Or.inl hD⟩⟩
      have hdst_clean := hClean₁ (mem_covEdges_iff.mp (hMsub hpM)) p.2 hp_clean
      exact (Finset.mem_sdiff.mp hdst_clean).2 h2
  -- Therefore the two clean rank-≥ 3 sums are identically equal!
  have hclean_sum_eq :
      ∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ₁ M ∧ ¬ SubgraphTouches σ₁ Dirty M),
        (-1 : ℝ) ^ M.card * (weightΦ G σ₁ k M : ℝ) =
      ∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ₂ M ∧ ¬ SubgraphTouches σ₂ Dirty M),
        (-1 : ℝ) ^ M.card * (weightΦ G σ₂ k M : ℝ) := by
    have hset_eq : (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ₁ M ∧ ¬ SubgraphTouches σ₁ Dirty M) =
        (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ₂ M ∧ ¬ SubgraphTouches σ₂ Dirty M) := by
      ext M
      simp only [mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hr, hnot1⟩
        obtain ⟨hnot2, _, _, _, hrEq⟩ := hclean_agree M hsub hnot1
        exact ⟨hsub, hrEq ▸ hr, hnot2⟩
      · rintro ⟨hsub, hr, hnot2⟩
        have hnot1 := hclean_agree_symm M hsub hnot2
        obtain ⟨_, _, _, _, hrEq⟩ := hclean_agree M hsub hnot1
        exact ⟨hsub, hrEq.symm ▸ hr, hnot1⟩
    rw [hset_eq]
    refine Finset.sum_congr rfl fun M hM => ?_
    obtain ⟨hMpow, _, hnot2⟩ := mem_filter.mp hM
    have hsub := Finset.mem_powerset.mp hMpow
    have hnot1 := hclean_agree_symm M hsub hnot2
    obtain ⟨_, _, _, hW_eq, _⟩ := hclean_agree M hsub hnot1
    rw [hW_eq]
  -- Bound each dirty rank-≥ 3 sum using `dirty_tail_bound` with `R = 3`.
  have hdirty_bound : ∀ σ : Cover G m,
      |∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M ∧ SubgraphTouches σ Dirty M),
        (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)| ≤
      tailConst G k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 := by
    intro σ
    have hsub : (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M ∧ SubgraphTouches σ Dirty M) =
        (covEdges G m).powerset.filter
          (fun M => 3 ≤ coverRank σ M ∧ 1 ≤ compCount σ M ∧ SubgraphTouches σ Dirty M) := by
      ext M
      simp only [mem_filter]
      constructor
      · rintro ⟨hpow, hr, ht⟩
        have hne : M.Nonempty := by
          rcases ht with ⟨p, hp, _⟩; exact ⟨p, hp⟩
        exact ⟨hpow, hr, compCount_pos_of_nonempty σ hne, ht⟩
      · rintro ⟨hpow, hr, _, ht⟩; exact ⟨hpow, hr, ht⟩
    calc |∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M ∧ SubgraphTouches σ Dirty M),
            (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)|
        ≤ ∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ M ∧ SubgraphTouches σ Dirty M),
            |(-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ M ∈ (covEdges G m).powerset.filter
            (fun M => 3 ≤ coverRank σ M ∧ 1 ≤ compCount σ M ∧ SubgraphTouches σ Dirty M),
            (weightΦ G σ k M : ℝ) := by
          rw [hsub]
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ tailConst G k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 :=
          dirty_tail_bound G σ hk hm Dirty 3
  -- Combine rank ≤ 2 difference and dirty rank ≥ 3 bounds.
  rw [hdecomp σ₁, hdecomp σ₂]
  have hr2 := rank_le_two_diff_eq_defect G σ₁ σ₂ hn hk
  rw [hbinom_eq] at hr2
  set R1 := ∑ M ∈ (covEdges G m).powerset.filter (fun M => coverRank σ₁ M ≤ 2),
      (-1 : ℝ) ^ M.card * (weightΦ G σ₁ k M : ℝ)
  set R2 := ∑ M ∈ (covEdges G m).powerset.filter (fun M => coverRank σ₂ M ≤ 2),
      (-1 : ℝ) ^ M.card * (weightΦ G σ₂ k M : ℝ)
  set C1 := ∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ₁ M ∧ ¬ SubgraphTouches σ₁ Dirty M),
      (-1 : ℝ) ^ M.card * (weightΦ G σ₁ k M : ℝ)
  set C2 := ∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ₂ M ∧ ¬ SubgraphTouches σ₂ Dirty M),
      (-1 : ℝ) ^ M.card * (weightΦ G σ₂ k M : ℝ)
  set D1 := ∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ₁ M ∧ SubgraphTouches σ₁ Dirty M),
      (-1 : ℝ) ^ M.card * (weightΦ G σ₁ k M : ℝ)
  set D2 := ∑ M ∈ (covEdges G m).powerset.filter (fun M => 3 ≤ coverRank σ₂ M ∧ SubgraphTouches σ₂ Dirty M),
      (-1 : ℝ) ^ M.card * (weightΦ G σ₂ k M : ℝ)
  have hcancel : (R1 + C1 + D1 - (R2 + C2 + D2)) -
      ((triangleDefect G σ₁ : ℝ) - (triangleDefect G σ₂ : ℝ)) *
        (((k : ℝ) / (m : ℝ)) ^ 3 * ((m.choose k : ℝ) ^ n)) = D1 - D2 := by
    rw [hclean_sum_eq, ← hr2]; ring
  rw [hcancel]
  have hd1 := hdirty_bound σ₁
  have hd2 := hdirty_bound σ₂
  calc |D1 - D2| ≤ |D1| + |D2| := abs_sub D1 D2
    _ ≤ tailConst G k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 +
        tailConst G k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 := add_le_add hd1 hd2
    _ = 2 * tailConst G k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 := by ring

/-- **$k$-Fold Kaul–Mudrock Q9 (`Fin n` version)**:
$P_k(G, m) - P_{\mathrm{DP}, k}(G, m) \le C \cdot m^{kn - 3}$ for all $m \ge k$. -/
theorem kfold_asymptotic_bound_fin {n : ℕ} (G : FinGraph (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, k ≤ m →
      (chromKCount G m k : ℝ) - (dpKMin G m k : ℝ) ≤ C * (m : ℝ) ^ (k * n - 3) := by
  by_cases hn : n < 3
  · refine ⟨1, zero_lt_one, fun m _ => ?_⟩
    have hA : IsAcyclic G := isAcyclic_of_card_lt_three G (by simpa using hn)
    rw [dpKMin_acyclic_eq_chromKCount G hA m k, sub_self]
    positivity
  · have hn3 : 3 ≤ n := by omega
    refine ⟨2 * tailConst G k + 1, by linarith [tailConst_nonneg G k], fun m hm => ?_⟩
    obtain ⟨σ, hσ⟩ := dpKMin_exists G m k
    rw [← hσ]
    have hcd := clean_dirty_diff_bound G σ (canonicalCover G m) hn3 hk hm univ
      (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ => mem_univ _)
      (fun _ _ a ha => by simp at ha)
    rw [triangleDefect_canonical, Nat.cast_zero, sub_zero, card_univ, Fintype.card_fin] at hcd
    have hlow := (abs_le.mp hcd).1
    have hdef_nn : 0 ≤ (triangleDefect G σ : ℝ) *
        (((k : ℝ) / (m : ℝ)) ^ 3 * ((m.choose k : ℝ) ^ n)) := by positivity
    have hbound1 : (chromKCount G m k : ℝ) - (dpKCount G σ k : ℝ) ≤
        2 * tailConst G k * (m : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 := by
      unfold chromKCount; linarith
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hchoose_le : (m.choose k : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast choose_le_pow_self m k
    have hpow_le : ((m.choose k : ℝ) ^ n) ≤ (m : ℝ) ^ (k * n) := by
      calc ((m.choose k : ℝ) ^ n) ≤ ((m : ℝ) ^ k) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hchoose_le n
        _ = (m : ℝ) ^ (k * n) := by rw [← pow_mul]
    have hkn3 : 3 ≤ k * n := by nlinarith
    have hdiv_eq : (m : ℝ) * ((m : ℝ) ^ (k * n)) / (m : ℝ) ^ 4 = (m : ℝ) ^ (k * n - 3) := by
      have hexp : k * n = (k * n - 3) + 3 := by omega
      conv_lhs => rw [hexp, pow_add]
      field_simp [hm_pos.ne']
    have htc := tailConst_nonneg G k
    calc (chromKCount G m k : ℝ) - (dpKCount G σ k : ℝ)
        ≤ 2 * tailConst G k * (m : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 := hbound1
      _ ≤ 2 * tailConst G k * (m : ℝ) * ((m : ℝ) ^ (k * n)) / (m : ℝ) ^ 4 := by gcongr
      _ = 2 * tailConst G k * ((m : ℝ) * ((m : ℝ) ^ (k * n)) / (m : ℝ) ^ 4) := by ring
      _ = 2 * tailConst G k * (m : ℝ) ^ (k * n - 3) := by rw [hdiv_eq]
      _ ≤ (2 * tailConst G k + 1) * (m : ℝ) ^ (k * n - 3) := by
          have hnn : 0 ≤ (m : ℝ) ^ (k * n - 3) := by positivity
          nlinarith

/-- **Master Theorem 1 ($k$-Fold Kaul–Mudrock Q9)**:
For EVERY finite simple graph $G$ on $n$ vertices and EVERY multiplicity $k \ge 1$,
there exists $C > 0$ such that for all $m \ge k$,
$P_k(G, m) - P_{\mathrm{DP}, k}(G, m) \le C \cdot m^{kn - 3}$. -/
theorem kfold_asymptotic_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, k ≤ m →
      (chromKCount G m k : ℝ) - (dpKMin G m k : ℝ) ≤
        C * (m : ℝ) ^ (k * Fintype.card V - 3) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ := G.isoMapEquiv e
  obtain ⟨C, hC, hbound⟩ := kfold_asymptotic_bound_fin (G.mapEquiv e) hk
  refine ⟨C, hC, fun m hm => ?_⟩
  rw [chromKCount_iso φ m k, dpKMin_iso φ m k]
  exact hbound m hm

/-! ## Section 6: Master Theorem 2 — $k$-Fold Cone-Join Exactness (Kaul–Mudrock Q12) -/

/-- The cone join $G \vee K_1$ adds a universal apex vertex `none` adjacent to every `some v`. -/
def coneJoin {V : Type*} (G : FinGraph V) : FinGraph (Option V) where
  Adj x y := match x, y with
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
    | none, none => False
  symm := by
    intro u v huv
    cases u <;> cases v
    · exact huv
    · trivial
    · trivial
    · exact G.symm huv
  loopless := by
    intro u
    cases u with
    | none => exact id
    | some v => exact G.loopless v

/-- Indexed cone join on `Fin (n + 1)` with apex `0` and base `i.succ`. -/
def coneJoinFin {n : ℕ} (G : FinGraph (Fin n)) : FinGraph (Fin (n + 1)) where
  Adj x y :=
    if hx : x = 0 then y ≠ 0
    else if hy : y = 0 then True
    else G.Adj (x.pred hx) (y.pred hy)
  symm := by
    intro x y hxy
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · simp [hx, hy] at hxy
      · simp [hx, hy]
    · by_cases hy : y = 0
      · simp [hx, hy]
      · simp only [dite_eq_right hx, dite_eq_right hy] at hxy ⊢
        exact G.symm hxy
  loopless := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0] at hx
    · simp only [dite_eq_right hx0] at hx
      exact G.loopless (x.pred hx0) hx

/-- Isomorphism between `coneJoin G` on `Option V` and `coneJoinFin (G.mapEquiv (equivFin V))`. -/
noncomputable def coneJoinIso {V : Type*} [Fintype V] (G : FinGraph V) :
    (coneJoin G).Iso (coneJoinFin (G.mapEquiv (Fintype.equivFin V))) := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let e : Option V ≃ Fin (Fintype.card V + 1) :=
    { toFun := fun o => match o with
        | none => 0
        | some v => (eV v).succ
      invFun := fun i => if hi : i = 0 then none else some (eV.symm (i.pred hi))
      left_inv := fun o => by
        cases o with
        | none => simp
        | some v =>
          have hne : (eV v).succ ≠ 0 := Fin.succ_ne_zero _
          simp [hne]
      right_inv := fun i => by
        by_cases hi : i = 0
        · simp [hi]
        · simp [hi] }
  refine ⟨e, fun u v => ?_⟩
  cases u with
  | none =>
    cases v with
    | none => simp [e, coneJoin, coneJoinFin]
    | some w => simp [e, coneJoin, coneJoinFin, Fin.succ_ne_zero]
  | some u' =>
    cases v with
    | none => simp [e, coneJoin, coneJoinFin, Fin.succ_ne_zero]
    | some v' =>
      have hu : (eV u').succ ≠ 0 := Fin.succ_ne_zero _
      have hv : (eV v').succ ≠ 0 := Fin.succ_ne_zero _
      simp [e, eV, coneJoin, coneJoinFin, FinGraph.mapEquiv, hu, hv]

/-- **$k$-Fold Cone-Join Exactness (`Fin n` version)**:
for every `G : FinGraph (Fin n)` and `k ≥ 1`, `dpKMin (coneJoinFin G) m k = chromKCount (coneJoinFin G) m k`
for all sufficiently large `m`. -/
theorem kfold_cone_join_exact_fin {n : ℕ} (G : FinGraph (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → dpKMin (coneJoinFin G) m k = chromKCount (coneJoinFin G) m k := by
  let H := coneJoinFin G
  by_cases hn : n + 1 < 3
  · refine ⟨0, fun m _ => ?_⟩
    exact dpKMin_acyclic_eq_chromKCount H (isAcyclic_of_card_lt_three H (by simpa using hn)) m k
  · have hn3 : 3 ≤ n + 1 := by omega
    refine ⟨max k (Nat.ceil (2 * tailConst H k) + 1), fun m hm => ?_⟩
    have hkm : k ≤ m := (le_max_left _ _).trans hm
    have hm_gt : 2 * tailConst H k < (m : ℝ) := by
      have h1 : (Nat.ceil (2 * tailConst H k) + 1 : ℕ) ≤ m := (le_max_right _ _).trans hm
      have h2 : (2 * tailConst H k : ℝ) ≤ (Nat.ceil (2 * tailConst H k) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (2 * tailConst H k) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    apply le_antisymm (dpKMin_le_chromKCount H m k)
    obtain ⟨σ, hσ⟩ := dpKMin_exists H m k
    rw [← hσ]
    -- Gauge-fix the apex star (`0 — v` for all `v ≠ 0`) to identity.
    let g : Fin (n + 1) → Equiv.Perm (Fin m) := fun v =>
      if v = 0 then 1 else σ.perm 0 v
    let σ' := gaugeTransform σ g
    rw [← dpKCount_gaugeTransform H σ g k]
    have hapex : ∀ v : Fin (n + 1), v ≠ 0 → σ'.perm 0 v = 1 := by
      intro v hv
      change (g v)⁻¹ * σ.perm 0 v * g 0 = 1
      simp [g, hv]
    -- Define `Dirty` as the colors moved by at least one edge of `σ'`.
    let Dirty : Finset (Fin m) := univ.filter fun a =>
      ∃ e ∈ dirEdges H, σ'.perm e.1 e.2 a ≠ a
    have hInv : ColorInvariant σ' Dirty := by
      intro e he a ha
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hall
      push Not at hall
      have hfix_e : σ'.perm e.1 e.2 (σ'.perm e.1 e.2 a) = σ'.perm e.1 e.2 a := hall e he
      have ha_fix : σ'.perm e.1 e.2 a = a := (σ'.perm e.1 e.2).injective hfix_e
      obtain ⟨e', he', hne'⟩ := (mem_filter.mp ha).2
      exact hne' (ha_fix ▸ hall e' he')
    have hAgree : ∀ e ∈ dirEdges H, ∀ a ∈ univ \ Dirty,
        σ'.perm e.1 e.2 a = (canonicalCover H m).perm e.1 e.2 a := by
      intro e he a ha
      have hnotD : a ∉ Dirty := (Finset.mem_sdiff.mp ha).2
      simp only [Dirty, mem_filter, mem_univ, true_and, not_exists, not_and, not_not] at hnotD
      exact hnotD e he
    -- Every dirty color breaks an apex triangle `(0, e.1, e.2)`, so `Dirty.card ≤ triangleDefect H σ'`.
    have hDirty_le : Dirty.card ≤ triangleDefect H σ' := by
      have hsub : Dirty ⊆ (dirTriangles H).biUnion fun t =>
          univ.filter fun a : Fin m => ¬ triOk σ' t a := by
        intro a ha
        obtain ⟨e, he, hne⟩ := (mem_filter.mp ha).2
        obtain ⟨hlt, hadj⟩ := mem_dirEdges_iff.mp he
        have he1_ne : e.1 ≠ 0 := by
          intro h0
          have he2_ne : e.2 ≠ 0 := by intro h2; rw [h0, h2] at hlt; exact lt_irrefl _ hlt
          rw [h0, hapex e.2 he2_ne] at hne
          exact hne rfl
        have he2_ne : e.2 ≠ 0 := by
          intro h0; rw [h0] at hlt; exact absurd hlt (Fin.not_lt_zero _)
        have htri : (0, e.1, e.2) ∈ dirTriangles H := by
          refine mem_filter.mpr ⟨mem_univ _, Fin.pos_of_ne_zero he1_ne, hlt, ?_, hadj, ?_⟩
          · simp [H, coneJoinFin, he1_ne]
          · simp [H, coneJoinFin, he2_ne]
        refine mem_biUnion.mpr ⟨(0, e.1, e.2), htri, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        unfold triOk
        rw [hapex e.1 he1_ne, hapex e.2 he2_ne]
        exact hne
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcd := clean_dirty_diff_bound H σ' (canonicalCover H m) hn3 hk hkm Dirty hInv
      (fun _ _ _ ha => ha) hAgree
    rw [triangleDefect_canonical, Nat.cast_zero, sub_zero] at hcd
    have hlow := (abs_le.mp hcd).1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk3_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_ge1
    have hD_le_r : (Dirty.card : ℝ) ≤ (triangleDefect H σ' : ℝ) := by exact_mod_cast hDirty_le
    have htc := tailConst_nonneg H k
    have hstep : 2 * tailConst H k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ (n + 1)) / (m : ℝ) ^ 4 ≤
        (triangleDefect H σ' : ℝ) * (((k : ℝ) / (m : ℝ)) ^ 3 * ((m.choose k : ℝ) ^ (n + 1))) := by
      have h1 : 2 * tailConst H k * (Dirty.card : ℝ) ≤ (triangleDefect H σ' : ℝ) * (m : ℝ) := by
        calc 2 * tailConst H k * (Dirty.card : ℝ)
            ≤ 2 * tailConst H k * (triangleDefect H σ' : ℝ) := by gcongr
          _ ≤ (m : ℝ) * (triangleDefect H σ' : ℝ) := by gcongr
          _ = (triangleDefect H σ' : ℝ) * (m : ℝ) := by ring
      have h2 : (triangleDefect H σ' : ℝ) * (m : ℝ) * ((m.choose k : ℝ) ^ (n + 1)) / (m : ℝ) ^ 4 ≤
          (triangleDefect H σ' : ℝ) * ((k : ℝ) ^ 3 * (m : ℝ)) * ((m.choose k : ℝ) ^ (n + 1)) / (m : ℝ) ^ 4 := by
        have h3 : (triangleDefect H σ' : ℝ) * (m : ℝ) ≤ (triangleDefect H σ' : ℝ) * ((k : ℝ) ^ 3 * (m : ℝ)) := by
          have hnn : 0 ≤ (triangleDefect H σ' : ℝ) * (m : ℝ) := by positivity
          nlinarith
        gcongr
      calc 2 * tailConst H k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ (n + 1)) / (m : ℝ) ^ 4
          ≤ (triangleDefect H σ' : ℝ) * (m : ℝ) * ((m.choose k : ℝ) ^ (n + 1)) / (m : ℝ) ^ 4 := by gcongr
        _ ≤ (triangleDefect H σ' : ℝ) * ((k : ℝ) ^ 3 * (m : ℝ)) * ((m.choose k : ℝ) ^ (n + 1)) / (m : ℝ) ^ 4 := h2
        _ = (triangleDefect H σ' : ℝ) * (((k : ℝ) / (m : ℝ)) ^ 3 * ((m.choose k : ℝ) ^ (n + 1))) := by
            field_simp [hm_pos.ne']
    have hge_real : (chromKCount H m k : ℝ) ≤ (dpKCount H σ' k : ℝ) := by
      unfold chromKCount; linarith
    exact_mod_cast hge_real

/-- **Master Theorem 2 ($k$-Fold Kaul–Mudrock Q12 / Cone-Join Exactness)**:
For EVERY finite simple graph $G$ and EVERY multiplicity $k \ge 1$, there exists $N$ such that
for all $m \ge N$, $P_{\mathrm{DP}, k}(G \vee K_1, m) = P_k(G \vee K_1, m)$. -/
theorem kfold_cone_join_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → dpKMin (coneJoin G) m k = chromKCount (coneJoin G) m k := by
  let φ := coneJoinIso G
  obtain ⟨N, hN⟩ := kfold_cone_join_exact_fin (G.mapEquiv (Fintype.equivFin V)) hk
  refine ⟨N, fun m hm => ?_⟩
  rw [dpKMin_iso φ m k, chromKCount_iso φ m k]
  exact hN m hm

/-! ## Section 7: $k$-Fold Non-Eventual-Polynomiality (Kaul–Mudrock Q7 Disproof for ALL $k \ge 1$) -/

/-- A sequence `f : ℕ → ℝ` is eventually polynomial if it agrees with some real polynomial
for all sufficiently large `m`. -/
def EventuallyPolynomial (f : ℕ → ℝ) : Prop :=
  ∃ (P : Polynomial ℝ) (N : ℕ), ∀ m : ℕ, N ≤ m → f m = P.eval (m : ℝ)

/-! ### Part 7A: Flat $\mathbb{Z}_2$-Covers, Bivariate Polynomiality, and Essential 4-Cycle Obstruction -/

/-- Involution on `Fin m` swapping `2*j ↔ 2*j + 1` for `j < P` and fixing all `i ≥ 2*P`. -/
def involutionAt (m P : ℕ) (hP : 2 * P ≤ m) : Equiv.Perm (Fin m) where
  toFun x :=
    if h : x.val < 2 * P then
      if he : x.val % 2 = 0 then ⟨x.val + 1, by omega⟩ else ⟨x.val - 1, by omega⟩
    else x
  invFun x :=
    if h : x.val < 2 * P then
      if he : x.val % 2 = 0 then ⟨x.val + 1, by omega⟩ else ⟨x.val - 1, by omega⟩
    else x
  left_inv x := by
    by_cases h : x.val < 2 * P
    · by_cases he : x.val % 2 = 0
      · have h1 : x.val + 1 < 2 * P := by omega
        have h2 : (x.val + 1) % 2 ≠ 0 := by omega
        ext; simp [h, he, h1, h2]
      · have h1 : x.val - 1 < 2 * P := by omega
        have h2 : (x.val - 1) % 2 = 0 := by omega
        ext; simp [h, he, h1, h2]; omega
    · simp [h]
  right_inv x := by
    by_cases h : x.val < 2 * P
    · by_cases he : x.val % 2 = 0
      · have h1 : x.val + 1 < 2 * P := by omega
        have h2 : (x.val + 1) % 2 ≠ 0 := by omega
        ext; simp [h, he, h1, h2]
      · have h1 : x.val - 1 < 2 * P := by omega
        have h2 : (x.val - 1) % 2 = 0 := by omega
        ext; simp [h, he, h1, h2]; omega
    · simp [h]

lemma involutionAt_inv {m P : ℕ} (hP : 2 * P ≤ m) :
    (involutionAt m P hP).symm = involutionAt m P hP := rfl

lemma involutionAt_invol {m P : ℕ} (hP : 2 * P ≤ m) (x : Fin m) :
    involutionAt m P hP (involutionAt m P hP x) = x :=
  (involutionAt m P hP).left_inv x

/-- Flat $\mathbb{Z}_2$-cover of `G` on `Fin m` with `P` swapped pairs and `m - 2*P` fixed colors. -/
def flatCoverAt {n : ℕ} (G : FinGraph (Fin n)) (twist : Fin n → Fin n → Bool)
    (htw_symm : ∀ u v, twist u v = twist v u) (m P : ℕ) (hP : 2 * P ≤ m) : Cover G m where
  perm u v := if twist u v then involutionAt m P hP else 1
  symm_inv u v _ := by
    rw [htw_symm v u]
    by_cases h : twist u v = true
    · simp [h, involutionAt_inv]
    · simp [h]; rfl

/-- Any cover defined by an arbitrary involution `τ` along `twist` is flat (defect 0) whenever
all triangles are untwisted. -/
lemma triangleDefect_of_involution {n m : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool)
    (htw_tri : ∀ t ∈ dirTriangles G,
      xor (twist t.1 t.2.1) (xor (twist t.2.1 t.2.2) (twist t.1 t.2.2)) = false)
    (σ : Cover G m) (τ : Equiv.Perm (Fin m)) (hτ : ∀ a, τ (τ a) = a)
    (hσ : ∀ e ∈ dirEdges G, σ.perm e.1 e.2 = if twist e.1 e.2 then τ else 1) :
    triangleDefect G σ = 0 := by
  unfold triangleDefect
  refine Finset.sum_eq_zero fun t ht => ?_
  obtain ⟨huv, hvw, hadj1, hadj2, hadj3⟩ := (mem_filter.mp ht).2
  have huw : t.1 < t.2.2 := huv.trans hvw
  have h1 := hσ (t.1, t.2.1) (mem_dirEdges_iff.mpr ⟨huv, hadj1⟩)
  have h2 := hσ (t.2.1, t.2.2) (mem_dirEdges_iff.mpr ⟨hvw, hadj2⟩)
  have h3 := hσ (t.1, t.2.2) (mem_dirEdges_iff.mpr ⟨huw, hadj3⟩)
  have htx := htw_tri t ht
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  apply (mem_filter.mp ha).2
  unfold triOk
  rw [h1, h2, h3]
  cases hb1 : twist t.1 t.2.1 <;> cases hb2 : twist t.2.1 t.2.2 <;> cases hb3 : twist t.1 t.2.2
  all_goals
    simp only [hb1, hb2, hb3] at htx
    first | (simp at htx; done) | simp [hτ]

/-- Any cover governed by an involution `τ` along `twist` has the exact same `dpKCount` as
`flatCoverAt G twist htw_symm m P hP` for some `P` with `2 * P ≤ m`. -/
lemma dpKCount_involution_eq_flatCoverAt {n m : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool) (htw_symm : ∀ u v, twist u v = twist v u)
    (σ : Cover G m) (τ : Equiv.Perm (Fin m)) (hτ : ∀ a, τ (τ a) = a)
    (hσ : ∀ u v, G.Adj u v → σ.perm u v = if twist u v then τ else 1) (k : ℕ) :
    ∃ (P : ℕ) (hP : 2 * P ≤ m),
      dpKCount G σ k = dpKCount G (flatCoverAt G twist htw_symm m P hP) k := by
  let Lt : Finset (Fin m) := univ.filter (fun a : Fin m => a < τ a)
  let Gt : Finset (Fin m) := univ.filter (fun a : Fin m => τ a < a)
  let Fix : Finset (Fin m) := univ.filter (fun a : Fin m => τ a = a)
  have hGt_eq : Gt = Lt.image τ := by
    ext x
    simp only [Gt, Lt, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx; exact ⟨τ x, by rw [hτ]; exact hx, hτ x⟩
    · rintro ⟨y, hy, rfl⟩; rw [hτ]; exact hy
  have hGt_card : Gt.card = Lt.card := by
    rw [hGt_eq, Finset.card_image_of_injective _ τ.injective]
  have hdisj1 : Disjoint Lt Gt := Finset.disjoint_left.mpr fun x h1 h2 =>
    lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hdisj2 : Disjoint (Lt ∪ Gt) Fix := Finset.disjoint_left.mpr fun x h1 h2 => by
    have hf := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with hlt | hgt
    · exact ne_of_lt (mem_filter.mp hlt).2 hf.symm
    · exact ne_of_gt (mem_filter.mp hgt).2 hf.symm
  have hunion : (Lt ∪ Gt) ∪ Fix = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true, Lt, Gt, Fix, mem_filter, true_and]
    rcases lt_trichotomy x (τ x) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hsum_card : 2 * Lt.card + Fix.card = m := by
    have h1 : ((Lt ∪ Gt) ∪ Fix).card = m := by rw [hunion, card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hGt_card] at h1
    omega
  let P := Lt.card
  let F := Fix.card
  have hP : 2 * P ≤ m := by omega
  -- Construct an explicit permutation `e : Equiv.Perm (Fin m)` conjugating `involutionAt m P hP` to `τ`.
  let eLt : Fin P ≃o {x : Fin m // x ∈ Lt} := Lt.orderIsoOfFin rfl
  let eFix : Fin F ≃o {x : Fin m // x ∈ Fix} := Fix.orderIsoOfFin rfl
  let toF : Fin m → Fin m := fun i =>
    if hi : i.val < 2 * P then
      let j : Fin P := ⟨i.val / 2, by omega⟩
      if i.val % 2 = 0 then (eLt j).1 else τ (eLt j).1
    else
      (eFix ⟨i.val - 2 * P, by omega⟩).1
  have htoF_inj : Function.Injective toF := by
    intro i₁ i₂ hEq
    by_cases h1 : i₁.val < 2 * P <;> by_cases h2 : i₂.val < 2 * P
    · simp only [toF, dite_eq_left h1, dite_eq_left h2] at hEq
      by_cases he1 : i₁.val % 2 = 0 <;> by_cases he2 : i₂.val % 2 = 0
      · simp only [ite_eq_left he1, ite_eq_left he2] at hEq
        have hj : (⟨i₁.val / 2, by omega⟩ : Fin P) = ⟨i₂.val / 2, by omega⟩ :=
          eLt.injective (Subtype.ext hEq)
        have hdiv : i₁.val / 2 = i₂.val / 2 := congrArg Fin.val hj
        exact Fin.ext (by omega)
      · simp only [ite_eq_left he1, ite_eq_right he2] at hEq
        exfalso
        have hmem1 : (eLt ⟨i₁.val / 2, by omega⟩).1 ∈ Lt := (eLt _).2
        have hmem2 : τ (eLt ⟨i₂.val / 2, by omega⟩).1 ∈ Gt := by
          rw [hGt_eq]; exact mem_image_of_mem _ (eLt _).2
        exact Finset.disjoint_left.mp hdisj1 hmem1 (hEq ▸ hmem2)
      · simp only [ite_eq_right he1, ite_eq_left he2] at hEq
        exfalso
        have hmem1 : τ (eLt ⟨i₁.val / 2, by omega⟩).1 ∈ Gt := by
          rw [hGt_eq]; exact mem_image_of_mem _ (eLt _).2
        have hmem2 : (eLt ⟨i₂.val / 2, by omega⟩).1 ∈ Lt := (eLt _).2
        exact Finset.disjoint_left.mp hdisj1 hmem2 (hEq.symm ▸ hmem1)
      · simp only [ite_eq_right he1, ite_eq_right he2] at hEq
        have hj : (⟨i₁.val / 2, by omega⟩ : Fin P) = ⟨i₂.val / 2, by omega⟩ :=
          eLt.injective (Subtype.ext (τ.injective hEq))
        have hdiv : i₁.val / 2 = i₂.val / 2 := congrArg Fin.val hj
        exact Fin.ext (by omega)
    · exfalso
      simp only [toF, dite_eq_left h1, dite_eq_right h2] at hEq
      have hmem2 : (eFix ⟨i₂.val - 2 * P, by omega⟩).1 ∈ Fix := (eFix _).2
      by_cases he1 : i₁.val % 2 = 0
      · simp only [ite_eq_left he1] at hEq
        exact Finset.disjoint_left.mp hdisj2 (mem_union_left _ (eLt _).2) (hEq ▸ hmem2)
      · simp only [ite_eq_right he1] at hEq
        have hgt : τ (eLt ⟨i₁.val / 2, by omega⟩).1 ∈ Gt := by
          rw [hGt_eq]; exact mem_image_of_mem _ (eLt _).2
        exact Finset.disjoint_left.mp hdisj2 (mem_union_right _ hgt) (hEq ▸ hmem2)
    · exfalso
      simp only [toF, dite_eq_right h1, dite_eq_left h2] at hEq
      have hmem1 : (eFix ⟨i₁.val - 2 * P, by omega⟩).1 ∈ Fix := (eFix _).2
      by_cases he2 : i₂.val % 2 = 0
      · simp only [ite_eq_left he2] at hEq
        exact Finset.disjoint_left.mp hdisj2 (mem_union_left _ (eLt _).2) (hEq.symm ▸ hmem1)
      · simp only [ite_eq_right he2] at hEq
        have hgt : τ (eLt ⟨i₂.val / 2, by omega⟩).1 ∈ Gt := by
          rw [hGt_eq]; exact mem_image_of_mem _ (eLt _).2
        exact Finset.disjoint_left.mp hdisj2 (mem_union_right _ hgt) (hEq.symm ▸ hmem1)
    · simp only [toF, dite_eq_right h1, dite_eq_right h2] at hEq
      have hj := eFix.injective (Subtype.ext hEq)
      have hsub : i₁.val - 2 * P = i₂.val - 2 * P := congrArg Fin.val hj
      exact Fin.ext (by omega)
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
  have hconj : ∀ x : Fin m, τ (e x) = e (involutionAt m P hP x) := by
    intro x
    change τ (toF x) = toF (involutionAt m P hP x)
    by_cases h : x.val < 2 * P
    · by_cases he : x.val % 2 = 0
      · have h1 : x.val + 1 < 2 * P := by omega
        have h2 : (x.val + 1) % 2 ≠ 0 := by omega
        have hdiv : (x.val + 1) / 2 = x.val / 2 := by omega
        have hinv_eq : involutionAt m P hP x = ⟨x.val + 1, by omega⟩ := by
          ext; simp [involutionAt, h, he]
        rw [hinv_eq]
        simp only [toF, dite_eq_left h, ite_eq_left he, dite_eq_left h1, ite_eq_right h2]
        congr 3; exact Fin.ext hdiv.symm
      · have h1 : x.val - 1 < 2 * P := by omega
        have h2 : (x.val - 1) % 2 = 0 := by omega
        have hdiv : (x.val - 1) / 2 = x.val / 2 := by omega
        have hinv_eq : involutionAt m P hP x = ⟨x.val - 1, by omega⟩ := by
          ext; simp [involutionAt, h, he]
        rw [hinv_eq]
        simp only [toF, dite_eq_left h, ite_eq_right he, dite_eq_left h1, ite_eq_left h2]
        rw [hτ]
        congr 2; exact Fin.ext hdiv.symm
    · have hinv_eq : involutionAt m P hP x = x := by ext; simp [involutionAt, h]
      rw [hinv_eq]
      simp only [toF, dite_eq_right h]
      exact (mem_filter.mp (eFix ⟨x.val - 2 * P, by omega⟩).2).2
  refine ⟨P, hP, ?_⟩
  rw [← dpKCount_gaugeTransform G σ (fun _ => e) k]
  unfold dpKCount
  have heq_prop : ∀ c : KAssign (Fin n) m k,
      ProperK G (gaugeTransform σ (fun _ => e)) c ↔
      ProperK G (flatCoverAt G twist htw_symm m P hP) c := by
    intro c
    simp only [properK_iff]
    have hperm_eq : ∀ ⦃u v : Fin n⦄, G.Adj u v →
        (gaugeTransform σ (fun _ => e)).perm u v =
        (flatCoverAt G twist htw_symm m P hP).perm u v := by
      intro u v huv
      ext a
      simp only [gaugeTransform, flatCoverAt, hσ u v huv, Equiv.Perm.mul_apply]
      by_cases htw : twist u v = true
      · simp only [htw, ↓reduceIte]
        rw [hconj a, Equiv.symm_apply_apply]
      · simp only [htw, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_one, id_eq,
          Equiv.symm_apply_apply]
    constructor <;> intro h u v huv a ha
    · rw [← hperm_eq huv]; exact h huv a ha
    · rw [hperm_eq huv]; exact h huv a ha
  convert Fintype.card_congr (Equiv.subtypeEquivRight heq_prop)

/-! ### Exact Bivariate Polynomial for `flatCoverAt G twist (2 * P + F) P` -/

/-- Univariate real polynomial `choosePoly1 U r = (r!)⁻¹ * ∏ i < r, (U - i)`. -/
noncomputable def choosePoly1 (U : Polynomial ℝ) (r : ℕ) : Polynomial ℝ :=
  Polynomial.C ((r.factorial : ℝ)⁻¹) * ∏ i ∈ Finset.range r, (U - Polynomial.C (i : ℝ))

/-- Bivariate polynomial in `Polynomial (Polynomial ℝ)` representing `U.choose r`. -/
noncomputable def choosePoly2 (U : Polynomial (Polynomial ℝ)) (r : ℕ) :
    Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C ((r.factorial : ℝ)⁻¹)) *
    ∏ i ∈ Finset.range r, (U - Polynomial.C (Polynomial.C (i : ℝ)))

lemma prod_sub_range_eq_descFactorial (N r : ℕ) :
    (∏ i ∈ Finset.range r, ((N : ℝ) - (i : ℝ))) = (N.descFactorial r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases hr : r ≤ N
    · rw [Nat.cast_mul, Nat.cast_sub hr]; ring
    · have h0 : N.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

lemma eval_choosePoly1_nat (U : Polynomial ℝ) (r N : ℕ) (x : ℝ)
    (hU : U.eval x = (N : ℝ)) :
    (choosePoly1 U r).eval x = (N.choose r : ℝ) := by
  unfold choosePoly1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, hU]
  rw [prod_sub_range_eq_descFactorial]
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hnat : (N.descFactorial r : ℝ) = (r.factorial : ℝ) * (N.choose r : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N r
  rw [hnat]
  field_simp [hfac_ne]

lemma map_choosePoly2 (U : Polynomial (Polynomial ℝ)) (r : ℕ) (f : ℝ) :
    (choosePoly2 U r).map (Polynomial.evalRingHom f) =
      choosePoly1 (U.map (Polynomial.evalRingHom f)) r := by
  unfold choosePoly2 choosePoly1
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.map_prod, Polynomial.map_sub]

lemma eval_choosePoly2_nat (U : Polynomial (Polynomial ℝ)) (r N : ℕ) (f x : ℝ)
    (hU : (U.map (Polynomial.evalRingHom f)).eval x = (N : ℝ)) :
    ((choosePoly2 U r).map (Polynomial.evalRingHom f)).eval x = (N.choose r : ℝ) := by
  rw [map_choosePoly2]
  exact eval_choosePoly1_nat _ r N x hU

/-- Nonempty edge pattern inside one twisted pair-block `dirEdges G × Bool`. -/
abbrev PairPat {n : ℕ} (G : FinGraph (Fin n)) :=
  {A : Finset (DirEdge n × Bool) // A ⊆ dirEdges G ×ˢ univ ∧ A.Nonempty}

/-- Nonempty edge pattern inside one untwisted fixed-block `dirEdges G`. -/
abbrev FixPat {n : ℕ} (G : FinGraph (Fin n)) :=
  {B : Finset (DirEdge n) // B ⊆ dirEdges G ∧ B.Nonempty}

/-- Number of colors (`0, 1, 2`) touched at vertex `w` by a pair-block pattern `A`. -/
noncomputable def pairPatFiber {n : ℕ} {G : FinGraph (Fin n)} (twist : Fin n → Fin n → Bool)
    (A : PairPat G) (w : Fin n) : ℕ :=
  ((A.1.biUnion fun p => ({(p.1.1, p.2), (p.1.2, xor (twist p.1.1 p.1.2) p.2)} :
      Finset (Fin n × Bool))).filter fun x => x.1 = w).card

/-- Number of colors (`0, 1`) touched at vertex `w` by a fixed-block pattern `B`. -/
noncomputable def fixPatFiber {n : ℕ} {G : FinGraph (Fin n)} (B : FixPat G) (w : Fin n) : ℕ :=
  if ∃ e ∈ B.1, e.1 = w ∨ e.2 = w then 1 else 0

/-- Exact bivariate polynomial `flatPoly G twist k : Polynomial (Polynomial ℝ)` (outer variable
`X = m = 2*P + F`, inner variable `F`) evaluating to `dpKCount G (flatCoverAt G twist _ (2*P + F) P _) k`
for all `P, F` with `k ≤ 2 * P + F`. -/
noncomputable def flatPoly {n : ℕ} (G : FinGraph (Fin n)) (twist : Fin n → Fin n → Bool) (k : ℕ) :
    Polynomial (Polynomial ℝ) :=
  let Xv : Polynomial (Polynomial ℝ) := Polynomial.X
  let Fv : Polynomial (Polynomial ℝ) := Polynomial.C Polynomial.X
  let Pv : Polynomial (Polynomial ℝ) := Polynomial.C (Polynomial.C (2⁻¹ : ℝ)) * (Xv - Fv)
  let B := k * (dirEdges G).card + 1
  ∑ r1 ∈ Finset.range B, ∑ r2 ∈ Finset.range B,
    choosePoly2 Pv r1 * choosePoly2 Fv r2 *
      ∑ t1 : Fin r1 → PairPat G, ∑ t2 : Fin r2 → FixPat G,
        let s : Fin n → ℕ := fun w =>
          (∑ i : Fin r1, pairPatFiber twist (t1 i) w) + (∑ j : Fin r2, fixPatFiber (t2 j) w)
        let eCnt : ℕ := (∑ i : Fin r1, (t1 i).1.card) + (∑ j : Fin r2, (t2 j).1.card)
        if ∀ w : Fin n, s w ≤ k then
          Polynomial.C (Polynomial.C ((-1 : ℝ) ^ eCnt)) *
            ∏ w : Fin n, choosePoly2 (Xv - Polynomial.C (Polynomial.C (s w : ℝ))) (k - s w)
        else 0

/-- Exact evaluation identity for `flatPoly` at `(F, 2 * P + F)` for all `k ≤ 2 * P + F`. -/
theorem dpKCount_flatCoverAt_eq_eval {n : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool) (htw_symm : ∀ u v, twist u v = twist v u)
    (k P F : ℕ) (hkm : k ≤ 2 * P + F) :
    (dpKCount G (flatCoverAt G twist htw_symm (2 * P + F) P (by omega)) k : ℝ) =
      ((flatPoly G twist k).map (Polynomial.evalRingHom (F : ℝ))).eval ((2 * P + F : ℕ) : ℝ) := by
  let m := 2 * P + F
  let σ := flatCoverAt G twist htw_symm m P (by omega)
  let B := k * (dirEdges G).card + 1
  -- Evaluate the RHS polynomial term by term.
  have hrhs : ((flatPoly G twist k).map (Polynomial.evalRingHom (F : ℝ))).eval (m : ℝ) =
      ∑ r1 ∈ Finset.range B, ∑ r2 ∈ Finset.range B,
        (P.choose r1 : ℝ) * (F.choose r2 : ℝ) *
          ∑ t1 : Fin r1 → PairPat G, ∑ t2 : Fin r2 → FixPat G,
            let s : Fin n → ℕ := fun w =>
              (∑ i : Fin r1, pairPatFiber twist (t1 i) w) + (∑ j : Fin r2, fixPatFiber (t2 j) w)
            let eCnt : ℕ := (∑ i : Fin r1, (t1 i).1.card) + (∑ j : Fin r2, (t2 j).1.card)
            if ∀ w : Fin n, s w ≤ k then
              (-1 : ℝ) ^ eCnt * ∏ w : Fin n, ((m - s w).choose (k - s w) : ℝ)
            else 0 := by
    unfold flatPoly
    dsimp only
    rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Polynomial.map_sum, map_sum]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul]
    simp only [Polynomial.coe_evalRingHom]
    have hPv : ((Polynomial.C (Polynomial.C (2⁻¹ : ℝ)) * (Polynomial.X - Polynomial.C Polynomial.X)).map
        (Polynomial.evalRingHom (F : ℝ))).eval (m : ℝ) = (P : ℝ) := by
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_sub, m]
      push_cast; ring
    have hFv : ((Polynomial.C Polynomial.X : Polynomial (Polynomial ℝ)).map
        (Polynomial.evalRingHom (F : ℝ))).eval (m : ℝ) = (F : ℝ) := by
      simp
    rw [eval_choosePoly2_nat _ r1 P (F : ℝ) (m : ℝ) hPv,
        eval_choosePoly2_nat _ r2 F (F : ℝ) (m : ℝ) hFv]
    congr 1
    rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Polynomial.map_sum, map_sum]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    simp only [Polynomial.coe_evalRingHom]
    split_ifs with hs
    · simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, Polynomial.coe_evalRingHom]
      congr 1
      refine Finset.prod_congr rfl fun w _ => ?_
      have hsw_le : (∑ i : Fin r1, pairPatFiber twist (t1 i) w) +
          (∑ j : Fin r2, fixPatFiber (t2 j) w) ≤ m := (hs w).trans hkm
      apply eval_choosePoly2_nat _ _ (m - _) (F : ℝ) (m : ℝ)
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      rw [Nat.cast_sub hsw_le]
    · simp
  rw [hrhs, dpKCount_eq_inclusion_exclusion]
  -- Drop invalid `M` (weight 0).
  let ValM := (covEdges G m).powerset.filter (IsValid σ k)
  have hvalid_sum : ∑ M ∈ (covEdges G m).powerset, (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ) =
      ∑ M ∈ ValM, (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun M hM hnot => ?_
    have hnotV : ¬ IsValid σ k M := fun hv => hnot (mem_filter.mpr ⟨hM, hv⟩)
    simp [weightΦ_eq_zero_of_not_isValid σ hnotV]
  rw [hvalid_sum]
  -- Decompose any `M ⊆ covEdges G m` into its pair-blocks `i : Fin P` and fixed-blocks `j : Fin F`.
  let pairCol (i : Fin P) (b : Bool) : Fin m :=
    ⟨2 * i.val + b.toNat, by dsimp [m]; have hb : b.toNat ≤ 1 := (by cases b <;> decide); omega⟩
  let fixCol (j : Fin F) : Fin m := ⟨2 * P + j.val, by dsimp [m]; omega⟩
  let pairBlock (M : Finset (DirEdge n × Fin m)) (i : Fin P) : Finset (DirEdge n × Bool) :=
    (dirEdges G ×ˢ univ).filter fun eb => (eb.1, pairCol i eb.2) ∈ M
  let fixBlock (M : Finset (DirEdge n × Fin m)) (j : Fin F) : Finset (DirEdge n) :=
    (dirEdges G).filter fun e => (e, fixCol j) ∈ M
  let mkM {r1 r2 : ℕ} (I1 : {S : Finset (Fin P) // S.card = r1})
      (I2 : {S : Finset (Fin F) // S.card = r2})
      (t1 : Fin r1 → PairPat G) (t2 : Fin r2 → FixPat G) : Finset (DirEdge n × Fin m) :=
    ((univ : Finset (Fin r1)).biUnion fun l =>
      (t1 l).1.image fun eb => (eb.1, pairCol (I1.1.orderEmbOfFin I1.2 l) eb.2)) ∪
    ((univ : Finset (Fin r2)).biUnion fun l =>
      (t2 l).1.image fun e => (e, fixCol (I2.1.orderEmbOfFin I2.2 l)))
  have hpairCol_inj : ∀ i1 i2 : Fin P, ∀ b1 b2 : Bool,
      pairCol i1 b1 = pairCol i2 b2 → i1 = i2 ∧ b1 = b2 := by
    intro i1 i2 b1 b2 hEq
    have hv := congrArg Fin.val hEq
    cases b1 <;> cases b2 <;> simp [pairCol] at hv ⊢
    all_goals omega
  have hfixCol_inj : ∀ j1 j2 : Fin F, fixCol j1 = fixCol j2 → j1 = j2 := by
    intro j1 j2 hEq
    have hv := congrArg Fin.val hEq
    simp [fixCol] at hv; exact Fin.ext hv
  have hpair_ne_fix : ∀ i : Fin P, ∀ b : Bool, ∀ j : Fin F, pairCol i b ≠ fixCol j := by
    intro i b j hEq
    have hv := congrArg Fin.val hEq
    cases b <;> simp [pairCol, fixCol] at hv <;> omega
  have hσ_pair : ∀ (e : DirEdge n) (i : Fin P) (b : Bool),
      σ.perm e.1 e.2 (pairCol i b) = pairCol i (xor (twist e.1 e.2) b) := by
    intro e i b
    have hi1 : 2 * i.val < 2 * P := by omega
    have hi2 : 2 * i.val + 1 < 2 * P := by omega
    have hmod1 : (2 * i.val) % 2 = 0 := by omega
    ext
    cases htw : twist e.1 e.2 <;> cases b <;>
      simp [σ, flatCoverAt, involutionAt, pairCol, htw, hi1, hi2, hmod1]
  have hσ_fix : ∀ (e : DirEdge n) (j : Fin F), σ.perm e.1 e.2 (fixCol j) = fixCol j := by
    intro e j
    ext
    cases htw : twist e.1 e.2 <;> simp [σ, flatCoverAt, involutionAt, fixCol, htw]
  -- Compute `card` and `fiberColors.card` for `mkM`.
  have hmkM_props : ∀ {r1 r2 : ℕ} (I1 : {S : Finset (Fin P) // S.card = r1})
      (I2 : {S : Finset (Fin F) // S.card = r2})
      (t1 : Fin r1 → PairPat G) (t2 : Fin r2 → FixPat G),
      mkM I1 I2 t1 t2 ⊆ covEdges G m ∧
      (mkM I1 I2 t1 t2).card = (∑ l : Fin r1, (t1 l).1.card) + (∑ l : Fin r2, (t2 l).1.card) ∧
      (∀ w : Fin n, (fiberColors σ (mkM I1 I2 t1 t2) w).card =
        (∑ l : Fin r1, pairPatFiber twist (t1 l) w) + (∑ l : Fin r2, fixPatFiber (t2 l) w)) := by
    intro r1 r2 I1 I2 t1 t2
    let eI1 := I1.1.orderEmbOfFin I1.2
    let eI2 := I2.1.orderEmbOfFin I2.2
    let A1 := (univ : Finset (Fin r1)).biUnion fun l =>
      (t1 l).1.image fun eb => (eb.1, pairCol (eI1 l) eb.2)
    let A2 := (univ : Finset (Fin r2)).biUnion fun l =>
      (t2 l).1.image fun e => (e, fixCol (eI2 l))
    have hsub : A1 ∪ A2 ⊆ covEdges G m := by
      intro p hp
      rcases mem_union.mp hp with hp1 | hp2
      · rcases mem_biUnion.mp hp1 with ⟨l, _, hpl⟩
        rcases mem_image.mp hpl with ⟨eb, heb, rfl⟩
        exact mem_covEdges_iff.mpr (Finset.mem_product.mp ((t1 l).2.1 heb)).1
      · rcases mem_biUnion.mp hp2 with ⟨l, _, hpl⟩
        rcases mem_image.mp hpl with ⟨e, he, rfl⟩
        exact mem_covEdges_iff.mpr ((t2 l).2.1 he)
    have hdisj12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases mem_biUnion.mp hp1 with ⟨l1, _, h1⟩
      rcases mem_image.mp h1 with ⟨eb, _, rfl⟩
      rcases mem_biUnion.mp hp2 with ⟨l2, _, h2⟩
      rcases mem_image.mp h2 with ⟨e, _, hEq⟩
      exact hpair_ne_fix (eI1 l1) eb.2 (eI2 l2) (Prod.mk.inj hEq).2.symm
    have hcard1 : A1.card = ∑ l : Fin r1, (t1 l).1.card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun l _ => Finset.card_image_of_injOn fun x _ y _ hEq =>
          Prod.ext (Prod.mk.inj hEq).1 (hpairCol_inj _ _ _ _ (Prod.mk.inj hEq).2).2
      · intro l1 _ l2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases mem_image.mp hp1 with ⟨x1, _, rfl⟩
        rcases mem_image.mp hp2 with ⟨x2, _, hEq⟩
        exact hne (eI1.injective (hpairCol_inj _ _ _ _ (Prod.mk.inj hEq).2).1).symm
    have hcard2 : A2.card = ∑ l : Fin r2, (t2 l).1.card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun l _ => Finset.card_image_of_injOn fun x _ y _ hEq =>
          (Prod.mk.inj hEq).1
      · intro l1 _ l2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases mem_image.mp hp1 with ⟨x1, _, rfl⟩
        rcases mem_image.mp hp2 with ⟨x2, _, hEq⟩
        exact hne (eI2.injective (hfixCol_inj _ _ (Prod.mk.inj hEq).2)).symm
    have hcard : (A1 ∪ A2).card = (∑ l : Fin r1, (t1 l).1.card) + (∑ l : Fin r2, (t2 l).1.card) := by
      rw [Finset.card_union_of_disjoint hdisj12, hcard1, hcard2]
    have hfib : ∀ w : Fin n, (fiberColors σ (A1 ∪ A2) w).card =
        (∑ l : Fin r1, pairPatFiber twist (t1 l) w) + (∑ l : Fin r2, fixPatFiber (t2 l) w) := by
      intro w
      let F1 (l : Fin r1) : Finset (Fin m) :=
        (((t1 l).1.biUnion fun p => ({(p.1.1, p.2), (p.1.2, xor (twist p.1.1 p.1.2) p.2)} :
            Finset (Fin n × Bool))).filter fun x => x.1 = w).image
          fun x => pairCol (eI1 l) x.2
      let F2 (l : Fin r2) : Finset (Fin m) :=
        if ∃ e ∈ (t2 l).1, e.1 = w ∨ e.2 = w then {fixCol (eI2 l)} else ∅
      have hF_eq : fiberColors σ (A1 ∪ A2) w =
          ((univ : Finset (Fin r1)).biUnion F1) ∪ ((univ : Finset (Fin r2)).biUnion F2) := by
        ext a
        rw [mem_fiberColors_iff]
        simp only [covVerts, A1, A2, mem_biUnion, mem_union, mem_insert, mem_singleton, covSrc, covDst]
        constructor
        · rintro ⟨p, (⟨l, _, hpl⟩ | ⟨l, _, hpl⟩), hwa⟩
          · rcases mem_image.mp hpl with ⟨eb, heb, rfl⟩
            left
            refine ⟨l, mem_univ l, ?_⟩
            rcases hwa with hsrc | hdst
            · have hw1 : w = eb.1.1 := (Prod.mk.inj hsrc).1
              have ha1 : a = pairCol (eI1 l) eb.2 := (Prod.mk.inj hsrc).2
              exact mem_image.mpr ⟨(eb.1.1, eb.2),
                mem_filter.mpr ⟨mem_biUnion.mpr ⟨eb, heb, by simp⟩, hw1.symm⟩, ha1.symm⟩
            · have hw2 : w = eb.1.2 := (Prod.mk.inj hdst).1
              have ha2 : a = pairCol (eI1 l) (xor (twist eb.1.1 eb.1.2) eb.2) :=
                (Prod.mk.inj hdst).2.trans (hσ_pair eb.1 (eI1 l) eb.2)
              exact mem_image.mpr ⟨(eb.1.2, xor (twist eb.1.1 eb.1.2) eb.2),
                mem_filter.mpr ⟨mem_biUnion.mpr ⟨eb, heb, by simp⟩, hw2.symm⟩, ha2.symm⟩
          · rcases mem_image.mp hpl with ⟨e, he, rfl⟩
            right
            refine ⟨l, mem_univ l, ?_⟩
            rcases hwa with hsrc | hdst
            · have hw1 : w = e.1 := (Prod.mk.inj hsrc).1
              have ha1 : a = fixCol (eI2 l) := (Prod.mk.inj hsrc).2
              dsimp only [F2]
              rw [ite_eq_left ⟨e, he, Or.inl hw1.symm⟩, mem_singleton]
              exact ha1
            · have hw2 : w = e.2 := (Prod.mk.inj hdst).1
              have ha2 : a = fixCol (eI2 l) := (Prod.mk.inj hdst).2.trans (hσ_fix e (eI2 l))
              dsimp only [F2]
              rw [ite_eq_left ⟨e, he, Or.inr hw2.symm⟩, mem_singleton]
              exact ha2
        · rintro (⟨l, _, ha1⟩ | ⟨l, _, ha2⟩)
          · rcases mem_image.mp ha1 with ⟨⟨w', b⟩, hwb, rfl⟩
            obtain ⟨hwb_in, rfl⟩ := mem_filter.mp hwb
            rcases mem_biUnion.mp hwb_in with ⟨eb, heb, hmem⟩
            simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
            refine ⟨(eb.1, pairCol (eI1 l) eb.2),
              Or.inl ⟨l, mem_univ l, mem_image.mpr ⟨eb, heb, rfl⟩⟩, ?_⟩
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Prod.ext rfl (hσ_pair eb.1 (eI1 l) eb.2).symm)
          · dsimp only [F2] at ha2
            split_ifs at ha2 with hex
            · simp only [mem_singleton] at ha2
              obtain ⟨e, he, hw1 | hw2⟩ := hex
              · exact ⟨(e, fixCol (eI2 l)),
                  Or.inr ⟨l, mem_univ l, mem_image.mpr ⟨e, he, rfl⟩⟩,
                  Or.inl (Prod.ext hw1.symm ha2)⟩
              · exact ⟨(e, fixCol (eI2 l)),
                  Or.inr ⟨l, mem_univ l, mem_image.mpr ⟨e, he, rfl⟩⟩,
                  Or.inr (Prod.ext hw2.symm (ha2.trans (hσ_fix e (eI2 l)).symm))⟩
            · exact (Finset.notMem_empty a ha2).elim
      have hdisjF : Disjoint ((univ : Finset (Fin r1)).biUnion F1) ((univ : Finset (Fin r2)).biUnion F2) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        rcases mem_biUnion.mp ha1 with ⟨l1, _, h1⟩
        rcases mem_image.mp h1 with ⟨x1, _, rfl⟩
        rcases mem_biUnion.mp ha2 with ⟨l2, _, h2⟩
        dsimp only [F2] at h2
        split_ifs at h2 with hex
        · simp only [mem_singleton] at h2
          exact hpair_ne_fix (eI1 l1) x1.2 (eI2 l2) h2
        · exact Finset.notMem_empty _ h2
      rw [hF_eq, Finset.card_union_of_disjoint hdisjF, Finset.card_biUnion, Finset.card_biUnion]
      · congr 1
        · refine Finset.sum_congr rfl fun l _ => Finset.card_image_of_injOn fun x hx y hy hEq =>
            Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
              (hpairCol_inj _ _ _ _ hEq).2
        · refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only [F2, fixPatFiber]
          split_ifs <;> simp
      · intro l1 _ l2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a h1 h2
        dsimp only [F2] at h1 h2
        split_ifs at h1 h2
        · simp only [mem_singleton] at h1 h2
          exact hne (eI2.injective (hfixCol_inj _ _ (h1.symm.trans h2)))
        all_goals exact Finset.notMem_empty _ (by assumption)
      · intro l1 _ l2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a h1 h2
        rcases mem_image.mp h1 with ⟨x1, _, rfl⟩
        rcases mem_image.mp h2 with ⟨x2, _, hEq⟩
        exact hne (eI1.injective (hpairCol_inj _ _ _ _ hEq).1).symm
    exact ⟨hsub, hcard, hfib⟩
  let ValidTuple (r1 r2 : ℕ) :=
    {t : (Fin r1 → PairPat G) × (Fin r2 → FixPat G) //
      ∀ w : Fin n, (∑ l : Fin r1, pairPatFiber twist (t.1 l) w) +
        (∑ l : Fin r2, fixPatFiber (t.2 l) w) ≤ k}
  let BigSig := Σ r1 : Fin B, Σ r2 : Fin B,
    {S : Finset (Fin P) // S.card = r1.val} ×
    {S : Finset (Fin F) // S.card = r2.val} ×
    ValidTuple r1.val r2.val
  let toM : BigSig → {M // M ∈ ValM} := fun ⟨r1, r2, I1, I2, ⟨⟨t1, t2⟩, hvalid⟩⟩ =>
    let ⟨hsub, _, hfib⟩ := hmkM_props I1 I2 t1 t2
    ⟨mkM I1 I2 t1 t2, mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, fun w => by rw [hfib w]; exact hvalid w⟩⟩
  have htoM_bij : Function.Bijective toM := by
    have hrecover : ∀ M ∈ ValM,
        let I1 := (univ : Finset (Fin P)).filter fun i => (pairBlock M i).Nonempty
        let I2 := (univ : Finset (Fin F)).filter fun j => (fixBlock M j).Nonempty
        I1.card < B ∧ I2.card < B ∧
        ∀ (r1 : Fin B) (r2 : Fin B) (hI1 : I1.card = r1.val) (hI2 : I2.card = r2.val),
          let t1 : Fin r1.val → PairPat G := fun l =>
            ⟨pairBlock M (I1.orderEmbOfFin hI1 l),
             Finset.filter_subset _ _, (mem_filter.mp (I1.orderEmbOfFin_mem hI1 l)).2⟩
          let t2 : Fin r2.val → FixPat G := fun l =>
            ⟨fixBlock M (I2.orderEmbOfFin hI2 l),
             Finset.filter_subset _ _, (mem_filter.mp (I2.orderEmbOfFin_mem hI2 l)).2⟩
          mkM ⟨I1, hI1⟩ ⟨I2, hI2⟩ t1 t2 = M := by
      intro M hM
      obtain ⟨hMpow, hMval⟩ := mem_filter.mp hM
      have hMsub := Finset.mem_powerset.mp hMpow
      have hMle := card_le_of_isValid σ hMsub hMval
      let I1 := (univ : Finset (Fin P)).filter fun i => (pairBlock M i).Nonempty
      let I2 := (univ : Finset (Fin F)).filter fun j => (fixBlock M j).Nonempty
      have hI1_le : I1.card ≤ M.card := by
        by_cases hI1ne : I1.Nonempty
        · obtain ⟨i0, hi0⟩ := hI1ne
          obtain ⟨eb0, heb0⟩ := (mem_filter.mp hi0).2
          let p0 : DirEdge n × Fin m := (eb0.1, pairCol i0 eb0.2)
          refine Finset.card_le_card_of_injOn (fun i =>
            if h : (pairBlock M i).Nonempty then
              ((Classical.choose h).1, pairCol i (Classical.choose h).2)
            else p0) ?_ ?_
          · intro i hi
            have hne := (mem_filter.mp hi).2
            simp only [dite_eq_left hne]
            exact (mem_filter.mp (Classical.choose_spec hne)).2
          · intro i1 hi1 i2 hi2 hEq
            have h1 := (mem_filter.mp hi1).2
            have h2 := (mem_filter.mp hi2).2
            simp only [dite_eq_left h1, dite_eq_left h2] at hEq
            exact (hpairCol_inj i1 i2 _ _ (Prod.mk.inj hEq).2).1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hI1ne]; exact Nat.zero_le _
      have hI2_le : I2.card ≤ M.card := by
        by_cases hI2ne : I2.Nonempty
        · obtain ⟨j0, hj0⟩ := hI2ne
          obtain ⟨e0, he0⟩ := (mem_filter.mp hj0).2
          let p0 : DirEdge n × Fin m := (e0, fixCol j0)
          refine Finset.card_le_card_of_injOn (fun j =>
            if h : (fixBlock M j).Nonempty then
              (Classical.choose h, fixCol j)
            else p0) ?_ ?_
          · intro j hj
            have hne := (mem_filter.mp hj).2
            simp only [dite_eq_left hne]
            exact (mem_filter.mp (Classical.choose_spec hne)).2
          · intro j1 hj1 j2 hj2 hEq
            have h1 := (mem_filter.mp hj1).2
            have h2 := (mem_filter.mp hj2).2
            simp only [dite_eq_left h1, dite_eq_left h2] at hEq
            exact hfixCol_inj j1 j2 (Prod.mk.inj hEq).2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hI2ne]; exact Nat.zero_le _
      refine ⟨Nat.lt_succ_of_le (hI1_le.trans hMle), Nat.lt_succ_of_le (hI2_le.trans hMle),
        fun r1 r2 hI1 hI2 => ?_⟩
      ext ⟨e, a⟩
      simp only [mkM, mem_union, mem_biUnion, mem_univ, true_and, mem_image]
      constructor
      · rintro (⟨l, eb, heb, hEq⟩ | ⟨l, e', he', hEq⟩)
        · exact hEq ▸ (mem_filter.mp heb).2
        · exact hEq ▸ (mem_filter.mp he').2
      · intro hMmem
        have heE : e ∈ dirEdges G := mem_covEdges_iff.mp (hMsub hMmem)
        by_cases ha : a.val < 2 * P
        · left
          let i : Fin P := ⟨a.val / 2, by omega⟩
          let b : Bool := decide (a.val % 2 = 1)
          have ha_eq : a = pairCol i b := by
            ext; dsimp [i, b, pairCol]; by_cases hodd : a.val % 2 = 1 <;> simp [hodd] <;> omega
          have heb : (e, b) ∈ pairBlock M i :=
            mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heE, mem_univ b⟩, ha_eq ▸ hMmem⟩
          have hiI1 : i ∈ I1 := mem_filter.mpr ⟨mem_univ i, ⟨(e, b), heb⟩⟩
          let l : Fin r1.val := (I1.orderIsoOfFin hI1).symm ⟨i, hiI1⟩
          have hl : I1.orderEmbOfFin hI1 l = i :=
            congrArg Subtype.val ((I1.orderIsoOfFin hI1).apply_symm_apply ⟨i, hiI1⟩)
          refine ⟨l, (e, b), by rw [hl]; exact heb, Prod.ext rfl ?_⟩
          rw [hl]; exact ha_eq.symm
        · right
          let j : Fin F := ⟨a.val - 2 * P, by omega⟩
          have ha_eq : a = fixCol j := by ext; dsimp [j, fixCol]; omega
          have hej : e ∈ fixBlock M j := mem_filter.mpr ⟨heE, ha_eq ▸ hMmem⟩
          have hjI2 : j ∈ I2 := mem_filter.mpr ⟨mem_univ j, ⟨e, hej⟩⟩
          let l : Fin r2.val := (I2.orderIsoOfFin hI2).symm ⟨j, hjI2⟩
          have hl : I2.orderEmbOfFin hI2 l = j :=
            congrArg Subtype.val ((I2.orderIsoOfFin hI2).apply_symm_apply ⟨j, hjI2⟩)
          refine ⟨l, e, by rw [hl]; exact hej, Prod.ext rfl ?_⟩
          rw [hl]; exact ha_eq.symm
    have hblocks : ∀ {r1 r2 : ℕ} (I1 : {S : Finset (Fin P) // S.card = r1})
        (I2 : {S : Finset (Fin F) // S.card = r2})
        (t1 : Fin r1 → PairPat G) (t2 : Fin r2 → FixPat G),
        ((univ : Finset (Fin P)).filter fun i => (pairBlock (mkM I1 I2 t1 t2) i).Nonempty) = I1.1 ∧
        ((univ : Finset (Fin F)).filter fun j => (fixBlock (mkM I1 I2 t1 t2) j).Nonempty) = I2.1 ∧
        (∀ l : Fin r1, pairBlock (mkM I1 I2 t1 t2) (I1.1.orderEmbOfFin I1.2 l) = (t1 l).1) ∧
        (∀ l : Fin r2, fixBlock (mkM I1 I2 t1 t2) (I2.1.orderEmbOfFin I2.2 l) = (t2 l).1) := by
      intro r1 r2 I1 I2 t1 t2
      have hpb : ∀ i : Fin P, pairBlock (mkM I1 I2 t1 t2) i =
          if hi : i ∈ I1.1 then (t1 ((I1.1.orderIsoOfFin I1.2).symm ⟨i, hi⟩)).1 else ∅ := by
        intro i
        ext ⟨e, b⟩
        simp only [pairBlock, mkM, mem_filter, Finset.mem_product, mem_union, mem_biUnion, mem_image]
        by_cases hi : i ∈ I1.1
        · simp only [dite_eq_left hi]
          let l0 := (I1.1.orderIsoOfFin I1.2).symm ⟨i, hi⟩
          have hl0 : I1.1.orderEmbOfFin I1.2 l0 = i :=
            congrArg Subtype.val ((I1.1.orderIsoOfFin I1.2).apply_symm_apply ⟨i, hi⟩)
          constructor
          · rintro ⟨_, (⟨l, _, eb, heb, hEq⟩ | ⟨l, _, e', _, hEq⟩)⟩
            · have h1 : eb.1 = e := (Prod.mk.inj hEq).1
              obtain ⟨hli, h2⟩ := hpairCol_inj _ _ _ _ (Prod.mk.inj hEq).2
              have hl_eq : l = l0 := (I1.1.orderEmbOfFin I1.2).injective (hli.trans hl0.symm)
              subst hl_eq
              have h12 : eb = (e, b) := Prod.ext h1 h2
              exact h12 ▸ heb
            · exfalso
              exact hpair_ne_fix i b (I2.1.orderEmbOfFin I2.2 l) (Prod.mk.inj hEq).2.symm
          · intro hmem
            refine ⟨⟨(Finset.mem_product.mp ((t1 l0).2.1 hmem)).1, mem_univ b⟩,
              Or.inl ⟨l0, mem_univ l0, (e, b), hmem, Prod.ext rfl (by rw [hl0])⟩⟩
        · simp only [dite_eq_right hi, Finset.notMem_empty, iff_false, not_and]
          rintro _ (⟨l, _, eb, _, hEq⟩ | ⟨l, _, _, _, hEq⟩)
          · obtain ⟨hli, _⟩ := hpairCol_inj _ _ _ _ (Prod.mk.inj hEq).2
            exact hi (hli ▸ I1.1.orderEmbOfFin_mem I1.2 l)
          · exact hpair_ne_fix i b (I2.1.orderEmbOfFin I2.2 l) (Prod.mk.inj hEq).2.symm
      have hfb : ∀ j : Fin F, fixBlock (mkM I1 I2 t1 t2) j =
          if hj : j ∈ I2.1 then (t2 ((I2.1.orderIsoOfFin I2.2).symm ⟨j, hj⟩)).1 else ∅ := by
        intro j
        ext e
        simp only [fixBlock, mkM, mem_filter, mem_union, mem_biUnion, mem_image]
        by_cases hj : j ∈ I2.1
        · simp only [dite_eq_left hj]
          let l0 := (I2.1.orderIsoOfFin I2.2).symm ⟨j, hj⟩
          have hl0 : I2.1.orderEmbOfFin I2.2 l0 = j :=
            congrArg Subtype.val ((I2.1.orderIsoOfFin I2.2).apply_symm_apply ⟨j, hj⟩)
          constructor
          · rintro ⟨_, (⟨l, _, eb, _, hEq⟩ | ⟨l, _, e', he', hEq⟩)⟩
            · exact (hpair_ne_fix _ eb.2 j (Prod.mk.inj hEq).2).elim
            · have h1 : e' = e := (Prod.mk.inj hEq).1
              have hlj : I2.1.orderEmbOfFin I2.2 l = j := hfixCol_inj _ _ (Prod.mk.inj hEq).2
              have hl_eq : l = l0 := (I2.1.orderEmbOfFin I2.2).injective (hlj.trans hl0.symm)
              subst hl_eq h1; exact he'
          · intro hmem
            refine ⟨(t2 l0).2.1 hmem, Or.inr ⟨l0, mem_univ l0, e, hmem, Prod.ext rfl (by rw [hl0])⟩⟩
        · simp only [dite_eq_right hj, Finset.notMem_empty, iff_false, not_and]
          rintro _ (⟨l, _, eb, _, hEq⟩ | ⟨l, _, _, _, hEq⟩)
          · exact hpair_ne_fix _ eb.2 j (Prod.mk.inj hEq).2
          · have hlj : I2.1.orderEmbOfFin I2.2 l = j := hfixCol_inj _ _ (Prod.mk.inj hEq).2
            exact hj (hlj ▸ I2.1.orderEmbOfFin_mem I2.2 l)
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i; simp only [mem_filter, mem_univ, true_and, hpb]
        by_cases hi : i ∈ I1.1
        · simp [hi, (t1 _).2.2]
        · simp [hi]
      · ext j; simp only [mem_filter, mem_univ, true_and, hfb]
        by_cases hj : j ∈ I2.1
        · simp [hj, (t2 _).2.2]
        · simp [hj]
      · intro l
        rw [hpb, dite_eq_left (I1.1.orderEmbOfFin_mem I1.2 l)]
        have hsym : (I1.1.orderIsoOfFin I1.2).symm ⟨I1.1.orderEmbOfFin I1.2 l, I1.1.orderEmbOfFin_mem I1.2 l⟩ = l :=
          (I1.1.orderIsoOfFin I1.2).symm_apply_apply l
        rw [hsym]
      · intro l
        rw [hfb, dite_eq_left (I2.1.orderEmbOfFin_mem I2.2 l)]
        have hsym : (I2.1.orderIsoOfFin I2.2).symm ⟨I2.1.orderEmbOfFin I2.2 l, I2.1.orderEmbOfFin_mem I2.2 l⟩ = l :=
          (I2.1.orderIsoOfFin I2.2).symm_apply_apply l
        rw [hsym]
    constructor
    · rintro ⟨r1, r2, I1, I2, ⟨⟨t1, t2⟩, _⟩⟩ ⟨r1', r2', I1', I2', ⟨⟨t1', t2'⟩, _⟩⟩ hEq
      have hM_eq : mkM I1 I2 t1 t2 = mkM I1' I2' t1' t2' := congrArg Subtype.val hEq
      obtain ⟨hI1a, hI2a, ht1a, ht2a⟩ := hblocks I1 I2 t1 t2
      obtain ⟨hI1b, hI2b, ht1b, ht2b⟩ := hblocks I1' I2' t1' t2'
      have hI1_eq : I1.1 = I1'.1 := by rw [← hI1a, hM_eq, hI1b]
      have hI2_eq : I2.1 = I2'.1 := by rw [← hI2a, hM_eq, hI2b]
      have hr1_eq : r1 = r1' := Fin.ext (by rw [← I1.2, hI1_eq, I1'.2])
      have hr2_eq : r2 = r2' := Fin.ext (by rw [← I2.2, hI2_eq, I2'.2])
      subst hr1_eq hr2_eq
      have hI1_sub : I1 = I1' := Subtype.ext hI1_eq
      have hI2_sub : I2 = I2' := Subtype.ext hI2_eq
      subst hI1_sub hI2_sub
      congr 1; congr 1
      refine Prod.ext rfl (Prod.ext rfl (Subtype.ext (Prod.ext ?_ ?_)))
      · funext l; apply Subtype.ext; rw [← ht1a l, hM_eq, ht1b l]
      · funext l; apply Subtype.ext; rw [← ht2a l, hM_eq, ht2b l]
    · rintro ⟨M, hM⟩
      obtain ⟨hr1_lt, hr2_lt, hmk⟩ := hrecover M hM
      let I1 := (univ : Finset (Fin P)).filter fun i => (pairBlock M i).Nonempty
      let I2 := (univ : Finset (Fin F)).filter fun j => (fixBlock M j).Nonempty
      let r1 : Fin B := ⟨I1.card, hr1_lt⟩
      let r2 : Fin B := ⟨I2.card, hr2_lt⟩
      let t1 : Fin r1.val → PairPat G := fun l =>
        ⟨pairBlock M (I1.orderEmbOfFin rfl l),
         Finset.filter_subset _ _, (mem_filter.mp (I1.orderEmbOfFin_mem rfl l)).2⟩
      let t2 : Fin r2.val → FixPat G := fun l =>
        ⟨fixBlock M (I2.orderEmbOfFin rfl l),
         Finset.filter_subset _ _, (mem_filter.mp (I2.orderEmbOfFin_mem rfl l)).2⟩
      have hM_eq : mkM ⟨I1, rfl⟩ ⟨I2, rfl⟩ t1 t2 = M := hmk r1 r2 rfl rfl
      have hval : ∀ w : Fin n, (∑ l : Fin r1.val, pairPatFiber twist (t1 l) w) +
          (∑ l : Fin r2.val, fixPatFiber (t2 l) w) ≤ k := by
        intro w
        rw [← (hmkM_props ⟨I1, rfl⟩ ⟨I2, rfl⟩ t1 t2).2.2 w, hM_eq]
        exact (mem_filter.mp hM).2 w
      exact ⟨⟨r1, r2, ⟨I1, rfl⟩, ⟨I2, rfl⟩, ⟨⟨t1, t2⟩, hval⟩⟩, Subtype.ext hM_eq⟩
  let eBig : BigSig ≃ {M // M ∈ ValM} := Equiv.ofBijective toM htoM_bij
  let _ : ∀ r1 r2, Fintype (ValidTuple r1 r2) := fun r1 r2 => inferInstanceAs (Fintype {t : _ // _})
  let _ : Fintype BigSig := inferInstanceAs (Fintype (Σ _ : Fin B, Σ _ : Fin B, _))
  rw [← Finset.sum_coe_sort ValM,
      ← Fintype.sum_equiv eBig _ _ (fun x => rfl)]
  -- Expand the sigma sum over `BigSig`.
  simp only [BigSig, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r2 _ => ?_
  -- Each `(I1, I2)` has the exact same inner sum over `ValidTuple r1 r2`!
  have hinner : ∀ (I1 : {S : Finset (Fin P) // S.card = r1.val})
      (I2 : {S : Finset (Fin F) // S.card = r2.val}),
      ∑ t : ValidTuple r1.val r2.val,
        (-1 : ℝ) ^ (eBig ⟨r1, r2, I1, I2, t⟩).1.card *
          (weightΦ G σ k (eBig ⟨r1, r2, I1, I2, t⟩).1 : ℝ) =
      ∑ t1 : Fin r1.val → PairPat G, ∑ t2 : Fin r2.val → FixPat G,
        let s : Fin n → ℕ := fun w =>
          (∑ i : Fin r1.val, pairPatFiber twist (t1 i) w) + (∑ j : Fin r2.val, fixPatFiber (t2 j) w)
        let eCnt : ℕ := (∑ i : Fin r1.val, (t1 i).1.card) + (∑ j : Fin r2.val, (t2 j).1.card)
        if ∀ w : Fin n, s w ≤ k then
          (-1 : ℝ) ^ eCnt * ∏ w : Fin n, ((m - s w).choose (k - s w) : ℝ)
        else 0 := by
    intro I1 I2
    let gTerm : (Fin r1.val → PairPat G) × (Fin r2.val → FixPat G) → ℝ := fun p =>
      let s : Fin n → ℕ := fun w =>
        (∑ i : Fin r1.val, pairPatFiber twist (p.1 i) w) + (∑ j : Fin r2.val, fixPatFiber (p.2 j) w)
      let eCnt : ℕ := (∑ i : Fin r1.val, (p.1 i).1.card) + (∑ j : Fin r2.val, (p.2 j).1.card)
      if ∀ w : Fin n, s w ≤ k then
        (-1 : ℝ) ^ eCnt * ∏ w : Fin n, ((m - s w).choose (k - s w) : ℝ)
      else 0
    change _ = ∑ t1, ∑ t2, gTerm (t1, t2)
    rw [← Fintype.sum_prod_type]
    dsimp only [gTerm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_nbij (fun t : ValidTuple r1.val r2.val => t.1)
      (fun t _ => mem_filter.mpr ⟨mem_univ _, t.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (mem_filter.mp hx).2⟩, mem_univ _, rfl⟩)
      fun ⟨⟨t1, t2⟩, hval⟩ _ => ?_
    have hpr := hmkM_props I1 I2 t1 t2
    change (-1 : ℝ) ^ (mkM I1 I2 t1 t2).card * (weightΦ G σ k (mkM I1 I2 t1 t2) : ℝ) = _
    rw [hpr.2.1]
    congr 1
    unfold weightΦ
    push_cast
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hpr.2.2 w]
    simp only [cnt, ite_eq_left (hval w)]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard1 : Fintype.card {S : Finset (Fin P) // S.card = r1.val} = P.choose r1.val := card_kset P r1.val
  have hcard2 : Fintype.card {S : Finset (Fin F) // S.card = r2.val} = F.choose r2.val := card_kset F r2.val
  rw [hcard1, hcard2]
  ring

/-! ### Step 2: Essential Chordless 4-Cycles, Gauge Cancellation, and Flat Step-2 Difference -/

/-- Canonical oriented edge `(min x y, max x y)` on `Fin n`. -/
def mkDir {n : ℕ} (x y : Fin n) : DirEdge n :=
  if x < y then (x, y) else (y, x)

lemma mkDir_symm {n : ℕ} (x y : Fin n) : mkDir x y = mkDir y x := by
  unfold mkDir
  rcases lt_trichotomy x y with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

lemma mkDir_mem_dirEdges {n : ℕ} {G : FinGraph (Fin n)} {x y : Fin n} (h : G.Adj x y) :
    mkDir x y ∈ dirEdges G := by
  unfold mkDir
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · simp [hlt, mem_dirEdges_iff, h]
  · exact absurd h (G.loopless x)
  · simp [not_lt.mpr hgt.le, mem_dirEdges_iff, hgt, G.symm h]

/-- `F₀ ⊆ dirEdges G` is gauge-trivial for `twist` if `twist` is a coboundary on `F₀`. -/
def IsGaugeTrivial {n : ℕ} (twist : Fin n → Fin n → Bool) (F₀ : Finset (DirEdge n)) : Prop :=
  ∃ g : Fin n → Bool, ∀ e ∈ F₀, xor (g e.1) (g e.2) = twist e.1 e.2

/-- Subgraph of `G` formed by a subset of oriented edges `F₀ ⊆ dirEdges G`. -/
def edgeSubgraph {n : ℕ} (F₀ : Finset (DirEdge n)) : FinGraph (Fin n) where
  Adj u v := u ≠ v ∧ mkDir u v ∈ F₀
  symm _ _ h := ⟨h.1.symm, mkDir_symm _ _ ▸ h.2⟩
  loopless _ h := h.1 rfl

/-- If `F₀ ⊆ dirEdges G` is NOT gauge-trivial for `twist`, then `F₀` contains a simple cycle
of length `L ≥ 3` whose twist XOR is `true`. -/
lemma exists_twisted_cycle_of_not_gaugeTrivial {n : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool) (htw_symm : ∀ u v, twist u v = twist v u)
    {F₀ : Finset (DirEdge n)} (hF₀ : F₀ ⊆ dirEdges G) (hng : ¬ IsGaugeTrivial twist F₀) :
    ∃ (L : ℕ) (hL : 3 ≤ L) (v : Fin L → Fin n), Function.Injective v ∧
      (∀ i : Fin L, mkDir (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈ F₀) ∧
      ((List.finRange L).foldl
        (fun acc i => xor acc (twist (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)))
        false) = true := by
  -- Pick a maximal acyclic subset `T ⊆ F₀`.
  let Acycs := F₀.powerset.filter fun T => IsAcyclic (edgeSubgraph T)
  have hAcycs_ne : Acycs.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨Finset.empty_mem_powerset F₀, ?_⟩⟩
    intro L hL v _ hadj
    have h0 := hadj ⟨0, by omega⟩
    exact Finset.notMem_empty _ h0.2
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image Acycs Finset.card hAcycs_ne
  obtain ⟨hTpow, hTacyc⟩ := mem_filter.mp hTmem
  have hTsub : T ⊆ F₀ := Finset.mem_powerset.mp hTpow
  -- Gauge-trivialize `twist` on the acyclic graph `edgeSubgraph T` using `m = 2`.
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let σT : Cover (edgeSubgraph T) 2 := {
    perm := fun u v => if twist u v then sw else 1
    symm_inv := fun u v _ => by
      rw [htw_symm v u]
      cases twist u v <;> simp [sw, Equiv.symm_swap]; rfl
  }
  obtain ⟨gPerm, hgPerm⟩ := acyclic_cover_gauge_canonical (edgeSubgraph T) hTacyc σT
  let g : Fin n → Bool := fun v => decide (gPerm v 0 = 1)
  have hg_T : ∀ e ∈ T, xor (g e.1) (g e.2) = twist e.1 e.2 := by
    intro e heT
    have heE : e ∈ dirEdges G := hF₀ (hTsub heT)
    have hlt : e.1 < e.2 := (mem_dirEdges_iff.mp heE).1
    have hadj : (edgeSubgraph T).Adj e.1 e.2 := ⟨ne_of_lt hlt, by simp [mkDir, hlt, heT]⟩
    have h1 := Equiv.congr_fun (hgPerm hadj) 0
    have h2 : σT.perm e.1 e.2 (gPerm e.1 0) = gPerm e.2 0 := by
      have h3 := congrArg (gPerm e.2) h1
      simpa [gaugeTransform, Equiv.Perm.mul_apply] using h3
    dsimp only [σT] at h2
    dsimp only [g]
    generalize h_e1 : gPerm e.1 0 = a1 at h2 ⊢
    generalize h_e2 : gPerm e.2 0 = a2 at h2 ⊢
    fin_cases a1 <;> fin_cases a2 <;> cases htw : twist e.1 e.2 <;>
      simp [htw, sw] at h2 ⊢
  -- Since `F₀` is not gauge-trivial, some `e0 ∈ F₀` violates `xor (g e0.1) (g e0.2) = twist e0.1 e0.2`.
  have hex_e0 : ∃ e0 ∈ F₀, xor (g e0.1) (g e0.2) ≠ twist e0.1 e0.2 := by
    by_contra hall
    push Not at hall
    exact hng ⟨g, hall⟩
  obtain ⟨e0, he0F, he0bad⟩ := hex_e0
  have he0NotT : e0 ∉ T := fun he0T => he0bad (hg_T e0 he0T)
  -- By maximality of `T`, `insert e0 T` is NOT acyclic!
  have hnotAcyc : ¬ IsAcyclic (edgeSubgraph (insert e0 T)) := by
    intro hA'
    have hmem' : insert e0 T ∈ Acycs :=
      mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he0F hTsub), hA'⟩
    have hle := hTmax (insert e0 T) hmem'
    rw [Finset.card_insert_of_notMem he0NotT] at hle
    omega
  unfold IsAcyclic at hnotAcyc
  push Not at hnotAcyc
  obtain ⟨L, hL, v, hv_inj, hv_adj⟩ := hnotAcyc
  refine ⟨L, hL, v, hv_inj, fun i => ?_, ?_⟩
  · have hm := (hv_adj i).2
    rcases mem_insert.mp hm with h1 | h2
    · exact h1 ▸ he0F
    · exact hTsub h2
  · -- Exactly one index `i0 : Fin L` traverses `e0` (since `edgeSubgraph T` is acyclic and `v` is injective).
    let nxt (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hdir_inj : ∀ i j : Fin L, mkDir (v i) (v (nxt i)) = mkDir (v j) (v (nxt j)) → i = j := by
      intro i j hEq
      have hne_i : v i ≠ v (nxt i) := (hv_adj i).1
      have hne_j : v j ≠ v (nxt j) := (hv_adj j).1
      have hpair : ({v i, v (nxt i)} : Finset (Fin n)) = {v j, v (nxt j)} := by
        have h1 : ∀ a b : Fin n, ({(mkDir a b).1, (mkDir a b).2} : Finset (Fin n)) = {a, b} := by
          intro a b; unfold mkDir; split_ifs <;> simp [Finset.pair_comm]
        rw [← h1 (v i) (v (nxt i)), hEq, h1 (v j) (v (nxt j))]
      have hvi_in : v i ∈ ({v j, v (nxt j)} : Finset (Fin n)) := by rw [← hpair]; simp
      have hvn_in : v (nxt i) ∈ ({v j, v (nxt j)} : Finset (Fin n)) := by rw [← hpair]; simp
      simp only [mem_insert, mem_singleton] at hvi_in hvn_in
      rcases hvi_in with h1 | h2
      · exact hv_inj h1
      · rcases hvn_in with h3 | h4
        · -- `i = nxt j` and `nxt i = j`, impossible since `L ≥ 3`!
          have hi_eq : i = nxt j := hv_inj h2
          have hj_eq : nxt i = j := hv_inj h3
          have h1v : i.val = (j.val + 1) % L := congrArg Fin.val hi_eq
          have h2v : (i.val + 1) % L = j.val := congrArg Fin.val hj_eq
          exfalso
          have : (j.val + 2) % L = j.val := by
            have := congrArg (fun x => (x + 1) % L) h1v
            simp only [Nat.mod_add_mod, add_assoc] at this
            exact this.symm.trans h2v
          have hjlt := j.isLt
          by_cases hwrap : j.val + 2 < L
          · rw [Nat.mod_eq_of_lt hwrap] at this; omega
          · have : (j.val + 2) % L = j.val + 2 - L := by
              have hsub : j.val + 2 = (j.val + 2 - L) + L := by omega
              conv_lhs => rw [hsub, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            omega
        · exact absurd (hv_inj (h2.trans h4.symm)) (fun h => hne_i (congrArg v h))
    -- `e0` MUST occur on the cycle (else the entire cycle lies in `T`, contradicting `hTacyc`).
    have hex_i0 : ∃ i0 : Fin L, mkDir (v i0) (v (nxt i0)) = e0 := by
      by_contra hno
      push Not at hno
      apply hTacyc L hL v hv_inj
      intro i
      refine ⟨(hv_adj i).1, ?_⟩
      rcases mem_insert.mp (hv_adj i).2 with heq | hmem
      · exact absurd heq (hno i)
      · exact hmem
    obtain ⟨i0, hi0⟩ := hex_i0
    -- Compute the fold of `twist` via telescoping `xor (g (v i)) (g (v (nxt i)))`!
    have hterm : ∀ i : Fin L,
        twist (v i) (v (nxt i)) =
          xor (xor (g (v i)) (g (v (nxt i)))) (decide (i = i0)) := by
      intro i
      have htw_dir : twist (v i) (v (nxt i)) = twist (mkDir (v i) (v (nxt i))).1 (mkDir (v i) (v (nxt i))).2 := by
        unfold mkDir; split_ifs
        · rfl
        · exact htw_symm _ _
      have hg_dir : xor (g (v i)) (g (v (nxt i))) =
          xor (g (mkDir (v i) (v (nxt i))).1) (g (mkDir (v i) (v (nxt i))).2) := by
        unfold mkDir; split_ifs
        · rfl
        · exact Bool.xor_comm _ _
      rw [htw_dir, hg_dir]
      by_cases hii0 : i = i0
      · subst hii0
        rw [hi0, decide_eq_true rfl]
        cases h1 : xor (g e0.1) (g e0.2) <;> cases h2 : twist e0.1 e0.2 <;> simp_all
      · rw [decide_eq_false hii0, Bool.xor_false]
        have hne_e0 : mkDir (v i) (v (nxt i)) ≠ e0 := fun h => hii0 (hdir_inj i i0 (h.trans hi0.symm))
        have hmemT : mkDir (v i) (v (nxt i)) ∈ T := by
          rcases mem_insert.mp (hv_adj i).2 with h1 | h2
          · exact absurd h1 hne_e0
          · exact h2
        exact (hg_T _ hmemT).symm
    -- Helper: fold of `xor acc (f i)` is associative/commutative; split `xor (g (v i)) (g (v (nxt i)))` and `decide (i = i0)`.
    have hfold_xor : ∀ (xs : List (Fin L)) (f1 f2 : Fin L → Bool) (a1 a2 : Bool),
        xs.foldl (fun acc i => xor acc (xor (f1 i) (f2 i))) (xor a1 a2) =
        xor (xs.foldl (fun acc i => xor acc (f1 i)) a1)
            (xs.foldl (fun acc i => xor acc (f2 i)) a2) := by
      intro xs f1 f2
      induction xs with
      | nil => intro a1 a2; rfl
      | cons x xs ih =>
        intro a1 a2
        simp only [List.foldl_cons]
        have hrearr : xor (xor a1 a2) (xor (f1 x) (f2 x)) = xor (xor a1 (f1 x)) (xor a2 (f2 x)) := by
          cases a1 <;> cases a2 <;> cases f1 x <;> cases f2 x <;> decide
        rw [hrearr, ih]
    have hstep1 : (List.finRange L).foldl
        (fun acc i => xor acc (twist (v i) (v (nxt i)))) false =
        xor ((List.finRange L).foldl (fun acc i => xor acc (xor (g (v i)) (g (v (nxt i))))) false)
            ((List.finRange L).foldl (fun acc i => xor acc (decide (i = i0))) false) := by
      have hcongr : (List.finRange L).foldl (fun acc i => xor acc (twist (v i) (v (nxt i)))) false =
          (List.finRange L).foldl
            (fun acc i => xor acc (xor (xor (g (v i)) (g (v (nxt i)))) (decide (i = i0))))
            (xor false false) := by
        simp only [Bool.xor_false]
        congr 1; funext acc i; rw [hterm i]
      rw [hcongr, hfold_xor]
    -- Telescoping XOR of `xor (g (v i)) (g (v (nxt i)))` around `Fin L` equals `false`.
    have htele : (List.finRange L).foldl
        (fun acc i => xor acc (xor (g (v i)) (g (v (nxt i))))) false = false := by
      -- Prove by induction on `r ≤ L`: prefix of length `r` gives `xor (g (v 0)) (g (v (r % L)))`.
      have hpref : ∀ r : ℕ, r ≤ L →
          ((List.finRange L).take r).foldl
            (fun acc i => xor acc (xor (g (v i)) (g (v (nxt i))))) false =
            xor (g (v ⟨0, by omega⟩)) (g (v ⟨r % L, Nat.mod_lt _ (by omega)⟩)) := by
        intro r hr
        induction r with
        | zero => simp
        | succ r ih =>
          have hrlt : r < L := by omega
          have htake : (List.finRange L).take (r + 1) =
              (List.finRange L).take r ++ [⟨r, hrlt⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp [hrlt])]
            simp
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
          have hmod_r : r % L = r := Nat.mod_eq_of_lt hrlt
          have hfin : (⟨r % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨r, hrlt⟩ := Fin.ext hmod_r
          rw [hfin]
          change xor (xor (g (v ⟨0, by omega⟩)) (g (v ⟨r, hrlt⟩)))
              (xor (g (v ⟨r, hrlt⟩)) (g (v ⟨(r + 1) % L, Nat.mod_lt _ (by omega)⟩))) = _
          cases g (v ⟨0, by omega⟩) <;> cases g (v ⟨r, hrlt⟩) <;>
            cases g (v ⟨(r + 1) % L, Nat.mod_lt _ (by omega)⟩) <;> decide
      have hfull := hpref L le_rfl
      rw [List.take_of_length_le (by simp)] at hfull
      rw [hfull]
      have hmod0 : (⟨L % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext (Nat.mod_self L)
      rw [hmod0, Bool.xor_self]
    -- Indicator XOR of `decide (i = i0)` over `List.finRange L` equals `true`.
    have hind : (List.finRange L).foldl (fun acc i => xor acc (decide (i = i0))) false = true := by
      have hgen : ∀ (xs : List (Fin L)) (a : Bool), xs.Nodup →
          xs.foldl (fun acc i => xor acc (decide (i = i0))) a = xor a (decide (i0 ∈ xs)) := by
        intro xs
        induction xs with
        | nil => intro a _; simp
        | cons x xs ih =>
          intro a hnd
          obtain ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.foldl_cons, ih _ hnd', List.mem_cons]
          by_cases hxi : x = i0
          · subst hxi
            simp [hxnot]
          · have hix : i0 ≠ x := fun h => hxi h.symm
            simp [hxi, hix]
      rw [hgen (List.finRange L) false (List.nodup_finRange L)]
      simp [List.mem_finRange]
    rw [hstep1, htele, hind]
    rfl

/-- Any triangle `{a, b, c}` in `G` (in any vertex order) has twist XOR `false`. -/
lemma tri_twist_xor_false {n : ℕ} (G : FinGraph (Fin n)) (twist : Fin n → Fin n → Bool)
    (htw_symm : ∀ u v, twist u v = twist v u)
    (htw_tri : ∀ t ∈ dirTriangles G,
      xor (twist t.1 t.2.1) (xor (twist t.2.1 t.2.2) (twist t.1 t.2.2)) = false)
    {a b c : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    xor (twist a b) (xor (twist b c) (twist c a)) = false := by
  have haux : ∀ x y z : Fin n, x < y → y < z → G.Adj x y → G.Adj y z → G.Adj x z →
      xor (twist x y) (xor (twist y z) (twist x z)) = false := fun x y z hxy hyz h1 h2 h3 =>
    htw_tri (x, y, z) (mem_filter.mpr ⟨mem_univ _, hxy, hyz, h1, h2, h3⟩)
  have hperm : ∀ x y z : Bool, xor x (xor y z) = false →
      xor x (xor z y) = false ∧ xor y (xor x z) = false ∧ xor y (xor z x) = false ∧
      xor z (xor x y) = false ∧ xor z (xor y x) = false := by decide
  rw [htw_symm c a]
  rcases lt_or_gt_of_ne (G.ne_of_adj hab) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (G.ne_of_adj hbc) with h2 | h2 <;>
    rcases lt_or_gt_of_ne (G.ne_of_adj hac) with h3 | h3
  · exact haux a b c h1 h2 hab hbc hac
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · have h := haux a c b h3 h2 hac (G.symm hbc) hab
    rw [htw_symm c b] at h
    exact (hperm _ _ _ h).2.2.2.2
  · have h := haux c a b h3 h1 (G.symm hac) hab (G.symm hbc)
    rw [htw_symm c a, htw_symm c b] at h
    exact (hperm _ _ _ h).2.2.1
  · have h := haux b a c h1 h3 (G.symm hab) hac hbc
    rw [htw_symm b a] at h
    exact (hperm _ _ _ h).1
  · have h := haux b c a h2 h3 hbc (G.symm hac) (G.symm hab)
    rw [htw_symm c a, htw_symm b a] at h
    exact (hperm _ _ _ h).2.2.2.1
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)
  · have h := haux c b a h2 h1 (G.symm hbc) (G.symm hab) (G.symm hac)
    rw [htw_symm c b, htw_symm b a, htw_symm c a] at h
    exact (hperm _ _ _ h).2.1

/-- Every edge-set `F₀ ⊆ dirEdges G` of size $\le 3$ is gauge-trivial whenever all triangles are untwisted. -/
lemma isGaugeTrivial_of_card_le_three {n : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool) (htw_symm : ∀ u v, twist u v = twist v u)
    (htw_tri : ∀ t ∈ dirTriangles G,
      xor (twist t.1 t.2.1) (xor (twist t.2.1 t.2.2) (twist t.1 t.2.2)) = false)
    {F₀ : Finset (DirEdge n)} (hF₀ : F₀ ⊆ dirEdges G) (hcard : F₀.card ≤ 3) :
    IsGaugeTrivial twist F₀ := by
  by_contra hng
  obtain ⟨L, hL, v, hv_inj, hv_mem, hv_tw⟩ :=
    exists_twisted_cycle_of_not_gaugeTrivial G twist htw_symm hF₀ hng
  -- Each index `i : Fin L` produces a distinct edge `mkDir (v i) (v (i+1)) ∈ F₀`, so `L ≤ F₀.card ≤ 3`, hence `L = 3`.
  let nxt (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hinj_e : Function.Injective (fun i : Fin L => mkDir (v i) (v (nxt i))) := by
    intro i j hEq
    dsimp only at hEq
    have hpair : ({v i, v (nxt i)} : Finset (Fin n)) = {v j, v (nxt j)} := by
      have h1 : ∀ a b : Fin n, ({(mkDir a b).1, (mkDir a b).2} : Finset (Fin n)) = {a, b} := by
        intro a b; unfold mkDir; split_ifs <;> simp [Finset.pair_comm]
      rw [← h1 (v i) (v (nxt i)), hEq, h1 (v j) (v (nxt j))]
    have hvi_in : v i ∈ ({v j, v (nxt j)} : Finset (Fin n)) := by rw [← hpair]; simp
    have hvn_in : v (nxt i) ∈ ({v j, v (nxt j)} : Finset (Fin n)) := by rw [← hpair]; simp
    simp only [mem_insert, mem_singleton] at hvi_in hvn_in
    rcases hvi_in with h1 | h2
    · exact hv_inj h1
    · rcases hvn_in with h3 | h4
      · exfalso
        have hi_eq : i = nxt j := hv_inj h2
        have hj_eq : nxt i = j := hv_inj h3
        have h1v : i.val = (j.val + 1) % L := congrArg Fin.val hi_eq
        have h2v : (i.val + 1) % L = j.val := congrArg Fin.val hj_eq
        have hwrap_eq : (j.val + 2) % L = j.val := by
          have := congrArg (fun x => (x + 1) % L) h1v
          simp only [Nat.mod_add_mod, add_assoc] at this
          exact this.symm.trans h2v
        have hjlt := j.isLt
        by_cases hwrap : j.val + 2 < L
        · rw [Nat.mod_eq_of_lt hwrap] at hwrap_eq; omega
        · have : (j.val + 2) % L = j.val + 2 - L := by
            have hsub : j.val + 2 = (j.val + 2 - L) + L := by omega
            conv_lhs => rw [hsub, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          omega
      · exfalso
        have hni : i = nxt i := hv_inj (h2.trans h4.symm)
        have hv1 : i.val = (i.val + 1) % L := congrArg Fin.val hni
        have hilt := i.isLt
        by_cases h1 : i.val + 1 < L
        · rw [Nat.mod_eq_of_lt h1] at hv1; omega
        · have : (i.val + 1) % L = 0 := by rw [show i.val + 1 = L by omega, Nat.mod_self]
          omega
  have hL_le : L ≤ F₀.card := by
    have h1 : (univ.image fun i : Fin L => mkDir (v i) (v (nxt i))).card ≤ F₀.card :=
      Finset.card_le_card (fun e he => by rcases mem_image.mp he with ⟨i, _, rfl⟩; exact hv_mem i)
    rwa [Finset.card_image_of_injective _ hinj_e, card_univ, Fintype.card_fin] at h1
  have hL3 : L = 3 := by omega
  subst hL3
  -- The 3 distinct vertices `v 0, v 1, v 2` form a triangle in `G`, contradicting `htw_tri`!
  have hadj01 : G.Adj (v 0) (v 1) := by
    have h := (mem_dirEdges_iff.mp (hF₀ (hv_mem 0))).2
    unfold mkDir at h; split_ifs at h
    · exact h
    · exact G.symm h
  have hadj12 : G.Adj (v 1) (v 2) := by
    have h := (mem_dirEdges_iff.mp (hF₀ (hv_mem 1))).2
    unfold mkDir at h; split_ifs at h
    · exact h
    · exact G.symm h
  have hadj20 : G.Adj (v 2) (v 0) := by
    have h := (mem_dirEdges_iff.mp (hF₀ (hv_mem 2))).2
    unfold mkDir at h; split_ifs at h
    · exact h
    · exact G.symm h
  have hfold3 : (List.finRange 3).foldl
      (fun acc i => xor acc (twist (v i) (v ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩))) false =
      xor (twist (v 0) (v 1)) (xor (twist (v 1) (v 2)) (twist (v 2) (v 0))) := by
    have hfr : List.finRange 3 = [0, 1, 2] := by decide
    rw [hfr]
    simp only [List.foldl_cons, List.foldl_nil]
    change xor (xor (xor false (twist (v 0) (v 1))) (twist (v 1) (v 2))) (twist (v 2) (v 0)) = _
    cases twist (v 0) (v 1) <;> cases twist (v 1) (v 2) <;> cases twist (v 2) (v 0) <;> decide
  rw [hfold3, tri_twist_xor_false G twist htw_symm htw_tri hadj01 hadj12 (G.symm hadj20)] at hv_tw
  exact Bool.false_ne_true hv_tw

/-- Predicate for an essential chordless 4-cycle edge-set `F₀ ⊆ dirEdges G`. -/
def IsEssentialChordlessC4 {n : ℕ} (G : FinGraph (Fin n)) (twist : Fin n → Fin n → Bool)
    (F₀ : Finset (DirEdge n)) : Prop :=
  ∃ (v : Fin 4 → Fin n), Function.Injective v ∧
    F₀ = {mkDir (v 0) (v 1), mkDir (v 1) (v 2), mkDir (v 2) (v 3), mkDir (v 3) (v 0)} ∧
    (∀ i : Fin 4, G.Adj (v i) (v ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)) ∧
    ¬ G.Adj (v 0) (v 2) ∧ ¬ G.Adj (v 1) (v 3) ∧
    xor (twist (v 0) (v 1))
      (xor (twist (v 1) (v 2)) (xor (twist (v 2) (v 3)) (twist (v 3) (v 0)))) = true

/-- Finset of all essential chordless 4-cycle edge-sets of `G`. -/
noncomputable def essentialChordlessC4 {n : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool) : Finset (Finset (DirEdge n)) :=
  (dirEdges G).powerset.filter (IsEssentialChordlessC4 G twist)

/-- Any cover-edge subgraph `M₁ ⊆ covEdges G m` of rank 3 whose projected edge-set is NOT
gauge-trivial for `twist` MUST project to an essential chordless 4-cycle and have 4 cover-vertices
and 4 cover-edges. -/
lemma rank3_nonTrivial_eq_essentialC4 {n m : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool) (htw_symm : ∀ u v, twist u v = twist v u)
    (htw_tri : ∀ t ∈ dirTriangles G,
      xor (twist t.1 t.2.1) (xor (twist t.2.1 t.2.2) (twist t.1 t.2.2)) = false)
    (σ : Cover G m) (M₁ : Finset (DirEdge n × Fin m))
    (hM₁_cov : M₁ ⊆ covEdges G m) (hr3 : coverRank σ M₁ = 3)
    (hng : ¬ IsGaugeTrivial twist (M₁.image Prod.fst)) :
    M₁.image Prod.fst ∈ essentialChordlessC4 G twist ∧ (covVerts σ M₁).card = 4 ∧ M₁.card = 4 := by
  let F₀ := M₁.image Prod.fst
  have hF₀_sub : F₀ ⊆ dirEdges G := fun e he => by
    rcases mem_image.mp he with ⟨p, hp, rfl⟩; exact mem_covEdges_iff.mp (hM₁_cov hp)
  obtain ⟨L, hL3, v, hv_inj, hv_mem, hv_tw⟩ :=
    exists_twisted_cycle_of_not_gaugeTrivial G twist htw_symm hF₀_sub hng
  -- `L ≥ 4` because any 3-edge subset of `dirEdges G` is gauge-trivial.
  have hL4 : 4 ≤ L := by
    by_contra hlt4
    have hL3' : L = 3 := by omega
    subst hL3'
    have hFtri : ({mkDir (v 0) (v 1), mkDir (v 1) (v 2), mkDir (v 2) (v 0)} : Finset (DirEdge n)) ⊆ F₀ := by
      intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hv_mem 0
      · exact hv_mem 1
      · exact hv_mem 2
    have hgt : IsGaugeTrivial twist {mkDir (v 0) (v 1), mkDir (v 1) (v 2), mkDir (v 2) (v 0)} :=
      isGaugeTrivial_of_card_le_three G twist htw_symm htw_tri (hFtri.trans hF₀_sub)
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
    obtain ⟨g, hg⟩ := hgt
    have hg_edge : ∀ a b : Fin n, mkDir a b ∈ ({mkDir (v 0) (v 1), mkDir (v 1) (v 2), mkDir (v 2) (v 0)} : Finset _) →
        twist a b = xor (g a) (g b) := by
      intro a b hm
      have h := hg (mkDir a b) hm
      unfold mkDir at h; split_ifs at h
      · exact h.symm
      · rw [htw_symm a b, Bool.xor_comm]; exact h.symm
    have h01 := hg_edge (v 0) (v 1) (by simp)
    have h12 := hg_edge (v 1) (v 2) (by simp)
    have h20 := hg_edge (v 2) (v 0) (by simp)
    have hfr : List.finRange 3 = [0, 1, 2] := by decide
    rw [hfr] at hv_tw
    simp only [List.foldl_cons, List.foldl_nil] at hv_tw
    change xor (xor (xor false (twist (v 0) (v 1))) (twist (v 1) (v 2))) (twist (v 2) (v 0)) = true at hv_tw
    rw [h01, h12, h20] at hv_tw
    have hbot3 : ∀ a b c : Bool,
        xor (xor (xor false (xor a b)) (xor b c)) (xor c a) = true → False := by decide
    exact hbot3 _ _ _ hv_tw
  let nxt (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hinj_e : Function.Injective (fun i : Fin L => mkDir (v i) (v (nxt i))) := by
    intro i j hEq
    dsimp only at hEq
    have hpair : ({v i, v (nxt i)} : Finset (Fin n)) = {v j, v (nxt j)} := by
      have h1 : ∀ a b : Fin n, ({(mkDir a b).1, (mkDir a b).2} : Finset (Fin n)) = {a, b} := by
        intro a b; unfold mkDir; split_ifs <;> simp [Finset.pair_comm]
      rw [← h1 (v i) (v (nxt i)), hEq, h1 (v j) (v (nxt j))]
    have hvi_in : v i ∈ ({v j, v (nxt j)} : Finset (Fin n)) := by rw [← hpair]; simp
    have hvn_in : v (nxt i) ∈ ({v j, v (nxt j)} : Finset (Fin n)) := by rw [← hpair]; simp
    simp only [mem_insert, mem_singleton] at hvi_in hvn_in
    rcases hvi_in with h1 | h2
    · exact hv_inj h1
    · rcases hvn_in with h3 | h4
      · exfalso
        have hi_eq : i = nxt j := hv_inj h2
        have hj_eq : nxt i = j := hv_inj h3
        have h1v : i.val = (j.val + 1) % L := congrArg Fin.val hi_eq
        have h2v : (i.val + 1) % L = j.val := congrArg Fin.val hj_eq
        have hwrap_eq : (j.val + 2) % L = j.val := by
          have := congrArg (fun x => (x + 1) % L) h1v
          simp only [Nat.mod_add_mod, add_assoc] at this
          exact this.symm.trans h2v
        have hjlt := j.isLt
        by_cases hwrap : j.val + 2 < L
        · rw [Nat.mod_eq_of_lt hwrap] at hwrap_eq; omega
        · have : (j.val + 2) % L = j.val + 2 - L := by
            have hsub : j.val + 2 = (j.val + 2 - L) + L := by omega
            conv_lhs => rw [hsub, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          omega
      · exfalso
        have hni : i = nxt i := hv_inj (h2.trans h4.symm)
        have hv1 : i.val = (i.val + 1) % L := congrArg Fin.val hni
        have hilt := i.isLt
        by_cases h1 : i.val + 1 < L
        · rw [Nat.mod_eq_of_lt h1] at hv1; omega
        · have : (i.val + 1) % L = 0 := by rw [show i.val + 1 = L by omega, Nat.mod_self]
          omega
  let Cedges : Finset (DirEdge n) := univ.image (fun i : Fin L => mkDir (v i) (v (nxt i)))
  have hCedges_sub : Cedges ⊆ F₀ := fun e he => by
    rcases mem_image.mp he with ⟨i, _, rfl⟩; exact hv_mem i
  have hCedges_card : Cedges.card = L := by
    rw [Finset.card_image_of_injective _ hinj_e, card_univ, Fintype.card_fin]
  have hF₀_geL : L ≤ F₀.card := hCedges_card ▸ Finset.card_le_card hCedges_sub
  have hM₁_geF₀ : F₀.card ≤ M₁.card := Finset.card_image_le
  have hV_geL : L ≤ ((covVerts σ M₁).image Prod.fst).card := by
    have hsubV : univ.image v ⊆ (covVerts σ M₁).image Prod.fst := by
      intro w hw
      rcases mem_image.mp hw with ⟨i, _, rfl⟩
      have heF : mkDir (v i) (v (nxt i)) ∈ F₀ := hv_mem i
      rcases mem_image.mp heF with ⟨p, hpM₁, hpEq⟩
      have hsrc_fst : p.1.1 ∈ (covVerts σ M₁).image Prod.fst :=
        mem_image.mpr ⟨covSrc p, mem_biUnion.mpr ⟨p, hpM₁, by simp⟩, rfl⟩
      have hdst_fst : p.1.2 ∈ (covVerts σ M₁).image Prod.fst :=
        mem_image.mpr ⟨covDst σ p, mem_biUnion.mpr ⟨p, hpM₁, by simp⟩, rfl⟩
      unfold mkDir at hpEq
      split_ifs at hpEq
      · have : p.1.1 = v i := congrArg Prod.fst hpEq; exact this ▸ hsrc_fst
      · have : p.1.2 = v i := congrArg Prod.snd hpEq; exact this ▸ hdst_fst
    have hcardV : (univ.image v).card = L := by
      rw [Finset.card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin]
    exact hcardV ▸ Finset.card_le_card hsubV
  have hsum_r := coverRank_eq_sum σ hM₁_cov
  have hle_ch := card_le_sum_choose_two σ hM₁_cov
  have hcc_pos : 1 ≤ compCount σ M₁ := compCount_pos_of_nonempty σ (Finset.card_pos.mp (by omega))
  have hcc_le3 : compCount σ M₁ ≤ 3 := by
    have h1 : compCount σ M₁ ≤ ∑ C ∈ covComps σ M₁, (C.card - 1) := by
      calc compCount σ M₁ = ∑ _C ∈ covComps σ M₁, 1 := by simp [compCount]
        _ ≤ ∑ C ∈ covComps σ M₁, (C.card - 1) := Finset.sum_le_sum fun C hC =>
            by have := two_le_card_of_mem_covComps σ hM₁_cov hC; omega
    omega
  have hcc1 : compCount σ M₁ = 1 := by
    by_contra hne1
    have hC_ge2 : ∀ C ∈ covComps σ M₁, 2 ≤ C.card := fun C hC => two_le_card_of_mem_covComps σ hM₁_cov hC
    by_cases hcc3 : compCount σ M₁ = 3
    · have hall2 : ∀ C ∈ covComps σ M₁, C.card = 2 := by
        intro C hC
        have h2 := hC_ge2 C hC
        by_contra hne2
        have hge3 : 3 ≤ C.card := by omega
        have hsum_ge : 4 ≤ ∑ D ∈ covComps σ M₁, (D.card - 1) := by
          rw [← Finset.add_sum_erase _ _ hC]
          have hrest : (covComps σ M₁).card - 1 ≤ ∑ D ∈ (covComps σ M₁).erase C, (D.card - 1) := by
            calc (covComps σ M₁).card - 1
                = ((covComps σ M₁).erase C).card := (Finset.card_erase_of_mem hC).symm
              _ = ∑ _D ∈ (covComps σ M₁).erase C, 1 := by simp
              _ ≤ ∑ D ∈ (covComps σ M₁).erase C, (D.card - 1) := Finset.sum_le_sum fun D hD =>
                  by have := hC_ge2 D (mem_of_mem_erase hD); omega
          unfold compCount at hcc3
          omega
        omega
      have hch3 : ∑ C ∈ covComps σ M₁, C.card.choose 2 = 3 := by
        have : ∑ C ∈ covComps σ M₁, C.card.choose 2 = ∑ _C ∈ covComps σ M₁, 1 :=
          Finset.sum_congr rfl fun C hC => by rw [hall2 C hC]; decide
        rw [this, Finset.sum_const, smul_eq_mul, mul_one]; exact hcc3
      omega
    · have hcc2 : compCount σ M₁ = 2 := by omega
      obtain ⟨C₁, C₂, hCne, hCeq⟩ := Finset.card_eq_two.mp hcc2
      have hC1_mem : C₁ ∈ covComps σ M₁ := by rw [hCeq]; simp
      have hC2_mem : C₂ ∈ covComps σ M₁ := by rw [hCeq]; simp
      have hsum2 : (C₁.card - 1) + (C₂.card - 1) = 3 := by
        rw [hCeq, Finset.sum_pair hCne] at hsum_r; omega
      have h21 := hC_ge2 C₁ hC1_mem
      have h22 := hC_ge2 C₂ hC2_mem
      have hch4 : C₁.card.choose 2 + C₂.card.choose 2 = 4 := by
        have : (C₁.card = 3 ∧ C₂.card = 2) ∨ (C₁.card = 2 ∧ C₂.card = 3) := by omega
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
      rw [hCeq, Finset.sum_pair hCne] at hle_ch
      have hM4 : M₁.card = 4 := by omega
      have hF4 : F₀.card = 4 := by omega
      have hL4' : L = 4 := by omega
      have hCedges_eq : Cedges = F₀ := Finset.eq_of_subset_of_card_le hCedges_sub (by omega)
      obtain ⟨D3, D2, hD3_mem, hD2_mem, hD3_card, hD2_card, hDne⟩ :
          ∃ D3 D2, D3 ∈ covComps σ M₁ ∧ D2 ∈ covComps σ M₁ ∧ D3.card = 3 ∧ D2.card = 2 ∧ D3 ≠ D2 := by
        have : (C₁.card = 3 ∧ C₂.card = 2) ∨ (C₁.card = 2 ∧ C₂.card = 3) := by omega
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨C₁, C₂, hC1_mem, hC2_mem, h1, h2, hCne⟩
        · exact ⟨C₂, C₁, hC2_mem, hC1_mem, h2, h1, hCne.symm⟩
      have hD3_edges : (compEdges σ M₁ D3).card = 3 := by
        have hle3 := card_compEdges_le_choose_two σ hM₁_cov hD3_mem
        have hle2 := card_compEdges_le_choose_two σ hM₁_cov hD2_mem
        have hsumE := sum_card_compEdges σ M₁
        have hCeq' : covComps σ M₁ = {D3, D2} := by
          ext X; rw [hCeq]; simp only [mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · rw [hCeq] at hD3_mem hD2_mem
              simp only [mem_insert, mem_singleton] at hD3_mem hD2_mem
              rcases hD3_mem with rfl | rfl <;> rcases hD2_mem with rfl | rfl <;> tauto
            · rw [hCeq] at hD3_mem hD2_mem
              simp only [mem_insert, mem_singleton] at hD3_mem hD2_mem
              rcases hD3_mem with rfl | rfl <;> rcases hD2_mem with rfl | rfl <;> tauto
          · rintro (rfl | rfl) <;> [simpa [hCeq] using hD3_mem; simpa [hCeq] using hD2_mem]
        rw [hCeq', Finset.sum_pair hDne] at hsumE
        rw [hD3_card] at hle3; rw [hD2_card] at hle2
        have : (3 : ℕ).choose 2 = 3 := by decide
        have : (2 : ℕ).choose 2 = 1 := by decide
        omega
      let E3 := compEdges σ M₁ D3
      have hE3_sub : E3 ⊆ M₁ := Finset.filter_subset _ M₁
      have hF3_card : (E3.image Prod.fst).card = 3 := by
        have hinj_fst_M : Set.InjOn Prod.fst (M₁ : Set (DirEdge n × Fin m)) :=
          Finset.injOn_of_card_image_eq (by rw [hF4, hM4])
        rw [Finset.card_image_of_injOn (hinj_fst_M.mono (by exact_mod_cast hE3_sub)), hD3_edges]
      have hV3_le : ((E3.image Prod.fst).biUnion fun e => ({e.1, e.2} : Finset (Fin n))).card ≤ 3 := by
        have hsub : ((E3.image Prod.fst).biUnion fun e => ({e.1, e.2} : Finset (Fin n))) ⊆
            D3.image Prod.fst := by
          intro w hw
          rcases mem_biUnion.mp hw with ⟨e, he, hwe⟩
          rcases mem_image.mp he with ⟨p, hpE3, rfl⟩
          obtain ⟨hpM₁, hsrcD3⟩ := mem_filter.mp hpE3
          have hdstD3 : covDst σ p ∈ D3 := by
            rcases mem_image.mp hD3_mem with ⟨x0, _, rfl⟩
            exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, hpM₁, by simp⟩,
              covReach_trans σ M₁ (mem_filter.mp hsrcD3).2
                (Relation.ReflTransGen.single ⟨p, hpM₁, Or.inl ⟨rfl, rfl⟩⟩)⟩
          simp only [mem_insert, mem_singleton] at hwe
          rcases hwe with rfl | rfl
          · exact mem_image.mpr ⟨covSrc p, hsrcD3, rfl⟩
          · exact mem_image.mpr ⟨covDst σ p, hdstD3, rfl⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hD3_card.le)
      have h3_in_C4 : ∀ S ⊆ Cedges, S.card = 3 →
          (S.biUnion fun e => ({e.1, e.2} : Finset (Fin n))).card = 4 := by
        intro S hSC hS3
        have hsub_all : univ.image v ⊆ S.biUnion fun e => ({e.1, e.2} : Finset (Fin n)) := by
          intro w hw
          rcases mem_image.mp hw with ⟨i, _, rfl⟩
          let prev_i : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
          have hnxt_prev : nxt prev_i = i := by
            ext; simp [nxt, prev_i]; have hilt := i.isLt
            have h1 : (i.val + L - 1 + 1) % L = i.val := by
              rw [show i.val + L - 1 + 1 = i.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
            simpa [Nat.mod_add_mod] using h1
          have hne_ip : i ≠ prev_i := by
            intro h; have hv1 := congrArg Fin.val h; simp [prev_i] at hv1
            have hilt := i.isLt
            by_cases h0 : i.val = 0
            · rw [h0] at hv1; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hv1; omega
            · have hmod : (i.val + L - 1) % L = i.val - 1 := by
                rw [show i.val + L - 1 = (i.val - 1) + L by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              omega
          let e_a := mkDir (v i) (v (nxt i))
          let e_b := mkDir (v prev_i) (v i)
          have he_b_eq : e_b = mkDir (v prev_i) (v (nxt prev_i)) := by rw [hnxt_prev]
          have hea_ne_eb : e_a ≠ e_b := by
            rw [he_b_eq]; exact fun h => hne_ip (hinj_e h)
          have hmem_or : e_a ∈ S ∨ e_b ∈ S := by
            by_contra hneither
            push Not at hneither
            have hsub_diff : ({e_a, e_b} : Finset (DirEdge n)) ⊆ Cedges \ S := by
              intro e he; simp only [mem_insert, mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ i), hneither.1⟩
              · exact Finset.mem_sdiff.mpr ⟨he_b_eq ▸ mem_image_of_mem _ (mem_univ prev_i), hneither.2⟩
            have hcard_diff : (Cedges \ S).card = 1 := by
              rw [Finset.card_sdiff_of_subset hSC, hCedges_card, hL4', hS3]
            have h2le := Finset.card_le_card hsub_diff
            rw [Finset.card_pair hea_ne_eb, hcard_diff] at h2le
            omega
          rcases hmem_or with ha | hb
          · refine mem_biUnion.mpr ⟨e_a, ha, ?_⟩
            dsimp [e_a, mkDir]; split_ifs <;> simp
          · refine mem_biUnion.mpr ⟨e_b, hb, ?_⟩
            dsimp [e_b, mkDir]; split_ifs <;> simp
        have hcard_all : (univ.image v).card = 4 := by
          rw [Finset.card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin, hL4']
        have hle4 : (S.biUnion fun e => ({e.1, e.2} : Finset (Fin n))).card ≤ 4 := by
          have hsub4 : (S.biUnion fun e => ({e.1, e.2} : Finset (Fin n))) ⊆ univ.image v := by
            intro w hw
            rcases mem_biUnion.mp hw with ⟨e, heS, hwe⟩
            rcases mem_image.mp (hSC heS) with ⟨i, _, rfl⟩
            unfold mkDir at hwe; split_ifs at hwe <;>
              (simp only [mem_insert, mem_singleton] at hwe; rcases hwe with rfl | rfl <;> exact mem_image_of_mem v (mem_univ _))
          exact hcard_all ▸ Finset.card_le_card hsub4
        have hge4 : 4 ≤ (S.biUnion fun e => ({e.1, e.2} : Finset (Fin n))).card :=
          hcard_all ▸ Finset.card_le_card hsub_all
        omega
      have h4eq := h3_in_C4 (E3.image Prod.fst) (hCedges_eq.symm ▸ Finset.image_subset_image hE3_sub) hF3_card
      omega
  have hV4 : (covVerts σ M₁).card = 4 := by
    have := coverRank_add_compCount σ hM₁_cov; omega
  have hVfst_le4 : ((covVerts σ M₁).image Prod.fst).card ≤ 4 :=
    Finset.card_image_le.trans hV4.le
  have hL4_eq : L = 4 := by omega
  subst hL4_eq
  have hVfst_eq : (covVerts σ M₁).image Prod.fst = univ.image v := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases mem_image.mp hw with ⟨i, _, rfl⟩
      rcases mem_image.mp (hv_mem i) with ⟨p, hpM₁, hpEq⟩
      have h1 : p.1.1 ∈ (covVerts σ M₁).image Prod.fst :=
        mem_image.mpr ⟨covSrc p, mem_biUnion.mpr ⟨p, hpM₁, by simp⟩, rfl⟩
      have h2 : p.1.2 ∈ (covVerts σ M₁).image Prod.fst :=
        mem_image.mpr ⟨covDst σ p, mem_biUnion.mpr ⟨p, hpM₁, by simp⟩, rfl⟩
      unfold mkDir at hpEq; split_ifs at hpEq
      · have hfst : p.1.1 = v i := congrArg Prod.fst hpEq; exact hfst ▸ h1
      · have hsnd : p.1.2 = v i := congrArg Prod.snd hpEq; exact hsnd ▸ h2
    · rw [Finset.card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin]
      exact hVfst_le4
  have hV_inj : Set.InjOn Prod.fst (covVerts σ M₁ : Set (Fin n × Fin m)) :=
    Finset.injOn_of_card_image_eq (by rw [hVfst_eq, Finset.card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin, hV4])
  have hadj_cyc : ∀ i : Fin 4, G.Adj (v i) (v ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have h := (mem_dirEdges_iff.mp (hF₀_sub (hv_mem i))).2
    unfold mkDir at h; split_ifs at h
    · exact h
    · exact G.symm h
  have ha01 : G.Adj (v 0) (v 1) := hadj_cyc 0
  have ha12 : G.Adj (v 1) (v 2) := hadj_cyc 1
  have ha23 : G.Adj (v 2) (v 3) := hadj_cyc 2
  have ha30 : G.Adj (v 3) (v 0) := hadj_cyc 3
  have hfold4 : (List.finRange 4).foldl
      (fun acc i => xor acc (twist (v i) (v ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩))) false =
      xor (twist (v 0) (v 1))
        (xor (twist (v 1) (v 2)) (xor (twist (v 2) (v 3)) (twist (v 3) (v 0)))) := by
    have hfr : List.finRange 4 = [0, 1, 2, 3] := by decide
    rw [hfr]
    simp only [List.foldl_cons, List.foldl_nil]
    change xor (xor (xor (xor false (twist (v 0) (v 1))) (twist (v 1) (v 2))) (twist (v 2) (v 3))) (twist (v 3) (v 0)) = _
    cases twist (v 0) (v 1) <;> cases twist (v 1) (v 2) <;>
      cases twist (v 2) (v 3) <;> cases twist (v 3) (v 0) <;> decide
  rw [hfold4] at hv_tw
  have hno02 : ¬ G.Adj (v 0) (v 2) := by
    intro h02
    have ht1 := tri_twist_xor_false G twist htw_symm htw_tri ha01 ha12 h02
    have ht2 := tri_twist_xor_false G twist htw_symm htw_tri h02 ha23 (G.symm ha30)
    rw [htw_symm (v 2) (v 0)] at ht1
    have hcomb : ∀ a b c d e : Bool, xor a (xor b e) = false → xor e (xor c d) = false →
        xor a (xor b (xor c d)) = true → False := by decide
    exact hcomb _ _ _ _ _ ht1 ht2 hv_tw
  have hno13 : ¬ G.Adj (v 1) (v 3) := by
    intro h13
    have ht1 := tri_twist_xor_false G twist htw_symm htw_tri ha12 ha23 h13
    have ht2 := tri_twist_xor_false G twist htw_symm htw_tri h13 ha30 (G.symm ha01)
    rw [htw_symm (v 3) (v 1)] at ht1
    have hcomb : ∀ a b c d e : Bool, xor b (xor c e) = false → xor e (xor d a) = false →
        xor a (xor b (xor c d)) = true → False := by decide
    exact hcomb _ _ _ _ _ ht1 ht2 hv_tw
  have hF₀_eq : F₀ = {mkDir (v 0) (v 1), mkDir (v 1) (v 2), mkDir (v 2) (v 3), mkDir (v 3) (v 0)} := by
    ext e
    constructor
    · intro heF
      rcases mem_image.mp heF with ⟨p, hpM₁, rfl⟩
      have h1 : p.1.1 ∈ univ.image v := hVfst_eq ▸ mem_image.mpr ⟨covSrc p, mem_biUnion.mpr ⟨p, hpM₁, by simp⟩, rfl⟩
      have h2 : p.1.2 ∈ univ.image v := hVfst_eq ▸ mem_image.mpr ⟨covDst σ p, mem_biUnion.mpr ⟨p, hpM₁, by simp⟩, rfl⟩
      rcases mem_image.mp h1 with ⟨i, _, hi⟩
      rcases mem_image.mp h2 with ⟨j, _, hj⟩
      have hlt : p.1.1 < p.1.2 := (mem_dirEdges_iff.mp (hF₀_sub heF)).1
      have hadj : G.Adj p.1.1 p.1.2 := (mem_dirEdges_iff.mp (hF₀_sub heF)).2
      have hp_mk : p.1 = mkDir (v i) (v j) := by
        rw [hi, hj]; unfold mkDir; rw [ite_eq_left hlt]
      rw [hp_mk]
      rw [← hi, ← hj] at hadj
      simp only [mem_insert, mem_singleton]
      fin_cases i <;> fin_cases j
      all_goals
        first
        | exact absurd hadj (G.loopless _)
        | exact absurd hadj hno02
        | exact absurd (G.symm hadj) hno02
        | exact absurd hadj hno13
        | exact absurd (G.symm hadj) hno13
        | exact Or.inl rfl
        | exact Or.inl (mkDir_symm _ _)
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inl (mkDir_symm _ _))
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inl (mkDir_symm _ _)))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact Or.inr (Or.inr (Or.inr (mkDir_symm _ _)))
    · intro he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hv_mem 0
      · exact hv_mem 1
      · exact hv_mem 2
      · exact hv_mem 3
  have hM₁_card4 : M₁.card = 4 := by
    have hinj_M₁ : Set.InjOn Prod.fst (M₁ : Set (DirEdge n × Fin m)) := by
      intro p₁ hp₁ p₂ hp₂ hfst
      have h1 : covSrc p₁ ∈ covVerts σ M₁ := mem_biUnion.mpr ⟨p₁, hp₁, by simp⟩
      have h2 : covSrc p₂ ∈ covVerts σ M₁ := mem_biUnion.mpr ⟨p₂, hp₂, by simp⟩
      have hsrc_fst : (covSrc p₁).1 = (covSrc p₂).1 := congrArg (fun e : DirEdge n => e.1) hfst
      have hsrc_eq : covSrc p₁ = covSrc p₂ := hV_inj h1 h2 hsrc_fst
      have hcol_eq : p₁.2 = p₂.2 := congrArg (fun x : Fin n × Fin m => x.2) hsrc_eq
      exact Prod.ext hfst hcol_eq
    rw [← Finset.card_image_of_injOn hinj_M₁]
    have hC4_eq : Cedges = F₀ := by
      ext e; rw [hF₀_eq]
      simp only [Cedges, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [nxt]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    change F₀.card = 4
    rw [← hC4_eq]; exact hCedges_card
  exact ⟨mem_filter.mpr ⟨Finset.mem_powerset.mpr hF₀_sub, v, hv_inj, hF₀_eq, hadj_cyc, hno02, hno13, hv_tw⟩,
    hV4, hM₁_card4⟩

/-- Gauge Cancellation Lemma on a 2-color active set `Active = {a0, a1}`:
if `σA` acts as identity on `Active`, `σB` acts as `swap a0 a1` on twisted edges, and `σA, σB` agree on `univ \ Active`,
then for every gauge-trivial `F₀ ⊆ dirEdges G`, every `M₂ ⊆ dirEdges G ×ˢ (univ \ Active)`, and every rank `r`,
the weighted sums over `M₁ ⊆ dirEdges G ×ˢ Active` projecting to `F₀` with rank `r` are equal. -/
lemma flat_step2_gauge_cancel {n m k : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool) (σA σB : Cover G m) (a0 a1 : Fin m)
    (hσA_act : ∀ e : DirEdge n, ∀ a ∈ ({a0, a1} : Finset (Fin m)), σA.perm e.1 e.2 a = a)
    (hσB_act : ∀ e : DirEdge n, ∀ a ∈ ({a0, a1} : Finset (Fin m)),
      σB.perm e.1 e.2 a = if twist e.1 e.2 then Equiv.swap a0 a1 a else a)
    (hAgree_rest : ∀ e : DirEdge n, ∀ a ∈ univ \ ({a0, a1} : Finset (Fin m)),
      σA.perm e.1 e.2 a = σB.perm e.1 e.2 a)
    (hInvA : ColorInvariant σA {a0, a1}) (hInvB : ColorInvariant σB {a0, a1})
    (F₀ : Finset (DirEdge n)) (_hF₀ : F₀ ⊆ dirEdges G) (hgt : IsGaugeTrivial twist F₀)
    (M₂ : Finset (DirEdge n × Fin m)) (hM₂ : M₂ ⊆ dirEdges G ×ˢ (univ \ ({a0, a1} : Finset (Fin m))))
    (r : ℕ) :
    ∑ M₁ ∈ (dirEdges G ×ˢ ({a0, a1} : Finset (Fin m))).powerset.filter
        (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σA M₁ = r),
        (-1 : ℝ) ^ (M₁ ∪ M₂).card * (weightΦ G σA k (M₁ ∪ M₂) : ℝ) =
    ∑ M₁ ∈ (dirEdges G ×ˢ ({a0, a1} : Finset (Fin m))).powerset.filter
        (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σB M₁ = r),
        (-1 : ℝ) ^ (M₁ ∪ M₂).card * (weightΦ G σB k (M₁ ∪ M₂) : ℝ) := by
  let Active : Finset (Fin m) := {a0, a1}
  let swapAct : Equiv.Perm (Fin m) := Equiv.swap a0 a1
  obtain ⟨g, hg⟩ := hgt
  let act (b : Bool) (a : Fin m) : Fin m := if b then swapAct a else a
  have hact_invol : ∀ b a, act b (act b a) = a := by
    intro b a; cases b <;> simp [act, swapAct]
  have hact_mem : ∀ b a, a ∈ Active → act b a ∈ Active := by
    intro b a ha
    cases b
    · exact ha
    · simp only [act, ↓reduceIte, Active, mem_insert, mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · exact Or.inr (Equiv.swap_apply_left _ _)
      · exact Or.inl (Equiv.swap_apply_right _ _)
  let φe (p : DirEdge n × Fin m) : DirEdge n × Fin m := (p.1, act (g p.1.1) p.2)
  let φv (x : Fin n × Fin m) : Fin n × Fin m := (x.1, act (g x.1) x.2)
  have hφe_invol : ∀ p, φe (φe p) = p := fun p => Prod.ext rfl (hact_invol _ _)
  have hφv_invol : ∀ x, φv (φv x) = x := fun x => Prod.ext rfl (hact_invol _ _)
  have hφe_inj : Function.Injective φe := Function.LeftInverse.injective hφe_invol
  have hφv_inj : Function.Injective φv := Function.LeftInverse.injective hφv_invol
  have htrans : ∀ M₁ ⊆ dirEdges G ×ˢ Active, M₁.image Prod.fst = F₀ →
      (M₁.image φe ⊆ dirEdges G ×ˢ Active) ∧
      (M₁.image φe).image Prod.fst = F₀ ∧
      (M₁.image φe).card = M₁.card ∧
      covVerts σB (M₁.image φe) = (covVerts σA M₁).image φv ∧
      (∀ w : Fin n, (fiberColors σB (M₁.image φe) w).card = (fiberColors σA M₁ w).card) ∧
      coverRank σB (M₁.image φe) = coverRank σA M₁ := by
    intro M₁ hM₁ hproj
    have hsub' : M₁.image φe ⊆ dirEdges G ×ˢ Active := by
      intro q hq
      rcases mem_image.mp hq with ⟨p, hp, rfl⟩
      obtain ⟨hpE, hpA⟩ := Finset.mem_product.mp (hM₁ hp)
      exact Finset.mem_product.mpr ⟨hpE, hact_mem _ _ hpA⟩
    have hproj' : (M₁.image φe).image Prod.fst = F₀ := by
      rw [Finset.image_image]; exact hproj
    have hcard' : (M₁.image φe).card = M₁.card := Finset.card_image_of_injective M₁ hφe_inj
    have hdst_eq : ∀ p ∈ M₁, covDst σB (φe p) = φv (covDst σA p) := by
      intro p hpM₁
      have hpA : p.2 ∈ Active := (Finset.mem_product.mp (hM₁ hpM₁)).2
      have hpF₀ : p.1 ∈ F₀ := hproj ▸ mem_image_of_mem Prod.fst hpM₁
      have hge : xor (g p.1.1) (g p.1.2) = twist p.1.1 p.1.2 := hg p.1 hpF₀
      simp only [covDst, φe, φv]
      congr 1
      rw [hσA_act p.1 p.2 hpA, hσB_act p.1 (act (g p.1.1) p.2) (hact_mem _ _ hpA)]
      cases h1 : g p.1.1 <;> cases h2 : g p.1.2 <;>
        simp only [h1, h2] at hge <;>
        simp [← hge, act, swapAct]
    have hsrc_eq : ∀ p, covSrc (φe p) = φv (covSrc p) := fun _ => rfl
    have hV_eq : covVerts σB (M₁.image φe) = (covVerts σA M₁).image φv := by
      ext y
      simp only [covVerts, mem_biUnion, mem_image, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩
        rcases hy with rfl | rfl
        · exact ⟨covSrc p, ⟨p, hp, Or.inl rfl⟩, (hsrc_eq p).symm⟩
        · exact ⟨covDst σA p, ⟨p, hp, Or.inr rfl⟩, (hdst_eq p hp).symm⟩
      · rintro ⟨x, ⟨p, hp, hx⟩, rfl⟩
        refine ⟨φe p, ⟨p, hp, rfl⟩, ?_⟩
        rcases hx with rfl | rfl
        · exact Or.inl (hsrc_eq p).symm
        · exact Or.inr (hdst_eq p hp).symm
    have hfib_eq : ∀ w : Fin n, (fiberColors σB (M₁.image φe) w).card = (fiberColors σA M₁ w).card := by
      intro w
      have hfeq : fiberColors σB (M₁.image φe) w = (fiberColors σA M₁ w).image (act (g w)) := by
        ext c
        simp only [mem_fiberColors_iff, hV_eq, mem_image]
        constructor
        · rintro ⟨⟨w', a'⟩, hmem, hEq⟩
          have hw : w' = w := (Prod.mk.inj hEq).1
          subst hw
          exact ⟨a', hmem, (Prod.mk.inj hEq).2⟩
        · rintro ⟨a', hmem, rfl⟩
          exact ⟨(w, a'), hmem, rfl⟩
      rw [hfeq, Finset.card_image_of_injective _ (Function.LeftInverse.injective (hact_invol (g w)))]
    have hadj_iff : ∀ x y, covAdj σA M₁ x y ↔ covAdj σB (M₁.image φe) (φv x) (φv y) := by
      intro x y
      constructor
      · rintro ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨φe p, mem_image_of_mem _ hp, Or.inl ⟨hsrc_eq p, hdst_eq p hp⟩⟩
        · exact ⟨φe p, mem_image_of_mem _ hp, Or.inr ⟨hsrc_eq p, hdst_eq p hp⟩⟩
      · rintro ⟨_, hq, hdir⟩
        rcases mem_image.mp hq with ⟨p, hp, rfl⟩
        rw [hsrc_eq p, hdst_eq p hp] at hdir
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨p, hp, Or.inl ⟨hφv_inj h1, hφv_inj h2⟩⟩
        · exact ⟨p, hp, Or.inr ⟨hφv_inj h1, hφv_inj h2⟩⟩
    have hreach_iff : ∀ x y, covReach σA M₁ x y ↔ covReach σB (M₁.image φe) (φv x) (φv y) := by
      intro x y
      constructor
      · intro hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hab ih => exact Relation.ReflTransGen.tail ih ((hadj_iff _ _).mp hab)
      · intro hr
        have hgen : ∀ u v, covReach σB (M₁.image φe) u v →
            covReach σA M₁ (φv u) (φv v) := by
          intro u v hrv
          induction hrv with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a b _ hab ih =>
            refine Relation.ReflTransGen.tail ih ((hadj_iff (φv a) (φv b)).mpr ?_)
            simpa [hφv_invol] using hab
        simpa [hφv_invol] using hgen (φv x) (φv y) hr
    have hcomp_eq : compCount σB (M₁.image φe) = compCount σA M₁ := by
      unfold compCount
      have himg : covComps σB (M₁.image φe) = (covComps σA M₁).image (Finset.image φv) := by
        ext D
        simp only [covComps, hV_eq, Finset.image_image, mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x, hx, ?_⟩
          ext z
          simp only [Function.comp_apply, covCompOf, mem_image, mem_filter, hV_eq]
          constructor
          · rintro ⟨y, ⟨hyV, hry⟩, rfl⟩
            exact ⟨⟨y, hyV, rfl⟩, (hreach_iff x y).mp hry⟩
          · rintro ⟨⟨y, hyV, rfl⟩, hry⟩
            exact ⟨y, ⟨hyV, (hreach_iff x y).mpr hry⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x, hx, ?_⟩
          ext z
          simp only [Function.comp_apply, covCompOf, mem_image, mem_filter, hV_eq]
          constructor
          · rintro ⟨⟨y, hyV, rfl⟩, hry⟩
            exact ⟨y, ⟨hyV, (hreach_iff x y).mpr hry⟩, rfl⟩
          · rintro ⟨y, ⟨hyV, hry⟩, rfl⟩
            exact ⟨⟨y, hyV, rfl⟩, (hreach_iff x y).mp hry⟩
      rw [himg, Finset.card_image_of_injective _ (Finset.image_injective hφv_inj)]
    have hrank_eq : coverRank σB (M₁.image φe) = coverRank σA M₁ := by
      unfold coverRank
      rw [hV_eq, Finset.card_image_of_injective _ hφv_inj, hcomp_eq]
    exact ⟨hsub', hproj', hcard', hV_eq, hfib_eq, hrank_eq⟩
  refine Finset.sum_nbij (fun M₁ => M₁.image φe) ?_ ?_ ?_ ?_
  · intro M₁ hM₁
    obtain ⟨hpow, hproj, hr⟩ := mem_filter.mp hM₁
    obtain ⟨hsub', hproj', _, _, _, hr'⟩ := htrans M₁ (Finset.mem_powerset.mp hpow) hproj
    exact mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', hproj', hr'.trans hr⟩
  · intro M₁ _ M₁' _ hEq
    dsimp only at hEq
    have h1 : (M₁.image φe).image φe = M₁ := by
      rw [Finset.image_image]; simp [Function.comp_def, hφe_invol]
    have h2 : (M₁'.image φe).image φe = M₁' := by
      rw [Finset.image_image]; simp [Function.comp_def, hφe_invol]
    rw [← h1, hEq, h2]
  · intro M₁' hM₁'
    obtain ⟨hpow', hproj', hr'⟩ := mem_filter.mp hM₁'
    have hsub' := Finset.mem_powerset.mp hpow'
    have hsub_back : M₁'.image φe ⊆ dirEdges G ×ˢ Active := by
      intro q hq; rcases mem_image.mp hq with ⟨p, hp, rfl⟩
      obtain ⟨hpE, hpA⟩ := Finset.mem_product.mp (hsub' hp)
      exact Finset.mem_product.mpr ⟨hpE, hact_mem _ _ hpA⟩
    have hproj_back : (M₁'.image φe).image Prod.fst = F₀ := by
      rw [Finset.image_image]; exact hproj'
    have himg_back : (M₁'.image φe).image φe = M₁' := by
      rw [Finset.image_image]; simp [Function.comp_def, hφe_invol]
    obtain ⟨_, _, _, _, _, hr_eq⟩ := htrans (M₁'.image φe) hsub_back hproj_back
    rw [himg_back] at hr_eq
    exact ⟨M₁'.image φe, mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_back, hproj_back, hr_eq.symm.trans hr'⟩,
      himg_back⟩
  · intro M₁ hM₁
    obtain ⟨hpow, hproj, _⟩ := mem_filter.mp hM₁
    have hsub := Finset.mem_powerset.mp hpow
    obtain ⟨hsub', _, hcard', _, hfib', _⟩ := htrans M₁ hsub hproj
    have hdisj1 : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun p hp1 hp2 =>
      (Finset.mem_sdiff.mp (Finset.mem_product.mp (hM₂ hp2)).2).2 (Finset.mem_product.mp (hsub hp1)).2
    have hdisj2 : Disjoint (M₁.image φe) M₂ := Finset.disjoint_left.mpr fun p hp1 hp2 =>
      (Finset.mem_sdiff.mp (Finset.mem_product.mp (hM₂ hp2)).2).2 (Finset.mem_product.mp (hsub' hp1)).2
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, hcard']
    congr 1
    have hfib_M₂ : ∀ w : Fin n, (fiberColors σA M₂ w).card = (fiberColors σB M₂ w).card := by
      intro w
      have hV2 : covVerts σA M₂ = covVerts σB M₂ := by
        ext x; simp only [covVerts, mem_biUnion]
        have hd2 : ∀ p ∈ M₂, covDst σA p = covDst σB p := fun p hp => by
          unfold covDst; congr 1; exact hAgree_rest p.1 p.2 (Finset.mem_product.mp (hM₂ hp)).2
        constructor <;> rintro ⟨p, hp, hx⟩
        · exact ⟨p, hp, by rwa [← hd2 p hp]⟩
        · exact ⟨p, hp, by rwa [hd2 p hp]⟩
      unfold fiberColors; rw [hV2]
    have huA := (coverRank_union_colorInvariant σA hInvA hsub hM₂).1
    have huB := (coverRank_union_colorInvariant σB hInvB hsub' hM₂).1
    congr 1; unfold weightΦ
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [huA w, huB w, hfib' w, hfib_M₂ w]

/-- Exact Step-2 Difference for Flat Covers:
replacing 2 fixed points by 1 twisted pair decreases $Z_k$ by
`2 * |essentialChordlessC4| * (k / m)^4 * (m.choose k)^n + O((m.choose k)^n / m^5)`. -/
theorem flat_step2_diff {n m k P : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool) (htw_symm : ∀ u v, twist u v = twist v u)
    (htw_tri : ∀ t ∈ dirTriangles G,
      xor (twist t.1 t.2.1) (xor (twist t.2.1 t.2.2) (twist t.1 t.2.2)) = false)
    (_hn4 : 4 ≤ n) (hk : 1 ≤ k) (hm : k ≤ m) (hP1 : 2 * (P + 1) ≤ m) :
    let σA := flatCoverAt G twist htw_symm m P (by omega)
    let σB := flatCoverAt G twist htw_symm m (P + 1) hP1
    |((dpKCount G σA k : ℝ) - (dpKCount G σB k : ℝ)) -
        2 * ((essentialChordlessC4 G twist).card : ℝ) *
          (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4)))| ≤
      4 * tailConst G k * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5 := by
  intro σA σB
  let a0 : Fin m := ⟨2 * P, by omega⟩
  let a1 : Fin m := ⟨2 * P + 1, by omega⟩
  have ha01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; simp [a0, a1] at this
  let Active : Finset (Fin m) := {a0, a1}
  have hAct_card : Active.card = 2 := Finset.card_pair ha01
  let swapAct : Equiv.Perm (Fin m) := Equiv.swap a0 a1
  -- Action of `σA` and `σB` on `Active` and `univ \ Active`.
  have hσA_act : ∀ e : DirEdge n, ∀ a ∈ Active, σA.perm e.1 e.2 a = a := by
    intro e a ha
    simp only [Active, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;>
      (ext; cases htw : twist e.1 e.2 <;> simp [σA, flatCoverAt, involutionAt, a0, a1, htw])
  have hσB_act : ∀ e : DirEdge n, ∀ a ∈ Active,
      σB.perm e.1 e.2 a = if twist e.1 e.2 then swapAct a else a := by
    intro e a ha
    simp only [Active, mem_insert, mem_singleton] at ha
    have hlt0 : 2 * P < 2 * (P + 1) := by omega
    have hlt1 : 2 * P + 1 < 2 * (P + 1) := by omega
    have hm0 : (2 * P) % 2 = 0 := by omega
    have hm1 : (2 * P + 1) % 2 ≠ 0 := by omega
    rcases ha with rfl | rfl
    · cases htw : twist e.1 e.2
      · simp [σB, flatCoverAt, htw]
      · ext; simp [σB, flatCoverAt, involutionAt, swapAct, a0, a1, htw, hlt0, hm0]
    · cases htw : twist e.1 e.2
      · simp [σB, flatCoverAt, htw]
      · ext; simp [σB, flatCoverAt, involutionAt, swapAct, a0, a1, htw, hlt1]
  have hAgree_rest : ∀ e : DirEdge n, ∀ a ∈ univ \ Active, σA.perm e.1 e.2 a = σB.perm e.1 e.2 a := by
    intro e a ha
    have hnot : a ≠ a0 ∧ a ≠ a1 := by
      have := (Finset.mem_sdiff.mp ha).2
      simpa [Active] using this
    have hval_ne0 : a.val ≠ 2 * P := fun h => hnot.1 (Fin.ext h)
    have hval_ne1 : a.val ≠ 2 * P + 1 := fun h => hnot.2 (Fin.ext h)
    by_cases hlt : a.val < 2 * P
    · have hlt' : a.val < 2 * (P + 1) := by omega
      ext; cases htw : twist e.1 e.2 <;> simp [σA, σB, flatCoverAt, involutionAt, htw, hlt, hlt']
    · have hge' : ¬ a.val < 2 * (P + 1) := by omega
      ext; cases htw : twist e.1 e.2 <;> simp [σA, σB, flatCoverAt, involutionAt, htw, hlt, hge']
  have hInvA : ColorInvariant σA Active := fun e _ a ha => by rw [hσA_act e a ha]; exact ha
  have hInvB : ColorInvariant σB Active := fun e _ a ha => by
    rw [hσB_act e a ha]
    split_ifs
    · simp only [Active, mem_insert, mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · exact Or.inr (Equiv.swap_apply_left _ _)
      · exact Or.inl (Equiv.swap_apply_right _ _)
    · exact ha
  -- Split `(covEdges G m).powerset` into:
  -- (1) `¬ SubgraphTouches σ Active M` (cancels identically between `σA` and `σB`),
  -- (2) `SubgraphTouches σ Active M ∧ 4 ≤ coverRank σ M` (bounded by `dirty_tail_bound` with `R = 4`),
  -- (3) `SubgraphTouches σ Active M ∧ coverRank σ M ≤ 3` (computed EXACTLY via `M = M₁ ∪ M₂`!).
  have htouch_iff : ∀ (σ : Cover G m), ColorInvariant σ Active →
      ∀ M ⊆ covEdges G m,
        SubgraphTouches σ Active M ↔ (M ∩ (dirEdges G ×ˢ Active)).Nonempty := by
    intro σ hInv M hM
    constructor
    · rintro ⟨p, hpM, h1 | h2⟩
      · exact ⟨p, Finset.mem_inter.mpr ⟨hpM, Finset.mem_product.mpr ⟨mem_covEdges_iff.mp (hM hpM), h1⟩⟩⟩
      · have hpA : p.2 ∈ Active := by
          by_contra hnot
          have hclean := colorInvariant_compl σ hInv (mem_covEdges_iff.mp (hM hpM)) p.2
            (Finset.mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          exact (Finset.mem_sdiff.mp hclean).2 h2
        exact ⟨p, Finset.mem_inter.mpr ⟨hpM, Finset.mem_product.mpr ⟨mem_covEdges_iff.mp (hM hpM), hpA⟩⟩⟩
    · rintro ⟨p, hp⟩
      obtain ⟨hpM, hpA⟩ := Finset.mem_inter.mp hp
      exact ⟨p, hpM, Or.inl (Finset.mem_product.mp hpA).2⟩
  -- For any `M` not touching `Active`, `σA` and `σB` agree on every edge of `M`.
  have hclean_eq :
      ∑ M ∈ (covEdges G m).powerset.filter (fun M => ¬ SubgraphTouches σA Active M),
        (-1 : ℝ) ^ M.card * (weightΦ G σA k M : ℝ) =
      ∑ M ∈ (covEdges G m).powerset.filter (fun M => ¬ SubgraphTouches σB Active M),
        (-1 : ℝ) ^ M.card * (weightΦ G σB k M : ℝ) := by
    have hset_eq : (covEdges G m).powerset.filter (fun M => ¬ SubgraphTouches σA Active M) =
        (covEdges G m).powerset.filter (fun M => ¬ SubgraphTouches σB Active M) := by
      ext M
      simp only [mem_filter, Finset.mem_powerset]
      constructor <;> rintro ⟨hsub, hnot⟩
      · exact ⟨hsub, by rwa [htouch_iff σB hInvB M hsub, ← htouch_iff σA hInvA M hsub]⟩
      · exact ⟨hsub, by rwa [htouch_iff σA hInvA M hsub, ← htouch_iff σB hInvB M hsub]⟩
    rw [hset_eq]
    refine Finset.sum_congr rfl fun M hM => ?_
    obtain ⟨hMpow, hnotB⟩ := mem_filter.mp hM
    have hsub := Finset.mem_powerset.mp hMpow
    have hdst_eq : ∀ p ∈ M, covDst σA p = covDst σB p := fun p hpM => by
      unfold covDst; congr 1
      apply hAgree_rest p.1 p.2
      exact Finset.mem_sdiff.mpr ⟨mem_univ _, fun hA => hnotB ⟨p, hpM, Or.inl hA⟩⟩
    have hV_eq : covVerts σA M = covVerts σB M := by
      ext x; simp only [covVerts, mem_biUnion]
      constructor <;> rintro ⟨p, hpM, hx⟩
      · exact ⟨p, hpM, by rwa [← hdst_eq p hpM]⟩
      · exact ⟨p, hpM, by rwa [hdst_eq p hpM]⟩
    unfold weightΦ fiberColors
    rw [hV_eq]
  -- Bound the `4 ≤ coverRank` dirty part for both `σA` and `σB`.
  have htail4 : ∀ σ : Cover G m,
      |∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M ∧ 4 ≤ coverRank σ M),
        (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)| ≤
      2 * tailConst G k * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5 := by
    intro σ
    have hsub : (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M ∧ 4 ≤ coverRank σ M) =
        (covEdges G m).powerset.filter
          (fun M => 4 ≤ coverRank σ M ∧ 1 ≤ compCount σ M ∧ SubgraphTouches σ Active M) := by
      ext M; simp only [mem_filter]
      constructor
      · rintro ⟨hpow, ht, hr⟩
        have hne : M.Nonempty := by rcases ht with ⟨p, hp, _⟩; exact ⟨p, hp⟩
        exact ⟨hpow, hr, compCount_pos_of_nonempty σ hne, ht⟩
      · rintro ⟨hpow, hr, _, ht⟩; exact ⟨hpow, ht, hr⟩
    calc |∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M ∧ 4 ≤ coverRank σ M),
            (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)|
        ≤ ∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M ∧ 4 ≤ coverRank σ M),
            |(-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ M ∈ (covEdges G m).powerset.filter
            (fun M => 4 ≤ coverRank σ M ∧ 1 ≤ compCount σ M ∧ SubgraphTouches σ Active M),
            (weightΦ G σ k M : ℝ) := by
          rw [hsub]
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ tailConst G k * (Active.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5 :=
          dirty_tail_bound G σ hk hm Active 4
      _ = 2 * tailConst G k * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5 := by
          rw [hAct_card]; push_cast; ring
  -- Now evaluate the exact difference on `SubgraphTouches σ Active M ∧ coverRank σ M ≤ 3`!
  -- Key Gauge Cancellation Lemma on `Active`:
  have hgauge_cancel : ∀ (F₀ : Finset (DirEdge n)), F₀ ⊆ dirEdges G → IsGaugeTrivial twist F₀ →
      ∀ (M₂ : Finset (DirEdge n × Fin m)), M₂ ⊆ dirEdges G ×ˢ (univ \ Active) → ∀ (r : ℕ),
        ∑ M₁ ∈ (dirEdges G ×ˢ Active).powerset.filter
            (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σA M₁ = r),
            (-1 : ℝ) ^ (M₁ ∪ M₂).card * (weightΦ G σA k (M₁ ∪ M₂) : ℝ) =
        ∑ M₁ ∈ (dirEdges G ×ˢ Active).powerset.filter
            (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σB M₁ = r),
            (-1 : ℝ) ^ (M₁ ∪ M₂).card * (weightΦ G σB k (M₁ ∪ M₂) : ℝ) :=
    flat_step2_gauge_cancel G twist σA σB a0 a1 hσA_act hσB_act hAgree_rest hInvA hInvB
  -- Now count lifts of each `F₀ ∈ essentialChordlessC4 G twist` in `σA` (exactly 2) and `σB` (exactly 0)!
  have hess_A_B : ∀ F₀ ∈ essentialChordlessC4 G twist,
      (∑ M₁ ∈ (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σA M₁ = 3),
        (-1 : ℝ) ^ M₁.card * (weightΦ G σA k M₁ : ℝ)) =
      2 * (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4))) ∧
      (∑ M₁ ∈ (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σB M₁ = 3),
        (-1 : ℝ) ^ M₁.card * (weightΦ G σB k M₁ : ℝ)) = 0 := by
    intro F₀ hF₀_mem
    obtain ⟨hF₀_pow, v, hv_inj, hF₀_eq, hadj_cyc, hno02, hno13, hv_tw⟩ := mem_filter.mp hF₀_mem
    have hF₀_sub := Finset.mem_powerset.mp hF₀_pow
    -- Notice `F₀` is NOT gauge-trivial (because `twist` around `v 0 - v 1 - v 2 - v 3 - v 0` has XOR `true`).
    have hng : ¬ IsGaugeTrivial twist F₀ := by
      rintro ⟨g, hg⟩
      have hge : ∀ a b : Fin n, mkDir a b ∈ F₀ → twist a b = xor (g a) (g b) := by
        intro a b hm
        have h := hg (mkDir a b) hm
        unfold mkDir at h; split_ifs at h
        · exact h.symm
        · rw [htw_symm a b, Bool.xor_comm]; exact h.symm
      rw [hge (v 0) (v 1) (by rw [hF₀_eq]; simp),
          hge (v 1) (v 2) (by rw [hF₀_eq]; simp),
          hge (v 2) (v 3) (by rw [hF₀_eq]; simp),
          hge (v 3) (v 0) (by rw [hF₀_eq]; simp)] at hv_tw
      have hbot4 : ∀ a b c d : Bool,
          xor (xor a b) (xor (xor b c) (xor (xor c d) (xor d a))) = true → False := by decide
      exact hbot4 _ _ _ _ hv_tw
    have hF₀_card : F₀.card = 4 := by
      let nxt (i : Fin 4) : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      have hinj : Function.Injective (fun i : Fin 4 => mkDir (v i) (v (nxt i))) := by
        intro i j hEq
        dsimp only at hEq
        have h1 : ∀ a b : Fin n, ({(mkDir a b).1, (mkDir a b).2} : Finset (Fin n)) = {a, b} := by
          intro a b; unfold mkDir; split_ifs <;> simp [Finset.pair_comm]
        have hp : ({v i, v (nxt i)} : Finset (Fin n)) = {v j, v (nxt j)} := by
          rw [← h1 (v i) (v (nxt i)), hEq, h1 (v j) (v (nxt j))]
        have hm1 : v i ∈ ({v j, v (nxt j)} : Finset (Fin n)) := by rw [← hp]; simp
        have hm2 : v (nxt i) ∈ ({v j, v (nxt j)} : Finset (Fin n)) := by rw [← hp]; simp
        simp only [mem_insert, mem_singleton, hv_inj.eq_iff] at hm1 hm2
        have haux4 : ∀ a b : Fin 4,
            (a = b ∨ a = nxt b) → (nxt a = b ∨ nxt a = nxt b) → a = b := by
          intro a b; fin_cases a <;> fin_cases b <;> simp [nxt]
        exact haux4 i j hm1 hm2
      have heq_img : F₀ = univ.image (fun i : Fin 4 => mkDir (v i) (v (nxt i))) := by
        ext e; rw [hF₀_eq]; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [nxt]
      rw [heq_img, Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    constructor
    · -- In `σA`, the lifts of `F₀` with rank 3 are EXACTLY `{F₀.image (·, a0), F₀.image (·, a1)}`.
      let liftA (a : Fin m) : Finset (DirEdge n × Fin m) := F₀.image (fun e => (e, a))
      have hsetA : (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σA M₁ = 3) =
          {liftA a0, liftA a1} := by
        ext M₁
        simp only [mem_filter, Finset.mem_powerset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hsub, hproj, hr3⟩
          have hsub_cov : M₁ ⊆ covEdges G m := hsub.trans (Finset.product_subset_product_right (subset_univ _))
          obtain ⟨_, hV4, hcard4⟩ := rank3_nonTrivial_eq_essentialC4 G twist htw_symm htw_tri σA M₁ hsub_cov hr3 (hproj.symm ▸ hng)
          -- All cover-vertices of `M₁` share the same color (since `σA` is identity on `Active` and `compCount = 1`)!
          have hcc1 : compCount σA M₁ = 1 := by
            have := coverRank_add_compCount σA (hsub.trans (Finset.product_subset_product_right (subset_univ _))); omega
          have hM₁_ne : M₁.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨p0, hp0⟩ := hM₁_ne
          have ha_same : ∀ p ∈ M₁, p.2 = p0.2 := by
            intro p hp
            have hC1 : covCompOf σA M₁ (covSrc p0) ∈ covComps σA M₁ :=
              mem_image.mpr ⟨covSrc p0, mem_biUnion.mpr ⟨p0, hp0, by simp⟩, rfl⟩
            have hC2 : covCompOf σA M₁ (covSrc p) ∈ covComps σA M₁ :=
              mem_image.mpr ⟨covSrc p, mem_biUnion.mpr ⟨p, hp, by simp⟩, rfl⟩
            have hCeq : covCompOf σA M₁ (covSrc p0) = covCompOf σA M₁ (covSrc p) :=
              Finset.card_le_one.mp (by unfold compCount at hcc1; omega) _ hC1 _ hC2
            have hr : covReach σA M₁ (covSrc p0) (covSrc p) :=
              (mem_filter.mp (hCeq.symm ▸ mem_covCompOf_self σA M₁ (mem_biUnion.mpr ⟨p, hp, by simp⟩))).2
            have hconst : ∀ x y, covReach σA M₁ x y → x.2 = y.2 := by
              intro x y hxy
              induction hxy with
              | refl => rfl
              | @tail a b _ hab ih =>
                rcases hab with ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact ih.trans (hσA_act q.1 q.2 (Finset.mem_product.mp (hsub hq)).2).symm
                · exact ih.trans (hσA_act q.1 q.2 (Finset.mem_product.mp (hsub hq)).2)
            exact (hconst _ _ hr).symm
          have hM₁_eq : M₁ = liftA p0.2 := by
            ext ⟨e, a⟩
            simp only [liftA, mem_image]
            constructor
            · intro hmem
              exact ⟨e, hproj ▸ mem_image_of_mem Prod.fst hmem, Prod.ext rfl (ha_same (e, a) hmem).symm⟩
            · rintro ⟨e', he', hEq⟩
              have he1 : e' = e := (Prod.mk.inj hEq).1
              have ha1 : p0.2 = a := (Prod.mk.inj hEq).2
              subst he1 ha1
              rcases mem_image.mp (hproj.symm ▸ he') with ⟨q, hqM₁, hq1⟩
              have hq2 := ha_same q hqM₁
              have hq_eq : q = (e', p0.2) := Prod.ext hq1 hq2
              exact hq_eq ▸ hqM₁
          have hp0A : p0.2 ∈ Active := (Finset.mem_product.mp (hsub hp0)).2
          simp only [Active, mem_insert, mem_singleton] at hp0A
          rcases hp0A with h | h
          · exact Or.inl (hM₁_eq.trans (congrArg liftA h))
          · exact Or.inr (hM₁_eq.trans (congrArg liftA h))
        · rintro (rfl | rfl)
          all_goals
            have hlift_ok : ∀ a ∈ Active,
                liftA a ⊆ dirEdges G ×ˢ Active ∧ (liftA a).image Prod.fst = F₀ ∧ coverRank σA (liftA a) = 3 := by
              intro a ha
              refine ⟨?_, ?_, ?_⟩
              · intro p hp; rcases mem_image.mp hp with ⟨e, he, rfl⟩
                exact Finset.mem_product.mpr ⟨hF₀_sub he, ha⟩
              · dsimp only [liftA]; rw [Finset.image_image]; simp [Function.comp_def]
              · have hV : covVerts σA (liftA a) = (univ.image v).image (fun w => (w, a)) := by
                  ext ⟨w, b⟩
                  simp only [covVerts, liftA, mem_biUnion, mem_image, mem_insert, mem_singleton,
                    covSrc, covDst, mem_univ, true_and]
                  constructor
                  · rintro ⟨_, ⟨e, heF, rfl⟩, hwb⟩
                    rw [hσA_act e a ha] at hwb
                    rw [hF₀_eq] at heF
                    simp only [mem_insert, mem_singleton] at heF
                    rcases hwb with h1 | h2
                    · have hw : w = e.1 := (Prod.mk.inj h1).1
                      have hb : b = a := (Prod.mk.inj h1).2
                      subst hw hb
                      rcases heF with rfl | rfl | rfl | rfl <;>
                        (unfold mkDir; split_ifs <;> first | exact ⟨_, ⟨0, rfl⟩, rfl⟩ | exact ⟨_, ⟨1, rfl⟩, rfl⟩ | exact ⟨_, ⟨2, rfl⟩, rfl⟩ | exact ⟨_, ⟨3, rfl⟩, rfl⟩)
                    · have hw : w = e.2 := (Prod.mk.inj h2).1
                      have hb : b = a := (Prod.mk.inj h2).2
                      subst hw hb
                      rcases heF with rfl | rfl | rfl | rfl <;>
                        (unfold mkDir; split_ifs <;> first | exact ⟨_, ⟨0, rfl⟩, rfl⟩ | exact ⟨_, ⟨1, rfl⟩, rfl⟩ | exact ⟨_, ⟨2, rfl⟩, rfl⟩ | exact ⟨_, ⟨3, rfl⟩, rfl⟩)
                  · rintro ⟨_, ⟨i, rfl⟩, hEq⟩
                    have hw : v i = w := (Prod.mk.inj hEq).1
                    have hb : a = b := (Prod.mk.inj hEq).2
                    subst hw hb
                    let nxt (j : Fin 4) : Fin 4 := ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
                    have heF : mkDir (v i) (v (nxt i)) ∈ F₀ := by
                      rw [hF₀_eq]; fin_cases i <;> simp [nxt]
                    refine ⟨(mkDir (v i) (v (nxt i)), a), ⟨mkDir (v i) (v (nxt i)), heF, rfl⟩, ?_⟩
                    rw [hσA_act _ a ha]
                    unfold mkDir; split_ifs
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                have hVcard : (covVerts σA (liftA a)).card = 4 := by
                  rw [hV, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
                      Finset.card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin]
                -- All 4 vertices are connected along the 4-cycle, so `compCount = 1`.
                have hstep_adj : ∀ i : Fin 4,
                    covAdj σA (liftA a) (v i, a) (v ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩, a) := by
                  intro i
                  let j : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
                  have heF : mkDir (v i) (v j) ∈ F₀ := by
                    rw [hF₀_eq]; fin_cases i <;> simp [j]
                  refine ⟨(mkDir (v i) (v j), a), mem_image_of_mem _ heF, ?_⟩
                  simp only [covSrc, covDst, hσA_act _ a ha]
                  unfold mkDir; split_ifs
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                have hreach_all : ∀ i : Fin 4, covReach σA (liftA a) (v 0, a) (v i, a) := by
                  intro i
                  fin_cases i
                  · exact Relation.ReflTransGen.refl
                  · exact Relation.ReflTransGen.single (hstep_adj 0)
                  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (hstep_adj 0)) (hstep_adj 1)
                  · exact Relation.ReflTransGen.tail
                      (Relation.ReflTransGen.tail (Relation.ReflTransGen.single (hstep_adj 0)) (hstep_adj 1))
                      (hstep_adj 2)
                have hcc1 : compCount σA (liftA a) = 1 := by
                  have hsub1 : covComps σA (liftA a) ⊆ {covCompOf σA (liftA a) (v 0, a)} := by
                    intro C hC
                    rcases mem_image.mp hC with ⟨x, hx, rfl⟩
                    rw [hV] at hx
                    rcases mem_image.mp hx with ⟨w, hw, rfl⟩
                    rcases mem_image.mp hw with ⟨i, _, rfl⟩
                    rw [mem_singleton]
                    exact covCompOf_eq_of_reach σA _ (covReach_symm σA _ (hreach_all i))
                  have hle1 : compCount σA (liftA a) ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
                  have hge1 : 1 ≤ compCount σA (liftA a) :=
                    compCount_pos_of_nonempty σA ⟨(mkDir (v 0) (v 1), a),
                      mem_image_of_mem _ (by rw [hF₀_eq]; simp)⟩
                  omega
                rw [coverRank, hVcard, hcc1]
            first | exact hlift_ok a0 (by simp [Active]) | exact hlift_ok a1 (by simp [Active])
      have hne_lift : liftA a0 ≠ liftA a1 := by
        intro hEq
        have hm : (mkDir (v 0) (v 1), a0) ∈ liftA a1 := by
          rw [← hEq]; exact mem_image_of_mem _ (by rw [hF₀_eq]; simp)
        rcases mem_image.mp hm with ⟨_, _, h⟩
        exact ha01 (Prod.mk.inj h).2.symm
      rw [hsetA, Finset.sum_pair hne_lift]
      have hterm_lift : ∀ a ∈ Active,
          (-1 : ℝ) ^ (liftA a).card * (weightΦ G σA k (liftA a) : ℝ) =
          (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4))) := by
        intro a ha
        have hc4 : (liftA a).card = 4 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hF₀_card]
        rw [hc4]
        simp only [show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul]
        -- Compute `fiberColors σA (liftA a) w`: `{a}` if `w ∈ univ.image v`, else `∅`.
        have hfib : ∀ w : Fin n, (fiberColors σA (liftA a) w).card =
            if w ∈ univ.image v then 1 else 0 := by
          intro w
          have hV : covVerts σA (liftA a) = (univ.image v).image (fun u => (u, a)) := by
            ext ⟨u, b⟩
            simp only [covVerts, liftA, mem_biUnion, mem_image, mem_insert, mem_singleton,
              covSrc, covDst, mem_univ, true_and]
            constructor
            · rintro ⟨_, ⟨e, heF, rfl⟩, hub⟩
              rw [hσA_act e a ha] at hub; rw [hF₀_eq] at heF
              simp only [mem_insert, mem_singleton] at heF
              rcases hub with h1 | h2
              · have hu := (Prod.mk.inj h1).1; have hb := (Prod.mk.inj h1).2; subst hu hb
                rcases heF with rfl | rfl | rfl | rfl <;>
                  (unfold mkDir; split_ifs <;> first | exact ⟨_, ⟨0, rfl⟩, rfl⟩ | exact ⟨_, ⟨1, rfl⟩, rfl⟩ | exact ⟨_, ⟨2, rfl⟩, rfl⟩ | exact ⟨_, ⟨3, rfl⟩, rfl⟩)
              · have hu := (Prod.mk.inj h2).1; have hb := (Prod.mk.inj h2).2; subst hu hb
                rcases heF with rfl | rfl | rfl | rfl <;>
                  (unfold mkDir; split_ifs <;> first | exact ⟨_, ⟨0, rfl⟩, rfl⟩ | exact ⟨_, ⟨1, rfl⟩, rfl⟩ | exact ⟨_, ⟨2, rfl⟩, rfl⟩ | exact ⟨_, ⟨3, rfl⟩, rfl⟩)
            · rintro ⟨_, ⟨i, rfl⟩, hEq⟩
              have hu := (Prod.mk.inj hEq).1; have hb := (Prod.mk.inj hEq).2; subst hu hb
              let j : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
              have heF : mkDir (v i) (v j) ∈ F₀ := by rw [hF₀_eq]; fin_cases i <;> simp [j]
              refine ⟨(mkDir (v i) (v j), a), ⟨mkDir (v i) (v j), heF, rfl⟩, ?_⟩
              rw [hσA_act _ a ha]; unfold mkDir; split_ifs <;> simp
          by_cases hw : w ∈ univ.image v
          · rw [ite_eq_left hw]
            have hset : fiberColors σA (liftA a) w = {a} := by
              ext b; rw [mem_fiberColors_iff, hV]
              simp only [mem_image, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨u, _, _, rfl⟩; rfl
              · rintro rfl; exact ⟨w, mem_image.mp hw, rfl, rfl⟩
            simp [hset]
          · rw [ite_eq_right hw]
            have hemp : fiberColors σA (liftA a) w = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro b hb; rw [mem_fiberColors_iff, hV] at hb
              rcases mem_image.mp hb with ⟨u, hu, hEq⟩
              exact hw ((Prod.mk.inj hEq).1 ▸ hu)
            simp [hemp]
        unfold weightΦ
        simp_rw [hfib]
        let V4 := univ.image v
        have hV4c : V4.card = 4 := by rw [Finset.card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin]
        have hprod : (∏ w : Fin n, cnt m k (if w ∈ V4 then 1 else 0)) =
            cnt m k 1 ^ 4 * cnt m k 0 ^ (n - 4) := by
          rw [← Finset.prod_mul_prod_compl V4]
          have h1 : ∏ w ∈ V4, cnt m k (if w ∈ V4 then 1 else 0) = cnt m k 1 ^ 4 := by
            rw [Finset.prod_congr rfl (fun w hw => by rw [ite_eq_left hw]), Finset.prod_const, hV4c]
          have h2 : ∏ w ∈ V4ᶜ, cnt m k (if w ∈ V4 then 1 else 0) = cnt m k 0 ^ (n - 4) := by
            rw [Finset.prod_congr rfl (fun w hw => by rw [ite_eq_right (Finset.mem_compl.mp hw)]),
                Finset.prod_const, Finset.card_compl, Fintype.card_fin, hV4c]
          rw [h1, h2]
        rw [hprod]
        simp only [cnt, ite_eq_left hk, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        push_cast; rfl
      rw [hterm_lift a0 (by simp [Active]), hterm_lift a1 (by simp [Active])]
      ring
    · -- In `σB`, there are ZERO lifts of `F₀` with rank 3!
      have hempB : (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σB M₁ = 3) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro M₁ hM₁
        obtain ⟨hpow, hproj, hr3⟩ := mem_filter.mp hM₁
        have hsub := Finset.mem_powerset.mp hpow
        have hsub_cov : M₁ ⊆ covEdges G m := hsub.trans (Finset.product_subset_product_right (subset_univ _))
        obtain ⟨_, hV4, _⟩ := rank3_nonTrivial_eq_essentialC4 G twist htw_symm htw_tri σB M₁ hsub_cov hr3 (hproj.symm ▸ hng)
        -- Every vertex `v i` has a UNIQUE color `col i ∈ Active` in `covVerts σB M₁`!
        have hVfst_eq : (covVerts σB M₁).image Prod.fst = univ.image v := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw
            rcases mem_image.mp hw with ⟨i, _, rfl⟩
            have heF : mkDir (v i) (v ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) ∈ F₀ := by
              rw [hF₀_eq]; fin_cases i <;> simp
            rcases mem_image.mp (hproj.symm ▸ heF) with ⟨p, hpM₁, hpEq⟩
            have h1 : p.1.1 ∈ (covVerts σB M₁).image Prod.fst :=
              mem_image.mpr ⟨covSrc p, mem_biUnion.mpr ⟨p, hpM₁, by simp⟩, rfl⟩
            have h2 : p.1.2 ∈ (covVerts σB M₁).image Prod.fst :=
              mem_image.mpr ⟨covDst σB p, mem_biUnion.mpr ⟨p, hpM₁, by simp⟩, rfl⟩
            unfold mkDir at hpEq; split_ifs at hpEq
            · have hfst : p.1.1 = v i := congrArg Prod.fst hpEq; exact hfst ▸ h1
            · have hsnd : p.1.2 = v i := congrArg Prod.snd hpEq; exact hsnd ▸ h2
          · rw [Finset.card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin]
            exact Finset.card_image_le.trans hV4.le
        have hV_inj : Set.InjOn Prod.fst (covVerts σB M₁ : Set (Fin n × Fin m)) :=
          Finset.injOn_of_card_image_eq (by rw [hVfst_eq, Finset.card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin, hV4])
        have hex_col : ∀ i : Fin 4, ∃ a ∈ Active, (v i, a) ∈ covVerts σB M₁ := by
          intro i
          have hmem : v i ∈ (covVerts σB M₁).image Prod.fst := hVfst_eq.symm ▸ mem_image_of_mem v (mem_univ i)
          rcases mem_image.mp hmem with ⟨⟨w, a⟩, hwa, rfl⟩
          exact ⟨a, covVerts_subset_of_colorInvariant σB hInvB hsub _ hwa, hwa⟩
        let col (i : Fin 4) : Fin m := Classical.choose (hex_col i)
        have hcol_mem : ∀ i : Fin 4, (v i, col i) ∈ covVerts σB M₁ := fun i => (Classical.choose_spec (hex_col i)).2
        have hcol_act : ∀ i : Fin 4, col i ∈ Active := fun i => (Classical.choose_spec (hex_col i)).1
        have hcol_step : ∀ i : Fin 4,
            col ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ =
              if twist (v i) (v ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) then swapAct (col i) else col i := by
          intro i
          let j : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
          have heF : mkDir (v i) (v j) ∈ F₀ := by rw [hF₀_eq]; fin_cases i <;> simp [j]
          rcases mem_image.mp (hproj.symm ▸ heF) with ⟨p, hpM₁, hpEq⟩
          have hpA : p.2 ∈ Active := (Finset.mem_product.mp (hsub hpM₁)).2
          have hsrc_in : covSrc p ∈ covVerts σB M₁ := mem_biUnion.mpr ⟨p, hpM₁, by simp⟩
          have hdst_in : covDst σB p ∈ covVerts σB M₁ := mem_biUnion.mpr ⟨p, hpM₁, by simp⟩
          unfold mkDir at hpEq
          split_ifs at hpEq with hlt
          · have hp1 : p.1.1 = v i := congrArg Prod.fst hpEq
            have hp2 : p.1.2 = v j := congrArg Prod.snd hpEq
            have hc1 : p.2 = col i := congrArg Prod.snd (hV_inj hsrc_in (hcol_mem i) hp1)
            have hc2 : σB.perm p.1.1 p.1.2 p.2 = col j := congrArg Prod.snd (hV_inj hdst_in (hcol_mem j) hp2)
            rw [← hc2, hσB_act p.1 p.2 hpA, hp1, hp2, hc1]
          · have hp1 : p.1.1 = v j := congrArg Prod.fst hpEq
            have hp2 : p.1.2 = v i := congrArg Prod.snd hpEq
            have hc1 : p.2 = col j := congrArg Prod.snd (hV_inj hsrc_in (hcol_mem j) hp1)
            have hc2 : σB.perm p.1.1 p.1.2 p.2 = col i := congrArg Prod.snd (hV_inj hdst_in (hcol_mem i) hp2)
            rw [hσB_act p.1 p.2 hpA, hp1, hp2, hc1, htw_symm (v j) (v i)] at hc2
            cases htw : twist (v i) (v j)
            · simp [htw] at hc2 ⊢; exact hc2
            · simp only [htw, ↓reduceIte] at hc2 ⊢
              rw [← hc2, Equiv.swap_apply_self]
        -- Compose around the 4-cycle: `col 0 = swapAct (col 0)`, contradicting `a0 ≠ a1`!
        let actB (b : Bool) (x : Fin m) : Fin m := if b then swapAct x else x
        have hactB_mul : ∀ b1 b2 x, actB b2 (actB b1 x) = actB (xor b1 b2) x := by
          intro b1 b2 x; cases b1 <;> cases b2 <;> simp [actB, swapAct]
        have h01 : col 1 = actB (twist (v 0) (v 1)) (col 0) := hcol_step 0
        have h12 : col 2 = actB (twist (v 1) (v 2)) (col 1) := hcol_step 1
        have h23 : col 3 = actB (twist (v 2) (v 3)) (col 2) := hcol_step 2
        have h30 : col 0 = actB (twist (v 3) (v 0)) (col 3) := hcol_step 3
        have hloop : col 0 = swapAct (col 0) := by
          have h1 : col 0 = actB (xor (twist (v 0) (v 1))
              (xor (twist (v 1) (v 2)) (xor (twist (v 2) (v 3)) (twist (v 3) (v 0))))) (col 0) := by
            calc col 0 = actB (twist (v 3) (v 0)) (col 3) := h30
              _ = actB (twist (v 3) (v 0)) (actB (twist (v 2) (v 3)) (col 2)) := by rw [h23]
              _ = actB (twist (v 3) (v 0)) (actB (twist (v 2) (v 3)) (actB (twist (v 1) (v 2)) (col 1))) := by rw [h12]
              _ = actB (twist (v 3) (v 0)) (actB (twist (v 2) (v 3))
                    (actB (twist (v 1) (v 2)) (actB (twist (v 0) (v 1)) (col 0)))) := by rw [h01]
              _ = _ := by rw [hactB_mul, hactB_mul, hactB_mul]
          rw [hv_tw] at h1
          exact h1
        have hc0A := hcol_act 0
        simp only [Active, mem_insert, mem_singleton] at hc0A
        rcases hc0A with h | h
        · rw [h, Equiv.swap_apply_left] at hloop; exact ha01 hloop
        · rw [h, Equiv.swap_apply_right] at hloop; exact ha01 hloop.symm
      rw [hempB, Finset.sum_empty]
  -- Assemble the exact low-rank (`coverRank ≤ 3` & `SubgraphTouches Active`) difference!
  have hlow3_diff :
      (∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σA Active M ∧ coverRank σA M ≤ 3),
        (-1 : ℝ) ^ M.card * (weightΦ G σA k M : ℝ)) -
      (∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σB Active M ∧ coverRank σB M ≤ 3),
        (-1 : ℝ) ^ M.card * (weightΦ G σB k M : ℝ)) =
      2 * ((essentialChordlessC4 G twist).card : ℝ) *
        (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4))) := by
    -- Biject `M ⊆ covEdges G m` touching `Active` with `coverRank ≤ 3` to pairs `(M₁, M₂)` with
    -- `M₁ ∈ (dirEdges G ×ˢ Active).powerset` (`1 ≤ coverRank M₁ ≤ 3`) and `M₂ ∈ (dirEdges G ×ˢ (univ \ Active)).powerset` (`coverRank M₂ ≤ 3 - coverRank M₁`).
    have hfactor : ∀ (σ : Cover G m) (hInv : ColorInvariant σ Active),
        ∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M ∧ coverRank σ M ≤ 3),
          (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ) =
        ∑ r ∈ ({1, 2, 3} : Finset ℕ),
          ∑ M₂ ∈ (dirEdges G ×ˢ (univ \ Active)).powerset.filter (fun M₂ => coverRank σ M₂ ≤ 3 - r),
            ∑ F₀ ∈ (dirEdges G).powerset,
              ∑ M₁ ∈ (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σ M₁ = r),
                (-1 : ℝ) ^ (M₁ ∪ M₂).card * (weightΦ G σ k (M₁ ∪ M₂) : ℝ) := by
      intro σ hInv
      let Dom := (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M ∧ coverRank σ M ≤ 3)
      let Pairs := ((dirEdges G ×ˢ Active).powerset ×ˢ (dirEdges G ×ˢ (univ \ Active)).powerset).filter
        fun p => p.1.Nonempty ∧ coverRank σ p.1 + coverRank σ p.2 ≤ 3
      have hbij_pairs : ∑ M ∈ Dom, (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ) =
          ∑ p ∈ Pairs, (-1 : ℝ) ^ (p.1 ∪ p.2).card * (weightΦ G σ k (p.1 ∪ p.2) : ℝ) := by
        symm
        refine Finset.sum_nbij (fun p => p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro ⟨M₁, M₂⟩ hp
          obtain ⟨hprod, hne1, hrsum⟩ := mem_filter.mp hp
          obtain ⟨hpow1, hpow2⟩ := Finset.mem_product.mp hprod
          have h1 := Finset.mem_powerset.mp hpow1
          have h2 := Finset.mem_powerset.mp hpow2
          have hsub : M₁ ∪ M₂ ⊆ covEdges G m := Finset.union_subset
            (h1.trans (Finset.product_subset_product_right (subset_univ _)))
            (h2.trans (Finset.product_subset_product_right (subset_univ _)))
          have htouch : SubgraphTouches σ Active (M₁ ∪ M₂) := by
            obtain ⟨q, hq⟩ := hne1
            exact ⟨q, mem_union_left _ hq, Or.inl (Finset.mem_product.mp (h1 hq)).2⟩
          have hr := (coverRank_union_colorInvariant σ hInv h1 h2).2.2
          exact mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, htouch, by omega⟩
        · intro ⟨M₁, M₂⟩ hp ⟨M₁', M₂'⟩ hp' hEq
          dsimp only at hEq
          have h1 := Finset.mem_powerset.mp (Finset.mem_product.mp (mem_filter.mp hp).1).1
          have h2 := Finset.mem_powerset.mp (Finset.mem_product.mp (mem_filter.mp hp).1).2
          have h1' := Finset.mem_powerset.mp (Finset.mem_product.mp (mem_filter.mp hp').1).1
          have h2' := Finset.mem_powerset.mp (Finset.mem_product.mp (mem_filter.mp hp').1).2
          have hM1 : M₁ = M₁' := by
            ext x; constructor <;> intro hx
            · have : x ∈ M₁' ∪ M₂' := hEq ▸ mem_union_left _ hx
              rcases mem_union.mp this with h | h
              · exact h
              · exact absurd (Finset.mem_product.mp (h1 hx)).2 (Finset.mem_sdiff.mp (Finset.mem_product.mp (h2' h)).2).2
            · have : x ∈ M₁ ∪ M₂ := hEq.symm ▸ mem_union_left _ hx
              rcases mem_union.mp this with h | h
              · exact h
              · exact absurd (Finset.mem_product.mp (h1' hx)).2 (Finset.mem_sdiff.mp (Finset.mem_product.mp (h2 h)).2).2
          have hM2 : M₂ = M₂' := by
            ext x; constructor <;> intro hx
            · have : x ∈ M₁' ∪ M₂' := hEq ▸ mem_union_right _ hx
              rcases mem_union.mp this with h | h
              · exact absurd (Finset.mem_product.mp (h1' h)).2 (Finset.mem_sdiff.mp (Finset.mem_product.mp (h2 hx)).2).2
              · exact h
            · have : x ∈ M₁ ∪ M₂ := hEq.symm ▸ mem_union_right _ hx
              rcases mem_union.mp this with h | h
              · exact absurd (Finset.mem_product.mp (h1 h)).2 (Finset.mem_sdiff.mp (Finset.mem_product.mp (h2' hx)).2).2
              · exact h
          exact Prod.ext hM1 hM2
        · intro M hM
          obtain ⟨hpow, htouch, hr⟩ := mem_filter.mp hM
          have hsub := Finset.mem_powerset.mp hpow
          let M₁ := M ∩ (dirEdges G ×ˢ Active)
          let M₂ := M ∩ (dirEdges G ×ˢ (univ \ Active))
          have h1 : M₁ ⊆ dirEdges G ×ˢ Active := Finset.inter_subset_right
          have h2 : M₂ ⊆ dirEdges G ×ˢ (univ \ Active) := Finset.inter_subset_right
          have hunion : M₁ ∪ M₂ = M := by
            ext p; simp only [M₁, M₂, mem_union, Finset.mem_inter, Finset.mem_product, Finset.mem_sdiff, mem_univ, true_and]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hp
              have he := mem_covEdges_iff.mp (hsub hp)
              by_cases ha : p.2 ∈ Active
              · exact Or.inl ⟨hp, he, ha⟩
              · exact Or.inr ⟨hp, he, ha⟩
          have hne1 : M₁.Nonempty := (htouch_iff σ hInv M hsub).mp htouch
          have hrsum : coverRank σ M₁ + coverRank σ M₂ ≤ 3 := by
            rw [← (coverRank_union_colorInvariant σ hInv h1 h2).2.2, hunion]; exact hr
          exact ⟨(M₁, M₂), mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr h1, Finset.mem_powerset.mpr h2⟩, hne1, hrsum⟩, hunion⟩
      rw [hbij_pairs]
      -- Fiber `Pairs` by `r = coverRank σ p.1 ∈ {1, 2, 3}`, then `M₂`, then `F₀ = p.1.image Prod.fst`!
      have hmap_r : ∀ p ∈ Pairs, coverRank σ p.1 ∈ ({1, 2, 3} : Finset ℕ) := by
        intro p hp
        obtain ⟨hprod, hne1, hrsum⟩ := mem_filter.mp hp
        have h1 := (Finset.mem_powerset.mp (Finset.mem_product.mp hprod).1).trans
          (Finset.product_subset_product_right (subset_univ _))
        have hr1 := coverRank_pos_of_nonempty σ h1 hne1
        simp only [mem_insert, mem_singleton]; omega
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Finset (DirEdge n × Fin m) × Finset (DirEdge n × Fin m) => coverRank σ p.1) hmap_r]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_pos : 1 ≤ r := by simp only [mem_insert, mem_singleton] at hr; omega
      have hr_le3 : r ≤ 3 := by simp only [mem_insert, mem_singleton] at hr; omega
      have hPairs_r : Pairs.filter (fun p => coverRank σ p.1 = r) =
          ((dirEdges G ×ˢ Active).powerset.filter fun M₁ => coverRank σ M₁ = r) ×ˢ
          ((dirEdges G ×ˢ (univ \ Active)).powerset.filter fun M₂ => coverRank σ M₂ ≤ 3 - r) := by
        ext ⟨M₁, M₂⟩
        simp only [Pairs, mem_filter, Finset.mem_product, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, _, hsum⟩, rfl⟩
          exact ⟨⟨h1, rfl⟩, ⟨h2, by omega⟩⟩
        · rintro ⟨⟨h1, rfl⟩, ⟨h2, hle⟩⟩
          have hne1 : M₁.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty.mp hemp, coverRank_empty] at hr_pos
            omega
          exact ⟨⟨⟨h1, h2⟩, hne1, by omega⟩, rfl⟩
      rw [hPairs_r, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun M₂ _ => ?_
      have hmap_F₀ : ∀ M₁ ∈ (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => coverRank σ M₁ = r),
          M₁.image Prod.fst ∈ (dirEdges G).powerset := by
        intro M₁ hM₁
        have hsub := Finset.mem_powerset.mp (mem_filter.mp hM₁).1
        refine Finset.mem_powerset.mpr fun e he => ?_
        rcases mem_image.mp he with ⟨p, hp, rfl⟩
        exact (Finset.mem_product.mp (hsub hp)).1
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun M₁ : Finset (DirEdge n × Fin m) => M₁.image Prod.fst) hmap_F₀]
      refine Finset.sum_congr rfl fun F₀ _ => ?_
      congr 1; ext M₁; simp only [mem_filter]; tauto
    -- Moreover, `coverRank σA M₂ = coverRank σB M₂` for every `M₂ ⊆ dirEdges G ×ˢ (univ \ Active)`!
    have hrank_M₂ : ∀ M₂ ⊆ dirEdges G ×ˢ (univ \ Active), coverRank σA M₂ = coverRank σB M₂ := by
      intro M₂ hM₂
      have hd2 : ∀ p ∈ M₂, covDst σA p = covDst σB p := fun p hp => by
        unfold covDst; congr 1; exact hAgree_rest p.1 p.2 (Finset.mem_product.mp (hM₂ hp)).2
      have hV2 : covVerts σA M₂ = covVerts σB M₂ := by
        ext x; simp only [covVerts, mem_biUnion]
        constructor <;> rintro ⟨p, hp, hx⟩
        · exact ⟨p, hp, by rwa [← hd2 p hp]⟩
        · exact ⟨p, hp, by rwa [hd2 p hp]⟩
      have hadj2 : covAdj σA M₂ = covAdj σB M₂ := by
        funext x y; apply propext
        constructor <;> rintro ⟨p, hp, h1 | h2⟩
        · exact ⟨p, hp, Or.inl ⟨h1.1, (hd2 p hp).symm.trans h1.2⟩⟩
        · exact ⟨p, hp, Or.inr ⟨h2.1, (hd2 p hp).symm.trans h2.2⟩⟩
        · exact ⟨p, hp, Or.inl ⟨h1.1, (hd2 p hp).trans h1.2⟩⟩
        · exact ⟨p, hp, Or.inr ⟨h2.1, (hd2 p hp).trans h2.2⟩⟩
      unfold coverRank compCount covComps covCompOf covReach
      rw [hV2, hadj2]
    rw [hfactor σA hInvA, hfactor σB hInvB]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton]
    -- Show `r = 1` and `r = 2` sums are EQUAL for `σA` and `σB`!
    have hr12_eq : ∀ r ∈ ({1, 2} : Finset ℕ),
        (∑ M₂ ∈ (dirEdges G ×ˢ (univ \ Active)).powerset.filter (fun M₂ => coverRank σA M₂ ≤ 3 - r),
          ∑ F₀ ∈ (dirEdges G).powerset,
            ∑ M₁ ∈ (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σA M₁ = r),
              (-1 : ℝ) ^ (M₁ ∪ M₂).card * (weightΦ G σA k (M₁ ∪ M₂) : ℝ)) =
        (∑ M₂ ∈ (dirEdges G ×ˢ (univ \ Active)).powerset.filter (fun M₂ => coverRank σB M₂ ≤ 3 - r),
          ∑ F₀ ∈ (dirEdges G).powerset,
            ∑ M₁ ∈ (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σB M₁ = r),
              (-1 : ℝ) ^ (M₁ ∪ M₂).card * (weightΦ G σB k (M₁ ∪ M₂) : ℝ)) := by
      intro r hr
      have hrle2 : r ≤ 2 := by simp only [mem_insert, mem_singleton] at hr; omega
      have hsetM2 : (dirEdges G ×ˢ (univ \ Active)).powerset.filter (fun M₂ => coverRank σA M₂ ≤ 3 - r) =
          (dirEdges G ×ˢ (univ \ Active)).powerset.filter (fun M₂ => coverRank σB M₂ ≤ 3 - r) := by
        ext M₂; simp only [mem_filter, Finset.mem_powerset]
        constructor <;> rintro ⟨hsub, hle⟩
        · exact ⟨hsub, hrank_M₂ M₂ hsub ▸ hle⟩
        · exact ⟨hsub, (hrank_M₂ M₂ hsub).symm ▸ hle⟩
      rw [hsetM2]
      refine Finset.sum_congr rfl fun M₂ hM₂ => Finset.sum_congr rfl fun F₀ hF₀ => ?_
      have hM₂sub := Finset.mem_powerset.mp (mem_filter.mp hM₂).1
      have hF₀sub := Finset.mem_powerset.mp hF₀
      by_cases hcard3 : F₀.card ≤ 3
      · exact hgauge_cancel F₀ hF₀sub (isGaugeTrivial_of_card_le_three G twist htw_symm htw_tri hF₀sub hcard3) M₂ hM₂sub r
      · -- Both inner filters are EMPTY because `coverRank M₁ = r ≤ 2` forces `F₀.card ≤ M₁.card ≤ 3`!
        have hemp : ∀ σ : Cover G m,
            (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σ M₁ = r) = ∅ := by
          intro σ
          rw [Finset.eq_empty_iff_forall_notMem]
          intro M₁ hM₁
          obtain ⟨hpow, hproj, hrM⟩ := mem_filter.mp hM₁
          have hsub := (Finset.mem_powerset.mp hpow).trans (Finset.product_subset_product_right (subset_univ _))
          have hle3 := (card_le_three_of_coverRank_le_two σ hsub (by omega)).1
          have hFle : F₀.card ≤ M₁.card := hproj ▸ Finset.card_image_le
          omega
        rw [hemp σA, hemp σB, Finset.sum_empty, Finset.sum_empty]
    have h1eq := hr12_eq 1 (by simp)
    have h2eq := hr12_eq 2 (by simp)
    -- For `r = 3`, `coverRank M₂ ≤ 0` forces `M₂ = ∅`!
    have hM2_empty : ∀ σ : Cover G m,
        (dirEdges G ×ˢ (univ \ Active)).powerset.filter (fun M₂ => coverRank σ M₂ ≤ 3 - 3) = {∅} := by
      intro σ
      ext M₂; simp only [mem_filter, Finset.mem_powerset, mem_singleton, Nat.sub_self]
      constructor
      · rintro ⟨hsub, hr0⟩
        by_contra hne
        have hpos := coverRank_pos_of_nonempty σ (hsub.trans (Finset.product_subset_product_right (subset_univ _)))
          (Finset.ne_empty_iff_nonempty.mp hne)
        omega
      · rintro rfl; exact ⟨Finset.empty_subset _, by simp [coverRank_empty]⟩
    rw [h1eq, h2eq, hM2_empty σA, hM2_empty σB, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Finset.union_empty]
    have hdiff_F₀ :
        (∑ F₀ ∈ (dirEdges G).powerset,
          ∑ M₁ ∈ (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σA M₁ = 3),
            (-1 : ℝ) ^ M₁.card * (weightΦ G σA k M₁ : ℝ)) -
        (∑ F₀ ∈ (dirEdges G).powerset,
          ∑ M₁ ∈ (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σB M₁ = 3),
            (-1 : ℝ) ^ M₁.card * (weightΦ G σB k M₁ : ℝ)) =
        ∑ F₀ ∈ (dirEdges G).powerset,
          if F₀ ∈ essentialChordlessC4 G twist then
            2 * (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4)))
          else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun F₀ hF₀ => ?_
      have hF₀sub := Finset.mem_powerset.mp hF₀
      by_cases hess : F₀ ∈ essentialChordlessC4 G twist
      · rw [ite_eq_left hess]
        obtain ⟨hA, hB⟩ := hess_A_B F₀ hess
        rw [hA, hB, sub_zero]
      · rw [ite_eq_right hess]
        by_cases hgt : IsGaugeTrivial twist F₀
        · have hc := hgauge_cancel F₀ hF₀sub hgt ∅ (Finset.empty_subset _) 3
          simp only [Finset.union_empty] at hc
          linarith
        · -- Both filters are empty since `hrank3_class` forces `F₀ ∈ essentialChordlessC4`!
          have hempA : (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σA M₁ = 3) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro M₁ hM₁
            obtain ⟨hpow, hproj, hr3⟩ := mem_filter.mp hM₁
            exact hess (hproj ▸ (rank3_nonTrivial_eq_essentialC4 G twist htw_symm htw_tri σA M₁
              ((Finset.mem_powerset.mp hpow).trans (Finset.product_subset_product_right (subset_univ _)))
              hr3 (hproj.symm ▸ hgt)).1)
          have hempB : (dirEdges G ×ˢ Active).powerset.filter (fun M₁ => M₁.image Prod.fst = F₀ ∧ coverRank σB M₁ = 3) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro M₁ hM₁
            obtain ⟨hpow, hproj, hr3⟩ := mem_filter.mp hM₁
            exact hess (hproj ▸ (rank3_nonTrivial_eq_essentialC4 G twist htw_symm htw_tri σB M₁
              ((Finset.mem_powerset.mp hpow).trans (Finset.product_subset_product_right (subset_univ _)))
              hr3 (hproj.symm ▸ hgt)).1)
          rw [hempA, hempB, Finset.sum_empty, Finset.sum_empty, sub_self]
    have hsum_ess :
        ∑ F₀ ∈ (dirEdges G).powerset,
          (if F₀ ∈ essentialChordlessC4 G twist then
            2 * (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4)))
          else 0) =
        2 * ((essentialChordlessC4 G twist).card : ℝ) *
          (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4))) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hf : (dirEdges G).powerset.filter (fun F₀ => F₀ ∈ essentialChordlessC4 G twist) =
          essentialChordlessC4 G twist := by
        ext F₀; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
      rw [hf]; ring
    rw [← hsum_ess, ← hdiff_F₀]; ring
  -- Combine clean cancellation + low3_diff + tail4 bounds!
  have hdecomp : ∀ σ : Cover G m,
      (dpKCount G σ k : ℝ) =
        (∑ M ∈ (covEdges G m).powerset.filter (fun M => ¬ SubgraphTouches σ Active M),
          (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)) +
        (∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M ∧ coverRank σ M ≤ 3),
          (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)) +
        (∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M ∧ 4 ≤ coverRank σ M),
          (-1 : ℝ) ^ M.card * (weightΦ G σ k M : ℝ)) := by
    intro σ
    rw [dpKCount_eq_inclusion_exclusion]
    rw [← Finset.sum_filter_add_sum_filter_not (covEdges G m).powerset (fun M => ¬ SubgraphTouches σ Active M)]
    have hnotnot : (covEdges G m).powerset.filter (fun M => ¬ ¬ SubgraphTouches σ Active M) =
        (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M) := by
      ext M; simp
    rw [hnotnot, ← Finset.sum_filter_add_sum_filter_not
      ((covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M))
      (fun M => coverRank σ M ≤ 3)]
    have hf1 : ((covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M)).filter
        (fun M => coverRank σ M ≤ 3) =
        (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M ∧ coverRank σ M ≤ 3) := by
      ext M; simp [and_assoc]
    have hf2 : ((covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M)).filter
        (fun M => ¬ coverRank σ M ≤ 3) =
        (covEdges G m).powerset.filter (fun M => SubgraphTouches σ Active M ∧ 4 ≤ coverRank σ M) := by
      ext M; simp only [mem_filter]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, by omega⟩⟩
    rw [hf1, hf2, add_assoc]
  rw [hdecomp σA, hdecomp σB]
  set CA := ∑ M ∈ (covEdges G m).powerset.filter (fun M => ¬ SubgraphTouches σA Active M),
      (-1 : ℝ) ^ M.card * (weightΦ G σA k M : ℝ)
  set CB := ∑ M ∈ (covEdges G m).powerset.filter (fun M => ¬ SubgraphTouches σB Active M),
      (-1 : ℝ) ^ M.card * (weightΦ G σB k M : ℝ)
  set LA := ∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σA Active M ∧ coverRank σA M ≤ 3),
      (-1 : ℝ) ^ M.card * (weightΦ G σA k M : ℝ)
  set LB := ∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σB Active M ∧ coverRank σB M ≤ 3),
      (-1 : ℝ) ^ M.card * (weightΦ G σB k M : ℝ)
  set TA := ∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σA Active M ∧ 4 ≤ coverRank σA M),
      (-1 : ℝ) ^ M.card * (weightΦ G σA k M : ℝ)
  set TB := ∑ M ∈ (covEdges G m).powerset.filter (fun M => SubgraphTouches σB Active M ∧ 4 ≤ coverRank σB M),
      (-1 : ℝ) ^ M.card * (weightΦ G σB k M : ℝ)
  have hcancel : (CA + LA + TA - (CB + LB + TB)) -
      2 * ((essentialChordlessC4 G twist).card : ℝ) *
        (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4))) = TA - TB := by
    rw [hclean_eq, ← hlow3_diff]; ring
  rw [hcancel]
  calc |TA - TB| ≤ |TA| + |TB| := abs_sub TA TB
    _ ≤ 2 * tailConst G k * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5 +
        2 * tailConst G k * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5 := add_le_add (htail4 σA) (htail4 σB)
    _ = 4 * tailConst G k * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5 := by ring

/-! ### Step 3 & Step 4: Polynomial Coefficient Separation and General $\mathbb{Z}_2$-Complex Q7 Theorem -/

/-- If a real polynomial `p` satisfies `|p.eval m| ≤ C * m ^ d` for arbitrarily large `m : ℕ`,
then every coefficient of `p` at degree `> d` is zero. -/
lemma poly_coeff_eq_zero_of_bound (p : Polynomial ℝ) (d : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ |p.eval (m : ℝ)| ≤ C * (m : ℝ) ^ d) :
    ∀ j : ℕ, d < j → p.coeff j = 0 := by
  by_contra h
  push Not at h
  obtain ⟨j, hdj, hj_ne⟩ := h
  have hp_ne : p ≠ 0 := fun h0 => hj_ne (by simp [h0])
  have hdeg_gt : d < p.natDegree := lt_of_lt_of_le hdj (Polynomial.le_natDegree_of_ne_zero hj_ne)
  set D := p.natDegree
  set L := p.leadingCoeff
  have hL_pos : 0 < |L| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  let B : ℝ := ∑ i ∈ Finset.range D, |p.coeff i|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Pick `m` large enough that `(C + B) < |L| * m` and `1 ≤ m`.
  let M0 : ℕ := max 1 (Nat.ceil ((C + B) / |L|) + 1)
  obtain ⟨m, hmM0, hm_bdd⟩ := hbdd M0
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hmM0
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_gt : (C + B) / |L| < (m : ℝ) := by
    have h1 : (Nat.ceil ((C + B) / |L|) + 1 : ℕ) ≤ m := (le_max_right _ _).trans hmM0
    have h2 : (C + B) / |L| ≤ (Nat.ceil ((C + B) / |L|) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((C + B) / |L|) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hCB_lt : C + B < |L| * (m : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hL_pos).mp hm_gt
  -- Expand `p.eval m = L * m ^ D + ∑ i < D, p.coeff i * m ^ i`.
  have heval_eq : p.eval (m : ℝ) = L * (m : ℝ) ^ D + ∑ i ∈ Finset.range D, p.coeff i * (m : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have hlow_tail : |∑ i ∈ Finset.range D, p.coeff i * (m : ℝ) ^ i| ≤ B * (m : ℝ) ^ (D - 1) := by
    calc |∑ i ∈ Finset.range D, p.coeff i * (m : ℝ) ^ i|
        ≤ ∑ i ∈ Finset.range D, |p.coeff i * (m : ℝ) ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range D, |p.coeff i| * (m : ℝ) ^ i := by
          refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (pow_nonneg hm_pos.le _)]
      _ ≤ ∑ i ∈ Finset.range D, |p.coeff i| * (m : ℝ) ^ (D - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hilt : i < D := mem_range.mp hi
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm_ge1 (by omega)) (abs_nonneg _)
      _ = B * (m : ℝ) ^ (D - 1) := by rw [← Finset.sum_mul]
  have hrev : |L| * (m : ℝ) ^ D ≤ |p.eval (m : ℝ)| + B * (m : ℝ) ^ (D - 1) := by
    have h1 : L * (m : ℝ) ^ D = p.eval (m : ℝ) - ∑ i ∈ Finset.range D, p.coeff i * (m : ℝ) ^ i := by
      linarith [heval_eq]
    have h2 : |L| * (m : ℝ) ^ D = |L * (m : ℝ) ^ D| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hm_pos.le _)]
    rw [h2, h1]
    linarith [abs_sub (p.eval (m : ℝ)) (∑ i ∈ Finset.range D, p.coeff i * (m : ℝ) ^ i), hlow_tail]
  have hmd_le : (m : ℝ) ^ d ≤ (m : ℝ) ^ (D - 1) := pow_le_pow_right₀ hm_ge1 (by omega)
  have hcontr : |L| * (m : ℝ) ^ D ≤ (C + B) * (m : ℝ) ^ (D - 1) := by
    have hCmd : C * (m : ℝ) ^ d ≤ C * (m : ℝ) ^ (D - 1) := mul_le_mul_of_nonneg_left hmd_le hC
    linarith [hrev, hm_bdd, hCmd]
  have hpowD : (m : ℝ) ^ D = (m : ℝ) * (m : ℝ) ^ (D - 1) := by
    conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpowD, ← mul_assoc] at hcontr
  have hpow_pos : 0 < (m : ℝ) ^ (D - 1) := pow_pos hm_pos _
  nlinarith

/-- Degree and leading coefficient of `choosePoly1 (X - C a) r`. -/
lemma choosePoly1_linear_natDegree_leadingCoeff (a : ℝ) (r : ℕ) :
    (choosePoly1 (Polynomial.X - Polynomial.C a) r).natDegree = r ∧
    (choosePoly1 (Polynomial.X - Polynomial.C a) r).coeff r = (r.factorial : ℝ)⁻¹ := by
  have hmonic : (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C a - Polynomial.C (i : ℝ))).Monic ∧
      (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C a - Polynomial.C (i : ℝ))).natDegree = r := by
    induction r with
    | zero => simp [Polynomial.monic_one]
    | succ r ih =>
      rw [Finset.prod_range_succ]
      have hfac : (Polynomial.X - Polynomial.C a - Polynomial.C (r : ℝ)).Monic := by
        rw [sub_sub, ← Polynomial.C_add]
        exact Polynomial.monic_X_sub_C _
      have hfac_deg : (Polynomial.X - Polynomial.C a - Polynomial.C (r : ℝ)).natDegree = 1 := by
        rw [sub_sub, ← Polynomial.C_add]
        exact Polynomial.natDegree_X_sub_C _
      refine ⟨ih.1.mul hfac, ?_⟩
      rw [ih.1.natDegree_mul hfac, ih.2, hfac_deg]
  unfold choosePoly1
  have hne : ((r.factorial : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  constructor
  · rw [Polynomial.natDegree_C_mul hne, hmonic.2]
  · set P := ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C a - Polynomial.C (i : ℝ))
    rw [Polynomial.coeff_C_mul]
    have hlc : P.coeff r = 1 := by
      rw [← hmonic.2, Polynomial.coeff_natDegree, hmonic.1.leadingCoeff]
    rw [hlc, mul_one]

/-- Key Polynomial Non-Coincidence: the even constituent `F = 0` and odd constituent `F = 1`
of `flatPoly G twist k` are DISTINCT polynomials in `Polynomial ℝ`! -/
theorem flatPoly_at_one_ne_zero {n : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool) (htw_symm : ∀ u v, twist u v = twist v u)
    (htw_tri : ∀ t ∈ dirTriangles G,
      xor (twist t.1 t.2.1) (xor (twist t.2.1 t.2.2) (twist t.1 t.2.2)) = false)
    (hn5 : 5 ≤ n) (hess : (essentialChordlessC4 G twist).Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    (flatPoly G twist k).map (Polynomial.evalRingHom 1) ≠
    (flatPoly G twist k).map (Polynomial.evalRingHom 0) := by
  let Q_at (f : ℝ) : Polynomial ℝ := (flatPoly G twist k).map (Polynomial.evalRingHom f)
  -- Leading-gap univariate polynomial `L_poly` matching `2 * |E4| * ((m - 1).choose (k - 1))^4 * (m.choose k)^(n - 4)`.
  let E4 : ℝ := ((essentialChordlessC4 G twist).card : ℝ)
  let p1 : Polynomial ℝ := choosePoly1 (Polynomial.X - Polynomial.C 1) (k - 1)
  let p2 : Polynomial ℝ := choosePoly1 (Polynomial.X - Polynomial.C 0) k
  let L_poly : Polynomial ℝ := Polynomial.C (2 * E4) * p1 ^ 4 * p2 ^ (n - 4)
  have hL_eval : ∀ m : ℕ, k ≤ m →
      L_poly.eval (m : ℝ) =
        2 * E4 * (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4))) := by
    intro m hm
    have h1 : p1.eval (m : ℝ) = ((m - 1).choose (k - 1) : ℝ) := by
      apply eval_choosePoly1_nat _ (k - 1) (m - 1) (m : ℝ)
      simp [Nat.cast_sub (show 1 ≤ m by omega)]
    have h2 : p2.eval (m : ℝ) = (m.choose k : ℝ) := by
      apply eval_choosePoly1_nat _ k m (m : ℝ)
      simp
    simp only [L_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, h1, h2]
    ring
  -- Compute `L_poly.coeff (k * n - 4) > 0`!
  have hA_pos : 0 < L_poly.coeff (k * n - 4) := by
    obtain ⟨hd1, hc1⟩ := choosePoly1_linear_natDegree_leadingCoeff 1 (k - 1)
    obtain ⟨hd2, hc2⟩ := choosePoly1_linear_natDegree_leadingCoeff 0 k
    have hE4_pos : 0 < 2 * E4 := by
      have hpos : 0 < (essentialChordlessC4 G twist).card := Finset.card_pos.mpr hess
      have hposR : (0 : ℝ) < E4 := Nat.cast_pos.mpr hpos
      linarith
    have hp1_lc : p1.leadingCoeff = ((k - 1).factorial : ℝ)⁻¹ := by
      rw [Polynomial.leadingCoeff, hd1]; exact hc1
    have hp2_lc : p2.leadingCoeff = (k.factorial : ℝ)⁻¹ := by
      rw [Polynomial.leadingCoeff, hd2]; exact hc2
    have hp1_ne : p1 ≠ 0 := fun h => by
      have := congrArg Polynomial.leadingCoeff h
      rw [hp1_lc, Polynomial.leadingCoeff_zero] at this
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) this
    have hp2_ne : p2 ≠ 0 := fun h => by
      have := congrArg Polynomial.leadingCoeff h
      rw [hp2_lc, Polynomial.leadingCoeff_zero] at this
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) this
    have hdeg_L : L_poly.natDegree = k * n - 4 := by
      have h1 : (p1 ^ 4).natDegree = 4 * (k - 1) := by rw [Polynomial.natDegree_pow, hd1]
      have h2 : (p2 ^ (n - 4)).natDegree = (n - 4) * k := by rw [Polynomial.natDegree_pow, hd2]
      have hne1 : p1 ^ 4 ≠ 0 := pow_ne_zero 4 hp1_ne
      have hne2 : p2 ^ (n - 4) ≠ 0 := pow_ne_zero (n - 4) hp2_ne
      have hne12 : Polynomial.C (2 * E4) * p1 ^ 4 ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hE4_pos.ne') hne1
      rw [show L_poly = (Polynomial.C (2 * E4) * p1 ^ 4) * p2 ^ (n - 4) from rfl,
          Polynomial.natDegree_mul hne12 hne2, Polynomial.natDegree_C_mul hE4_pos.ne', h1, h2]
      have hkn : 4 * (k - 1) + (n - 4) * k = k * n - 4 := by
        zify [show 1 ≤ k by omega, show 4 ≤ n by omega, show 4 ≤ k * n by nlinarith]
        ring
      exact hkn
    rw [← hdeg_L, Polynomial.coeff_natDegree]
    rw [show L_poly = Polynomial.C (2 * E4) * p1 ^ 4 * p2 ^ (n - 4) from rfl,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow, hp1_lc, hp2_lc]
    positivity
  -- For EVERY `F : ℕ`, `(Q_at (F + 2) - Q_at F - L_poly).coeff (k * n - 4) = 0`!
  let c : Polynomial ℝ := (flatPoly G twist k).coeff (k * n - 4)
  let A : ℝ := L_poly.coeff (k * n - 4)
  have hflat_congr : ∀ {m1 m2 P1 P2 : ℕ} (h1 : 2 * P1 ≤ m1) (h2 : 2 * P2 ≤ m2),
      m1 = m2 → P1 = P2 →
      dpKCount G (flatCoverAt G twist htw_symm m1 P1 h1) k =
      dpKCount G (flatCoverAt G twist htw_symm m2 P2 h2) k := by
    rintro m1 m2 P1 P2 h1 h2 rfl rfl; rfl
  have hstep_c : ∀ F : ℕ, c.eval ((F : ℝ) + 2) - c.eval (F : ℝ) = A := by
    intro F
    have hkn5 : 5 ≤ k * n := by nlinarith
    have hcoeff_zero : (Q_at ((F : ℝ) + 2) - Q_at (F : ℝ) - L_poly).coeff (k * n - 4) = 0 := by
      apply poly_coeff_eq_zero_of_bound (Q_at ((F : ℝ) + 2) - Q_at (F : ℝ) - L_poly) (k * n - 5)
        (4 * tailConst G k) (by linarith [tailConst_nonneg G k]) _ (k * n - 4) (by omega)
      intro M
      let P := M + k
      let m := 2 * P + F + 2
      refine ⟨m, by omega, ?_⟩
      have hkm : k ≤ m := by omega
      have hP1 : 2 * (P + 1) ≤ m := by omega
      have hA_eq : (dpKCount G (flatCoverAt G twist htw_symm m P (by omega)) k : ℝ) =
          (Q_at ((F : ℝ) + 2)).eval (m : ℝ) := by
        have hm_eq : m = 2 * P + (F + 2) := by omega
        rw [hflat_congr (by omega) (by omega) hm_eq rfl,
            dpKCount_flatCoverAt_eq_eval G twist htw_symm k P (F + 2) (by omega)]
        simp [Q_at, hm_eq]
      have hB_eq : (dpKCount G (flatCoverAt G twist htw_symm m (P + 1) hP1) k : ℝ) =
          (Q_at (F : ℝ)).eval (m : ℝ) := by
        have hm_eq : m = 2 * (P + 1) + F := by omega
        rw [hflat_congr (by omega) (by omega) hm_eq rfl,
            dpKCount_flatCoverAt_eq_eval G twist htw_symm k (P + 1) F (by omega)]
        simp [Q_at, hm_eq]
      have hdiff := flat_step2_diff G twist htw_symm htw_tri (by omega) hk hkm hP1
      dsimp only at hdiff
      rw [hA_eq, hB_eq] at hdiff
      simp only [Polynomial.eval_sub, hL_eval m hkm]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hchoose_le : (m.choose k : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast choose_le_pow_self m k
      have hpow_le : ((m.choose k : ℝ) ^ n) ≤ (m : ℝ) ^ (k * n) := by
        calc ((m.choose k : ℝ) ^ n) ≤ ((m : ℝ) ^ k) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hchoose_le n
          _ = (m : ℝ) ^ (k * n) := by rw [← pow_mul]
      have hdiv_eq : ((m : ℝ) ^ (k * n)) / (m : ℝ) ^ 5 = (m : ℝ) ^ (k * n - 5) := by
        have hexp : k * n = (k * n - 5) + 5 := by omega
        conv_lhs => rw [hexp, pow_add]
        field_simp [hm_pos.ne']
      have htc := tailConst_nonneg G k
      calc |(Q_at ((F : ℝ) + 2)).eval (m : ℝ) - (Q_at (F : ℝ)).eval (m : ℝ) -
              2 * E4 * (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4)))|
          ≤ 4 * tailConst G k * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5 := hdiff
        _ ≤ 4 * tailConst G k * ((m : ℝ) ^ (k * n)) / (m : ℝ) ^ 5 := by gcongr
        _ = 4 * tailConst G k * (((m : ℝ) ^ (k * n)) / (m : ℝ) ^ 5) := by ring
        _ = 4 * tailConst G k * (m : ℝ) ^ (k * n - 5) := by rw [hdiv_eq]
    simp only [Polynomial.coeff_sub, Q_at, Polynomial.coeff_map, Polynomial.coe_evalRingHom] at hcoeff_zero
    linarith
  -- Since `c(F + 2) - c(F) = A` for all `F : ℕ`, the polynomial `g(F) = c(F) - (A / 2) * F` is constant!
  let g : Polynomial ℝ := c - Polynomial.C (A / 2) * Polynomial.X
  have hg_per : ∀ j : ℕ, g.eval ((2 * j : ℕ) : ℝ) = g.eval 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : g.eval (((2 * j : ℕ) : ℝ) + 2) = g.eval ((2 * j : ℕ) : ℝ) := by
        simp only [g, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        linarith [hstep_c (2 * j)]
      have hcast : ((2 * (j + 1) : ℕ) : ℝ) = ((2 * j : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hcast, hstep, ih]
  have hg_const : g = Polynomial.C (g.eval 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun j : ℕ => ((2 * j : ℕ) : ℝ)) := by
      intro i j h
      have := Nat.cast_injective (R := ℝ) h
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨j, rfl⟩
    change g.eval ((2 * j : ℕ) : ℝ) = (Polynomial.C (g.eval 0)).eval ((2 * j : ℕ) : ℝ)
    rw [Polynomial.eval_C]
    exact hg_per j
  have hg1 : g.eval 1 = g.eval 0 := by rw [hg_const]; simp
  have hc_ne : c.eval 1 ≠ c.eval 0 := by
    simp only [g, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one, mul_zero, sub_zero] at hg1
    linarith
  intro hEq
  have hcoef := congrArg (fun p : Polynomial ℝ => p.coeff (k * n - 4)) hEq
  simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at hcoef
  exact hc_ne hcoef

/-- **General $\mathbb{Z}_2$-Complex $k$-Fold Non-Eventual-Polynomiality Theorem**:
for ANY graph `G : FinGraph (Fin n)` (`n ≥ 5`) with an untwisted-triangle $\mathbb{Z}_2$-cocycle
`twist`, at least one essential chordless 4-cycle, and triangle-transport rigidity, the $k$-fold
DP color function `m ↦ dpKMin G m k` is NOT eventually polynomial for ANY $k \ge 1$! -/
theorem kfold_not_eventually_polynomial_of_Z2_complex {n : ℕ} (G : FinGraph (Fin n))
    (twist : Fin n → Fin n → Bool) (htw_symm : ∀ u v, twist u v = twist v u)
    (htw_tri : ∀ t ∈ dirTriangles G,
      xor (twist t.1 t.2.1) (xor (twist t.2.1 t.2.2) (twist t.1 t.2.2)) = false)
    (hn5 : 5 ≤ n) (hess : (essentialChordlessC4 G twist).Nonempty)
    (C_D : ℕ)
    (hrigid : ∀ (m : ℕ) (σ : Cover G m),
      ∃ (σ' : Cover G m),
        (∀ k, dpKCount G σ' k = dpKCount G σ k) ∧
        ∃ (Dirty : Finset (Fin m)) (τ : Equiv.Perm (Fin m)),
          Dirty.card ≤ C_D * triangleDefect G σ' ∧
          ColorInvariant σ' Dirty ∧
          (∀ a ∈ univ \ Dirty, τ (τ a) = a) ∧
          (∀ a ∈ univ \ Dirty, τ a ∈ univ \ Dirty) ∧
          (∀ e ∈ dirEdges G, ∀ a ∈ univ \ Dirty,
            σ'.perm e.1 e.2 a = if twist e.1 e.2 then τ a else a))
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ EventuallyPolynomial (fun m => (dpKMin G m k : ℝ)) := by
  let Q0 : Polynomial ℝ := (flatPoly G twist k).map (Polynomial.evalRingHom 0)
  let Q1 : Polynomial ℝ := (flatPoly G twist k).map (Polynomial.evalRingHom 1)
  have hQne : Q1 ≠ Q0 := flatPoly_at_one_ne_zero G twist htw_symm htw_tri hn5 hess hk
  -- Choose threshold `N0` so both non-flat elimination and flat step-2 monotonicity hold for all `m ≥ N0`.
  let N0 : ℕ := max k (max (Nat.ceil (2 * (C_D : ℝ) * tailConst G k) + 1)
    (Nat.ceil (4 * tailConst G k) + 1))
  -- Step A: For all `m ≥ N0`, `flatCoverAt G twist htw_symm m (m / 2) _` achieves `dpKMin G m k`!
  have hmin_at : ∀ m : ℕ, N0 ≤ m →
      dpKMin G m k = dpKCount G (flatCoverAt G twist htw_symm m (m / 2) (by omega)) k := by
    intro m hm
    have hkm : k ≤ m := (le_max_left _ _).trans hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk3_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_ge1
    have hk4_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk_ge1
    have hm_gt1 : 2 * (C_D : ℝ) * tailConst G k < (m : ℝ) := by
      have h1 : (Nat.ceil (2 * (C_D : ℝ) * tailConst G k) + 1 : ℕ) ≤ m :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hm
      have h2 : 2 * (C_D : ℝ) * tailConst G k ≤ (Nat.ceil (2 * (C_D : ℝ) * tailConst G k) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (2 * (C_D : ℝ) * tailConst G k) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hm_gt2 : 4 * tailConst G k < (m : ℝ) := by
      have h1 : (Nat.ceil (4 * tailConst G k) + 1 : ℕ) ≤ m :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hm
      have h2 : 4 * tailConst G k ≤ (Nat.ceil (4 * tailConst G k) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (4 * tailConst G k) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    apply le_antisymm (dpKMin_le G _ k)
    obtain ⟨σ, hσ⟩ := dpKMin_exists G m k
    rw [← hσ]
    obtain ⟨σ', hσ'_cnt, Dirty, τ, hDirty_le, hInv', hτ_invol, hτ_clean, hσ'_clean⟩ := hrigid m σ
    rw [← hσ'_cnt k]
    -- Build the flattened involution `τ_tilde` (`τ` on `univ \ Dirty`, identity on `Dirty`).
    let τ_tilde : Equiv.Perm (Fin m) :=
      { toFun := fun a => if a ∈ univ \ Dirty then τ a else a
        invFun := fun a => if a ∈ univ \ Dirty then τ a else a
        left_inv := fun a => by
          by_cases ha : a ∈ univ \ Dirty
          · simp [ha, hτ_clean a ha, hτ_invol a ha]
          · simp [ha]
        right_inv := fun a => by
          by_cases ha : a ∈ univ \ Dirty
          · simp [ha, hτ_clean a ha, hτ_invol a ha]
          · simp [ha] }
    have hτt_invol : ∀ a, τ_tilde (τ_tilde a) = a := τ_tilde.left_inv
    let σ_tilde : Cover G m := {
      perm := fun u v => if twist u v then τ_tilde else 1
      symm_inv := fun u v _ => by
        rw [htw_symm v u]
        cases twist u v
        · rfl
        · rfl
    }
    have hInv_tilde : ColorInvariant σ_tilde Dirty := by
      intro e _ a ha
      have hnot : a ∉ univ \ Dirty := fun h => (Finset.mem_sdiff.mp h).2 ha
      cases htw : twist e.1 e.2
      · simp [σ_tilde, htw, ha]
      · simp only [σ_tilde, htw, ↓reduceIte, τ_tilde, Equiv.coe_fn_mk, hnot]
        exact ha
    have hAgree : ∀ e ∈ dirEdges G, ∀ a ∈ univ \ Dirty, σ'.perm e.1 e.2 a = σ_tilde.perm e.1 e.2 a := by
      intro e he a ha
      rw [hσ'_clean e he a ha]
      cases htw : twist e.1 e.2
      · simp [σ_tilde, htw]
      · simp only [σ_tilde, htw, ↓reduceIte, τ_tilde, Equiv.coe_fn_mk, ha]
    have hdef_tilde : triangleDefect G σ_tilde = 0 :=
      triangleDefect_of_involution G twist htw_tri σ_tilde τ_tilde hτt_invol (fun _ _ => rfl)
    have hcd := clean_dirty_diff_bound G σ' σ_tilde (by omega) hk hkm Dirty hInv' hInv_tilde hAgree
    rw [hdef_tilde, Nat.cast_zero, sub_zero] at hcd
    have hlow := (abs_le.mp hcd).1
    have hD_le_r : (Dirty.card : ℝ) ≤ (C_D : ℝ) * (triangleDefect G σ' : ℝ) := by exact_mod_cast hDirty_le
    have htc := tailConst_nonneg G k
    have hnonflat : (dpKCount G σ_tilde k : ℝ) ≤ (dpKCount G σ' k : ℝ) := by
      have h1 : 2 * tailConst G k * (Dirty.card : ℝ) ≤ (triangleDefect G σ' : ℝ) * (m : ℝ) := by
        calc 2 * tailConst G k * (Dirty.card : ℝ)
            ≤ 2 * tailConst G k * ((C_D : ℝ) * (triangleDefect G σ' : ℝ)) := by gcongr
          _ = (2 * (C_D : ℝ) * tailConst G k) * (triangleDefect G σ' : ℝ) := by ring
          _ ≤ (m : ℝ) * (triangleDefect G σ' : ℝ) := by gcongr
          _ = (triangleDefect G σ' : ℝ) * (m : ℝ) := by ring
      have h2 : 2 * tailConst G k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 ≤
          (triangleDefect G σ' : ℝ) * (((k : ℝ) / (m : ℝ)) ^ 3 * ((m.choose k : ℝ) ^ n)) := by
        have h3 : (triangleDefect G σ' : ℝ) * (m : ℝ) ≤ (triangleDefect G σ' : ℝ) * ((k : ℝ) ^ 3 * (m : ℝ)) := by
          have hnn : 0 ≤ (triangleDefect G σ' : ℝ) * (m : ℝ) := by positivity
          nlinarith
        calc 2 * tailConst G k * (Dirty.card : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4
            ≤ (triangleDefect G σ' : ℝ) * (m : ℝ) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 := by gcongr
          _ ≤ (triangleDefect G σ' : ℝ) * ((k : ℝ) ^ 3 * (m : ℝ)) * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 4 := by gcongr
          _ = (triangleDefect G σ' : ℝ) * (((k : ℝ) / (m : ℝ)) ^ 3 * ((m.choose k : ℝ) ^ n)) := by
              field_simp [hm_pos.ne']
      linarith
    have hnonflat_nat : dpKCount G σ_tilde k ≤ dpKCount G σ' k := by exact_mod_cast hnonflat
    -- Relabel `σ_tilde` to `flatCoverAt G twist htw_symm m P hP`.
    obtain ⟨P, hP, hP_eq⟩ :=
      dpKCount_involution_eq_flatCoverAt G twist htw_symm σ_tilde τ_tilde hτt_invol (fun _ _ _ => rfl) k
    rw [hP_eq] at hnonflat_nat
    -- Step-2 monotonicity: for any `p` with `2 * (p + 1) ≤ m`, `flatCoverAt (p + 1) ≤ flatCoverAt p`.
    have hmono_step : ∀ p : ℕ, ∀ hp1 : 2 * (p + 1) ≤ m,
        dpKCount G (flatCoverAt G twist htw_symm m (p + 1) hp1) k ≤
        dpKCount G (flatCoverAt G twist htw_symm m p (by omega)) k := by
      intro p hp1
      have hst := flat_step2_diff G twist htw_symm htw_tri (by omega) hk hkm hp1
      have hlow_st := (abs_le.mp hst).1
      have hbinom4 : (((m - 1).choose (k - 1) : ℝ) ^ 4 * ((m.choose k : ℝ) ^ (n - 4))) =
          ((k : ℝ) / (m : ℝ)) ^ 4 * ((m.choose k : ℝ) ^ n) := by
        have h1 := mul_choose_sub_one_eq hk (show 1 ≤ m by omega)
        have h2 : ((m - 1).choose (k - 1) : ℝ) = ((k : ℝ) / (m : ℝ)) * (m.choose k : ℝ) := by
          rw [div_mul_eq_mul_div, eq_div_iff hm_pos.ne']; linarith
        rw [h2, mul_pow, mul_assoc, ← pow_add, show 4 + (n - 4) = n by omega]
      rw [hbinom4] at hlow_st
      have hE4_ge1 : (1 : ℝ) ≤ ((essentialChordlessC4 G twist).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hess
      have hgap : 4 * tailConst G k * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5 ≤
          2 * ((essentialChordlessC4 G twist).card : ℝ) *
            (((k : ℝ) / (m : ℝ)) ^ 4 * ((m.choose k : ℝ) ^ n)) := by
        have h1 : 4 * tailConst G k ≤ 2 * ((essentialChordlessC4 G twist).card : ℝ) * (k : ℝ) ^ 4 * (m : ℝ) := by
          have h2 : 1 ≤ 2 * ((essentialChordlessC4 G twist).card : ℝ) * (k : ℝ) ^ 4 := by nlinarith
          nlinarith
        calc 4 * tailConst G k * ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5
            ≤ (2 * ((essentialChordlessC4 G twist).card : ℝ) * (k : ℝ) ^ 4 * (m : ℝ)) *
                ((m.choose k : ℝ) ^ n) / (m : ℝ) ^ 5 := by gcongr
          _ = 2 * ((essentialChordlessC4 G twist).card : ℝ) *
                (((k : ℝ) / (m : ℝ)) ^ 4 * ((m.choose k : ℝ) ^ n)) := by
              field_simp [hm_pos.ne']
      have hle_real : (dpKCount G (flatCoverAt G twist htw_symm m (p + 1) hp1) k : ℝ) ≤
          (dpKCount G (flatCoverAt G twist htw_symm m p (by omega)) k : ℝ) := by linarith
      exact_mod_cast hle_real
    -- Telescope from `P` up to `m / 2`!
    have htelescope : ∀ d : ℕ, ∀ hd : 2 * (P + d) ≤ m,
        dpKCount G (flatCoverAt G twist htw_symm m (P + d) hd) k ≤
        dpKCount G (flatCoverAt G twist htw_symm m P hP) k := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact (hmono_step (P + d) (by omega)).trans (ih (by omega))
    have hP_le_half : P ≤ m / 2 := by omega
    have hfinal := htelescope (m / 2 - P) (by omega)
    have hidx : P + (m / 2 - P) = m / 2 := by omega
    have hcov_eq : flatCoverAt G twist htw_symm m (P + (m / 2 - P)) (by omega) =
        flatCoverAt G twist htw_symm m (m / 2) (by omega) := by
      congr 1
    rw [hcov_eq] at hfinal
    exact hfinal.trans hnonflat_nat
  -- Step B: Contradict `EventuallyPolynomial` by matching `Q0` on large even `m` and `Q1` on large odd `m`!
  rintro ⟨Poly, N1, hPoly⟩
  let M := max N0 N1
  have hflat_congr : ∀ {m1 m2 P1 P2 : ℕ} (h1 : 2 * P1 ≤ m1) (h2 : 2 * P2 ≤ m2),
      m1 = m2 → P1 = P2 →
      dpKCount G (flatCoverAt G twist htw_symm m1 P1 h1) k =
      dpKCount G (flatCoverAt G twist htw_symm m2 P2 h2) k := by
    rintro m1 m2 P1 P2 h1 h2 rfl rfl; rfl
  have hEven : ∀ j : ℕ, Poly.eval (((2 * (M + j) : ℕ) : ℝ)) = Q0.eval (((2 * (M + j) : ℕ) : ℝ)) := by
    intro j
    have hmN0 : N0 ≤ 2 * (M + j) := by omega
    have hmN1 : N1 ≤ 2 * (M + j) := by omega
    rw [← hPoly (2 * (M + j)) hmN1]
    dsimp only
    have hc := hflat_congr (m1 := 2 * (M + j)) (m2 := 2 * (M + j) + 0)
      (P1 := (2 * (M + j)) / 2) (P2 := M + j) (by omega) (by omega) (by omega) (by omega)
    rw [hmin_at (2 * (M + j)) hmN0, hc,
        dpKCount_flatCoverAt_eq_eval G twist htw_symm k (M + j) 0 (by omega)]
    simp [Q0]
  have hOdd : ∀ j : ℕ, Poly.eval (((2 * (M + j) + 1 : ℕ) : ℝ)) = Q1.eval (((2 * (M + j) + 1 : ℕ) : ℝ)) := by
    intro j
    have hmN0 : N0 ≤ 2 * (M + j) + 1 := by omega
    have hmN1 : N1 ≤ 2 * (M + j) + 1 := by omega
    rw [← hPoly (2 * (M + j) + 1) hmN1]
    dsimp only
    have hc := hflat_congr (m1 := 2 * (M + j) + 1) (m2 := 2 * (M + j) + 1)
      (P1 := (2 * (M + j) + 1) / 2) (P2 := M + j) (by omega) (by omega) rfl (by omega)
    rw [hmin_at (2 * (M + j) + 1) hmN0, hc,
        dpKCount_flatCoverAt_eq_eval G twist htw_symm k (M + j) 1 (by omega)]
    simp [Q1]
  have hEq0 : Poly = Q0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun j : ℕ => ((2 * (M + j) : ℕ) : ℝ)) := by
      intro i j h; have := Nat.cast_injective (R := ℝ) h; omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨j, rfl⟩; exact hEven j
  have hEq1 : Poly = Q1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun j : ℕ => ((2 * (M + j) + 1 : ℕ) : ℝ)) := by
      intro i j h; have := Nat.cast_injective (R := ℝ) h; omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨j, rfl⟩; exact hOdd j
  exact hQne (hEq1.symm.trans hEq0)

/-! ## Section 7B: Unconditional Instantiation on the 20-Vertex Projective 4-Cube `G20`

We instantiate `kfold_not_eventually_polynomial_of_Z2_complex` unconditionally on the
explicit 20-vertex, 64-edge, 48-triangle projective 4-cube graph `G20` (with $\pi_1(X(G_{20})) \cong \mathbb{Z}_2$
and 84 essential chordless 4-cycles, including the explicit cycle `0 - 1 - 3 - 4 - 0`).
All finite combinatorial verifications use pure kernel-evaluated `Bool` predicates (`rfl`,
zero `native_decide`, zero `Classical.propDecidable` overhead). -/

/-- The 64 undirected edges `(u, v, twist)` (`u < v`) of the 20-vertex projective 4-cube `G20`. -/
def g20Edges : List (Fin 20 × Fin 20 × Bool) :=
  [(0, 1, false), (0, 2, false), (0, 4, false), (0, 7, true),
   (0, 8, false), (0, 10, false), (0, 12, false), (0, 14, false),
   (0, 16, false), (0, 18, false), (1, 3, false), (1, 5, false),
   (1, 6, true), (1, 8, false), (1, 10, false), (1, 12, false),
   (1, 15, false), (1, 17, false), (1, 19, false), (2, 3, false),
   (2, 5, true), (2, 6, false), (2, 8, false), (2, 11, false),
   (2, 13, false), (2, 14, false), (2, 16, false), (2, 19, true),
   (3, 4, true), (3, 7, false), (3, 8, false), (3, 11, false),
   (3, 13, false), (3, 15, false), (3, 17, false), (3, 18, true),
   (4, 5, false), (4, 6, false), (4, 9, false), (4, 10, false),
   (4, 13, true), (4, 14, false), (4, 17, true), (4, 18, false),
   (5, 7, false), (5, 9, false), (5, 10, false), (5, 13, true),
   (5, 15, false), (5, 16, true), (5, 19, false), (6, 7, false),
   (6, 9, false), (6, 11, false), (6, 12, true), (6, 14, false),
   (6, 17, true), (6, 19, true), (7, 9, false), (7, 11, false),
   (7, 12, true), (7, 15, false), (7, 16, true), (7, 18, true)]

/-- Adjacency-list representation `(neighbor, twist)` of `G20` for fast $O(\deg)$ kernel evaluation. -/
def g20Nbrs (u : Fin 20) : List (Fin 20 × Bool) :=
  match u.val with
  | 0 => [(1, false), (2, false), (4, false), (7, true), (8, false), (10, false), (12, false), (14, false), (16, false), (18, false)]
  | 1 => [(0, false), (3, false), (5, false), (6, true), (8, false), (10, false), (12, false), (15, false), (17, false), (19, false)]
  | 2 => [(0, false), (3, false), (5, true), (6, false), (8, false), (11, false), (13, false), (14, false), (16, false), (19, true)]
  | 3 => [(1, false), (2, false), (4, true), (7, false), (8, false), (11, false), (13, false), (15, false), (17, false), (18, true)]
  | 4 => [(0, false), (3, true), (5, false), (6, false), (9, false), (10, false), (13, true), (14, false), (17, true), (18, false)]
  | 5 => [(1, false), (2, true), (4, false), (7, false), (9, false), (10, false), (13, true), (15, false), (16, true), (19, false)]
  | 6 => [(1, true), (2, false), (4, false), (7, false), (9, false), (11, false), (12, true), (14, false), (17, true), (19, true)]
  | 7 => [(0, true), (3, false), (5, false), (6, false), (9, false), (11, false), (12, true), (15, false), (16, true), (18, true)]
  | 8 => [(0, false), (1, false), (2, false), (3, false)]
  | 9 => [(4, false), (5, false), (6, false), (7, false)]
  | 10 => [(0, false), (1, false), (4, false), (5, false)]
  | 11 => [(2, false), (3, false), (6, false), (7, false)]
  | 12 => [(0, false), (1, false), (6, true), (7, true)]
  | 13 => [(2, false), (3, false), (4, true), (5, true)]
  | 14 => [(0, false), (2, false), (4, false), (6, false)]
  | 15 => [(1, false), (3, false), (5, false), (7, false)]
  | 16 => [(0, false), (2, false), (5, true), (7, true)]
  | 17 => [(1, false), (3, false), (4, true), (6, true)]
  | 18 => [(0, false), (3, true), (4, false), (7, true)]
  | _ => [(1, false), (2, true), (5, false), (6, true)]

/-- Boolean adjacency predicate of `G20`. -/
def g20AdjBool (u v : Fin 20) : Bool :=
  (g20Nbrs u).any fun p => p.1 == v

/-- Boolean $\mathbb{Z}_2$-cocycle `twist` of `G20`. -/
def g20Twist (u v : Fin 20) : Bool :=
  (g20Nbrs u).any fun p => p.1 == v && p.2

/-- Pure-Bool verification of symmetry, irreflexivity, consistency with `g20Edges`, and triangle untwistedness. -/
def g20CheckBasicBool : Bool :=
  (List.finRange 20).all (fun u =>
    !g20AdjBool u u &&
    (List.finRange 20).all fun v =>
      (g20AdjBool u v == g20AdjBool v u) &&
      (g20Twist u v == g20Twist v u) &&
      (!(decide (u.val < v.val) && g20AdjBool u v) ||
        g20Edges.any fun e => e.1 == u && e.2.1 == v))

lemma g20CheckBasicBool_eq_true : g20CheckBasicBool = true := rfl

lemma g20AdjBool_symm (u v : Fin 20) : g20AdjBool u v = g20AdjBool v u := by
  have h1 := List.all_eq_true.mp g20CheckBasicBool_eq_true u (List.mem_finRange u)
  simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 v (List.mem_finRange v)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact h2.1.1

lemma g20AdjBool_loopless (u : Fin 20) : g20AdjBool u u = false := by
  have h1 := List.all_eq_true.mp g20CheckBasicBool_eq_true u (List.mem_finRange u)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact h1.1

lemma g20Twist_symm (u v : Fin 20) : g20Twist u v = g20Twist v u := by
  have h1 := List.all_eq_true.mp g20CheckBasicBool_eq_true u (List.mem_finRange u)
  simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 v (List.mem_finRange v)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact h2.1.2

lemma g20_lt_adj_mem_edges {u v : Fin 20} (hlt : u < v) (hadj : g20AdjBool u v = true) :
    ∃ tw : Bool, (u, v, tw) ∈ g20Edges := by
  have h1 := List.all_eq_true.mp g20CheckBasicBool_eq_true u (List.mem_finRange u)
  simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 v (List.mem_finRange v)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, not_lt] at h2
  have hnotlt : ¬ (v.val ≤ u.val) := not_le.mpr hlt
  have hmem : g20Edges.any (fun e => e.1 == u && e.2.1 == v) = true := by
    rcases h2.2 with (hbad | hbad) | hok
    · exact absurd hbad hnotlt
    · rw [hadj] at hbad; exact absurd hbad.symm Bool.false_ne_true
    · exact hok
  rcases List.any_eq_true.mp hmem with ⟨⟨u', v', tw⟩, hmemE, hEq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  exact ⟨tw, hmemE⟩

/-- The explicit 20-vertex, 64-edge projective 4-cube graph `G20`. -/
def G20 : FinGraph (Fin 20) where
  Adj u v := g20AdjBool u v = true
  symm _ _ h := by rwa [g20AdjBool_symm]
  loopless u h := by rw [g20AdjBool_loopless u] at h; exact Bool.false_ne_true h

/-- Pure-Bool check that all 48 triangles of `G20` are untwisted for `g20Twist`. -/
def g20CheckTrianglesBool : Bool :=
  g20Edges.all fun e =>
    (g20Nbrs e.2.1).all fun p =>
      if decide (e.2.1.val < p.1.val) && g20AdjBool e.1 p.1 then
        !(xor (g20Twist e.1 e.2.1) (xor (g20Twist e.2.1 p.1) (g20Twist e.1 p.1)))
      else true

lemma g20CheckTrianglesBool_eq_true : g20CheckTrianglesBool = true := rfl

lemma g20_triangles_untwisted :
    ∀ t ∈ dirTriangles G20,
      xor (g20Twist t.1 t.2.1) (xor (g20Twist t.2.1 t.2.2) (g20Twist t.1 t.2.2)) = false := by
  rintro ⟨u, v, w⟩ ht
  obtain ⟨_, huv, hvw, hadj_uv, hadj_vw, hadj_uw⟩ := mem_filter.mp ht
  obtain ⟨tw, he_mem⟩ := g20_lt_adj_mem_edges huv hadj_uv
  have h1 := List.all_eq_true.mp g20CheckTrianglesBool_eq_true (u, v, tw) he_mem
  -- `w` appears in `g20Nbrs v` because `g20AdjBool v w = true`.
  rcases List.any_eq_true.mp hadj_vw with ⟨p, hp_mem, hp_eq⟩
  simp only [beq_iff_eq] at hp_eq
  have h2 := List.all_eq_true.mp h1 p hp_mem
  rw [hp_eq] at h2
  have hcond : (decide (v.val < w.val) && g20AdjBool u w) = true := by
    have hvw' : v.val < w.val := hvw
    have huw' : g20AdjBool u w = true := hadj_uw
    rw [decide_eq_true hvw', huw']; rfl
  rw [hcond] at h2
  simpa [Bool.not_eq_true'] using h2

/-- `G20` has at least one essential chordless 4-cycle: `0 - 1 - 3 - 4 - 0`. -/
lemma g20_essentialC4_nonempty : (essentialChordlessC4 G20 g20Twist).Nonempty := by
  let v : Fin 4 → Fin 20 := ![0, 1, 3, 4]
  let F₀ : Finset (DirEdge 20) :=
    {mkDir (v 0) (v 1), mkDir (v 1) (v 2), mkDir (v 2) (v 3), mkDir (v 3) (v 0)}
  refine ⟨F₀, mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, v, ?_, rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro e he
    simp only [F₀, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      exact mem_dirEdges_iff.mpr ⟨by decide, rfl⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v]
  · intro i
    fin_cases i <;> rfl
  · change ¬ (g20AdjBool 0 3 = true)
    decide
  · change ¬ (g20AdjBool 1 4 = true)
    decide
  · rfl

/-- The 19 untwisted spanning-tree edges of `G20` rooted at vertex `0`. -/
def g20TreeEdges : List (Fin 20 × Fin 20) :=
  [(0, 1), (0, 2), (0, 4), (0, 8), (0, 10), (0, 12), (0, 14), (0, 16), (0, 18),
   (1, 3), (1, 5), (1, 15), (1, 17), (1, 19),
   (2, 6), (2, 11), (2, 13),
   (3, 7), (4, 9)]

/-- Explicit spanning-tree gauge transformation trivializing all 19 edges of `g20TreeEdges`. -/
def g20TreeGauge {m : ℕ} (σ : Cover G20 m) (v : Fin 20) : Equiv.Perm (Fin m) :=
  match v.val with
  | 0 => 1
  | 1 => σ.perm 0 1
  | 2 => σ.perm 0 2
  | 3 => σ.perm 1 3 * σ.perm 0 1
  | 4 => σ.perm 0 4
  | 5 => σ.perm 1 5 * σ.perm 0 1
  | 6 => σ.perm 2 6 * σ.perm 0 2
  | 7 => σ.perm 3 7 * (σ.perm 1 3 * σ.perm 0 1)
  | 8 => σ.perm 0 8
  | 9 => σ.perm 4 9 * σ.perm 0 4
  | 10 => σ.perm 0 10
  | 11 => σ.perm 2 11 * σ.perm 0 2
  | 12 => σ.perm 0 12
  | 13 => σ.perm 2 13 * σ.perm 0 2
  | 14 => σ.perm 0 14
  | 15 => σ.perm 1 15 * σ.perm 0 1
  | 16 => σ.perm 0 16
  | 17 => σ.perm 1 17 * σ.perm 0 1
  | 18 => σ.perm 0 18
  | _ => σ.perm 1 19 * σ.perm 0 1

lemma g20TreeGauge_trivial {m : ℕ} (σ : Cover G20 m) :
    ∀ e ∈ g20TreeEdges, (gaugeTransform σ (g20TreeGauge σ)).perm e.1 e.2 = 1 ∧ g20Twist e.1 e.2 = false := by
  intro e he
  simp only [g20TreeEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [gaugeTransform, g20TreeGauge, mul_assoc, ← Equiv.Perm.inv_def], rfl⟩

/-- Canonical triangle-transport fact on `G20`: for a clean color `a`, edge `(u, v)` maps
`val a p` (`a` if `p = false`, `τ a` if `p = true`) to `val a (xor p (g20Twist u v))`. -/
def G20EdgeFact {m : ℕ} (σ' : Cover G20 m) (τ : Equiv.Perm (Fin m)) (a : Fin m)
    (u v : Fin 20) (p : Bool) : Prop :=
  σ'.perm u v (if p then τ a else a) = (if xor p (g20Twist u v) then τ a else a)

/-- The 89-step triangle-transport deduction certificate `(rule, u, v, w, p)` for `G20`. -/
def g20Steps : List (Fin 3 × Fin 20 × Fin 20 × Fin 20 × Bool) :=
  [(1, 0, 1, 8, false), (1, 0, 1, 8, true), (1, 0, 1, 10, false), (1, 0, 1, 10, true),
   (1, 0, 1, 12, false), (1, 0, 1, 12, true), (1, 0, 2, 8, false), (1, 0, 2, 8, true),
   (1, 0, 2, 14, false), (1, 0, 2, 14, true), (1, 0, 2, 16, false), (1, 0, 2, 16, true),
   (1, 0, 4, 10, false), (1, 0, 4, 10, true), (1, 0, 4, 14, false), (1, 0, 4, 14, true),
   (1, 0, 4, 18, false), (1, 0, 4, 18, true), (1, 0, 7, 12, false), (1, 0, 7, 16, false),
   (1, 0, 7, 18, false), (1, 1, 3, 8, false), (1, 1, 3, 8, true), (1, 1, 3, 15, false),
   (1, 1, 3, 15, true), (1, 1, 3, 17, false), (1, 1, 3, 17, true), (1, 1, 5, 10, false),
   (1, 1, 5, 10, true), (1, 1, 5, 15, false), (1, 1, 5, 15, true), (1, 1, 5, 19, false),
   (1, 1, 5, 19, true), (2, 2, 3, 8, false), (2, 2, 3, 8, true), (1, 2, 3, 11, false),
   (1, 2, 3, 11, true), (1, 2, 3, 13, false), (1, 2, 3, 13, true), (1, 2, 6, 11, false),
   (1, 2, 6, 11, true), (1, 2, 6, 14, false), (1, 2, 6, 14, true), (1, 3, 7, 11, false),
   (1, 3, 7, 11, true), (1, 3, 7, 15, false), (1, 3, 7, 15, true), (0, 3, 7, 18, true),
   (2, 4, 5, 10, false), (2, 4, 5, 10, true), (2, 4, 6, 14, false), (2, 4, 6, 14, true),
   (2, 5, 7, 15, false), (2, 5, 7, 15, true), (0, 5, 7, 16, true), (2, 6, 7, 11, false),
   (2, 6, 7, 11, true), (0, 6, 7, 12, true), (2, 1, 6, 12, false), (1, 1, 6, 17, false),
   (1, 1, 6, 19, false), (2, 2, 5, 16, false), (0, 2, 5, 19, false), (1, 2, 6, 19, false),
   (0, 2, 6, 19, true), (2, 3, 4, 18, true), (1, 4, 5, 9, false), (1, 4, 5, 9, true),
   (1, 4, 6, 9, false), (1, 4, 6, 9, true), (0, 4, 6, 17, true), (1, 5, 7, 9, false),
   (1, 5, 7, 9, true), (2, 1, 6, 19, true), (1, 2, 5, 13, false), (2, 2, 5, 19, true),
   (1, 3, 4, 13, true), (2, 3, 4, 17, false), (1, 3, 4, 17, true), (0, 3, 4, 18, false),
   (1, 3, 7, 18, false), (1, 4, 5, 13, false), (0, 4, 5, 13, true), (1, 4, 6, 17, false),
   (2, 0, 7, 18, true), (1, 1, 6, 12, true), (1, 2, 5, 16, true), (1, 5, 7, 16, false),
   (1, 6, 7, 12, false)]

/-- Seed facts: all 19 tree edges at both phases, plus the generator edge `(0, 7)` at `false`. -/
def g20InitFacts : List (Fin 20 × Fin 20 × Bool) :=
  (g20TreeEdges.flatMap fun e => [(e.1, e.2, false), (e.1, e.2, true)]) ++ [(0, 7, false)]

/-- Pure-Bool membership helper on `List (Fin 20 × Fin 20 × Bool)`. -/
def g20HasFact (known : List (Fin 20 × Fin 20 × Bool)) (f : Fin 20 × Fin 20 × Bool) : Bool :=
  known.any fun x => x == f

/-- Check one triangle-transport deduction step and prepend the deduced fact. -/
def g20CheckStep (known : List (Fin 20 × Fin 20 × Bool))
    (st : Fin 3 × Fin 20 × Fin 20 × Fin 20 × Bool) : Option (List (Fin 20 × Fin 20 × Bool)) :=
  let (rule, u, v, w, p) := st
  if decide (u.val < v.val) && decide (v.val < w.val) &&
      g20AdjBool u v && g20AdjBool v w && g20AdjBool u w then
    let q := xor p (g20Twist u v)
    match rule.val with
    | 0 => if g20HasFact known (u, v, p) && g20HasFact known (v, w, q) then some ((u, w, p) :: known) else none
    | 1 => if g20HasFact known (u, v, p) && g20HasFact known (u, w, p) then some ((v, w, q) :: known) else none
    | _ => if g20HasFact known (v, w, q) && g20HasFact known (u, w, p) then some ((u, v, p) :: known) else none
  else none

/-- Run a sequence of deduction steps starting from `known`. -/
def g20RunCert (known : List (Fin 20 × Fin 20 × Bool)) :
    List (Fin 3 × Fin 20 × Fin 20 × Fin 20 × Bool) → Option (List (Fin 20 × Fin 20 × Bool))
  | [] => some known
  | st :: rest =>
      match g20CheckStep known st with
      | none => none
      | some known' => g20RunCert known' rest

/-- Pure-Bool verification that the 89-step certificate deduces BOTH phases of ALL 64 edges of `G20`. -/
def g20CheckCertBool : Bool :=
  match g20RunCert g20InitFacts g20Steps with
  | none => false
  | some final =>
      g20Edges.all fun e =>
        g20HasFact final (e.1, e.2.1, false) && g20HasFact final (e.1, e.2.1, true)

lemma g20CheckCertBool_eq_true : g20CheckCertBool = true := rfl

lemma g20HasFact_mem {known : List (Fin 20 × Fin 20 × Bool)} {f : Fin 20 × Fin 20 × Bool}
    (h : g20HasFact known f = true) : f ∈ known := by
  rcases List.any_eq_true.mp h with ⟨x, hx, hEq⟩
  rw [beq_iff_eq] at hEq
  exact hEq ▸ hx

lemma g20CheckStep_sound {m : ℕ} (σ' : Cover G20 m) (τ : Equiv.Perm (Fin m)) (a : Fin m)
    (htri : ∀ t ∈ dirTriangles G20, triOk σ' t a ∧ triOk σ' t (τ a))
    {known known' : List (Fin 20 × Fin 20 × Bool)}
    {st : Fin 3 × Fin 20 × Fin 20 × Fin 20 × Bool}
    (hknown : ∀ f ∈ known, G20EdgeFact σ' τ a f.1 f.2.1 f.2.2)
    (hstep : g20CheckStep known st = some known') :
    ∀ f ∈ known', G20EdgeFact σ' τ a f.1 f.2.1 f.2.2 := by
  rcases st with ⟨rule, u, v, w, p⟩
  unfold g20CheckStep at hstep
  dsimp only at hstep
  by_cases hcond : (decide (u.val < v.val) && decide (v.val < w.val) &&
      g20AdjBool u v && g20AdjBool v w && g20AdjBool u w) = true
  · rw [ite_eq_left hcond] at hstep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨huv, hvw⟩, hadj_uv⟩, hadj_vw⟩, hadj_uw⟩ := hcond
    have ht_mem : (u, v, w) ∈ dirTriangles G20 :=
      mem_filter.mpr ⟨mem_univ _, huv, hvw, hadj_uv, hadj_vw, hadj_uw⟩
    have hok : triOk σ' (u, v, w) (if p then τ a else a) := by
      cases p
      · exact (htri _ ht_mem).1
      · exact (htri _ ht_mem).2
    have htw_tri := g20_triangles_untwisted (u, v, w) ht_mem
    have hxor_eq : xor (xor p (g20Twist u v)) (g20Twist v w) = xor p (g20Twist u w) := by
      have haux : ∀ x y z w' : Bool, xor y (xor z w') = false → xor (xor x y) z = xor x w' := by decide
      exact haux p _ _ _ htw_tri
    set q := xor p (g20Twist u v)
    fin_cases rule
    · -- Rule 0: `(u, v, p)` and `(v, w, q)` → `(u, w, p)`.
      dsimp only at hstep
      by_cases hpre : (g20HasFact known (u, v, p) && g20HasFact known (v, w, q)) = true
      · rw [ite_eq_left hpre] at hstep
        simp only [Option.some.injEq] at hstep
        subst hstep
        simp only [Bool.and_eq_true] at hpre
        have h1 := hknown _ (g20HasFact_mem hpre.1)
        have h2 := hknown _ (g20HasFact_mem hpre.2)
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hmem
        · unfold G20EdgeFact at h1 h2 ⊢
          unfold triOk at hok
          rw [← hok, h1, h2, hxor_eq]
        · exact hknown f hmem
      · simp [hpre] at hstep
    · -- Rule 1: `(u, v, p)` and `(u, w, p)` → `(v, w, q)`.
      dsimp only at hstep
      by_cases hpre : (g20HasFact known (u, v, p) && g20HasFact known (u, w, p)) = true
      · rw [ite_eq_left hpre] at hstep
        simp only [Option.some.injEq] at hstep
        subst hstep
        simp only [Bool.and_eq_true] at hpre
        have h1 := hknown _ (g20HasFact_mem hpre.1)
        have h2 := hknown _ (g20HasFact_mem hpre.2)
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hmem
        · unfold G20EdgeFact at h1 h2 ⊢
          unfold triOk at hok
          rw [← h1, hok, h2, hxor_eq]
        · exact hknown f hmem
      · simp [hpre] at hstep
    · -- Rule 2: `(v, w, q)` and `(u, w, p)` → `(u, v, p)`.
      dsimp only at hstep
      by_cases hpre : (g20HasFact known (v, w, q) && g20HasFact known (u, w, p)) = true
      · rw [ite_eq_left hpre] at hstep
        simp only [Option.some.injEq] at hstep
        subst hstep
        simp only [Bool.and_eq_true] at hpre
        have h1 := hknown _ (g20HasFact_mem hpre.1)
        have h2 := hknown _ (g20HasFact_mem hpre.2)
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hmem
        · unfold G20EdgeFact at h1 h2 ⊢
          unfold triOk at hok
          apply (σ'.perm v w).injective
          rw [hok, h2, ← hxor_eq, ← h1]
        · exact hknown f hmem
      · simp [hpre] at hstep
  · rw [ite_eq_right hcond] at hstep; simp at hstep

lemma g20RunCert_sound {m : ℕ} (σ' : Cover G20 m) (τ : Equiv.Perm (Fin m)) (a : Fin m)
    (htri : ∀ t ∈ dirTriangles G20, triOk σ' t a ∧ triOk σ' t (τ a))
    (steps : List (Fin 3 × Fin 20 × Fin 20 × Fin 20 × Bool)) :
    ∀ {known final : List (Fin 20 × Fin 20 × Bool)},
      (∀ f ∈ known, G20EdgeFact σ' τ a f.1 f.2.1 f.2.2) →
      g20RunCert known steps = some final →
      ∀ f ∈ final, G20EdgeFact σ' τ a f.1 f.2.1 f.2.2 := by
  induction steps with
  | nil =>
      intro known final hknown hrun
      simp only [g20RunCert, Option.some.injEq] at hrun
      exact hrun ▸ hknown
  | cons st rest ih =>
      intro known final hknown hrun
      simp only [g20RunCert] at hrun
      cases hst : g20CheckStep known st with
      | none => simp [hst] at hrun
      | some known' =>
          rw [hst] at hrun
          exact ih (g20CheckStep_sound σ' τ a htri hknown hst) hrun

/-- **Triangle-Transport Rigidity for `G20`** (with sharp constant `C_D = 2`):
after fixing the 19-edge spanning tree `g20TreeGauge σ`, every cover `σ` of `G20` is gauge-equivalent
to a cover `σ'` agreeing with the `g20Twist`-twisted involution `τ = σ'.perm 0 7` outside a
`σ'`-invariant dirty set of size at most `2 * triangleDefect G20 σ'`. -/
theorem g20_triangle_rigidity (m : ℕ) (σ : Cover G20 m) :
    ∃ (σ' : Cover G20 m),
      (∀ k, dpKCount G20 σ' k = dpKCount G20 σ k) ∧
      ∃ (Dirty : Finset (Fin m)) (τ : Equiv.Perm (Fin m)),
        Dirty.card ≤ 2 * triangleDefect G20 σ' ∧
        ColorInvariant σ' Dirty ∧
        (∀ a ∈ univ \ Dirty, τ (τ a) = a) ∧
        (∀ a ∈ univ \ Dirty, τ a ∈ univ \ Dirty) ∧
        (∀ e ∈ dirEdges G20, ∀ a ∈ univ \ Dirty,
          σ'.perm e.1 e.2 a = if g20Twist e.1 e.2 then τ a else a) := by
  let σ' : Cover G20 m := gaugeTransform σ (g20TreeGauge σ)
  let τ : Equiv.Perm (Fin m) := σ'.perm 0 7
  let Bad0 : Finset (Fin m) := univ.filter fun x => ∃ t ∈ dirTriangles G20, ¬ triOk σ' t x
  let Dirty : Finset (Fin m) := Bad0 ∪ Bad0.image τ.symm
  -- Common clean-transport engine: for every `a ∈ univ \ Dirty`, ALL 128 canonical `G20EdgeFact`s hold!
  have hclean_facts : ∀ a ∈ univ \ Dirty,
      ∀ e ∈ g20Edges, G20EdgeFact σ' τ a e.1 e.2.1 false ∧ G20EdgeFact σ' τ a e.1 e.2.1 true := by
    intro a ha
    have haNotD : a ∉ Dirty := (Finset.mem_sdiff.mp ha).2
    have haNotB : a ∉ Bad0 := fun h => haNotD (mem_union_left _ h)
    have hτaNotB : τ a ∉ Bad0 := fun h => by
      apply haNotD
      refine mem_union_right _ (mem_image.mpr ⟨τ a, h, τ.symm_apply_apply a⟩)
    have htri : ∀ t ∈ dirTriangles G20, triOk σ' t a ∧ triOk σ' t (τ a) := by
      intro t ht
      constructor
      · by_contra hnot; exact haNotB (mem_filter.mpr ⟨mem_univ _, t, ht, hnot⟩)
      · by_contra hnot; exact hτaNotB (mem_filter.mpr ⟨mem_univ _, t, ht, hnot⟩)
    have hinit : ∀ f ∈ g20InitFacts, G20EdgeFact σ' τ a f.1 f.2.1 f.2.2 := by
      intro f hf
      simp only [g20InitFacts, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with ⟨e, heT, rfl | rfl⟩ | rfl
      · obtain ⟨hperm, htw⟩ := g20TreeGauge_trivial σ e heT
        simp [G20EdgeFact, σ', hperm, htw]
      · obtain ⟨hperm, htw⟩ := g20TreeGauge_trivial σ e heT
        simp [G20EdgeFact, σ', hperm, htw]
      · have htw07 : g20Twist 0 7 = true := rfl
        simp [G20EdgeFact, τ, htw07]
    have hcert := g20CheckCertBool_eq_true
    unfold g20CheckCertBool at hcert
    cases hrun : g20RunCert g20InitFacts g20Steps with
    | none => rw [hrun] at hcert; exact absurd hcert Bool.false_ne_true
    | some final =>
        rw [hrun] at hcert
        have hall := g20RunCert_sound σ' τ a htri g20Steps hinit hrun
        intro e heE
        have he_ok := List.all_eq_true.mp hcert e heE
        simp only [Bool.and_eq_true] at he_ok
        exact ⟨hall _ (g20HasFact_mem he_ok.1), hall _ (g20HasFact_mem he_ok.2)⟩
  have hτ_invol : ∀ a ∈ univ \ Dirty, τ (τ a) = a := by
    intro a ha
    have h07_mem : ((0 : Fin 20), (7 : Fin 20), true) ∈ g20Edges := by decide
    have hf := (hclean_facts a ha _ h07_mem).2
    have htw07 : g20Twist 0 7 = true := rfl
    simpa [G20EdgeFact, τ, htw07] using hf
  have hτ_clean : ∀ a ∈ univ \ Dirty, τ a ∈ univ \ Dirty := by
    intro a ha
    have haNotD : a ∉ Dirty := (Finset.mem_sdiff.mp ha).2
    have haNotB : a ∉ Bad0 := fun h => haNotD (mem_union_left _ h)
    have hτaNotB : τ a ∉ Bad0 := fun h =>
      haNotD (mem_union_right _ (mem_image.mpr ⟨τ a, h, τ.symm_apply_apply a⟩))
    refine Finset.mem_sdiff.mpr ⟨mem_univ _, fun hD => ?_⟩
    rcases mem_union.mp hD with h1 | h2
    · exact hτaNotB h1
    · rcases mem_image.mp h2 with ⟨y, hyB, hyEq⟩
      have hy_eq : y = τ (τ a) := by
        have := congrArg τ hyEq
        simpa using this
      rw [hτ_invol a ha] at hy_eq
      exact haNotB (hy_eq ▸ hyB)
  have hσ'_clean : ∀ e ∈ dirEdges G20, ∀ a ∈ univ \ Dirty,
      σ'.perm e.1 e.2 a = if g20Twist e.1 e.2 then τ a else a := by
    intro e he a ha
    obtain ⟨hlt, hadj⟩ := mem_dirEdges_iff.mp he
    obtain ⟨tw, he_mem⟩ := g20_lt_adj_mem_edges hlt hadj
    have hf := (hclean_facts a ha (e.1, e.2, tw) he_mem).1
    simpa [G20EdgeFact] using hf
  have hInvDirty : ColorInvariant σ' Dirty := by
    have hInvClean : ColorInvariant σ' (univ \ Dirty) := by
      intro e he a ha
      rw [hσ'_clean e he a ha]
      cases g20Twist e.1 e.2
      · exact ha
      · exact hτ_clean a ha
    have hcompl := colorInvariant_compl σ' hInvClean
    have hsdiff : univ \ (univ \ Dirty) = Dirty := by ext x; simp
    rwa [hsdiff] at hcompl
  have hDirty_bound : Dirty.card ≤ 2 * triangleDefect G20 σ' := by
    have hBad0_le : Bad0.card ≤ triangleDefect G20 σ' := by
      unfold triangleDefect
      have hswap : (∑ t ∈ dirTriangles G20, (univ.filter fun x => ¬ triOk σ' t x).card) =
          ∑ x : Fin m, (dirTriangles G20 |>.filter fun t => ¬ triOk σ' t x).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc Bad0.card = ∑ _x ∈ Bad0, 1 := by simp
        _ ≤ ∑ x ∈ Bad0, (dirTriangles G20 |>.filter fun t => ¬ triOk σ' t x).card := by
            refine Finset.sum_le_sum fun x hx => ?_
            obtain ⟨_, t, ht, hnot⟩ := mem_filter.mp hx
            exact Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hnot⟩⟩
        _ ≤ ∑ x : Fin m, (dirTriangles G20 |>.filter fun t => ¬ triOk σ' t x).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hDirty_le : Dirty.card ≤ 2 * Bad0.card := by
      calc Dirty.card ≤ Bad0.card + (Bad0.image τ.symm).card := Finset.card_union_le _ _
        _ ≤ Bad0.card + Bad0.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * Bad0.card := by omega
    omega
  exact ⟨σ', fun k => dpKCount_gaugeTransform G20 σ (g20TreeGauge σ) k, Dirty, τ,
    hDirty_bound, hInvDirty, hτ_invol, hτ_clean, hσ'_clean⟩

/-- **Master Theorem 3 ($k$-Fold Kaul-Mudrock Q7 Disproof for ALL $k \ge 1$)**:
for EVERY multiplicity $k \ge 1$, the $k$-fold DP color function `m ↦ dpKMin G20 m k`
of the 20-vertex projective 4-cube `G20` is NOT eventually polynomial! -/
theorem kfold_not_eventually_polynomial (k : ℕ) (hk : 1 ≤ k) :
    ¬ EventuallyPolynomial (fun m => (dpKMin G20 m k : ℝ)) :=
  kfold_not_eventually_polynomial_of_Z2_complex G20 g20Twist g20Twist_symm
    g20_triangles_untwisted (by decide) g20_essentialC4_nonempty 2 g20_triangle_rigidity hk

end DPKFold
