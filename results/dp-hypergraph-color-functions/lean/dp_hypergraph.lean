module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Hypergraph DP Color Functions

Self-contained, unconditional Lean 4 library developing DP-coloring theory for
`r`-uniform hypergraphs (`r ≥ 2`):

1. **Core Hypergraph DP Cover Engine**: full and partial covers, completion invariance,
   vertex-gauge and hyperedge-label symmetry, Whitney inclusion-exclusion, and exact
   equivalence with classical graph DP-coloring at `r = 2`.
2. **Exact Hypertree Theorem**: every cover on a linear `r`-uniform hypertree is
   gauge-equivalent to canonical, yielding `P_DP(T, m) = P(T, m) = m (m^(r-1) - 1)^e`.
3. **Exact Loose-Cycle Theorem**: exact closed form for every cover of `C_L^(r)`,
   showing `P_DP = P` for all odd `L ≥ 3` and `P_DP + m = P` for all even `L ≥ 4`.
4. **Exact Edge-Expansion Lift Theorem**: exact weighted Whitney factorization linking
   the `r`-uniform edge-expansion `edgeExpansion G r` to graph covers of `G`.
5. **Hypergraph Kaul–Mudrock Q7 Disproof (all `r ≥ 3`)**: unconditional non-eventual-polynomiality
   of `P_DP(edgeExpansion G20 r, m)` for every uniformity `r ≥ 3`.
6. **Linear Hypergraph Asymptotic Bound**: for every linear `r`-uniform hypergraph `H` (`r ≥ 2`),
   `P(H, m) - P_DP(H, m) ≤ 2^|E(H)| * m^(|V| - 3(r-1))`.
-/

namespace DPHypergraph

open Finset
open scoped Classical

/-- Instance-agnostic `Fintype.card` congruence: avoids unifying competing `Fintype` instances
(e.g. computable `Fin` vs `Classical.propDecidable`). -/
lemma card_eq_card_of_equiv {α β : Type*} {iα : Fintype α} [iβ : Fintype β] (e : α ≃ β) :
    @Fintype.card α iα = @Fintype.card β iβ :=
  @Fintype.card_congr α β iα iβ e

lemma card_eq_card_of_equiv' {α β : Type*} {iα : Fintype α} {iβ : Fintype β} (e : α ≃ β) :
    @Fintype.card α iα = @Fintype.card β iβ :=
  @Fintype.card_congr α β iα iβ e

lemma card_le_of_injective' {α β : Type*} {iα : Fintype α} [iβ : Fintype β]
    (f : α → β) (hf : Function.Injective f) :
    @Fintype.card α iα ≤ @Fintype.card β iβ :=
  @Fintype.card_le_of_injective α β iα iβ f hf

lemma card_le_of_injective'' {α β : Type*} {iα : Fintype α} {iβ : Fintype β}
    (f : α → β) (hf : Function.Injective f) :
    @Fintype.card α iα ≤ @Fintype.card β iβ :=
  @Fintype.card_le_of_injective α β iα iβ f hf

/-! ## Section 1: Core Hypergraph DP Cover Engine -/

/-- An `r`-uniform hypergraph on vertex type `V`: a finite set of hyperedges,
each of cardinality `r`. -/
structure UniformHypergraph (V : Type*) (r : ℕ) where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = r

/-- A full `m`-fold DP-cover of an `r`-uniform hypergraph `H`: for each hyperedge `e`
and vertex `v`, a bijection `trans e v : Equiv.Perm (Fin m)`. -/
structure HCover {V : Type*} {r : ℕ} (H : UniformHypergraph V r) (m : ℕ) where
  trans : Finset V → V → Equiv.Perm (Fin m)

/-- The canonical `m`-fold cover (`σ_{e,v} = id`), corresponding to classical weak
hypergraph coloring. -/
def canonicalCover {V : Type*} {r : ℕ} (H : UniformHypergraph V r) (m : ℕ) : HCover H m where
  trans _ _ := 1

/-- A coloring `c : V → Fin m` is forbidden (`σ`-monochromatic) on hyperedge `e` iff
there is a color `a : Fin m` such that `σ.trans e v (c v) = a` for all `v ∈ e`. -/
def HForbidden {V : Type*} {r m : ℕ} {H : UniformHypergraph V r}
    (σ : HCover H m) (e : Finset V) (c : V → Fin m) : Prop :=
  ∃ a : Fin m, ∀ v ∈ e, σ.trans e v (c v) = a

/-- A coloring `c : V → Fin m` is proper for the cover `σ` iff no hyperedge `e ∈ H.edges`
is `σ`-monochromatic. -/
def HProper {V : Type*} {r m : ℕ} (H : UniformHypergraph V r)
    (σ : HCover H m) (c : V → Fin m) : Prop :=
  ∀ e ∈ H.edges, ¬ HForbidden σ e c

/-- Number of proper `σ`-colorings `Z(H, σ)`. -/
noncomputable def hDpCount {V : Type*} [Fintype V] {r m : ℕ}
    (H : UniformHypergraph V r) (σ : HCover H m) : ℕ :=
  Fintype.card {c : V → Fin m // HProper H σ c}

/-- Weak hypergraph chromatic polynomial evaluation `P(H, m) = Z(H, canonical)`. -/
noncomputable def hChromCount {V : Type*} [Fintype V] {r : ℕ}
    (H : UniformHypergraph V r) (m : ℕ) : ℕ :=
  hDpCount H (canonicalCover H m)

/-- Hypergraph DP color function `P_DP(H, m) = min_σ Z(H, σ)`. -/
noncomputable def hDpMin {V : Type*} [Fintype V] {r : ℕ}
    (H : UniformHypergraph V r) (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ σ : HCover H m, hDpCount H σ = k}

lemma hDpMin_set_nonempty {V : Type*} [Fintype V] {r : ℕ}
    (H : UniformHypergraph V r) (m : ℕ) :
    {k : ℕ | ∃ σ : HCover H m, hDpCount H σ = k}.Nonempty :=
  ⟨hChromCount H m, canonicalCover H m, rfl⟩

theorem hDpMin_le {V : Type*} [Fintype V] {r m : ℕ}
    (H : UniformHypergraph V r) (σ : HCover H m) :
    hDpMin H m ≤ hDpCount H σ :=
  Nat.sInf_le ⟨σ, rfl⟩

theorem hDpMin_le_hChromCount {V : Type*} [Fintype V] {r : ℕ}
    (H : UniformHypergraph V r) (m : ℕ) :
    hDpMin H m ≤ hChromCount H m :=
  hDpMin_le H (canonicalCover H m)

theorem hDpMin_exists_cover {V : Type*} [Fintype V] {r : ℕ}
    (H : UniformHypergraph V r) (m : ℕ) :
    ∃ σ : HCover H m, hDpCount H σ = hDpMin H m :=
  Nat.sInf_mem (hDpMin_set_nonempty H m)

theorem le_hDpMin {V : Type*} [Fintype V] {r : ℕ}
    (H : UniformHypergraph V r) (m b : ℕ)
    (hb : ∀ σ : HCover H m, b ≤ hDpCount H σ) :
    b ≤ hDpMin H m :=
  le_csInf (hDpMin_set_nonempty H m) (by rintro k ⟨σ, rfl⟩; exact hb σ)

/-- Extensionality of `hDpCount` when two covers agree on all `(e, v)` with `e ∈ H.edges`
and `v ∈ e`. -/
theorem hDpCount_congr {V : Type*} [Fintype V] {r m : ℕ}
    (H : UniformHypergraph V r) (σ₁ σ₂ : HCover H m)
    (h : ∀ e ∈ H.edges, ∀ v ∈ e, σ₁.trans e v = σ₂.trans e v) :
    hDpCount H σ₁ = hDpCount H σ₂ := by
  unfold hDpCount
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun c => ?_)
  constructor <;> intro hc e he ⟨a, ha⟩
  · exact hc e he ⟨a, fun v hv => by rw [h e he v hv]; exact ha v hv⟩
  · exact hc e he ⟨a, fun v hv => by rw [← h e he v hv]; exact ha v hv⟩

/-! ### Partial Hypergraph DP-Covers and Completion Invariance -/

/-- A partial `m`-fold DP-cover assigns to each hyperedge `e` a set of forbidden local
assignments `f : e → Fin m` that are pairwise vertex-disjoint (hence at most `m` tuples
per nonempty hyperedge). -/
structure HPartialCover {V : Type*} {r : ℕ} (H : UniformHypergraph V r) (m : ℕ) where
  forbidden : (e : Finset V) → Set (e → Fin m)
  disjoint : ∀ e ∈ H.edges, ∀ f ∈ forbidden e, ∀ g ∈ forbidden e,
    (∃ v : e, f v = g v) → f = g

/-- A coloring `c : V → Fin m` is proper for a partial cover `P` iff its restriction to
no hyperedge `e ∈ H.edges` is forbidden. -/
def HProperPartial {V : Type*} {r m : ℕ} (H : UniformHypergraph V r)
    (P : HPartialCover H m) (c : V → Fin m) : Prop :=
  ∀ e ∈ H.edges, (fun v : e => c v.1) ∉ P.forbidden e

/-- Number of proper colorings for a partial hypergraph cover. -/
noncomputable def hDpCountPartial {V : Type*} [Fintype V] {r m : ℕ}
    (H : UniformHypergraph V r) (P : HPartialCover H m) : ℕ :=
  Fintype.card {c : V → Fin m // HProperPartial H P c}

/-- Minimum proper coloring count over all partial `m`-fold covers. -/
noncomputable def hDpMinPartial {V : Type*} [Fintype V] {r : ℕ}
    (H : UniformHypergraph V r) (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ P : HPartialCover H m, hDpCountPartial H P = k}

/-- Every full cover embeds as a partial cover with identical proper colorings. -/
def HCover.toPartialCover {V : Type*} {r m : ℕ} {H : UniformHypergraph V r}
    (σ : HCover H m) : HPartialCover H m where
  forbidden e := {f : e → Fin m | ∃ a : Fin m, ∀ v : e, σ.trans e v.1 (f v) = a}
  disjoint e _ f hf g hg hfg := by
    rcases hf with ⟨af, haf⟩
    rcases hg with ⟨ag, hag⟩
    rcases hfg with ⟨v₀, hv₀⟩
    have ha : af = ag := by
      rw [← haf v₀, ← hag v₀, hv₀]
    funext v
    exact (σ.trans e v.1).injective ((haf v).trans (ha.trans (hag v).symm))

lemma HProperPartial_toPartialCover {V : Type*} {r m : ℕ}
    (H : UniformHypergraph V r) (σ : HCover H m) (c : V → Fin m) :
    HProperPartial H σ.toPartialCover c ↔ HProper H σ c := by
  constructor <;> intro hc e he hforb
  · apply hc e he
    rcases hforb with ⟨a, ha⟩
    exact ⟨a, fun v => ha v.1 v.2⟩
  · apply hc e he
    rcases hforb with ⟨a, ha⟩
    exact ⟨a, fun v hv => ha ⟨v, hv⟩⟩

lemma hDpCountPartial_toPartialCover {V : Type*} [Fintype V] {r m : ℕ}
    (H : UniformHypergraph V r) (σ : HCover H m) :
    hDpCountPartial H σ.toPartialCover = hDpCount H σ := by
  unfold hDpCountPartial hDpCount
  exact Fintype.card_congr (Equiv.subtypeEquivRight (HProperPartial_toPartialCover H σ))

/-- Auxiliary lemma: any bijection between two subsets of `Fin m` (given by two injections
from a finite type `ι` into `Fin m`) extends to a permutation of `Fin m`. -/
private lemma exists_perm_of_injections {ι : Type*} [Fintype ι] {m : ℕ}
    (f g : ι → Fin m) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ π : Equiv.Perm (Fin m), ∀ i : ι, π (f i) = g i := by
  let S : Finset (Fin m) := Finset.univ.image f
  let T : Finset (Fin m) := Finset.univ.image g
  have hST : S.card = T.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg]
  have hcomp : Fintype.card {a : Fin m // a ∉ S} = Fintype.card {a : Fin m // a ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_coe, hST]
  obtain ⟨eComp⟩ : Nonempty ({a : Fin m // a ∉ S} ≃ {a : Fin m // a ∉ T}) :=
    Fintype.card_eq.mp hcomp
  let eS : ι ≃ ↥S := Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
    ⟨fun i j h => hf (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩⟩
  let eT : ι ≃ ↥T := Equiv.ofBijective (fun i => ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)
    ⟨fun i j h => hg (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩⟩
  let eST : ↥S ≃ ↥T := eS.symm.trans eT
  let π : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr eST eComp).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨π, fun i => ?_⟩
  have hiS : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
  have h1 : (Equiv.sumCompl (· ∈ S)).symm (f i) = Sum.inl ⟨f i, hiS⟩ := by
    apply (Equiv.sumCompl (· ∈ S)).injective
    simp
  have h2 : eS.symm ⟨f i, hiS⟩ = i := eS.symm_apply_apply i
  change (Equiv.sumCompl (· ∈ T)) ((Equiv.sumCongr eST eComp) ((Equiv.sumCompl (· ∈ S)).symm (f i))) = g i
  rw [h1]
  simp [eST, h2, eT]
  rfl

/-- Every partial hypergraph DP-cover (for `r ≥ 1`) completes to a full cover with
at most as many proper colorings. -/
theorem exists_fullCover_le_partial {V : Type*} [Fintype V] {r m : ℕ}
    (hr : 1 ≤ r) (H : UniformHypergraph V r) (P : HPartialCover H m) :
    ∃ σ : HCover H m, hDpCount H σ ≤ hDpCountPartial H P := by
  have hex : ∀ e ∈ H.edges, ∃ τ : V → Equiv.Perm (Fin m),
      ∀ f ∈ P.forbidden e, ∃ a : Fin m, ∀ v : e, τ v.1 (f v) = a := by
    intro e he
    have hne : e.Nonempty := Finset.card_pos.mp (by rw [H.uniform e he]; omega)
    obtain ⟨v₀, hv₀⟩ := hne
    let v0 : e := ⟨v₀, hv₀⟩
    have hperm : ∀ v : V, ∃ π : Equiv.Perm (Fin m),
        ∀ hv : v ∈ e, ∀ f : ↥(P.forbidden e), π (f.1 ⟨v, hv⟩) = f.1 v0 := by
      intro v
      by_cases hv : v ∈ e
      · have hinj_v : Function.Injective (fun f : ↥(P.forbidden e) => f.1 ⟨v, hv⟩) := by
          intro f g hfg
          exact Subtype.ext (P.disjoint e he f.1 f.2 g.1 g.2 ⟨⟨v, hv⟩, hfg⟩)
        have hinj_0 : Function.Injective (fun f : ↥(P.forbidden e) => f.1 v0) := by
          intro f g hfg
          exact Subtype.ext (P.disjoint e he f.1 f.2 g.1 g.2 ⟨v0, hfg⟩)
        obtain ⟨π, hπ⟩ := exists_perm_of_injections _ _ hinj_v hinj_0
        exact ⟨π, fun hv' f => by convert hπ f⟩
      · exact ⟨1, fun hv' => (hv hv').elim⟩
    choose τ hτ using hperm
    refine ⟨τ, fun f hf => ⟨f v0, fun v => hτ v.1 v.2 ⟨f, hf⟩⟩⟩
  let σ : HCover H m :=
    { trans := fun e => if he : e ∈ H.edges then Classical.choose (hex e he) else fun _ => 1 }
  refine ⟨σ, ?_⟩
  unfold hDpCount hDpCountPartial
  refine Fintype.card_le_of_injective
    (fun c : {c : V → Fin m // HProper H σ c} =>
      ⟨c.1, fun e he hforb => ?_⟩)
    (fun c₁ c₂ h => Subtype.ext (congrArg (Subtype.val : {c : V → Fin m // HProperPartial H P c} → _) h))
  have hspec := Classical.choose_spec (hex e he)
  obtain ⟨a, ha⟩ := hspec (fun v : e => c.1 v.1) hforb
  apply c.2 e he
  refine ⟨a, fun v hv => ?_⟩
  have htr : σ.trans e v = Classical.choose (hex e he) v := by
    simp only [σ, dite_eq_left he]
  rw [htr]
  exact ha ⟨v, hv⟩

/-- Completing partial hypergraph covers to full covers preserves the DP color function! -/
theorem hDpMinPartial_eq_hDpMin {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) (H : UniformHypergraph V r) (m : ℕ) :
    hDpMinPartial H m = hDpMin H m := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := hDpMin_exists_cover H m
    rw [← hσ, ← hDpCountPartial_toPartialCover H σ]
    exact Nat.sInf_le ⟨σ.toPartialCover, rfl⟩
  · have hne : {k : ℕ | ∃ P : HPartialCover H m, hDpCountPartial H P = k}.Nonempty :=
      ⟨hChromCount H m, (canonicalCover H m).toPartialCover,
        hDpCountPartial_toPartialCover H (canonicalCover H m)⟩
    refine le_csInf hne ?_
    rintro k ⟨P, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_fullCover_le_partial hr H P
    exact (hDpMin_le H σ).trans hσ

/-! ### Vertex-Gauge and Hyperedge-Label Symmetry -/

/-- Vertex-gauge transformation of a cover `σ` by `g : V → Equiv.Perm (Fin m)`:
sends `σ_{e,v} ↦ σ_{e,v} * (g v)⁻¹`. -/
def gaugeTransform {V : Type*} {r m : ℕ} {H : UniformHypergraph V r}
    (σ : HCover H m) (g : V → Equiv.Perm (Fin m)) : HCover H m where
  trans e v := σ.trans e v * (g v).symm

/-- Exact gauge invariance of `hDpCount` under arbitrary vertex relabelings `g : V → S_m`. -/
theorem hDpCount_gaugeTransform {V : Type*} [Fintype V] {r m : ℕ}
    (H : UniformHypergraph V r) (σ : HCover H m) (g : V → Equiv.Perm (Fin m)) :
    hDpCount H (gaugeTransform σ g) = hDpCount H σ := by
  unfold hDpCount
  let eCol : (V → Fin m) ≃ (V → Fin m) :=
    { toFun := fun c v => (g v).symm (c v)
      invFun := fun c v => g v (c v)
      left_inv := fun c => funext fun v => (g v).apply_symm_apply (c v)
      right_inv := fun c => funext fun v => (g v).symm_apply_apply (c v) }
  refine Fintype.card_congr (Equiv.subtypeEquiv eCol fun c => ?_)
  constructor <;> intro hc e he ⟨a, ha⟩
  · apply hc e he
    refine ⟨a, fun v hv => ?_⟩
    simpa [gaugeTransform, eCol] using ha v hv
  · apply hc e he
    refine ⟨a, fun v hv => ?_⟩
    simpa [gaugeTransform, eCol] using ha v hv

/-- Hyperedge-label symmetry: composing all `σ_{e,v}` on each hyperedge `e` on the left by
an arbitrary permutation `τ e ∈ S_m`. -/
def edgeRelabel {V : Type*} {r m : ℕ} {H : UniformHypergraph V r}
    (σ : HCover H m) (τ : Finset V → Equiv.Perm (Fin m)) : HCover H m where
  trans e v := τ e * σ.trans e v

/-- Exact invariance of `hDpCount` under hyperedge-label permutations `τ : Finset V → S_m`. -/
theorem hDpCount_edgeRelabel {V : Type*} [Fintype V] {r m : ℕ}
    (H : UniformHypergraph V r) (σ : HCover H m) (τ : Finset V → Equiv.Perm (Fin m)) :
    hDpCount H (edgeRelabel σ τ) = hDpCount H σ := by
  unfold hDpCount
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun c => ?_)
  constructor <;> intro hc e he ⟨a, ha⟩
  · apply hc e he
    refine ⟨τ e a, fun v hv => ?_⟩
    simp [edgeRelabel, ha v hv]
  · apply hc e he
    refine ⟨(τ e).symm a, fun v hv => ?_⟩
    have h := ha v hv
    simp only [edgeRelabel, Equiv.Perm.mul_apply] at h
    exact (τ e).injective (by simpa using h)

/-! ### Hypergraph Whitney Inclusion-Exclusion -/

/-- Number of assignments `c : V → Fin m` that are `σ`-monochromatic on every `e ∈ A`. -/
noncomputable def hN {V : Type*} [Fintype V] {r m : ℕ}
    (H : UniformHypergraph V r) (σ : HCover H m) (A : Finset (Finset V)) : ℕ :=
  Fintype.card {c : V → Fin m // ∀ e ∈ A, HForbidden σ e c}

/-- Elementary inclusion-exclusion identity: `∑_{A ⊆ S} (-1)^|A| = 1` iff `S = ∅`. -/
lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ A ∈ S.powerset, (-1 : ℤ) ^ A.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard : ∀ A ∈ s.powerset, (-1 : ℤ) ^ (insert x A).card = -((-1 : ℤ) ^ A.card) := by
          intro A hA
          have hxA : x ∉ A := fun h => hxs (Finset.mem_powerset.mp hA h)
          rw [Finset.card_insert_of_notMem hxA, pow_succ]
          ring
        rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib]
        simp
      · intro A hA B hB hAB
        have hxA : x ∉ A := fun h => hxs (Finset.mem_powerset.mp hA h)
        have hxB : x ∉ B := fun h => hxs (Finset.mem_powerset.mp hB h)
        have := congrArg (fun t => t.erase x) hAB
        simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this
    · rw [Finset.disjoint_left]
      intro A hA hA'
      rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
      exact hxs (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

/-- Exact hypergraph Whitney inclusion-exclusion identity:
`Z(H, σ) = ∑_{A ⊆ E(H)} (-1)^|A| hN(H, σ, A)`. -/
theorem hDpCount_eq_sum_powerset {V : Type*} [Fintype V] [DecidableEq V] {r m : ℕ}
    (H : UniformHypergraph V r) (σ : HCover H m) :
    (hDpCount H σ : ℤ) =
      ∑ A ∈ H.edges.powerset, (-1 : ℤ) ^ A.card * (hN H σ A : ℤ) := by
  have hrewrite : ∀ A ∈ H.edges.powerset,
      (-1 : ℤ) ^ A.card * (hN H σ A : ℤ) =
        ∑ c : V → Fin m, if ∀ e ∈ A, HForbidden σ e c then (-1 : ℤ) ^ A.card else 0 := by
    intro A _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    unfold hN
    rw [Fintype.card_subtype]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  have hinner : ∀ c : V → Fin m,
      ∑ A ∈ H.edges.powerset, (if ∀ e ∈ A, HForbidden σ e c then (-1 : ℤ) ^ A.card else 0) =
        if HProper H σ c then 1 else 0 := by
    intro c
    let B := H.edges.filter (fun e => HForbidden σ e c)
    have hfilt : (H.edges.powerset.filter (fun A => ∀ e ∈ A, HForbidden σ e c)) = B.powerset := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, B]
      constructor
      · rintro ⟨hAE, hAf⟩ e he
        exact ⟨hAE he, hAf e he⟩
      · intro hAB
        exact ⟨fun e he => (hAB he).1, fun e he => (hAB he).2⟩
    rw [← Finset.sum_filter, hfilt, sum_powerset_neg_one_pow]
    have hBempty : B = ∅ ↔ HProper H σ c := by
      simp only [B, Finset.filter_eq_empty_iff, HProper]
    simp [hBempty]
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold hDpCount
  rw [Fintype.card_subtype]

/-! ### Classical Graph DP-Coloring and Exact Equivalence at `r = 2` -/

/-- A classical `m`-fold DP-cover of a finite simple graph `G`: assigns to each ordered
pair `(u, v)` a permutation `M u v ∈ S_m` satisfying symmetry `M v u = (M u v)⁻¹` on edges. -/
structure GraphCover {V : Type*} (G : SimpleGraph V) (m : ℕ) where
  trans : V → V → Equiv.Perm (Fin m)
  symm : ∀ u v, G.Adj u v → trans v u = (trans u v).symm

/-- Proper coloring for a graph DP-cover `M`. -/
def GraphProper {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (M : GraphCover G m) (c : V → Fin m) : Prop :=
  ∀ u v, G.Adj u v → M.trans u v (c u) ≠ c v

/-- Number of proper `M`-colorings of a simple graph `G`. -/
noncomputable def graphDpCount {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (M : GraphCover G m) : ℕ :=
  Fintype.card {c : V → Fin m // GraphProper G M c}

/-- Classical graph DP color function `P_DP(G, m)`. -/
noncomputable def graphDpMin {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ M : GraphCover G m, graphDpCount G M = k}

/-- The set of undirected 2-element edge sets `{u, v}` of a finite simple graph `G`. -/
noncomputable def graphEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Finset V) :=
  (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).image (fun p => ({p.1, p.2} : Finset V))

lemma mem_graphEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Finset V) :
    e ∈ graphEdges G ↔ ∃ u v, G.Adj u v ∧ e = {u, v} := by
  simp only [graphEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨u, v, huv, rfl⟩; exact ⟨u, v, huv, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩; exact ⟨u, v, huv, rfl⟩

/-- View a finite simple graph `G` as a `2`-uniform hypergraph. -/
noncomputable def graphToHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : UniformHypergraph V 2 where
  edges := graphEdges G
  uniform := by
    intro e he
    rcases (mem_graphEdges_iff G e).mp he with ⟨u, v, huv, rfl⟩
    exact Finset.card_pair huv.ne

/-- Induced graph DP-cover from any hypergraph cover of `graphToHypergraph G`:
`M_{u,v} = (σ_{{u,v}, v})⁻¹ ∘ σ_{{u,v}, u}`. -/
def inducedGraphCover {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (σ : HCover (graphToHypergraph G) m) : GraphCover G m where
  trans u v := (σ.trans {u, v} v).symm * σ.trans {u, v} u
  symm u v _ := by
    have hp : ({v, u} : Finset V) = {u, v} := Finset.pair_comm v u
    rw [hp]
    change (σ.trans {u, v} u)⁻¹ * σ.trans {u, v} v = ((σ.trans {u, v} v)⁻¹ * σ.trans {u, v} u)⁻¹
    rw [mul_inv_rev, inv_inv]

/-- Lift any classical graph DP-cover `M` to a `2`-uniform hypergraph cover of `graphToHypergraph G`. -/
noncomputable def liftGraphCover {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (M : GraphCover G m) : HCover (graphToHypergraph G) m where
  trans e v :=
    if he : ∃ u w, G.Adj u w ∧ e = {u, w} then
      let u := Classical.choose he
      let w := Classical.choose (Classical.choose_spec he)
      if v = u then M.trans u w else 1
    else 1

theorem HProper_graphToHypergraph_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (σ : HCover (graphToHypergraph G) m) (c : V → Fin m) :
    HProper (graphToHypergraph G) σ c ↔ GraphProper G (inducedGraphCover G σ) c := by
  constructor
  · intro hc u v huv hmatch
    have he : ({u, v} : Finset V) ∈ (graphToHypergraph G).edges :=
      (mem_graphEdges_iff G _).mpr ⟨u, v, huv, rfl⟩
    apply hc {u, v} he
    refine ⟨σ.trans {u, v} u (c u), fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rfl
    · simp only [inducedGraphCover, Equiv.Perm.mul_apply, Equiv.symm_apply_eq] at hmatch
      exact hmatch.symm
  · intro hc e he ⟨a, ha⟩
    rcases (mem_graphEdges_iff G e).mp he with ⟨u, v, huv, rfl⟩
    apply hc u v huv
    simp only [inducedGraphCover, Equiv.Perm.mul_apply, Equiv.symm_apply_eq]
    rw [ha u (by simp), ha v (by simp)]

theorem hDpCount_graphToHypergraph_eq {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (σ : HCover (graphToHypergraph G) m) :
    hDpCount (graphToHypergraph G) σ = graphDpCount G (inducedGraphCover G σ) := by
  unfold hDpCount graphDpCount
  convert Fintype.card_congr (Equiv.subtypeEquivRight (HProper_graphToHypergraph_iff G σ))

theorem inducedGraphCover_liftGraphCover {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (M : GraphCover G m) (u v : V) (huv : G.Adj u v) :
    (inducedGraphCover G (liftGraphCover G M)).trans u v = M.trans u v := by
  have he : ∃ a b, G.Adj a b ∧ ({u, v} : Finset V) = {a, b} := ⟨u, v, huv, rfl⟩
  let a := Classical.choose he
  let b := Classical.choose (Classical.choose_spec he)
  have hab : G.Adj a b ∧ ({u, v} : Finset V) = {a, b} :=
    Classical.choose_spec (Classical.choose_spec he)
  have htr : ∀ x, (liftGraphCover G M).trans {u, v} x = if x = a then M.trans a b else 1 := by
    intro x
    simp only [liftGraphCover, dite_eq_left he]
    rfl
  change ((liftGraphCover G M).trans {u, v} v).symm * (liftGraphCover G M).trans {u, v} u =
    M.trans u v
  rw [htr v, htr u]
  have hu : u = a ∨ u = b := by
    have : u ∈ ({a, b} : Finset V) := hab.2 ▸ Finset.mem_insert_self u {v}
    simpa using this
  have hv : v = a ∨ v = b := by
    have : v ∈ ({a, b} : Finset V) := hab.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simpa using this
  have hne_uv : u ≠ v := huv.ne
  rcases hu with h1 | h1 <;> rcases hv with h2 | h2
  · exact (hne_uv (h1.trans h2.symm)).elim
  · have hva : v ≠ a := fun h => hne_uv (h1.trans h.symm)
    rw [ite_eq_right hva, ite_eq_left h1, h1, h2]
    change (1 : Equiv.Perm (Fin m))⁻¹ * M.trans a b = M.trans a b
    simp
  · have hua : u ≠ a := fun h => hne_uv (h.trans h2.symm)
    rw [ite_eq_left h2, ite_eq_right hua, h1, h2]
    change (M.trans a b).symm * 1 = M.trans b a
    rw [mul_one, M.symm a b (by rw [← h1, ← h2]; exact huv.symm)]
  · exact (hne_uv (h1.trans h2.symm)).elim

theorem hDpCount_liftGraphCover {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (M : GraphCover G m) :
    hDpCount (graphToHypergraph G) (liftGraphCover G M) = graphDpCount G M := by
  rw [hDpCount_graphToHypergraph_eq]
  unfold graphDpCount
  have hiff : ∀ c : V → Fin m,
      GraphProper G (inducedGraphCover G (liftGraphCover G M)) c ↔ GraphProper G M c := by
    intro c
    constructor <;> intro hc u v huv
    · rw [← inducedGraphCover_liftGraphCover G M u v huv]; exact hc u v huv
    · rw [inducedGraphCover_liftGraphCover G M u v huv]; exact hc u v huv
  convert Fintype.card_congr (Equiv.subtypeEquivRight hiff)

/-- At uniformity `r = 2`, the hypergraph DP color function coincides identically with the
classical graph DP color function. -/
theorem hDpMin_graphToHypergraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) :
    hDpMin (graphToHypergraph G) m = graphDpMin G m := by
  apply le_antisymm
  · have hne : {k : ℕ | ∃ M : GraphCover G m, graphDpCount G M = k}.Nonempty :=
      ⟨graphDpCount G ⟨fun _ _ => 1, fun _ _ _ => rfl⟩,
        ⟨fun _ _ => 1, fun _ _ _ => rfl⟩, rfl⟩
    refine le_csInf hne ?_
    rintro k ⟨M, rfl⟩
    rw [← hDpCount_liftGraphCover G M]
    exact hDpMin_le (graphToHypergraph G) (liftGraphCover G M)
  · refine le_hDpMin (graphToHypergraph G) m _ fun σ => ?_
    rw [hDpCount_graphToHypergraph_eq]
    exact Nat.sInf_le ⟨inducedGraphCover G σ, rfl⟩

/-! ## Section 2: Exact Hypertree Theorem -/

/-- Inductive definition of a linear Berge-acyclic `r`-uniform hypertree with `e` hyperedges
on `1 + e * (r - 1)` vertices:
- `single`: a single vertex (`Fin 1`) with 0 hyperedges.
- `attach T anchor`: attach a fresh `r`-edge containing `anchor` and `r - 1` fresh vertices. -/
inductive LinearHypertree (r : ℕ) : ℕ → Type
  | single : LinearHypertree r 0
  | attach {e : ℕ} (T : LinearHypertree r e) (anchor : Fin (1 + e * (r - 1))) :
      LinearHypertree r (e + 1)

namespace LinearHypertree

lemma vertex_count_step (r e : ℕ) :
    1 + (e + 1) * (r - 1) = (1 + e * (r - 1)) + (r - 1) := by
  rw [Nat.add_mul, one_mul, Nat.add_assoc]

/-- Embedding of the existing vertices of `T` into `attach T anchor`. -/
def oldEmb {r e : ℕ} : Fin (1 + e * (r - 1)) ↪ Fin (1 + (e + 1) * (r - 1)) where
  toFun i := ⟨i.val, by rw [vertex_count_step]; omega⟩
  inj' i j h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Embedding of the `r - 1` fresh vertices of `attach T anchor`. -/
def newEmb {r e : ℕ} : Fin (r - 1) ↪ Fin (1 + (e + 1) * (r - 1)) where
  toFun j := ⟨1 + e * (r - 1) + j.val, by rw [vertex_count_step]; omega⟩
  inj' i j h := Fin.ext (by
    have hv := congrArg Fin.val h
    simp only at hv
    omega)

/-- The newly attached `r`-edge in `attach T anchor`. -/
def newEdge {r e : ℕ} (anchor : Fin (1 + e * (r - 1))) :
    Finset (Fin (1 + (e + 1) * (r - 1))) :=
  insert (oldEmb anchor) (Finset.univ.map newEmb)

lemma oldEmb_notMem_newEmb {r e : ℕ} (anchor : Fin (1 + e * (r - 1))) :
    oldEmb anchor ∉ Finset.univ.map (newEmb (r := r) (e := e)) := by
  intro h
  rcases Finset.mem_map.mp h with ⟨j, _, hj⟩
  have hv : anchor.val = 1 + e * (r - 1) + j.val := (congrArg Fin.val hj).symm
  omega

lemma newEdge_card {r e : ℕ} (hr : 2 ≤ r) (anchor : Fin (1 + e * (r - 1))) :
    (newEdge anchor).card = r := by
  unfold newEdge
  rw [Finset.card_insert_of_notMem (oldEmb_notMem_newEmb anchor), Finset.card_map,
    Finset.card_univ, Fintype.card_fin]
  omega

lemma newEdge_ne_map_oldEmb {r e : ℕ} (hr : 2 ≤ r)
    (anchor : Fin (1 + e * (r - 1))) (f : Finset (Fin (1 + e * (r - 1)))) :
    newEdge anchor ≠ f.map oldEmb := by
  intro h
  let v0 : Fin (1 + (e + 1) * (r - 1)) := newEmb ⟨0, by omega⟩
  have hv0 : v0 ∈ newEdge anchor :=
    Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
  rw [h] at hv0
  rcases Finset.mem_map.mp hv0 with ⟨u, _, hu⟩
  have hv : u.val = 1 + e * (r - 1) + 0 := congrArg Fin.val hu
  omega

/-- Realize a `LinearHypertree r e` as a `UniformHypergraph (Fin (1 + e * (r - 1))) r`. -/
def toHypergraph {r e : ℕ} (hr : 2 ≤ r) :
    LinearHypertree r e → UniformHypergraph (Fin (1 + e * (r - 1))) r
  | .single => ⟨∅, by simp⟩
  | .attach T anchor =>
      { edges := insert (newEdge anchor) ((T.toHypergraph hr).edges.image (Finset.map oldEmb))
        uniform := by
          intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf'
          · exact newEdge_card hr anchor
          · rcases Finset.mem_image.mp hf' with ⟨f₀, hf₀, rfl⟩
            rw [Finset.card_map]
            exact (T.toHypergraph hr).uniform f₀ hf₀ }

end LinearHypertree

/-- On any linear `r`-uniform hypertree (`r ≥ 2`), EVERY `m`-fold DP-cover is equivalent
to the canonical cover via vertex gauge transformation and hyperedge-label symmetry. -/
theorem hypertree_gauge_equivalent_canonical {r e m : ℕ} (hr : 2 ≤ r)
    (T : LinearHypertree r e) (σ : HCover (T.toHypergraph hr) m) :
    ∃ (g : Fin (1 + e * (r - 1)) → Equiv.Perm (Fin m))
      (τ : Finset (Fin (1 + e * (r - 1))) → Equiv.Perm (Fin m)),
      ∀ f ∈ (T.toHypergraph hr).edges, ∀ v ∈ f,
        (edgeRelabel (gaugeTransform σ g) τ).trans f v = 1 := by
  induction T with
  | single =>
      exact ⟨fun _ => 1, fun _ => 1, by simp [LinearHypertree.toHypergraph]⟩
  | @attach e T anchor ih =>
      let σOld : HCover (T.toHypergraph hr) m :=
        { trans := fun f v => σ.trans (f.map LinearHypertree.oldEmb) (LinearHypertree.oldEmb v) }
      obtain ⟨gOld, τOld, hOld⟩ := ih σOld
      let eNew := LinearHypertree.newEdge anchor
      let τNew : Equiv.Perm (Fin m) :=
        gOld anchor * (σ.trans eNew (LinearHypertree.oldEmb anchor)).symm
      let g : Fin (1 + (e + 1) * (r - 1)) → Equiv.Perm (Fin m) := fun v =>
        if hv : v.val < 1 + e * (r - 1) then gOld ⟨v.val, hv⟩
        else τNew * σ.trans eNew v
      let τ : Finset (Fin (1 + (e + 1) * (r - 1))) → Equiv.Perm (Fin m) := fun f' =>
        if f' = eNew then τNew
        else if hf : ∃ f ∈ (T.toHypergraph hr).edges, f.map LinearHypertree.oldEmb = f' then
          τOld (Classical.choose hf)
        else 1
      refine ⟨g, τ, fun f' hf' v hv => ?_⟩
      simp only [LinearHypertree.toHypergraph, Finset.mem_insert, Finset.mem_image] at hf'
      rcases hf' with rfl | ⟨f, hf, rfl⟩
      · -- New edge
        have hτf : τ (LinearHypertree.newEdge anchor) = τNew := ite_eq_left rfl
        simp only [edgeRelabel, gaugeTransform, hτf]
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · have hlt : (LinearHypertree.oldEmb anchor).val < 1 + e * (r - 1) := anchor.isLt
          have hgv : g (LinearHypertree.oldEmb anchor) = gOld anchor := by
            simp only [g, dite_eq_left hlt]
            rfl
          rw [hgv]
          change gOld anchor * (σ.trans eNew (LinearHypertree.oldEmb anchor))⁻¹ *
            (σ.trans eNew (LinearHypertree.oldEmb anchor) * (gOld anchor)⁻¹) = 1
          simp [mul_assoc]
        · rcases Finset.mem_map.mp hv' with ⟨j, _, rfl⟩
          have hnlt : ¬ ((LinearHypertree.newEmb (e := e) j).val < 1 + e * (r - 1)) := by
            change ¬ (1 + e * (r - 1) + j.val < 1 + e * (r - 1))
            omega
          have hgv : g (LinearHypertree.newEmb (e := e) j) =
              τNew * σ.trans eNew (LinearHypertree.newEmb (e := e) j) :=
            dite_eq_right hnlt
          rw [hgv]
          change (τNew * σ.trans eNew (LinearHypertree.newEmb (e := e) j)) *
            (τNew * σ.trans eNew (LinearHypertree.newEmb (e := e) j))⁻¹ = 1
          simp
      · -- Old edge `f.map oldEmb`
        have hne : f.map LinearHypertree.oldEmb ≠ eNew :=
          (LinearHypertree.newEdge_ne_map_oldEmb hr anchor f).symm
        have hex : ∃ f₀ ∈ (T.toHypergraph hr).edges,
            f₀.map LinearHypertree.oldEmb = f.map LinearHypertree.oldEmb := ⟨f, hf, rfl⟩
        have hch : Classical.choose hex = f :=
          Finset.map_injective LinearHypertree.oldEmb (Classical.choose_spec hex).2
        have hτf : τ (f.map LinearHypertree.oldEmb) = τOld f := by
          simp only [τ, ite_eq_right hne, dite_eq_left hex, hch]
        rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
        have hlt : (LinearHypertree.oldEmb u).val < 1 + e * (r - 1) := u.isLt
        have hgv : g (LinearHypertree.oldEmb u) = gOld u := by
          simp only [g, dite_eq_left hlt]
          rfl
        simp only [edgeRelabel, gaugeTransform, hτf, hgv]
        exact hOld f hf u hu

/-- Every `m`-fold DP-cover on a linear `r`-uniform hypertree has the exact same number of
proper colorings as the canonical cover. -/
theorem hDpCount_hypertree_eq_hChromCount {r e m : ℕ} (hr : 2 ≤ r)
    (T : LinearHypertree r e) (σ : HCover (T.toHypergraph hr) m) :
    hDpCount (T.toHypergraph hr) σ = hChromCount (T.toHypergraph hr) m := by
  obtain ⟨g, τ, h⟩ := hypertree_gauge_equivalent_canonical hr T σ
  calc hDpCount (T.toHypergraph hr) σ
      = hDpCount (T.toHypergraph hr) (gaugeTransform σ g) := (hDpCount_gaugeTransform _ σ g).symm
    _ = hDpCount (T.toHypergraph hr) (edgeRelabel (gaugeTransform σ g) τ) :=
        (hDpCount_edgeRelabel _ _ τ).symm
    _ = hDpCount (T.toHypergraph hr) (canonicalCover _ m) :=
        hDpCount_congr _ _ _ h
    _ = hChromCount (T.toHypergraph hr) m := rfl

/-- Exact weak chromatic count of any linear `r`-uniform hypertree with `e` edges:
`P(T, m) = m * (m ^ (r - 1) - 1) ^ e`. -/
theorem hChromCount_hypertree {r e m : ℕ} (hr : 2 ≤ r) (T : LinearHypertree r e) :
    hChromCount (T.toHypergraph hr) m = m * (m ^ (r - 1) - 1) ^ e := by
  induction T with
  | single =>
      unfold hChromCount hDpCount
      have hall : ∀ c : Fin (1 + 0 * (r - 1)) → Fin m,
          HProper (LinearHypertree.single.toHypergraph hr) (canonicalCover _ m) c := by
        intro c f hf
        simp [LinearHypertree.toHypergraph] at hf
      exact (card_eq_card_of_equiv (Equiv.subtypeUnivEquiv hall)).trans (by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; simp)
  | @attach e T anchor ih =>
      let H := T.toHypergraph hr
      let H' := (LinearHypertree.attach T anchor).toHypergraph hr
      let eSplit : {c : Fin (1 + (e + 1) * (r - 1)) → Fin m // HProper H' (canonicalCover H' m) c} ≃
          Σ cOld : {c : Fin (1 + e * (r - 1)) → Fin m // HProper H (canonicalCover H m) c},
            {d : Fin (r - 1) → Fin m // ∃ j : Fin (r - 1), d j ≠ cOld.1 anchor} :=
        { toFun := fun c =>
            ⟨⟨fun u => c.1 (LinearHypertree.oldEmb u), by
              intro f hf ⟨a, ha⟩
              apply c.2 (f.map LinearHypertree.oldEmb)
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf))
              refine ⟨a, fun v hv => ?_⟩
              rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
              exact ha u hu⟩,
             ⟨fun j => c.1 (LinearHypertree.newEmb j), by
              by_contra h
              push Not at h
              apply c.2 (LinearHypertree.newEdge anchor) (Finset.mem_insert_self _ _)
              refine ⟨c.1 (LinearHypertree.oldEmb anchor), fun v hv => ?_⟩
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · rfl
              · rcases Finset.mem_map.mp hv' with ⟨j, _, rfl⟩
                exact h j⟩⟩
          invFun := fun p =>
            ⟨fun v =>
              if hv : v.val < 1 + e * (r - 1) then p.1.1 ⟨v.val, hv⟩
              else p.2.1 ⟨v.val - (1 + e * (r - 1)), by
                have hvlt := v.isLt
                have hst := LinearHypertree.vertex_count_step r e
                omega⟩, by
              intro f' hf' ⟨a, ha⟩
              simp only [H', LinearHypertree.toHypergraph, Finset.mem_insert,
                Finset.mem_image] at hf'
              rcases hf' with rfl | ⟨f, hf, rfl⟩
              · have ha0 : p.1.1 anchor = a := by
                  have h0 := ha (LinearHypertree.oldEmb anchor) (Finset.mem_insert_self _ _)
                  simp only [canonicalCover, Equiv.Perm.one_apply] at h0
                  have hlt : (LinearHypertree.oldEmb anchor).val < 1 + e * (r - 1) := anchor.isLt
                  rw [dite_eq_left hlt] at h0
                  exact h0
                rcases p.2.2 with ⟨j, hj⟩
                apply hj
                have hj' := ha (LinearHypertree.newEmb j)
                  (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩))
                have hnlt : ¬ ((LinearHypertree.newEmb (e := e) j).val < 1 + e * (r - 1)) := by
                  change ¬ (1 + e * (r - 1) + j.val < 1 + e * (r - 1))
                  omega
                simp only [canonicalCover, Equiv.Perm.one_apply] at hj'
                rw [dite_eq_right hnlt] at hj'
                have hidx : (⟨(LinearHypertree.newEmb (e := e) j).val - (1 + e * (r - 1)), by
                    have hlt := (LinearHypertree.newEmb (e := e) j).isLt
                    have hst := LinearHypertree.vertex_count_step r e
                    omega⟩ : Fin (r - 1)) = j := by
                  ext
                  change (1 + e * (r - 1) + j.val) - (1 + e * (r - 1)) = j.val
                  omega
                rw [hidx] at hj'
                exact hj'.trans ha0.symm
              · apply p.1.2 f hf
                refine ⟨a, fun u hu => ?_⟩
                have hu' := ha (LinearHypertree.oldEmb u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
                simp only [canonicalCover, Equiv.Perm.one_apply] at hu'
                have hlt : (LinearHypertree.oldEmb u).val < 1 + e * (r - 1) := u.isLt
                rw [dite_eq_left hlt] at hu'
                exact hu'⟩
          left_inv := fun c => by
            apply Subtype.ext
            funext v
            by_cases hv : v.val < 1 + e * (r - 1)
            · simp only [dite_eq_left hv]
              rfl
            · simp only [dite_eq_right hv]
              apply congrArg c.1
              apply Fin.ext
              change 1 + e * (r - 1) + (v.val - (1 + e * (r - 1))) = v.val
              omega
          right_inv := fun ⟨⟨cOld, hcOld⟩, ⟨d, hd⟩⟩ => by
            have hfst : (⟨fun u => (if hv : (LinearHypertree.oldEmb u).val < 1 + e * (r - 1) then
                cOld ⟨(LinearHypertree.oldEmb u).val, hv⟩ else
                d ⟨(LinearHypertree.oldEmb u).val - (1 + e * (r - 1)), by
                  have hvlt := (LinearHypertree.oldEmb u).isLt
                  have hst := LinearHypertree.vertex_count_step r e
                  omega⟩), by
                intro f hf ⟨a, ha⟩
                apply hcOld f hf
                refine ⟨a, fun u hu => ?_⟩
                have hu' := ha u hu
                simp only [canonicalCover, Equiv.Perm.one_apply] at hu' ⊢
                have hlt : (LinearHypertree.oldEmb (e := e) u).val < 1 + e * (r - 1) := u.isLt
                rw [dite_eq_left hlt] at hu'
                exact hu'⟩ : {c : Fin (1 + e * (r - 1)) → Fin m //
                  HProper H (canonicalCover H m) c}) = ⟨cOld, hcOld⟩ := by
              apply Subtype.ext; funext u
              dsimp only
              have hlt : (LinearHypertree.oldEmb (e := e) u).val < 1 + e * (r - 1) := u.isLt
              rw [dite_eq_left hlt]; rfl
            refine Sigma.ext hfst ?_
            refine (Subtype.heq_iff_coe_eq (fun x => ?_)).mpr ?_
            · have hanc : (if hv : (LinearHypertree.oldEmb anchor).val < 1 + e * (r - 1) then
                  cOld ⟨(LinearHypertree.oldEmb anchor).val, hv⟩ else
                  d ⟨(LinearHypertree.oldEmb anchor).val - (1 + e * (r - 1)), by
                    have hvlt := (LinearHypertree.oldEmb anchor).isLt
                    have hst := LinearHypertree.vertex_count_step r e
                    omega⟩) = cOld anchor := by
                have hlt : (LinearHypertree.oldEmb (e := e) anchor).val < 1 + e * (r - 1) := anchor.isLt
                rw [dite_eq_left hlt]; rfl
              simp [hanc]
            · funext j
              have hnlt : ¬ ((LinearHypertree.newEmb (e := e) j).val < 1 + e * (r - 1)) := by
                change ¬ (1 + e * (r - 1) + j.val < 1 + e * (r - 1))
                omega
              simp only [dite_eq_right hnlt]
              apply congrArg d
              apply Fin.ext
              change (1 + e * (r - 1) + j.val) - (1 + e * (r - 1)) = j.val
              omega }
      have hfiber : ∀ x : Fin m,
          Fintype.card {d : Fin (r - 1) → Fin m // ∃ j : Fin (r - 1), d j ≠ x} =
            m ^ (r - 1) - 1 := by
        intro x
        have hcompl : Fintype.card {d : Fin (r - 1) → Fin m // ∃ j : Fin (r - 1), d j ≠ x} =
            Fintype.card {d : Fin (r - 1) → Fin m // d ≠ fun _ => x} := by
          refine Fintype.card_congr (Equiv.subtypeEquivRight fun d => ?_)
          constructor
          · rintro ⟨j, hj⟩ heq; exact hj (congrFun heq j)
          · intro hne
            by_contra hall
            push Not at hall
            exact hne (funext hall)
        rw [hcompl, Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
        have hsing : Fintype.card {d : Fin (r - 1) → Fin m // d = fun _ => x} = 1 := by
          let _ : Unique {d : Fin (r - 1) → Fin m // d = fun _ => x} :=
            ⟨⟨⟨fun _ => x, rfl⟩⟩, fun ⟨d, hd⟩ => Subtype.ext hd⟩
          exact Fintype.card_unique
        rw [hsing]
      change hDpCount H' (canonicalCover H' m) = m * (m ^ (r - 1) - 1) ^ (e + 1)
      unfold hDpCount
      refine (card_eq_card_of_equiv eSplit).trans ?_
      rw [Fintype.card_sigma]
      simp_rw [hfiber]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hOldCard : hChromCount H m =
          Fintype.card {c : Fin (1 + e * (r - 1)) → Fin m // HProper H (canonicalCover H m) c} :=
        card_eq_card_of_equiv (Equiv.refl _)
      rw [← hOldCard, ih, pow_succ, mul_assoc]

/-- **Exact Hypertree Theorem**: on any linear `r`-uniform hypertree `T` with `e` hyperedges
(`r ≥ 2`), `P_DP(T, m) = P(T, m) = m * (m ^ (r - 1) - 1) ^ e` for all `m`. -/
theorem hDpMin_hypertree_eq_hChromCount {r e : ℕ} (hr : 2 ≤ r)
    (T : LinearHypertree r e) (m : ℕ) :
    hDpMin (T.toHypergraph hr) m = hChromCount (T.toHypergraph hr) m ∧
      hChromCount (T.toHypergraph hr) m = m * (m ^ (r - 1) - 1) ^ e := by
  refine ⟨?_, hChromCount_hypertree hr T⟩
  apply le_antisymm (hDpMin_le_hChromCount _ m)
  refine le_hDpMin _ m _ fun σ => ?_
  rw [hDpCount_hypertree_eq_hChromCount hr T σ]

/-! ## Section 3: Exact Loose-Cycle Theorem -/

/-- Number of fixed points of a permutation `π : Equiv.Perm (Fin m)`. -/
def fixedCount {m : ℕ} (π : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter (fun x : Fin m => π x = x)).card

lemma fixedCount_le {m : ℕ} (π : Equiv.Perm (Fin m)) : fixedCount π ≤ m := by
  unfold fixedCount
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma fixedCount_one (m : ℕ) : fixedCount (1 : Equiv.Perm (Fin m)) = m := by
  simp [fixedCount]

/-- Cyclic shift permutation `x ↦ (x + 1) mod m` on `Fin m`, fixed-point-free for `m ≥ 2`. -/
def cyclicShift (m : ℕ) (hm : 2 ≤ m) : Equiv.Perm (Fin m) where
  toFun x := ⟨(x.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(x.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    ext
    simp only
    by_cases h : x.val + 1 < m
    · rw [Nat.mod_eq_of_lt h]
      have : x.val + 1 + m - 1 = x.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    · have hx : x.val = m - 1 := by omega
      have h1 : x.val + 1 = m := by omega
      rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega), hx]
  right_inv x := by
    ext
    simp only
    by_cases h : x.val = 0
    · have h1 : (x.val + m - 1) % m = m - 1 := by
        rw [h, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self, h]
    · have h1 : (x.val + m - 1) % m = x.val - 1 := by
        rw [show x.val + m - 1 = (x.val - 1) + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt x.isLt]

lemma fixedCount_cyclicShift (m : ℕ) (hm : 2 ≤ m) :
    fixedCount (cyclicShift m hm) = 0 := by
  unfold fixedCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have hv := congrArg Fin.val hx
  simp only [cyclicShift, Equiv.coe_fn_mk] at hv
  by_cases h : x.val + 1 < m
  · rw [Nat.mod_eq_of_lt h] at hv; omega
  · have h1 : x.val + 1 = m := by omega
    rw [h1, Nat.mod_self] at hv; omega

/-- Vertex type of the `r`-uniform loose cycle `C_L^(r)`:
`L` shared cycle vertices (`Sum.inl i`) and `L * (r - 2)` private vertices (`Sum.inr (i, j)`). -/
abbrev LooseCycleV (r L : ℕ) := Fin L ⊕ (Fin L × Fin (r - 2))

/-- Cyclic successor on `Fin L` (`L ≥ 3`). -/
def cycNext {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩

lemma cycNext_ne {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : cycNext hL i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext] at hv
  by_cases hlt : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have h1 : i.val + 1 = L := by omega
    rw [h1, Nat.mod_self] at hv; omega

/-- The `i`-th hyperedge of the `r`-uniform loose cycle `C_L^(r)`. -/
def looseEdge (r L : ℕ) (hL : 3 ≤ L) (i : Fin L) : Finset (LooseCycleV r L) :=
  insert (Sum.inl i)
    (insert (Sum.inl (cycNext hL i))
      (Finset.univ.map ⟨fun j : Fin (r - 2) => Sum.inr (i, j), fun _ _ h => by
        cases h; rfl⟩))

lemma looseEdge_card (r L : ℕ) (hr : 2 ≤ r) (hL : 3 ≤ L) (i : Fin L) :
    (looseEdge r L hL i).card = r := by
  unfold looseEdge
  have h1 : (Sum.inl (cycNext hL i) : LooseCycleV r L) ∉
      Finset.univ.map ⟨fun j : Fin (r - 2) => Sum.inr (i, j), fun _ _ h => by cases h; rfl⟩ := by
    simp
  have h2 : (Sum.inl i : LooseCycleV r L) ∉
      insert (Sum.inl (cycNext hL i))
        (Finset.univ.map ⟨fun j : Fin (r - 2) => Sum.inr (i, j), fun _ _ h => by cases h; rfl⟩) := by
    simp [(cycNext_ne hL i).symm]
  rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]
  omega

lemma looseEdge_injective (r L : ℕ) (hL : 3 ≤ L) :
    Function.Injective (looseEdge r L hL) := by
  intro i₁ i₂ h
  have hmem1 : (Sum.inl i₁ : LooseCycleV r L) ∈ looseEdge r L hL i₂ :=
    h ▸ Finset.mem_insert_self _ _
  have hmem2 : (Sum.inl (cycNext hL i₁) : LooseCycleV r L) ∈ looseEdge r L hL i₂ :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  simp only [looseEdge, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
    Sum.inl.injEq, reduceCtorEq, exists_false, or_false] at hmem1 hmem2
  rcases hmem1 with rfl | h1
  · rfl
  · rcases hmem2 with h2 | h2
    · exfalso
      have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      simp only [cycNext] at hv1 hv2
      by_cases ha : i₂.val + 1 < L <;> by_cases hb : i₁.val + 1 < L
      · rw [Nat.mod_eq_of_lt ha] at hv1
        rw [Nat.mod_eq_of_lt hb] at hv2
        omega
      · have hb' : i₁.val + 1 = L := by omega
        rw [Nat.mod_eq_of_lt ha] at hv1
        rw [hb', Nat.mod_self] at hv2
        omega
      · have ha' : i₂.val + 1 = L := by omega
        rw [ha', Nat.mod_self] at hv1
        rw [Nat.mod_eq_of_lt hb] at hv2
        omega
      · have ha' : i₂.val + 1 = L := by omega
        have hb' : i₁.val + 1 = L := by omega
        rw [ha', Nat.mod_self] at hv1
        rw [hb', Nat.mod_self] at hv2
        omega
    · exact (cycNext_ne hL i₁ (h2.trans h1.symm)).elim

/-- The `r`-uniform loose cycle `C_L^(r)` for any `r ≥ 2` and `L ≥ 3`. -/
def looseCycle (r L : ℕ) (hr : 2 ≤ r) (hL : 3 ≤ L) :
    UniformHypergraph (LooseCycleV r L) r where
  edges := Finset.univ.image (looseEdge r L hL)
  uniform := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact looseEdge_card r L hr hL i

/-- Edge transition permutation along the `i`-th edge of `C_L^(r)`. -/
def cycleStep {r L m : ℕ} (hr : 2 ≤ r) (hL : 3 ≤ L)
    (σ : HCover (looseCycle r L hr hL) m) (i : Fin L) : Equiv.Perm (Fin m) :=
  (σ.trans (looseEdge r L hL i) (Sum.inl (cycNext hL i))).symm *
    σ.trans (looseEdge r L hL i) (Sum.inl i)

/-- Partial holonomy product `π_{k-1} * ... * π_0`. -/
def cycleProd {r L m : ℕ} (hr : 2 ≤ r) (hL : 3 ≤ L)
    (σ : HCover (looseCycle r L hr hL) m) : ℕ → Equiv.Perm (Fin m)
  | 0 => 1
  | k + 1 =>
      if hk : k < L then cycleStep hr hL σ ⟨k, hk⟩ * cycleProd hr hL σ k
      else cycleProd hr hL σ k

/-- Cycle holonomy permutation `π_{L-1} * ... * π_1 * π_0` of a cover `σ` of `C_L^(r)`. -/
def cycleHolonomy {r L m : ℕ} (hr : 2 ≤ r) (hL : 3 ≤ L)
    (σ : HCover (looseCycle r L hr hL) m) : Equiv.Perm (Fin m) :=
  cycleProd hr hL σ L

lemma cycleHolonomy_canonical {r L m : ℕ} (hr : 2 ≤ r) (hL : 3 ≤ L) :
    cycleHolonomy hr hL (canonicalCover (looseCycle r L hr hL) m) = 1 := by
  suffices ∀ k : ℕ, cycleProd hr hL (canonicalCover (looseCycle r L hr hL) m) k = 1 from this L
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [cycleProd, ih]
      split_ifs with hk
      · change ((1 : Equiv.Perm (Fin m))⁻¹ * 1) * 1 = 1; simp
      · rfl

/-- Counting path-constrained colorings on `Fin n`: for any subset of active edges along a path
on `n` vertices (`n ≥ 1`), the number of consistent colorings is `m ^ (n - |active|)`. -/
private lemma card_path_constraints {m : ℕ} :
    ∀ (n : ℕ) (_hn : 1 ≤ n) (P : Fin (n - 1) → Prop) (π : Fin (n - 1) → Equiv.Perm (Fin m))
      {inst : Fintype {d : Fin n → Fin m //
        ∀ t : Fin (n - 1), P t → π t (d ⟨t.val, by omega⟩) = d ⟨t.val + 1, by omega⟩}},
      @Fintype.card _ inst = m ^ (n - (Finset.univ.filter P).card) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
      cases n with
      | zero =>
          intro _ P π _
          have hall : ∀ d : Fin 1 → Fin m,
              ∀ t : Fin 0, P t → π t (d ⟨t.val, by omega⟩) = d ⟨t.val + 1, by omega⟩ :=
            fun _ t => Fin.elim0 t
          exact (card_eq_card_of_equiv (Equiv.subtypeUnivEquiv hall)).trans (by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; simp)
      | succ k =>
          intro _ P π _
          let P' : Fin k → Prop := fun t => P ⟨t.val, by omega⟩
          let π' : Fin k → Equiv.Perm (Fin m) := fun t => π ⟨t.val, by omega⟩
          let lastIdx : Fin (k + 1) := ⟨k, by omega⟩
          have hcardP : (Finset.univ.filter P).card =
              (Finset.univ.filter P').card + (if P lastIdx then 1 else 0) := by
            let eFin : Fin (k + 1) ≃ Option (Fin k) :=
              { toFun := fun t => if h : t.val < k then some ⟨t.val, h⟩ else none
                invFun := fun o => o.elim lastIdx (fun t => ⟨t.val, by omega⟩)
                left_inv := fun t => by
                  by_cases h : t.val < k
                  · simp [dite_eq_left h]
                  · simp only [dite_eq_right h, Option.elim_none]
                    ext; simp [lastIdx]; omega
                right_inv := fun o => by
                  cases o with
                  | none => simp [lastIdx]
                  | some t => simp [t.isLt] }
            rw [← Fintype.card_subtype, ← Fintype.card_subtype]
            have h1 : Fintype.card {t : Fin (k + 1) // P t} =
                Fintype.card {o : Option (Fin k) // o.elim (P lastIdx) P'} := by
              refine Fintype.card_congr (Equiv.subtypeEquiv eFin fun t => ?_)
              by_cases h : t.val < k
              · simp [eFin, dite_eq_left h, P']
              · have ht : t = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
                change P t ↔ (if h' : t.val < k then some ⟨t.val, h'⟩ else none).elim (P lastIdx) P'
                rw [dite_eq_right h, Option.elim_none, ht]
            change Fintype.card {t : Fin (k + 1) // P t} =
              Fintype.card {t : Fin k // P' t} + if P lastIdx then 1 else 0
            rw [h1]
            let eOpt : {o : Option (Fin k) // o.elim (P lastIdx) P'} ≃
                {t : Fin k // P' t} ⊕ {u : Unit // P lastIdx} :=
              { toFun := fun o => match o with
                  | ⟨none, h⟩ => Sum.inr ⟨(), h⟩
                  | ⟨some t, h⟩ => Sum.inl ⟨t, h⟩
                invFun := fun s => match s with
                  | Sum.inl ⟨t, h⟩ => ⟨some t, h⟩
                  | Sum.inr ⟨(), h⟩ => ⟨none, h⟩
                left_inv := fun ⟨o, _⟩ => by cases o <;> rfl
                right_inv := fun s => by rcases s with ⟨t, _⟩ | ⟨⟨⟩, _⟩ <;> rfl }
            rw [Fintype.card_congr eOpt, Fintype.card_sum]
            congr 1
            by_cases hlast : P lastIdx
            · rw [ite_eq_left hlast]
              let _ : Unique {u : Unit // P lastIdx} :=
                ⟨⟨⟨(), hlast⟩⟩, fun ⟨⟨⟩, _⟩ => rfl⟩
              exact Fintype.card_unique
            · rw [ite_eq_right hlast]
              exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h⟩ => hlast h⟩
          have hle : (Finset.univ.filter P').card ≤ k :=
            (Finset.card_filter_le _ _).trans (by simp)
          by_cases hlast : P lastIdx
          · -- Last edge constrained: `d (k+1)` uniquely determined
            let eStep : {d : Fin (k + 2) → Fin m //
                ∀ t : Fin (k + 1), P t → π t (d ⟨t.val, by omega⟩) = d ⟨t.val + 1, by omega⟩} ≃
                {d : Fin (k + 1) → Fin m //
                ∀ t : Fin k, P' t → π' t (d ⟨t.val, by omega⟩) = d ⟨t.val + 1, by omega⟩} :=
              { toFun := fun d => ⟨fun i => d.1 ⟨i.val, by omega⟩, fun t ht => d.2 ⟨t.val, by omega⟩ ht⟩
                invFun := fun d =>
                  ⟨fun i => if hi : i.val < k + 1 then d.1 ⟨i.val, hi⟩
                    else π lastIdx (d.1 ⟨k, by omega⟩), by
                    intro t ht
                    by_cases htk : t.val < k
                    · have h1 : t.val < k + 1 := by omega
                      have h2 : t.val + 1 < k + 1 := by omega
                      simp only [dite_eq_left h1, dite_eq_left h2]
                      exact d.2 ⟨t.val, htk⟩ ht
                    · have hteq : t = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
                      subst hteq
                      have h1 : k < k + 1 := by omega
                      have h2 : ¬ (k + 1 < k + 1) := by omega
                      simp only [lastIdx, dite_eq_left h1, dite_eq_right h2]⟩
                left_inv := fun d => by
                  apply Subtype.ext; funext i
                  by_cases hi : i.val < k + 1
                  · change (if h : i.val < k + 1 then d.1 ⟨i.val, by omega⟩ else _) = d.1 i
                    rw [dite_eq_left hi]
                  · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
                    change (if h : i.val < k + 1 then _ else π lastIdx (d.1 ⟨k, by omega⟩)) = d.1 i
                    rw [dite_eq_right hi, hi']
                    exact d.2 lastIdx hlast
                right_inv := fun d => by
                  apply Subtype.ext; funext i
                  change (if h : i.val < k + 1 then d.1 ⟨i.val, h⟩ else _) = d.1 i
                  rw [dite_eq_left i.isLt] }
            refine (card_eq_card_of_equiv eStep).trans ((ih (by omega) P' π').trans ?_)
            rw [hcardP, ite_eq_left hlast]
            congr 1; omega
          · -- Last edge unconstrained: `d (k+1)` completely free
            let eStep : {d : Fin (k + 2) → Fin m //
                ∀ t : Fin (k + 1), P t → π t (d ⟨t.val, by omega⟩) = d ⟨t.val + 1, by omega⟩} ≃
                {d : Fin (k + 1) → Fin m //
                ∀ t : Fin k, P' t → π' t (d ⟨t.val, by omega⟩) = d ⟨t.val + 1, by omega⟩} × Fin m :=
              { toFun := fun d =>
                  (⟨fun i => d.1 ⟨i.val, by omega⟩, fun t ht => d.2 ⟨t.val, by omega⟩ ht⟩,
                   d.1 ⟨k + 1, by omega⟩)
                invFun := fun p =>
                  ⟨fun i => if hi : i.val < k + 1 then p.1.1 ⟨i.val, hi⟩ else p.2, by
                    intro t ht
                    have htk : t.val < k := by
                      by_contra hc
                      have : t = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
                      exact hlast (this ▸ ht)
                    have h1 : t.val < k + 1 := by omega
                    have h2 : t.val + 1 < k + 1 := by omega
                    simp only [dite_eq_left h1, dite_eq_left h2]
                    exact p.1.2 ⟨t.val, htk⟩ ht⟩
                left_inv := fun d => by
                  apply Subtype.ext; funext i
                  by_cases hi : i.val < k + 1
                  · change (if h : i.val < k + 1 then d.1 ⟨i.val, by omega⟩ else _) = d.1 i
                    rw [dite_eq_left hi]
                  · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
                    change (if h : i.val < k + 1 then _ else d.1 ⟨k + 1, by omega⟩) = d.1 i
                    rw [dite_eq_right hi, hi']
                right_inv := fun ⟨d, y⟩ => by
                  apply Prod.ext
                  · apply Subtype.ext; funext i
                    change (if h : i.val < k + 1 then d.1 ⟨i.val, h⟩ else y) = d.1 i
                    rw [dite_eq_left i.isLt]
                  · change (if h : k + 1 < k + 1 then _ else y) = y
                    rw [dite_eq_right (by omega)] }
            refine (card_eq_card_of_equiv eStep).trans ?_
            rw [Fintype.card_prod, Fintype.card_fin]
            have hih : Fintype.card {d : Fin (k + 1) → Fin m //
                ∀ t : Fin k, P' t → π' t (d ⟨t.val, by omega⟩) = d ⟨t.val + 1, by omega⟩} =
                m ^ (k + 1 - (Finset.univ.filter P').card) := ih (by omega) P' π'
            rw [hih, hcardP, ite_eq_right hlast, add_zero]
            have hexp : k + 1 + 1 - (Finset.univ.filter P').card =
                (k + 1 - (Finset.univ.filter P').card) + 1 := by omega
            rw [hexp, pow_succ]

/-- Binomial identity over `ℤ`: `∑_{S ⊆ s} (-1)^|S| * a^(|s| - |S|) = (a - 1)^|s|`. -/
private lemma sum_powerset_binomial {α : Type*} [DecidableEq α] (s : Finset α) (a : ℤ) :
    ∑ S ∈ s.powerset, (-1 : ℤ) ^ S.card * a ^ (s.card - S.card) = (a - 1) ^ s.card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.card_insert_of_notMem hxs]
        have h1 : ∑ S ∈ s.powerset, (-1 : ℤ) ^ S.card * a ^ (s.card + 1 - S.card) =
            a * ∑ S ∈ s.powerset, (-1 : ℤ) ^ S.card * a ^ (s.card - S.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
          have hsub : s.card + 1 - S.card = (s.card - S.card) + 1 := by omega
          rw [hsub, pow_succ]; ring
        have h2 : ∑ S ∈ s.powerset.image (insert x),
            (-1 : ℤ) ^ S.card * a ^ (s.card + 1 - S.card) =
            -(∑ S ∈ s.powerset, (-1 : ℤ) ^ S.card * a ^ (s.card - S.card)) := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun S hS => ?_
            have hxS : x ∉ S := fun h => hxs (Finset.mem_powerset.mp hS h)
            rw [Finset.card_insert_of_notMem hxS, pow_succ]
            have : s.card + 1 - (S.card + 1) = s.card - S.card := by omega
            rw [this]; ring
          · intro A hA B hB hAB
            have hxA : x ∉ A := fun h => hxs (Finset.mem_powerset.mp hA h)
            have hxB : x ∉ B := fun h => hxs (Finset.mem_powerset.mp hB h)
            have := congrArg (fun t => t.erase x) hAB
            simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this
        rw [h1, h2, ih, pow_succ]; ring
      · rw [Finset.disjoint_left]
        intro A hA hA'
        rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
        exact hxs (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

/-- **Exact Loose-Cycle Formula**: for EVERY `r ≥ 2`, `L ≥ 3`, `m`, and EVERY `m`-fold cover `σ`
of the `r`-uniform loose cycle `C_L^(r)`,
`(Z(C_L^(r), σ) : ℤ) = (m^(r-1) - 1)^L + (-1)^L * (fixedCount(cycleHolonomy σ) - 1)`. -/
theorem hDpCount_looseCycle_exact {r L m : ℕ} (hr : 2 ≤ r) (hL : 3 ≤ L)
    (σ : HCover (looseCycle r L hr hL) m) :
    (hDpCount (looseCycle r L hr hL) σ : ℤ) =
      ((m : ℤ) ^ (r - 1) - 1) ^ L +
        (-1 : ℤ) ^ L * ((fixedCount (cycleHolonomy hr hL σ) : ℤ) - 1) := by
  let H := looseCycle r L hr hL
  rw [hDpCount_eq_sum_powerset H σ]
  -- Reindex `H.edges.powerset` by `S : Finset (Fin L)` via `S ↦ S.image (looseEdge r L hL)`.
  have hinjE : Function.Injective (looseEdge r L hL) := looseEdge_injective r L hL
  have hpow : H.edges.powerset =
      (Finset.univ : Finset (Fin L)).powerset.image (Finset.image (looseEdge r L hL)) := by
    ext A
    simp only [H, looseCycle, Finset.mem_powerset, Finset.mem_image, Finset.subset_univ, true_and]
    constructor
    · intro hA
      refine ⟨Finset.univ.filter (fun i : Fin L => looseEdge r L hL i ∈ A), ?_⟩
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro he
        rcases Finset.mem_image.mp (hA he) with ⟨i, _, rfl⟩
        exact ⟨i, he, rfl⟩
    · rintro ⟨S, rfl⟩ e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hImgInj : Function.Injective (Finset.image (looseEdge r L hL)) := by
    intro A B hAB
    ext i
    have hmem := Finset.ext_iff.mp hAB (looseEdge r L hL i)
    simpa [Finset.mem_image, hinjE.eq_iff] using hmem
  rw [hpow, Finset.sum_image (fun _ _ _ _ h => hImgInj h)]
  -- Factor `hN H σ (S.image looseEdge)` into private vertices and cycle constraints.
  have hN_factor : ∀ S : Finset (Fin L),
      hN H σ (S.image (looseEdge r L hL)) =
        m ^ ((r - 2) * (L - S.card)) *
          Fintype.card {c : Fin L → Fin m //
            ∀ i ∈ S, cycleStep hr hL σ i (c i) = c (cycNext hL i)} := by
    intro S
    unfold hN
    let eFac : {c : LooseCycleV r L → Fin m // ∀ e ∈ S.image (looseEdge r L hL), HForbidden σ e c} ≃
        {c : Fin L → Fin m // ∀ i ∈ S, cycleStep hr hL σ i (c i) = c (cycNext hL i)} ×
          ({i : Fin L // i ∉ S} × Fin (r - 2) → Fin m) :=
      { toFun := fun c =>
          (⟨fun i => c.1 (Sum.inl i), fun i hi => by
            obtain ⟨a, ha⟩ := c.2 (looseEdge r L hL i) (Finset.mem_image_of_mem _ hi)
            have h1 := ha (Sum.inl i) (Finset.mem_insert_self _ _)
            have h2 := ha (Sum.inl (cycNext hL i))
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            simp only [cycleStep, Equiv.Perm.mul_apply, Equiv.symm_apply_eq]
            exact h1.trans h2.symm⟩,
           fun p => c.1 (Sum.inr (p.1.1, p.2)))
        invFun := fun q =>
          ⟨fun v => match v with
            | Sum.inl i => q.1.1 i
            | Sum.inr (i, j) =>
                if hi : i ∈ S then
                  (σ.trans (looseEdge r L hL i) (Sum.inr (i, j))).symm
                    (σ.trans (looseEdge r L hL i) (Sum.inl i) (q.1.1 i))
                else q.2 (⟨i, hi⟩, j), by
            intro e he
            rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
            refine ⟨σ.trans (looseEdge r L hL i) (Sum.inl i) (q.1.1 i), fun v hv => ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · rfl
            · rcases Finset.mem_insert.mp hv' with rfl | hv''
              · have hstep := q.1.2 i hi
                simp only [cycleStep, Equiv.Perm.mul_apply, Equiv.symm_apply_eq] at hstep
                exact hstep.symm
              · rcases Finset.mem_map.mp hv'' with ⟨j, _, rfl⟩
                change (σ.trans (looseEdge r L hL i) (Sum.inr (i, j)))
                  (if hi' : i ∈ S then
                    (σ.trans (looseEdge r L hL i) (Sum.inr (i, j))).symm
                      (σ.trans (looseEdge r L hL i) (Sum.inl i) (q.1.1 i))
                  else q.2 (⟨i, hi'⟩, j)) = _
                rw [dite_eq_left hi, Equiv.apply_symm_apply]⟩
        left_inv := fun c => by
          apply Subtype.ext; funext v
          rcases v with i | ⟨i, j⟩
          · rfl
          · by_cases hi : i ∈ S
            · simp only [dite_eq_left hi]
              obtain ⟨a, ha⟩ := c.2 (looseEdge r L hL i) (Finset.mem_image_of_mem _ hi)
              have h1 := ha (Sum.inl i) (Finset.mem_insert_self _ _)
              have h2 := ha (Sum.inr (i, j))
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
              rw [h1, ← h2, Equiv.symm_apply_apply]
            · simp only [dite_eq_right hi]
        right_inv := fun ⟨c, d⟩ => by
          apply Prod.ext
          · apply Subtype.ext; rfl
          · funext ⟨⟨i, hi⟩, j⟩
            simp [dite_eq_right hi] }
    refine (card_eq_card_of_equiv eFac).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, mul_comm, mul_comm (L - S.card)]
  -- Evaluate cycle-constraint count for proper subsets `S ≠ univ`.
  have hProperS : ∀ S : Finset (Fin L), S ≠ Finset.univ →
      Fintype.card {c : Fin L → Fin m //
        ∀ i ∈ S, cycleStep hr hL σ i (c i) = c (cycNext hL i)} = m ^ (L - S.card) := by
    intro S hSne
    have hnotall : ∃ k₀ : Fin L, k₀ ∉ S := by
      by_contra h
      push Not at h
      exact hSne (Finset.eq_univ_of_forall h)
    obtain ⟨k₀, hk₀⟩ := hnotall
    let pos : Fin L ≃ Fin L :=
      { toFun := fun t => ⟨(k₀.val + 1 + t.val) % L, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + L - (k₀.val + 1) % L) % L, Nat.mod_lt _ (by omega)⟩
        left_inv := fun t => by
          ext; simp only
          have hmod : (k₀.val + 1 + t.val) % L + L - (k₀.val + 1) % L =
              (k₀.val + 1 + t.val) % L + (L - (k₀.val + 1) % L) := by
            have := Nat.mod_lt (k₀.val + 1) (show 0 < L by omega); omega
          rw [hmod]
          have h1 : ((k₀.val + 1 + t.val) % L + (L - (k₀.val + 1) % L)) % L =
              ((k₀.val + 1 + t.val) + (L - (k₀.val + 1) % L)) % L := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1]
          have h2 : (k₀.val + 1 + t.val) + (L - (k₀.val + 1) % L) =
              t.val + (k₀.val + 1 - (k₀.val + 1) % L + L) := by
            have := Nat.mod_le (k₀.val + 1) L
            have := Nat.mod_lt (k₀.val + 1) (show 0 < L by omega)
            omega
          rw [h2]
          have hdvd : L ∣ (k₀.val + 1 - (k₀.val + 1) % L + L) := by
            have hdiv := Nat.div_add_mod (k₀.val + 1) L
            refine ⟨(k₀.val + 1) / L + 1, ?_⟩
            have hmul : L * ((k₀.val + 1) / L + 1) = L * ((k₀.val + 1) / L) + L := by ring
            omega
          rcases hdvd with ⟨q, hq⟩
          rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
        right_inv := fun i => by
          ext; simp only
          have h1 : (k₀.val + 1 + (i.val + L - (k₀.val + 1) % L) % L) % L =
              ((k₀.val + 1) % L + (i.val + L - (k₀.val + 1) % L)) % L := by
            rw [Nat.add_mod (k₀.val + 1), Nat.mod_mod]
            symm
            rw [Nat.add_mod ((k₀.val + 1) % L), Nat.mod_mod]
          rw [h1]
          have hlt := Nat.mod_lt (k₀.val + 1) (show 0 < L by omega)
          have h2 : (k₀.val + 1) % L + (i.val + L - (k₀.val + 1) % L) = i.val + L := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
    have hpos_last : pos ⟨L - 1, by omega⟩ = k₀ := by
      ext; simp only [pos, Equiv.coe_fn_mk]
      have : k₀.val + 1 + (L - 1) = k₀.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt]
    have hpos_step : ∀ t : Fin (L - 1),
        cycNext hL (pos ⟨t.val, by omega⟩) = pos ⟨t.val + 1, by omega⟩ := by
      intro t
      ext; simp only [cycNext, pos, Equiv.coe_fn_mk]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    let P : Fin (L - 1) → Prop := fun t => pos ⟨t.val, by omega⟩ ∈ S
    let π : Fin (L - 1) → Equiv.Perm (Fin m) := fun t => cycleStep hr hL σ (pos ⟨t.val, by omega⟩)
    let ePath : {c : Fin L → Fin m //
        ∀ i ∈ S, cycleStep hr hL σ i (c i) = c (cycNext hL i)} ≃
        {d : Fin L → Fin m //
        ∀ t : Fin (L - 1), P t → π t (d ⟨t.val, by omega⟩) = d ⟨t.val + 1, by omega⟩} :=
      { toFun := fun c => ⟨fun t => c.1 (pos t), fun t ht => by
          have := c.2 (pos ⟨t.val, by omega⟩) ht
          rwa [hpos_step t] at this⟩
        invFun := fun d => ⟨fun i => d.1 (pos.symm i), fun i hi => by
          let t := pos.symm i
          have ht : pos t = i := pos.apply_symm_apply i
          have htne : t.val < L - 1 := by
            by_contra hc
            have hteq : t = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
            rw [hteq, hpos_last] at ht
            exact hk₀ (ht ▸ hi)
          have hP : P ⟨t.val, htne⟩ := by simpa [P, ht] using hi
          have hd := d.2 ⟨t.val, htne⟩ hP
          have hstep := hpos_step ⟨t.val, htne⟩
          have hsym1 : pos.symm i = ⟨t.val, by omega⟩ := Fin.ext rfl
          have hsym2 : pos.symm (cycNext hL i) = ⟨t.val + 1, by omega⟩ := by
            apply pos.injective
            rw [pos.apply_symm_apply]
            have hti : pos ⟨t.val, by omega⟩ = i := ht
            exact (congrArg (cycNext hL) hti.symm).trans hstep
          change cycleStep hr hL σ i (d.1 (pos.symm i)) = d.1 (pos.symm (cycNext hL i))
          rw [hsym1, hsym2]
          simpa [π, ht] using hd⟩
        left_inv := fun c => Subtype.ext (funext fun i => by simp)
        right_inv := fun d => Subtype.ext (funext fun t => by simp) }
    have hpathCard : Fintype.card {c : Fin L → Fin m //
        ∀ i ∈ S, cycleStep hr hL σ i (c i) = c (cycNext hL i)} =
        m ^ (L - (Finset.univ.filter P).card) := by
      refine (card_eq_card_of_equiv ePath).trans ((card_path_constraints L (by omega) P π).trans ?_)
      congr 3
      apply Finset.filter_congr_decidable
    rw [hpathCard]
    congr 2
    -- Show `(univ.filter P).card = S.card` since `k₀ ∉ S`.
    rw [← Fintype.card_subtype, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun t => ⟨pos ⟨t.1.val, by omega⟩, t.2⟩
        invFun := fun i =>
          have hlt : (pos.symm i.1).val < L - 1 := by
            by_contra hc
            have hteq : pos.symm i.1 = ⟨L - 1, by omega⟩ :=
              Fin.ext (by dsimp; have := (pos.symm i.1).isLt; omega)
            have : i.1 = k₀ := by rw [← pos.apply_symm_apply i.1, hteq, hpos_last]
            exact hk₀ (this ▸ i.2)
          ⟨⟨(pos.symm i.1).val, hlt⟩, by simp⟩
        left_inv := fun t => by
          apply Subtype.ext; ext
          change (pos.symm (pos ⟨t.1.val, _⟩)).val = t.1.val
          rw [pos.symm_apply_apply]
        right_inv := fun i => by
          apply Subtype.ext
          change pos (pos.symm i.1) = i.1
          exact pos.apply_symm_apply i.1 }
  -- Helper for unfolding `cycleProd` at `L`.
  have hprodL : cycleHolonomy hr hL σ =
      cycleStep hr hL σ ⟨L - 1, by omega⟩ * cycleProd hr hL σ (L - 1) := by
    unfold cycleHolonomy
    have hL1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [show cycleProd hr hL σ L = cycleProd hr hL σ ((L - 1) + 1) from
      congrArg (cycleProd hr hL σ) hL1]
    simp only [cycleProd, dite_eq_left (show L - 1 < L by omega)]
  -- Evaluate cycle-constraint count for `S = univ`: equals `fixedCount (cycleHolonomy σ)`.
  have hFullS : Fintype.card {c : Fin L → Fin m //
      ∀ i ∈ (Finset.univ : Finset (Fin L)), cycleStep hr hL σ i (c i) = c (cycNext hL i)} =
      fixedCount (cycleHolonomy hr hL σ) := by
    have hprop : ∀ c : Fin L → Fin m,
        (∀ i : Fin L, cycleStep hr hL σ i (c i) = c (cycNext hL i)) →
        ∀ k : ℕ, (hk : k < L) → c ⟨k, hk⟩ = cycleProd hr hL σ k (c ⟨0, by omega⟩) := by
      intro c hc k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hstep := hc ⟨k, by omega⟩
          have hnext : cycNext hL ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
            ext; simp [cycNext, Nat.mod_eq_of_lt hk]
          rw [hnext] at hstep
          rw [← hstep, hprev]
          simp [cycleProd, dite_eq_left (show k < L by omega), Equiv.Perm.mul_apply]
    let eFix : {c : Fin L → Fin m //
        ∀ i ∈ (Finset.univ : Finset (Fin L)), cycleStep hr hL σ i (c i) = c (cycNext hL i)} ≃
        {x : Fin m // cycleHolonomy hr hL σ x = x} :=
      { toFun := fun c => ⟨c.1 ⟨0, by omega⟩, by
          have hc : ∀ i : Fin L, cycleStep hr hL σ i (c.1 i) = c.1 (cycNext hL i) :=
            fun i => c.2 i (Finset.mem_univ i)
          have hlast := hprop c.1 hc (L - 1) (by omega)
          have hstep := hc ⟨L - 1, by omega⟩
          have hnext : cycNext hL ⟨L - 1, by omega⟩ = ⟨0, by omega⟩ := by
            ext; simp only [cycNext]
            have : L - 1 + 1 = L := by omega
            rw [this, Nat.mod_self]
          rw [hnext] at hstep
          rw [hprodL, Equiv.Perm.mul_apply, ← hlast, hstep]⟩
        invFun := fun x => ⟨fun i => cycleProd hr hL σ i.val x.1, fun i _ => by
          by_cases hlt : i.val + 1 < L
          · have hnext : cycNext hL i = ⟨i.val + 1, hlt⟩ := by
              ext; simp [cycNext, Nat.mod_eq_of_lt hlt]
            change cycleStep hr hL σ i (cycleProd hr hL σ i.val x.1) =
              cycleProd hr hL σ (cycNext hL i).val x.1
            rw [hnext]
            simp [cycleProd, Equiv.Perm.mul_apply]
          · have hi : i = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
            have hnext : cycNext hL i = ⟨0, by omega⟩ := by
              ext; simp only [cycNext]
              have hval : i.val + 1 = L := by omega
              rw [hval, Nat.mod_self]
            have hstep_eq : ∀ a b : Fin L, a = b →
                cycleStep hr hL σ a (cycleProd hr hL σ a.val x.1) =
                  cycleStep hr hL σ b (cycleProd hr hL σ b.val x.1) := by
              rintro a _ rfl; rfl
            change cycleStep hr hL σ i (cycleProd hr hL σ i.val x.1) =
              cycleProd hr hL σ (cycNext hL i).val x.1
            rw [hnext, hstep_eq i ⟨L - 1, by omega⟩ hi]
            have hfix : (cycleStep hr hL σ ⟨L - 1, by omega⟩ * cycleProd hr hL σ (L - 1)) x.1 = x.1 :=
              (congrFun (congrArg DFunLike.coe hprodL.symm) x.1).trans x.2
            exact hfix⟩
        left_inv := fun c => Subtype.ext (funext fun i =>
          (hprop c.1 (fun j => c.2 j (Finset.mem_univ j)) i.val i.isLt).symm)
        right_inv := fun x => Subtype.ext rfl }
    exact (card_eq_card_of_equiv eFix).trans (Fintype.card_subtype _)
  -- Split the powerset sum at `S = univ` and evaluate via the binomial identity.
  have hUmem : (Finset.univ : Finset (Fin L)) ∈ (Finset.univ : Finset (Fin L)).powerset :=
    Finset.mem_powerset.mpr (Finset.Subset.refl _)
  rw [← Finset.add_sum_erase _ _ hUmem]
  have hbinom := sum_powerset_binomial (Finset.univ : Finset (Fin L)) ((m : ℤ) ^ (r - 1))
  rw [Finset.card_univ, Fintype.card_fin] at hbinom
  rw [← Finset.add_sum_erase _ _ hUmem] at hbinom
  have hsum_eq :
      ∑ S ∈ (Finset.univ : Finset (Fin L)).powerset.erase Finset.univ,
        (-1 : ℤ) ^ (S.image (looseEdge r L hL)).card *
          (hN H σ (S.image (looseEdge r L hL)) : ℤ) =
      ∑ S ∈ (Finset.univ : Finset (Fin L)).powerset.erase Finset.univ,
        (-1 : ℤ) ^ S.card * ((m : ℤ) ^ (r - 1)) ^ (L - S.card) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSne : S ≠ Finset.univ := (Finset.mem_erase.mp hS).1
    rw [Finset.card_image_of_injective _ hinjE, hN_factor S, hProperS S hSne]
    push_cast
    rw [← pow_mul, ← pow_add]
    have hexp : (r - 2) * (L - S.card) + (L - S.card) = (r - 1) * (L - S.card) := by
      have : r - 1 = (r - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    rw [hexp, pow_mul]
  rw [hsum_eq]
  have hUterm :
      (-1 : ℤ) ^ ((Finset.univ : Finset (Fin L)).image (looseEdge r L hL)).card *
        (hN H σ ((Finset.univ : Finset (Fin L)).image (looseEdge r L hL)) : ℤ) =
      (-1 : ℤ) ^ L * (fixedCount (cycleHolonomy hr hL σ) : ℤ) := by
    rw [Finset.card_image_of_injective _ hinjE, Finset.card_univ, Fintype.card_fin,
      hN_factor Finset.univ, Finset.card_univ, Fintype.card_fin, Nat.sub_self, mul_zero,
      pow_zero, one_mul, hFullS]
  rw [hUterm]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one] at hbinom
  linarith

/-- For EVERY odd `L ≥ 3`, `r ≥ 2`, `m ≥ 1`, `P_DP(C_L^(r), m) = P(C_L^(r), m)`. -/
theorem hDpMin_looseCycle_odd {r L : ℕ} (hr : 2 ≤ r) (hL : 3 ≤ L) (hodd : Odd L) (m : ℕ) :
    hDpMin (looseCycle r L hr hL) m = hChromCount (looseCycle r L hr hL) m := by
  apply le_antisymm (hDpMin_le_hChromCount _ m)
  refine le_hDpMin _ m _ fun σ => ?_
  have h1 := hDpCount_looseCycle_exact hr hL σ
  have h2 := hDpCount_looseCycle_exact hr hL (canonicalCover (looseCycle r L hr hL) m)
  rw [cycleHolonomy_canonical, fixedCount_one] at h2
  have hneg : (-1 : ℤ) ^ L = -1 := hodd.neg_one_pow
  rw [hneg] at h1 h2
  have hle : fixedCount (cycleHolonomy hr hL σ) ≤ m := fixedCount_le _
  change hDpCount (looseCycle r L hr hL) (canonicalCover _ m) ≤ hDpCount _ σ
  omega

/-- For EVERY even `L ≥ 4`, `r ≥ 2`, `m ≥ 2`, `P_DP(C_L^(r), m) + m = P(C_L^(r), m)`. -/
theorem hDpMin_looseCycle_even {r L : ℕ} (hr : 2 ≤ r) (hL : 4 ≤ L) (heven : Even L)
    (m : ℕ) (hm : 2 ≤ m) :
    hDpMin (looseCycle r L hr (by omega)) m + m =
      hChromCount (looseCycle r L hr (by omega)) m := by
  have hL3 : 3 ≤ L := by omega
  have hpos : (-1 : ℤ) ^ L = 1 := heven.neg_one_pow
  have hcanon := hDpCount_looseCycle_exact hr hL3 (canonicalCover (looseCycle r L hr hL3) m)
  rw [cycleHolonomy_canonical, fixedCount_one, hpos] at hcanon
  -- Construct a cover with holonomy = `cyclicShift m hm` (0 fixed points).
  let σ0 : HCover (looseCycle r L hr hL3) m :=
    { trans := fun e v =>
        if e = looseEdge r L hL3 ⟨0, by omega⟩ ∧ v = Sum.inl ⟨0, by omega⟩ then
          cyclicShift m hm
        else 1 }
  have hstep0 : cycleStep hr hL3 σ0 ⟨0, by omega⟩ = cyclicShift m hm := by
    unfold cycleStep
    have hne : (Sum.inl (cycNext hL3 ⟨0, by omega⟩) : LooseCycleV r L) ≠ Sum.inl ⟨0, by omega⟩ :=
      fun h => cycNext_ne hL3 ⟨0, by omega⟩ (Sum.inl.inj h)
    have h1 : σ0.trans (looseEdge r L hL3 ⟨0, by omega⟩) (Sum.inl (cycNext hL3 ⟨0, by omega⟩)) = 1 := by
      simp [σ0, hne]
    have h2 : σ0.trans (looseEdge r L hL3 ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) = cyclicShift m hm := by
      simp [σ0]
    rw [h1, h2]; change (1 : Equiv.Perm (Fin m))⁻¹ * cyclicShift m hm = cyclicShift m hm; simp
  have hstep_pos : ∀ i : Fin L, i ≠ ⟨0, by omega⟩ → cycleStep hr hL3 σ0 i = 1 := by
    intro i hi
    unfold cycleStep
    have hene : looseEdge r L hL3 i ≠ looseEdge r L hL3 ⟨0, by omega⟩ :=
      fun h => hi (looseEdge_injective r L hL3 h)
    have h1 : σ0.trans (looseEdge r L hL3 i) (Sum.inl (cycNext hL3 i)) = 1 := by simp [σ0, hene]
    have h2 : σ0.trans (looseEdge r L hL3 i) (Sum.inl i) = 1 := by simp [σ0, hene]
    rw [h1, h2]; change (1 : Equiv.Perm (Fin m))⁻¹ * 1 = 1; simp
  have hhol0 : cycleHolonomy hr hL3 σ0 = cyclicShift m hm := by
    suffices ∀ k : ℕ, 1 ≤ k → cycleProd hr hL3 σ0 k = cyclicShift m hm from this L (by omega)
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero =>
            simp only [cycleProd, dite_eq_left (show 0 < L by omega)]
            change cycleStep hr hL3 σ0 ⟨0, by omega⟩ * 1 = cyclicShift m hm
            rw [hstep0, mul_one]
        | succ k' =>
            change (if hlt : k' + 1 < L then
                cycleStep hr hL3 σ0 ⟨k' + 1, hlt⟩ * cycleProd hr hL3 σ0 (k' + 1)
              else cycleProd hr hL3 σ0 (k' + 1)) = cyclicShift m hm
            rw [ih (by omega)]
            split_ifs with hlt
            · rw [hstep_pos ⟨k' + 1, hlt⟩ (by intro h; have := congrArg Fin.val h; simp at this),
                one_mul]
            · rfl
  have h0 := hDpCount_looseCycle_exact hr hL3 σ0
  rw [hhol0, fixedCount_cyclicShift m hm, hpos] at h0
  have hle : hDpMin (looseCycle r L hr hL3) m ≤ hDpCount (looseCycle r L hr hL3) σ0 :=
    hDpMin_le _ σ0
  have hge : hDpCount (looseCycle r L hr hL3) σ0 ≤ hDpMin (looseCycle r L hr hL3) m := by
    refine le_hDpMin _ m _ fun σ => ?_
    have hσ := hDpCount_looseCycle_exact hr hL3 σ
    rw [hpos] at hσ
    omega
  have hmin_eq : hDpMin (looseCycle r L hr hL3) m = hDpCount (looseCycle r L hr hL3) σ0 :=
    le_antisymm hle hge
  change hDpMin (looseCycle r L hr hL3) m + m = hDpCount (looseCycle r L hr hL3) (canonicalCover _ m)
  omega

/-- Strict separation `P_DP(C_L^(r), m) < P(C_L^(r), m)` for all even `L ≥ 4`, `r ≥ 2`, `m ≥ 2`. -/
theorem hDpMin_looseCycle_even_lt {r L : ℕ} (hr : 2 ≤ r) (hL : 4 ≤ L) (heven : Even L)
    (m : ℕ) (hm : 2 ≤ m) :
    hDpMin (looseCycle r L hr (by omega)) m <
      hChromCount (looseCycle r L hr (by omega)) m := by
  have h := hDpMin_looseCycle_even hr hL heven m hm
  omega

/-! ## Section 4: Exact Edge-Expansion Lift Theorem -/

/-- Vertex type of the `r`-uniform edge-expansion hypergraph `edgeExpansion G r`:
the original vertices `V` plus `r - 2` fresh private vertices for every undirected edge of `G`. -/
abbrev EdgeExpVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ) :=
  V ⊕ (↥(graphEdges G) × Fin (r - 2))

lemma card_EdgeExpVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ) :
    Fintype.card (EdgeExpVertex G r) = Fintype.card V + (r - 2) * (graphEdges G).card := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]

/-- Expand a single graph edge `e = {u, v}` into an `r`-element hyperedge by adjoining its
`r - 2` private vertices. -/
noncomputable def expandEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (e : ↥(graphEdges G)) : Finset (EdgeExpVertex G r) :=
  e.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    Finset.univ.map ⟨fun j : Fin (r - 2) => Sum.inr (e, j), fun _ _ h => by cases h; rfl⟩

lemma expandEdge_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (hr : 2 ≤ r) (e : ↥(graphEdges G)) :
    (expandEdge G r e).card = r := by
  unfold expandEdge
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have h2 : e.1.card = 2 := (graphToHypergraph G).uniform e.1 e.2
    omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
    cases h

lemma expandEdge_injective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) :
    Function.Injective (expandEdge G r) := by
  intro e₁ e₂ h
  apply Subtype.ext
  ext v
  have hmem := Finset.ext_iff.mp h (Sum.inl v)
  simp only [expandEdge, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Sum.inl.injEq, exists_eq_right, Finset.mem_univ, true_and, reduceCtorEq, exists_false,
    or_false] at hmem
  exact hmem

/-- The `r`-uniform edge-expansion hypergraph `edgeExpansion G r` (`r ≥ 2`) obtained from a
finite simple graph `G` by adding `r - 2` private vertices to every edge. -/
noncomputable def edgeExpansion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (hr : 2 ≤ r) :
    UniformHypergraph (EdgeExpVertex G r) r where
  edges := Finset.univ.image (expandEdge G r)
  uniform := by
    intro E hE
    rcases Finset.mem_image.mp hE with ⟨e, _, rfl⟩
    exact expandEdge_card G r hr e

/-- A coloring `c : V → Fin m` matches a graph edge `e` under graph cover `M`. -/
def GraphEdgeMatch {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (M : GraphCover G m) (e : Finset V) (c : V → Fin m) : Prop :=
  ∀ u ∈ e, ∀ v ∈ e, G.Adj u v → M.trans u v (c u) = c v

/-- Number of assignments `c : V → Fin m` matching every graph edge `e ∈ A`. -/
noncomputable def N_graph {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (M : GraphCover G m) (A : Finset (Finset V)) : ℕ :=
  Fintype.card {c : V → Fin m // ∀ e ∈ A, GraphEdgeMatch G M e c}

/-- Graph DP-cover induced on `G` by any hypergraph cover `σ` of `edgeExpansion G r`:
`M_{u,v} = (σ_{E, v})⁻¹ ∘ σ_{E, u}`. -/
noncomputable def inducedExpansionCover {V : Type*} [Fintype V] [DecidableEq V]
    {r m : ℕ} (G : SimpleGraph V) (hr : 2 ≤ r)
    (σ : HCover (edgeExpansion G r hr) m) : GraphCover G m where
  trans u v :=
    if h : G.Adj u v then
      let e : ↥(graphEdges G) := ⟨{u, v}, (mem_graphEdges_iff G _).mpr ⟨u, v, h, rfl⟩⟩
      (σ.trans (expandEdge G r e) (Sum.inl v)).symm * σ.trans (expandEdge G r e) (Sum.inl u)
    else 1
  symm u v huv := by
    have hvu : G.Adj v u := huv.symm
    simp only [dite_eq_left huv, dite_eq_left hvu]
    have he : (⟨{v, u}, (mem_graphEdges_iff G _).mpr ⟨v, u, hvu, rfl⟩⟩ : ↥(graphEdges G)) =
        ⟨{u, v}, (mem_graphEdges_iff G _).mpr ⟨u, v, huv, rfl⟩⟩ :=
      Subtype.ext (Finset.pair_comm v u)
    rw [he]
    change (σ.trans _ (Sum.inl u))⁻¹ * σ.trans _ (Sum.inl v) =
      ((σ.trans _ (Sum.inl v))⁻¹ * σ.trans _ (Sum.inl u))⁻¹
    rw [mul_inv_rev, inv_inv]

/-- Lift any graph DP-cover `M` of `G` to a hypergraph DP-cover of `edgeExpansion G r`. -/
noncomputable def liftExpansionCover {V : Type*} [Fintype V] [DecidableEq V]
    {r m : ℕ} (G : SimpleGraph V) (hr : 2 ≤ r)
    (M : GraphCover G m) : HCover (edgeExpansion G r hr) m where
  trans E x :=
    match x with
    | Sum.inl v =>
        if hE : ∃ e : ↥(graphEdges G), expandEdge G r e = E then
          (liftGraphCover G M).trans (Classical.choose hE).1 v
        else 1
    | Sum.inr _ => 1

/-- Weighted Whitney expansion sum for a graph DP-cover `M` lifted to uniformity `r`. -/
noncomputable def edgeExpansionSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r m : ℕ) (M : GraphCover G m) : ℝ :=
  ∑ A ∈ (graphEdges G).powerset,
    (-1 : ℝ) ^ A.card *
      (m : ℝ) ^ ((r - 2) * ((graphEdges G).card - A.card)) *
      (N_graph G M A : ℝ)

lemma inducedExpansionCover_liftExpansionCover {V : Type*} [Fintype V] [DecidableEq V]
    {r m : ℕ} (G : SimpleGraph V) (hr : 2 ≤ r)
    (M : GraphCover G m) (u v : V) (huv : G.Adj u v) :
    (inducedExpansionCover G hr (liftExpansionCover G hr M)).trans u v = M.trans u v := by
  let e : ↥(graphEdges G) := ⟨{u, v}, (mem_graphEdges_iff G _).mpr ⟨u, v, huv, rfl⟩⟩
  have hEx : ∃ e' : ↥(graphEdges G), expandEdge G r e' = expandEdge G r e := ⟨e, rfl⟩
  have hch : Classical.choose hEx = e := expandEdge_injective G r (Classical.choose_spec hEx)
  change (if h : G.Adj u v then
      ((liftExpansionCover G hr M).trans (expandEdge G r e) (Sum.inl v)).symm *
        (liftExpansionCover G hr M).trans (expandEdge G r e) (Sum.inl u)
    else 1) = M.trans u v
  rw [dite_eq_left huv]
  have htv : (liftExpansionCover G hr M).trans (expandEdge G r e) (Sum.inl v) =
      (liftGraphCover G M).trans {u, v} v := by
    simp only [liftExpansionCover, dite_eq_left hEx, hch]; rfl
  have htu : (liftExpansionCover G hr M).trans (expandEdge G r e) (Sum.inl u) =
      (liftGraphCover G M).trans {u, v} u := by
    simp only [liftExpansionCover, dite_eq_left hEx, hch]; rfl
  rw [htv, htu]
  exact inducedGraphCover_liftGraphCover G M u v huv

/-- **Exact Edge-Expansion Lift Theorem**: for ANY finite simple graph `G`, uniformity `r ≥ 2`,
and cover `σ` of `edgeExpansion G r`, the hypergraph proper coloring count equals the exact
weighted Whitney sum of the induced graph cover `inducedExpansionCover G hr σ`. -/
theorem edgeExpansion_exact_identity {V : Type*} [Fintype V] [DecidableEq V]
    {r m : ℕ} (G : SimpleGraph V) (hr : 2 ≤ r)
    (σ : HCover (edgeExpansion G r hr) m) :
    (hDpCount (edgeExpansion G r hr) σ : ℝ) =
      ∑ A ∈ (graphEdges G).powerset,
        (-1 : ℝ) ^ A.card *
          (m : ℝ) ^ ((r - 2) * ((graphEdges G).card - A.card)) *
          (N_graph G (inducedExpansionCover G hr σ) A : ℝ) := by
  let H := edgeExpansion G r hr
  let M := inducedExpansionCover G hr σ
  -- Map `A ⊆ graphEdges G` bijectively to `E ⊆ H.edges`.
  let mapSet : Finset (Finset V) → Finset (Finset (EdgeExpVertex G r)) := fun A =>
    (Finset.univ.filter (fun e : ↥(graphEdges G) => e.1 ∈ A)).image (expandEdge G r)
  have hmap_card : ∀ A ∈ (graphEdges G).powerset, (mapSet A).card = A.card := by
    intro A hA
    have hsub : A ⊆ graphEdges G := Finset.mem_powerset.mp hA
    rw [Finset.card_image_of_injective _ (expandEdge_injective G r)]
    rw [← Fintype.card_subtype, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun e => ⟨e.1.1, e.2⟩
        invFun := fun e => ⟨⟨e.1, hsub e.2⟩, e.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
  have hmap_inj : Set.InjOn mapSet ↑(graphEdges G).powerset := by
    intro A hA B hB hAB
    have hsubA : A ⊆ graphEdges G := Finset.mem_powerset.mp hA
    have hsubB : B ⊆ graphEdges G := Finset.mem_powerset.mp hB
    ext e
    by_cases he : e ∈ graphEdges G
    · have hmem := Finset.ext_iff.mp hAB (expandEdge G r ⟨e, he⟩)
      simp only [mapSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      constructor
      · intro heA
        rcases hmem.mp ⟨⟨e, he⟩, heA, rfl⟩ with ⟨e', he'B, heq⟩
        have hval : e'.1 = e := congrArg Subtype.val (expandEdge_injective G r heq)
        rwa [← hval]
      · intro heB
        rcases hmem.mpr ⟨⟨e, he⟩, heB, rfl⟩ with ⟨e', he'A, heq⟩
        have hval : e'.1 = e := congrArg Subtype.val (expandEdge_injective G r heq)
        rwa [← hval]
    · exact ⟨fun h => (he (hsubA h)).elim, fun h => (he (hsubB h)).elim⟩
  have hpow : H.edges.powerset = (graphEdges G).powerset.image mapSet := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_image, H, edgeExpansion]
    constructor
    · intro hS
      let A := (graphEdges G).filter (fun e => ∃ he : e ∈ graphEdges G, expandEdge G r ⟨e, he⟩ ∈ S)
      refine ⟨A, Finset.filter_subset _ _, ?_⟩
      ext E
      simp only [mapSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
      constructor
      · rintro ⟨e, ⟨_, _, hES⟩, rfl⟩; exact hES
      · intro hES
        rcases Finset.mem_image.mp (hS hES) with ⟨e, _, rfl⟩
        exact ⟨e, ⟨e.2, e.2, hES⟩, rfl⟩
    · rintro ⟨A, _, rfl⟩ E hE
      rcases Finset.mem_image.mp hE with ⟨e, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
  -- Exact factorization of `hN H σ (mapSet A)`.
  have hN_fac : ∀ A ∈ (graphEdges G).powerset,
      hN H σ (mapSet A) = m ^ ((r - 2) * ((graphEdges G).card - A.card)) * N_graph G M A := by
    intro A hA
    have hsub : A ⊆ graphEdges G := Finset.mem_powerset.mp hA
    -- Pick a canonical endpoint `u` for every `e : graphEdges G`.
    have hex_end : ∀ e : ↥(graphEdges G), ∃ u v, G.Adj u v ∧ e.1 = {u, v} :=
      fun e => (mem_graphEdges_iff G e.1).mp e.2
    let repV : ↥(graphEdges G) → V := fun e => Classical.choose (hex_end e)
    have hrep_mem : ∀ e : ↥(graphEdges G), repV e ∈ e.1 := by
      intro e
      have hspec := Classical.choose_spec (Classical.choose_spec (hex_end e))
      rw [hspec.2]; exact Finset.mem_insert_self _ _
    let eFac : {c : EdgeExpVertex G r → Fin m // ∀ E ∈ mapSet A, HForbidden σ E c} ≃
        {c : V → Fin m // ∀ e ∈ A, GraphEdgeMatch G M e c} ×
          ({e : ↥(graphEdges G) // e.1 ∉ A} × Fin (r - 2) → Fin m) :=
      { toFun := fun c =>
          (⟨fun v => c.1 (Sum.inl v), by
            intro e heA u hu v hv huv
            have heG : e ∈ graphEdges G := hsub heA
            have heq : e = {u, v} := by
              have hsub2 : ({u, v} : Finset V) ⊆ e := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              have hcard2 : ({u, v} : Finset V).card = e.card := by
                rw [Finset.card_pair huv.ne, (graphToHypergraph G).uniform e heG]
              exact (Finset.eq_of_subset_of_card_le hsub2 hcard2.ge).symm
            let eSub : ↥(graphEdges G) := ⟨e, heG⟩
            have hE : expandEdge G r eSub ∈ mapSet A :=
              Finset.mem_image.mpr ⟨eSub, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heA⟩, rfl⟩
            obtain ⟨a, ha⟩ := c.2 (expandEdge G r eSub) hE
            have h1 := ha (Sum.inl u) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
            have h2 := ha (Sum.inl v) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
            have hsub_eq : (⟨{u, v}, (mem_graphEdges_iff G _).mpr ⟨u, v, huv, rfl⟩⟩ : ↥(graphEdges G)) = eSub :=
              Subtype.ext heq.symm
            change (if h : G.Adj u v then
                (σ.trans (expandEdge G r ⟨{u, v}, _⟩) (Sum.inl v)).symm *
                  σ.trans (expandEdge G r ⟨{u, v}, _⟩) (Sum.inl u)
              else 1) (c.1 (Sum.inl u)) = c.1 (Sum.inl v)
            rw [dite_eq_left huv, hsub_eq, Equiv.Perm.mul_apply, Equiv.symm_apply_eq]
            exact h1.trans h2.symm⟩,
           fun p => c.1 (Sum.inr (p.1.1, p.2)))
        invFun := fun q =>
          ⟨fun x => match x with
            | Sum.inl v => q.1.1 v
            | Sum.inr (e, j) =>
                if he : e.1 ∈ A then
                  (σ.trans (expandEdge G r e) (Sum.inr (e, j))).symm
                    (σ.trans (expandEdge G r e) (Sum.inl (repV e)) (q.1.1 (repV e)))
                else q.2 (⟨e, he⟩, j), by
            intro E hE
            rcases Finset.mem_image.mp hE with ⟨e, heF, rfl⟩
            have heA : e.1 ∈ A := (Finset.mem_filter.mp heF).2
            refine ⟨σ.trans (expandEdge G r e) (Sum.inl (repV e)) (q.1.1 (repV e)), fun x hx => ?_⟩
            rcases Finset.mem_union.mp hx with hxL | hxR
            · rcases Finset.mem_map.mp hxL with ⟨v, hv, rfl⟩
              by_cases hveq : v = repV e
              · subst hveq; rfl
              · have hadj : G.Adj (repV e) v := by
                  rcases hex_end e with ⟨u', v', huv', heq'⟩
                  have h1 : repV e ∈ ({u', v'} : Finset V) := heq' ▸ hrep_mem e
                  have h2 : v ∈ ({u', v'} : Finset V) := heq' ▸ hv
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                  · exact (hveq rfl).elim
                  · exact huv'
                  · exact huv'.symm
                  · exact (hveq rfl).elim
                have hmatch := q.1.2 e.1 heA (repV e) (hrep_mem e) v hv hadj
                have heq_pair : e.1 = {repV e, v} := by
                  have hsub2 : ({repV e, v} : Finset V) ⊆ e.1 := by
                    intro w hw
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl
                    · exact hrep_mem e
                    · exact hv
                  have hcard2 : ({repV e, v} : Finset V).card = e.1.card := by
                    rw [Finset.card_pair (Ne.symm hveq), (graphToHypergraph G).uniform e.1 e.2]
                  exact (Finset.eq_of_subset_of_card_le hsub2 hcard2.ge).symm
                have hsub_eq : (⟨{repV e, v}, (mem_graphEdges_iff G _).mpr ⟨repV e, v, hadj, rfl⟩⟩ :
                    ↥(graphEdges G)) = e := Subtype.ext heq_pair.symm
                change (if h : G.Adj (repV e) v then
                    (σ.trans (expandEdge G r ⟨{repV e, v}, _⟩) (Sum.inl v)).symm *
                      σ.trans (expandEdge G r ⟨{repV e, v}, _⟩) (Sum.inl (repV e))
                  else 1) (q.1.1 (repV e)) = q.1.1 v at hmatch
                rw [dite_eq_left hadj, hsub_eq, Equiv.Perm.mul_apply, Equiv.symm_apply_eq] at hmatch
                exact hmatch.symm
            · rcases Finset.mem_map.mp hxR with ⟨j, _, rfl⟩
              change (σ.trans (expandEdge G r e) (Sum.inr (e, j)))
                (if he' : e.1 ∈ A then
                  (σ.trans (expandEdge G r e) (Sum.inr (e, j))).symm
                    (σ.trans (expandEdge G r e) (Sum.inl (repV e)) (q.1.1 (repV e)))
                else q.2 (⟨e, he'⟩, j)) = _
              rw [dite_eq_left heA, Equiv.apply_symm_apply]⟩
        left_inv := fun c => by
          apply Subtype.ext; funext x
          rcases x with v | ⟨e, j⟩
          · rfl
          · by_cases he : e.1 ∈ A
            · simp only [dite_eq_left he]
              have hE : expandEdge G r e ∈ mapSet A :=
                Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
              obtain ⟨a, ha⟩ := c.2 (expandEdge G r e) hE
              have h1 := ha (Sum.inl (repV e))
                (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨repV e, hrep_mem e, rfl⟩))
              have h2 := ha (Sum.inr (e, j))
                (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩))
              rw [h1, ← h2, Equiv.symm_apply_apply]
            · simp only [dite_eq_right he]
        right_inv := fun ⟨c, d⟩ => by
          apply Prod.ext
          · apply Subtype.ext; rfl
          · funext ⟨⟨e, he⟩, j⟩
            simp [dite_eq_right he] }
    have hcomp_card : Fintype.card {e : ↥(graphEdges G) // e.1 ∉ A} =
        (graphEdges G).card - A.card := by
      have h1 : Fintype.card {e : ↥(graphEdges G) // e.1 ∉ A} =
          Fintype.card ↥(graphEdges G \ A) := by
        refine Fintype.card_congr
          { toFun := fun e => ⟨e.1.1, Finset.mem_sdiff.mpr ⟨e.1.2, e.2⟩⟩
            invFun := fun e => ⟨⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩, (Finset.mem_sdiff.mp e.2).2⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
      rw [h1, Fintype.card_coe, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    unfold hN N_graph
    refine (card_eq_card_of_equiv eFac).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, hcomp_card, Fintype.card_fin,
      Fintype.card_fin, mul_comm, mul_comm ((graphEdges G).card - A.card)]
    congr 1
    exact card_eq_card_of_equiv' (Equiv.refl _)
  -- Plug into `hDpCount_eq_sum_powerset` and cast `ℤ → ℝ`.
  have hZ := hDpCount_eq_sum_powerset H σ
  rw [hpow, Finset.sum_image hmap_inj] at hZ
  have hR : (hDpCount H σ : ℝ) =
      ∑ A ∈ (graphEdges G).powerset,
        (-1 : ℝ) ^ (mapSet A).card * (hN H σ (mapSet A) : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hZ
    simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one] using this
  rw [hR]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [hmap_card A hA, hN_fac A hA]
  push_cast
  ring

/-- Converse of `edgeExpansion_exact_identity`: every graph DP-cover `M` of `G` lifts to a
hypergraph cover of `edgeExpansion G r` whose proper coloring count equals `edgeExpansionSum`. -/
theorem edgeExpansion_lift_eq {V : Type*} [Fintype V] [DecidableEq V]
    {r m : ℕ} (G : SimpleGraph V) (hr : 2 ≤ r) (M : GraphCover G m) :
    (hDpCount (edgeExpansion G r hr) (liftExpansionCover G hr M) : ℝ) =
      edgeExpansionSum G r m M := by
  rw [edgeExpansion_exact_identity G hr (liftExpansionCover G hr M)]
  unfold edgeExpansionSum
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  congr 1
  unfold N_graph
  exact card_eq_card_of_equiv' (Equiv.subtypeEquivRight fun c => by
    constructor <;> intro hc e he u hu v hv huv
    · rw [← inducedExpansionCover_liftExpansionCover G hr M u v huv]
      exact hc e he u hu v hv huv
    · rw [inducedExpansionCover_liftExpansionCover G hr M u v huv]
      exact hc e he u hu v hv huv)

/-- Exact minimization equivalence for `edgeExpansion G r`: `P_DP(edgeExpansion G r, m)` is the
minimum of `edgeExpansionSum G r m M` over all graph covers `M : GraphCover G m`. -/
theorem hDpMin_edgeExpansion_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r m : ℕ) (hr : 2 ≤ r) :
    (∃ M : GraphCover G m, (hDpMin (edgeExpansion G r hr) m : ℝ) = edgeExpansionSum G r m M) ∧
      (∀ M : GraphCover G m, (hDpMin (edgeExpansion G r hr) m : ℝ) ≤ edgeExpansionSum G r m M) := by
  constructor
  · obtain ⟨σ, hσ⟩ := hDpMin_exists_cover (edgeExpansion G r hr) m
    refine ⟨inducedExpansionCover G hr σ, ?_⟩
    rw [← hσ]
    exact edgeExpansion_exact_identity G hr σ
  · intro M
    rw [← edgeExpansion_lift_eq G hr M]
    exact_mod_cast hDpMin_le (edgeExpansion G r hr) (liftExpansionCover G hr M)

/-! ### Graph Subgraph Connectivity, Rank Bounds, and Involution Covers -/

/-- Canonical graph cover (`M_{u,v} = 1`). -/
def canonGraphCover {V : Type*} (G : SimpleGraph V) (m : ℕ) : GraphCover G m where
  trans _ _ := 1
  symm _ _ _ := rfl

/-- Graph vertex-gauge transformation `M'_{u,v} = g(v) * M_{u,v} * g(u)⁻¹`. -/
def graphGauge {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (M : GraphCover G m) (g : V → Equiv.Perm (Fin m)) : GraphCover G m where
  trans u v := g v * M.trans u v * (g u).symm
  symm u v huv := by
    rw [M.symm u v huv]
    change g u * (M.trans u v)⁻¹ * (g v)⁻¹ = (g v * M.trans u v * (g u)⁻¹)⁻¹
    simp [mul_assoc]

lemma N_graph_gauge {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (M : GraphCover G m) (g : V → Equiv.Perm (Fin m)) (A : Finset (Finset V)) :
    N_graph G (graphGauge M g) A = N_graph G M A := by
  unfold N_graph
  let eCol : (V → Fin m) ≃ (V → Fin m) :=
    { toFun := fun c v => (g v).symm (c v)
      invFun := fun c v => g v (c v)
      left_inv := fun c => funext fun v => (g v).apply_symm_apply (c v)
      right_inv := fun c => funext fun v => (g v).symm_apply_apply (c v) }
  refine card_eq_card_of_equiv (Equiv.subtypeEquiv eCol fun c => ?_)
  constructor <;> intro hc e he u hu v hv huv
  · have h := hc e he u hu v hv huv
    simp only [graphGauge, Equiv.Perm.mul_apply, eCol] at h ⊢
    exact (g v).injective (by simpa using h)
  · have h := hc e he u hu v hv huv
    simp only [graphGauge, Equiv.Perm.mul_apply, eCol, Equiv.coe_fn_mk] at h ⊢
    rw [h, Equiv.apply_symm_apply]

/-- Adjacency relation of the spanning subgraph `(V, A)` of `G`. -/
def subAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset (Finset V)) (u v : V) : Prop :=
  G.Adj u v ∧ ({u, v} : Finset V) ∈ A

lemma subAdj_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset (Finset V)) {u v : V} (h : subAdj G A u v) : subAdj G A v u :=
  ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩

/-- Reachability equivalence relation on `V` induced by edge subset `A`. -/
def subReach {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset (Finset V)) : V → V → Prop :=
  Relation.ReflTransGen (subAdj G A)

lemma subReach_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset (Finset V)) {u v : V} (h : subReach G A u v) : subReach G A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (subAdj_symm G A hbc) ih

def subSetoid {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset (Finset V)) : Setoid V where
  r := subReach G A
  iseqv :=
    ⟨fun _ => Relation.ReflTransGen.refl,
     fun h => subReach_symm G A h,
     fun h1 h2 => Relation.ReflTransGen.trans h1 h2⟩

/-- Number of connected components of the spanning subgraph `(V, A)`. -/
noncomputable def compCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) : ℕ :=
  Fintype.card (Quotient (subSetoid G A))

/-- Cycle-matroid rank `|V| - c(A)` of an edge subset `A`. -/
noncomputable def edgeRank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) : ℕ :=
  Fintype.card V - compCount G A

lemma compCount_le_card_V {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) :
    compCount G A ≤ Fintype.card V :=
  Fintype.card_le_of_surjective (Quotient.mk (subSetoid G A)) Quotient.mk_surjective

lemma compCount_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    compCount G ∅ = Fintype.card V := by
  have htriv : ∀ x y : V, subReach G ∅ x y → x = y := by
    intro x y h
    induction h with
    | refl => rfl
    | tail _ hbc _ => simp [subAdj] at hbc
  unfold compCount
  refine card_eq_card_of_equiv
    { toFun := Quotient.out
      invFun := Quotient.mk (subSetoid G ∅)
      left_inv := fun q => Quotient.out_eq q
      right_inv := fun v => htriv _ v (Quotient.exact (Quotient.out_eq (Quotient.mk (subSetoid G ∅) v))) }

/-- Exact canonical count: `N_graph G canon A = m ^ compCount G A`. -/
theorem N_graph_canonical {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (A : Finset (Finset V)) (hA : A ⊆ graphEdges G) :
    N_graph G (canonGraphCover G m) A = m ^ compCount G A := by
  let eC : {c : V → Fin m // ∀ e ∈ A, GraphEdgeMatch G (canonGraphCover G m) e c} ≃
      (Quotient (subSetoid G A) → Fin m) :=
    { toFun := fun c => Quotient.lift c.1 (by
        intro u v huv
        induction huv with
        | refl => rfl
        | @tail b d _ hbd ih =>
            have h := c.2 {b, d} hbd.2 b (by simp) d (by simp) hbd.1
            exact ih.trans h)
      invFun := fun f => ⟨fun v => f ⟦v⟧, by
        intro e he u hu v hv huv
        have heG : e ∈ graphEdges G := hA he
        have heq : e = {u, v} := by
          have hsub2 : ({u, v} : Finset V) ⊆ e := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hcard2 : ({u, v} : Finset V).card = e.card := by
            rw [Finset.card_pair huv.ne, (graphToHypergraph G).uniform e heG]
          exact (Finset.eq_of_subset_of_card_le hsub2 hcard2.ge).symm
        have hadj : subAdj G A u v := ⟨huv, heq ▸ he⟩
        change f ⟦u⟧ = f ⟦v⟧
        exact congrArg f (Quotient.sound (Relation.ReflTransGen.single hadj))⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun f => funext fun q => Quotient.inductionOn q (fun _ => rfl) }
  unfold N_graph
  refine (card_eq_card_of_equiv eC).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin]
  rfl

/-- Universal upper bound: for EVERY cover `M`, `N_graph G M A ≤ m ^ compCount G A`. -/
theorem N_graph_le_pow_compCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (M : GraphCover G m) (A : Finset (Finset V)) :
    N_graph G M A ≤ m ^ compCount G A := by
  unfold N_graph
  have hinj : Function.Injective
      (fun (c : {c : V → Fin m // ∀ e ∈ A, GraphEdgeMatch G M e c})
        (q : Quotient (subSetoid G A)) => c.1 (Quotient.out q)) := by
    intro c₁ c₂ h
    have hprop : ∀ x y : V, subReach G A x y → c₁.1 x = c₂.1 x → c₁.1 y = c₂.1 y := by
      intro x y hxy hbase
      induction hxy with
      | refl => exact hbase
      | @tail b d _ hbd ih =>
          have h1 := c₁.2 {b, d} hbd.2 b (by simp) d (by simp) hbd.1
          have h2 := c₂.2 {b, d} hbd.2 b (by simp) d (by simp) hbd.1
          rw [← h1, ← h2, ih]
    apply Subtype.ext; funext v
    exact hprop _ v (Quotient.exact (Quotient.out_eq (Quotient.mk (subSetoid G A) v))) (congrFun h _)
  refine (card_le_of_injective' _ hinj).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fin]; rfl

/-- Adding a single edge `{u, v}` to `A` keeps `compCount` unchanged if `u, v` are already
connected in `A`, and decreases `compCount` by exactly `1` if they are in distinct components. -/
lemma compCount_insert_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) {u v : V} (huv : G.Adj u v) :
    (subReach G A u v → compCount G (insert {u, v} A) = compCount G A) ∧
      (¬ subReach G A u v → compCount G (insert {u, v} A) + 1 = compCount G A) := by
  let A' := insert ({u, v} : Finset V) A
  have hmono : ∀ x y, subReach G A x y → subReach G A' x y := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ⟨hbc.1, Finset.mem_insert_of_mem hbc.2⟩
  constructor
  · intro hreach
    have hiff : ∀ x y, subReach G A' x y ↔ subReach G A x y := by
      intro x y
      refine ⟨fun h => ?_, hmono x y⟩
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b d _ hbd ih =>
          rcases Finset.mem_insert.mp hbd.2 with heq | hmem
          · have hpair : (b = u ∧ d = v) ∨ (b = v ∧ d = u) := by
              have hb : b ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self b {d}
              have hd : d ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb hd
              rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
              · exact (hbd.1.ne rfl).elim
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact (hbd.1.ne rfl).elim
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ih.trans hreach
            · exact ih.trans (subReach_symm G A hreach)
          · exact ih.tail ⟨hbd.1, hmem⟩
    unfold compCount
    refine card_eq_card_of_equiv
      { toFun := Quotient.lift (Quotient.mk (subSetoid G A)) (fun x y h => Quotient.sound ((hiff x y).mp h))
        invFun := Quotient.lift (Quotient.mk (subSetoid G A')) (fun x y h => Quotient.sound ((hiff x y).mpr h))
        left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
        right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }
  · intro hnot
    -- In `A'`, `x ~' y` iff `x ~ y` or `(x ~ u ∧ y ~ v)` or `(x ~ v ∧ y ~ u)`.
    have hiff : ∀ x y, subReach G A' x y ↔
        subReach G A x y ∨ (subReach G A x u ∧ subReach G A y v) ∨
          (subReach G A x v ∧ subReach G A y u) := by
      intro x y
      constructor
      · intro h
        induction h with
        | refl => exact Or.inl Relation.ReflTransGen.refl
        | @tail b d _ hbd ih =>
            rcases Finset.mem_insert.mp hbd.2 with heq | hmem
            · have hpair : (b = u ∧ d = v) ∨ (b = v ∧ d = u) := by
                have hb : b ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self b {d}
                have hd : d ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb hd
                rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
                · exact (hbd.1.ne rfl).elim
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact (hbd.1.ne rfl).elim
              rcases hpair with ⟨hbu, hdv⟩ | ⟨hbv, hdu⟩
              · rw [hbu] at ih; rw [hdv]
                rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
                · exact (hnot h2).elim
                · exact Or.inl h1
              · rw [hbv] at ih; rw [hdu]
                rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
                · exact Or.inl h1
                · exact (hnot (subReach_symm G A h2)).elim
            · have hstep : subReach G A b d := Relation.ReflTransGen.single ⟨hbd.1, hmem⟩
              rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (h1.trans hstep)
              · exact Or.inr (Or.inl ⟨h1, (subReach_symm G A hstep).trans h2⟩)
              · exact Or.inr (Or.inr ⟨h1, (subReach_symm G A hstep).trans h2⟩)
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hmono x y h
        · exact (hmono x u h1).trans
            ((Relation.ReflTransGen.single ⟨huv, Finset.mem_insert_self _ _⟩).trans
              (hmono v y (subReach_symm G A h2)))
        · exact (hmono x v h1).trans
            ((Relation.ReflTransGen.single ⟨huv.symm, by rw [Finset.pair_comm]; exact Finset.mem_insert_self _ _⟩).trans
              (hmono u y (subReach_symm G A h2)))
    -- Bijection between `Quotient A` and `Option (Quotient A')` removing the single class `⟦v⟧_A`.
    let qv : Quotient (subSetoid G A) := Quotient.mk (subSetoid G A) v
    let qu : Quotient (subSetoid G A) := Quotient.mk (subSetoid G A) u
    have hne : qu ≠ qv := fun h => hnot (Quotient.exact h)
    let f : Quotient (subSetoid G A) → Quotient (subSetoid G A') :=
      Quotient.lift (Quotient.mk (subSetoid G A')) (fun x y h => Quotient.sound (hmono x y h))
    let eQ : Quotient (subSetoid G A') ≃ {q : Quotient (subSetoid G A) // q ≠ qv} :=
      { toFun := Quotient.lift (fun x =>
            if hx : Quotient.mk (subSetoid G A) x = qv then ⟨qu, hne⟩
            else ⟨Quotient.mk (subSetoid G A) x, hx⟩) (by
          intro x y hxy
          rcases (hiff x y).mp hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hq : Quotient.mk (subSetoid G A) x = Quotient.mk (subSetoid G A) y := Quotient.sound h
            simp only [hq]
          · have hx : Quotient.mk (subSetoid G A) x = qu := Quotient.sound h1
            have hy : Quotient.mk (subSetoid G A) y = qv := Quotient.sound h2
            simp [hx, hy, hne]
          · have hx : Quotient.mk (subSetoid G A) x = qv := Quotient.sound h1
            have hy : Quotient.mk (subSetoid G A) y = qu := Quotient.sound h2
            simp [hx, hy, hne])
        invFun := fun q => f q.1
        left_inv := fun q => Quotient.inductionOn q fun x => by
          dsimp only
          rw [Quotient.lift_mk]
          by_cases hx : Quotient.mk (subSetoid G A) x = qv
          · rw [dite_eq_left hx]
            have hxv : subReach G A x v := Quotient.exact hx
            exact Quotient.sound ((hiff u x).mpr (Or.inr (Or.inl ⟨Relation.ReflTransGen.refl, hxv⟩)))
          · rw [dite_eq_right hx]
            rfl
        right_inv := fun ⟨q, hq⟩ => by
          refine Quotient.inductionOn q (fun x hx => ?_) hq
          apply Subtype.ext
          dsimp only [f]
          rw [Quotient.lift_mk, Quotient.lift_mk, dite_eq_right hx] }
    unfold compCount
    have hcard : Fintype.card (Quotient (subSetoid G A')) =
        Fintype.card {q : Quotient (subSetoid G A) // q ≠ qv} := card_eq_card_of_equiv eQ
    rw [hcard, Fintype.card_subtype_compl]
    have hsing : Fintype.card {q : Quotient (subSetoid G A) // q = qv} = 1 := by
      let _ : Unique {q : Quotient (subSetoid G A) // q = qv} :=
        ⟨⟨⟨qv, rfl⟩⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
      exact Fintype.card_unique
    rw [hsing]
    have hpos : 0 < Fintype.card (Quotient (subSetoid G A)) :=
      Fintype.card_pos_iff.mpr ⟨qv⟩
    omega

lemma edgeRank_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) (hA : A ⊆ graphEdges G) :
    edgeRank G A ≤ A.card := by
  induction A using Finset.induction with
  | empty =>
      unfold edgeRank
      rw [compCount_empty]
      simp
  | @insert e s hes ih =>
      have hs : s ⊆ graphEdges G := (Finset.subset_insert e s).trans hA
      have heG : e ∈ graphEdges G := hA (Finset.mem_insert_self e s)
      rcases (mem_graphEdges_iff G e).mp heG with ⟨u, v, huv, rfl⟩
      have hstep := compCount_insert_edge G s huv
      have hle_s := ih hs
      have hc1 := compCount_le_card_V G s
      have hc2 := compCount_le_card_V G (insert {u, v} s)
      rw [Finset.card_insert_of_notMem hes]
      unfold edgeRank at hle_s ⊢
      by_cases hr : subReach G s u v
      · rw [hstep.1 hr]; omega
      · have := hstep.2 hr; omega

/-- Every graph cover on a forest (`edgeRank G A = A.card`) is vertex-gauge-equivalent to `1`
on every edge of `A`. -/
lemma forest_gauge_trivial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (M : GraphCover G m)
    (A : Finset (Finset V)) (hA : A ⊆ graphEdges G) (hfor : edgeRank G A = A.card) :
    ∃ g : V → Equiv.Perm (Fin m),
      ∀ u v, subAdj G A u v → (graphGauge M g).trans u v = 1 := by
  induction A using Finset.induction with
  | empty =>
      exact ⟨fun _ => 1, fun _ _ h => by simp [subAdj] at h⟩
  | @insert e s hes ih =>
      have hs : s ⊆ graphEdges G := (Finset.subset_insert e s).trans hA
      have heG : e ∈ graphEdges G := hA (Finset.mem_insert_self e s)
      rcases (mem_graphEdges_iff G e).mp heG with ⟨u, v, huv, rfl⟩
      have hstep := compCount_insert_edge G s huv
      have hle_s := edgeRank_le_card G s hs
      have hc1 := compCount_le_card_V G s
      have hc2 := compCount_le_card_V G (insert {u, v} s)
      rw [Finset.card_insert_of_notMem hes] at hfor
      have hnot : ¬ subReach G s u v := by
        intro hr
        have heq := hstep.1 hr
        unfold edgeRank at hfor hle_s
        omega
      have hfor_s : edgeRank G s = s.card := by
        have := hstep.2 hnot
        unfold edgeRank at hfor hle_s ⊢
        omega
      obtain ⟨g0, hg0⟩ := ih hs hfor_s
      let τ : Equiv.Perm (Fin m) := (g0 v * M.trans u v * (g0 u).symm).symm
      let g : V → Equiv.Perm (Fin m) := fun w => if subReach G s v w then τ * g0 w else g0 w
      refine ⟨g, fun a b hab => ?_⟩
      rcases Finset.mem_insert.mp hab.2 with heq | hmem
      · have hpair : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
          have ha : a ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self a {b}
          have hb : b ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab.1.ne rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hab.1.ne rfl).elim
        have hnot_vu : ¬ subReach G s v u := fun h => hnot (subReach_symm G s h)
        have hrefl : subReach G s v v := Relation.ReflTransGen.refl
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
          change (if subReach G s v v then τ * g0 v else g0 v) * M.trans u v *
            (if subReach G s v u then τ * g0 u else g0 u).symm = 1
          rw [ite_eq_left hrefl, ite_eq_right hnot_vu]
          change (g0 v * M.trans u v * (g0 u)⁻¹)⁻¹ * g0 v * M.trans u v * (g0 u)⁻¹ = 1
          simp [mul_assoc]
        · rw [ha, hb]
          change (if subReach G s v u then τ * g0 u else g0 u) * M.trans v u *
            (if subReach G s v v then τ * g0 v else g0 v).symm = 1
          rw [ite_eq_right hnot_vu, ite_eq_left hrefl, M.symm u v huv]
          change g0 u * (M.trans u v)⁻¹ * ((g0 v * M.trans u v * (g0 u)⁻¹)⁻¹ * g0 v)⁻¹ = 1
          simp [mul_assoc]
      · have hstep_ab : subReach G s a b := Relation.ReflTransGen.single ⟨hab.1, hmem⟩
        have hsame : subReach G s v a ↔ subReach G s v b :=
          ⟨fun h => h.trans hstep_ab, fun h => h.trans (subReach_symm G s hstep_ab)⟩
        have h0 : g0 b * M.trans a b * (g0 a).symm = 1 := hg0 a b ⟨hab.1, hmem⟩
        change (if subReach G s v b then τ * g0 b else g0 b) * M.trans a b *
          (if subReach G s v a then τ * g0 a else g0 a).symm = 1
        by_cases hv : subReach G s v a
        · rw [ite_eq_left (hsame.mp hv), ite_eq_left hv]
          change τ * g0 b * M.trans a b * (τ * g0 a)⁻¹ = 1
          have h0' : g0 b * M.trans a b * (g0 a)⁻¹ = 1 := h0
          calc τ * g0 b * M.trans a b * (τ * g0 a)⁻¹
              = τ * (g0 b * M.trans a b * (g0 a)⁻¹) * τ⁻¹ := by simp [mul_assoc]
            _ = τ * 1 * τ⁻¹ := by rw [h0']
            _ = 1 := by simp
        · rw [ite_eq_right (mt hsame.mpr hv), ite_eq_right hv]
          exact h0

/-- On any forest `A` (`edgeRank G A = A.card`), `N_graph G M A = m ^ compCount G A`
(independent of the cover `M`). -/
theorem N_graph_of_forest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (M : GraphCover G m)
    (A : Finset (Finset V)) (hA : A ⊆ graphEdges G) (hfor : edgeRank G A = A.card) :
    N_graph G M A = m ^ compCount G A := by
  obtain ⟨g, hg⟩ := forest_gauge_trivial G M A hA hfor
  rw [← N_graph_gauge G M g A, ← N_graph_canonical G m A hA]
  unfold N_graph
  refine card_eq_card_of_equiv' (Equiv.subtypeEquivRight fun c => ?_)
  have hiff : ∀ e ∈ A, GraphEdgeMatch G (graphGauge M g) e c ↔
      GraphEdgeMatch G (canonGraphCover G m) e c := by
    intro e he
    have heG : e ∈ graphEdges G := hA he
    constructor <;> intro hm u hu v hv huv
    · have heq : e = {u, v} := by
        have hsub2 : ({u, v} : Finset V) ⊆ e := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard2 : ({u, v} : Finset V).card = e.card := by
          rw [Finset.card_pair huv.ne, (graphToHypergraph G).uniform e heG]
        exact (Finset.eq_of_subset_of_card_le hsub2 hcard2.ge).symm
      have h1 := hg u v ⟨huv, heq ▸ he⟩
      have h2 := hm u hu v hv huv
      rw [h1] at h2
      exact h2
    · have heq : e = {u, v} := by
        have hsub2 : ({u, v} : Finset V) ⊆ e := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard2 : ({u, v} : Finset V).card = e.card := by
          rw [Finset.card_pair huv.ne, (graphToHypergraph G).uniform e heG]
        exact (Finset.eq_of_subset_of_card_le hsub2 hcard2.ge).symm
      have h1 := hg u v ⟨huv, heq ▸ he⟩
      rw [h1]
      exact hm u hu v hv huv
  exact ⟨fun hc e he => (hiff e he).mp (hc e he), fun hc e he => (hiff e he).mpr (hc e he)⟩

/-- Quadratic sum inequality `∑ (a_i + 1) a_i ≤ (∑ a_i + 1) (∑ a_i)`. -/
private lemma sum_mul_succ_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ s, (a i + 1) * a i ≤ (∑ i ∈ s, a i + 1) * ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
      have hid : (a x + ∑ i ∈ s, a i + 1) * (a x + ∑ i ∈ s, a i) =
          (a x + 1) * a x + (∑ i ∈ s, a i + 1) * ∑ i ∈ s, a i + 2 * (a x * ∑ i ∈ s, a i) := by ring
      omega

/-- Component-size decomposition of `A.card` and `edgeRank G A`:
every edge subset `A ⊆ graphEdges G` satisfies `2 * A.card ≤ (edgeRank G A + 1) * edgeRank G A`. -/
lemma two_mul_card_le_rank_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) (hA : A ⊆ graphEdges G) :
    2 * A.card ≤ (edgeRank G A + 1) * edgeRank G A := by
  let compV : Quotient (subSetoid G A) → Finset V :=
    fun q => Finset.univ.filter (fun v : V => Quotient.mk (subSetoid G A) v = q)
  have hcomp_pos : ∀ q, 1 ≤ (compV q).card := fun q =>
    Finset.card_pos.mpr ⟨Quotient.out q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq q⟩⟩
  have hsum_V : ∑ q : Quotient (subSetoid G A), (compV q).card = Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (subSetoid G A)) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [compV] using this.symm
  have hsum_rank : ∑ q : Quotient (subSetoid G A), ((compV q).card - 1) = edgeRank G A := by
    have hadd : ∑ q : Quotient (subSetoid G A), (((compV q).card - 1) + 1) = Fintype.card V := by
      rw [← hsum_V]
      refine Finset.sum_congr rfl fun q _ => Nat.sub_add_cancel (hcomp_pos q)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hadd
    unfold edgeRank compCount
    omega
  -- Partition `A` by component: each `e ∈ A` lies inside `compV q` for a unique `q`.
  let compE : Quotient (subSetoid G A) → Finset (Finset V) :=
    fun q => A.filter (fun e => ∀ v ∈ e, Quotient.mk (subSetoid G A) v = q)
  have hA_eq : A = Finset.univ.biUnion compE := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compE, Finset.mem_filter]
    constructor
    · intro he
      rcases (mem_graphEdges_iff G e).mp (hA he) with ⟨u, v, huv, rfl⟩
      refine ⟨Quotient.mk (subSetoid G A) u, he, fun w hw => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G A ⟨huv, he⟩))
    · rintro ⟨_, he, _⟩; exact he
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Quotient (subSetoid G A)))) compE := by
    intro q₁ _ q₂ _ hne
    change Disjoint (compE q₁) (compE q₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (Finset.mem_filter.mp he1).2
    have h2 := (Finset.mem_filter.mp he2).2
    rcases (mem_graphEdges_iff G e).mp (hA (Finset.mem_filter.mp he1).1) with ⟨u, v, _, rfl⟩
    exact hne ((h1 u (by simp)).symm.trans (h2 u (by simp)))
  have hA_sum : A.card = ∑ q : Quotient (subSetoid G A), (compE q).card := by
    conv_lhs => rw [hA_eq]
    exact Finset.card_biUnion (fun q₁ h1 q₂ h2 hne => hdisj h1 h2 hne)
  -- On each component `q`, `2 * (compE q).card ≤ (compV q).card * ((compV q).card - 1)`.
  have hcomp_bound : ∀ q, 2 * (compE q).card ≤ (compV q).card * ((compV q).card - 1) := by
    intro q
    let S := (compV q).offDiag
    have hS_card : S.card = (compV q).card * ((compV q).card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [← hS_card]
    -- Each edge `{u, v} ∈ compE q` produces 2 distinct ordered pairs `(u, v)` and `(v, u)` in `S`.
    let pairsOf : Finset V → Finset (V × V) := fun e => e.offDiag
    have hsubS : (compE q).biUnion pairsOf ⊆ S := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨e, he, hp'⟩
      rcases Finset.mem_offDiag.mp hp' with ⟨h1, h2, hne⟩
      have hq := (Finset.mem_filter.mp he).2
      exact Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq p.1 h1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq p.2 h2⟩, hne⟩
    have hdisjP : ∀ e₁ ∈ compE q, ∀ e₂ ∈ compE q, e₁ ≠ e₂ → Disjoint (pairsOf e₁) (pairsOf e₂) := by
      intro e₁ he1 e₂ he2 hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_offDiag.mp hp1 with ⟨h1a, h1b, hpne⟩
      rcases Finset.mem_offDiag.mp hp2 with ⟨h2a, h2b, _⟩
      have heq1 : e₁ = {p.1, p.2} := by
        have hsub : ({p.1, p.2} : Finset V) ⊆ e₁ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc : ({p.1, p.2} : Finset V).card = e₁.card := by
          rw [Finset.card_pair hpne, (graphToHypergraph G).uniform e₁ (hA (Finset.mem_filter.mp he1).1)]
        exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
      have heq2 : e₂ = {p.1, p.2} := by
        have hsub : ({p.1, p.2} : Finset V) ⊆ e₂ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc : ({p.1, p.2} : Finset V).card = e₂.card := by
          rw [Finset.card_pair hpne, (graphToHypergraph G).uniform e₂ (hA (Finset.mem_filter.mp he2).1)]
        exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
      exact hne (heq1.trans heq2.symm)
    have hcardP : ∀ e ∈ compE q, (pairsOf e).card = 2 := by
      intro e he
      rw [Finset.offDiag_card, (graphToHypergraph G).uniform e (hA (Finset.mem_filter.mp he).1)]
    calc 2 * (compE q).card
        = ∑ e ∈ compE q, (pairsOf e).card := by
            rw [Finset.sum_congr rfl hcardP, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ((compE q).biUnion pairsOf).card :=
            (Finset.card_biUnion (fun e₁ h1 e₂ h2 hne => hdisjP e₁ h1 e₂ h2 hne)).symm
      _ ≤ S.card := Finset.card_le_card hsubS
  calc 2 * A.card
      = ∑ q : Quotient (subSetoid G A), 2 * (compE q).card := by rw [hA_sum, Finset.mul_sum]
    _ ≤ ∑ q : Quotient (subSetoid G A), (compV q).card * ((compV q).card - 1) :=
          Finset.sum_le_sum fun q _ => hcomp_bound q
    _ = ∑ q : Quotient (subSetoid G A), (((compV q).card - 1) + 1) * ((compV q).card - 1) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Nat.sub_add_cancel (hcomp_pos q)]
    _ ≤ (∑ q : Quotient (subSetoid G A), ((compV q).card - 1) + 1) *
          ∑ q : Quotient (subSetoid G A), ((compV q).card - 1) :=
          sum_mul_succ_le Finset.univ (fun q => (compV q).card - 1)
    _ = (edgeRank G A + 1) * edgeRank G A := by rw [hsum_rank]

lemma forest_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) (hA : A ⊆ graphEdges G) (h2 : A.card ≤ 2) :
    edgeRank G A = A.card := by
  have hle := edgeRank_le_card G A hA
  have hq := two_mul_card_le_rank_bound G A hA
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have h01 : edgeRank G A = 0 ∨ edgeRank G A = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0] at hq; omega
    · rw [h1] at hq; omega
  · exact heq

lemma three_le_edgeRank_of_four_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) (hA : A ⊆ graphEdges G) (h4 : 4 ≤ A.card) :
    3 ≤ edgeRank G A := by
  by_contra hlt
  have hle2 : edgeRank G A ≤ 2 := by omega
  have hq := two_mul_card_le_rank_bound G A hA
  nlinarith

/-- Classification of `A.card = 3, edgeRank G A < 3`: `A` is a triangle `{a, b}, {b, c}, {a, c}`. -/
lemma is_triangle_of_card3_rank_lt3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) (hA : A ⊆ graphEdges G)
    (h3 : A.card = 3) (hlt : edgeRank G A < 3) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
      A = {{a, b}, {b, c}, {a, c}} := by
  have hq := two_mul_card_le_rank_bound G A hA
  have hrk2 : edgeRank G A = 2 := by nlinarith
  let compV : Quotient (subSetoid G A) → Finset V :=
    fun q => Finset.univ.filter (fun v : V => Quotient.mk (subSetoid G A) v = q)
  have hcomp_pos : ∀ q, 1 ≤ (compV q).card := fun q =>
    Finset.card_pos.mpr ⟨Quotient.out q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq q⟩⟩
  have hsum_V : ∑ q : Quotient (subSetoid G A), (compV q).card = Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (subSetoid G A)) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [compV] using this.symm
  have hsum_rank : ∑ q : Quotient (subSetoid G A), ((compV q).card - 1) = 2 := by
    have hadd : ∑ q : Quotient (subSetoid G A), (((compV q).card - 1) + 1) = Fintype.card V := by
      rw [← hsum_V]
      refine Finset.sum_congr rfl fun q _ => Nat.sub_add_cancel (hcomp_pos q)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hadd
    unfold edgeRank compCount at hrk2
    omega
  -- Some component has ≥ 3 vertices (otherwise every component has ≤ 2 vertices, so ≤ 2 edges total!).
  let compE : Quotient (subSetoid G A) → Finset (Finset V) :=
    fun q => A.filter (fun e => ∀ v ∈ e, Quotient.mk (subSetoid G A) v = q)
  have hcomp_bound : ∀ q, 2 * (compE q).card ≤ (compV q).card * ((compV q).card - 1) := by
    intro q
    let S := (compV q).offDiag
    have hS_card : S.card = (compV q).card * ((compV q).card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [← hS_card]
    have hsubS : (compE q).biUnion Finset.offDiag ⊆ S := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨e, he, hp'⟩
      rcases Finset.mem_offDiag.mp hp' with ⟨h1, h2, hne⟩
      have hq := (Finset.mem_filter.mp he).2
      exact Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq p.1 h1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq p.2 h2⟩, hne⟩
    have hdisjP : ∀ e₁ ∈ compE q, ∀ e₂ ∈ compE q, e₁ ≠ e₂ → Disjoint e₁.offDiag e₂.offDiag := by
      intro e₁ he1 e₂ he2 hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_offDiag.mp hp1 with ⟨h1a, h1b, hpne⟩
      rcases Finset.mem_offDiag.mp hp2 with ⟨h2a, h2b, _⟩
      have heq1 : e₁ = {p.1, p.2} := by
        have hsub : ({p.1, p.2} : Finset V) ⊆ e₁ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc : ({p.1, p.2} : Finset V).card = e₁.card := by
          rw [Finset.card_pair hpne, (graphToHypergraph G).uniform e₁ (hA (Finset.mem_filter.mp he1).1)]
        exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
      have heq2 : e₂ = {p.1, p.2} := by
        have hsub : ({p.1, p.2} : Finset V) ⊆ e₂ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc : ({p.1, p.2} : Finset V).card = e₂.card := by
          rw [Finset.card_pair hpne, (graphToHypergraph G).uniform e₂ (hA (Finset.mem_filter.mp he2).1)]
        exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
      exact hne (heq1.trans heq2.symm)
    have hcardP : ∀ e ∈ compE q, e.offDiag.card = 2 := fun e he => by
      rw [Finset.offDiag_card, (graphToHypergraph G).uniform e (hA (Finset.mem_filter.mp he).1)]
    calc 2 * (compE q).card
        = ∑ e ∈ compE q, e.offDiag.card := by
            rw [Finset.sum_congr rfl hcardP, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ((compE q).biUnion Finset.offDiag).card :=
            (Finset.card_biUnion (fun e₁ h1 e₂ h2 hne => hdisjP e₁ h1 e₂ h2 hne)).symm
      _ ≤ S.card := Finset.card_le_card hsubS
  have hA_sum : A.card = ∑ q : Quotient (subSetoid G A), (compE q).card := by
    have hA_eq : A = Finset.univ.biUnion compE := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compE, Finset.mem_filter]
      constructor
      · intro he
        rcases (mem_graphEdges_iff G e).mp (hA he) with ⟨u, v, huv, rfl⟩
        refine ⟨Quotient.mk (subSetoid G A) u, he, fun w hw => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rfl
        · exact Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G A ⟨huv, he⟩))
      · rintro ⟨_, he, _⟩; exact he
    conv_lhs => rw [hA_eq]
    refine Finset.card_biUnion fun q₁ _ q₂ _ hne => ?_
    change Disjoint (compE q₁) (compE q₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases (mem_graphEdges_iff G e).mp (hA (Finset.mem_filter.mp he1).1) with ⟨u, _, _, rfl⟩
    exact hne (((Finset.mem_filter.mp he1).2 u (by simp)).symm.trans
      ((Finset.mem_filter.mp he2).2 u (by simp)))
  have hex3 : ∃ q₀, 3 ≤ (compV q₀).card := by
    by_contra hle2
    push Not at hle2
    have hsum : 2 * A.card ≤ 2 * ∑ q : Quotient (subSetoid G A), ((compV q).card - 1) := by
      rw [hA_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => (hcomp_bound q).trans ?_
      have := hle2 q
      have := hcomp_pos q
      nlinarith
    rw [hsum_rank, h3] at hsum
    omega
  obtain ⟨q₀, hq₀⟩ := hex3
  have hq₀_eq : (compV q₀).card = 3 := by
    have hle : (compV q₀).card - 1 ≤ ∑ q : Quotient (subSetoid G A), ((compV q).card - 1) :=
      Finset.single_le_sum (f := fun q => (compV q).card - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₀)
    omega
  have hother : ∀ q, q ≠ q₀ → (compV q).card = 1 := by
    intro q hne
    have hpair : ((compV q).card - 1) + ((compV q₀).card - 1) ≤
        ∑ x : Quotient (subSetoid G A), ((compV x).card - 1) := by
      have hsub : ({q, q₀} : Finset (Quotient (subSetoid G A))) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => (compV x).card - 1) hsub
        (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair hne] at this
    have := hcomp_pos q
    omega
  -- Hence every edge of `A` lies inside `compV q₀` (which has 3 elements `{a, b, c}`).
  obtain ⟨a, b, c, hab, hac, hbc, hV3⟩ := Finset.card_eq_three.mp hq₀_eq
  have hA_sub : A ⊆ {{a, b}, {b, c}, {a, c}} := by
    intro e he
    rcases (mem_graphEdges_iff G e).mp (hA he) with ⟨u, v, huv, rfl⟩
    have hqu : Quotient.mk (subSetoid G A) u = q₀ := by
      by_contra hne
      have hq1 := hother _ hne
      have hv_in : v ∈ compV (Quotient.mk (subSetoid G A) u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G A ⟨huv, he⟩))⟩
      have hu_in : u ∈ compV (Quotient.mk (subSetoid G A) u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have h2 : 2 ≤ (compV (Quotient.mk (subSetoid G A) u)).card :=
        Finset.one_lt_card.mpr ⟨u, hu_in, v, hv_in, huv.ne⟩
      omega
    have hu3 : u ∈ ({a, b, c} : Finset V) := hV3 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqu⟩
    have hv3 : v ∈ ({a, b, c} : Finset V) :=
      hV3 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G A ⟨huv, he⟩))).trans hqu⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu3 hv3 ⊢
    rcases hu3 with rfl | rfl | rfl <;> rcases hv3 with rfl | rfl | rfl
    · exact (huv.ne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact (huv.ne rfl).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact (huv.ne rfl).elim
  have hcard_tri : ({{a, b}, {b, c}, {a, c}} : Finset (Finset V)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hA_eq : A = {{a, b}, {b, c}, {a, c}} :=
    Finset.eq_of_subset_of_card_le hA_sub (by omega)
  have hadj_of_mem : ∀ x y : V, x ≠ y → ({x, y} : Finset V) ∈ A → G.Adj x y := by
    intro x y hxy hmem
    rcases (mem_graphEdges_iff G {x, y}).mp (hA hmem) with ⟨u, v, huv, heq⟩
    have hx : x ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self x {y}
    have hy : y ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hxy rfl).elim
  exact ⟨a, b, c,
    hadj_of_mem a b hab (hA_eq ▸ by simp),
    hadj_of_mem b c hbc (hA_eq ▸ by simp),
    hadj_of_mem a c hac (hA_eq ▸ by simp),
    hA_eq⟩

/-- Exact count on a triangle `A = {{a, b}, {b, c}, {a, c}}`:
`N_graph G M A = fixedCount (M c a * M b c * M a b) * m ^ (|V| - 3)`. -/
theorem N_graph_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (M : GraphCover G m)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    N_graph G M {{a, b}, {b, c}, {a, c}} =
      fixedCount (M.trans c a * M.trans b c * M.trans a b) * m ^ (Fintype.card V - 3) := by
  let S : Finset V := {a, b, c}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
      Finset.card_pair hbc.ne]
  let hol := M.trans c a * M.trans b c * M.trans a b
  let eTri : {f : V → Fin m // ∀ e ∈ ({{a, b}, {b, c}, {a, c}} : Finset (Finset V)), GraphEdgeMatch G M e f} ≃
      {x : Fin m // hol x = x} × ({v : V // v ∉ S} → Fin m) :=
    { toFun := fun f =>
        (⟨f.1 a, by
          have h1 := f.2 {a, b} (by simp) a (by simp) b (by simp) hab
          have h2 := f.2 {b, c} (by simp) b (by simp) c (by simp) hbc
          have h3 := f.2 {a, c} (by simp) c (by simp) a (by simp) hac.symm
          simp only [hol, Equiv.Perm.mul_apply, h1, h2, h3]⟩,
         fun v => f.1 v.1)
      invFun := fun p =>
        let col : V → Fin m := fun v =>
          if hv : v = a then p.1.1
          else if hv2 : v = b then M.trans a b p.1.1
          else if hv3 : v = c then M.trans b c (M.trans a b p.1.1)
          else p.2 ⟨v, by simp [S, hv, hv2, hv3]⟩
        ⟨col, by
          intro e he u hu v hv huv
          have hfa : col a = p.1.1 := by simp [col]
          have hfb : col b = M.trans a b p.1.1 := by simp [col, hab.ne.symm]
          have hfc : col c = M.trans b c (M.trans a b p.1.1) := by
            simp [col, hac.ne.symm, hbc.ne.symm]
          have hhol : M.trans c a (M.trans b c (M.trans a b p.1.1)) = p.1.1 := p.1.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          · rcases hu with hu1 | hu1 <;> rcases hv with hv1 | hv1
            · exact (huv.ne (hu1.trans hv1.symm)).elim
            · rw [hu1, hv1, hfa, hfb]
            · rw [hu1, hv1, hfa, hfb, M.symm a b hab, Equiv.symm_apply_apply]
            · exact (huv.ne (hu1.trans hv1.symm)).elim
          · rcases hu with hu1 | hu1 <;> rcases hv with hv1 | hv1
            · exact (huv.ne (hu1.trans hv1.symm)).elim
            · rw [hu1, hv1, hfb, hfc]
            · rw [hu1, hv1, hfb, hfc, M.symm b c hbc, Equiv.symm_apply_apply]
            · exact (huv.ne (hu1.trans hv1.symm)).elim
          · rcases hu with hu1 | hu1 <;> rcases hv with hv1 | hv1
            · exact (huv.ne (hu1.trans hv1.symm)).elim
            · rw [hu1, hv1, hfa, hfc]
              have hca := M.symm c a hac.symm
              rw [hca, Equiv.symm_apply_eq]
              exact hhol.symm
            · rw [hu1, hv1, hfa, hfc, hhol]
            · exact (huv.ne (hu1.trans hv1.symm)).elim⟩
      left_inv := fun f => by
        apply Subtype.ext; funext v
        by_cases h1 : v = a
        · rw [h1]; simp
        · by_cases h2 : v = b
          · rw [h2]
            simp only [hab.ne.symm, ↓reduceDIte]
            exact f.2 {a, b} (by simp) a (by simp) b (by simp) hab
          · by_cases h3 : v = c
            · rw [h3]
              simp only [hac.ne.symm, hbc.ne.symm, ↓reduceDIte]
              rw [f.2 {a, b} (by simp) a (by simp) b (by simp) hab]
              exact f.2 {b, c} (by simp) b (by simp) c (by simp) hbc
            · simp only [h1, h2, h3, ↓reduceDIte]
      right_inv := fun ⟨⟨x, hx⟩, g⟩ => by
        apply Prod.ext
        · apply Subtype.ext; simp
        · funext ⟨v, hv⟩
          have h1 : v ≠ a := fun h => hv (by simp [S, h])
          have h2 : v ≠ b := fun h => hv (by simp [S, h])
          have h3 : v ≠ c := fun h => hv (by simp [S, h])
          simp only [h1, h2, h3, ↓reduceDIte] }
  unfold N_graph
  refine (card_eq_card_of_equiv eTri).trans ?_
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_coe, hS_card]
  rfl

/-- A graph cover `M` is **flat** if every triangle of `G` has trivial holonomy. -/
def IsFlatGraphCover {V : Type*} (G : SimpleGraph V) {m : ℕ} (M : GraphCover G m) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c →
    M.trans b c * M.trans a b = M.trans a c

/-- On any flat cover, EVERY diamond (`A.card = 5, edgeRank G A = 3`) satisfies
`N_graph G M A = m ^ compCount G A` (identical to canonical!). -/
theorem N_graph_diamond_flat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (M : GraphCover G m) (hflat : IsFlatGraphCover G M)
    (A : Finset (Finset V)) (hA : A ⊆ graphEdges G)
    (h5 : A.card = 5) (hrk3 : edgeRank G A = 3) :
    N_graph G M A = m ^ compCount G A := by
  let compV : Quotient (subSetoid G A) → Finset V :=
    fun q => Finset.univ.filter (fun v : V => Quotient.mk (subSetoid G A) v = q)
  have hcomp_pos : ∀ q, 1 ≤ (compV q).card := fun q =>
    Finset.card_pos.mpr ⟨Quotient.out q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq q⟩⟩
  have hsum_V : ∑ q : Quotient (subSetoid G A), (compV q).card = Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (subSetoid G A)) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [compV] using this.symm
  have hsum_rank : ∑ q : Quotient (subSetoid G A), ((compV q).card - 1) = 3 := by
    have hadd : ∑ q : Quotient (subSetoid G A), (((compV q).card - 1) + 1) = Fintype.card V := by
      rw [← hsum_V]
      refine Finset.sum_congr rfl fun q _ => Nat.sub_add_cancel (hcomp_pos q)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hadd
    unfold edgeRank compCount at hrk3
    omega
  let compE : Quotient (subSetoid G A) → Finset (Finset V) :=
    fun q => A.filter (fun e => ∀ v ∈ e, Quotient.mk (subSetoid G A) v = q)
  have hcomp_bound : ∀ q, 2 * (compE q).card ≤ (compV q).card * ((compV q).card - 1) := by
    intro q
    let S := (compV q).offDiag
    have hS_card : S.card = (compV q).card * ((compV q).card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [← hS_card]
    have hsubS : (compE q).biUnion Finset.offDiag ⊆ S := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨e, he, hp'⟩
      rcases Finset.mem_offDiag.mp hp' with ⟨h1, h2, hne⟩
      have hq := (Finset.mem_filter.mp he).2
      exact Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq p.1 h1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq p.2 h2⟩, hne⟩
    have hdisjP : ∀ e₁ ∈ compE q, ∀ e₂ ∈ compE q, e₁ ≠ e₂ → Disjoint e₁.offDiag e₂.offDiag := by
      intro e₁ he1 e₂ he2 hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_offDiag.mp hp1 with ⟨h1a, h1b, hpne⟩
      rcases Finset.mem_offDiag.mp hp2 with ⟨h2a, h2b, _⟩
      have heq1 : e₁ = {p.1, p.2} := by
        have hsub : ({p.1, p.2} : Finset V) ⊆ e₁ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc : ({p.1, p.2} : Finset V).card = e₁.card := by
          rw [Finset.card_pair hpne, (graphToHypergraph G).uniform e₁ (hA (Finset.mem_filter.mp he1).1)]
        exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
      have heq2 : e₂ = {p.1, p.2} := by
        have hsub : ({p.1, p.2} : Finset V) ⊆ e₂ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc : ({p.1, p.2} : Finset V).card = e₂.card := by
          rw [Finset.card_pair hpne, (graphToHypergraph G).uniform e₂ (hA (Finset.mem_filter.mp he2).1)]
        exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
      exact hne (heq1.trans heq2.symm)
    have hcardP : ∀ e ∈ compE q, e.offDiag.card = 2 := fun e he => by
      rw [Finset.offDiag_card, (graphToHypergraph G).uniform e (hA (Finset.mem_filter.mp he).1)]
    calc 2 * (compE q).card
        = ∑ e ∈ compE q, e.offDiag.card := by
            rw [Finset.sum_congr rfl hcardP, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ((compE q).biUnion Finset.offDiag).card :=
            (Finset.card_biUnion (fun e₁ h1 e₂ h2 hne => hdisjP e₁ h1 e₂ h2 hne)).symm
      _ ≤ S.card := Finset.card_le_card hsubS
  have hA_sum : A.card = ∑ q : Quotient (subSetoid G A), (compE q).card := by
    have hA_eq : A = Finset.univ.biUnion compE := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compE, Finset.mem_filter]
      constructor
      · intro he
        rcases (mem_graphEdges_iff G e).mp (hA he) with ⟨u, v, huv, rfl⟩
        refine ⟨Quotient.mk (subSetoid G A) u, he, fun w hw => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rfl
        · exact Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G A ⟨huv, he⟩))
      · rintro ⟨_, he, _⟩; exact he
    conv_lhs => rw [hA_eq]
    refine Finset.card_biUnion fun q₁ _ q₂ _ hne => ?_
    change Disjoint (compE q₁) (compE q₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases (mem_graphEdges_iff G e).mp (hA (Finset.mem_filter.mp he1).1) with ⟨u, _, _, rfl⟩
    exact hne (((Finset.mem_filter.mp he1).2 u (by simp)).symm.trans
      ((Finset.mem_filter.mp he2).2 u (by simp)))
  -- Some component has ≥ 4 vertices (if all had ≤ 3, then `2 * 5 ≤ 3 * 3 = 9`, impossible!).
  have hex4 : ∃ q₀, 4 ≤ (compV q₀).card := by
    by_contra hle3
    push Not at hle3
    have hsum : 2 * A.card ≤ 3 * ∑ q : Quotient (subSetoid G A), ((compV q).card - 1) := by
      rw [hA_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => (hcomp_bound q).trans ?_
      have := hle3 q
      have := hcomp_pos q
      nlinarith
    rw [hsum_rank, h5] at hsum
    omega
  obtain ⟨q₀, hq₀⟩ := hex4
  have hq₀_eq : (compV q₀).card = 4 := by
    have hle : (compV q₀).card - 1 ≤ ∑ q : Quotient (subSetoid G A), ((compV q).card - 1) :=
      Finset.single_le_sum (f := fun q => (compV q).card - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₀)
    omega
  have hother : ∀ q, q ≠ q₀ → (compV q).card = 1 := by
    intro q hne
    have hpair : ((compV q).card - 1) + ((compV q₀).card - 1) ≤
        ∑ x : Quotient (subSetoid G A), ((compV x).card - 1) := by
      have hsub : ({q, q₀} : Finset (Quotient (subSetoid G A))) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => (compV x).card - 1) hsub
        (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair hne] at this
    have := hcomp_pos q
    omega
  -- All 5 edges of `A` lie inside the 4-element set `S := compV q₀`, so there is a hub vertex `b ∈ S`
  -- adjacent in `A` to ALL 3 other vertices of `S` (since `sum deg = 10` on 4 vertices => max deg = 3)!
  let S := compV q₀
  have hA_in_S : ∀ e ∈ A, e ⊆ S := by
    intro e he v hv
    rcases (mem_graphEdges_iff G e).mp (hA he) with ⟨u, w, huw, rfl⟩
    have hqu : Quotient.mk (subSetoid G A) u = q₀ := by
      by_contra hne
      have hq1 := hother _ hne
      have hw_in : w ∈ compV (Quotient.mk (subSetoid G A) u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G A ⟨huw, he⟩))⟩
      have hu_in : u ∈ compV (Quotient.mk (subSetoid G A) u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have h2 : 2 ≤ (compV (Quotient.mk (subSetoid G A) u)).card :=
        Finset.one_lt_card.mpr ⟨u, hu_in, w, hw_in, huw.ne⟩
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqu⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G A ⟨huw, he⟩))).trans hqu⟩
  -- Pick a hub `b ∈ S` whose degree in `A` is 3 (every other vertex in `S` is adjacent to `b` in `G`!).
  have hsum_deg : ∑ v ∈ S, (A.filter (fun e => v ∈ e)).card = 10 := by
    calc ∑ v ∈ S, (A.filter (fun e => v ∈ e)).card
        = ∑ v ∈ S, ∑ e ∈ A, (if v ∈ e then 1 else 0) := by
            refine Finset.sum_congr rfl fun v _ => by simp
      _ = ∑ e ∈ A, ∑ v ∈ S, (if v ∈ e then 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ A, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hf : S.filter (fun v => v ∈ e) = e := by
              ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hA_in_S e he h, h⟩⟩
            rw [← Finset.card_filter, hf, (graphToHypergraph G).uniform e (hA he)]
      _ = 10 := by rw [Finset.sum_const, smul_eq_mul, h5]
  have hex_hub : ∃ b ∈ S, 3 ≤ (A.filter (fun e => b ∈ e)).card := by
    by_contra h
    push Not at h
    have : ∑ v ∈ S, (A.filter (fun e => v ∈ e)).card ≤ ∑ _v ∈ S, 2 :=
      Finset.sum_le_sum fun v hv => by have := h v hv; omega
    rw [Finset.sum_const, smul_eq_mul, hq₀_eq] at this
    omega
  obtain ⟨b, hbS, hb_deg⟩ := hex_hub
  -- Show `b` is adjacent in `G` to EVERY `x ∈ S` with `x ≠ b`!
  have hhub_adj : ∀ x ∈ S, x ≠ b → G.Adj b x := by
    -- The `≥ 3` edges of `A` incident to `b` give `≥ 3` distinct neighbors of `b` inside `S.erase b` (card 3)!
    let N := (S.erase b).filter (fun x => ({b, x} : Finset V) ∈ A)
    have hN_card : (A.filter (fun e => b ∈ e)).card ≤ N.card := by
      let f : ↥(A.filter (fun e => b ∈ e)) → ↥N := fun e =>
        have heA : e.1 ∈ A := (Finset.mem_filter.mp e.2).1
        have hb_e : b ∈ e.1 := (Finset.mem_filter.mp e.2).2
        have hex : ∃ x ∈ e.1, x ≠ b := by
          have hc : (e.1.erase b).card = 1 := by
            rw [Finset.card_erase_of_mem hb_e, (graphToHypergraph G).uniform e.1 (hA heA)]
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (e.1.erase b).card)
          exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩
        let x := Classical.choose hex
        have hx := Classical.choose_spec hex
        have heq : e.1 = {b, x} := by
          have hsub : ({b, x} : Finset V) ⊆ e.1 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact hb_e; exact hx.1
          have hc : ({b, x} : Finset V).card = e.1.card := by
            rw [Finset.card_pair hx.2.symm, (graphToHypergraph G).uniform e.1 (hA heA)]
          exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx.2, hA_in_S e.1 heA hx.1⟩, heq ▸ heA⟩⟩
      have hinj : Function.Injective f := by
        intro e₁ e₂ h
        have hval := congrArg Subtype.val h
        have heq1 : e₁.1 = {b, (f e₁).1} := by
          have heA : e₁.1 ∈ A := (Finset.mem_filter.mp e₁.2).1
          have hb_e : b ∈ e₁.1 := (Finset.mem_filter.mp e₁.2).2
          have hx := Classical.choose_spec (show ∃ x ∈ e₁.1, x ≠ b by
            have hc : (e₁.1.erase b).card = 1 := by
              rw [Finset.card_erase_of_mem hb_e, (graphToHypergraph G).uniform e₁.1 (hA heA)]
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (e₁.1.erase b).card)
            exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩)
          have hsub : ({b, (f e₁).1} : Finset V) ⊆ e₁.1 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact hb_e; exact hx.1
          have hc : ({b, (f e₁).1} : Finset V).card = e₁.1.card := by
            rw [Finset.card_pair hx.2.symm, (graphToHypergraph G).uniform e₁.1 (hA heA)]
          exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
        have heq2 : e₂.1 = {b, (f e₂).1} := by
          have heA : e₂.1 ∈ A := (Finset.mem_filter.mp e₂.2).1
          have hb_e : b ∈ e₂.1 := (Finset.mem_filter.mp e₂.2).2
          have hx := Classical.choose_spec (show ∃ x ∈ e₂.1, x ≠ b by
            have hc : (e₂.1.erase b).card = 1 := by
              rw [Finset.card_erase_of_mem hb_e, (graphToHypergraph G).uniform e₂.1 (hA heA)]
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (e₂.1.erase b).card)
            exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩)
          have hsub : ({b, (f e₂).1} : Finset V) ⊆ e₂.1 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact hb_e; exact hx.1
          have hc : ({b, (f e₂).1} : Finset V).card = e₂.1.card := by
            rw [Finset.card_pair hx.2.symm, (graphToHypergraph G).uniform e₂.1 (hA heA)]
          exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
        exact Subtype.ext (heq1.trans (hval ▸ heq2.symm))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
    have hN_eq : N = S.erase b := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
      rw [Finset.card_erase_of_mem hbS, hq₀_eq]; omega
    intro x hxS hxb
    have hxN : x ∈ N := hN_eq ▸ Finset.mem_erase.mpr ⟨hxb, hxS⟩
    have hmem : ({b, x} : Finset V) ∈ A := (Finset.mem_filter.mp hxN).2
    rcases (mem_graphEdges_iff G {b, x}).mp (hA hmem) with ⟨u, v, huv, heq⟩
    have hb' : b ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self b {x}
    have hx' : x ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb' hx'
    rcases hb' with rfl | rfl <;> rcases hx' with rfl | rfl
    · exact (hxb rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hxb rfl).elim
  -- Every coloring of `b` plus outside vertices extends uniquely to `S` using `b` as hub,
  -- and flatness on every triangle `{b, u, v}` guarantees ALL 5 edges of `A` match!
  apply le_antisymm (N_graph_le_pow_compCount G M A)
  have hcomp_eq : compCount G A = Fintype.card V - 3 := by
    have := compCount_le_card_V G A
    unfold edgeRank at hrk3
    omega
  rw [hcomp_eq]
  let mkCol : (Fin m × ({v : V // v ∉ S} → Fin m)) →
      {c : V → Fin m // ∀ e ∈ A, GraphEdgeMatch G M e c} := fun ⟨x, g⟩ =>
    ⟨fun v => if hv : v ∈ S then
        if hvb : v = b then x else M.trans b v x
      else g ⟨v, hv⟩, by
      intro e he u hu v hv huv
      have huS : u ∈ S := hA_in_S e he hu
      have hvS : v ∈ S := hA_in_S e he hv
      simp only [dite_eq_left huS, dite_eq_left hvS]
      by_cases hub : u = b
      · subst hub
        rw [dite_eq_left rfl, dite_eq_right huv.ne.symm]
      · by_cases hvb : v = b
        · subst hvb
          rw [dite_eq_right hub, dite_eq_left rfl, M.symm v u huv.symm, Equiv.symm_apply_apply]
        · rw [dite_eq_right hub, dite_eq_right hvb]
          have hbu : G.Adj b u := hhub_adj u huS hub
          have hbv : G.Adj b v := hhub_adj v hvS hvb
          have htri := hflat b u v hbu huv hbv
          exact congrFun (congrArg DFunLike.coe htri) x⟩
  have hinj : Function.Injective mkCol := by
    intro ⟨x₁, g₁⟩ ⟨x₂, g₂⟩ h
    have hfun : ∀ v, (mkCol (x₁, g₁)).1 v = (mkCol (x₂, g₂)).1 v :=
      congrFun (congrArg Subtype.val h)
    have hx : x₁ = x₂ := by
      have := hfun b
      simpa [mkCol, hbS] using this
    have hg : g₁ = g₂ := by
      funext ⟨v, hv⟩
      have := hfun v
      simpa [mkCol, hv] using this
    exact Prod.ext hx hg
  unfold N_graph
  have hcard_dom : m ^ (Fintype.card V - 3) = Fintype.card (Fin m × ({v : V // v ∉ S} → Fin m)) := by
    have h4V : 4 ≤ Fintype.card V := hq₀_eq ▸ Finset.card_le_univ S
    have : Fintype.card V - 3 = (Fintype.card V - 4) + 1 := by omega
    rw [this, pow_succ, mul_comm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, hq₀_eq]
  rw [hcard_dom]
  exact card_le_of_injective'' mkCol hinj

/-! ### Exact Component Weight Formula for `C_2`-Involution Covers -/

/-- A connected component `q` of `(V, A)` is **balanced** for a symmetric edge-bit assignment
`bit : V → V → Bool` if there is a vertex-parity potential `s : V → Bool` realizing `bit`
on every edge of `A` inside component `q`. -/
def compBalanced {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A : Finset (Finset V))
    (bit : V → V → Bool) (q : Quotient (subSetoid G A)) : Prop :=
  ∃ s : V → Bool, ∀ u v, subAdj G A u v → Quotient.mk (subSetoid G A) u = q →
    xor (s u) (s v) = bit u v

/-- Number of unbalanced connected components of `(V, A)` under edge-bit `bit`. -/
noncomputable def unbalCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) (bit : V → V → Bool) : ℕ :=
  (Finset.univ.filter (fun q : Quotient (subSetoid G A) => ¬ compBalanced G A bit q)).card

/-- A `C_2`-involution cover `M` assigns `τ` to edges with `bit u v = true` and `1` otherwise,
where `τ` is an involution (`τ * τ = 1`). -/
def IsInvolutionCover {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (M : GraphCover G m) (bit : V → V → Bool) (τ : Equiv.Perm (Fin m)) : Prop :=
  (∀ x, τ (τ x) = x) ∧
    (∀ u v, G.Adj u v → bit u v = bit v u) ∧
    (∀ u v, G.Adj u v → M.trans u v = if bit u v then τ else 1)

/-- Exact count for ANY `C_2`-involution cover `M` on ANY edge subset `A ⊆ graphEdges G`:
`N_graph G M A = (fixedCount τ) ^ unbalCount * m ^ (compCount - unbalCount)`. -/
theorem N_graph_involution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (M : GraphCover G m)
    (bit : V → V → Bool) (τ : Equiv.Perm (Fin m)) (hinv : IsInvolutionCover G M bit τ)
    (A : Finset (Finset V)) (hA : A ⊆ graphEdges G) :
    N_graph G M A =
      (fixedCount τ) ^ unbalCount G A bit * m ^ (compCount G A - unbalCount G A bit) := by
  rcases hinv with ⟨hτ2, hbitsym, hM⟩
  -- For each component `q`, define its valid root colors: all `Fin m` if balanced, else fixed points of `τ`.
  let rootOK (q : Quotient (subSetoid G A)) (x : Fin m) : Prop :=
    compBalanced G A bit q ∨ τ x = x
  have hroot_card : ∀ q, Fintype.card {x : Fin m // rootOK q x} =
      if compBalanced G A bit q then m else fixedCount τ := by
    intro q
    by_cases hb : compBalanced G A bit q
    · rw [ite_eq_left hb]
      have hall : ∀ x : Fin m, rootOK q x := fun _ => Or.inl hb
      exact (card_eq_card_of_equiv (Equiv.subtypeUnivEquiv hall)).trans (Fintype.card_fin m)
    · rw [ite_eq_right hb]
      have hiff : ∀ x : Fin m, rootOK q x ↔ τ x = x := fun x => by
        simp [rootOK, hb]
      exact (card_eq_card_of_equiv (Equiv.subtypeEquivRight hiff)).trans (Fintype.card_subtype _)
  -- Key helper: any `A`-matching coloring `c` satisfies `rootOK q (c (Quotient.out q))`.
  have hroot_valid : ∀ (c : {c : V → Fin m // ∀ e ∈ A, GraphEdgeMatch G M e c})
      (q : Quotient (subSetoid G A)), rootOK q (c.1 (Quotient.out q)) := by
    intro c q
    by_cases hfix : τ (c.1 (Quotient.out q)) = c.1 (Quotient.out q)
    · exact Or.inr hfix
    · left
      let x := c.1 (Quotient.out q)
      have htwo_reach : ∀ w, subReach G A (Quotient.out q) w → c.1 w = x ∨ c.1 w = τ x := by
        intro w hw
        induction hw with
        | refl => exact Or.inl rfl
        | @tail b d _ hbd ih =>
            have hm := c.2 {b, d} hbd.2 b (by simp) d (by simp) hbd.1
            rw [hM b d hbd.1] at hm
            by_cases hbit : bit b d = true
            · rw [ite_eq_left hbit] at hm
              rcases ih with h1 | h1
              · exact Or.inr (hm.symm.trans (congrArg τ h1))
              · exact Or.inl (hm.symm.trans ((congrArg τ h1).trans (hτ2 x)))
            · rw [ite_eq_right hbit] at hm
              simp only [Equiv.Perm.one_apply] at hm
              rwa [← hm]
      have htwo : ∀ w, Quotient.mk (subSetoid G A) w = q → c.1 w = x ∨ c.1 w = τ x := fun w hw =>
        htwo_reach w (Quotient.exact ((Quotient.out_eq q).trans hw.symm))
      have hfix' : x ≠ τ x := fun h => hfix h.symm
      refine ⟨fun w => decide (c.1 w = τ x), fun u v huv hqu => ?_⟩
      have hm := c.2 {u, v} huv.2 u (by simp) v (by simp) huv.1
      rw [hM u v huv.1] at hm
      dsimp only
      rcases htwo u hqu with hu1 | hu1
      · cases hbit : bit u v
        · rw [hbit] at hm; simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply] at hm
          rw [hu1] at hm ⊢; rw [← hm]; simp
        · rw [hbit] at hm; simp only [↓reduceIte] at hm
          rw [hu1] at hm ⊢; rw [← hm]; simp [hfix']
      · cases hbit : bit u v
        · rw [hbit] at hm; simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply] at hm
          rw [hu1] at hm ⊢; rw [← hm]; simp
        · rw [hbit] at hm; simp only [↓reduceIte] at hm
          rw [hu1, hτ2 x] at hm
          rw [hu1, ← hm]; simp [hfix']
  -- Bijection between `A`-matching colorings and choices of a valid root color per component.
  let eInv : {c : V → Fin m // ∀ e ∈ A, GraphEdgeMatch G M e c} ≃
      ((q : Quotient (subSetoid G A)) → {x : Fin m // rootOK q x}) :=
    { toFun := fun c q => ⟨c.1 (Quotient.out q), hroot_valid c q⟩
      invFun := fun f =>
        ⟨fun v =>
          let q := Quotient.mk (subSetoid G A) v
          if hb : compBalanced G A bit q then
            let s := Classical.choose hb
            if xor (s v) (s (Quotient.out q)) then τ (f q).1 else (f q).1
          else (f q).1, by
          intro e he u hu v hv huv
          have heG : e ∈ graphEdges G := hA he
          have heq : e = {u, v} := by
            have hsub2 : ({u, v} : Finset V) ⊆ e := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption
            have hcard2 : ({u, v} : Finset V).card = e.card := by
              rw [Finset.card_pair huv.ne, (graphToHypergraph G).uniform e heG]
            exact (Finset.eq_of_subset_of_card_le hsub2 hcard2.ge).symm
          have hadj : subAdj G A u v := ⟨huv, heq ▸ he⟩
          have hqeq : Quotient.mk (subSetoid G A) u = Quotient.mk (subSetoid G A) v :=
            Quotient.sound (Relation.ReflTransGen.single hadj)
          rw [hM u v huv]
          dsimp only
          rw [hqeq]
          let q := Quotient.mk (subSetoid G A) v
          by_cases hb : compBalanced G A bit q
          · rw [dite_eq_left hb, dite_eq_left hb]
            let s := Classical.choose hb
            have hs : xor (s u) (s v) = bit u v :=
              Classical.choose_spec hb u v hadj hqeq
            change (if bit u v = true then τ else 1)
                (if xor (s u) (s (Quotient.out q)) = true then τ (f q).1 else (f q).1) =
              if xor (s v) (s (Quotient.out q)) = true then τ (f q).1 else (f q).1
            rw [← hs]
            cases s u <;> cases s v <;> cases s (Quotient.out q) <;> simp [hτ2]
          · rw [dite_eq_right hb, dite_eq_right hb]
            have hfix : τ (f q).1 = (f q).1 := (f q).2.resolve_left hb
            cases bit u v
            · simp
            · change τ (f q).1 = (f q).1; exact hfix⟩
      left_inv := fun c => by
        apply Subtype.ext; funext v
        let q := Quotient.mk (subSetoid G A) v
        have hreach : subReach G A (Quotient.out q) v := Quotient.exact (Quotient.out_eq q)
        dsimp only
        by_cases hb : compBalanced G A bit q
        · rw [dite_eq_left hb]
          let s := Classical.choose hb
          have hspec := Classical.choose_spec hb
          have hind : ∀ w, subReach G A (Quotient.out q) w →
              (if xor (s w) (s (Quotient.out q)) then τ (c.1 (Quotient.out q)) else c.1 (Quotient.out q)) =
                c.1 w := by
            intro w hw
            induction hw with
            | refl => simp
            | @tail b d hqb hbd ih =>
                have hq_b : Quotient.mk (subSetoid G A) b = q :=
                  (Quotient.sound (subReach_symm G A hqb)).trans (Quotient.out_eq q)
                have hs : xor (s b) (s d) = bit b d := hspec b d hbd hq_b
                have hm := c.2 {b, d} hbd.2 b (by simp) d (by simp) hbd.1
                rw [hM b d hbd.1] at hm
                rw [← hm, ← ih, ← hs]
                cases s b <;> cases s d <;> cases s (Quotient.out q) <;> simp [hτ2]
          exact hind v hreach
        · rw [dite_eq_right hb]
          have hfix : τ (c.1 (Quotient.out q)) = c.1 (Quotient.out q) :=
            (hroot_valid c q).resolve_left hb
          have hind : ∀ w, subReach G A (Quotient.out q) w → c.1 (Quotient.out q) = c.1 w := by
            intro w hw
            induction hw with
            | refl => rfl
            | @tail b d _ hbd ih =>
                have hm := c.2 {b, d} hbd.2 b (by simp) d (by simp) hbd.1
                rw [hM b d hbd.1, ← ih] at hm
                cases hbit : bit b d
                · rw [hbit] at hm; simpa using hm
                · rw [hbit] at hm; simpa [hfix] using hm
          exact hind v hreach
      right_inv := fun f => funext fun q => by
        apply Subtype.ext
        dsimp only
        rw [Quotient.out_eq q]
        by_cases hb : compBalanced G A bit q
        · simp [dite_eq_left hb]
        · simp [dite_eq_right hb] }
  unfold N_graph
  refine (card_eq_card_of_equiv eInv).trans ?_
  rw [Fintype.card_pi]
  simp_rw [hroot_card]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
  congr 1
  congr 1
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Quotient (subSetoid G A))))
    (p := fun q => compBalanced G A bit q)
  rw [Finset.card_univ] at hpart
  exact Nat.eq_sub_of_add_eq hpart

/-- Every unbalanced component of `(V, A)` contains a cycle, so `unbalCount ≤ |A| - edgeRank`. -/
lemma unbalCount_le_nullity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (Finset V)) (hA : A ⊆ graphEdges G)
    (bit : V → V → Bool) (hbitsym : ∀ u v, G.Adj u v → bit u v = bit v u) :
    unbalCount G A bit ≤ A.card - edgeRank G A := by
  let compV : Quotient (subSetoid G A) → Finset V :=
    fun q => Finset.univ.filter (fun v : V => Quotient.mk (subSetoid G A) v = q)
  let compE : Quotient (subSetoid G A) → Finset (Finset V) :=
    fun q => A.filter (fun e => ∀ v ∈ e, Quotient.mk (subSetoid G A) v = q)
  have hcomp_pos : ∀ q, 1 ≤ (compV q).card := fun q =>
    Finset.card_pos.mpr ⟨Quotient.out q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq q⟩⟩
  have hsum_V : ∑ q : Quotient (subSetoid G A), (compV q).card = Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (subSetoid G A)) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [compV] using this.symm
  have hsum_rank : ∑ q : Quotient (subSetoid G A), ((compV q).card - 1) = edgeRank G A := by
    have hadd : ∑ q : Quotient (subSetoid G A), (((compV q).card - 1) + 1) = Fintype.card V := by
      rw [← hsum_V]
      refine Finset.sum_congr rfl fun q _ => Nat.sub_add_cancel (hcomp_pos q)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hadd
    unfold edgeRank compCount
    omega
  have hA_sum : A.card = ∑ q : Quotient (subSetoid G A), (compE q).card := by
    have hA_eq : A = Finset.univ.biUnion compE := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compE, Finset.mem_filter]
      constructor
      · intro he
        rcases (mem_graphEdges_iff G e).mp (hA he) with ⟨u, v, huv, rfl⟩
        refine ⟨Quotient.mk (subSetoid G A) u, he, fun w hw => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rfl
        · exact Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G A ⟨huv, he⟩))
      · rintro ⟨_, he, _⟩; exact he
    conv_lhs => rw [hA_eq]
    refine Finset.card_biUnion fun q₁ _ q₂ _ hne => ?_
    change Disjoint (compE q₁) (compE q₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases (mem_graphEdges_iff G e).mp (hA (Finset.mem_filter.mp he1).1) with ⟨u, _, _, rfl⟩
    exact hne (((Finset.mem_filter.mp he1).2 u (by simp)).symm.trans
      ((Finset.mem_filter.mp he2).2 u (by simp)))
  -- For each component `q`, `compE q` has `edgeRank G (compE q) = (compV q).card - 1`!
  have hcomp_rk : ∀ q, edgeRank G (compE q) = (compV q).card - 1 := by
    intro q
    -- Vertices outside `compV q` are isolated in `compE q`; vertices inside `compV q` form 1 component.
    have hreach_q : ∀ u v, subReach G (compE q) u v ↔
        u = v ∨ (Quotient.mk (subSetoid G A) u = q ∧ Quotient.mk (subSetoid G A) v = q) := by
      intro u v
      constructor
      · intro h
        induction h with
        | refl => exact Or.inl rfl
        | @tail b d _ hbd ih =>
            have hq_all := (Finset.mem_filter.mp hbd.2).2
            have hqb : Quotient.mk (subSetoid G A) b = q := hq_all b (by simp)
            have hqd : Quotient.mk (subSetoid G A) d = q := hq_all d (by simp)
            rcases ih with rfl | ⟨hqu, _⟩
            · exact Or.inr ⟨hqb, hqd⟩
            · exact Or.inr ⟨hqu, hqd⟩
      · rintro (rfl | ⟨hqu, hqv⟩)
        · exact Relation.ReflTransGen.refl
        · have hAuv : subReach G A u v := Quotient.exact (hqu.trans hqv.symm)
          induction hAuv with
          | refl => exact Relation.ReflTransGen.refl
          | @tail b d hub hbd ih =>
              have hqb : Quotient.mk (subSetoid G A) b = q :=
                (Quotient.sound (subReach_symm G A hub)).trans hqu
              have hqd : Quotient.mk (subSetoid G A) d = q :=
                (Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G A hbd))).trans hqb
              have hmem : ({b, d} : Finset V) ∈ compE q := by
                refine Finset.mem_filter.mpr ⟨hbd.2, fun w hw => ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption
              exact (ih hqb).tail ⟨hbd.1, hmem⟩
    -- Bijection `Quotient (subSetoid G (compE q)) ≃ Option {v : V // v ∉ compV q}`.
    let eQ : Quotient (subSetoid G (compE q)) ≃ Option {v : V // v ∉ compV q} :=
      { toFun := Quotient.lift (fun v =>
            if hv : v ∈ compV q then none else some ⟨v, hv⟩) (by
          intro u v huv
          rcases (hreach_q u v).mp huv with rfl | ⟨hqu, hqv⟩
          · rfl
          · have hu : u ∈ compV q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqu⟩
            have hv : v ∈ compV q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqv⟩
            simp [dite_eq_left hu, dite_eq_left hv])
        invFun := fun o => o.elim (Quotient.mk (subSetoid G (compE q)) (Quotient.out q))
          (fun v => Quotient.mk (subSetoid G (compE q)) v.1)
        left_inv := fun c => Quotient.inductionOn c fun v => by
          dsimp only
          rw [Quotient.lift_mk]
          by_cases hv : v ∈ compV q
          · rw [dite_eq_left hv, Option.elim_none]
            exact Quotient.sound ((hreach_q _ _).mpr
              (Or.inr ⟨Quotient.out_eq q, (Finset.mem_filter.mp hv).2⟩))
          · rw [dite_eq_right hv]; rfl
        right_inv := fun o => by
          cases o with
          | none =>
              have hmem : Quotient.out q ∈ compV q :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq q⟩
              simp [dite_eq_left hmem]
          | some v =>
              simp [dite_eq_right v.2] }
    unfold edgeRank compCount
    have hc : Fintype.card (Quotient (subSetoid G (compE q))) =
        (Fintype.card V - (compV q).card) + 1 := by
      refine (card_eq_card_of_equiv eQ).trans ?_
      rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hc]
    have hleV : (compV q).card ≤ Fintype.card V := Finset.card_le_univ _
    have hpos := hcomp_pos q
    omega
  -- Every component `q` satisfies `(compV q).card - 1 ≤ (compE q).card`, and if unbalanced then strict!
  have hcomp_ge : ∀ q, (compV q).card - 1 ≤ (compE q).card := fun q => by
    rw [← hcomp_rk q]
    exact edgeRank_le_card G (compE q) ((Finset.filter_subset _ _).trans hA)
  have hunbal_gt : ∀ q, ¬ compBalanced G A bit q → (compV q).card ≤ (compE q).card := by
    intro q hunbal
    by_contra hlt
    have heq : edgeRank G (compE q) = (compE q).card := by
      have := hcomp_ge q; rw [hcomp_rk q]; omega
    -- Apply `forest_gauge_trivial` with `m = 2` and `swap` on `bit` edges!
    let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let M2 : GraphCover G 2 :=
      { trans := fun u v => if G.Adj u v ∧ bit u v then sw else 1
        symm := fun u v huv => by
          have hsym := hbitsym u v huv
          have hvu : G.Adj v u := huv.symm
          by_cases hb : bit u v = true
          · rw [ite_eq_left ⟨hvu, hsym ▸ hb⟩, ite_eq_left ⟨huv, hb⟩]
            exact Equiv.symm_swap 0 1
          · have hb' : ¬ (bit u v = true) := hb
            rw [ite_eq_right (fun h => hb' (hsym.symm ▸ h.2)),
              ite_eq_right (fun h => hb' h.2)]
            rfl }
    obtain ⟨g, hg⟩ := forest_gauge_trivial G M2 (compE q) ((Finset.filter_subset _ _).trans hA) heq
    apply hunbal
    refine ⟨fun v => decide (g v 0 = 1), fun u v huv hqu => ?_⟩
    have hqv : Quotient.mk (subSetoid G A) v = q :=
      (Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G A huv))).trans hqu
    have hmem : ({u, v} : Finset V) ∈ compE q := by
      refine Finset.mem_filter.mpr ⟨huv.2, fun w hw => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have h1 := congrFun (congrArg DFunLike.coe (hg u v ⟨huv.1, hmem⟩)) (g u 0)
    simp only [graphGauge, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply,
      M2] at h1
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    cases hb : bit u v
    · simp only [hb, Bool.false_eq_true, and_false, ↓reduceIte, Equiv.Perm.one_apply] at h1
      dsimp only
      rw [h1]; simp
    · simp only [hb, huv.1, and_self, ↓reduceIte, sw] at h1
      have hne : g v 0 ≠ g u 0 := by
        intro heqg
        rw [← heqg] at h1
        have hswap01 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
        rw [hswap01] at h1
        have h01' : (1 : Fin 2) = 0 := (g v).injective h1
        exact absurd h01' (by decide)
      rcases h01 (g u 0) with hu0 | hu1 <;> rcases h01 (g v 0) with hv0 | hv1
      · exact (hne (hv0.trans hu0.symm)).elim
      · simp [hu0, hv1]
      · simp [hu1, hv0]
      · exact (hne (hv1.trans hu1.symm)).elim
  -- Sum over all components `q`!
  have hsum_diff : ∑ q : Quotient (subSetoid G A), ((compE q).card - ((compV q).card - 1)) =
      A.card - edgeRank G A := by
    have hadd : ∑ q : Quotient (subSetoid G A),
        (((compE q).card - ((compV q).card - 1)) + ((compV q).card - 1)) = A.card := by
      rw [hA_sum]
      refine Finset.sum_congr rfl fun q _ => Nat.sub_add_cancel (hcomp_ge q)
    rw [Finset.sum_add_distrib, hsum_rank] at hadd
    omega
  rw [← hsum_diff]
  unfold unbalCount
  calc (Finset.univ.filter (fun q => ¬ compBalanced G A bit q)).card
      = ∑ _q ∈ Finset.univ.filter (fun q => ¬ compBalanced G A bit q), 1 := by simp
    _ ≤ ∑ q ∈ Finset.univ.filter (fun q => ¬ compBalanced G A bit q),
          ((compE q).card - ((compV q).card - 1)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h1 := hunbal_gt q (Finset.mem_filter.mp hq).2
        have h2 := hcomp_pos q
        omega
    _ ≤ ∑ q : Quotient (subSetoid G A), ((compE q).card - ((compV q).card - 1)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ## Section 5: Hypergraph Kaul–Mudrock Q7 Disproof for Every Uniformity `r ≥ 3` -/

/-- The 64 edges `(u, v, tag)` of the 20-vertex projective 4-cube `G20`, with `u < v`.
Tag `64` marks the 19 spanning-tree edges; tags `0..63` identify the 45 non-tree edges. -/
def G20_edgeList : List (Fin 20 × Fin 20 × Fin 65) := [
  (0, 1, 64), (0, 2, 64), (0, 4, 64), (0, 7, 3), (1, 3, 64), (1, 5, 64), (1, 6, 6), (2, 3, 7),
  (2, 5, 8), (2, 6, 64), (3, 4, 10), (3, 7, 64), (4, 5, 12), (4, 6, 13), (5, 7, 14), (6, 7, 15),
  (0, 8, 64), (1, 8, 17), (2, 8, 18), (3, 8, 19), (4, 9, 64), (5, 9, 21), (6, 9, 22), (7, 9, 23),
  (0, 10, 64), (1, 10, 25), (4, 10, 26), (5, 10, 27), (2, 11, 64), (3, 11, 29), (6, 11, 30), (7, 11, 31),
  (0, 12, 64), (1, 12, 33), (7, 12, 34), (6, 12, 35), (2, 13, 64), (3, 13, 37), (5, 13, 38), (4, 13, 39),
  (0, 14, 64), (2, 14, 41), (4, 14, 42), (6, 14, 43), (1, 15, 64), (3, 15, 45), (5, 15, 46), (7, 15, 47),
  (0, 16, 64), (2, 16, 49), (7, 16, 50), (5, 16, 51), (1, 17, 64), (3, 17, 53), (6, 17, 54), (4, 17, 55),
  (0, 18, 64), (4, 18, 57), (7, 18, 58), (3, 18, 59), (1, 19, 64), (5, 19, 61), (6, 19, 62), (2, 19, 63)
]

/-- The 16 twisted non-tree edge tags generating the unique nontrivial `C_2` flat cover of `G20`. -/
def G20_twisted : List (Fin 65) :=
  [3, 6, 8, 10, 34, 35, 38, 39, 50, 51, 54, 55, 58, 59, 62, 63]

/-- O(1) adjacency bitmask for each vertex of `G20`. -/
def G20_adjMask (u : Fin 20) : ℕ :=
  match u.val with
  | 0 => 349590  | 1 => 693609  | 2 => 616809  | 3 => 436630
  | 4 => 419433  | 5 => 632470  | 6 => 678550  | 7 => 367209
  | 8 => 15      | 9 => 240     | 10 => 51     | 11 => 204
  | 12 => 195    | 13 => 60     | 14 => 85     | 15 => 170
  | 16 => 165    | 17 => 90     | 18 => 153    | _ => 102

/-- O(1) `C_2`-cocycle twisted-edge bitmask for each vertex of `G20`. -/
def G20_bitMask (u : Fin 20) : ℕ :=
  match u.val with
  | 0 => 128     | 1 => 64      | 2 => 524320  | 3 => 262160
  | 4 => 139272  | 5 => 73732   | 6 => 659458  | 7 => 331777
  | 8 => 0       | 9 => 0       | 10 => 0      | 11 => 0
  | 12 => 192    | 13 => 48     | 14 => 0      | 15 => 0
  | 16 => 160    | 17 => 80     | 18 => 136    | _ => 68

/-- Computable O(1) adjacency predicate for `G20`. -/
def G20_adjBool (u v : Fin 20) : Bool :=
  ((G20_adjMask u >>> v.val) &&& 1) == 1

/-- Computable O(1) `C_2`-cocycle bit on edges of `G20`. -/
def G20_bit (u v : Fin 20) : Bool :=
  ((G20_bitMask u >>> v.val) &&& 1) == 1

lemma G20_adjBool_symm : ∀ u v : Fin 20, G20_adjBool u v = G20_adjBool v u := by decide

lemma G20_bit_symm : ∀ u v : Fin 20, G20_bit u v = G20_bit v u := by decide

lemma G20_adjBool_irrefl : ∀ v : Fin 20, G20_adjBool v v = false := by decide

lemma G20_adjBool_eq_list : ∀ u v : Fin 20,
    G20_adjBool u v = G20_edgeList.any (fun e => (e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)) := by
  decide

/-- The 20-vertex, 64-edge projective 4-cube `G20`. -/
def G20 : SimpleGraph (Fin 20) where
  Adj u v := G20_adjBool u v = true
  symm := ⟨fun u v h => by rwa [G20_adjBool_symm]⟩
  loopless := ⟨fun v h => by rw [G20_adjBool_irrefl v] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel G20.Adj := fun u v => inferInstanceAs (Decidable (G20_adjBool u v = true))

/-- Reversal involution `x ↦ m - 1 - x` on `Fin m`: fixed-point-free whenever `m` is even. -/
def flipPerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun x := ⟨m - 1 - x.val, by omega⟩
  invFun x := ⟨m - 1 - x.val, by omega⟩
  left_inv x := Fin.ext (by dsimp; omega)
  right_inv x := Fin.ext (by dsimp; omega)

lemma flipPerm_invol (m : ℕ) (x : Fin m) : flipPerm m (flipPerm m x) = x :=
  (flipPerm m).left_inv x

lemma fixedCount_flipPerm_even {m : ℕ} (hm : Even m) : fixedCount (flipPerm m) = 0 := by
  unfold fixedCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have hv := congrArg Fin.val hx
  simp only [flipPerm, Equiv.coe_fn_mk] at hv
  rcases hm with ⟨k, hk⟩
  omega

/-- Parity lemma: every involution on `Fin m` with `m` odd has at least 1 fixed point. -/
lemma fixedCount_pos_of_odd_involution {m : ℕ} (τ : Equiv.Perm (Fin m))
    (hτ : ∀ x, τ (τ x) = x) (hodd : Odd m) :
    1 ≤ fixedCount τ := by
  by_contra h0
  have hzero : fixedCount τ = 0 := by omega
  have hfree : ∀ x : Fin m, τ x ≠ x := by
    intro x hx
    have hmem : x ∈ Finset.univ.filter (fun y : Fin m => τ y = y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [Finset.card_eq_zero.mp hzero] at hmem
    exact Finset.notMem_empty _ hmem
  let S := Finset.univ.filter (fun x : Fin m => x < τ x)
  have himg : S.image τ = Finset.univ.filter (fun x : Fin m => ¬ x < τ x) := by
    ext x
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hτ]
      exact hy.le
    · intro hx
      exact ⟨τ x, by rw [hτ]; exact lt_of_le_of_ne hx (hfree x), hτ x⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun x : Fin m => x < τ x)
  rw [Finset.card_univ, Fintype.card_fin, ← himg, Finset.card_image_of_injective _ τ.injective] at hsum
  change S.card + S.card = m at hsum
  rcases hodd with ⟨k, hk⟩
  omega

/-- Every triangle of `G20` has even `G20_bit` parity. -/
lemma G20_bit_triangle_even :
    ∀ e ∈ G20_edgeList, ∀ w : Fin 20,
      G20_adjBool e.1 w = true → G20_adjBool e.2.1 w = true →
        xor (G20_bit e.1 e.2.1) (G20_bit e.2.1 w) = G20_bit e.1 w := by
  have hall : G20_edgeList.all (fun e => (List.finRange 20).all (fun w =>
      !G20_adjBool e.1 w || !G20_adjBool e.2.1 w ||
        (xor (G20_bit e.1 e.2.1) (G20_bit e.2.1 w) == G20_bit e.1 w))) = true := by decide
  intro e he w h1 h2
  have h1' := List.all_eq_true.mp hall e he
  have h2' := List.all_eq_true.mp h1' w (List.mem_finRange w)
  simp only [h1, h2, Bool.not_true, Bool.false_or, beq_iff_eq] at h2'
  exact h2'

lemma G20_bit_triangle_even_all (a b c : Fin 20)
    (hab : G20.Adj a b) (hbc : G20.Adj b c) (hac : G20.Adj a c) :
    xor (G20_bit a b) (G20_bit b c) = G20_bit a c := by
  have hab' : G20_edgeList.any (fun e => (e.1 == a && e.2.1 == b) || (e.1 == b && e.2.1 == a)) = true := by
    rw [← G20_adjBool_eq_list]; exact hab
  have hex : ∃ e ∈ G20_edgeList, (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a) := by
    rcases List.any_eq_true.mp hab' with ⟨e, he, hcond⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨e, he, hcond⟩
  rcases hex with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · subst h1; subst h2
    exact G20_bit_triangle_even e he c hac hbc
  · subst h1; subst h2
    have h := G20_bit_triangle_even e he c hbc hac
    rw [G20_bit_symm e.1 e.2.1] at h
    cases hba : G20_bit e.2.1 e.1 <;> cases hca : G20_bit e.1 c <;> cases hcb : G20_bit e.2.1 c <;>
      simp [hba, hca, hcb] at h ⊢

/-- The canonical flat `C_2` model cover on `G20` assigning `flipPerm m` to twisted edges. -/
def G20_modelCover (m : ℕ) : GraphCover G20 m where
  trans u v := if G20.Adj u v ∧ G20_bit u v then flipPerm m else 1
  symm u v huv := by
    have hvu : G20.Adj v u := huv.symm
    have hsym := G20_bit_symm u v
    by_cases hb : G20_bit u v = true
    · rw [ite_eq_left ⟨hvu, hsym ▸ hb⟩, ite_eq_left ⟨huv, hb⟩]
      rfl
    · rw [ite_eq_right (fun h => hb (hsym.symm ▸ h.2)),
        ite_eq_right (fun h => hb h.2)]
      rfl

lemma G20_modelCover_involution (m : ℕ) :
    IsInvolutionCover G20 (G20_modelCover m) G20_bit (flipPerm m) := by
  refine ⟨flipPerm_invol m, fun u v _ => G20_bit_symm u v, fun u v huv => ?_⟩
  simp [G20_modelCover, huv]

lemma G20_modelCover_flat (m : ℕ) : IsFlatGraphCover G20 (G20_modelCover m) := by
  intro a b c hab hbc hac
  have hpar := G20_bit_triangle_even_all a b c hab hbc hac
  ext x
  simp only [G20_modelCover, hab, hbc, hac, true_and, Equiv.Perm.mul_apply]
  cases h1 : G20_bit a b <;> cases h2 : G20_bit b c <;>
    (rw [h1, h2] at hpar; simp [← hpar, flipPerm_invol])

/-- Spanning-tree gauge frame on `G20` normalizing all 19 tree edges to the identity. -/
def G20_frame {m : ℕ} (M : GraphCover G20 m) (v : Fin 20) : Equiv.Perm (Fin m) :=
  match v.val with
  | 0 => 1
  | 1 | 2 | 4 | 8 | 10 | 12 | 14 | 16 | 18 => M.trans 0 v
  | 3 | 5 | 15 | 17 | 19 => M.trans 1 v * M.trans 0 1
  | 6 | 11 | 13 => M.trans 2 v * M.trans 0 2
  | 7 => M.trans 3 v * (M.trans 1 3 * M.trans 0 1)
  | _ => M.trans 4 v * M.trans 0 4

/-- Normalized tree-frame cover `M' = graphGauge M (fun v => (G20_frame M v).symm)`. -/
def G20_normalize {m : ℕ} (M : GraphCover G20 m) : GraphCover G20 m :=
  graphGauge M (fun v => (G20_frame M v).symm)

lemma IsFlatGraphCover_gauge {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (M : GraphCover G m) (g : V → Equiv.Perm (Fin m)) (hflat : IsFlatGraphCover G M) :
    IsFlatGraphCover G (graphGauge M g) := by
  intro a b c hab hbc hac
  have h := hflat a b c hab hbc hac
  change (g c * M.trans b c * (g b)⁻¹) * (g b * M.trans a b * (g a)⁻¹) =
    g c * M.trans a c * (g a)⁻¹
  calc (g c * M.trans b c * (g b)⁻¹) * (g b * M.trans a b * (g a)⁻¹)
      = g c * (M.trans b c * M.trans a b) * (g a)⁻¹ := by simp [mul_assoc]
    _ = g c * M.trans a c * (g a)⁻¹ := by rw [h]

/-- Helper for deriving edge identities in a group from `b * a = c`. -/
private lemma grp_eq_of_mul_right {G : Type*} [Group G] {a b c : G} (h : b * a = c) :
    b = c * a⁻¹ := by rw [← h, mul_inv_cancel_right]

private lemma grp_eq_of_mul_left {G : Type*} [Group G] {a b c : G} (h : b * a = c) :
    a = b⁻¹ * c := by rw [← h, inv_mul_cancel_left]

/-- **Flat `C_2`-Rigidity of `G20`**: every flat cover `M` of `G20` normalizes in the spanning-tree
frame to an involution cover `IsInvolutionCover G20 (G20_normalize M) G20_bit τ`! -/
theorem G20_flat_normalize_involution {m : ℕ} (M : GraphCover G20 m)
    (hflat : IsFlatGraphCover G20 M) :
    ∃ τ : Equiv.Perm (Fin m), IsInvolutionCover G20 (G20_normalize M) G20_bit τ := by
  let p := G20_normalize M
  have hpflat : IsFlatGraphCover G20 p := IsFlatGraphCover_gauge G20 M _ hflat
  -- All 19 tree edges equal `1` in `p`.
  have t01 : p.trans 0 1 = 1 := by change (M.trans 0 1)⁻¹ * M.trans 0 1 * 1⁻¹ = 1; simp
  have t02 : p.trans 0 2 = 1 := by change (M.trans 0 2)⁻¹ * M.trans 0 2 * 1⁻¹ = 1; simp
  have t04 : p.trans 0 4 = 1 := by change (M.trans 0 4)⁻¹ * M.trans 0 4 * 1⁻¹ = 1; simp
  have t13 : p.trans 1 3 = 1 := by
    change (M.trans 1 3 * M.trans 0 1)⁻¹ * M.trans 1 3 * (M.trans 0 1)⁻¹⁻¹ = 1
    simp [mul_assoc]
  have t15 : p.trans 1 5 = 1 := by
    change (M.trans 1 5 * M.trans 0 1)⁻¹ * M.trans 1 5 * (M.trans 0 1)⁻¹⁻¹ = 1
    simp [mul_assoc]
  have t26 : p.trans 2 6 = 1 := by
    change (M.trans 2 6 * M.trans 0 2)⁻¹ * M.trans 2 6 * (M.trans 0 2)⁻¹⁻¹ = 1
    simp [mul_assoc]
  have t37 : p.trans 3 7 = 1 := by
    change (M.trans 3 7 * (M.trans 1 3 * M.trans 0 1))⁻¹ * M.trans 3 7 *
      (M.trans 1 3 * M.trans 0 1)⁻¹⁻¹ = 1
    simp [mul_assoc]
  have t08 : p.trans 0 8 = 1 := by change (M.trans 0 8)⁻¹ * M.trans 0 8 * 1⁻¹ = 1; simp
  have t49 : p.trans 4 9 = 1 := by
    change (M.trans 4 9 * M.trans 0 4)⁻¹ * M.trans 4 9 * (M.trans 0 4)⁻¹⁻¹ = 1
    simp [mul_assoc]
  have t010 : p.trans 0 10 = 1 := by change (M.trans 0 10)⁻¹ * M.trans 0 10 * 1⁻¹ = 1; simp
  have t211 : p.trans 2 11 = 1 := by
    change (M.trans 2 11 * M.trans 0 2)⁻¹ * M.trans 2 11 * (M.trans 0 2)⁻¹⁻¹ = 1
    simp [mul_assoc]
  have t012 : p.trans 0 12 = 1 := by change (M.trans 0 12)⁻¹ * M.trans 0 12 * 1⁻¹ = 1; simp
  have t213 : p.trans 2 13 = 1 := by
    change (M.trans 2 13 * M.trans 0 2)⁻¹ * M.trans 2 13 * (M.trans 0 2)⁻¹⁻¹ = 1
    simp [mul_assoc]
  have t014 : p.trans 0 14 = 1 := by change (M.trans 0 14)⁻¹ * M.trans 0 14 * 1⁻¹ = 1; simp
  have t115 : p.trans 1 15 = 1 := by
    change (M.trans 1 15 * M.trans 0 1)⁻¹ * M.trans 1 15 * (M.trans 0 1)⁻¹⁻¹ = 1
    simp [mul_assoc]
  have t016 : p.trans 0 16 = 1 := by change (M.trans 0 16)⁻¹ * M.trans 0 16 * 1⁻¹ = 1; simp
  have t117 : p.trans 1 17 = 1 := by
    change (M.trans 1 17 * M.trans 0 1)⁻¹ * M.trans 1 17 * (M.trans 0 1)⁻¹⁻¹ = 1
    simp [mul_assoc]
  have t018 : p.trans 0 18 = 1 := by change (M.trans 0 18)⁻¹ * M.trans 0 18 * 1⁻¹ = 1; simp
  have t119 : p.trans 1 19 = 1 := by
    change (M.trans 1 19 * M.trans 0 1)⁻¹ * M.trans 1 19 * (M.trans 0 1)⁻¹⁻¹ = 1
    simp [mul_assoc]
  -- Let `τ := p.trans 0 7` (tag 3). Propagate all 45 non-tree edges via the 48 triangles of `G20`!
  let τ : Equiv.Perm (Fin m) := p.trans 0 7
  have h18 : p.trans 1 8 = 1 := by
    have h := hpflat 0 1 8 (by decide) (by decide) (by decide); simpa [t01, t08] using h
  have h110 : p.trans 1 10 = 1 := by
    have h := hpflat 0 1 10 (by decide) (by decide) (by decide); simpa [t01, t010] using h
  have h112 : p.trans 1 12 = 1 := by
    have h := hpflat 0 1 12 (by decide) (by decide) (by decide); simpa [t01, t012] using h
  have h28 : p.trans 2 8 = 1 := by
    have h := hpflat 0 2 8 (by decide) (by decide) (by decide); simpa [t02, t08] using h
  have h214 : p.trans 2 14 = 1 := by
    have h := hpflat 0 2 14 (by decide) (by decide) (by decide); simpa [t02, t014] using h
  have h216 : p.trans 2 16 = 1 := by
    have h := hpflat 0 2 16 (by decide) (by decide) (by decide); simpa [t02, t016] using h
  have h410 : p.trans 4 10 = 1 := by
    have h := hpflat 0 4 10 (by decide) (by decide) (by decide); simpa [t04, t010] using h
  have h414 : p.trans 4 14 = 1 := by
    have h := hpflat 0 4 14 (by decide) (by decide) (by decide); simpa [t04, t014] using h
  have h418 : p.trans 4 18 = 1 := by
    have h := hpflat 0 4 18 (by decide) (by decide) (by decide); simpa [t04, t018] using h
  have h712 : p.trans 7 12 = τ⁻¹ := by
    have h := grp_eq_of_mul_right (hpflat 0 7 12 (by decide) (by decide) (by decide))
    simpa [t012, τ] using h
  have h716 : p.trans 7 16 = τ⁻¹ := by
    have h := grp_eq_of_mul_right (hpflat 0 7 16 (by decide) (by decide) (by decide))
    simpa [t016, τ] using h
  have h718 : p.trans 7 18 = τ⁻¹ := by
    have h := grp_eq_of_mul_right (hpflat 0 7 18 (by decide) (by decide) (by decide))
    simpa [t018, τ] using h
  have h38 : p.trans 3 8 = 1 := by
    have h := hpflat 1 3 8 (by decide) (by decide) (by decide); simpa [t13, h18] using h
  have h315 : p.trans 3 15 = 1 := by
    have h := hpflat 1 3 15 (by decide) (by decide) (by decide); simpa [t13, t115] using h
  have h317 : p.trans 3 17 = 1 := by
    have h := hpflat 1 3 17 (by decide) (by decide) (by decide); simpa [t13, t117] using h
  have h510 : p.trans 5 10 = 1 := by
    have h := hpflat 1 5 10 (by decide) (by decide) (by decide); simpa [t15, h110] using h
  have h515 : p.trans 5 15 = 1 := by
    have h := hpflat 1 5 15 (by decide) (by decide) (by decide); simpa [t15, t115] using h
  have h519 : p.trans 5 19 = 1 := by
    have h := hpflat 1 5 19 (by decide) (by decide) (by decide); simpa [t15, t119] using h
  have h23 : p.trans 2 3 = 1 := by
    have h := hpflat 2 3 8 (by decide) (by decide) (by decide); simpa [h38, h28] using h
  have h311 : p.trans 3 11 = 1 := by
    have h := hpflat 2 3 11 (by decide) (by decide) (by decide); simpa [h23, t211] using h
  have h313 : p.trans 3 13 = 1 := by
    have h := hpflat 2 3 13 (by decide) (by decide) (by decide); simpa [h23, t213] using h
  have h611 : p.trans 6 11 = 1 := by
    have h := hpflat 2 6 11 (by decide) (by decide) (by decide); simpa [t26, t211] using h
  have h614 : p.trans 6 14 = 1 := by
    have h := hpflat 2 6 14 (by decide) (by decide) (by decide); simpa [t26, h214] using h
  have h711 : p.trans 7 11 = 1 := by
    have h := hpflat 3 7 11 (by decide) (by decide) (by decide); simpa [t37, h311] using h
  have h715 : p.trans 7 15 = 1 := by
    have h := hpflat 3 7 15 (by decide) (by decide) (by decide); simpa [t37, h315] using h
  have h318 : p.trans 3 18 = τ⁻¹ := by
    have h := hpflat 3 7 18 (by decide) (by decide) (by decide); simpa [t37, h718] using h.symm
  have h45 : p.trans 4 5 = 1 := by
    have h := hpflat 4 5 10 (by decide) (by decide) (by decide); simpa [h510, h410] using h
  have h46 : p.trans 4 6 = 1 := by
    have h := hpflat 4 6 14 (by decide) (by decide) (by decide); simpa [h614, h414] using h
  have h57 : p.trans 5 7 = 1 := by
    have h := hpflat 5 7 15 (by decide) (by decide) (by decide); simpa [h715, h515] using h
  have h516 : p.trans 5 16 = τ⁻¹ := by
    have h := hpflat 5 7 16 (by decide) (by decide) (by decide); simpa [h57, h716] using h.symm
  have h67 : p.trans 6 7 = 1 := by
    have h := hpflat 6 7 11 (by decide) (by decide) (by decide); simpa [h711, h611] using h
  have h612 : p.trans 6 12 = τ⁻¹ := by
    have h := hpflat 6 7 12 (by decide) (by decide) (by decide); simpa [h67, h712] using h.symm
  have h16 : p.trans 1 6 = τ := by
    have h := grp_eq_of_mul_left (hpflat 1 6 12 (by decide) (by decide) (by decide))
    simpa [h612, h112] using h
  have h617 : p.trans 6 17 = τ⁻¹ := by
    have h := grp_eq_of_mul_right (hpflat 1 6 17 (by decide) (by decide) (by decide))
    simpa [h16, t117] using h
  have h619 : p.trans 6 19 = τ⁻¹ := by
    have h := grp_eq_of_mul_right (hpflat 1 6 19 (by decide) (by decide) (by decide))
    simpa [h16, t119] using h
  have h25 : p.trans 2 5 = τ := by
    have h := grp_eq_of_mul_left (hpflat 2 5 16 (by decide) (by decide) (by decide))
    simpa [h516, h216] using h
  have h219 : p.trans 2 19 = τ := by
    have h := hpflat 2 5 19 (by decide) (by decide) (by decide); simpa [h25, h519] using h.symm
  have h34 : p.trans 3 4 = τ⁻¹ := by
    have h := hpflat 3 4 18 (by decide) (by decide) (by decide); simpa [h418, h318] using h
  have h59 : p.trans 5 9 = 1 := by
    have h := hpflat 4 5 9 (by decide) (by decide) (by decide); simpa [h45, t49] using h
  have h69 : p.trans 6 9 = 1 := by
    have h := hpflat 4 6 9 (by decide) (by decide) (by decide); simpa [h46, t49] using h
  have h417 : p.trans 4 17 = τ⁻¹ := by
    have h := hpflat 4 6 17 (by decide) (by decide) (by decide); simpa [h46, h617] using h.symm
  have h79 : p.trans 7 9 = 1 := by
    have h := hpflat 5 7 9 (by decide) (by decide) (by decide); simpa [h57, h59] using h
  have h513 : p.trans 5 13 = τ⁻¹ := by
    have h := grp_eq_of_mul_right (hpflat 2 5 13 (by decide) (by decide) (by decide))
    simpa [h25, t213] using h
  have h413 : p.trans 4 13 = τ := by
    have h := grp_eq_of_mul_right (hpflat 3 4 13 (by decide) (by decide) (by decide))
    simpa [h34, h313] using h
  -- Final triangle `(3, 4, 17)` forces `τ⁻¹ * τ⁻¹ = 1`, i.e., `τ⁻¹ = τ` and `τ * τ = 1`!
  have hinv_eq : τ⁻¹ = τ := by
    have h := hpflat 3 4 17 (by decide) (by decide) (by decide)
    rw [h417, h34, h317] at h
    have h2 : τ⁻¹ * τ⁻¹ * τ = 1 * τ := congrArg (· * τ) h
    simpa [mul_assoc] using h2
  have hτ2 : ∀ x : Fin m, τ (τ x) = x := by
    intro x
    have h : τ * τ = 1 := by
      calc τ * τ = τ⁻¹ * τ := by rw [hinv_eq]
        _ = 1 := inv_mul_cancel τ
    exact congrFun (congrArg DFunLike.coe h) x
  -- Rewrite all `τ⁻¹` edges to `τ` and verify EVERY edge in `G20_edgeList` matches `G20_bit`!
  rw [hinv_eq] at h712 h716 h718 h318 h516 h612 h617 h619 h34 h417 h513
  have hedge : ∀ e ∈ G20_edgeList, p.trans e.1 e.2.1 = if G20_bit e.1 e.2.1 then τ else 1 := by
    intro e he
    simp only [G20_edgeList, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t01
    · exact t02
    · exact t04
    · exact rfl
    · exact t13
    · exact t15
    · exact h16
    · exact h23
    · exact h25
    · exact t26
    · exact h34
    · exact t37
    · exact h45
    · exact h46
    · exact h57
    · exact h67
    · exact t08
    · exact h18
    · exact h28
    · exact h38
    · exact t49
    · exact h59
    · exact h69
    · exact h79
    · exact t010
    · exact h110
    · exact h410
    · exact h510
    · exact t211
    · exact h311
    · exact h611
    · exact h711
    · exact t012
    · exact h112
    · exact h712
    · exact h612
    · exact t213
    · exact h313
    · exact h513
    · exact h413
    · exact t014
    · exact h214
    · exact h414
    · exact h614
    · exact t115
    · exact h315
    · exact h515
    · exact h715
    · exact t016
    · exact h216
    · exact h716
    · exact h516
    · exact t117
    · exact h317
    · exact h617
    · exact h417
    · exact t018
    · exact h418
    · exact h718
    · exact h318
    · exact t119
    · exact h519
    · exact h619
    · exact h219
  refine ⟨τ, hτ2, fun u v _ => G20_bit_symm u v, fun u v huv => ?_⟩
  have huv' : G20_edgeList.any (fun e => (e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)) = true := by
    rw [← G20_adjBool_eq_list]; exact huv
  have hex : ∃ e ∈ G20_edgeList, (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) := by
    rcases List.any_eq_true.mp huv' with ⟨e, he, hcond⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨e, he, hcond⟩
  rcases hex with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hedge e he
  · rw [p.symm e.1 e.2.1 huv.symm, hedge e he, G20_bit_symm e.1 e.2.1]
    cases G20_bit e.2.1 e.1
    · rfl
    · exact hinv_eq

/-- Exact edge count of `G20`: `|(graphEdges G20)| = 64`. -/
lemma card_graphEdges_G20 : (graphEdges G20).card = 64 := by
  let L : List (Finset (Fin 20)) := G20_edgeList.map fun e => ({e.1, e.2.1} : Finset (Fin 20))
  have hnodup : L.Nodup := by decide
  have hlen : L.length = 64 := by decide
  have heq : graphEdges G20 = L.toFinset := by
    ext s
    simp only [mem_graphEdges_iff, List.mem_toFinset, L, List.mem_map]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      have huv' : G20_edgeList.any (fun e => (e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)) = true := by
        rw [← G20_adjBool_eq_list]; exact huv
      rcases List.any_eq_true.mp huv' with ⟨e, he, hcond⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨e, he, rfl⟩
      · exact ⟨e, he, Finset.pair_comm e.1 e.2.1⟩
    · rintro ⟨e, he, rfl⟩
      refine ⟨e.1, e.2.1, ?_, rfl⟩
      change G20_adjBool e.1 e.2.1 = true
      rw [G20_adjBool_eq_list]
      exact List.any_eq_true.mpr ⟨e, he, by simp⟩
  rw [heq, List.toFinset_card_of_nodup hnodup, hlen]

/-- Exponent `E_4(r) = 64(r - 2) + 20 - 4(r - 1)` governing the essential 4-cycle jump. -/
noncomputable def G20_E4 (r : ℕ) : ℕ := (r - 2) * (graphEdges G20).card + 20 - 4 * (r - 1)

/-- Exponent `E_3(r) = 64(r - 2) + 20 - 3(r - 1)` governing the triangle defect jump. -/
noncomputable def G20_E3 (r : ℕ) : ℕ := (r - 2) * (graphEdges G20).card + 20 - 3 * (r - 1)

lemma G20_E4_pos {r : ℕ} (hr : 3 ≤ r) : 1 ≤ G20_E4 r := by
  unfold G20_E4
  rw [card_graphEdges_G20]
  omega

lemma G20_E4_add_two_le_E3 {r : ℕ} (hr : 3 ≤ r) : G20_E4 r + 2 ≤ G20_E3 r := by
  unfold G20_E4 G20_E3
  rw [card_graphEdges_G20]
  omega

/-- The finset of unbalanced 4-edge rank-3 subsets of `G20` (essential odd 4-cycles). -/
noncomputable def G20_oddFour : Finset (Finset (Finset (Fin 20))) :=
  (graphEdges G20).powerset.filter fun A =>
    A.card = 4 ∧ edgeRank G20 A = 3 ∧ unbalCount G20 A G20_bit = 1

/-- Explicit witness odd 4-cycle `0 - 1 - 5 - 2 - 0` in `G20`, proving `G20_oddFour.card ≥ 1`! -/
lemma G20_oddFour_pos : 1 ≤ G20_oddFour.card := by
  let A₀ : Finset (Finset (Fin 20)) := {{0, 1}, {0, 2}, {1, 5}, {2, 5}}
  have hsub : A₀ ⊆ graphEdges G20 := by
    intro e he
    simp only [A₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact (mem_graphEdges_iff G20 _).mpr ⟨0, 1, by decide, rfl⟩
    · exact (mem_graphEdges_iff G20 _).mpr ⟨0, 2, by decide, rfl⟩
    · exact (mem_graphEdges_iff G20 _).mpr ⟨1, 5, by decide, rfl⟩
    · exact (mem_graphEdges_iff G20 _).mpr ⟨2, 5, by decide, rfl⟩
  have hcard : A₀.card = 4 := by decide
  have hrk_ge : 3 ≤ edgeRank G20 A₀ := three_le_edgeRank_of_four_le_card G20 A₀ hsub (by omega)
  -- `{0, 1, 2, 5}` lie in one component, and the remaining 16 vertices are isolated, so `edgeRank ≤ 3`!
  have hrk_le : edgeRank G20 A₀ ≤ 3 := by
    have h01 : subReach G20 A₀ 0 1 := Relation.ReflTransGen.single ⟨by decide, by simp [A₀]⟩
    have h02 : subReach G20 A₀ 0 2 := Relation.ReflTransGen.single ⟨by decide, by simp [A₀]⟩
    have h15 : subReach G20 A₀ 1 5 := Relation.ReflTransGen.single ⟨by decide, by simp [A₀]⟩
    have h05 : subReach G20 A₀ 0 5 := h01.trans h15
    -- Show `compCount G20 A₀ ≥ 17` by mapping `{0} ∪ (univ \ {0, 1, 2, 5})` injectively into `Quotient`!
    let S4 : Finset (Fin 20) := {0, 1, 2, 5}
    have hno_out : ∀ x y : Fin 20, subReach G20 A₀ x y → x ∉ S4 → x = y := by
      intro x y hxy hx
      induction hxy with
      | refl => rfl
      | @tail b d _ hbd ih =>
          have hxb : x = b := ih
          subst hxb
          exfalso
          have hm := hbd.2
          simp only [A₀, Finset.mem_insert, Finset.mem_singleton] at hm
          have hxS : x ∈ S4 := by
            rcases hm with h | h | h | h
            · have : x ∈ ({0, 1} : Finset (Fin 20)) := h ▸ Finset.mem_insert_self x {d}
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> decide
            · have : x ∈ ({0, 2} : Finset (Fin 20)) := h ▸ Finset.mem_insert_self x {d}
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> decide
            · have : x ∈ ({1, 5} : Finset (Fin 20)) := h ▸ Finset.mem_insert_self x {d}
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> decide
            · have : x ∈ ({2, 5} : Finset (Fin 20)) := h ▸ Finset.mem_insert_self x {d}
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> decide
          exact hx hxS
    let T17 : Finset (Fin 20) := insert 0 (Finset.univ \ S4)
    have hT17_card : T17.card = 17 := by decide
    have hinj : Function.Injective (fun v : ↥T17 => Quotient.mk (subSetoid G20 A₀) v.1) := by
      intro u v h
      have hreach : subReach G20 A₀ u.1 v.1 := Quotient.exact h
      apply Subtype.ext
      by_cases hu : u.1 ∈ S4
      · have hu0 : u.1 = 0 := by
          have := u.2; simp only [T17, Finset.mem_insert, Finset.mem_sdiff] at this
          rcases this with h0 | ⟨_, hnot⟩
          · exact h0
          · exact (hnot hu).elim
        by_cases hv : v.1 ∈ S4
        · have hv0 : v.1 = 0 := by
            have := v.2; simp only [T17, Finset.mem_insert, Finset.mem_sdiff] at this
            rcases this with h0 | ⟨_, hnot⟩
            · exact h0
            · exact (hnot hv).elim
          exact hu0.trans hv0.symm
        · exact (hno_out v.1 u.1 (subReach_symm G20 A₀ hreach) hv).symm
      · exact hno_out u.1 v.1 hreach hu
    have h17 : 17 ≤ compCount G20 A₀ := by
      unfold compCount
      have := Fintype.card_le_of_injective _ hinj
      rwa [Fintype.card_coe, hT17_card] at this
    unfold edgeRank
    rw [Fintype.card_fin]
    omega
  have hrk : edgeRank G20 A₀ = 3 := le_antisymm hrk_le hrk_ge
  have hunbal_le : unbalCount G20 A₀ G20_bit ≤ 1 := by
    have := unbalCount_le_nullity G20 A₀ hsub G20_bit (fun u v _ => G20_bit_symm u v)
    omega
  have hunbal_ge : 1 ≤ unbalCount G20 A₀ G20_bit := by
    unfold unbalCount
    refine Finset.card_pos.mpr ⟨Quotient.mk (subSetoid G20 A₀) 0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rintro ⟨s, hs⟩
    have h01 : xor (s 0) (s 1) = G20_bit 0 1 := hs 0 1 ⟨by decide, by simp [A₀]⟩ rfl
    have h02 : xor (s 0) (s 2) = G20_bit 0 2 := hs 0 2 ⟨by decide, by simp [A₀]⟩ rfl
    have hq1 : Quotient.mk (subSetoid G20 A₀) 1 = Quotient.mk (subSetoid G20 A₀) 0 :=
      Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G20 A₀ ⟨by decide, by simp [A₀]⟩))
    have hq2 : Quotient.mk (subSetoid G20 A₀) 2 = Quotient.mk (subSetoid G20 A₀) 0 :=
      Quotient.sound (Relation.ReflTransGen.single (subAdj_symm G20 A₀ ⟨by decide, by simp [A₀]⟩))
    have h15 : xor (s 1) (s 5) = G20_bit 1 5 := hs 1 5 ⟨by decide, by simp [A₀]⟩ hq1
    have h25 : xor (s 2) (s 5) = G20_bit 2 5 := hs 2 5 ⟨by decide, by simp [A₀]⟩ hq2
    have hb01 : G20_bit 0 1 = false := by decide
    have hb02 : G20_bit 0 2 = false := by decide
    have hb15 : G20_bit 1 5 = false := by decide
    have hb25 : G20_bit 2 5 = true := by decide
    rw [hb01] at h01; rw [hb02] at h02; rw [hb15] at h15; rw [hb25] at h25
    cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> cases h5 : s 5 <;>
      simp [h0, h1, h2, h5] at h01 h02 h15 h25
  have hunbal : unbalCount G20 A₀ G20_bit = 1 := le_antisymm hunbal_le hunbal_ge
  exact Finset.card_pos.mpr ⟨A₀, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hsub, hcard, hrk, hunbal⟩⟩

/-- Baseline polynomial `B_r(X) = P(H_r, X) - |oddFour| * X^(E_4(r) + 1)` for `H_r = edgeExpansion G20 r`. -/
noncomputable def G20_baselinePoly (r : ℕ) : Polynomial ℝ :=
  (∑ A ∈ (graphEdges G20).powerset,
      Polynomial.C ((-1 : ℝ) ^ A.card) *
        Polynomial.X ^ ((r - 2) * ((graphEdges G20).card - A.card) + compCount G20 A)) -
    Polynomial.C (G20_oddFour.card : ℝ) * Polynomial.X ^ (G20_E4 r + 1)

lemma G20_baselinePoly_eval (r m : ℕ) :
    (G20_baselinePoly r).eval (m : ℝ) =
      edgeExpansionSum G20 r m (canonGraphCover G20 m) -
        (G20_oddFour.card : ℝ) * (m : ℝ) ^ (G20_E4 r + 1) := by
  unfold G20_baselinePoly edgeExpansionSum
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  congr 1
  change Polynomial.evalRingHom (m : ℝ)
    (∑ A ∈ (graphEdges G20).powerset,
      Polynomial.C ((-1 : ℝ) ^ A.card) *
        Polynomial.X ^ ((r - 2) * ((graphEdges G20).card - A.card) + compCount G20 A)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  change (Polynomial.C ((-1 : ℝ) ^ A.card) *
    Polynomial.X ^ ((r - 2) * ((graphEdges G20).card - A.card) + compCount G20 A)).eval (m : ℝ) = _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    N_graph_canonical G20 m A (Finset.mem_powerset.mp hA), Nat.cast_pow, mul_assoc, ← pow_add]

/-- Nonflat exclusion: for all `r ≥ 3` and all `m ≥ 2^64 + 1`, EVERY nonflat cover of `G20`
gives strictly more proper colorings on `edgeExpansion G20 r` than the canonical cover! -/
lemma G20_nonflat_gt_canon {r m : ℕ} (hr : 3 ≤ r) (hm : 2 ^ (graphEdges G20).card + 1 ≤ m)
    (M : GraphCover G20 m) (hnf : ¬ IsFlatGraphCover G20 M) :
    edgeExpansionSum G20 r m (canonGraphCover G20 m) < edgeExpansionSum G20 r m M := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := Nat.le_trans (Nat.le_add_left 1 _) hm
    exact_mod_cast this
  have hdiff : edgeExpansionSum G20 r m M - edgeExpansionSum G20 r m (canonGraphCover G20 m) =
      ∑ A ∈ (graphEdges G20).powerset,
        (-1 : ℝ) ^ A.card * (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - A.card)) *
          ((N_graph G20 M A : ℝ) - (N_graph G20 (canonGraphCover G20 m) A : ℝ)) := by
    unfold edgeExpansionSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  let term : Finset (Finset (Fin 20)) → ℝ := fun A =>
    (-1 : ℝ) ^ A.card * (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - A.card)) *
      ((N_graph G20 M A : ℝ) - (N_graph G20 (canonGraphCover G20 m) A : ℝ))
  -- Split `(graphEdges G20).powerset` into `|A| ≤ 3` and `|A| ≥ 4`.
  let P3 := (graphEdges G20).powerset.filter (fun A => A.card ≤ 3)
  let P4 := (graphEdges G20).powerset.filter (fun A => ¬ A.card ≤ 3)
  have hsplit : ∑ A ∈ (graphEdges G20).powerset, term A =
      (∑ A ∈ P3, term A) + (∑ A ∈ P4, term A) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Every `A ∈ P3` has `term A ≥ 0`: `|A| ≤ 2` gives `0`, `|A| = 3` has `(-1)^3 = -1` and `N_M ≤ N_canon`.
  have hP3_nonneg : ∀ A ∈ P3, 0 ≤ term A := by
    intro A hA
    have hsub : A ⊆ graphEdges G20 := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hle3 : A.card ≤ 3 := (Finset.mem_filter.mp hA).2
    by_cases hle2 : A.card ≤ 2
    · have hfor := forest_of_card_le_two G20 A hsub hle2
      have h1 := N_graph_of_forest G20 M A hsub hfor
      have h2 := N_graph_canonical G20 m A hsub
      dsimp only [term]
      rw [h1, h2, sub_self, mul_zero]
    · have h3 : A.card = 3 := by omega
      have hleN : (N_graph G20 M A : ℝ) ≤ (N_graph G20 (canonGraphCover G20 m) A : ℝ) := by
        rw [N_graph_canonical G20 m A hsub]
        exact_mod_cast N_graph_le_pow_compCount G20 M A
      have hpow_neg : (-1 : ℝ) ^ A.card = -1 := by rw [h3]; norm_num
      have hmp : 0 ≤ (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - A.card)) := by positivity
      dsimp only [term]
      rw [hpow_neg]
      nlinarith
  -- Extract a witness nonflat triangle `T₀ ∈ P3` with `term T₀ ≥ m ^ (G20_E3 r)`.
  unfold IsFlatGraphCover at hnf
  push Not at hnf
  rcases hnf with ⟨a, b, c, hab, hbc, hac, hne_tri⟩
  let T₀ : Finset (Finset (Fin 20)) := {{a, b}, {b, c}, {a, c}}
  have hT₀_sub : T₀ ⊆ graphEdges G20 := by
    intro e he
    simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact (mem_graphEdges_iff G20 _).mpr ⟨a, b, hab, rfl⟩
    · exact (mem_graphEdges_iff G20 _).mpr ⟨b, c, hbc, rfl⟩
    · exact (mem_graphEdges_iff G20 _).mpr ⟨a, c, hac, rfl⟩
  have hT₀_card : T₀.card = 3 := by
    have h1 : ({a, b} : Finset (Fin 20)) ≠ {b, c} := by
      intro h; have : a ∈ ({b, c} : Finset (Fin 20)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact hab.ne h'
      · exact hac.ne h'
    have h2 : ({a, b} : Finset (Fin 20)) ≠ {a, c} := by
      intro h; have : b ∈ ({a, c} : Finset (Fin 20)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact hab.ne h'.symm
      · exact hbc.ne h'
    have h3 : ({b, c} : Finset (Fin 20)) ≠ {a, c} := by
      intro h; have : b ∈ ({a, c} : Finset (Fin 20)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact hab.ne h'.symm
      · exact hbc.ne h'
    simp [T₀, h1, h2, h3]
  have hT₀_mem : T₀ ∈ P3 :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT₀_sub, by omega⟩
  have hT₀_term : (m : ℝ) ^ (G20_E3 r) ≤ term T₀ := by
    have hhol_ne : M.trans c a * M.trans b c * M.trans a b ≠ 1 := by
      intro heq
      apply hne_tri
      have h1 : M.trans a c * (M.trans c a * M.trans b c * M.trans a b) = M.trans a c * 1 :=
        congrArg (M.trans a c * ·) heq
      have hca : M.trans c a = (M.trans a c)⁻¹ := M.symm a c hac
      rw [hca] at h1
      simpa [mul_assoc] using h1
    have hfix_lt : fixedCount (M.trans c a * M.trans b c * M.trans a b) < m := by
      have hex : ∃ x : Fin m, (M.trans c a * M.trans b c * M.trans a b) x ≠ x := by
        by_contra hall
        push Not at hall
        exact hhol_ne (Equiv.ext hall)
      rcases hex with ⟨x, hx⟩
      have hsub_s : Finset.univ.filter (fun y : Fin m =>
          (M.trans c a * M.trans b c * M.trans a b) y = y) ⊂ Finset.univ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hmem : x ∈ Finset.univ.filter (fun y : Fin m =>
            (M.trans c a * M.trans b c * M.trans a b) y = y) := heq.symm ▸ Finset.mem_univ x
        exact hx (Finset.mem_filter.mp hmem).2
      simpa only [fixedCount, Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hsub_s
    have hNM := N_graph_triangle G20 M hab hbc hac
    have hNC := N_graph_triangle G20 (canonGraphCover G20 m) hab hbc hac
    have hfix1 : fixedCount ((canonGraphCover G20 m).trans c a *
        (canonGraphCover G20 m).trans b c * (canonGraphCover G20 m).trans a b) = m := by
      change fixedCount (1 * 1 * 1 : Equiv.Perm (Fin m)) = m
      simp [fixedCount_one]
    rw [hfix1] at hNC
    have hdiffN : (m : ℝ) ^ 17 ≤
        (N_graph G20 (canonGraphCover G20 m) T₀ : ℝ) - (N_graph G20 M T₀ : ℝ) := by
      rw [hNC, hNM, Fintype.card_fin]
      have h1 : (1 : ℝ) ≤ (m : ℝ) - (fixedCount (M.trans c a * M.trans b c * M.trans a b) : ℝ) := by
        have : fixedCount (M.trans c a * M.trans b c * M.trans a b) + 1 ≤ m := hfix_lt
        have hcast : (fixedCount (M.trans c a * M.trans b c * M.trans a b) : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast this
        linarith
      have h20 : (20 - 3 : ℕ) = 17 := by decide
      rw [h20]
      push_cast
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) 17]
    have hexp : (r - 2) * ((graphEdges G20).card - 3) + 17 = G20_E3 r := by
      unfold G20_E3
      rw [card_graphEdges_G20]
      omega
    dsimp only [term]
    rw [hT₀_card]
    have hpow_neg : (-1 : ℝ) ^ (3 : ℕ) = -1 := by norm_num
    rw [hpow_neg]
    calc (m : ℝ) ^ (G20_E3 r)
        = (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - 3)) * (m : ℝ) ^ 17 := by
            rw [← pow_add, hexp]
      _ ≤ (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - 3)) *
            ((N_graph G20 (canonGraphCover G20 m) T₀ : ℝ) - (N_graph G20 M T₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiffN (by positivity)
      _ = -1 * (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - 3)) *
            ((N_graph G20 M T₀ : ℝ) - (N_graph G20 (canonGraphCover G20 m) T₀ : ℝ)) := by ring
  have hsumP3 : (m : ℝ) ^ (G20_E3 r) ≤ ∑ A ∈ P3, term A :=
    hT₀_term.trans (Finset.single_le_sum hP3_nonneg hT₀_mem)
  -- Bound every `A ∈ P4`: `|term A| ≤ m ^ (G20_E4 r + 1)`.
  have hP4_bound : ∀ A ∈ P4, -(m : ℝ) ^ (G20_E4 r + 1) ≤ term A := by
    intro A hA
    have hsub : A ⊆ graphEdges G20 := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have h4 : 4 ≤ A.card := by have := (Finset.mem_filter.mp hA).2; omega
    have hrk3 : 3 ≤ edgeRank G20 A := three_le_edgeRank_of_four_le_card G20 A hsub h4
    have hcomp17 : compCount G20 A ≤ 17 := by
      have := compCount_le_card_V G20 A
      unfold edgeRank at hrk3
      rw [Fintype.card_fin] at this hrk3
      omega
    have hexp_le : (r - 2) * ((graphEdges G20).card - A.card) + compCount G20 A ≤ G20_E4 r + 1 := by
      unfold G20_E4
      have hleE : A.card ≤ (graphEdges G20).card := Finset.card_le_card hsub
      have hcard64 := card_graphEdges_G20
      have hmul : (r - 2) * ((graphEdges G20).card - A.card) ≤ (r - 2) * ((graphEdges G20).card - 4) :=
        Nat.mul_le_mul_left (r - 2) (by omega)
      rw [hcard64] at hmul ⊢
      omega
    have hNle : (N_graph G20 M A : ℝ) ≤ (m : ℝ) ^ compCount G20 A := by
      exact_mod_cast N_graph_le_pow_compCount G20 M A
    have hNC : (N_graph G20 (canonGraphCover G20 m) A : ℝ) = (m : ℝ) ^ compCount G20 A := by
      rw [N_graph_canonical G20 m A hsub]; push_cast; rfl
    have habs : |term A| ≤ (m : ℝ) ^ (G20_E4 r + 1) := by
      dsimp only [term]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ _)]
      have hsub_abs : |(N_graph G20 M A : ℝ) - (N_graph G20 (canonGraphCover G20 m) A : ℝ)| ≤
          (m : ℝ) ^ compCount G20 A := by
        rw [hNC, abs_of_nonpos (by linarith)]
        linarith [show (0 : ℝ) ≤ (N_graph G20 M A : ℝ) by positivity]
      calc (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - A.card)) *
            |(N_graph G20 M A : ℝ) - (N_graph G20 (canonGraphCover G20 m) A : ℝ)|
          ≤ (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - A.card)) * (m : ℝ) ^ compCount G20 A :=
              mul_le_mul_of_nonneg_left hsub_abs (by positivity)
        _ = (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - A.card) + compCount G20 A) := by
              rw [← pow_add]
        _ ≤ (m : ℝ) ^ (G20_E4 r + 1) := pow_le_pow_right₀ hm1 hexp_le
    linarith [(abs_le.mp habs).1]
  have hsumP4 : -((2 ^ (graphEdges G20).card : ℕ) : ℝ) * (m : ℝ) ^ (G20_E4 r + 1) ≤
      ∑ A ∈ P4, term A := by
    have h1 : ∑ _A ∈ P4, (-(m : ℝ) ^ (G20_E4 r + 1)) ≤ ∑ A ∈ P4, term A :=
      Finset.sum_le_sum hP4_bound
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_le : (P4.card : ℝ) ≤ ((2 ^ (graphEdges G20).card : ℕ) : ℝ) := by
      have : P4.card ≤ (graphEdges G20).powerset.card := Finset.card_filter_le _ _
      rw [Finset.card_powerset] at this
      exact_mod_cast this
    have hpow_nn : (0 : ℝ) ≤ (m : ℝ) ^ (G20_E4 r + 1) := by positivity
    nlinarith
  have hE3_ge : (m : ℝ) ^ (G20_E4 r + 2) ≤ (m : ℝ) ^ (G20_E3 r) :=
    pow_le_pow_right₀ hm1 (G20_E4_add_two_le_E3 hr)
  have hm_gt : ((2 ^ (graphEdges G20).card : ℕ) : ℝ) < (m : ℝ) := by
    have : 2 ^ (graphEdges G20).card < m := by omega
    exact_mod_cast this
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (G20_E4 r + 1) := by positivity
  have hgap : (0 : ℝ) < (m : ℝ) ^ (G20_E4 r + 2) -
      ((2 ^ (graphEdges G20).card : ℕ) : ℝ) * (m : ℝ) ^ (G20_E4 r + 1) := by
    rw [show G20_E4 r + 2 = (G20_E4 r + 1) + 1 by omega, pow_succ]
    nlinarith
  linarith [hdiff, hsplit, hsumP3, hsumP4, hE3_ge, hgap]

/-- Exact asymptotic expansion for ANY flat `C_2`-involution cover `p` of `G20` at uniformity `r ≥ 3`. -/
lemma G20_involution_asymptotic {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m)
    (p : GraphCover G20 m) (hpflat : IsFlatGraphCover G20 p)
    (τ : Equiv.Perm (Fin m)) (hinv : IsInvolutionCover G20 p G20_bit τ) :
    |(edgeExpansionSum G20 r m p - (G20_baselinePoly r).eval (m : ℝ)) -
        (G20_oddFour.card : ℝ) * (fixedCount τ : ℝ) * (m : ℝ) ^ (G20_E4 r)| ≤
      ((2 ^ (graphEdges G20).card : ℕ) : ℝ) * (m : ℝ) ^ (G20_E4 r - 1) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [G20_baselinePoly_eval]
  let term : Finset (Finset (Fin 20)) → ℝ := fun A =>
    (-1 : ℝ) ^ A.card * (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - A.card)) *
      ((N_graph G20 p A : ℝ) - (N_graph G20 (canonGraphCover G20 m) A : ℝ))
  have hdiff : edgeExpansionSum G20 r m p - edgeExpansionSum G20 r m (canonGraphCover G20 m) =
      ∑ A ∈ (graphEdges G20).powerset, term A := by
    unfold edgeExpansionSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  -- Evaluate `term A` on `G20_oddFour`: exact value `(fixedCount τ - m) * m^(E4 r)`!
  have hodd4_term : ∀ A ∈ G20_oddFour,
      term A = (fixedCount τ : ℝ) * (m : ℝ) ^ (G20_E4 r) - (m : ℝ) ^ (G20_E4 r + 1) := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hApow, h4, hrk3, hunb1⟩
    have hsub : A ⊆ graphEdges G20 := Finset.mem_powerset.mp hApow
    have hcomp17 : compCount G20 A = 17 := by
      have := compCount_le_card_V G20 A
      unfold edgeRank at hrk3; rw [Fintype.card_fin] at this hrk3; omega
    have hNp := N_graph_involution G20 p G20_bit τ hinv A hsub
    rw [hunb1, hcomp17, pow_one] at hNp
    have hNc := N_graph_canonical G20 m A hsub
    rw [hcomp17] at hNc
    have hexp : (r - 2) * ((graphEdges G20).card - 4) + 16 = G20_E4 r := by
      unfold G20_E4; rw [card_graphEdges_G20]; omega
    dsimp only [term]
    rw [h4, hNp, hNc]
    have hpow4 : (-1 : ℝ) ^ (4 : ℕ) = 1 := by norm_num
    rw [hpow4, one_mul]
    push_cast
    calc (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - 4)) *
          ((fixedCount τ : ℝ) * (m : ℝ) ^ (17 - 1) - (m : ℝ) ^ 17)
        = (fixedCount τ : ℝ) * ((m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - 4)) * (m : ℝ) ^ 16) -
            ((m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - 4)) * (m : ℝ) ^ 16) * (m : ℝ) := by
          have : (17 - 1 : ℕ) = 16 := rfl
          rw [this, show (17 : ℕ) = 16 + 1 by rfl, pow_succ]; ring
      _ = (fixedCount τ : ℝ) * (m : ℝ) ^ (G20_E4 r) - (m : ℝ) ^ (G20_E4 r + 1) := by
          rw [← pow_add, hexp, pow_succ]
  -- Split `(graphEdges G20).powerset` into `G20_oddFour` and `Rest := powerset \ G20_oddFour`!
  let Rest := (graphEdges G20).powerset \ G20_oddFour
  have hsub_odd4 : G20_oddFour ⊆ (graphEdges G20).powerset := Finset.filter_subset _ _
  have hsplit : ∑ A ∈ (graphEdges G20).powerset, term A =
      (∑ A ∈ G20_oddFour, term A) + (∑ A ∈ Rest, term A) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_odd4]
  have hodd4_sum : ∑ A ∈ G20_oddFour, term A =
      (G20_oddFour.card : ℝ) * (fixedCount τ : ℝ) * (m : ℝ) ^ (G20_E4 r) -
        (G20_oddFour.card : ℝ) * (m : ℝ) ^ (G20_E4 r + 1) := by
    rw [Finset.sum_congr rfl hodd4_term, Finset.sum_const, nsmul_eq_mul]
    ring
  -- Show EVERY `A ∈ Rest` has `|term A| ≤ m ^ (G20_E4 r - 1)`!
  have hRest_bound : ∀ A ∈ Rest, |term A| ≤ (m : ℝ) ^ (G20_E4 r - 1) := by
    intro A hA
    rcases Finset.mem_sdiff.mp hA with ⟨hApow, hnotOdd⟩
    have hsub : A ⊆ graphEdges G20 := Finset.mem_powerset.mp hApow
    have hNc := N_graph_canonical G20 m A hsub
    -- Case split by `A.card`: `≤ 2`, `= 3`, `= 4`, `= 5 ∧ rk = 3`, or everything else!
    by_cases hle2 : A.card ≤ 2
    · have hfor := forest_of_card_le_two G20 A hsub hle2
      have hNp := N_graph_of_forest G20 p A hsub hfor
      have hz : term A = 0 := by dsimp only [term]; rw [hNp, hNc, sub_self, mul_zero]
      rw [hz, abs_zero]; positivity
    · by_cases h3 : A.card = 3
      · by_cases hrk3 : edgeRank G20 A = 3
        · have hNp := N_graph_of_forest G20 p A hsub (by omega)
          have hz : term A = 0 := by dsimp only [term]; rw [hNp, hNc, sub_self, mul_zero]
          rw [hz, abs_zero]; positivity
        · have hlt3 : edgeRank G20 A < 3 := by
            have := edgeRank_le_card G20 A hsub; omega
          rcases is_triangle_of_card3_rank_lt3 G20 A hsub h3 hlt3 with
            ⟨a, b, c, hab, hbc, hac, rfl⟩
          have hNp := N_graph_triangle G20 p hab hbc hac
          have hhol1 : p.trans c a * p.trans b c * p.trans a b = 1 := by
            have hf := hpflat a b c hab hbc hac
            rw [mul_assoc, hf, p.symm a c hac]
            exact inv_mul_cancel (p.trans a c)
          rw [hhol1, fixedCount_one] at hNp
          have hNc' := N_graph_triangle G20 (canonGraphCover G20 m) hab hbc hac
          have hfix1 : fixedCount ((canonGraphCover G20 m).trans c a *
              (canonGraphCover G20 m).trans b c * (canonGraphCover G20 m).trans a b) = m := by
            change fixedCount (1 * 1 * 1 : Equiv.Perm (Fin m)) = m; simp [fixedCount_one]
          rw [hfix1] at hNc'
          have hz : term {{a, b}, {b, c}, {a, c}} = 0 := by
            dsimp only [term]; rw [hNp, hNc', sub_self, mul_zero]
          rw [hz, abs_zero]; positivity
      · by_cases h4 : A.card = 4
        · have hrk_ge := three_le_edgeRank_of_four_le_card G20 A hsub (by omega)
          have hrk_le := edgeRank_le_card G20 A hsub
          by_cases hrk4 : edgeRank G20 A = 4
          · have hNp := N_graph_of_forest G20 p A hsub (by omega)
            have hz : term A = 0 := by dsimp only [term]; rw [hNp, hNc, sub_self, mul_zero]
            rw [hz, abs_zero]; positivity
          · have hrk3 : edgeRank G20 A = 3 := by omega
            have hunb_le : unbalCount G20 A G20_bit ≤ 1 := by
              have := unbalCount_le_nullity G20 A hsub G20_bit (fun u v _ => G20_bit_symm u v)
              omega
            have hunb0 : unbalCount G20 A G20_bit = 0 := by
              by_contra hne
              have hunb1 : unbalCount G20 A G20_bit = 1 := by omega
              exact hnotOdd (Finset.mem_filter.mpr ⟨hApow, h4, hrk3, hunb1⟩)
            have hNp := N_graph_involution G20 p G20_bit τ hinv A hsub
            rw [hunb0, pow_zero, one_mul, Nat.sub_zero] at hNp
            have hz : term A = 0 := by dsimp only [term]; rw [hNp, hNc, sub_self, mul_zero]
            rw [hz, abs_zero]; positivity
        · -- `5 ≤ A.card`: if `A.card = 5 ∧ edgeRank = 3` it is a flat diamond (`term = 0`);
          -- otherwise exponent `≤ G20_E4 r - 1`!
          have h5 : 5 ≤ A.card := by omega
          by_cases hdia : A.card = 5 ∧ edgeRank G20 A = 3
          · have hNp := N_graph_diamond_flat G20 p hpflat A hsub hdia.1 hdia.2
            have hz : term A = 0 := by dsimp only [term]; rw [hNp, hNc, sub_self, mul_zero]
            rw [hz, abs_zero]; positivity
          · have hrk3 := three_le_edgeRank_of_four_le_card G20 A hsub (by omega)
            have hexp_le : (r - 2) * ((graphEdges G20).card - A.card) + compCount G20 A ≤
                G20_E4 r - 1 := by
              unfold G20_E4
              have hcard64 := card_graphEdges_G20
              have hcomp_le := compCount_le_card_V G20 A
              have hA_le : A.card ≤ (graphEdges G20).card := Finset.card_le_card hsub
              unfold edgeRank at hrk3 hdia
              rw [Fintype.card_fin] at hcomp_le hrk3 hdia
              by_cases hrk4 : 4 ≤ 20 - compCount G20 A
              · -- `5 ≤ A.card` and `compCount ≤ 16`
                have hmul : (r - 2) * ((graphEdges G20).card - A.card) ≤
                    (r - 2) * ((graphEdges G20).card - 5) :=
                  Nat.mul_le_mul_left (r - 2) (by omega)
                rw [hcard64] at hmul ⊢
                have hsub5 : (r - 2) * 59 = (r - 2) * 60 - (r - 2) := by
                  have : (r - 2) * 59 + (r - 2) = (r - 2) * 60 := by ring
                  omega
                omega
              · -- `edgeRank = 3`, so `A.card ≥ 6`!
                have h6 : 6 ≤ A.card := by omega
                have hmul : (r - 2) * ((graphEdges G20).card - A.card) ≤
                    (r - 2) * ((graphEdges G20).card - 6) :=
                  Nat.mul_le_mul_left (r - 2) (by omega)
                rw [hcard64] at hmul ⊢
                have hsub6 : (r - 2) * 58 + 2 * (r - 2) = (r - 2) * 60 := by ring
                omega
            have hNle : (N_graph G20 p A : ℝ) ≤ (m : ℝ) ^ compCount G20 A := by
              exact_mod_cast N_graph_le_pow_compCount G20 p A
            dsimp only [term]
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ _)]
            have hsub_abs : |(N_graph G20 p A : ℝ) - (N_graph G20 (canonGraphCover G20 m) A : ℝ)| ≤
                (m : ℝ) ^ compCount G20 A := by
              rw [hNc, Nat.cast_pow, abs_of_nonpos (by linarith)]
              linarith [show (0 : ℝ) ≤ (N_graph G20 p A : ℝ) by positivity]
            calc (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - A.card)) *
                  |(N_graph G20 p A : ℝ) - (N_graph G20 (canonGraphCover G20 m) A : ℝ)|
                ≤ (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - A.card)) * (m : ℝ) ^ compCount G20 A :=
                    mul_le_mul_of_nonneg_left hsub_abs (by positivity)
              _ = (m : ℝ) ^ ((r - 2) * ((graphEdges G20).card - A.card) + compCount G20 A) := by
                    rw [← pow_add]
              _ ≤ (m : ℝ) ^ (G20_E4 r - 1) := pow_le_pow_right₀ hm1 hexp_le
  -- Combine `hdiff`, `hsplit`, `hodd4_sum`, and `hRest_bound`!
  have hgoal_eq : (edgeExpansionSum G20 r m p -
      (edgeExpansionSum G20 r m (canonGraphCover G20 m) -
        (G20_oddFour.card : ℝ) * (m : ℝ) ^ (G20_E4 r + 1))) -
      (G20_oddFour.card : ℝ) * (fixedCount τ : ℝ) * (m : ℝ) ^ (G20_E4 r) =
      ∑ A ∈ Rest, term A := by
    linarith [hdiff, hsplit, hodd4_sum]
  rw [hgoal_eq]
  calc |∑ A ∈ Rest, term A|
      ≤ ∑ A ∈ Rest, |term A| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ Rest, (m : ℝ) ^ (G20_E4 r - 1) := Finset.sum_le_sum hRest_bound
    _ = (Rest.card : ℝ) * (m : ℝ) ^ (G20_E4 r - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ (graphEdges G20).card : ℕ) : ℝ) * (m : ℝ) ^ (G20_E4 r - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle : Rest.card ≤ (graphEdges G20).powerset.card :=
          Finset.card_le_card Finset.sdiff_subset
        rw [Finset.card_powerset] at hle
        exact_mod_cast hle

/-- Exact asymptotic expansion for EVERY flat cover `M` of `G20` at uniformity `r ≥ 3`:
relative to `G20_baselinePoly r`, `edgeExpansionSum G20 r m M` equals
`|oddFour| * (fixedCount τ) * m^(E_4(r))` up to error at most `2^64 * m^(E_4(r) - 1)`. -/
lemma G20_flat_asymptotic {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m)
    (M : GraphCover G20 m) (hflat : IsFlatGraphCover G20 M) :
    ∃ τ : Equiv.Perm (Fin m), (∀ x, τ (τ x) = x) ∧
      |(edgeExpansionSum G20 r m M - (G20_baselinePoly r).eval (m : ℝ)) -
          (G20_oddFour.card : ℝ) * (fixedCount τ : ℝ) * (m : ℝ) ^ (G20_E4 r)| ≤
        ((2 ^ (graphEdges G20).card : ℕ) : ℝ) * (m : ℝ) ^ (G20_E4 r - 1) := by
  obtain ⟨τ, hinv⟩ := G20_flat_normalize_involution M hflat
  refine ⟨τ, hinv.1, ?_⟩
  have hgauge_sum : edgeExpansionSum G20 r m M = edgeExpansionSum G20 r m (G20_normalize M) := by
    unfold edgeExpansionSum G20_normalize
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [N_graph_gauge]
  rw [hgauge_sum]
  exact G20_involution_asymptotic hr hm (G20_normalize M)
    (IsFlatGraphCover_gauge G20 M _ hflat) τ hinv

/-- Pure polynomial parity-obstruction lemma: no real polynomial `Q` can stay within
`C * m^(d - 1)` of `0` on all large even `m` while being at least `K * m^d - C * m^(d - 1)`
on all large odd `m` (with `d ≥ 1`, `K > 0`, `C ≥ 0`). -/
private lemma no_poly_parity_jump (Q : Polynomial ℝ) (d M₀ : ℕ) (hd : 1 ≤ d)
    (K C : ℝ) (hK : 0 < K) (hC : 0 ≤ C)
    (hEven : ∀ m ≥ M₀, Even m → |Q.eval (m : ℝ)| ≤ C * (m : ℝ) ^ (d - 1))
    (hOdd : ∀ m ≥ M₀, Odd m → K * (m : ℝ) ^ d - C * (m : ℝ) ^ (d - 1) ≤ Q.eval (m : ℝ)) :
    False := by
  by_cases hdeg : Q.natDegree ≤ d - 1
  · -- Degree `≤ d - 1`: `|Q(m)| ≤ S * m^(d - 1)` contradicts the odd lower bound!
    let S : ℝ := ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨n, hn⟩ := exists_nat_gt ((S + C) / K)
    let m : ℕ := 2 * (M₀ + n + 1) + 1
    have hm_ge : M₀ ≤ m := by omega
    have hm_odd : Odd m := ⟨M₀ + n + 1, rfl⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hlow := hOdd m hm_ge hm_odd
    have hup : |Q.eval (m : ℝ)| ≤ S * (m : ℝ) ^ (d - 1) := by
      rw [Polynomial.eval_eq_sum_range]
      calc |∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (m : ℝ) ^ i|
          ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i * (m : ℝ) ^ i| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * (m : ℝ) ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ i)]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact pow_le_pow_right₀ hm1 (by have := Finset.mem_range.mp hi; omega)
        _ = S * (m : ℝ) ^ (d - 1) := by rw [Finset.sum_mul]
    have hQle : Q.eval (m : ℝ) ≤ S * (m : ℝ) ^ (d - 1) := (abs_le.mp hup).2
    have hm_gt : (S + C) / K < (m : ℝ) := by
      have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n ≤ m by omega)
      linarith
    have hKm : S + C < K * (m : ℝ) := by
      have := (div_lt_iff₀ hK).mp hm_gt
      linarith
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d - 1) := by positivity
    have hpow_d : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hpow_d] at hlow
    nlinarith
  · -- Degree `≥ d ≥ 1`: leading term dominates `C * m^(d - 1)` on large even `m`!
    have hd_le : d ≤ Q.natDegree := by omega
    have hQne : Q ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd_le; omega
    have hlead_pos : 0 < |Q.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQne)
    let R : ℝ := ∑ i ∈ Finset.range Q.natDegree, |Q.coeff i|
    have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨n, hn⟩ := exists_nat_gt ((R + C) / |Q.leadingCoeff|)
    let m : ℕ := 2 * (M₀ + n + 1)
    have hm_ge : M₀ ≤ m := by omega
    have hm_even : Even m := ⟨M₀ + n + 1, by omega⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hup := hEven m hm_ge hm_even
    have hsplitQ : Q.eval (m : ℝ) = Q.leadingCoeff * (m : ℝ) ^ Q.natDegree +
        ∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (m : ℝ) ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have htail : |∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (m : ℝ) ^ i| ≤
        R * (m : ℝ) ^ (Q.natDegree - 1) := by
      calc |∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (m : ℝ) ^ i|
          ≤ ∑ i ∈ Finset.range Q.natDegree, |Q.coeff i * (m : ℝ) ^ i| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range Q.natDegree, |Q.coeff i| * (m : ℝ) ^ (Q.natDegree - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ i)]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact pow_le_pow_right₀ hm1 (by have := Finset.mem_range.mp hi; omega)
        _ = R * (m : ℝ) ^ (Q.natDegree - 1) := by rw [Finset.sum_mul]
    have hlowQ : |Q.leadingCoeff| * (m : ℝ) ^ Q.natDegree - R * (m : ℝ) ^ (Q.natDegree - 1) ≤
        |Q.eval (m : ℝ)| := by
      have htri := abs_sub_abs_le_abs_add (Q.leadingCoeff * (m : ℝ) ^ Q.natDegree)
        (∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (m : ℝ) ^ i)
      rw [← hsplitQ, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ Q.natDegree)] at htri
      linarith
    have hm_gt : (R + C) / |Q.leadingCoeff| < (m : ℝ) := by
      have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n ≤ m by omega)
      linarith
    have hleadm : R + C < |Q.leadingCoeff| * (m : ℝ) := by
      have := (div_lt_iff₀ hlead_pos).mp hm_gt
      linarith
    have hpow_mono : (m : ℝ) ^ (d - 1) ≤ (m : ℝ) ^ (Q.natDegree - 1) :=
      pow_le_pow_right₀ hm1 (by omega)
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (Q.natDegree - 1) := by positivity
    have hpow_deg : (m : ℝ) ^ Q.natDegree = (m : ℝ) ^ (Q.natDegree - 1) * (m : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow_deg] at hlowQ
    nlinarith

/-- **Crown Jewel — Hypergraph Kaul–Mudrock Q7 Disproof for EVERY Uniformity `r ≥ 3`**:
For every `r ≥ 3`, the `r`-uniform hypergraph `edgeExpansion G20 r` (on `20 + 64(r - 2)` vertices
and `64` hyperedges) has a DP color function `m ↦ P_DP(H_r, m)` that is **NOT eventually
polynomial** (no polynomial `P ∈ ℝ[X]` agrees with `P_DP(H_r, m)` for all sufficiently large `m`). -/
theorem hypergraph_not_eventually_polynomial (r : ℕ) (hr : 3 ≤ r) :
    ¬ ∃ (P : Polynomial ℝ) (N : ℕ), ∀ m ≥ N,
        (hDpMin (edgeExpansion G20 r (by omega)) m : ℝ) = P.eval (m : ℝ) := by
  rintro ⟨P, N, hP⟩
  let hr2 : 2 ≤ r := by omega
  let C : ℝ := ((2 ^ (graphEdges G20).card : ℕ) : ℝ)
  let K : ℝ := (G20_oddFour.card : ℝ)
  have hK : 0 < K := by
    have h1 : (1 : ℝ) ≤ (G20_oddFour.card : ℝ) := by exact_mod_cast G20_oddFour_pos
    change 0 < (G20_oddFour.card : ℝ)
    linarith
  have hC : 0 ≤ C := by positivity
  let M₀ : ℕ := max N (2 ^ (graphEdges G20).card + 1)
  have hEven : ∀ m ≥ M₀, Even m →
      |(P - G20_baselinePoly r).eval (m : ℝ)| ≤ C * (m : ℝ) ^ (G20_E4 r - 1) := by
    intro m hm hmeven
    have hmN : N ≤ m := le_trans (le_max_left _ _) hm
    have hmBig : 2 ^ (graphEdges G20).card + 1 ≤ m := le_trans (le_max_right _ _) hm
    have hm1 : 1 ≤ m := Nat.le_trans (Nat.le_add_left 1 _) hmBig
    rw [Polynomial.eval_sub, ← hP m hmN]
    obtain ⟨⟨Mmin, hMmin⟩, hle_all⟩ := hDpMin_edgeExpansion_eq G20 r m hr2
    -- `Mmin` MUST be flat (otherwise `edgeExpansionSum Mmin > canon ≥ hDpMin`)!
    have hMmin_flat : IsFlatGraphCover G20 Mmin := by
      by_contra hnf
      have hgt := G20_nonflat_gt_canon hr hmBig Mmin hnf
      have hle_c := hle_all (canonGraphCover G20 m)
      linarith
    -- Lower bound from flatness of `Mmin`: `hDpMin ≥ baseline - C * m^(E4 - 1)`.
    obtain ⟨τ, _, hflat_min⟩ := G20_flat_asymptotic hr hm1 Mmin hMmin_flat
    have hlow : -(C * (m : ℝ) ^ (G20_E4 r - 1)) ≤
        (hDpMin (edgeExpansion G20 r hr2) m : ℝ) - (G20_baselinePoly r).eval (m : ℝ) := by
      rw [hMmin]
      have h1 := (abs_le.mp hflat_min).1
      have hnn : (0 : ℝ) ≤ K * (fixedCount τ : ℝ) * (m : ℝ) ^ (G20_E4 r) := by positivity
      linarith
    -- Upper bound from `G20_modelCover m` (fixed-point-free involution `flipPerm m` on even `m`)!
    have hle_mod := hle_all (G20_modelCover m)
    have hmod_asym := G20_involution_asymptotic hr hm1 (G20_modelCover m)
      (G20_modelCover_flat m) (flipPerm m) (G20_modelCover_involution m)
    rw [fixedCount_flipPerm_even hmeven, Nat.cast_zero, mul_zero, zero_mul, sub_zero] at hmod_asym
    have hup_mod : edgeExpansionSum G20 r m (G20_modelCover m) - (G20_baselinePoly r).eval (m : ℝ) ≤
        C * (m : ℝ) ^ (G20_E4 r - 1) := (abs_le.mp hmod_asym).2
    exact abs_le.mpr ⟨hlow, le_trans (by linarith) hup_mod⟩
  have hOdd : ∀ m ≥ M₀, Odd m →
      K * (m : ℝ) ^ (G20_E4 r) - C * (m : ℝ) ^ (G20_E4 r - 1) ≤
        (P - G20_baselinePoly r).eval (m : ℝ) := by
    intro m hm hmodd
    have hmN : N ≤ m := le_trans (le_max_left _ _) hm
    have hmBig : 2 ^ (graphEdges G20).card + 1 ≤ m := le_trans (le_max_right _ _) hm
    have hm1 : 1 ≤ m := Nat.le_trans (Nat.le_add_left 1 _) hmBig
    rw [Polynomial.eval_sub, ← hP m hmN]
    obtain ⟨⟨Mmin, hMmin⟩, hle_all⟩ := hDpMin_edgeExpansion_eq G20 r m hr2
    have hMmin_flat : IsFlatGraphCover G20 Mmin := by
      by_contra hnf
      have hgt := G20_nonflat_gt_canon hr hmBig Mmin hnf
      have hle_c := hle_all (canonGraphCover G20 m)
      linarith
    obtain ⟨τ, hτ2, hflat_min⟩ := G20_flat_asymptotic hr hm1 Mmin hMmin_flat
    have hfix1 : (1 : ℝ) ≤ (fixedCount τ : ℝ) := by
      exact_mod_cast fixedCount_pos_of_odd_involution τ hτ2 hmodd
    rw [hMmin]
    have h1 := (abs_le.mp hflat_min).1
    have hKm : K * (m : ℝ) ^ (G20_E4 r) ≤ K * (fixedCount τ : ℝ) * (m : ℝ) ^ (G20_E4 r) := by
      have : (0 : ℝ) ≤ K * (m : ℝ) ^ (G20_E4 r) := by positivity
      nlinarith
    linarith
  exact no_poly_parity_jump (P - G20_baselinePoly r) (G20_E4 r) M₀ (G20_E4_pos hr)
    K C hK hC hEven hOdd

/-! ## Section 6: Linear Hypergraph Asymptotic Bound -/

/-- A hypergraph `H` is **linear** if every two distinct hyperedges share at most one vertex. -/
def IsLinear {V : Type*} [DecidableEq V] {r : ℕ} (H : UniformHypergraph V r) : Prop :=
  ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- Hypergraph incidence relation induced by a subset of hyperedges `A`. -/
def hAdj {V : Type*} (A : Finset (Finset V)) (u v : V) : Prop :=
  ∃ e ∈ A, u ∈ e ∧ v ∈ e

lemma hAdj_symm {V : Type*} (A : Finset (Finset V)) {u v : V} (h : hAdj A u v) : hAdj A v u := by
  rcases h with ⟨e, he, hu, hv⟩
  exact ⟨e, he, hv, hu⟩

/-- Reachability equivalence relation on `V` induced by hyperedge subset `A`. -/
def hReach {V : Type*} (A : Finset (Finset V)) : V → V → Prop :=
  Relation.ReflTransGen (hAdj A)

lemma hReach_symm {V : Type*} (A : Finset (Finset V)) {u v : V} (h : hReach A u v) :
    hReach A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hAdj_symm A hbc) ih

def hSetoid {V : Type*} (A : Finset (Finset V)) : Setoid V where
  r := hReach A
  iseqv :=
    ⟨fun _ => Relation.ReflTransGen.refl,
     fun h => hReach_symm A h,
     fun h1 h2 => Relation.ReflTransGen.trans h1 h2⟩

/-- Number of connected components of the spanning subhypergraph `(V, A)`. -/
noncomputable def hCompCount {V : Type*} [Fintype V] (A : Finset (Finset V)) : ℕ :=
  Fintype.card (Quotient (hSetoid A))

lemma hCompCount_le_card_V {V : Type*} [Fintype V] (A : Finset (Finset V)) :
    hCompCount A ≤ Fintype.card V :=
  Fintype.card_le_of_surjective (Quotient.mk (hSetoid A)) Quotient.mk_surjective

lemma hCompCount_empty {V : Type*} [Fintype V] :
    hCompCount (∅ : Finset (Finset V)) = Fintype.card V := by
  have htriv : ∀ x y : V, hReach (∅ : Finset (Finset V)) x y → x = y := by
    intro x y h
    induction h with
    | refl => rfl
    | tail _ hbc _ => rcases hbc with ⟨e, he, _⟩; exact (Finset.notMem_empty e he).elim
  unfold hCompCount
  refine card_eq_card_of_equiv
    { toFun := Quotient.out
      invFun := Quotient.mk (hSetoid ∅)
      left_inv := fun q => Quotient.out_eq q
      right_inv := fun v =>
        htriv _ v (Quotient.exact (Quotient.out_eq (Quotient.mk (hSetoid ∅) v))) }

/-- Exact canonical `hN`: for every `A ⊆ H.edges` (`r ≥ 1`), `hN H canon A = m ^ hCompCount A`. -/
lemma hN_canonical {V : Type*} [Fintype V] {r m : ℕ} (hr : 1 ≤ r)
    (H : UniformHypergraph V r) (A : Finset (Finset V)) (hA : A ⊆ H.edges) :
    hN H (canonicalCover H m) A = m ^ hCompCount A := by
  let eC : {c : V → Fin m // ∀ e ∈ A, HForbidden (canonicalCover H m) e c} ≃
      (Quotient (hSetoid A) → Fin m) :=
    { toFun := fun c => Quotient.lift c.1 (by
        intro u v huv
        induction huv with
        | refl => rfl
        | @tail b d _ hbd ih =>
            rcases hbd with ⟨e, he, hb, hd⟩
            obtain ⟨a, ha⟩ := c.2 e he
            have h1 : c.1 b = a := ha b hb
            have h2 : c.1 d = a := ha d hd
            exact ih.trans (h1.trans h2.symm))
      invFun := fun f => ⟨fun v => f (Quotient.mk (hSetoid A) v), by
        intro e he
        have hne : e.Nonempty := Finset.card_pos.mp (by rw [H.uniform e (hA he)]; omega)
        obtain ⟨v₀, hv₀⟩ := hne
        refine ⟨f (Quotient.mk (hSetoid A) v₀), fun v hv => ?_⟩
        change f (Quotient.mk (hSetoid A) v) = f (Quotient.mk (hSetoid A) v₀)
        exact congrArg f (Quotient.sound (Relation.ReflTransGen.single ⟨e, he, hv, hv₀⟩))⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun f => funext fun q => Quotient.inductionOn q (fun _ => rfl) }
  unfold hN
  refine (card_eq_card_of_equiv eC).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin]
  rfl

/-- Universal upper bound: for EVERY cover `σ` and EVERY `A`, `hN H σ A ≤ m ^ hCompCount A`. -/
lemma hN_le_pow_hCompCount {V : Type*} [Fintype V] {r m : ℕ}
    (H : UniformHypergraph V r) (σ : HCover H m) (A : Finset (Finset V)) :
    hN H σ A ≤ m ^ hCompCount A := by
  unfold hN
  have hinj : Function.Injective
      (fun (c : {c : V → Fin m // ∀ e ∈ A, HForbidden σ e c}) (q : Quotient (hSetoid A)) =>
        c.1 (Quotient.out q)) := by
    intro c₁ c₂ h
    have hprop : ∀ x y : V, hReach A x y → c₁.1 x = c₂.1 x → c₁.1 y = c₂.1 y := by
      intro x y hxy hbase
      induction hxy with
      | refl => exact hbase
      | @tail b d _ hbd ih =>
          rcases hbd with ⟨e, he, hb, hd⟩
          obtain ⟨a₁, ha₁⟩ := c₁.2 e he
          obtain ⟨a₂, ha₂⟩ := c₂.2 e he
          have ha : a₁ = a₂ := by rw [← ha₁ b hb, ← ha₂ b hb, ih]
          exact (σ.trans e d).injective ((ha₁ d hd).trans (ha.trans (ha₂ d hd).symm))
    apply Subtype.ext; funext v
    exact hprop _ v (Quotient.exact (Quotient.out_eq (Quotient.mk (hSetoid A) v))) (congrFun h _)
  refine (card_le_of_injective' _ hinj).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fin]; rfl

/-- In any linear `r`-uniform hypergraph (`r ≥ 2`), every subset `A` of size `≤ 2` is
Berge-acyclic, so `hN H σ A = hN H (canonicalCover H m) A` for every cover `σ`. -/
lemma hN_linear_card_le_two {V : Type*} [Fintype V] [DecidableEq V] {r m : ℕ}
    (hr : 2 ≤ r) (H : UniformHypergraph V r) (hlin : IsLinear H)
    (σ : HCover H m) (A : Finset (Finset V)) (hA : A ⊆ H.edges) (h2 : A.card ≤ 2) :
    hN H σ A = hN H (canonicalCover H m) A := by
  -- Helper: show `hN H σ' A` is independent of `σ'` by computing exact count in each case!
  suffices hconst : ∀ σ₁ σ₂ : HCover H m, hN H σ₁ A = hN H σ₂ A from hconst σ (canonicalCover H m)
  intro σ₁ σ₂
  have hcase0 : A.card = 0 → hN H σ₁ A = hN H σ₂ A := by
    intro h0
    have hAe : A = ∅ := Finset.card_eq_zero.mp h0
    subst hAe
    unfold hN
    exact card_eq_card_of_equiv' (Equiv.subtypeEquivRight fun _ => by simp)
  have hcase1 : A.card = 1 → hN H σ₁ A = hN H σ₂ A := by
    intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨e, rfl⟩
    have heH : e ∈ H.edges := hA (Finset.mem_singleton_self e)
    have hne : e.Nonempty := Finset.card_pos.mp (by rw [H.uniform e heH]; omega)
    obtain ⟨v₀, hv₀⟩ := hne
    have hcnt : ∀ σ' : HCover H m, hN H σ' {e} = m * m ^ (Fintype.card V - e.card) := by
      intro σ'
      let e1 : {c : V → Fin m // ∀ f ∈ ({e} : Finset (Finset V)), HForbidden σ' f c} ≃
          Fin m × ({v : V // v ∉ e} → Fin m) :=
        { toFun := fun c => (σ'.trans e v₀ (c.1 v₀), fun v => c.1 v.1)
          invFun := fun p =>
            ⟨fun v => if hv : v ∈ e then (σ'.trans e v).symm p.1 else p.2 ⟨v, hv⟩, by
              intro f hf
              rw [Finset.mem_singleton.mp hf]
              refine ⟨p.1, fun v hv => by simp [dite_eq_left hv]⟩⟩
          left_inv := fun c => by
            apply Subtype.ext; funext v
            by_cases hv : v ∈ e
            · simp only [dite_eq_left hv]
              obtain ⟨a, ha⟩ := c.2 e (Finset.mem_singleton_self e)
              rw [ha v₀ hv₀, ← ha v hv, Equiv.symm_apply_apply]
            · simp [dite_eq_right hv]
          right_inv := fun ⟨a, g⟩ => by
            apply Prod.ext
            · simp [dite_eq_left hv₀]
            · funext ⟨v, hv⟩; simp [dite_eq_right hv] }
      unfold hN
      refine (card_eq_card_of_equiv e1).trans ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hcnt σ₁, hcnt σ₂]
  have hcase2 : A.card = 2 → hN H σ₁ A = hN H σ₂ A := by
    intro h2'
    rcases Finset.card_eq_two.mp h2' with ⟨e₁, e₂, hne12, rfl⟩
    have he₁ : e₁ ∈ H.edges := hA (by simp)
    have he₂ : e₂ ∈ H.edges := hA (by simp)
    have hinter : (e₁ ∩ e₂).card ≤ 1 := hlin e₁ he₁ e₂ he₂ hne12
    by_cases hdisj : (e₁ ∩ e₂).card = 0
    · -- Disjoint edges `e₁` and `e₂`
      have hdisj' : Disjoint e₁ e₂ := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hdisj)
      obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by rw [H.uniform e₁ he₁]; omega : 0 < e₁.card)
      obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by rw [H.uniform e₂ he₂]; omega : 0 < e₂.card)
      have hcnt : ∀ σ' : HCover H m,
          hN H σ' {e₁, e₂} = m * m * m ^ (Fintype.card V - (e₁ ∪ e₂).card) := by
        intro σ'
        let eEq : {c : V → Fin m // ∀ f ∈ ({e₁, e₂} : Finset (Finset V)), HForbidden σ' f c} ≃
            (Fin m × Fin m) × ({v : V // v ∉ e₁ ∪ e₂} → Fin m) :=
          { toFun := fun c => ((σ'.trans e₁ v₁ (c.1 v₁), σ'.trans e₂ v₂ (c.1 v₂)), fun v => c.1 v.1)
            invFun := fun p =>
              ⟨fun v =>
                if h1 : v ∈ e₁ then (σ'.trans e₁ v).symm p.1.1
                else if h2 : v ∈ e₂ then (σ'.trans e₂ v).symm p.1.2
                else p.2 ⟨v, by simp [h1, h2]⟩, by
                intro f hf
                simp only [Finset.mem_insert, Finset.mem_singleton] at hf
                rcases hf with rfl | rfl
                · refine ⟨p.1.1, fun v hv => by simp [dite_eq_left hv]⟩
                · refine ⟨p.1.2, fun v hv => ?_⟩
                  have hnot1 : v ∉ e₁ := Finset.disjoint_right.mp hdisj' hv
                  simp [dite_eq_right hnot1, dite_eq_left hv]⟩
            left_inv := fun c => by
              apply Subtype.ext; funext v
              by_cases h1 : v ∈ e₁
              · simp only [dite_eq_left h1]
                obtain ⟨a, ha⟩ := c.2 e₁ (by simp)
                rw [ha v₁ hv₁, ← ha v h1, Equiv.symm_apply_apply]
              · by_cases h2 : v ∈ e₂
                · simp only [dite_eq_right h1, dite_eq_left h2]
                  obtain ⟨a, ha⟩ := c.2 e₂ (by simp)
                  rw [ha v₂ hv₂, ← ha v h2, Equiv.symm_apply_apply]
                · simp [dite_eq_right h1, dite_eq_right h2]
            right_inv := fun ⟨⟨a₁, a₂⟩, g⟩ => by
              apply Prod.ext
              · apply Prod.ext
                · simp [dite_eq_left hv₁]
                · have hv₂1 : v₂ ∉ e₁ := Finset.disjoint_right.mp hdisj' hv₂
                  simp [dite_eq_right hv₂1, dite_eq_left hv₂]
              · funext ⟨v, hv⟩
                have h1 : v ∉ e₁ := fun h => hv (Finset.mem_union_left _ h)
                have h2 : v ∉ e₂ := fun h => hv (Finset.mem_union_right _ h)
                simp [dite_eq_right h1, dite_eq_right h2] }
        unfold hN
        refine (card_eq_card_of_equiv eEq).trans ?_
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe]
      rw [hcnt σ₁, hcnt σ₂]
    · -- Edges `e₁` and `e₂` intersect in a unique vertex `w`
      have hcard1 : (e₁ ∩ e₂).card = 1 := by omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw_eq⟩
      have hw1 : w ∈ e₁ := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
      have hw2 : w ∈ e₂ := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_singleton_self w)).2
      have hinter_eq : ∀ v, v ∈ e₁ → v ∈ e₂ → v = w := fun v h1 h2 =>
        Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_inter.mpr ⟨h1, h2⟩)
      have hcnt : ∀ σ' : HCover H m,
          hN H σ' {e₁, e₂} = m * m ^ (Fintype.card V - (e₁ ∪ e₂).card) := by
        intro σ'
        let eEq : {c : V → Fin m // ∀ f ∈ ({e₁, e₂} : Finset (Finset V)), HForbidden σ' f c} ≃
            Fin m × ({v : V // v ∉ e₁ ∪ e₂} → Fin m) :=
          { toFun := fun c => (c.1 w, fun v => c.1 v.1)
            invFun := fun p =>
              ⟨fun v =>
                if h1 : v ∈ e₁ then (σ'.trans e₁ v).symm (σ'.trans e₁ w p.1)
                else if h2 : v ∈ e₂ then (σ'.trans e₂ v).symm (σ'.trans e₂ w p.1)
                else p.2 ⟨v, by simp [h1, h2]⟩, by
                intro f hf
                simp only [Finset.mem_insert, Finset.mem_singleton] at hf
                rcases hf with hfe1 | hfe2
                · rw [hfe1]
                  refine ⟨σ'.trans e₁ w p.1, fun v hv => by simp [dite_eq_left hv]⟩
                · rw [hfe2]
                  refine ⟨σ'.trans e₂ w p.1, fun v hv => ?_⟩
                  by_cases h1 : v ∈ e₁
                  · have hvw : v = w := hinter_eq v h1 hv
                    subst hvw
                    simp [dite_eq_left hw1]
                  · simp [dite_eq_right h1, dite_eq_left hv]⟩
            left_inv := fun c => by
              apply Subtype.ext; funext v
              by_cases h1 : v ∈ e₁
              · simp only [dite_eq_left h1]
                obtain ⟨a, ha⟩ := c.2 e₁ (by simp)
                rw [ha w hw1, ← ha v h1, Equiv.symm_apply_apply]
              · by_cases h2 : v ∈ e₂
                · simp only [dite_eq_right h1, dite_eq_left h2]
                  obtain ⟨a, ha⟩ := c.2 e₂ (by simp)
                  rw [ha w hw2, ← ha v h2, Equiv.symm_apply_apply]
                · simp [dite_eq_right h1, dite_eq_right h2]
            right_inv := fun ⟨x, g⟩ => by
              apply Prod.ext
              · simp [dite_eq_left hw1]
              · funext ⟨v, hv⟩
                have h1 : v ∉ e₁ := fun h => hv (Finset.mem_union_left _ h)
                have h2 : v ∉ e₂ := fun h => hv (Finset.mem_union_right _ h)
                simp [dite_eq_right h1, dite_eq_right h2] }
        unfold hN
        refine (card_eq_card_of_equiv eEq).trans ?_
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_coe]
      rw [hcnt σ₁, hcnt σ₂]
  have h012 : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases h012 with h | h | h
  · exact hcase0 h
  · exact hcase1 h
  · exact hcase2 h

/-- Monotonicity of `hCompCount`: adding hyperedges never increases the number of components. -/
lemma hCompCount_anti {V : Type*} [Fintype V] {A B : Finset (Finset V)} (hAB : A ⊆ B) :
    hCompCount B ≤ hCompCount A := by
  have hmono : ∀ x y : V, hReach A x y → hReach B x y := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        rcases hbc with ⟨e, he, hb, hd⟩
        exact ih.tail ⟨e, hAB he, hb, hd⟩
  let f : Quotient (hSetoid A) → Quotient (hSetoid B) :=
    Quotient.lift (Quotient.mk (hSetoid B)) (fun x y h => Quotient.sound (hmono x y h))
  have hsurj : Function.Surjective f := fun q =>
    Quotient.inductionOn q fun v => ⟨Quotient.mk (hSetoid A) v, rfl⟩
  exact Fintype.card_le_of_surjective f hsurj

/-- Exact component drop when inserting a nonempty hyperedge `e` into `A`:
if `K = |(e.image (Quotient.mk (hSetoid A)))|`, then `hCompCount (insert e A) + (K - 1) = hCompCount A`. -/
lemma hCompCount_insert {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset (Finset V)) (e : Finset V) (hne : e.Nonempty) :
    hCompCount (insert e A) + ((e.image (Quotient.mk (hSetoid A))).card - 1) = hCompCount A := by
  let A' := insert e A
  let T : Finset (Quotient (hSetoid A)) := e.image (Quotient.mk (hSetoid A))
  obtain ⟨v₀, hv₀⟩ := hne
  let q₀ : Quotient (hSetoid A) := Quotient.mk (hSetoid A) v₀
  have hq₀T : q₀ ∈ T := Finset.mem_image_of_mem _ hv₀
  have hmono : ∀ x y : V, hReach A x y → hReach A' x y := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        rcases hbc with ⟨f, hf, hb, hd⟩
        exact ih.tail ⟨f, Finset.mem_insert_of_mem hf, hb, hd⟩
  have hiff : ∀ x y : V, hReach A' x y ↔
      hReach A x y ∨ (Quotient.mk (hSetoid A) x ∈ T ∧ Quotient.mk (hSetoid A) y ∈ T) := by
    intro x y
    constructor
    · intro h
      induction h with
      | refl => exact Or.inl Relation.ReflTransGen.refl
      | @tail b d _ hbd ih =>
          rcases hbd with ⟨f, hf, hb, hd⟩
          rcases Finset.mem_insert.mp hf with rfl | hfA
          · have hbT : Quotient.mk (hSetoid A) b ∈ T := Finset.mem_image_of_mem _ hb
            have hdT : Quotient.mk (hSetoid A) d ∈ T := Finset.mem_image_of_mem _ hd
            rcases ih with hxb | ⟨hxT, _⟩
            · exact Or.inr ⟨(Quotient.sound (s := hSetoid A) hxb) ▸ hbT, hdT⟩
            · exact Or.inr ⟨hxT, hdT⟩
          · have hbdA : hReach A b d := Relation.ReflTransGen.single ⟨f, hfA, hb, hd⟩
            rcases ih with hxb | ⟨hxT, hbT⟩
            · exact Or.inl (hxb.trans hbdA)
            · exact Or.inr ⟨hxT, (Quotient.sound (s := hSetoid A) hbdA) ▸ hbT⟩
    · rintro (h | ⟨hxT, hyT⟩)
      · exact hmono x y h
      · rcases Finset.mem_image.mp hxT with ⟨u, hu, hxu⟩
        rcases Finset.mem_image.mp hyT with ⟨w, hw, hyw⟩
        have hx : hReach A x u := Quotient.exact hxu.symm
        have hy : hReach A w y := Quotient.exact hyw
        exact (hmono x u hx).trans
          ((Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self _ _, hu, hw⟩).trans
            (hmono w y hy))
  -- Quotient of `A'` is in bijection with `(Quotient A) \ (T \ {q₀})`!
  let dropSet : Finset (Quotient (hSetoid A)) := T.erase q₀
  let f : Quotient (hSetoid A) → Quotient (hSetoid A') :=
    Quotient.lift (Quotient.mk (hSetoid A')) (fun x y h => Quotient.sound (hmono x y h))
  let eQ : Quotient (hSetoid A') ≃ {q : Quotient (hSetoid A) // q ∉ dropSet} :=
    { toFun := Quotient.lift (fun x =>
          if hx : Quotient.mk (hSetoid A) x ∈ dropSet then
            ⟨q₀, Finset.notMem_erase q₀ T⟩
          else ⟨Quotient.mk (hSetoid A) x, hx⟩) (by
        intro x y hxy
        rcases (hiff x y).mp hxy with h | ⟨hxT, hyT⟩
        · have hq : Quotient.mk (hSetoid A) x = Quotient.mk (hSetoid A) y := Quotient.sound h
          simp only [hq]
        · have hfx : (if hx : Quotient.mk (hSetoid A) x ∈ dropSet then
              (⟨q₀, Finset.notMem_erase q₀ T⟩ : {q : Quotient (hSetoid A) // q ∉ dropSet})
              else ⟨Quotient.mk (hSetoid A) x, hx⟩) = ⟨q₀, Finset.notMem_erase q₀ T⟩ := by
            by_cases hx : Quotient.mk (hSetoid A) x = q₀
            · have hnd : Quotient.mk (hSetoid A) x ∉ dropSet := by rw [hx]; exact Finset.notMem_erase _ _
              rw [dite_eq_right hnd]; exact Subtype.ext hx
            · have hd : Quotient.mk (hSetoid A) x ∈ dropSet := Finset.mem_erase.mpr ⟨hx, hxT⟩
              rw [dite_eq_left hd]
          have hfy : (if hy : Quotient.mk (hSetoid A) y ∈ dropSet then
              (⟨q₀, Finset.notMem_erase q₀ T⟩ : {q : Quotient (hSetoid A) // q ∉ dropSet})
              else ⟨Quotient.mk (hSetoid A) y, hy⟩) = ⟨q₀, Finset.notMem_erase q₀ T⟩ := by
            by_cases hy : Quotient.mk (hSetoid A) y = q₀
            · have hnd : Quotient.mk (hSetoid A) y ∉ dropSet := by rw [hy]; exact Finset.notMem_erase _ _
              rw [dite_eq_right hnd]; exact Subtype.ext hy
            · have hd : Quotient.mk (hSetoid A) y ∈ dropSet := Finset.mem_erase.mpr ⟨hy, hyT⟩
              rw [dite_eq_left hd]
          exact hfx.trans hfy.symm)
      invFun := fun q => f q.1
      left_inv := fun q => Quotient.inductionOn q fun x => by
        dsimp only
        rw [Quotient.lift_mk]
        by_cases hx : Quotient.mk (hSetoid A) x ∈ dropSet
        · rw [dite_eq_left hx]
          exact Quotient.sound ((hiff v₀ x).mpr (Or.inr ⟨hq₀T, (Finset.mem_erase.mp hx).2⟩))
        · rw [dite_eq_right hx]; rfl
      right_inv := fun ⟨q, hq⟩ => by
        refine Quotient.inductionOn q (fun x hx => ?_) hq
        apply Subtype.ext
        dsimp only [f]
        rw [Quotient.lift_mk, Quotient.lift_mk, dite_eq_right hx] }
  unfold hCompCount
  have hcard : Fintype.card (Quotient (hSetoid A')) =
      Fintype.card {q : Quotient (hSetoid A) // q ∉ dropSet} := card_eq_card_of_equiv eQ
  change Fintype.card (Quotient (hSetoid A')) + (T.card - 1) = Fintype.card (Quotient (hSetoid A))
  rw [hcard, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_erase_of_mem hq₀T]
  have hle : T.card - 1 ≤ Fintype.card (Quotient (hSetoid A)) := by
    have : T.card ≤ Fintype.card (Quotient (hSetoid A)) := Finset.card_le_univ T
    omega
  omega

/-- Vertices not belonging to any edge of `A` are singleton components of `hSetoid A`. -/
lemma hReach_isolated {V : Type*} (A : Finset (Finset V)) {u v : V}
    (hu : ∀ e ∈ A, u ∉ e) (h : hReach A u v) : u = v := by
  induction h with
  | refl => rfl
  | @tail b d _ hbd ih =>
      subst ih
      rcases hbd with ⟨e, he, hub, _⟩
      exact (hu e he hub).elim

/-- Lower bound on component drop when inserting `e` into `A`:
if `U = A.biUnion id`, then `e` hits at least `(e \ U).card + (if (e ∩ U).Nonempty then 1 else 0)`
distinct components of `A`. -/
lemma card_image_hSetoid_ge {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset (Finset V)) (e : Finset V) :
    (e \ A.biUnion id).card + (if (e ∩ A.biUnion id).Nonempty then 1 else 0) ≤
      (e.image (Quotient.mk (hSetoid A))).card := by
  let U := A.biUnion id
  have hnotU : ∀ x ∈ e \ U, ∀ f ∈ A, x ∉ f := by
    intro x hx f hf hxf
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨f, hf, hxf⟩)
  have hinj_out : Set.InjOn (Quotient.mk (hSetoid A)) ↑(e \ U) := by
    intro x hx y hy hxy
    exact hReach_isolated A (hnotU x hx) (Quotient.exact hxy)
  have hcard_out : ((e \ U).image (Quotient.mk (hSetoid A))).card = (e \ U).card :=
    Finset.card_image_of_injOn hinj_out
  by_cases hne : (e ∩ U).Nonempty
  · rw [ite_eq_left hne]
    obtain ⟨w, hw⟩ := hne
    have hwe : w ∈ e := (Finset.mem_inter.mp hw).1
    have hwU : w ∈ U := (Finset.mem_inter.mp hw).2
    have hnotmem : Quotient.mk (hSetoid A) w ∉ (e \ U).image (Quotient.mk (hSetoid A)) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxw⟩
      have hxeq : x = w := hReach_isolated A (hnotU x hx) (Quotient.exact hxw)
      exact (Finset.mem_sdiff.mp hx).2 (hxeq ▸ hwU)
    have hsub : insert (Quotient.mk (hSetoid A) w) ((e \ U).image (Quotient.mk (hSetoid A))) ⊆
        e.image (Quotient.mk (hSetoid A)) := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Finset.mem_image_of_mem _ hwe
      · rcases Finset.mem_image.mp hq' with ⟨x, hx, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hx).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, hcard_out] at hc
    omega
  · rw [ite_eq_right hne, add_zero, ← hcard_out]
    exact Finset.card_le_card (Finset.image_subset_image Finset.sdiff_subset)

/-- A **Pasch configuration**: 4 edges of size 3 on 6 distinct vertices forming the
unique linear `(6, 4)` configuration `{{a, b, x}, {b, c, y}, {c, a, z}, {x, y, z}}`. -/
def IsPasch {V : Type*} [DecidableEq V] (A : Finset (Finset V)) : Prop :=
  ∃ a b c x y z : V,
    ({a, b, c, x, y, z} : Finset V).card = 6 ∧
      A = {{a, b, x}, {b, c, y}, {c, a, z}, {x, y, z}}

private lemma notMem_of_card_insert_eq {V : Type*} [DecidableEq V] {x : V} {s : Finset V} {n : ℕ}
    (hcard : (insert x s).card = n + 1) (hs : s.card ≤ n) : x ∉ s := by
  intro hx
  rw [Finset.insert_eq_of_mem hx] at hcard
  omega

/-- Extract all 15 pairwise inequalities from `({a, b, c, x, y, z} : Finset V).card = 6`. -/
private lemma card_six_ne {V : Type*} [DecidableEq V] {a b c x y z : V}
    (h6 : ({a, b, c, x, y, z} : Finset V).card = 6) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ a ≠ y ∧ a ≠ z) ∧
    (b ≠ c ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z) ∧
    (c ≠ x ∧ c ≠ y ∧ c ≠ z) ∧
    (x ≠ y ∧ x ≠ z) ∧ (y ≠ z) := by
  have h2le : ({y, z} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have h3le : ({x, y, z} : Finset V).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ h2le)
  have h4le : ({c, x, y, z} : Finset V).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ h3le)
  have h5le : ({b, c, x, y, z} : Finset V).card ≤ 5 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ h4le)
  have ha : a ∉ ({b, c, x, y, z} : Finset V) := notMem_of_card_insert_eq h6 h5le
  have h5 : ({b, c, x, y, z} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem ha] at h6; omega
  have hb : b ∉ ({c, x, y, z} : Finset V) := notMem_of_card_insert_eq h5 h4le
  have h4 : ({c, x, y, z} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem hb] at h5; omega
  have hc : c ∉ ({x, y, z} : Finset V) := notMem_of_card_insert_eq h4 h3le
  have h3 : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem hc] at h4; omega
  have hx : x ∉ ({y, z} : Finset V) := notMem_of_card_insert_eq h3 h2le
  have h2 : ({y, z} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem hx] at h3; omega
  have hy : y ∉ ({z} : Finset V) := notMem_of_card_insert_eq h2 (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hc hx hy
  exact ⟨⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩,
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩,
    ⟨hc.1, hc.2.1, hc.2.2⟩,
    ⟨hx.1, hx.2⟩, hy⟩

/-- Key helper for linear 3-uniform hypergraphs: inside a linear 3-cycle
`{a, b, x}, {b, c, y}, {c, a, z}` on 6 distinct vertices, ANY other 3-edge `e ⊆ {a, b, c, x, y, z}`
sharing `≤ 1` vertex with each of the three edges MUST equal `{x, y, z}`! -/
private lemma pasch_unique_fourth_edge {V : Type*} [DecidableEq V]
    {a b c x y z : V} (h6 : ({a, b, c, x, y, z} : Finset V).card = 6)
    (e : Finset V) (he3 : e.card = 3)
    (hsub : e ⊆ {a, b, c, x, y, z})
    (h1 : (e ∩ {a, b, x}).card ≤ 1)
    (h2 : (e ∩ {b, c, y}).card ≤ 1)
    (h3 : (e ∩ {c, a, z}).card ≤ 1) :
    e = {x, y, z} := by
  obtain ⟨⟨hab, hac, hax, _, haz⟩, ⟨hbc, hbx, hby, _⟩, ⟨_, hcy, hcz⟩, _, _⟩ := card_six_ne h6
  have hpair_contra : ∀ {u v : V} {f : Finset V}, u ≠ v → u ∈ e → v ∈ e →
      u ∈ f → v ∈ f → (e ∩ f).card ≤ 1 → False := by
    intro u v f huv hu hv huf hvf hle
    have h2p : ({u, v} : Finset V) ⊆ e ∩ f := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have := (Finset.card_pair huv).symm.trans_le (Finset.card_le_card h2p)
    omega
  have ha_not : a ∉ e := by
    intro ha
    have he_sub : e ⊆ {a, y} := by
      intro w hw
      have hw6 := hsub hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
      rcases hw6 with hwa | hwb | hwc | hwx | hwy | hwz
      · exact Or.inl hwa
      · exact (hpair_contra hab ha (hwb ▸ hw) (by simp) (by simp) h1).elim
      · exact (hpair_contra hac ha (hwc ▸ hw) (by simp) (by simp) h3).elim
      · exact (hpair_contra hax ha (hwx ▸ hw) (by simp) (by simp) h1).elim
      · exact Or.inr hwy
      · exact (hpair_contra haz ha (hwz ▸ hw) (by simp) (by simp) h3).elim
    have := (Finset.card_le_card he_sub).trans (Finset.card_insert_le _ _)
    simp only [Finset.card_singleton] at this
    omega
  have hb_not : b ∉ e := by
    intro hb
    have he_sub : e ⊆ {b, z} := by
      intro w hw
      have hw6 := hsub hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
      rcases hw6 with hwa | hwb | hwc | hwx | hwy | hwz
      · exact (ha_not (hwa ▸ hw)).elim
      · exact Or.inl hwb
      · exact (hpair_contra hbc hb (hwc ▸ hw) (by simp) (by simp) h2).elim
      · exact (hpair_contra hbx hb (hwx ▸ hw) (by simp) (by simp) h1).elim
      · exact (hpair_contra hby hb (hwy ▸ hw) (by simp) (by simp) h2).elim
      · exact Or.inr hwz
    have := (Finset.card_le_card he_sub).trans (Finset.card_insert_le _ _)
    simp only [Finset.card_singleton] at this
    omega
  have hc_not : c ∉ e := by
    intro hc
    have he_sub : e ⊆ {c, x} := by
      intro w hw
      have hw6 := hsub hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
      rcases hw6 with hwa | hwb | hwc | hwx | hwy | hwz
      · exact (ha_not (hwa ▸ hw)).elim
      · exact (hb_not (hwb ▸ hw)).elim
      · exact Or.inl hwc
      · exact Or.inr hwx
      · exact (hpair_contra hcy hc (hwy ▸ hw) (by simp) (by simp) h2).elim
      · exact (hpair_contra hcz hc (hwz ▸ hw) (by simp) (by simp) h3).elim
    have := (Finset.card_le_card he_sub).trans (Finset.card_insert_le _ _)
    simp only [Finset.card_singleton] at this
    omega
  have he_xyz : e ⊆ {x, y, z} := by
    intro w hw
    have hw6 := hsub hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
    rcases hw6 with hwa | hwb | hwc | hwx | hwy | hwz
    · exact (ha_not (hwa ▸ hw)).elim
    · exact (hb_not (hwb ▸ hw)).elim
    · exact (hc_not (hwc ▸ hw)).elim
    · exact Or.inl hwx
    · exact Or.inr (Or.inl hwy)
    · exact Or.inr (Or.inr hwz)
  have hxyz_le : ({x, y, z} : Finset V).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  exact Finset.eq_of_subset_of_card_le he_xyz (by omega)

/-- Structural dichotomy for subsets `A ⊆ H.edges` with `|A| ≥ 4` in any linear `r`-uniform
hypergraph (`r ≥ 2`): either `hCompCount A ≤ |V| - 3(r - 1)`, or `r = 3`, `|A| = 4`, and `A`
is a Pasch configuration. -/
lemma linear_four_compCount_or_pasch {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 2 ≤ r) (H : UniformHypergraph V r) (hlin : IsLinear H)
    (A : Finset (Finset V)) (hA : A ⊆ H.edges) (h4 : 4 ≤ A.card) :
    hCompCount A ≤ Fintype.card V - 3 * (r - 1) ∨ (r = 3 ∧ A.card = 4 ∧ IsPasch A) := by
  by_cases hr2 : r = 2
  · -- `r = 2`: `H` is a simple graph, so `three_le_edgeRank_of_four_le_card` applies directly!
    left
    subst hr2
    let G : SimpleGraph V :=
      { Adj := fun u v => u ≠ v ∧ ({u, v} : Finset V) ∈ H.edges
        symm := ⟨fun u v h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
        loopless := ⟨fun v h => h.1 rfl⟩ }
    have hA_G : A ⊆ graphEdges G := by
      intro e he
      rcases Finset.card_eq_two.mp (H.uniform e (hA he)) with ⟨u, v, huv, rfl⟩
      exact (mem_graphEdges_iff G _).mpr ⟨u, v, ⟨huv, hA he⟩, rfl⟩
    have hcomp_eq : hCompCount A = compCount G A := by
      have hreach_iff : ∀ u v : V, hReach A u v ↔ subReach G A u v := by
        intro u v
        constructor
        · intro h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | @tail b d _ hbd ih =>
              rcases hbd with ⟨e, he, hb, hd⟩
              by_cases hbd_eq : b = d
              · exact hbd_eq ▸ ih
              · have heq : e = {b, d} := by
                  have hsub2 : ({b, d} : Finset V) ⊆ e := by
                    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                    rcases ht with rfl | rfl <;> assumption
                  have hc2 : ({b, d} : Finset V).card = e.card := by
                    rw [Finset.card_pair hbd_eq, H.uniform e (hA he)]
                  exact (Finset.eq_of_subset_of_card_le hsub2 hc2.ge).symm
                exact ih.tail ⟨⟨hbd_eq, heq ▸ hA he⟩, heq ▸ he⟩
        · intro h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | @tail b d _ hbd ih =>
              exact ih.tail ⟨{b, d}, hbd.2, by simp, by simp⟩
      unfold hCompCount compCount
      refine card_eq_card_of_equiv
        { toFun := Quotient.lift (Quotient.mk (subSetoid G A))
            (fun x y h => Quotient.sound ((hreach_iff x y).mp h))
          invFun := Quotient.lift (Quotient.mk (hSetoid A))
            (fun x y h => Quotient.sound ((hreach_iff x y).mpr h))
          left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
          right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }
    have hrk3 := three_le_edgeRank_of_four_le_card G A hA_G h4
    have hleV := compCount_le_card_V G A
    unfold edgeRank at hrk3
    rw [hcomp_eq]
    omega
  · -- `r ≥ 3`: extract 4 distinct hyperedges `e₁, e₂, e₃, e₄ ∈ A` and track component drops!
    have hr3 : 3 ≤ r := by omega
    obtain ⟨S4, hS4_sub, hS4_card⟩ := Finset.exists_subset_card_eq h4
    obtain ⟨e₁, he₁S, rfl_skip⟩ : ∃ e₁ ∈ S4, True := by
      rcases Finset.card_pos.mp (by omega : 0 < S4.card) with ⟨e₁, h⟩; exact ⟨e₁, h, trivial⟩
    let S3 := S4.erase e₁
    have hS3_card : S3.card = 3 := by rw [Finset.card_erase_of_mem he₁S, hS4_card]
    rcases Finset.card_eq_three.mp hS3_card with ⟨e₂, e₃, e₄, h23, h24, h34, hS3_eq⟩
    have h12 : e₁ ≠ e₂ := fun h =>
      Finset.notMem_erase e₁ S4 (show e₁ ∈ S3 by rw [hS3_eq, h]; simp)
    have h13 : e₁ ≠ e₃ := fun h =>
      Finset.notMem_erase e₁ S4 (show e₁ ∈ S3 by rw [hS3_eq, h]; simp)
    have h14 : e₁ ≠ e₄ := fun h =>
      Finset.notMem_erase e₁ S4 (show e₁ ∈ S3 by rw [hS3_eq, h]; simp)
    have hS4_eq : S4 = {e₁, e₂, e₃, e₄} := by
      rw [← Finset.insert_erase he₁S, show S4.erase e₁ = S3 from rfl, hS3_eq]
    have he₁ : e₁ ∈ H.edges := hA (hS4_sub (hS4_eq ▸ by simp))
    have he₂ : e₂ ∈ H.edges := hA (hS4_sub (hS4_eq ▸ by simp))
    have he₃ : e₃ ∈ H.edges := hA (hS4_sub (hS4_eq ▸ by simp))
    have he₄ : e₄ ∈ H.edges := hA (hS4_sub (hS4_eq ▸ by simp))
    have hc1 : e₁.card = r := H.uniform e₁ he₁
    have hc2 : e₂.card = r := H.uniform e₂ he₂
    have hc3 : e₃.card = r := H.uniform e₃ he₃
    have hc4 : e₄.card = r := H.uniform e₄ he₄
    let A1 : Finset (Finset V) := {e₁}
    let A2 : Finset (Finset V) := {e₂, e₁}
    let A3 : Finset (Finset V) := {e₃, e₂, e₁}
    let A4 : Finset (Finset V) := {e₄, e₃, e₂, e₁}
    have hA4_eq_S4 : A4 = S4 := by
      rw [hS4_eq]; ext t; simp only [A4, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
    have hA4_sub : A4 ⊆ A := hA4_eq_S4 ▸ hS4_sub
    have hdrop1 : hCompCount A1 + (r - 1) ≤ Fintype.card V := by
      have h := hCompCount_insert (∅ : Finset (Finset V)) e₁ (Finset.card_pos.mp (by omega))
      have hK := card_image_hSetoid_ge (∅ : Finset (Finset V)) e₁
      rw [hCompCount_empty] at h
      simp only [Finset.biUnion_empty, Finset.sdiff_empty, Finset.inter_empty,
        Finset.not_nonempty_empty, ↓reduceIte, add_zero, hc1] at hK
      change hCompCount (insert e₁ ∅) + (r - 1) ≤ Fintype.card V
      omega
    have hdrop2 : hCompCount A2 + (r - 1) ≤ hCompCount A1 := by
      have h := hCompCount_insert A1 e₂ (Finset.card_pos.mp (by omega))
      have hK := card_image_hSetoid_ge A1 e₂
      have hU : A1.biUnion id = e₁ := by simp [A1]
      rw [hU] at hK
      have hinter : (e₂ ∩ e₁).card ≤ 1 := hlin e₂ he₂ e₁ he₁ h12.symm
      have hsdiff : (e₂ \ e₁).card = r - (e₂ ∩ e₁).card := by
        rw [Finset.card_sdiff, Finset.inter_comm, hc2]
      by_cases hne12 : (e₂ ∩ e₁).Nonempty
      · rw [ite_eq_left hne12, hsdiff] at hK
        have : 1 ≤ (e₂ ∩ e₁).card := Finset.card_pos.mpr hne12
        change hCompCount (insert e₂ A1) + (r - 1) ≤ hCompCount A1
        omega
      · rw [ite_eq_right hne12, add_zero, hsdiff] at hK
        have : (e₂ ∩ e₁).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne12)
        change hCompCount (insert e₂ A1) + (r - 1) ≤ hCompCount A1
        omega
    have hdrop3 : hCompCount A3 + (r - 2) ≤ hCompCount A2 := by
      have h := hCompCount_insert A2 e₃ (Finset.card_pos.mp (by omega))
      have hK := card_image_hSetoid_ge A2 e₃
      have hU : A2.biUnion id = e₂ ∪ e₁ := by simp [A2]
      rw [hU] at hK
      have hinter : (e₃ ∩ (e₂ ∪ e₁)).card ≤ 2 := by
        rw [Finset.inter_union_distrib_left]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add (hlin e₃ he₃ e₂ he₂ h23.symm) (hlin e₃ he₃ e₁ he₁ h13.symm))
      have hsdiff : (e₃ \ (e₂ ∪ e₁)).card = r - (e₃ ∩ (e₂ ∪ e₁)).card := by
        rw [Finset.card_sdiff, Finset.inter_comm, hc3]
      by_cases hne3 : (e₃ ∩ (e₂ ∪ e₁)).Nonempty
      · rw [ite_eq_left hne3, hsdiff] at hK
        change hCompCount (insert e₃ A2) + (r - 2) ≤ hCompCount A2
        omega
      · rw [ite_eq_right hne3, add_zero, hsdiff] at hK
        have : (e₃ ∩ (e₂ ∪ e₁)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne3)
        change hCompCount (insert e₃ A2) + (r - 2) ≤ hCompCount A2
        omega
    have hdrop4 : hCompCount A4 + (r - 3) ≤ hCompCount A3 := by
      have h := hCompCount_insert A3 e₄ (Finset.card_pos.mp (by omega))
      have hK := card_image_hSetoid_ge A3 e₄
      have hU : A3.biUnion id = e₃ ∪ (e₂ ∪ e₁) := by simp [A3]
      rw [hU] at hK
      have hinter : (e₄ ∩ (e₃ ∪ (e₂ ∪ e₁))).card ≤ 3 := by
        rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add (hlin e₄ he₄ e₃ he₃ h34.symm)
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add (hlin e₄ he₄ e₂ he₂ h24.symm) (hlin e₄ he₄ e₁ he₁ h14.symm))))
      have hsdiff : (e₄ \ (e₃ ∪ (e₂ ∪ e₁))).card = r - (e₄ ∩ (e₃ ∪ (e₂ ∪ e₁))).card := by
        rw [Finset.card_sdiff, Finset.inter_comm, hc4]
      by_cases hne4 : (e₄ ∩ (e₃ ∪ (e₂ ∪ e₁))).Nonempty
      · rw [ite_eq_left hne4, hsdiff] at hK
        change hCompCount (insert e₄ A3) + (r - 3) ≤ hCompCount A3
        omega
      · rw [ite_eq_right hne4, add_zero, hsdiff] at hK
        have : (e₄ ∩ (e₃ ∪ (e₂ ∪ e₁))).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne4)
        change hCompCount (insert e₄ A3) + (r - 3) ≤ hCompCount A3
        omega
    have hanti : hCompCount A ≤ hCompCount A4 := hCompCount_anti hA4_sub
    by_cases hr4 : 4 ≤ r
    · left; omega
    · -- `r = 3`!
      have hr_eq3 : r = 3 := by omega
      subst hr_eq3
      by_cases hgood : hCompCount A ≤ Fintype.card V - 3 * (3 - 1)
      · exact Or.inl hgood
      · -- `Fintype.card V - hCompCount A ≤ 5`, forcing Pasch configuration!
        right
        have hA4_eq5 : hCompCount A4 + 5 = Fintype.card V := by omega
        have hA3_eq5 : hCompCount A3 + 5 = Fintype.card V := by
          have := hCompCount_anti (show A3 ⊆ A4 by intro t ht; exact Finset.mem_insert_of_mem ht)
          omega
        have hA2_eq4 : hCompCount A2 + 4 = Fintype.card V := by omega
        -- Step 1: `e₁ ∩ e₂` must be nonempty (otherwise `e₁` and `e₂` are 2 distinct components of `A2`,
        -- forcing `A2 → A3` to drop by 2, contradicting `hA3_eq5`!).
        have hne12 : (e₁ ∩ e₂).Nonempty := by
          by_contra hemp
          have hdisj12 : Disjoint e₁ e₂ :=
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
          -- Every vertex of `e₃` lies in a DISTINCT component of `A2`!
          have hinj3 : Set.InjOn (Quotient.mk (hSetoid A2)) ↑e₃ := by
            intro u hu v hv huv
            have hr2 : hReach A2 u v := Quotient.exact huv
            by_cases hu1 : u ∈ e₁
            · have hv1 : v ∈ e₁ := by
                have hstay : ∀ x y, hReach A2 x y → x ∈ e₁ → y ∈ e₁ := by
                  intro x y hxy hx1
                  induction hxy with
                  | refl => exact hx1
                  | @tail b d _ hbd ih =>
                      rcases hbd with ⟨f, hf, hb, hd⟩
                      simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hf
                      rcases hf with rfl | rfl
                      · exact (Finset.disjoint_left.mp hdisj12 ih hb).elim
                      · exact hd
                exact hstay u v hr2 hu1
              by_contra hne_uv
              have h2p : ({u, v} : Finset V) ⊆ e₃ ∩ e₁ := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
              have := (Finset.card_pair hne_uv).symm.trans_le
                ((Finset.card_le_card h2p).trans (hlin e₃ he₃ e₁ he₁ h13.symm))
              omega
            · by_cases hu2 : u ∈ e₂
              · have hv2 : v ∈ e₂ := by
                  have hstay : ∀ x y, hReach A2 x y → x ∈ e₂ → y ∈ e₂ := by
                    intro x y hxy hx2
                    induction hxy with
                    | refl => exact hx2
                    | @tail b d _ hbd ih =>
                        rcases hbd with ⟨f, hf, hb, hd⟩
                        simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hf
                        rcases hf with rfl | rfl
                        · exact hd
                        · exact (Finset.disjoint_right.mp hdisj12 ih hb).elim
                  exact hstay u v hr2 hu2
                by_contra hne_uv
                have h2p : ({u, v} : Finset V) ⊆ e₃ ∩ e₂ := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
                have := (Finset.card_pair hne_uv).symm.trans_le
                  ((Finset.card_le_card h2p).trans (hlin e₃ he₃ e₂ he₂ h23.symm))
                omega
              · exact hReach_isolated A2 (fun f hf => by
                  simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hf
                  rcases hf with rfl | rfl <;> assumption) hr2
          have hK3 := hCompCount_insert A2 e₃ (Finset.card_pos.mp (by omega))
          rw [Finset.card_image_of_injOn hinj3, hc3] at hK3
          change hCompCount A3 + (3 - 1) = hCompCount A2 at hK3
          omega
        -- Step 2: `|e₃ ∩ (e₂ ∪ e₁)| = 2` (otherwise `A2 → A3` drops by 2!).
        have hcard3_inter : (e₃ ∩ (e₂ ∪ e₁)).card = 2 := by
          have hle2 : (e₃ ∩ (e₂ ∪ e₁)).card ≤ 2 := by
            rw [Finset.inter_union_distrib_left]
            exact (Finset.card_union_le _ _).trans
              (Nat.add_le_add (hlin e₃ he₃ e₂ he₂ h23.symm) (hlin e₃ he₃ e₁ he₁ h13.symm))
          by_contra hne2
          have hle1 : (e₃ ∩ (e₂ ∪ e₁)).card ≤ 1 := by omega
          have h := hCompCount_insert A2 e₃ (Finset.card_pos.mp (by omega))
          have hK := card_image_hSetoid_ge A2 e₃
          have hU : A2.biUnion id = e₂ ∪ e₁ := by simp [A2]
          rw [hU] at hK
          have hsdiff : (e₃ \ (e₂ ∪ e₁)).card = 3 - (e₃ ∩ (e₂ ∪ e₁)).card := by
            rw [Finset.card_sdiff, Finset.inter_comm, hc3]
          by_cases hne3 : (e₃ ∩ (e₂ ∪ e₁)).Nonempty
          · rw [ite_eq_left hne3, hsdiff] at hK
            change hCompCount A3 + _ = hCompCount A2 at h
            omega
          · rw [ite_eq_right hne3, add_zero, hsdiff] at hK
            have : (e₃ ∩ (e₂ ∪ e₁)).card = 0 :=
              Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne3)
            change hCompCount A3 + _ = hCompCount A2 at h
            omega
        -- Extract the 6 vertices `a, b, c, x, y, z` of the linear 3-cycle `{e₁, e₂, e₃}`!
        have h12_c1 : (e₁ ∩ e₂).card = 1 :=
          le_antisymm (hlin e₁ he₁ e₂ he₂ h12) (Finset.card_pos.mpr hne12)
        rcases Finset.card_eq_one.mp h12_c1 with ⟨b, hb_eq⟩
        have hb1 : b ∈ e₁ := (Finset.mem_inter.mp (hb_eq ▸ Finset.mem_singleton_self b)).1
        have hb2 : b ∈ e₂ := (Finset.mem_inter.mp (hb_eq ▸ Finset.mem_singleton_self b)).2
        have h13_c1 : (e₃ ∩ e₁).card = 1 := by
          have hle1 : (e₃ ∩ e₁).card ≤ 1 := hlin e₃ he₃ e₁ he₁ h13.symm
          have hle2 : (e₃ ∩ e₂).card ≤ 1 := hlin e₃ he₃ e₂ he₂ h23.symm
          have hun : (e₃ ∩ (e₂ ∪ e₁)).card ≤ (e₃ ∩ e₂).card + (e₃ ∩ e₁).card := by
            rw [Finset.inter_union_distrib_left]; exact Finset.card_union_le _ _
          omega
        have h23_c1 : (e₃ ∩ e₂).card = 1 := by
          have hle1 : (e₃ ∩ e₁).card ≤ 1 := hlin e₃ he₃ e₁ he₁ h13.symm
          have hle2 : (e₃ ∩ e₂).card ≤ 1 := hlin e₃ he₃ e₂ he₂ h23.symm
          have hun : (e₃ ∩ (e₂ ∪ e₁)).card ≤ (e₃ ∩ e₂).card + (e₃ ∩ e₁).card := by
            rw [Finset.inter_union_distrib_left]; exact Finset.card_union_le _ _
          omega
        rcases Finset.card_eq_one.mp h13_c1 with ⟨a, ha_eq⟩
        rcases Finset.card_eq_one.mp h23_c1 with ⟨c, hc_eq⟩
        have ha3 : a ∈ e₃ := (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
        have ha1 : a ∈ e₁ := (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)).2
        have hc3' : c ∈ e₃ := (Finset.mem_inter.mp (hc_eq ▸ Finset.mem_singleton_self c)).1
        have hc2' : c ∈ e₂ := (Finset.mem_inter.mp (hc_eq ▸ Finset.mem_singleton_self c)).2
        have hac : a ≠ c := by
          intro h; subst h
          have heq_u : e₃ ∩ (e₂ ∪ e₁) = {a} := by
            rw [Finset.inter_union_distrib_left, hc_eq, ha_eq]; simp
          rw [heq_u, Finset.card_singleton] at hcard3_inter; omega
        have hab : a ≠ b := by
          intro h; subst h
          have ha2 : a ∈ e₃ ∩ e₂ := Finset.mem_inter.mpr ⟨ha3, hb2⟩
          exact hac (Finset.mem_singleton.mp (hc_eq ▸ ha2))
        have hbc : b ≠ c := by
          intro h; subst h
          have hb3 : b ∈ e₃ ∩ e₁ := Finset.mem_inter.mpr ⟨hc3', hb1⟩
          exact hab (Finset.mem_singleton.mp (ha_eq ▸ hb3)).symm
        -- Pick the third vertices `x ∈ e₁ \ {a, b}`, `y ∈ e₂ \ {b, c}`, `z ∈ e₃ \ {c, a}`!
        have hex_x : (e₁ \ {a, b}).card = 1 := by
          have hsub : ({a, b} : Finset V) ⊆ e₁ := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc1, Finset.card_pair hab]
        have hex_y : (e₂ \ {b, c}).card = 1 := by
          have hsub : ({b, c} : Finset V) ⊆ e₂ := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc2, Finset.card_pair hbc]
        have hex_z : (e₃ \ {c, a}).card = 1 := by
          have hsub : ({c, a} : Finset V) ⊆ e₃ := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc3, Finset.card_pair hac.symm]
        rcases Finset.card_eq_one.mp hex_x with ⟨x, hx_eq⟩
        rcases Finset.card_eq_one.mp hex_y with ⟨y, hy_eq⟩
        rcases Finset.card_eq_one.mp hex_z with ⟨z, hz_eq⟩
        have hx1 : x ∈ e₁ := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
        have hx_nab : x ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
        have hy2 : y ∈ e₂ := (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).1
        have hy_nbc : y ∉ ({b, c} : Finset V) := (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).2
        have hz3 : z ∈ e₃ := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).1
        have hz_nca : z ∉ ({c, a} : Finset V) := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2
        have he1_eq : e₁ = {a, b, x} := by
          have hsub : ({a, b, x} : Finset V) ⊆ e₁ := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have hxa : x ≠ a := fun h => hx_nab (by simp [h])
          have hxb : x ≠ b := fun h => hx_nab (by simp [h])
          have hc : ({a, b, x} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hxa.symm]), Finset.card_pair hxb.symm]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have he2_eq : e₂ = {b, c, y} := by
          have hsub : ({b, c, y} : Finset V) ⊆ e₂ := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have hyb : y ≠ b := fun h => hy_nbc (by simp [h])
          have hyc : y ≠ c := fun h => hy_nbc (by simp [h])
          have hc : ({b, c, y} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hbc, hyb.symm]), Finset.card_pair hyc.symm]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have he3_eq : e₃ = {c, a, z} := by
          have hsub : ({c, a, z} : Finset V) ⊆ e₃ := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have hzc : z ≠ c := fun h => hz_nca (by simp [h])
          have hza : z ≠ a := fun h => hz_nca (by simp [h])
          have hc : ({c, a, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hac.symm, hzc.symm]), Finset.card_pair hza.symm]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have h6 : ({a, b, c, x, y, z} : Finset V).card = 6 := by
          have hxa : x ≠ a := fun h => hx_nab (by simp [h])
          have hxb : x ≠ b := fun h => hx_nab (by simp [h])
          have hyb : y ≠ b := fun h => hy_nbc (by simp [h])
          have hyc : y ≠ c := fun h => hy_nbc (by simp [h])
          have hzc : z ≠ c := fun h => hz_nca (by simp [h])
          have hza : z ≠ a := fun h => hz_nca (by simp [h])
          have hxc : x ≠ c := fun h => hxb (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨hx1, h ▸ hc2'⟩))
          have hya : y ≠ a := fun h => hyb (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨h ▸ ha1, hy2⟩))
          have hzb : z ≠ b := fun h => hza (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hz3, h ▸ hb1⟩))
          have hxy : x ≠ y := fun h => hxb (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨hx1, h ▸ hy2⟩))
          have hxz : x ≠ z := fun h => hxa (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨h ▸ hz3, hx1⟩))
          have hyz : y ≠ z := fun h => hyc (Finset.mem_singleton.mp (hc_eq ▸ Finset.mem_inter.mpr ⟨h ▸ hz3, hy2⟩))
          rw [Finset.card_insert_of_notMem (by simp [hab, hac, hxa.symm, hya.symm, hza.symm]),
            Finset.card_insert_of_notMem (by simp [hbc, hxb.symm, hyb.symm, hzb.symm]),
            Finset.card_insert_of_notMem (by simp [hxc.symm, hyc.symm, hzc.symm]),
            Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_pair hyz]
        -- Step 3: Every edge `e ∈ A` with `e ∉ A3` MUST be `⊆ U₃ := {a, b, c, x, y, z}` (else drop ≥ 1 -> ≥ 6!),
        -- hence equals `{x, y, z}` by `pasch_unique_fourth_edge`!
        have hU3 : A3.biUnion id = {a, b, c, x, y, z} := by
          simp only [A3, Finset.biUnion_insert, Finset.singleton_biUnion, id_eq,
            he1_eq, he2_eq, he3_eq]
          ext t
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        have hall_eq_xyz : ∀ e ∈ A, e ∉ A3 → e = {x, y, z} := by
          intro e heA hnotA3
          have heH : e ∈ H.edges := hA heA
          have he_sub_U : e ⊆ {a, b, c, x, y, z} := by
            by_contra hnsub
            have hsdiff_pos : 0 < (e \ A3.biUnion id).card := by
              rw [hU3, Finset.card_pos]
              rcases Finset.not_subset.mp hnsub with ⟨w, hwe, hwU⟩
              exact ⟨w, Finset.mem_sdiff.mpr ⟨hwe, hwU⟩⟩
            have hdrop_e := hCompCount_insert A3 e (Finset.card_pos.mp (by rw [H.uniform e heH]; omega))
            have hK_e := card_image_hSetoid_ge A3 e
            have hanti_e : hCompCount A ≤ hCompCount (insert e A3) :=
              hCompCount_anti (Finset.insert_subset heA (fun t ht => hA4_sub (Finset.mem_insert_of_mem ht)))
            by_cases hne_e : (e ∩ A3.biUnion id).Nonempty
            · rw [ite_eq_left hne_e] at hK_e; omega
            · rw [ite_eq_right hne_e, add_zero] at hK_e
              have hdisj_e : e \ A3.biUnion id = e := by
                rw [Finset.sdiff_eq_self_iff_disjoint]
                exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne_e)
              rw [hdisj_e, H.uniform e heH] at hK_e
              omega
          have hne_1 : e ≠ e₁ := fun h => hnotA3 (h ▸ by simp [A3])
          have hne_2 : e ≠ e₂ := fun h => hnotA3 (h ▸ by simp [A3])
          have hne_3 : e ≠ e₃ := fun h => hnotA3 (h ▸ by simp [A3])
          exact pasch_unique_fourth_edge h6 e (H.uniform e heH) he_sub_U
            (he1_eq ▸ hlin e heH e₁ he₁ hne_1)
            (he2_eq ▸ hlin e heH e₂ he₂ hne_2)
            (he3_eq ▸ hlin e heH e₃ he₃ hne_3)
        have he4_eq : e₄ = {x, y, z} := hall_eq_xyz e₄ (hA4_sub (by simp [A4]))
          (by simp [A3, h34.symm, h24.symm, h14.symm])
        have hA_eq_A4 : A = A4 := by
          apply Finset.Subset.antisymm _ hA4_sub
          intro e heA
          by_cases h3 : e ∈ A3
          · exact Finset.mem_insert_of_mem h3
          · rw [hall_eq_xyz e heA h3, ← he4_eq]
            exact Finset.mem_insert_self _ _
        have hA_eq_pasch : A = {{a, b, x}, {b, c, y}, {c, a, z}, {x, y, z}} := by
          rw [hA_eq_A4]
          simp only [A4, he1_eq, he2_eq, he3_eq, he4_eq]
          ext t
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
        refine ⟨rfl, ?_, a, b, c, x, y, z, h6, hA_eq_pasch⟩
        rw [hA_eq_A4, hA4_eq_S4, hS4_card]

/-- Uniqueness of Pasch completion: two Pasch configurations in a linear 3-uniform hypergraph
sharing 3 hyperedges must be identical! -/
lemma pasch_unique_completion {V : Type*} [DecidableEq V]
    (H : UniformHypergraph V 3) (hlin : IsLinear H)
    {A₁ A₂ T : Finset (Finset V)} (hA₁ : A₁ ⊆ H.edges) (hA₂ : A₂ ⊆ H.edges)
    (hp₁ : IsPasch A₁) (hp₂ : IsPasch A₂)
    (hT₁ : T ⊆ A₁) (hT₂ : T ⊆ A₂) (hT3 : T.card = 3) :
    A₁ = A₂ := by
  -- Any 3 edges of a Pasch configuration are a linear 3-cycle whose union is the same 6 vertices!
  rcases hp₁ with ⟨a, b, c, x, y, z, h6, rfl⟩
  let e1 : Finset V := {a, b, x}
  let e2 : Finset V := {b, c, y}
  let e3 : Finset V := {c, a, z}
  let e4 : Finset V := {x, y, z}
  let U : Finset V := {a, b, c, x, y, z}
  obtain ⟨⟨hne_ab, hne_ac, hne_ax, hne_ay, hne_az⟩,
          ⟨hne_bc, hne_bx, hne_by, hne_bz⟩,
          ⟨hne_cx, hne_cy, hne_cz⟩, _, _⟩ := card_six_ne h6
  have h12 : e1 ≠ e2 := fun h => by
    have : a ∈ e2 := h ▸ by simp [e1]
    simp [e2, hne_ab, hne_ac, hne_ay] at this
  have h13 : e1 ≠ e3 := fun h => by
    have : b ∈ e3 := h ▸ by simp [e1]
    simp [e3, hne_ab.symm, hne_bc, hne_bz] at this
  have h14 : e1 ≠ e4 := fun h => by
    have : a ∈ e4 := h ▸ by simp [e1]
    simp [e4, hne_ax, hne_ay, hne_az] at this
  have h23 : e2 ≠ e3 := fun h => by
    have : b ∈ e3 := h ▸ by simp [e2]
    simp [e3, hne_ab.symm, hne_bc, hne_bz] at this
  have h24 : e2 ≠ e4 := fun h => by
    have : b ∈ e4 := h ▸ by simp [e2]
    simp [e4, hne_bx, hne_by, hne_bz] at this
  have h34 : e3 ≠ e4 := fun h => by
    have : c ∈ e4 := h ▸ by simp [e3]
    simp [e4, hne_cx, hne_cy, hne_cz] at this
  have hcard4 : ({e1, e2, e3, e4} : Finset (Finset V)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_pair h34]
  -- Deleting ANY 1 edge of a Pasch configuration leaves all 6 vertices in `T.biUnion id = U`!
  have hT_union : T.biUnion id = U := by
    have hdiff1 : (({e1, e2, e3, e4} : Finset (Finset V)) \ T).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT₁, hcard4, hT3]
    rcases Finset.card_eq_one.mp hdiff1 with ⟨d, hd_eq⟩
    have hd_mem : d ∈ ({e1, e2, e3, e4} : Finset (Finset V)) :=
      (Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)).1
    have hT_eq : T = ({e1, e2, e3, e4} : Finset (Finset V)).erase d := by
      ext f
      by_cases hf : f = d
      · rw [hf]
        have : d ∉ T := (Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)).2
        simp [this]
      · simp only [Finset.mem_erase, hf, ne_eq, not_false_eq_true, true_and]
        constructor
        · exact fun h => hT₁ h
        · intro h
          by_contra hnot
          have : f ∈ ({e1, e2, e3, e4} : Finset (Finset V)) \ T := Finset.mem_sdiff.mpr ⟨h, hnot⟩
          rw [hd_eq, Finset.mem_singleton] at this
          exact hf this
    rw [hT_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
    rcases hd_mem with hd | hd | hd | hd <;> rw [hd]
    · have her : ({e1, e2, e3, e4} : Finset (Finset V)).erase e1 = {e2, e3, e4} :=
        Finset.erase_insert (by simp [h12, h13, h14])
      rw [her]
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq]
      ext t; simp only [e2, e3, e4, U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    · have her : ({e1, e2, e3, e4} : Finset (Finset V)).erase e2 = {e1, e3, e4} := by
        rw [Finset.erase_insert_of_ne h12, Finset.erase_insert (by simp [h23, h24])]
      rw [her]
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq]
      ext t; simp only [e1, e3, e4, U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    · have her : ({e1, e2, e3, e4} : Finset (Finset V)).erase e3 = {e1, e2, e4} := by
        rw [Finset.erase_insert_of_ne h13, Finset.erase_insert_of_ne h23,
          Finset.erase_insert (by simp [h34])]
      rw [her]
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq]
      ext t; simp only [e1, e2, e4, U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    · have her : ({e1, e2, e3, e4} : Finset (Finset V)).erase e4 = {e1, e2, e3} := by
        ext f
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hne rfl).elim
        · rintro (rfl | rfl | rfl)
          · exact ⟨h14, Or.inl rfl⟩
          · exact ⟨h24, Or.inr (Or.inl rfl)⟩
          · exact ⟨h34, Or.inr (Or.inr (Or.inl rfl))⟩
      rw [her]
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq]
      ext t; simp only [e1, e2, e3, U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  -- For `A₂` as well, `A₂` is a Pasch configuration on 6 vertices `U₂` containing `T` (whose union is `U`, card 6)!
  -- Therefore `U₂ = U`, so every edge `e ∈ A₂` is `⊆ U`!
  rcases hp₂ with ⟨a', b', c', x', y', z', h6', rfl⟩
  let U₂ : Finset V := {a', b', c', x', y', z'}
  have hU_sub : U ⊆ U₂ := by
    rw [← hT_union]
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨f, hfT, hvf⟩
    have hf2 := hT₂ hfT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf2
    rcases hf2 with rfl | rfl | rfl | rfl <;>
      simp only [U₂, id_eq, Finset.mem_insert, Finset.mem_singleton] at hvf ⊢ <;>
      rcases hvf with rfl | rfl | rfl <;> simp
  have hU_eq : U = U₂ :=
    Finset.eq_of_subset_of_card_le hU_sub (show U₂.card ≤ U.card by dsimp only [U, U₂]; omega)
  -- Show EVERY `e ∈ A₂` belongs to `{e1, e2, e3, e4}` using `pasch_unique_fourth_edge`!
  have hA2_sub_A1 : ({({a', b', x'} : Finset V), {b', c', y'}, {c', a', z'}, {x', y', z'}} : Finset (Finset V)) ⊆
      {e1, e2, e3, e4} := by
    intro e he2
    by_cases h1 : e = e1
    · rw [h1]; simp
    · by_cases h2 : e = e2
      · rw [h2]; simp
      · by_cases h3 : e = e3
        · rw [h3]; simp
        · have heU : e ⊆ U := by
            rw [hU_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton] at he2
            rcases he2 with rfl | rfl | rfl | rfl <;> intro v hv <;>
              simp only [U₂, Finset.mem_insert, Finset.mem_singleton] at hv ⊢ <;>
              rcases hv with rfl | rfl | rfl <;> simp
          have he4 : e = e4 := pasch_unique_fourth_edge h6 e (H.uniform e (hA₂ he2)) heU
            (hlin e (hA₂ he2) e1 (hA₁ (by simp [e1])) h1)
            (hlin e (hA₂ he2) e2 (hA₁ (by simp [e2])) h2)
            (hlin e (hA₂ he2) e3 (hA₁ (by simp [e3])) h3)
          rw [he4]; simp
  have hcard4' : ({({a', b', x'} : Finset V), {b', c', y'}, {c', a', z'}, {x', y', z'}} : Finset (Finset V)).card = 4 := by
    have hA1_sub_A2 : ({e1, e2, e3, e4} : Finset (Finset V)) ⊆
        {({a', b', x'} : Finset V), {b', c', y'}, {c', a', z'}, {x', y', z'}} := by
      intro e he1
      by_cases h1' : e = {a', b', x'}
      · rw [h1']; simp
      · by_cases h2' : e = {b', c', y'}
        · rw [h2']; simp
        · by_cases h3' : e = {c', a', z'}
          · rw [h3']; simp
          · have heU2 : e ⊆ U₂ := by
              rw [← hU_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton] at he1
              rcases he1 with rfl | rfl | rfl | rfl <;> intro v hv <;>
                simp only [e1, e2, e3, e4, U, Finset.mem_insert, Finset.mem_singleton] at hv ⊢ <;>
                rcases hv with rfl | rfl | rfl <;> simp
            have he4' : e = {x', y', z'} := pasch_unique_fourth_edge h6' e (H.uniform e (hA₁ he1)) heU2
              (hlin e (hA₁ he1) {a', b', x'} (hA₂ (by simp)) h1')
              (hlin e (hA₁ he1) {b', c', y'} (hA₂ (by simp)) h2')
              (hlin e (hA₁ he1) {c', a', z'} (hA₂ (by simp)) h3')
            rw [he4']; simp
    have hle := Finset.card_le_card hA1_sub_A2
    have hge := Finset.card_le_card hA2_sub_A1
    omega
  exact (Finset.eq_of_subset_of_card_le hA2_sub_A1 (by omega)).symm

/-- Reusable 6-vertex fiber counting helper for Pasch configurations and their 3-edge sub-3-cycles. -/
private lemma card_six_vertex_fibers {V : Type*} [Fintype V] [DecidableEq V] {r m : ℕ}
    (H : UniformHypergraph V r) (σ : HCover H m) (B : Finset (Finset V))
    {a b c x y z : V} (h6 : ({a, b, c, x, y, z} : Finset V).card = 6)
    (fb fc fx fy fz : Fin m → Fin m) (P : Fin m → Prop) [DecidablePred P]
    (hforw : ∀ f : V → Fin m, (∀ e ∈ B, HForbidden σ e f) →
      P (f a) ∧ f b = fb (f a) ∧ f c = fc (f a) ∧ f x = fx (f a) ∧ f y = fy (f a) ∧ f z = fz (f a))
    (hback : ∀ (u : Fin m), P u → ∀ f : V → Fin m,
      f a = u → f b = fb u → f c = fc u → f x = fx u → f y = fy u → f z = fz u →
      ∀ e ∈ B, HForbidden σ e f) :
    hN H σ B = (Finset.univ.filter P).card * m ^ (Fintype.card V - 6) := by
  let S : Finset V := {a, b, c, x, y, z}
  obtain ⟨⟨hab, hac, hax, hay, haz⟩, ⟨hbc, hbx, hby, hbz⟩, ⟨hcx, hcy, hcz⟩,
          ⟨hxy, hxz⟩, hyz⟩ := card_six_ne h6
  let eEq : {f : V → Fin m // ∀ e ∈ B, HForbidden σ e f} ≃
      {u : Fin m // P u} × ({v : V // v ∉ S} → Fin m) :=
    { toFun := fun f => (⟨f.1 a, (hforw f.1 f.2).1⟩, fun v => f.1 v.1)
      invFun := fun p =>
        let col : V → Fin m := fun v =>
          if h1 : v = a then p.1.1
          else if h2 : v = b then fb p.1.1
          else if h3 : v = c then fc p.1.1
          else if h4 : v = x then fx p.1.1
          else if h5 : v = y then fy p.1.1
          else if h6' : v = z then fz p.1.1
          else p.2 ⟨v, by simp [S, h1, h2, h3, h4, h5, h6']⟩
        ⟨col, hback p.1.1 p.1.2 col
          (by simp [col])
          (by simp [col, hab.symm])
          (by simp [col, hac.symm, hbc.symm])
          (by simp [col, hax.symm, hbx.symm, hcx.symm])
          (by simp [col, hay.symm, hby.symm, hcy.symm, hxy.symm])
          (by simp [col, haz.symm, hbz.symm, hcz.symm, hxz.symm, hyz.symm])⟩
      left_inv := fun f => by
        obtain ⟨_, hfb, hfc, hfx, hfy, hfz⟩ := hforw f.1 f.2
        apply Subtype.ext; funext v
        dsimp only
        split_ifs with h1 h2 h3 h4 h5 h6'
        · rw [h1]
        · rw [h2, hfb]
        · rw [h3, hfc]
        · rw [h4, hfx]
        · rw [h5, hfy]
        · rw [h6', hfz]
        · rfl
      right_inv := fun ⟨⟨u, hu⟩, g⟩ => by
        apply Prod.ext
        · apply Subtype.ext; simp
        · funext ⟨v, hv⟩
          have h1 : v ≠ a := fun h => hv (by simp [S, h])
          have h2 : v ≠ b := fun h => hv (by simp [S, h])
          have h3 : v ≠ c := fun h => hv (by simp [S, h])
          have h4 : v ≠ x := fun h => hv (by simp [S, h])
          have h5 : v ≠ y := fun h => hv (by simp [S, h])
          have h6' : v ≠ z := fun h => hv (by simp [S, h])
          simp [h1, h2, h3, h4, h5, h6'] }
  unfold hN
  refine (card_eq_card_of_equiv eEq).trans ?_
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_coe, h6]

/-- Exact Pasch 3-set union bound: for any Pasch configuration `A` in a 3-uniform hypergraph `H`
and ANY cover `σ`, the positive Pasch error `(m^c(A) - hN(A))` is cancelled by the negative
contributions of its 3-edge sub-3-cycles `T ∈ A.powersetCard 3`! -/
lemma pasch_cancel_bound {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (H : UniformHypergraph V 3) (σ : HCover H m)
    {A : Finset (Finset V)} (hA : A ⊆ H.edges) (hp : IsPasch A) :
    ((hN H (canonicalCover H m) A : ℤ) - (hN H σ A : ℤ)) ≤
      ∑ T ∈ A.powersetCard 3, ((hN H (canonicalCover H m) T : ℤ) - (hN H σ T : ℤ)) := by
  rcases hp with ⟨a, b, c, x, y, z, h6, rfl⟩
  let e1 : Finset V := {a, b, x}
  let e2 : Finset V := {b, c, y}
  let e3 : Finset V := {c, a, z}
  let e4 : Finset V := {x, y, z}
  let S : Finset V := {a, b, c, x, y, z}
  -- Pairwise distinctness of the 6 vertices `a, b, c, x, y, z` from `S.card = 6`.
  obtain ⟨⟨hab, hac, hax, hay, haz⟩, ⟨hbc, hbx, hby, hbz⟩, ⟨hcx, hcy, hcz⟩,
          _, _⟩ := card_six_ne h6
  -- The 4 edges `e1, e2, e3, e4` are pairwise distinct.
  have he12 : e1 ≠ e2 := fun h => by
    have : a ∈ e2 := h ▸ by simp [e1]
    simp [e2, hab, hac, hay] at this
  have he13 : e1 ≠ e3 := fun h => by
    have : b ∈ e3 := h ▸ by simp [e1]
    simp [e3, hab.symm, hbc, hbz] at this
  have he14 : e1 ≠ e4 := fun h => by
    have : a ∈ e4 := h ▸ by simp [e1]
    simp [e4, hax, hay, haz] at this
  have he23 : e2 ≠ e3 := fun h => by
    have : b ∈ e3 := h ▸ by simp [e2]
    simp [e3, hab.symm, hbc, hbz] at this
  have he24 : e2 ≠ e4 := fun h => by
    have : b ∈ e4 := h ▸ by simp [e2]
    simp [e4, hbx, hby, hbz] at this
  have he34 : e3 ≠ e4 := fun h => by
    have : c ∈ e4 := h ▸ by simp [e3]
    simp [e4, hcx, hcy, hcz] at this
  -- Define the three 3-edge subsets `T123 = {e1, e2, e3}`, `T124 = {e1, e2, e4}`, `T134 = {e1, e3, e4}`!
  let T123 : Finset (Finset V) := {e1, e2, e3}
  let T124 : Finset (Finset V) := {e1, e2, e4}
  let T134 : Finset (Finset V) := {e1, e3, e4}
  have hT123_mem : T123 ∈ ({e1, e2, e3, e4} : Finset (Finset V)).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨by
      intro t ht; simp only [T123, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl <;> simp, by
      rw [Finset.card_insert_of_notMem (by simp [he12, he13]), Finset.card_pair he23]⟩
  have hT124_mem : T124 ∈ ({e1, e2, e3, e4} : Finset (Finset V)).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨by
      intro t ht; simp only [T124, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl <;> simp, by
      rw [Finset.card_insert_of_notMem (by simp [he12, he14]), Finset.card_pair he24]⟩
  have hT134_mem : T134 ∈ ({e1, e2, e3, e4} : Finset (Finset V)).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨by
      intro t ht; simp only [T134, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl <;> simp, by
      rw [Finset.card_insert_of_notMem (by simp [he13, he14]), Finset.card_pair he34]⟩
  have hT_ne12 : T123 ≠ T124 := fun h => by
    have : e3 ∈ T124 := h ▸ by simp [T123]
    simp [T124, he13.symm, he23.symm, he34] at this
  have hT_ne13 : T123 ≠ T134 := fun h => by
    have : e2 ∈ T134 := h ▸ by simp [T123]
    simp [T134, he12.symm, he23, he24] at this
  have hT_ne23 : T124 ≠ T134 := fun h => by
    have : e2 ∈ T134 := h ▸ by simp [T124]
    simp [T134, he12.symm, he23, he24] at this
  -- Forced colors of `b, x, c, y, z` from color `u : Fin m` at vertex `a`!
  let cb (u : Fin m) : Fin m := (σ.trans e1 b).symm (σ.trans e1 a u)
  let cx (u : Fin m) : Fin m := (σ.trans e1 x).symm (σ.trans e1 a u)
  let cc (u : Fin m) : Fin m := (σ.trans e2 c).symm (σ.trans e2 b (cb u))
  let cy (u : Fin m) : Fin m := (σ.trans e2 y).symm (σ.trans e2 b (cb u))
  let cz (u : Fin m) : Fin m := (σ.trans e3 z).symm (σ.trans e3 a u)
  let cz' (u : Fin m) : Fin m := (σ.trans e4 z).symm (σ.trans e4 x (cx u))
  let cc' (u : Fin m) : Fin m := (σ.trans e3 c).symm (σ.trans e3 a u)
  let cy' (u : Fin m) : Fin m := (σ.trans e4 y).symm (σ.trans e4 x (cx u))
  -- The 3 closure predicates on `u : Fin m`:
  let P123 (u : Fin m) : Prop := σ.trans e3 c (cc u) = σ.trans e3 a u
  let P124 (u : Fin m) : Prop := σ.trans e4 y (cy u) = σ.trans e4 x (cx u)
  let P134 (u : Fin m) : Prop := σ.trans e4 z (cz u) = σ.trans e4 x (cx u)
  have hcount_T123 : hN H σ T123 = (Finset.univ.filter P123).card * m ^ (Fintype.card V - 6) := by
    refine card_six_vertex_fibers H σ T123 h6 cb cc cx cy cz P123 ?_ ?_
    · intro f hf
      obtain ⟨a1, ha1⟩ := hf e1 (by simp [T123])
      obtain ⟨a2, ha2⟩ := hf e2 (by simp [T123])
      obtain ⟨a3, ha3⟩ := hf e3 (by simp [T123])
      have hfb : f b = cb (f a) :=
        (σ.trans e1 b).injective (by simp [cb, ha1 b (by simp [e1]), ha1 a (by simp [e1])])
      have hfx : f x = cx (f a) :=
        (σ.trans e1 x).injective (by simp [cx, ha1 x (by simp [e1]), ha1 a (by simp [e1])])
      have hfc : f c = cc (f a) :=
        (σ.trans e2 c).injective (by simp [cc, ← hfb, ha2 c (by simp [e2]), ha2 b (by simp [e2])])
      have hfy : f y = cy (f a) :=
        (σ.trans e2 y).injective (by simp [cy, ← hfb, ha2 y (by simp [e2]), ha2 b (by simp [e2])])
      have hfz : f z = cz (f a) :=
        (σ.trans e3 z).injective (by simp [cz, ha3 z (by simp [e3]), ha3 a (by simp [e3])])
      exact ⟨by change σ.trans e3 c (cc (f a)) = σ.trans e3 a (f a)
                rw [← hfc, ha3 c (by simp [e3]), ha3 a (by simp [e3])],
             hfb, hfc, hfx, hfy, hfz⟩
    · intro u hu f hfa hfb hfc hfx hfy hfz e he
      simp only [T123, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · refine ⟨σ.trans e1 a u, fun v hv => ?_⟩
        simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [hfa, hfb, hfx, cb, cx]
      · refine ⟨σ.trans e2 b (cb u), fun v hv => ?_⟩
        simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [hfb, hfc, hfy, cc, cy]
      · refine ⟨σ.trans e3 a u, fun v hv => ?_⟩
        simp only [e3, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · rw [hfc]; exact hu
        · rw [hfa]
        · simp [hfz, cz]
  have hcount_T124 : hN H σ T124 = (Finset.univ.filter P124).card * m ^ (Fintype.card V - 6) := by
    refine card_six_vertex_fibers H σ T124 h6 cb cc cx cy cz' P124 ?_ ?_
    · intro f hf
      obtain ⟨a1, ha1⟩ := hf e1 (by simp [T124])
      obtain ⟨a2, ha2⟩ := hf e2 (by simp [T124])
      obtain ⟨a4, ha4⟩ := hf e4 (by simp [T124])
      have hfb : f b = cb (f a) :=
        (σ.trans e1 b).injective (by simp [cb, ha1 b (by simp [e1]), ha1 a (by simp [e1])])
      have hfx : f x = cx (f a) :=
        (σ.trans e1 x).injective (by simp [cx, ha1 x (by simp [e1]), ha1 a (by simp [e1])])
      have hfc : f c = cc (f a) :=
        (σ.trans e2 c).injective (by simp [cc, ← hfb, ha2 c (by simp [e2]), ha2 b (by simp [e2])])
      have hfy : f y = cy (f a) :=
        (σ.trans e2 y).injective (by simp [cy, ← hfb, ha2 y (by simp [e2]), ha2 b (by simp [e2])])
      have hfz : f z = cz' (f a) :=
        (σ.trans e4 z).injective (by simp [cz', ← hfx, ha4 z (by simp [e4]), ha4 x (by simp [e4])])
      exact ⟨by change σ.trans e4 y (cy (f a)) = σ.trans e4 x (cx (f a))
                rw [← hfy, ← hfx, ha4 y (by simp [e4]), ha4 x (by simp [e4])],
             hfb, hfc, hfx, hfy, hfz⟩
    · intro u hu f hfa hfb hfc hfx hfy hfz e he
      simp only [T124, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · refine ⟨σ.trans e1 a u, fun v hv => ?_⟩
        simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [hfa, hfb, hfx, cb, cx]
      · refine ⟨σ.trans e2 b (cb u), fun v hv => ?_⟩
        simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [hfb, hfc, hfy, cc, cy]
      · refine ⟨σ.trans e4 x (cx u), fun v hv => ?_⟩
        simp only [e4, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · rw [hfx]
        · rw [hfy]; exact hu
        · simp [hfz, cz']
  have hcount_T134 : hN H σ T134 = (Finset.univ.filter P134).card * m ^ (Fintype.card V - 6) := by
    refine card_six_vertex_fibers H σ T134 h6 cb cc' cx cy' cz P134 ?_ ?_
    · intro f hf
      obtain ⟨a1, ha1⟩ := hf e1 (by simp [T134])
      obtain ⟨a3, ha3⟩ := hf e3 (by simp [T134])
      obtain ⟨a4, ha4⟩ := hf e4 (by simp [T134])
      have hfb : f b = cb (f a) :=
        (σ.trans e1 b).injective (by simp [cb, ha1 b (by simp [e1]), ha1 a (by simp [e1])])
      have hfx : f x = cx (f a) :=
        (σ.trans e1 x).injective (by simp [cx, ha1 x (by simp [e1]), ha1 a (by simp [e1])])
      have hfc : f c = cc' (f a) :=
        (σ.trans e3 c).injective (by simp [cc', ha3 c (by simp [e3]), ha3 a (by simp [e3])])
      have hfy : f y = cy' (f a) :=
        (σ.trans e4 y).injective (by simp [cy', ← hfx, ha4 y (by simp [e4]), ha4 x (by simp [e4])])
      have hfz : f z = cz (f a) :=
        (σ.trans e3 z).injective (by simp [cz, ha3 z (by simp [e3]), ha3 a (by simp [e3])])
      exact ⟨by change σ.trans e4 z (cz (f a)) = σ.trans e4 x (cx (f a))
                rw [← hfz, ← hfx, ha4 z (by simp [e4]), ha4 x (by simp [e4])],
             hfb, hfc, hfx, hfy, hfz⟩
    · intro u hu f hfa hfb hfc hfx hfy hfz e he
      simp only [T134, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · refine ⟨σ.trans e1 a u, fun v hv => ?_⟩
        simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [hfa, hfb, hfx, cb, cx]
      · refine ⟨σ.trans e3 a u, fun v hv => ?_⟩
        simp only [e3, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [hfa, hfc, hfz, cc', cz]
      · refine ⟨σ.trans e4 x (cx u), fun v hv => ?_⟩
        simp only [e4, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · rw [hfx]
        · simp [hfy, cy']
        · rw [hfz]; exact hu
  have hcount_A : hN H σ {e1, e2, e3, e4} =
      (Finset.univ.filter (fun u => P123 u ∧ P124 u ∧ P134 u)).card * m ^ (Fintype.card V - 6) := by
    refine card_six_vertex_fibers H σ {e1, e2, e3, e4} h6 cb cc cx cy cz
      (fun u => P123 u ∧ P124 u ∧ P134 u) ?_ ?_
    · intro f hf
      obtain ⟨a1, ha1⟩ := hf e1 (by simp)
      obtain ⟨a2, ha2⟩ := hf e2 (by simp)
      obtain ⟨a3, ha3⟩ := hf e3 (by simp)
      obtain ⟨a4, ha4⟩ := hf e4 (by simp)
      have hfb : f b = cb (f a) :=
        (σ.trans e1 b).injective (by simp [cb, ha1 b (by simp [e1]), ha1 a (by simp [e1])])
      have hfx : f x = cx (f a) :=
        (σ.trans e1 x).injective (by simp [cx, ha1 x (by simp [e1]), ha1 a (by simp [e1])])
      have hfc : f c = cc (f a) :=
        (σ.trans e2 c).injective (by simp [cc, ← hfb, ha2 c (by simp [e2]), ha2 b (by simp [e2])])
      have hfy : f y = cy (f a) :=
        (σ.trans e2 y).injective (by simp [cy, ← hfb, ha2 y (by simp [e2]), ha2 b (by simp [e2])])
      have hfz : f z = cz (f a) :=
        (σ.trans e3 z).injective (by simp [cz, ha3 z (by simp [e3]), ha3 a (by simp [e3])])
      refine ⟨⟨?_, ?_, ?_⟩, hfb, hfc, hfx, hfy, hfz⟩
      · change σ.trans e3 c (cc (f a)) = σ.trans e3 a (f a)
        rw [← hfc, ha3 c (by simp [e3]), ha3 a (by simp [e3])]
      · change σ.trans e4 y (cy (f a)) = σ.trans e4 x (cx (f a))
        rw [← hfy, ← hfx, ha4 y (by simp [e4]), ha4 x (by simp [e4])]
      · change σ.trans e4 z (cz (f a)) = σ.trans e4 x (cx (f a))
        rw [← hfz, ← hfx, ha4 z (by simp [e4]), ha4 x (by simp [e4])]
    · intro u hu f hfa hfb hfc hfx hfy hfz e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · refine ⟨σ.trans e1 a u, fun v hv => ?_⟩
        simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [hfa, hfb, hfx, cb, cx]
      · refine ⟨σ.trans e2 b (cb u), fun v hv => ?_⟩
        simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [hfb, hfc, hfy, cc, cy]
      · refine ⟨σ.trans e3 a u, fun v hv => ?_⟩
        simp only [e3, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · rw [hfc]; exact hu.1
        · rw [hfa]
        · simp [hfz, cz]
      · refine ⟨σ.trans e4 x (cx u), fun v hv => ?_⟩
        simp only [e4, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · rw [hfx]
        · rw [hfy]; exact hu.2.1
        · rw [hfz]; exact hu.2.2
  -- Canonical counts of `T123, T124, T134, A` all equal `m * m^(|V| - 6)`!
  have hcanon_eq : ∀ B ∈ ({T123, T124, T134, {e1, e2, e3, e4}} : Finset (Finset (Finset V))),
      hN H (canonicalCover H m) B = m * m ^ (Fintype.card V - 6) := by
    -- Actually, apply `hcount_*` to `canonicalCover H m`, OR compute directly: `S` is 1 component!
    intro B hB
    have hBS : B ⊆ {e1, e2, e3, e4} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact (Finset.mem_powersetCard.mp hT123_mem).1
      · exact (Finset.mem_powersetCard.mp hT124_mem).1
      · exact (Finset.mem_powersetCard.mp hT134_mem).1
      · exact Finset.Subset.refl _
    have hcompB : hCompCount B = (Fintype.card V - 6) + 1 := by
      -- All 6 vertices of `S` are reachable in `B`, and all vertices outside `S` are isolated!
      have hallS : ∀ u ∈ S, hReach B a u := by
        have h1_in : e1 ∈ B := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl | rfl <;> simp [T123, T124, T134]
        have hab' : hReach B a b := Relation.ReflTransGen.single ⟨e1, h1_in, by simp [e1], by simp [e1]⟩
        have hax' : hReach B a x := Relation.ReflTransGen.single ⟨e1, h1_in, by simp [e1], by simp [e1]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with rfl | rfl | rfl | rfl
        · intro u hu; simp [S] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact hab'
          · exact hab'.tail ⟨e2, by simp [T123], by simp [e2], by simp [e2]⟩
          · exact hax'
          · exact hab'.tail ⟨e2, by simp [T123], by simp [e2], by simp [e2]⟩
          · exact Relation.ReflTransGen.single ⟨e3, by simp [T123], by simp [e3], by simp [e3]⟩
        · intro u hu; simp [S] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact hab'
          · exact hab'.tail ⟨e2, by simp [T124], by simp [e2], by simp [e2]⟩
          · exact hax'
          · exact hab'.tail ⟨e2, by simp [T124], by simp [e2], by simp [e2]⟩
          · exact hax'.tail ⟨e4, by simp [T124], by simp [e4], by simp [e4]⟩
        · intro u hu; simp [S] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact hab'
          · exact Relation.ReflTransGen.single ⟨e3, by simp [T134], by simp [e3], by simp [e3]⟩
          · exact hax'
          · exact hax'.tail ⟨e4, by simp [T134], by simp [e4], by simp [e4]⟩
          · exact Relation.ReflTransGen.single ⟨e3, by simp [T134], by simp [e3], by simp [e3]⟩
        · intro u hu; simp [S] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact hab'
          · exact hab'.tail ⟨e2, by simp, by simp [e2], by simp [e2]⟩
          · exact hax'
          · exact hab'.tail ⟨e2, by simp, by simp [e2], by simp [e2]⟩
          · exact Relation.ReflTransGen.single ⟨e3, by simp, by simp [e3], by simp [e3]⟩
      have hreachB : ∀ u v : V, hReach B u v ↔ u = v ∨ (u ∈ S ∧ v ∈ S) := by
        intro u v
        constructor
        · intro h
          induction h with
          | refl => exact Or.inl rfl
          | @tail p q _ hpq ih =>
              rcases hpq with ⟨e, he, hp, hq⟩
              have he_in : e ⊆ S := by
                have he4 := hBS he
                simp only [Finset.mem_insert, Finset.mem_singleton] at he4
                rcases he4 with rfl | rfl | rfl | rfl <;> intro t ht <;>
                  simp only [e1, e2, e3, e4, S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢ <;>
                  rcases ht with rfl | rfl | rfl <;> simp
              rcases ih with rfl | ⟨huS, _⟩
              · exact Or.inr ⟨he_in hp, he_in hq⟩
              · exact Or.inr ⟨huS, he_in hq⟩
        · rintro (rfl | ⟨huS, hvS⟩)
          · exact Relation.ReflTransGen.refl
          · exact (hReach_symm B (hallS u huS)).trans (hallS v hvS)
      let eQB : Quotient (hSetoid B) ≃ Option {v : V // v ∉ S} :=
        { toFun := Quotient.lift (fun v => if hv : v ∈ S then none else some ⟨v, hv⟩) (by
            intro u v huv
            rcases (hreachB u v).mp huv with rfl | ⟨huS, hvS⟩
            · rfl
            · simp [dite_eq_left huS, dite_eq_left hvS])
          invFun := fun o => o.elim (Quotient.mk (hSetoid B) a) (fun v => Quotient.mk (hSetoid B) v.1)
          left_inv := fun q => Quotient.inductionOn q fun v => by
            dsimp only; rw [Quotient.lift_mk]
            by_cases hv : v ∈ S
            · rw [dite_eq_left hv, Option.elim_none]
              exact Quotient.sound ((hreachB a v).mpr (Or.inr ⟨by simp [S], hv⟩))
            · rw [dite_eq_right hv]; rfl
          right_inv := fun o => by
            cases o with
            | none => simp [dite_eq_left (show a ∈ S by simp [S])]
            | some v => simp [dite_eq_right v.2] }
      unfold hCompCount
      refine (card_eq_card_of_equiv eQB).trans ?_
      rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, h6]
    rw [hN_canonical (by omega) H B (hBS.trans hA), hcompB, pow_succ, mul_comm]
  -- Now the 3-set union bound on `Fin m`!
  have hunion : m - (Finset.univ.filter (fun u => P123 u ∧ P124 u ∧ P134 u)).card ≤
      (m - (Finset.univ.filter P123).card) +
        (m - (Finset.univ.filter P124).card) +
        (m - (Finset.univ.filter P134).card) := by
    have hcomp_eq : ∀ (Q : Fin m → Prop) [DecidablePred Q],
        m - (Finset.univ.filter Q).card = (Finset.univ.filter (fun u => ¬ Q u)).card := by
      intro Q _
      have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (p := Q)
      rw [Finset.card_univ, Fintype.card_fin] at hp
      omega
    rw [hcomp_eq (fun u => P123 u ∧ P124 u ∧ P134 u), hcomp_eq P123, hcomp_eq P124, hcomp_eq P134]
    have hsub_u : Finset.univ.filter (fun u => ¬ (P123 u ∧ P124 u ∧ P134 u)) ⊆
        (Finset.univ.filter (fun u => ¬ P123 u) ∪ Finset.univ.filter (fun u => ¬ P124 u)) ∪
          Finset.univ.filter (fun u => ¬ P134 u) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hu ⊢
      by_cases h1 : P123 u
      · by_cases h2 : P124 u
        · exact Or.inr fun h3 => hu ⟨h1, h2, h3⟩
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    exact (Finset.card_le_card hsub_u).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  -- Combine with the sum over `A.powersetCard 3` (all terms are nonnegative!).
  have hnonneg : ∀ T ∈ ({e1, e2, e3, e4} : Finset (Finset V)).powersetCard 3,
      (0 : ℤ) ≤ (hN H (canonicalCover H m) T : ℤ) - (hN H σ T : ℤ) := by
    intro T hT
    have hTsub : T ⊆ H.edges := (Finset.mem_powersetCard.mp hT).1.trans hA
    rw [hN_canonical (by omega) H T hTsub]
    have := hN_le_pow_hCompCount H σ T
    omega
  have hsub3 : ({T123, T124, T134} : Finset (Finset (Finset V))) ⊆
      ({e1, e2, e3, e4} : Finset (Finset V)).powersetCard 3 := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact hT123_mem
    · exact hT124_mem
    · exact hT134_mem
  have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub3
    (fun T hT _ => hnonneg T hT)
  rw [Finset.sum_insert (by simp [hT_ne12, hT_ne13]), Finset.sum_insert (by simp [hT_ne23]),
    Finset.sum_singleton] at hsum_ge
  have h1 := hcanon_eq {e1, e2, e3, e4} (by simp)
  have h2 := hcanon_eq T123 (by simp)
  have h3 := hcanon_eq T124 (by simp)
  have h4 := hcanon_eq T134 (by simp)
  have hle_m : ∀ (Q : Fin m → Prop) [DecidablePred Q], (Finset.univ.filter Q).card ≤ m := fun Q _ =>
    (Finset.card_filter_le _ _).trans (by simp)
  have hNat : m * m ^ (Fintype.card V - 6) -
        (Finset.univ.filter (fun u => P123 u ∧ P124 u ∧ P134 u)).card * m ^ (Fintype.card V - 6) ≤
      (m * m ^ (Fintype.card V - 6) - (Finset.univ.filter P123).card * m ^ (Fintype.card V - 6)) +
      (m * m ^ (Fintype.card V - 6) - (Finset.univ.filter P124).card * m ^ (Fintype.card V - 6)) +
      (m * m ^ (Fintype.card V - 6) - (Finset.univ.filter P134).card * m ^ (Fintype.card V - 6)) := by
    rw [← Nat.sub_mul, ← Nat.sub_mul, ← Nat.sub_mul, ← Nat.sub_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hunion
  have hInt : ((hN H (canonicalCover H m) {e1, e2, e3, e4} : ℤ) - (hN H σ {e1, e2, e3, e4} : ℤ)) ≤
      ((hN H (canonicalCover H m) T123 : ℤ) - (hN H σ T123 : ℤ)) +
      ((hN H (canonicalCover H m) T124 : ℤ) - (hN H σ T124 : ℤ)) +
      ((hN H (canonicalCover H m) T134 : ℤ) - (hN H σ T134 : ℤ)) := by
    rw [h1, h2, h3, h4, hcount_A, hcount_T123, hcount_T124, hcount_T134]
    have hc1 := hle_m (fun u => P123 u ∧ P124 u ∧ P134 u)
    have hc2 := hle_m P123
    have hc3 := hle_m P124
    have hc4 := hle_m P134
    have hm1 := Nat.mul_le_mul_right (m ^ (Fintype.card V - 6)) hc1
    have hm2 := Nat.mul_le_mul_right (m ^ (Fintype.card V - 6)) hc2
    have hm3 := Nat.mul_le_mul_right (m ^ (Fintype.card V - 6)) hc3
    have hm4 := Nat.mul_le_mul_right (m ^ (Fintype.card V - 6)) hc4
    omega
  linarith

/-- **Linear Hypergraph Asymptotic Bound**: for EVERY linear `r`-uniform hypergraph `H` (`r ≥ 2`)
on `n` vertices and EVERY `m : ℕ`,
`P(H, m) - P_DP(H, m) ≤ 2 ^ |E(H)| * m ^ (n - 3(r - 1))`. -/
theorem hypergraph_asymptotic_bound {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) (H : UniformHypergraph V r) (hlin : IsLinear H) (m : ℕ) :
    hChromCount H m - hDpMin H m ≤
      2 ^ H.edges.card * m ^ (Fintype.card V - 3 * (r - 1)) := by
  -- Handle `m = 0`: both counts equal `if Fintype.card V = 0 then 1 else 0`, so difference is `0`.
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : ∀ σ : HCover H 0, hDpCount H σ = hChromCount H 0 := by
      intro σ
      unfold hChromCount hDpCount
      refine card_eq_card_of_equiv' (Equiv.subtypeEquivRight fun c => ?_)
      have hneV : ∀ e ∈ H.edges, False := by
        intro e he
        obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [H.uniform e he]; omega : 0 < e.card)
        exact Fin.elim0 (c v)
      constructor <;> intro _ e he <;> exact (hneV e he).elim
    have hmin_eq : hDpMin H 0 = hChromCount H 0 := by
      apply le_antisymm (hDpMin_le_hChromCount H 0)
      exact le_hDpMin H 0 _ fun σ => (h0 σ).ge
    rw [hmin_eq, Nat.sub_self]; exact Nat.zero_le _
  have hm1 : 1 ≤ m := by omega
  obtain ⟨σ, hσ⟩ := hDpMin_exists_cover H m
  suffices hZ : (hChromCount H m : ℤ) - (hDpCount H σ : ℤ) ≤
      ((2 ^ H.edges.card * m ^ (Fintype.card V - 3 * (r - 1)) : ℕ) : ℤ) by
    rw [hσ] at hZ
    have hle := hDpMin_le_hChromCount H m
    omega
  rw [show hChromCount H m = hDpCount H (canonicalCover H m) from rfl,
    hDpCount_eq_sum_powerset H (canonicalCover H m), hDpCount_eq_sum_powerset H σ,
    ← Finset.sum_sub_distrib]
  let diff : Finset (Finset V) → ℤ := fun A =>
    (-1 : ℤ) ^ A.card * ((hN H (canonicalCover H m) A : ℤ) - (hN H σ A : ℤ))
  have hrw : ∑ A ∈ H.edges.powerset,
      ((-1 : ℤ) ^ A.card * (hN H (canonicalCover H m) A : ℤ) -
        (-1 : ℤ) ^ A.card * (hN H σ A : ℤ)) = ∑ A ∈ H.edges.powerset, diff A :=
    Finset.sum_congr rfl fun A _ => by dsimp only [diff]; ring
  rw [hrw]
  -- Separate Pasch configurations (only possible when `r = 3`) and their 3-edge sub-3-cycles.
  let PaschSets : Finset (Finset (Finset V)) :=
    H.edges.powerset.filter (fun A => r = 3 ∧ A.card = 4 ∧ IsPasch A)
  let PaschSubs : Finset (Finset (Finset V)) :=
    PaschSets.biUnion (fun A => A.powersetCard 3)
  have hPaschSubs_sub : PaschSubs ⊆ H.edges.powerset := by
    intro T hT
    rcases Finset.mem_biUnion.mp hT with ⟨A, hA, hTA⟩
    exact Finset.mem_powerset.mpr
      ((Finset.mem_powersetCard.mp hTA).1.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1))
  have hdisj_PS : Disjoint PaschSets PaschSubs := by
    rw [Finset.disjoint_left]
    intro A hA hAS
    have h4 : A.card = 4 := (Finset.mem_filter.mp hA).2.2.1
    rcases Finset.mem_biUnion.mp hAS with ⟨B, _, hAB⟩
    have h3 : A.card = 3 := (Finset.mem_powersetCard.mp hAB).2
    omega
  let Cancel := PaschSets ∪ PaschSubs
  have hCancel_sub : Cancel ⊆ H.edges.powerset :=
    Finset.union_subset (Finset.filter_subset _ _) hPaschSubs_sub
  let Rest := H.edges.powerset \ Cancel
  have hsplit : ∑ A ∈ H.edges.powerset, diff A =
      (∑ A ∈ Cancel, diff A) + (∑ A ∈ Rest, diff A) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hCancel_sub]
  -- Part A: `∑ A ∈ Cancel, diff A ≤ 0` via pairwise disjoint Pasch cancellation!
  have hCancel_nonpos : ∑ A ∈ Cancel, diff A ≤ 0 := by
    rw [Finset.sum_union hdisj_PS]
    -- Show `PaschSets` has pairwise disjoint `powersetCard 3`!
    have hpair_disj : Set.PairwiseDisjoint (↑PaschSets : Set (Finset (Finset V)))
        (fun A => A.powersetCard 3) := by
      intro A₁ hA₁ A₂ hA₂ hne
      change Disjoint (A₁.powersetCard 3) (A₂.powersetCard 3)
      rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      rcases Finset.mem_filter.mp hA₁ with ⟨hA₁p, hr3, _, hp₁⟩
      rcases Finset.mem_filter.mp hA₂ with ⟨hA₂p, _, _, hp₂⟩
      subst hr3
      exact hne (pasch_unique_completion H hlin
        (Finset.mem_powerset.mp hA₁p) (Finset.mem_powerset.mp hA₂p)
        hp₁ hp₂ (Finset.mem_powersetCard.mp hT₁).1 (Finset.mem_powersetCard.mp hT₂).1
        (Finset.mem_powersetCard.mp hT₁).2)
    rw [Finset.sum_biUnion (fun A₁ h1 A₂ h2 hne => hpair_disj h1 h2 hne), ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun A hA => ?_
    rcases Finset.mem_filter.mp hA with ⟨hAp, hr3, h4, hp⟩
    subst hr3
    have hdiffA : diff A = (hN H (canonicalCover H m) A : ℤ) - (hN H σ A : ℤ) := by
      dsimp only [diff]; rw [h4]; norm_num
    have hdiffT : ∑ T ∈ A.powersetCard 3, diff T =
        -(∑ T ∈ A.powersetCard 3, ((hN H (canonicalCover H m) T : ℤ) - (hN H σ T : ℤ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      dsimp only [diff]
      rw [(Finset.mem_powersetCard.mp hT).2]
      ring
    rw [hdiffA, hdiffT]
    have hcancel := pasch_cancel_bound H σ (Finset.mem_powerset.mp hAp) hp
    linarith
  -- Part B: Every `A ∈ Rest` has `diff A ≤ m ^ (Fintype.card V - 3 * (r - 1))`!
  have hRest_le : ∀ A ∈ Rest,
      diff A ≤ (m : ℤ) ^ (Fintype.card V - 3 * (r - 1)) := by
    intro A hA
    rcases Finset.mem_sdiff.mp hA with ⟨hAp, hnotC⟩
    have hsub : A ⊆ H.edges := Finset.mem_powerset.mp hAp
    by_cases hle2 : A.card ≤ 2
    · have heq := hN_linear_card_le_two hr H hlin σ A hsub hle2
      dsimp only [diff]; rw [heq, sub_self, mul_zero]; positivity
    · by_cases h3 : A.card = 3
      · have hleN : hN H σ A ≤ hN H (canonicalCover H m) A := by
          rw [hN_canonical (by omega) H A hsub]
          exact hN_le_pow_hCompCount H σ A
        have hnonpos : diff A ≤ 0 := by
          dsimp only [diff]
          rw [h3]
          have : (-1 : ℤ) ^ (3 : ℕ) = -1 := by norm_num
          rw [this]
          omega
        exact hnonpos.trans (by positivity)
      · have h4 : 4 ≤ A.card := by omega
        have hnotPasch : ¬ (r = 3 ∧ A.card = 4 ∧ IsPasch A) := fun h =>
          hnotC (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAp, h⟩))
        have hcomp_le : hCompCount A ≤ Fintype.card V - 3 * (r - 1) :=
          (linear_four_compCount_or_pasch hr H hlin A hsub h4).resolve_right hnotPasch
        have hleN : hN H σ A ≤ hN H (canonicalCover H m) A := by
          rw [hN_canonical (by omega) H A hsub]
          exact hN_le_pow_hCompCount H σ A
        have hcanonA : hN H (canonicalCover H m) A = m ^ hCompCount A :=
          hN_canonical (by omega) H A hsub
        have hpow_le : (m : ℤ) ^ hCompCount A ≤ (m : ℤ) ^ (Fintype.card V - 3 * (r - 1)) :=
          pow_le_pow_right₀ (by exact_mod_cast hm1) hcomp_le
        have hdiff_le : diff A ≤ (m : ℤ) ^ hCompCount A := by
          dsimp only [diff]
          rcases Nat.even_or_odd A.card with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk, ← two_mul, pow_mul, show (-1 : ℤ) ^ (2 : ℕ) = 1 by norm_num, one_pow,
              one_mul, hcanonA]
            push_cast; omega
          · rw [hk, pow_add, pow_mul, show (-1 : ℤ) ^ (2 : ℕ) = 1 by norm_num, one_pow,
              one_mul, pow_one]
            have : (0 : ℤ) ≤ (m : ℤ) ^ hCompCount A := by positivity
            omega
        exact hdiff_le.trans hpow_le
  have hRest_sum : ∑ A ∈ Rest, diff A ≤
      ((2 ^ H.edges.card * m ^ (Fintype.card V - 3 * (r - 1)) : ℕ) : ℤ) := by
    calc ∑ A ∈ Rest, diff A
        ≤ ∑ _A ∈ Rest, (m : ℤ) ^ (Fintype.card V - 3 * (r - 1)) := Finset.sum_le_sum hRest_le
      _ = (Rest.card : ℤ) * (m : ℤ) ^ (Fintype.card V - 3 * (r - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ H.edges.card : ℤ) * (m : ℤ) ^ (Fintype.card V - 3 * (r - 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : Rest.card ≤ H.edges.powerset.card := Finset.card_le_card Finset.sdiff_subset
            rw [Finset.card_powerset] at hle
            exact_mod_cast hle
      _ = ((2 ^ H.edges.card * m ^ (Fintype.card V - 3 * (r - 1)) : ℕ) : ℤ) := by push_cast; rfl
  linarith [hsplit, hCancel_nonpos, hRest_sum]

end DPHypergraph
