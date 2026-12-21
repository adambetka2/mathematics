module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-!
# Conway's 99-Graph Problem — Problem Statement and Simple Graph Infrastructure

This module defines the core objects for **ProofAtlas Famous Open Problem #63**
(Conway's 99-graph problem, J. H. Conway 1970s — OPEN):

- `SimpleGraph V`: self-contained undirected loopless simple graph on vertex type `V`, with
  `neighborFinset`, `commonNeighborFinset`, `degree`, `adjMatrix`, `edgeFinset`, `triangleFinset`,
  induced subgraphs `induce`, graph isomorphisms `Iso`, and the automorphism group `Aut G`.
- `IsStronglyRegular G v k lam mu`: explicit combinatorial definition of a strongly regular
  graph `srg(v, k, λ, μ)` on a finite vertex set `V` (cardinality `v`, `k`-regular, every adjacent
  pair has `λ` common neighbors, every distinct non-adjacent pair has `μ` common neighbors).
- `IsConway99 G`: shorthand for `IsStronglyRegular G 99 14 1 2`.
- `Conway99Problem`: existence of a Conway 99-graph on `Fin 99`.

We also establish graph-isomorphism invariance (`IsStronglyRegular.iso_congr`,
`IsConway99.iso_congr`) and transport from any finite vertex type to `Fin 99`
(`conway99Problem_of_isConway99`).
-/

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section SimpleGraphDef

/-- An undirected loopless simple graph on vertex type `V`. -/
@[ext]
structure SimpleGraph (V : Type*) where
  /-- Adjacency relation between vertices. -/
  Adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : ∀ ⦃u v : V⦄, Adj u v → Adj v u
  /-- Adjacency is irreflexive (no self-loops). -/
  loopless : ∀ u : V, ¬ Adj u u

namespace SimpleGraph

variable {V W U : Type*}

lemma adj_comm (G : SimpleGraph V) (u v : V) : G.Adj u v ↔ G.Adj v u :=
  ⟨fun h => G.symm h, fun h => G.symm h⟩

lemma not_adj_self (G : SimpleGraph V) (u : V) : ¬ G.Adj u u :=
  G.loopless u

lemma ne_of_adj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : u ≠ v := by
  rintro rfl
  exact G.loopless u h

/-- Induced subgraph on a predicate / subtype of vertices. -/
def induce (G : SimpleGraph V) (P : V → Prop) : SimpleGraph {v : V // P v} where
  Adj x y := G.Adj x.1 y.1
  symm _ _ h := G.symm h
  loopless x := G.loopless x.1

instance induceDecidableRel (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Prop) :
    DecidableRel (G.induce P).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))

/-- Graph isomorphism between `G` and `H`. -/
structure Iso (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Underlying vertex bijection. -/
  toEquiv : V ≃ W
  /-- Adjacency preservation in both directions. -/
  map_rel_iff' : ∀ {a b : V}, H.Adj (toEquiv a) (toEquiv b) ↔ G.Adj a b

namespace Iso

instance {G : SimpleGraph V} {H : SimpleGraph W} : CoeFun (Iso G H) (fun _ => V → W) where
  coe e := e.toEquiv

@[ext]
lemma ext {G : SimpleGraph V} {H : SimpleGraph W} {e₁ e₂ : Iso G H}
    (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := by
  cases e₁; cases e₂
  simp only [Iso.mk.injEq]
  exact Equiv.ext h

lemma map_rel_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) {a b : V} :
    H.Adj (e a) (e b) ↔ G.Adj a b :=
  e.map_rel_iff'

lemma injective {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) :
    Function.Injective e :=
  e.toEquiv.injective

/-- Identity isomorphism. -/
def refl (G : SimpleGraph V) : Iso G G where
  toEquiv := Equiv.refl V
  map_rel_iff' := Iff.rfl

/-- Inverse isomorphism. -/
def symm {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) : Iso H G where
  toEquiv := e.toEquiv.symm
  map_rel_iff' {a b} := by
    have h := e.map_rel_iff' (a := e.toEquiv.symm a) (b := e.toEquiv.symm b)
    simpa using h.symm

/-- Composition of isomorphisms (`e₂ ∘ e₁`). -/
def trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (e₁ : Iso G H) (e₂ : Iso H K) : Iso G K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_rel_iff' {a b} := by
    simp [Equiv.trans_apply, e₂.map_rel_iff', e₁.map_rel_iff']

@[simp] lemma apply_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) (w : W) :
    e (e.symm w) = w :=
  e.toEquiv.apply_symm_apply w

@[simp] lemma symm_apply_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) (v : V) :
    e.symm (e v) = v :=
  e.toEquiv.symm_apply_apply v

end Iso

/-- Automorphism group of a simple graph `G`. -/
abbrev Aut (G : SimpleGraph V) := Iso G G

instance (G : SimpleGraph V) : Group (Aut G) where
  mul σ τ := τ.trans σ
  one := Iso.refl G
  inv σ := σ.symm
  mul_assoc _ _ _ := Iso.ext fun _ => rfl
  one_mul _ := Iso.ext fun _ => rfl
  mul_one _ := Iso.ext fun _ => rfl
  inv_mul_cancel σ := Iso.ext fun x => σ.symm_apply_apply x

@[simp] lemma Aut.one_apply {G : SimpleGraph V} (x : V) : (1 : Aut G) x = x := rfl
@[simp] lemma Aut.mul_apply {G : SimpleGraph V} (σ τ : Aut G) (x : V) : (σ * τ) x = σ (τ x) := rfl
@[simp] lemma Aut.inv_apply {G : SimpleGraph V} (σ : Aut G) (x : V) :
    (σ⁻¹ : Aut G) x = σ.symm x := rfl

lemma Aut.toEquiv_injective (G : SimpleGraph V) :
    Function.Injective (fun σ : Aut G => σ.toEquiv) := by
  intro σ τ h
  exact Iso.ext fun x => congrArg (fun e : Equiv.Perm V => e x) h

/-- Group homomorphism from `Aut G` into `Equiv.Perm V`. -/
def Aut.toPermHom (G : SimpleGraph V) : Aut G →* Equiv.Perm V where
  toFun σ := σ.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

lemma Aut.toPermHom_injective (G : SimpleGraph V) :
    Function.Injective (Aut.toPermHom G) :=
  Aut.toEquiv_injective G

instance Aut.instMulAction (G : SimpleGraph V) : MulAction (Aut G) V where
  smul σ v := σ v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] lemma Aut.smul_def {G : SimpleGraph V} (σ : Aut G) (v : V) : σ • v = σ v := rfl

lemma Aut.pow_apply {G : SimpleGraph V} (σ : Aut G) (n : ℕ) (v : V) :
    (σ ^ n) v = (σ : V → V)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Aut.mul_apply, ih, Function.iterate_succ_apply']

/-- Finite neighbor set of a vertex `u`. -/
def neighborFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter (G.Adj u)

@[simp] lemma mem_neighborFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} : v ∈ G.neighborFinset u ↔ G.Adj u v := by
  simp [neighborFinset]

lemma not_mem_neighborFinset_self [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : u ∉ G.neighborFinset u := by
  simp [G.not_adj_self]

/-- Degree of a vertex `u` in a finite simple graph. -/
def degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  (G.neighborFinset u).card

/-- Finite set of common neighbors of `u` and `w`. -/
def commonNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u w : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset w

@[simp] lemma mem_commonNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u w x : V} :
    x ∈ G.commonNeighborFinset u w ↔ G.Adj u x ∧ G.Adj w x := by
  simp [commonNeighborFinset]

lemma commonNeighborFinset_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u w : V) :
    G.commonNeighborFinset u w = G.commonNeighborFinset w u :=
  Finset.inter_comm _ _

/-- The adjacency matrix of `G` with entries in a ring/semiring `R`. -/
def adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Zero R] [One R] :
    Matrix V V R :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

@[simp] lemma adjMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*)
    [Zero R] [One R] (u v : V) :
    G.adjMatrix R u v = if G.Adj u v then 1 else 0 := rfl

lemma adjMatrix_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Zero R] [One R] :
    (G.adjMatrix R).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, adjMatrix_apply, G.adj_comm v u]

lemma adjMatrix_diag (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Zero R] [One R]
    (u : V) : G.adjMatrix R u u = 0 := by
  simp [G.not_adj_self]

/-- Unordered edges of `G`, represented as 2-element subsets `{u, v} ⊆ V` with `G.Adj u v`. -/
def edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset V) :=
  (Finset.univ.powersetCard 2).filter (fun e => ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v)

/-- Unordered triangles (`K_3` cliques) of `G`, represented as 3-element subsets `{u, v, w} ⊆ V`
whose elements are pairwise adjacent. -/
def triangleFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset V) :=
  (Finset.univ.powersetCard 3).filter (fun t => ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v)

lemma mem_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {e : Finset V} :
    e ∈ G.edgeFinset ↔ e.card = 2 ∧ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v := by
  simp [edgeFinset, Finset.mem_powersetCard]

lemma pair_mem_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} : ({u, v} : Finset V) ∈ G.edgeFinset ↔ G.Adj u v := by
  rw [mem_edgeFinset]
  constructor
  · rintro ⟨hcard, hadj⟩
    have hne : u ≠ v := by
      intro h; subst h; simp at hcard
    exact hadj u (by simp) v (by simp) hne
  · intro huv
    have hne : u ≠ v := G.ne_of_adj huv
    refine ⟨Finset.card_pair hne, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact huv
    · exact G.symm huv
    · exact (hxy rfl).elim

lemma mem_triangleFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : Finset V} :
    t ∈ G.triangleFinset ↔ t.card = 3 ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v := by
  simp [triangleFinset, Finset.mem_powersetCard]

/-- Transport a graph along an equivalence `e : V ≃ W`. -/
def map (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj u v := G.Adj (e.symm u) (e.symm v)
  symm _ _ h := G.symm h
  loopless u := G.loopless (e.symm u)

instance mapDecidableRel (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W) :
    DecidableRel (G.map e).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj (e.symm u) (e.symm v)))

/-- Canonical isomorphism `G ≃g G.map e`. -/
def mapIso (G : SimpleGraph V) (e : V ≃ W) : Iso G (G.map e) where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [map]

end SimpleGraph

end SimpleGraphDef

section ProblemStatement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Explicit combinatorial definition of a strongly regular graph `srg(v, k, lam, mu)`:
1. `V` has cardinality `v`,
2. every vertex has degree `k`,
3. every adjacent pair `(u, w)` has `lam` common neighbors,
4. every distinct non-adjacent pair `(u, w)` has `mu` common neighbors. -/
def IsStronglyRegular (G : SimpleGraph V) [DecidableRel G.Adj] (v k lam mu : ℕ) : Prop :=
  Fintype.card V = v ∧
  (∀ u : V, G.degree u = k) ∧
  (∀ u w : V, G.Adj u w → (G.commonNeighborFinset u w).card = lam) ∧
  (∀ u w : V, u ≠ w → ¬ G.Adj u w → (G.commonNeighborFinset u w).card = mu)

/-- A graph `G` is a **Conway 99-graph** if it is a strongly regular graph with parameters
`srg(99, 14, 1, 2)`: 99 vertices, 14-regular, every edge lies in a unique triangle (`λ = 1`),
and every non-adjacent pair has exactly 2 common neighbors (`μ = 2`). -/
def IsConway99 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsStronglyRegular G 99 14 1 2

end ProblemStatement

/-- **Conway's 99-Graph Problem** (ProofAtlas Famous Open Problem #63):
Does there exist an undirected simple graph on 99 vertices that is strongly regular with
parameters `(99, 14, 1, 2)`? -/
def Conway99Problem : Prop :=
  ∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), IsConway99 G

section AccessorsAndInvariance

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

lemma IsStronglyRegular.card_eq {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : IsStronglyRegular G v k lam mu) : Fintype.card V = v := h.1

lemma IsStronglyRegular.degree_eq {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : IsStronglyRegular G v k lam mu) (u : V) : G.degree u = k := h.2.1 u

lemma IsStronglyRegular.card_commonNeighborFinset_adj
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : IsStronglyRegular G v k lam mu) {u w : V} (huw : G.Adj u w) :
    (G.commonNeighborFinset u w).card = lam := h.2.2.1 u w huw

lemma IsStronglyRegular.card_commonNeighborFinset_not_adj
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : IsStronglyRegular G v k lam mu) {u w : V} (hne : u ≠ w) (hnot : ¬ G.Adj u w) :
    (G.commonNeighborFinset u w).card = mu := h.2.2.2 u w hne hnot

/-- Strong regularity is invariant under graph isomorphism. -/
theorem IsStronglyRegular.iso_congr {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {v k lam mu : ℕ}
    (e : SimpleGraph.Iso G H) (hG : IsStronglyRegular G v k lam mu) :
    IsStronglyRegular H v k lam mu := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Fintype.card_congr e.toEquiv, hG.card_eq]
  · intro u
    have hdeg : H.degree u = G.degree (e.symm u) := by
      unfold SimpleGraph.degree
      refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx ⊢
        exact e.symm.map_rel_iff.mpr hx
      · intro x₁ _ x₂ _ h
        exact e.symm.injective h
      · intro y hy
        refine ⟨e y, ?_, e.symm_apply_apply y⟩
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        have : H.Adj (e (e.symm u)) (e y) := e.map_rel_iff.mpr hy
        simpa using this
    rw [hdeg, hG.degree_eq]
  · intro u w huw
    have hbij : (H.commonNeighborFinset u w).card =
        (G.commonNeighborFinset (e.symm u) (e.symm w)).card := by
      refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        rw [SimpleGraph.mem_commonNeighborFinset] at hx ⊢
        exact ⟨e.symm.map_rel_iff.mpr hx.1, e.symm.map_rel_iff.mpr hx.2⟩
      · intro x₁ _ x₂ _ h
        exact e.symm.injective h
      · intro y hy
        refine ⟨e y, ?_, e.symm_apply_apply y⟩
        rw [SimpleGraph.mem_commonNeighborFinset] at hy ⊢
        exact ⟨by simpa using e.map_rel_iff.mpr hy.1, by simpa using e.map_rel_iff.mpr hy.2⟩
    rw [hbij]
    exact hG.card_commonNeighborFinset_adj (e.symm.map_rel_iff.mpr huw)
  · intro u w hne hnot
    have hbij : (H.commonNeighborFinset u w).card =
        (G.commonNeighborFinset (e.symm u) (e.symm w)).card := by
      refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        rw [SimpleGraph.mem_commonNeighborFinset] at hx ⊢
        exact ⟨e.symm.map_rel_iff.mpr hx.1, e.symm.map_rel_iff.mpr hx.2⟩
      · intro x₁ _ x₂ _ h
        exact e.symm.injective h
      · intro y hy
        refine ⟨e y, ?_, e.symm_apply_apply y⟩
        rw [SimpleGraph.mem_commonNeighborFinset] at hy ⊢
        exact ⟨by simpa using e.map_rel_iff.mpr hy.1, by simpa using e.map_rel_iff.mpr hy.2⟩
    rw [hbij]
    exact hG.card_commonNeighborFinset_not_adj
      (fun h => hne (e.symm.injective h))
      (fun h => hnot (e.symm.map_rel_iff.mp h))

/-- Being a Conway 99-graph is invariant under graph isomorphism. -/
theorem IsConway99.iso_congr {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : SimpleGraph.Iso G H) (hG : IsConway99 G) : IsConway99 H :=
  IsStronglyRegular.iso_congr e hG

/-- Any Conway 99-graph on an arbitrary finite vertex type yields a witness to `Conway99Problem`. -/
theorem conway99Problem_of_isConway99 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Conway99Problem := by
  let e : V ≃ Fin 99 := Fintype.equivFinOfCardEq hG.card_eq
  exact ⟨G.map e, inferInstance, hG.iso_congr (G.mapIso e)⟩

end AccessorsAndInvariance

end Conway99
