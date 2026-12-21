import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Reed's Conjecture on Chromatic Number (ProofAtlas Open Problem #408)

Self-contained simple graph infrastructure, core graph invariants (`maxDeg`, `cliqueNum`,
`indepNum`, `chi`), the exact integer Reed bound `reedBound G = ⌈(Δ(G) + 1 + ω(G)) / 2⌉`,
the formal statement of Reed's Conjecture (`ReedConjecture`), general greedy coloring along
vertex orderings, walks/connectivity/distances/components, and the immediate high-clique
theorem `ω(G) ≥ Δ(G) → χ(G) ≤ reedBound G`.
-/

namespace ReedBound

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
  loopless : ∀ v : V, ¬ Adj v v

namespace SimpleGraph

variable {V W U : Type*}

lemma adj_comm (G : SimpleGraph V) (u v : V) : G.Adj u v ↔ G.Adj v u :=
  ⟨fun h => G.symm h, fun h => G.symm h⟩

lemma ne_of_adj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : u ≠ v := by
  rintro rfl
  exact G.loopless u h

/-- Empty (edgeless) graph on `V`. -/
def bot : SimpleGraph V where
  Adj _ _ := False
  symm _ _ h := h
  loopless _ h := h

/-- Complete graph on `V`. -/
def top : SimpleGraph V where
  Adj u v := u ≠ v
  symm _ _ h := h.symm
  loopless _ h := h rfl

instance : Bot (SimpleGraph V) := ⟨bot⟩
instance : Top (SimpleGraph V) := ⟨top⟩

@[simp] lemma bot_adj (u v : V) : (⊥ : SimpleGraph V).Adj u v ↔ False := Iff.rfl
@[simp] lemma top_adj (u v : V) : (⊤ : SimpleGraph V).Adj u v ↔ u ≠ v := Iff.rfl

instance [DecidableEq V] : DecidableRel (⊥ : SimpleGraph V).Adj := fun _ _ => isFalse id
instance [DecidableEq V] : DecidableRel (⊤ : SimpleGraph V).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v))

/-- Complement graph `Gᶜ`. -/
def compl (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ G.Adj u v
  symm _ _ h := ⟨h.1.symm, fun hadj => h.2 (G.symm hadj)⟩
  loopless _ h := h.1 rfl

instance : Compl (SimpleGraph V) := ⟨compl⟩

@[simp] lemma compl_adj (G : SimpleGraph V) (u v : V) :
    Gᶜ.Adj u v ↔ u ≠ v ∧ ¬ G.Adj u v := Iff.rfl

@[simp] lemma compl_compl (G : SimpleGraph V) : Gᶜᶜ = G := by
  ext u v
  simp only [compl_adj]
  constructor
  · rintro ⟨hne, h⟩
    by_contra hna
    exact h ⟨hne, hna⟩
  · intro huv
    exact ⟨G.ne_of_adj huv, fun h => h.2 huv⟩

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel Gᶜ.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))

/-- Subgraph ordering `G ≤ H`. -/
instance : LE (SimpleGraph V) := ⟨fun G H => ∀ ⦃u v : V⦄, G.Adj u v → H.Adj u v⟩

lemma le_def {G H : SimpleGraph V} : G ≤ H ↔ ∀ ⦃u v : V⦄, G.Adj u v → H.Adj u v := Iff.rfl

/-- Induced subgraph on a predicate `P : V → Prop`. -/
def induce (G : SimpleGraph V) (P : V → Prop) : SimpleGraph {v : V // P v} where
  Adj x y := G.Adj x.1 y.1
  symm _ _ h := G.symm h
  loopless x := G.loopless x.1

@[simp] lemma induce_adj (G : SimpleGraph V) (P : V → Prop) (x y : {v : V // P v}) :
    (G.induce P).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

instance induceDecidableRel (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Prop) :
    DecidableRel (G.induce P).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))

/-- Graph homomorphism `G →g H`. -/
structure Hom (G : SimpleGraph V) (H : SimpleGraph W) where
  toFun : V → W
  map_adj : ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (toFun u) (toFun v)

instance {G : SimpleGraph V} {H : SimpleGraph W} : CoeFun (Hom G H) (fun _ => V → W) :=
  ⟨Hom.toFun⟩

def Hom.ofLE {G H : SimpleGraph V} (h : G ≤ H) : Hom G H :=
  ⟨id, fun _ _ huv => h huv⟩

def Hom.induce (G : SimpleGraph V) (P : V → Prop) : Hom (G.induce P) G :=
  ⟨Subtype.val, fun _ _ h => h⟩

/-- Graph isomorphism `G ≃g H`. -/
structure Iso (G : SimpleGraph V) (H : SimpleGraph W) where
  toEquiv : V ≃ W
  map_rel_iff' : ∀ {u v : V}, H.Adj (toEquiv u) (toEquiv v) ↔ G.Adj u v

instance {G : SimpleGraph V} {H : SimpleGraph W} : CoeFun (Iso G H) (fun _ => V → W) :=
  ⟨fun e => e.toEquiv⟩

def Iso.symm {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) : Iso H G where
  toEquiv := e.toEquiv.symm
  map_rel_iff' := by
    intro a b
    have h := e.map_rel_iff' (u := e.toEquiv.symm a) (v := e.toEquiv.symm b)
    simpa using h.symm

def Iso.toHom {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) : Hom G H where
  toFun := e.toEquiv
  map_adj _ _ h := e.map_rel_iff'.mpr h

/-- Transport a graph along an equivalence `V ≃ W`. -/
def mapEquiv (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj a b := G.Adj (e.symm a) (e.symm b)
  symm _ _ h := G.symm h
  loopless a := G.loopless (e.symm a)

def isoMapEquiv (G : SimpleGraph V) (e : V ≃ W) : Iso G (G.mapEquiv e) where
  toEquiv := e
  map_rel_iff' := by intro u v; simp [mapEquiv]

/-! ### Neighborhoods and degrees -/

/-- Finset of neighbors of `v` in `G`. -/
def neighborFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun w => G.Adj v w)

@[simp] lemma mem_neighborFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v w : V) :
    w ∈ G.neighborFinset v ↔ G.Adj v w := by
  simp [neighborFinset]

/-- Degree of `v` in `G`. -/
def degree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : ℕ :=
  (G.neighborFinset v).card

lemma card_neighborFinset_eq_degree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    (G.neighborFinset v).card = G.degree v := rfl

lemma degree_le_of_le {G H : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) (v : V) : G.degree v ≤ H.degree v := by
  apply Finset.card_le_card
  intro w hw
  rw [mem_neighborFinset] at hw ⊢
  exact h hw

lemma degree_iso {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : Iso G H) (v : V) :
    G.degree v = H.degree (e v) := by
  unfold degree
  refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact e.map_rel_iff'.mpr hw
  · intro a _ b _ hab
    exact e.toEquiv.injective hab
  · intro w hw
    rw [mem_neighborFinset] at hw
    refine ⟨e.toEquiv.symm w, ?_, e.toEquiv.apply_symm_apply w⟩
    rw [mem_neighborFinset]
    exact e.map_rel_iff'.mp (by simpa using hw)

lemma degree_induce_le (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : V → Prop) [Fintype {v : V // P v}] (x : {v : V // P v}) :
    (G.induce P).degree x ≤ G.degree x.1 := by
  unfold degree
  have hsub : ((G.induce P).neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
    intro w hw
    rw [Finset.mem_image] at hw
    rcases hw with ⟨y, hy, rfl⟩
    rw [mem_neighborFinset] at hy ⊢
    exact hy
  calc ((G.induce P).neighborFinset x).card
      = (((G.induce P).neighborFinset x).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborFinset x.1).card := Finset.card_le_card hsub

lemma degree_compl (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    G.degree v + Gᶜ.degree v + 1 = Fintype.card V := by
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_neighborFinset] at hw1 hw2
    exact hw2.2 hw1
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact (G.ne_of_adj h).symm
      · exact hne.symm
    · intro hne
      by_cases h : G.Adj v w
      · exact Or.inl h
      · exact Or.inr ⟨hne.symm, h⟩
  have hcard : (G.neighborFinset v ∪ Gᶜ.neighborFinset v).card = Fintype.card V - 1 := by
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  unfold degree
  omega

/-! ### Cliques and independent sets -/

/-- A subset `s : Set V` is a clique if every two distinct vertices in `s` are adjacent. -/
def IsClique (G : SimpleGraph V) (s : Set V) : Prop :=
  s.Pairwise G.Adj

/-- A subset `s : Set V` is an independent set if no two vertices in `s` are adjacent. -/
def IsIndepSet (G : SimpleGraph V) (s : Set V) : Prop :=
  s.Pairwise (fun u v => ¬ G.Adj u v)

@[simp] lemma isClique_empty (G : SimpleGraph V) : G.IsClique ∅ := Set.pairwise_empty _
@[simp] lemma isIndepSet_empty (G : SimpleGraph V) : G.IsIndepSet ∅ := Set.pairwise_empty _
@[simp] lemma isClique_singleton (G : SimpleGraph V) (v : V) : G.IsClique {v} := Set.pairwise_singleton _ _
@[simp] lemma isIndepSet_singleton (G : SimpleGraph V) (v : V) : G.IsIndepSet {v} := Set.pairwise_singleton _ _

@[simp] lemma isClique_compl (G : SimpleGraph V) (s : Set V) :
    Gᶜ.IsClique s ↔ G.IsIndepSet s := by
  constructor
  · intro h u hu v hv hne
    exact (h hu hv hne).2
  · intro h u hu v hv hne
    exact ⟨hne, h hu hv hne⟩

@[simp] lemma isIndepSet_compl (G : SimpleGraph V) (s : Set V) :
    Gᶜ.IsIndepSet s ↔ G.IsClique s := by
  simpa using (isClique_compl Gᶜ s).symm

lemma IsClique.mono {G H : SimpleGraph V} (h : G ≤ H) {s : Set V} (hs : G.IsClique s) :
    H.IsClique s := fun _ hu _ hv hne => h (hs hu hv hne)

lemma IsClique.subset {G : SimpleGraph V} {s t : Set V} (hts : t ⊆ s) (hs : G.IsClique s) :
    G.IsClique t := Set.Pairwise.mono hts hs

lemma IsIndepSet.subset {G : SimpleGraph V} {s t : Set V} (hts : t ⊆ s) (hs : G.IsIndepSet s) :
    G.IsIndepSet t := Set.Pairwise.mono hts hs

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    Decidable (G.IsClique (s : Set V)) :=
  decidable_of_iff (∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) (by
    simp only [IsClique, Set.Pairwise, Finset.mem_coe])

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    Decidable (G.IsIndepSet (s : Set V)) :=
  decidable_of_iff (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ G.Adj u v) (by
    simp only [IsIndepSet, Set.Pairwise, Finset.mem_coe])

/-! ### Proper colorings -/

/-- A proper `α`-coloring of `G`. -/
structure Coloring (G : SimpleGraph V) (α : Type*) where
  toFun : V → α
  valid : ∀ ⦃u v : V⦄, G.Adj u v → toFun u ≠ toFun v

instance {G : SimpleGraph V} {α : Type*} : CoeFun (G.Coloring α) (fun _ => V → α) :=
  ⟨Coloring.toFun⟩

/-- `G` is `k`-colorable if there exists a proper coloring of `G` with `Fin k`. -/
def Colorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty (G.Coloring (Fin k))

lemma Colorable.mono {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m) (hk : G.Colorable k) :
    G.Colorable m := by
  obtain ⟨c⟩ := hk
  refine ⟨⟨fun v => Fin.castLE hkm (c v), ?_⟩⟩
  intro u v huv heq
  exact c.valid huv (Fin.castLE_injective hkm heq)

lemma Colorable.of_hom {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (f : Hom G H) (hk : H.Colorable k) : G.Colorable k := by
  obtain ⟨c⟩ := hk
  exact ⟨⟨fun v => c (f v), fun _ _ huv => c.valid (f.map_adj huv)⟩⟩

lemma colorable_of_fintype (G : SimpleGraph V) [Fintype V] : G.Colorable (Fintype.card V) := by
  let e := Fintype.equivFin V
  exact ⟨⟨e, fun _ _ huv heq => G.ne_of_adj huv (e.injective heq)⟩⟩

lemma colorable_zero_iff (G : SimpleGraph V) : G.Colorable 0 ↔ IsEmpty V := by
  constructor
  · rintro ⟨c⟩
    exact ⟨fun v => Fin.elim0 (c v)⟩
  · intro h
    exact ⟨⟨fun v => (h.false v).elim, fun u _ _ => (h.false u).elim⟩⟩

lemma colorable_one_iff (G : SimpleGraph V) : G.Colorable 1 ↔ G = ⊥ := by
  constructor
  · rintro ⟨c⟩
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    exact c.valid huv (Subsingleton.elim _ _)
  · rintro rfl
    exact ⟨⟨fun _ => 0, fun _ _ h => h.elim⟩⟩

/-! ### Walks, reachability, connectivity, distances, and connected components -/

/-- A walk in `G` from `u` to `v`. -/
inductive Walk (G : SimpleGraph V) : V → V → Type _ where
  | nil {u : V} : Walk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) : Walk G u w

namespace Walk

def length {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, nil => 0
  | _, _, cons _ p => p.length + 1

def append {G : SimpleGraph V} : ∀ {u v w : V}, G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, nil, q => q
  | _, _, _, cons h p, q => cons h (p.append q)

lemma length_append {G : SimpleGraph V} {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append, length]
  | cons _ _ ih => simp [append, length, ih]; omega

def reverseAux {G : SimpleGraph V} : ∀ {u v w : V}, G.Walk u v → G.Walk u w → G.Walk v w
  | _, _, _, nil, acc => acc
  | _, _, _, cons h p, acc => p.reverseAux (cons (G.symm h) acc)

def reverse {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : G.Walk v u :=
  p.reverseAux nil

lemma length_reverseAux {G : SimpleGraph V} {u v w : V} (p : G.Walk u v) (acc : G.Walk u w) :
    (p.reverseAux acc).length = p.length + acc.length := by
  induction p generalizing w with
  | nil => simp [reverseAux, length]
  | cons h p ih =>
    simp only [reverseAux, length, ih]
    omega

lemma length_reverse {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.reverse.length = p.length := by
  simp [reverse, length_reverseAux, length]

/-- List of vertices visited by a walk. -/
def support {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → List V
  | u, _, nil => [u]
  | u, _, cons _ p => u :: p.support

lemma start_mem_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : u ∈ p.support := by
  cases p <;> simp [support]

lemma end_mem_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : v ∈ p.support := by
  induction p with
  | nil => simp [support]
  | cons _ _ ih => simp [support, ih]

/-- Map a walk along a graph homomorphism. -/
def map {G : SimpleGraph V} {H : SimpleGraph W} (f : Hom G H) :
    ∀ {u v : V}, G.Walk u v → H.Walk (f u) (f v)
  | _, _, nil => nil
  | _, _, cons h p => cons (f.map_adj h) (p.map f)

lemma length_map {G : SimpleGraph V} {H : SimpleGraph W} (f : Hom G H)
    {u v : V} (p : G.Walk u v) : (p.map f).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [map, length, ih]

/-- Lift a walk in `G` to `G.induce P` when all vertices of the walk satisfy `P`. -/
def liftInduce {G : SimpleGraph V} {P : V → Prop} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, P x),
      (G.induce P).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩
  | _, _, nil, _ => nil
  | u, _, cons (v := v) h p, hp =>
    let hu : P u := hp u (List.mem_cons_self)
    let hv : P v := hp v (List.mem_cons_of_mem u p.start_mem_support)
    cons (show (G.induce P).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)
      (p.liftInduce (fun x hx => hp x (List.mem_cons_of_mem u hx)))

end Walk

/-- Reachability: existence of a walk from `u` to `v`. -/
def Reachable (G : SimpleGraph V) (u v : V) : Prop :=
  Nonempty (G.Walk u v)

lemma Reachable.refl (G : SimpleGraph V) (u : V) : G.Reachable u u := ⟨Walk.nil⟩

lemma Reachable.symm {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) : G.Reachable v u :=
  ⟨h.some.reverse⟩

lemma Reachable.trans {G : SimpleGraph V} {u v w : V}
    (h1 : G.Reachable u v) (h2 : G.Reachable v w) : G.Reachable u w :=
  ⟨h1.some.append h2.some⟩

lemma reachable_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.Reachable u v :=
  ⟨Walk.cons h Walk.nil⟩

lemma Reachable.map {G : SimpleGraph V} {H : SimpleGraph W} (f : Hom G H)
    {u v : V} (h : G.Reachable u v) : H.Reachable (f u) (f v) :=
  ⟨h.some.map f⟩

/-- A graph is connected if it is nonempty and every pair of vertices is reachable. -/
structure Connected (G : SimpleGraph V) : Prop where
  nonempty : Nonempty V
  preconnected : ∀ u v : V, G.Reachable u v

/-- Shortest-path distance between `u` and `v` (returns `0` if not reachable). -/
noncomputable def dist (G : SimpleGraph V) (u v : V) : ℕ := by
  classical
  exact if h : G.Reachable u v then
    Nat.find (⟨h.some.length, ⟨h.some, rfl⟩⟩ : ∃ n, ∃ p : G.Walk u v, p.length = n)
  else 0

lemma dist_le_length {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    G.dist u v ≤ p.length := by
  classical
  have hr : G.Reachable u v := ⟨p⟩
  simp only [dist, hr, ↓reduceDIte]
  exact Nat.find_min' _ ⟨p, rfl⟩

lemma exists_walk_length_eq_dist {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.length = G.dist u v := by
  classical
  simp only [dist, hr, ↓reduceDIte]
  exact Nat.find_spec (⟨hr.some.length, ⟨hr.some, rfl⟩⟩ : ∃ n, ∃ p : G.Walk u v, p.length = n)

lemma dist_self (G : SimpleGraph V) (u : V) : G.dist u u = 0 :=
  Nat.eq_zero_of_le_zero (dist_le_length (Walk.nil : G.Walk u u))

lemma dist_eq_zero_iff {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v) :
    G.dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_length_eq_dist hr
    rw [h] at hp
    cases p with
    | nil => rfl
    | cons _ _ => simp [Walk.length] at hp
  · rintro rfl; exact dist_self G u

lemma dist_comm (G : SimpleGraph V) (u v : V) : G.dist u v = G.dist v u := by
  by_cases hr : G.Reachable u v
  · apply le_antisymm
    · obtain ⟨p, hp⟩ := exists_walk_length_eq_dist hr.symm
      calc G.dist u v ≤ p.reverse.length := dist_le_length p.reverse
        _ = p.length := p.length_reverse
        _ = G.dist v u := hp
    · obtain ⟨p, hp⟩ := exists_walk_length_eq_dist hr
      calc G.dist v u ≤ p.reverse.length := dist_le_length p.reverse
        _ = p.length := p.length_reverse
        _ = G.dist u v := hp
  · have hr' : ¬ G.Reachable v u := fun h => hr h.symm
    classical
    simp [dist, hr, hr']

/-- Every vertex `v ≠ r` reachable from `r` has a neighbor `w` strictly closer to `r`. -/
lemma exists_adj_dist_lt {G : SimpleGraph V} {r v : V} (hr : G.Reachable r v) (hne : v ≠ r) :
    ∃ w : V, G.Adj v w ∧ G.dist r w < G.dist r v := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_dist hr.symm
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ hadj q =>
    refine ⟨w, hadj, ?_⟩
    have hq : G.dist r w ≤ q.length := by
      rw [dist_comm]
      exact dist_le_length q
    have hlen : (Walk.cons hadj q).length = q.length + 1 := rfl
    rw [G.dist_comm r v, ← hp, hlen]
    omega

/-- Setoid of reachability for connected components. -/
def reachableSetoid (G : SimpleGraph V) : Setoid V where
  r := G.Reachable
  iseqv := ⟨Reachable.refl G, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Connected components of `G`. -/
def ConnectedComponent (G : SimpleGraph V) := Quotient G.reachableSetoid

def connectedComponentMk (G : SimpleGraph V) (v : V) : G.ConnectedComponent :=
  Quotient.mk G.reachableSetoid v

lemma connectedComponentMk_eq_iff {G : SimpleGraph V} {u v : V} :
    G.connectedComponentMk u = G.connectedComponentMk v ↔ G.Reachable u v :=
  Quotient.eq (r := G.reachableSetoid)

/-- Support predicate of a connected component. -/
def ConnectedComponent.supp {G : SimpleGraph V} (c : G.ConnectedComponent) : V → Prop :=
  fun v => G.connectedComponentMk v = c

/-- Induced simple graph on a connected component. -/
def ConnectedComponent.toSimpleGraph {G : SimpleGraph V} (c : G.ConnectedComponent) :
    SimpleGraph {v : V // c.supp v} :=
  G.induce c.supp

instance ConnectedComponent.decidableRel {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.ConnectedComponent) : DecidableRel c.toSimpleGraph.Adj :=
  G.induceDecidableRel c.supp

lemma ConnectedComponent.connected {G : SimpleGraph V} (c : G.ConnectedComponent) :
    c.toSimpleGraph.Connected := by
  obtain ⟨v₀, rfl⟩ := Quotient.exists_rep c
  refine ⟨⟨⟨v₀, rfl⟩⟩, fun x y => ?_⟩
  have hxy : G.Reachable x.1 y.1 := by
    have hx : G.Reachable x.1 v₀ := connectedComponentMk_eq_iff.mp x.2
    have hy : G.Reachable y.1 v₀ := connectedComponentMk_eq_iff.mp y.2
    exact hx.trans hy.symm
  obtain ⟨p⟩ := hxy
  have hsupp : ∀ z ∈ p.support, G.connectedComponentMk z = G.connectedComponentMk v₀ := by
    intro z hz
    suffices ∀ {a b : V} (q : G.Walk a b),
        G.connectedComponentMk a = G.connectedComponentMk v₀ →
        ∀ w ∈ q.support, G.connectedComponentMk w = G.connectedComponentMk v₀ from
      this p x.2 z hz
    intro a b q
    induction q with
    | nil => intro ha w hw; simp [Walk.support] at hw; subst hw; exact ha
    | cons hadj _ ih =>
      intro ha w hw
      simp only [Walk.support, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ha
      · exact ih (by rw [← ha]; exact connectedComponentMk_eq_iff.mpr (reachable_of_adj (G.symm hadj))) w hw
  exact ⟨p.liftInduce hsupp⟩

lemma colorable_iff_forall_component (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k ↔ ∀ c : G.ConnectedComponent, c.toSimpleGraph.Colorable k := by
  constructor
  · intro hk c
    exact hk.of_hom (Hom.induce G c.supp)
  · intro hall
    let cols : ∀ c : G.ConnectedComponent, c.toSimpleGraph.Coloring (Fin k) :=
      fun c => Classical.choice (hall c)
    refine ⟨⟨fun v => cols (G.connectedComponentMk v) ⟨v, rfl⟩, ?_⟩⟩
    intro u v huv
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
      connectedComponentMk_eq_iff.mpr (reachable_of_adj huv)
    have hEq : ∀ (c₁ c₂ : G.ConnectedComponent) (hc : c₁ = c₂) (hu : c₁.supp u),
        cols c₁ ⟨u, hu⟩ = cols c₂ ⟨u, hc ▸ hu⟩ := by
      rintro c₁ _ rfl _; rfl
    rw [hEq (G.connectedComponentMk u) (G.connectedComponentMk v) hcomp rfl]
    exact (cols (G.connectedComponentMk v)).valid (u := ⟨u, hcomp⟩) (v := ⟨v, rfl⟩) huv

end SimpleGraph

section Definitions

variable {V : Type*} [Fintype V]

/-- Maximum vertex degree `Δ(G)` of a finite simple graph. -/
def maxDeg (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun v => G.degree v)

/-- Clique number `ω(G)`: maximum cardinality of a clique in `G`. -/
def cliqueNum [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun s : Finset V => G.IsClique (s : Set V))).sup Finset.card

/-- Independence number `α(G)`: maximum cardinality of an independent set in `G`. -/
def indepNum [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun s : Finset V => G.IsIndepSet (s : Set V))).sup Finset.card

/-- Chromatic number `χ(G)`: minimum `k` such that `Nonempty (G.Coloring (Fin k))`. -/
noncomputable def chi (G : SimpleGraph V) : ℕ :=
  letI := Classical.decPred G.Colorable
  Nat.find (⟨Fintype.card V, G.colorable_of_fintype⟩ : ∃ k, G.Colorable k)

/-- Reed's conjectured upper bound `⌈(Δ(G) + 1 + ω(G)) / 2⌉` as exact integer ceiling. -/
def reedBound [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (maxDeg G + 1 + cliqueNum G + 1) / 2

end Definitions

/-- **Reed's Conjecture (1998)** (ProofAtlas Open Problem #408):
Every finite simple graph `G` satisfies `χ(G) ≤ ⌈(Δ(G) + 1 + ω(G)) / 2⌉`. -/
def ReedConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], chi G ≤ reedBound G

section ChiProperties

variable {V W : Type*} [Fintype V] [Fintype W]

theorem colorable_chi (G : SimpleGraph V) : G.Colorable (chi G) := by
  classical
  unfold chi
  exact Nat.find_spec (⟨Fintype.card V, G.colorable_of_fintype⟩ : ∃ k, G.Colorable k)

theorem chi_le_iff (G : SimpleGraph V) (k : ℕ) : chi G ≤ k ↔ G.Colorable k := by
  classical
  constructor
  · intro hk
    exact (colorable_chi G).mono hk
  · intro hk
    unfold chi
    exact Nat.find_min' _ hk

theorem le_chi_of_not_colorable {G : SimpleGraph V} {k : ℕ} (h : ¬ G.Colorable k) :
    k + 1 ≤ chi G := by
  by_contra hlt
  push Not at hlt
  exact h ((chi_le_iff G k).mp (by omega))

theorem chi_eq_zero_iff (G : SimpleGraph V) : chi G = 0 ↔ IsEmpty V := by
  rw [← Nat.le_zero, chi_le_iff, SimpleGraph.colorable_zero_iff]

theorem chi_le_of_hom {G : SimpleGraph V} {H : SimpleGraph W} (f : SimpleGraph.Hom G H) :
    chi G ≤ chi H :=
  (chi_le_iff G (chi H)).mpr ((colorable_chi H).of_hom f)

theorem chi_mono {G H : SimpleGraph V} (h : G ≤ H) : chi G ≤ chi H :=
  chi_le_of_hom (SimpleGraph.Hom.ofLE h)

theorem chi_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : SimpleGraph.Iso G H) :
    chi G = chi H :=
  le_antisymm (chi_le_of_hom e.toHom) (chi_le_of_hom e.symm.toHom)

theorem chi_le_of_forall_component (G : SimpleGraph V) (k : ℕ)
    (h : ∀ c : G.ConnectedComponent,
      letI := Classical.decPred c.supp
      chi c.toSimpleGraph ≤ k) : chi G ≤ k := by
  rw [chi_le_iff, G.colorable_iff_forall_component]
  intro c
  let _ := Classical.decPred c.supp
  have hc := h c
  rw [chi_le_iff] at hc
  exact hc

end ChiProperties

section MaxDegProperties

variable {V W : Type*} [Fintype V] [Fintype W]

theorem degree_le_maxDeg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v ≤ maxDeg G :=
  Finset.le_sup (f := fun u => G.degree u) (Finset.mem_univ v)

theorem maxDeg_le_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    maxDeg G ≤ k ↔ ∀ v : V, G.degree v ≤ k := by
  simp [maxDeg, Finset.sup_le_iff]

theorem exists_degree_eq_maxDeg (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    ∃ v : V, G.degree v = maxDeg G := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun u => G.degree u)
  exact ⟨v, hv.symm⟩

theorem maxDeg_eq_zero_iff_eq_bot (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDeg G = 0 ↔ G = ⊥ := by
  constructor
  · intro h
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    have hpos : 0 < G.degree u := by
      unfold SimpleGraph.degree
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
    have hle := degree_le_maxDeg G u
    omega
  · rintro rfl
    rw [← Nat.le_zero, maxDeg_le_iff]
    intro v
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset]

theorem maxDeg_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) : maxDeg G ≤ maxDeg H := by
  rw [maxDeg_le_iff]
  intro v
  exact (SimpleGraph.degree_le_of_le h v).trans (degree_le_maxDeg H v)

theorem maxDeg_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : SimpleGraph.Iso G H) :
    maxDeg G = maxDeg H := by
  apply le_antisymm
  · rw [maxDeg_le_iff]
    intro v
    rw [SimpleGraph.degree_iso e v]
    exact degree_le_maxDeg H (e v)
  · rw [maxDeg_le_iff]
    intro w
    rw [SimpleGraph.degree_iso e.symm w]
    exact degree_le_maxDeg G (e.symm w)

theorem maxDeg_induce_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Prop) [Fintype {v : V // P v}] :
    maxDeg (G.induce P) ≤ maxDeg G := by
  rw [maxDeg_le_iff]
  intro x
  exact (G.degree_induce_le P x).trans (degree_le_maxDeg G x.1)

end MaxDegProperties

section CliqueIndepReed

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem card_le_cliqueNum {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V}
    (hs : G.IsClique (s : Set V)) : s.card ≤ cliqueNum G := by
  unfold cliqueNum
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

theorem cliqueNum_le_iff {G : SimpleGraph V} [DecidableRel G.Adj] (k : ℕ) :
    cliqueNum G ≤ k ↔ ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ k := by
  simp [cliqueNum, Finset.sup_le_iff]

theorem exists_clique_card_eq_cliqueNum (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ s : Finset V, G.IsClique (s : Set V) ∧ s.card = cliqueNum G := by
  have hne : (Finset.univ.filter (fun s : Finset V => G.IsClique (s : Set V))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨s, hs, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨s, (Finset.mem_filter.mp hs).2, hcard.symm⟩

theorem cliqueNum_le_maxDeg_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueNum G ≤ maxDeg G + 1 := by
  rw [cliqueNum_le_iff]
  intro s hs
  by_cases hne : s.Nonempty
  · obtain ⟨v, hv⟩ := hne
    have hsub : s.erase v ⊆ G.neighborFinset v := by
      intro w hw
      rw [Finset.mem_erase] at hw
      rw [G.mem_neighborFinset]
      exact hs hv hw.2 hw.1.symm
    have hcard : s.card - 1 ≤ G.degree v := by
      unfold SimpleGraph.degree
      have herase := Finset.card_erase_of_mem hv
      have := Finset.card_le_card hsub
      omega
    have hdeg := degree_le_maxDeg G v
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

theorem one_le_cliqueNum (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    1 ≤ cliqueNum G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := card_le_cliqueNum (G := G) (s := {v}) (by simp)
  simpa using h

theorem two_le_cliqueNum_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : 2 ≤ cliqueNum G := by
  have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact h
    · exact G.symm h
    · exact (hab rfl).elim
  have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair (G.ne_of_adj h)
  exact hcard ▸ card_le_cliqueNum hcl

theorem two_le_cliqueNum_of_one_le_maxDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : 1 ≤ maxDeg G) : 2 ≤ cliqueNum G := by
  by_cases hbot : G = ⊥
  · rw [(maxDeg_eq_zero_iff_eq_bot G).mpr hbot] at h
    omega
  · have : ∃ u v : V, G.Adj u v := by
      by_contra hall
      push Not at hall
      apply hbot
      ext u v
      simp [hall u v]
    obtain ⟨u, v, huv⟩ := this
    exact two_le_cliqueNum_of_adj huv

theorem cliqueNum_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) : cliqueNum G ≤ cliqueNum H := by
  rw [cliqueNum_le_iff]
  intro s hs
  exact card_le_cliqueNum (hs.mono h)

theorem cliqueNum_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Prop) [Fintype {v : V // P v}] :
    cliqueNum (G.induce P) ≤ cliqueNum G := by
  rw [cliqueNum_le_iff]
  intro s hs
  let t : Finset V := s.image Subtype.val
  have ht : G.IsClique (t : Set V) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hab (congrArg Subtype.val h)
    exact hs hx hy hxy
  have hcard : t.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
  exact hcard ▸ card_le_cliqueNum ht

private lemma cliqueNum_le_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : SimpleGraph.Iso G H) :
    cliqueNum G ≤ cliqueNum H := by
  rw [cliqueNum_le_iff]
  intro s hs
  let t : Finset W := s.image e
  have ht : H.IsClique (t : Set W) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hab (congrArg e h)
    exact e.map_rel_iff'.mpr (hs hx hy hxy)
  have hcard : t.card = s.card := Finset.card_image_of_injective s e.toEquiv.injective
  exact hcard ▸ card_le_cliqueNum ht

theorem cliqueNum_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : SimpleGraph.Iso G H) :
    cliqueNum G = cliqueNum H :=
  le_antisymm (cliqueNum_le_of_iso e) (cliqueNum_le_of_iso e.symm)

theorem card_le_indepNum {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V}
    (hs : G.IsIndepSet (s : Set V)) : s.card ≤ indepNum G := by
  unfold indepNum
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

theorem indepNum_le_iff {G : SimpleGraph V} [DecidableRel G.Adj] (k : ℕ) :
    indepNum G ≤ k ↔ ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ k := by
  simp [indepNum, Finset.sup_le_iff]

theorem exists_indepSet_card_eq_indepNum (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧ s.card = indepNum G := by
  have hne : (Finset.univ.filter (fun s : Finset V => G.IsIndepSet (s : Set V))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨s, hs, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨s, (Finset.mem_filter.mp hs).2, hcard.symm⟩

theorem indepNum_eq_cliqueNum_compl (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepNum G = cliqueNum Gᶜ := by
  unfold indepNum cliqueNum
  congr 1
  ext s
  simp [SimpleGraph.isClique_compl]

/-! ### Reed bound properties -/

theorem two_mul_reedBound_ge (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * reedBound G ≥ maxDeg G + 1 + cliqueNum G := by
  unfold reedBound
  omega

theorem reedBound_eq_ceil (G : SimpleGraph V) [DecidableRel G.Adj] :
    reedBound G = Nat.ceil (((maxDeg G + 1 + cliqueNum G : ℝ)) / 2) := by
  symm
  set m : ℕ := maxDeg G + 1 + cliqueNum G
  set q : ℕ := (m + 1) / 2
  have hq_def : reedBound G = q := rfl
  rw [hq_def, Nat.ceil_eq_iff]
  · constructor
    · have hlt : 2 * q < m + 2 := by omega
      have hq_pos : 1 ≤ q := by omega
      have hcast : ((2 * q : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hlt
      have hm : (m : ℝ) = (maxDeg G : ℝ) + 1 + (cliqueNum G : ℝ) := by
        simp only [m, Nat.cast_add, Nat.cast_one]
      have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq_pos, Nat.cast_one]
      push_cast at hcast
      linarith
    · have hge : m ≤ 2 * q := by omega
      have hcast : (m : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast hge
      have hm : (m : ℝ) = (maxDeg G : ℝ) + 1 + (cliqueNum G : ℝ) := by
        simp only [m, Nat.cast_add, Nat.cast_one]
      push_cast at hcast
      linarith
  · omega

theorem le_reedBound_of_two_mul_le {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h : 2 * k ≤ maxDeg G + 2 + cliqueNum G) : k ≤ reedBound G := by
  unfold reedBound
  omega

theorem cliqueNum_le_reedBound (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueNum G ≤ reedBound G := by
  have h := cliqueNum_le_maxDeg_add_one G
  unfold reedBound
  omega

theorem reedBound_le_maxDeg_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    reedBound G ≤ maxDeg G + 1 := by
  have h := cliqueNum_le_maxDeg_add_one G
  unfold reedBound
  omega

theorem reedBound_of_clique_ge_maxDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : maxDeg G ≤ cliqueNum G) : reedBound G = maxDeg G + 1 := by
  have hle := cliqueNum_le_maxDeg_add_one G
  unfold reedBound
  omega

theorem reedBound_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : SimpleGraph.Iso G H) :
    reedBound G = reedBound H := by
  simp [reedBound, maxDeg_iso e, cliqueNum_iso e]

theorem reedBound_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Prop) [Fintype {v : V // P v}] :
    reedBound (G.induce P) ≤ reedBound G := by
  have h1 := maxDeg_induce_le G P
  have h2 := cliqueNum_induce_le G P
  unfold reedBound
  omega

/-! ### Fundamental bounds: `ω(G) ≤ χ(G)` and greedy coloring `χ(G) ≤ Δ(G) + 1` -/

theorem cliqueNum_le_chi (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueNum G ≤ chi G := by
  obtain ⟨s, hs, hcard⟩ := exists_clique_card_eq_cliqueNum G
  obtain ⟨C⟩ := colorable_chi G
  have hinj : Set.InjOn C (s : Set V) := fun u hu v hv heq => by
    by_contra hne
    exact C.valid (hs hu hv hne) heq
  have hle : s.card ≤ Fintype.card (Fin (chi G)) := by
    have h1 : (s.image C).card = s.card := Finset.card_image_of_injOn hinj
    rw [← h1]
    exact Finset.card_le_univ (s.image C)
  simpa [hcard] using hle

omit [Fintype V] [DecidableEq V] in
/-- General greedy coloring along an ordering `ord : Fin n ≃ V`:
if every vertex has strictly fewer than `k` neighbors appearing earlier in the ordering,
then `G` is `k`-colorable. -/
theorem colorable_of_order {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (ord : Fin n ≃ V)
    (hdeg : ∀ i : Fin n,
      (Finset.univ.filter (fun j : Fin n => j.1 < i.1 ∧ G.Adj (ord j) (ord i))).card < k) :
    G.Colorable k := by
  have hprefix : ∀ m : ℕ, m ≤ n →
      ∃ c : (j : Fin n) → j.1 < m → Fin k,
        ∀ (i j : Fin n) (hi : i.1 < m) (hj : j.1 < m),
          G.Adj (ord i) (ord j) → c i hi ≠ c j hj := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun j hj => (Nat.not_lt_zero _ hj).elim, fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      intro hmn
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hmn)
      let i₀ : Fin n := ⟨m, hmn⟩
      let prevN : Finset (Fin n) :=
        Finset.univ.filter (fun j : Fin n => j.1 < m ∧ G.Adj (ord j) (ord i₀))
      have hprev_lt : prevN.card < k := hdeg i₀
      let used : Finset (Fin k) :=
        prevN.attach.image (fun j => c j.1 (Finset.mem_filter.mp j.2).2.1)
      have hused_lt : used.card < Fintype.card (Fin k) := by
        rw [Fintype.card_fin]
        calc used.card ≤ prevN.attach.card := Finset.card_image_le
          _ = prevN.card := Finset.card_attach
          _ < k := hprev_lt
      have hex : ∃ col : Fin k, col ∉ used := by
        by_contra hall
        push Not at hall
        have huniv : Finset.univ ⊆ used := fun x _ => hall x
        have := Finset.card_le_card huniv
        rw [Finset.card_univ] at this
        omega
      obtain ⟨col₀, hcol₀⟩ := hex
      refine ⟨fun j hj => if hjm : j.1 < m then c j hjm else col₀, ?_⟩
      intro a b ha hb hadj
      by_cases ham : a.1 < m <;> by_cases hbm : b.1 < m
      · simp only [ham, hbm, ↓reduceDIte]
        exact hc a b ham hbm hadj
      · have hbeq : b = i₀ := Fin.ext (by dsimp [i₀]; omega)
        simp only [ham, hbm, ↓reduceDIte]
        intro heq
        apply hcol₀
        rw [Finset.mem_image]
        have ha_mem : a ∈ prevN := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ a, ham, hbeq ▸ hadj⟩
        exact ⟨⟨a, ha_mem⟩, Finset.mem_attach _ _, heq⟩
      · have haeq : a = i₀ := Fin.ext (by dsimp [i₀]; omega)
        simp only [ham, hbm, ↓reduceDIte]
        intro heq
        apply hcol₀
        rw [Finset.mem_image]
        have hb_mem : b ∈ prevN := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ b, hbm, G.symm (haeq ▸ hadj)⟩
        exact ⟨⟨b, hb_mem⟩, Finset.mem_attach _ _, heq.symm⟩
      · have haeq : a = b := Fin.ext (by omega)
        exact (G.loopless (ord a) (haeq ▸ hadj)).elim
  obtain ⟨c, hc⟩ := hprefix n le_rfl
  refine ⟨⟨fun v => c (ord.symm v) (ord.symm v).2, ?_⟩⟩
  intro u v huv
  have h1 : ord (ord.symm u) = u := ord.apply_symm_apply u
  have h2 : ord (ord.symm v) = v := ord.apply_symm_apply v
  exact hc (ord.symm u) (ord.symm v) _ _ (by rwa [h1, h2])

/-- Greedy coloring bound: every finite simple graph satisfies `χ(G) ≤ Δ(G) + 1`. -/
theorem chi_le_maxDeg_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    chi G ≤ maxDeg G + 1 := by
  rw [chi_le_iff]
  let ord := (Fintype.equivFin V).symm
  refine colorable_of_order ord ?_
  intro i
  have hsub : (Finset.univ.filter (fun j : Fin (Fintype.card V) =>
      j.1 < i.1 ∧ G.Adj (ord j) (ord i))).image ord ⊆ G.neighborFinset (ord i) := by
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    rw [G.mem_neighborFinset]
    exact G.symm hj.2.2
  have hcard : (Finset.univ.filter (fun j : Fin (Fintype.card V) =>
      j.1 < i.1 ∧ G.Adj (ord j) (ord i))).card ≤ G.degree (ord i) := by
    unfold SimpleGraph.degree
    rw [← Finset.card_image_of_injective _ ord.injective]
    exact Finset.card_le_card hsub
  have hdeg := degree_le_maxDeg G (ord i)
  omega

/-- Immediate high-clique case: if `ω(G) ≥ Δ(G)`, then greedy coloring already yields Reed's bound. -/
theorem reed_of_clique_ge_maxDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : maxDeg G ≤ cliqueNum G) : chi G ≤ reedBound G := by
  rw [reedBound_of_clique_ge_maxDeg h]
  exact chi_le_maxDeg_add_one G

/-- Component reduction for Reed's bound: if every connected component satisfies Reed's bound,
then `G` satisfies Reed's bound. -/
theorem reed_of_components (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ c : G.ConnectedComponent,
      letI := Classical.decPred c.supp
      chi c.toSimpleGraph ≤ reedBound c.toSimpleGraph) :
    chi G ≤ reedBound G := by
  apply chi_le_of_forall_component
  intro c
  let _ := Classical.decPred c.supp
  calc chi c.toSimpleGraph
      ≤ reedBound c.toSimpleGraph := h c
    _ ≤ reedBound G := reedBound_induce_le G c.supp

/-- Equivalence of `ReedConjecture` (stated on `Fin n`) with all finite vertex types. -/
theorem reed_of_reedConjecture (h : ReedConjecture) (G : SimpleGraph V) [DecidableRel G.Adj] :
    chi G ≤ reedBound G := by
  classical
  let e := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.mapEquiv e
  let iso : SimpleGraph.Iso G H := G.isoMapEquiv e
  rw [chi_iso iso, reedBound_iso iso]
  exact h (Fintype.card V) H

/-- For a nonempty connected finite graph, `G = ⊤` iff `ω(G) = Δ(G) + 1`. -/
theorem eq_top_iff_cliqueNum_eq_maxDeg_add_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) : G = ⊤ ↔ cliqueNum G = maxDeg G + 1 := by
  have hne : Nonempty V := hconn.nonempty
  constructor
  · rintro rfl
    have hcl : cliqueNum (⊤ : SimpleGraph V) = Fintype.card V := by
      apply le_antisymm
      · rw [cliqueNum_le_iff]; intro s _; exact Finset.card_le_univ s
      · have hall : (⊤ : SimpleGraph V).IsClique (Finset.univ : Finset V) :=
          fun _ _ _ _ hne => hne
        exact (Finset.card_univ (α := V)) ▸ card_le_cliqueNum hall
    have hdeg : maxDeg (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
      have hdeg_v : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
        intro v
        unfold SimpleGraph.degree
        have : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
          ext w; simp [ne_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      apply le_antisymm
      · rw [maxDeg_le_iff]; intro v; exact le_of_eq (hdeg_v v)
      · obtain ⟨v⟩ := hne
        exact (hdeg_v v) ▸ degree_le_maxDeg (⊤ : SimpleGraph V) v
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
    omega
  · intro hcl
    obtain ⟨s, hs, hscard⟩ := exists_clique_card_eq_cliqueNum G
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hclosed : ∀ u ∈ s, ∀ v : V, G.Adj u v → v ∈ s := by
      intro u hu v huv
      by_contra hv
      have hsub : insert v (s.erase u) ⊆ G.neighborFinset u := by
        intro w hw
        rw [Finset.mem_insert] at hw
        rw [G.mem_neighborFinset]
        rcases hw with rfl | hw
        · exact huv
        · rw [Finset.mem_erase] at hw
          exact hs hu hw.2 hw.1.symm
      have hv_not : v ∉ s.erase u := fun h => hv (Finset.mem_of_mem_erase h)
      have hcard : (insert v (s.erase u)).card = s.card := by
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hu]
        have : 1 ≤ s.card := Finset.one_le_card.mpr hsne
        omega
      have hdeg := degree_le_maxDeg G u
      unfold SimpleGraph.degree at hdeg
      have hle := Finset.card_le_card hsub
      omega
    have huniv : ∀ v : V, v ∈ s := by
      obtain ⟨u₀, hu₀⟩ := hsne
      intro v
      obtain ⟨p⟩ := hconn.preconnected u₀ v
      suffices ∀ {a b : V} (q : G.Walk a b), a ∈ s → b ∈ s from this p hu₀
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => exact fun ha => ih (hclosed _ ha _ hadj)
    ext u v
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h => G.ne_of_adj h, fun hne => hs (huniv u) (huniv v) hne⟩

end CliqueIndepReed

end SimpleGraphDef

end ReedBound
