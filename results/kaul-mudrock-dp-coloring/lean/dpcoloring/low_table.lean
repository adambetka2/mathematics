import dpcoloring.low_table_data

namespace DP.Cube
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 8192

/-!
# Complete Lean 4 kernel proof of `DP.Cube.LowTable`

This proves `DP.Cube.lowTable : LowTable` using only the three standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), yielding the completely unconditional
disproof `DP.Cube.raw_not_eventually_polynomial_unconditional : ¬ RawEventual` of
Kaul–Mudrock Question 7.
-/

/-! ## Section 3: Connected components, union-find equivalence, and rank bounds -/

def sublistEdges (S : Finset (Fin 64)) : List Edge :=
  ((List.finRange 64).filter (fun i => decide (i ∈ S))).map edgeAt

lemma sublistEdges_length (S : Finset (Fin 64)) : (sublistEdges S).length = S.card := by
  unfold sublistEdges
  rw [List.length_map]
  have hnd : ((List.finRange 64).filter (fun i => decide (i ∈ S))).Nodup :=
    (List.nodup_finRange 64).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

lemma mem_sublistEdges {S : Finset (Fin 64)} {e : Edge} :
    e ∈ sublistEdges S ↔ ∃ i ∈ S, edgeAt i = e := by
  unfold sublistEdges
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

lemma sum_sublists_edges (f : List Edge → ℝ) :
    (edges.sublists.map f).sum = ∑ S : Finset (Fin 64), f (sublistEdges S) := by
  rw [sum_sublists_eq_sum_finset]
  have h : ∀ (n : ℕ) (l : List Edge) (hl : l.length = n),
      ∑ S : Finset (Fin l.length), f (sublistOf l S) =
      ∑ S : Finset (Fin n),
        f (((List.finRange n).filter (fun i => decide (i ∈ S))).map (fun i => l[i.val]'(hl ▸ i.isLt))) := by
    intro n l hl
    cases hl
    rfl
  exact h 64 edges edges_length_eq

lemma edgeAt_endpoints_inj : Function.Injective (fun i : Fin 64 => ((edgeAt i).1, (edgeAt i).2.1)) :=
  fun _ _ h => edgeAt_pair_inj (Prod.mk.inj h).1 (Prod.mk.inj h).2

lemma edgeAt_endpoints_swap_inj : Function.Injective (fun i : Fin 64 => ((edgeAt i).2.1, (edgeAt i).1)) :=
  fun _ _ h => edgeAt_pair_inj (Prod.mk.inj h).2 (Prod.mk.inj h).1

def ufJoin (r : Vertex → Vertex) (e : Edge) : Vertex → Vertex :=
  let a := r e.1
  let b := r e.2.1
  if a = b then r else fun v => if r v = b then a else r v

def uf (es : List Edge) : Vertex → Vertex :=
  es.foldl ufJoin id

lemma forest_fst (es : List Edge) (v : Vertex) : (forest es v).1 = uf es v := by
  induction es using List.reverseRecOn generalizing v with
  | nil => rfl
  | append_singleton es e ih =>
    simp only [forest, uf, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (join (forest es) e v).1 = ufJoin (uf es) e v
    unfold join ufJoin
    rw [ih e.1, ih e.2.1]
    by_cases h1 : uf es e.1 = uf es e.2.1
    · simp only [h1, ↓reduceIte, ih v]
    · simp only [h1, ↓reduceIte, ih v]
      by_cases h2 : uf es v = uf es e.2.1 <;> simp [h2, ih v]

def adjList (es : List Edge) (u v : Vertex) : Prop :=
  ∃ e ∈ es, (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)

def reachList (es : List Edge) : Vertex → Vertex → Prop :=
  Relation.ReflTransGen (adjList es)

lemma adjList_symm {es : List Edge} {u v : Vertex} (h : adjList es u v) : adjList es v u := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma reachList_symm {es : List Edge} {u v : Vertex} (h : reachList es u v) : reachList es v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (adjList_symm hstep)).trans ih

lemma reachList_mono {es1 es2 : List Edge} (hsub : ∀ e ∈ es1, e ∈ es2) {u v : Vertex}
    (h : reachList es1 u v) : reachList es2 u v := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    rcases hs with ⟨d, hd, hxy⟩
    exact ih.tail ⟨d, hsub d hd, hxy⟩

lemma reachList_append_singleton_iff (es : List Edge) (e : Edge) (u v : Vertex) :
    reachList (es ++ [e]) u v ↔
      reachList es u v ∨
      (reachList es u e.1 ∧ reachList es e.2.1 v) ∨
      (reachList es u e.2.1 ∧ reachList es e.1 v) := by
  have hmono : ∀ a b, reachList es a b → reachList (es ++ [e]) a b := fun _ _ hab =>
    reachList_mono (fun _ hd => List.mem_append_left _ hd) hab
  have he12 : adjList (es ++ [e]) e.1 e.2.1 := ⟨e, by simp, Or.inl ⟨rfl, rfl⟩⟩
  have he21 : adjList (es ++ [e]) e.2.1 e.1 := adjList_symm he12
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨d, hd, hxy⟩
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hdes | rfl
      · have hstep' : adjList es _ _ := ⟨d, hdes, hxy⟩
        rcases ih with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h0.tail hstep')
        · exact Or.inr (Or.inl ⟨h1, h2.tail hstep'⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.tail hstep'⟩)
      · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h0 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h0, .refl⟩)
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inl h1
        · rcases ih with h0 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h0, .refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
  · rintro (h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hmono u v h0
    · exact ((hmono u e.1 h1).tail he12).trans (hmono e.2.1 v h2)
    · exact ((hmono u e.2.1 h1).tail he21).trans (hmono e.1 v h2)

lemma uf_idemp_and_eq (es : List Edge) :
    (∀ v, uf es (uf es v) = uf es v) ∧ (∀ u v, uf es u = uf es v ↔ reachList es u v) := by
  induction es using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => rfl, fun u v => ?_⟩
    simp only [uf, List.foldl_nil, id_eq]
    constructor
    · rintro rfl; exact .refl
    · intro h
      cases h with
      | refl => rfl
      | tail _ hstep => rcases hstep with ⟨_, hm, _⟩; simp at hm
  | append_singleton es e ih =>
    obtain ⟨hid, heq⟩ := ih
    have hfold : uf (es ++ [e]) = ufJoin (uf es) e := by
      simp [uf]
    rw [hfold]
    set r := uf es
    set a := r e.1
    set b := r e.2.1
    have hra : r a = a := hid e.1
    have hrb : r b = b := hid e.2.1
    constructor
    · intro v
      dsimp only [ufJoin]
      change (if a = b then r else fun w => if r w = b then a else r w)
          ((if a = b then r else fun w => if r w = b then a else r w) v) =
          (if a = b then r else fun w => if r w = b then a else r w) v
      by_cases hab : a = b
      · simp [hab, hid v]
      · simp only [hab, ↓reduceIte]
        by_cases hv : r v = b
        · simp [hv, hra, hab]
        · simp [hv, hid v]
    · intro u v
      rw [reachList_append_singleton_iff, ← heq u v, ← heq u e.1, ← heq e.2.1 v,
        ← heq u e.2.1, ← heq e.1 v]
      dsimp only [ufJoin]
      change ((if a = b then r else fun w => if r w = b then a else r w) u =
          (if a = b then r else fun w => if r w = b then a else r w) v) ↔ _
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h
          · exact h1.trans (hab.trans h2)
          · exact h1.trans (hab.symm.trans h2)
      · simp only [hab, ↓reduceIte]
        by_cases hu : r u = b <;> by_cases hv : r v = b
        · conv_lhs => simp only [hu, hv, ↓reduceIte]
          exact ⟨fun _ => Or.inl (hu.trans hv.symm), fun _ => trivial⟩
        · conv_lhs => simp only [hu, hv, ↓reduceIte]
          constructor
          · intro h; exact Or.inr (Or.inr ⟨hu, h⟩)
          · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
            · exact False.elim (hv (h.symm.trans hu))
            · exact False.elim (hv h2.symm)
            · exact h2
        · conv_lhs => simp only [hu, hv, ↓reduceIte]
          constructor
          · intro h; exact Or.inr (Or.inl ⟨h, hv.symm⟩)
          · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
            · exact False.elim (hu (h.trans hv))
            · exact h1
            · exact False.elim (hu h1)
        · conv_lhs => simp only [hu, hv, ↓reduceIte]
          constructor
          · exact Or.inl
          · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact h
            · exact False.elim (hv h2.symm)
            · exact False.elim (hu h1)

def adjS (S : Finset (Fin 64)) (u v : Vertex) : Prop :=
  ∃ i ∈ S, ((edgeAt i).1 = u ∧ (edgeAt i).2.1 = v) ∨ ((edgeAt i).1 = v ∧ (edgeAt i).2.1 = u)

def reachS (S : Finset (Fin 64)) : Vertex → Vertex → Prop :=
  Relation.ReflTransGen (adjS S)

lemma adjList_sublistEdges_iff (S : Finset (Fin 64)) (u v : Vertex) :
    adjList (sublistEdges S) u v ↔ adjS S u v := by
  unfold adjList adjS
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨i, hi, rfl⟩ := mem_sublistEdges.mp he
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨edgeAt i, mem_sublistEdges.mpr ⟨i, hi, rfl⟩, h⟩

lemma reachList_sublistEdges_iff (S : Finset (Fin 64)) (u v : Vertex) :
    reachList (sublistEdges S) u v ↔ reachS S u v := by
  unfold reachList reachS
  have heq : adjList (sublistEdges S) = adjS S :=
    funext₂ fun u v => propext (adjList_sublistEdges_iff S u v)
  rw [heq]

lemma reachS_mono {S1 S2 : Finset (Fin 64)} (hsub : S1 ⊆ S2) {u v : Vertex}
    (h : reachS S1 u v) : reachS S2 u v := by
  unfold reachS at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    rcases hs with ⟨i, hi, hxy⟩
    exact ih.tail ⟨i, hsub hi, hxy⟩

lemma reachS_symm {S : Finset (Fin 64)} {u v : Vertex} (h : reachS S u v) : reachS S v u := by
  rw [← reachList_sublistEdges_iff] at h ⊢
  exact reachList_symm h

def compOf (S : Finset (Fin 64)) (v : Vertex) : Finset Vertex :=
  Finset.univ.filter (reachS S v)

def comps (S : Finset (Fin 64)) : Finset (Finset Vertex) :=
  Finset.univ.image (compOf S)

def rank (S : Finset (Fin 64)) : ℕ :=
  20 - (comps S).card

lemma mem_compOf_iff {S : Finset (Fin 64)} {u v : Vertex} :
    v ∈ compOf S u ↔ reachS S u v := by
  simp [compOf]

lemma mem_compOf_self (S : Finset (Fin 64)) (v : Vertex) : v ∈ compOf S v :=
  mem_compOf_iff.mpr .refl

lemma compOf_eq_iff {S : Finset (Fin 64)} {u v : Vertex} :
    compOf S u = compOf S v ↔ reachS S u v := by
  constructor
  · intro h
    have : v ∈ compOf S u := h ▸ mem_compOf_self S v
    exact mem_compOf_iff.mp this
  · intro h
    ext w
    simp only [mem_compOf_iff]
    exact ⟨fun hu => (reachS_symm h).trans hu, fun hv => h.trans hv⟩

lemma comps_card_eq_roots_card (es : List Edge) (S : Finset (Fin 64))
    (hr : ∀ u v, reachList es u v ↔ reachS S u v) :
    ((List.finRange 20).filter (fun v => uf es v == v)).length = (comps S).card := by
  have hnd : ((List.finRange 20).filter (fun v => uf es v == v)).Nodup :=
    (List.nodup_finRange 20).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let R : Finset Vertex := ((List.finRange 20).filter (fun v => uf es v == v)).toFinset
  have hmemR (v : Vertex) : v ∈ R ↔ uf es v = v := by simp [R]
  have hid := (uf_idemp_and_eq es).1
  have heq := (uf_idemp_and_eq es).2
  have himg : R.image (compOf S) = comps S := by
    ext C
    simp only [mem_image, comps, mem_univ, true_and]
    constructor
    · rintro ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨uf es v, (hmemR _).mpr (hid v), ?_⟩
      exact compOf_eq_iff.mpr ((hr _ _).mp ((heq _ _).mp (hid v)))
  rw [← himg, card_image_of_injOn]
  intro u hu v hv huv
  have hreach := compOf_eq_iff.mp huv
  have huf := (heq u v).mpr ((hr u v).mpr hreach)
  rw [(hmemR u).mp hu, (hmemR v).mp hv] at huf
  exact huf

lemma components_length_eq (S : Finset (Fin 64)) :
    (components (sublistEdges S)).length = (comps S).card := by
  unfold components
  rw [List.length_map]
  have hfilt :
      (List.finRange 20).filter (fun v => (forest (sublistEdges S) v).1 == v) =
      (List.finRange 20).filter (fun v => uf (sublistEdges S) v == v) := by
    apply List.filter_congr
    intro v _
    rw [forest_fst]
  change ((List.finRange 20).filter (fun v => (forest (sublistEdges S) v).1 == v)).length = _
  rw [hfilt]
  exact comps_card_eq_roots_card (sublistEdges S) S (reachList_sublistEdges_iff S)

lemma comps_empty : (comps ∅).card = 20 := by
  have hcomp : ∀ v : Vertex, compOf ∅ v = {v} := by
    intro v
    ext w
    simp only [mem_compOf_iff, mem_singleton]
    constructor
    · intro hr
      unfold reachS at hr
      cases hr with
      | refl => rfl
      | tail _ hs => rcases hs with ⟨i, hi, _⟩; simp at hi
    · rintro rfl; exact Relation.ReflTransGen.refl
  have h : comps ∅ = Finset.univ.image (fun v : Vertex => ({v} : Finset Vertex)) := by
    ext C
    simp only [comps, mem_image, mem_univ, true_and, hcomp]
  rw [h, card_image_of_injective _ Finset.singleton_injective]
  simp

lemma comps_card_le_20 (S : Finset (Fin 64)) : (comps S).card ≤ 20 := by
  unfold comps
  calc (Finset.univ.image (compOf S)).card ≤ (Finset.univ : Finset Vertex).card := card_image_le
    _ = 20 := by simp

lemma comps_insert (S : Finset (Fin 64)) (i : Fin 64) :
    (reachS S (edgeAt i).1 (edgeAt i).2.1 → (comps (insert i S)).card = (comps S).card) ∧
    (¬ reachS S (edgeAt i).1 (edgeAt i).2.1 → (comps (insert i S)).card + 1 = (comps S).card) := by
  set es := sublistEdges S
  set e := edgeAt i
  have hrS : ∀ u v, reachList es u v ↔ reachS S u v := reachList_sublistEdges_iff S
  have hrIns : ∀ u v, reachList (es ++ [e]) u v ↔ reachS (insert i S) u v := by
    intro u v
    have hadj : adjList (es ++ [e]) = adjS (insert i S) := by
      funext a b
      apply propext
      simp only [adjList, List.mem_append, List.mem_singleton, adjS, mem_insert]
      constructor
      · rintro ⟨d, hd | rfl, hab⟩
        · obtain ⟨j, hj, rfl⟩ := mem_sublistEdges.mp hd
          exact ⟨j, Or.inr hj, hab⟩
        · exact ⟨i, Or.inl rfl, hab⟩
      · rintro ⟨j, rfl | hj, hab⟩
        · exact ⟨e, Or.inr rfl, hab⟩
        · exact ⟨edgeAt j, Or.inl (mem_sublistEdges.mpr ⟨j, hj, rfl⟩), hab⟩
    unfold reachList reachS
    rw [hadj]
  rw [← comps_card_eq_roots_card es S hrS, ← comps_card_eq_roots_card (es ++ [e]) (insert i S) hrIns]
  have hnd1 : ((List.finRange 20).filter (fun v => uf es v == v)).Nodup :=
    (List.nodup_finRange 20).filter _
  have hnd2 : ((List.finRange 20).filter (fun v => uf (es ++ [e]) v == v)).Nodup :=
    (List.nodup_finRange 20).filter _
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  have huf : uf (es ++ [e]) = ufJoin (uf es) e := by simp [uf]
  rw [huf]
  have hid := (uf_idemp_and_eq es).1
  have heq := (uf_idemp_and_eq es).2
  set r := uf es
  set a := r e.1
  set b := r e.2.1
  have hR1 : ((List.finRange 20).filter (fun v => r v == v)).toFinset =
      Finset.univ.filter (fun v => r v = v) := by ext v; simp
  have hR2 : ((List.finRange 20).filter (fun v => ufJoin r e v == v)).toFinset =
      Finset.univ.filter (fun v => ufJoin r e v = v) := by ext v; simp
  rw [hR1, hR2]
  constructor
  · intro hreach
    have hab : a = b := (heq e.1 e.2.1).mpr ((hrS e.1 e.2.1).mpr hreach)
    have hjoin : ufJoin r e = r := by
      dsimp only [ufJoin]
      change (if a = b then r else fun v => if r v = b then a else r v) = r
      simp [hab]
    rw [hjoin]
  · intro hnot
    have hab : a ≠ b := fun h => hnot ((hrS e.1 e.2.1).mp ((heq e.1 e.2.1).mp h))
    have hset : Finset.univ.filter (fun v => ufJoin r e v = v) =
        (Finset.univ.filter (fun v => r v = v)).erase b := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      dsimp only [ufJoin]
      change ((if a = b then r else fun w => if r w = b then a else r w) v = v) ↔ _
      simp only [hab, ↓reduceIte]
      by_cases hv : r v = b
      · conv_lhs => simp only [hv, ↓reduceIte]
        constructor
        · intro hva
          have hba : b = a := hv.symm.trans ((congrArg r hva.symm).trans (hid e.1))
          exact False.elim (hab hba.symm)
        · rintro ⟨hvb, hrv⟩
          exact False.elim (hvb (hrv.symm.trans hv))
      · conv_lhs => simp only [hv, ↓reduceIte]
        constructor
        · intro hrv
          exact ⟨fun hvb => hv (hrv.trans hvb), hrv⟩
        · exact fun h => h.2
    rw [hset]
    have hb_mem : b ∈ Finset.univ.filter (fun v => r v = v) := by
      simp [b, hid e.2.1]
    exact Finset.card_erase_add_one hb_mem

lemma rank_insert_le (S : Finset (Fin 64)) (i : Fin 64) : rank (insert i S) ≤ rank S + 1 := by
  unfold rank
  have h1 := comps_card_le_20 S
  have h2 := comps_card_le_20 (insert i S)
  by_cases h : reachS S (edgeAt i).1 (edgeAt i).2.1
  · have := (comps_insert S i).1 h; omega
  · have := (comps_insert S i).2 h; omega

lemma rank_le_card (S : Finset (Fin 64)) : rank S ≤ S.card := by
  induction S using Finset.induction with
  | empty => simp [rank, comps_empty]
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi]
    exact (rank_insert_le S i).trans (Nat.add_le_add_right ih 1)

lemma comps_disjoint {S : Finset (Fin 64)} {C1 C2 : Finset Vertex}
    (h1 : C1 ∈ comps S) (h2 : C2 ∈ comps S) (hne : C1 ≠ C2) : Disjoint C1 C2 := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨u1, _, rfl⟩ := mem_image.mp h1
  obtain ⟨u2, _, rfl⟩ := mem_image.mp h2
  have h1' := mem_compOf_iff.mp hv1
  have h2' := mem_compOf_iff.mp hv2
  exact hne (compOf_eq_iff.mpr (h1'.trans (reachS_symm h2')))

lemma comps_nonempty {S : Finset (Fin 64)} {C : Finset Vertex} (hC : C ∈ comps S) :
    1 ≤ C.card := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hC
  exact Finset.card_pos.mpr ⟨u, mem_compOf_self S u⟩

lemma sum_comps_card (S : Finset (Fin 64)) : ∑ C ∈ comps S, C.card = 20 := by
  have hbi : (comps S).biUnion id = Finset.univ := by
    ext v
    simp only [mem_biUnion, id_eq, mem_univ, iff_true]
    exact ⟨compOf S v, mem_image_of_mem _ (mem_univ v), mem_compOf_self S v⟩
  have hcard := Finset.card_biUnion (s := comps S) (t := id) (fun C1 h1 C2 h2 hne =>
    comps_disjoint h1 h2 hne)
  rw [hbi] at hcard
  simpa using hcard.symm

lemma rank_eq_sum (S : Finset (Fin 64)) : rank S = ∑ C ∈ comps S, (C.card - 1) := by
  have h1 : ∑ C ∈ comps S, (C.card - 1) + (comps S).card = ∑ C ∈ comps S, C.card := by
    have : (comps S).card = ∑ _C ∈ comps S, 1 := by simp
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    have := comps_nonempty hC
    omega
  rw [sum_comps_card] at h1
  unfold rank
  omega

def compEdges (S : Finset (Fin 64)) (C : Finset Vertex) : Finset (Fin 64) :=
  S.filter (fun i => (edgeAt i).1 ∈ C)

lemma compEdges_both_mem {S : Finset (Fin 64)} {C : Finset Vertex} (hC : C ∈ comps S)
    {i : Fin 64} (hi : i ∈ compEdges S C) :
    (edgeAt i).1 ∈ C ∧ (edgeAt i).2.1 ∈ C := by
  obtain ⟨hiS, h1⟩ := mem_filter.mp hi
  obtain ⟨u, _, rfl⟩ := mem_image.mp hC
  refine ⟨h1, ?_⟩
  have h1' := mem_compOf_iff.mp h1
  have hstep : adjS S (edgeAt i).1 (edgeAt i).2.1 := ⟨i, hiS, Or.inl ⟨rfl, rfl⟩⟩
  exact mem_compOf_iff.mpr (h1'.tail hstep)

lemma sum_compEdges_card (S : Finset (Fin 64)) :
    ∑ C ∈ comps S, (compEdges S C).card = S.card := by
  have hbi : (comps S).biUnion (compEdges S) = S := by
    ext i
    simp only [mem_biUnion, compEdges, mem_filter]
    constructor
    · rintro ⟨_, _, hi, _⟩; exact hi
    · intro hi
      exact ⟨compOf S (edgeAt i).1, mem_image_of_mem _ (mem_univ _), hi, mem_compOf_self S _⟩
  have hdisj : Set.PairwiseDisjoint (comps S : Set (Finset Vertex)) (compEdges S) := by
    intro C1 h1 C2 h2 hne
    change Disjoint (compEdges S C1) (compEdges S C2)
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact Finset.disjoint_left.mp (comps_disjoint h1 h2 hne)
      (mem_filter.mp hi1).2 (mem_filter.mp hi2).2
  have hcard := Finset.card_biUnion hdisj
  rw [hbi] at hcard
  exact hcard.symm

lemma comp_card_sub_one_le_edges (S : Finset (Fin 64)) {C : Finset Vertex} (hC : C ∈ comps S) :
    C.card - 1 ≤ (compEdges S C).card := by
  set S' := compEdges S C
  have hsub : S' ⊆ S := filter_subset _ _
  have hreach_on_C : ∀ u ∈ C, ∀ v ∈ C, reachS S' u v := by
    intro u hu v hv
    obtain ⟨w, _, rfl⟩ := mem_image.mp hC
    have huv : reachS S u v := (reachS_symm (mem_compOf_iff.mp hu)).trans (mem_compOf_iff.mp hv)
    induction huv with
    | refl => exact .refl
    | tail hux hxy ih =>
      rename_i x y
      have hxC : x ∈ compOf S w := mem_compOf_iff.mpr ((mem_compOf_iff.mp hu).trans hux)
      have hih := ih hxC
      rcases hxy with ⟨i, hiS, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hiS' : i ∈ S' := mem_filter.mpr ⟨hiS, h1.symm ▸ hxC⟩
        exact hih.tail ⟨i, hiS', Or.inl ⟨h1, h2⟩⟩
      · have hyC : y ∈ compOf S w := hv
        have hiS' : i ∈ S' := mem_filter.mpr ⟨hiS, h1.symm ▸ hyC⟩
        exact hih.tail ⟨i, hiS', Or.inr ⟨h1, h2⟩⟩
  have hC_in : C ∈ comps S' := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (comps_nonempty hC)
    refine mem_image.mpr ⟨u, mem_univ u, ?_⟩
    ext v
    simp only [mem_compOf_iff]
    constructor
    · intro hrv
      have hrvS : reachS S u v := reachS_mono hsub hrv
      obtain ⟨w, _, rfl⟩ := mem_image.mp hC
      exact mem_compOf_iff.mpr ((mem_compOf_iff.mp hu).trans hrvS)
    · intro hv
      exact hreach_on_C u hu v hv
  have hle : C.card - 1 ≤ rank S' := by
    rw [rank_eq_sum]
    exact Finset.single_le_sum (f := fun X : Finset Vertex => X.card - 1) (fun _ _ => Nat.zero_le _) hC_in
  exact hle.trans (rank_le_card S')

lemma two_mul_compEdges_le (S : Finset (Fin 64)) {C : Finset Vertex} (hC : C ∈ comps S) :
    2 * (compEdges S C).card ≤ C.card * (C.card - 1) := by
  let f1 : Fin 64 → Vertex × Vertex := fun i => ((edgeAt i).1, (edgeAt i).2.1)
  let f2 : Fin 64 → Vertex × Vertex := fun i => ((edgeAt i).2.1, (edgeAt i).1)
  let A1 := (compEdges S C).image f1
  let A2 := (compEdges S C).image f2
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨j, _, hji⟩ := mem_image.mp hp2
    have h1 : (edgeAt j).2.1 = (edgeAt i).1 := congrArg Prod.fst hji
    have h2 : (edgeAt j).1 = (edgeAt i).2.1 := congrArg Prod.snd hji
    have hi : (edgeAt i).1.val < (edgeAt i).2.1.val := edgeAt_lt i
    have hj : (edgeAt j).1.val < (edgeAt j).2.1.val := edgeAt_lt j
    have e1 : (edgeAt j).2.1.val = (edgeAt i).1.val := congrArg Fin.val h1
    have e2 : (edgeAt j).1.val = (edgeAt i).2.1.val := congrArg Fin.val h2
    omega
  have hsub : A1 ∪ A2 ⊆ C.offDiag := by
    intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hp1
      obtain ⟨h1, h2⟩ := compEdges_both_mem hC hi
      exact mem_offDiag.mpr ⟨h1, h2, edgeAt_ne i⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hp2
      obtain ⟨h1, h2⟩ := compEdges_both_mem hC hi
      exact mem_offDiag.mpr ⟨h2, h1, (edgeAt_ne i).symm⟩
  have hc1 : A1.card = (compEdges S C).card := card_image_of_injective _ edgeAt_endpoints_inj
  have hc2 : A2.card = (compEdges S C).card := card_image_of_injective _ edgeAt_endpoints_swap_inj
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hc1, hc2, Finset.offDiag_card] at hcard
  have hmul : C.card * (C.card - 1) = C.card * C.card - C.card := by
    cases C.card with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  omega

lemma exists_sorted_three {C : Finset Vertex} (h3 : C.card = 3) :
    ∃ a b c : Vertex, a < b ∧ b < c ∧ C = {a, b, c} := by
  have hlen : (C.sort (· ≤ ·)).length = 3 := by simp [h3]
  have hnd : (C.sort (· ≤ ·)).Nodup := C.sort_nodup (· ≤ ·)
  have hst : (C.sort (· ≤ ·)).Pairwise (· ≤ ·) := C.pairwise_sort (· ≤ ·)
  rcases hl : C.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · rw [hl] at hlen; simp at hlen
  · rw [hl] at hlen; simp at hlen
  · rw [hl] at hlen; simp at hlen
  · rw [hl] at hst hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hst
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    refine ⟨a, b, c, lt_of_le_of_ne hst.1.1 hnd.1.1, lt_of_le_of_ne hst.2.1 hnd.2.1, ?_⟩
    ext v
    have hv : v ∈ C ↔ v ∈ [a, b, c] := by
      rw [← C.mem_sort (· ≤ ·), hl]
    simp [hv]
  · rw [hl] at hlen; simp at hlen

lemma exists_sorted_four {C : Finset Vertex} (h4 : C.card = 4) :
    ∃ a b c d : Vertex, a < b ∧ b < c ∧ c < d ∧ C = {a, b, c, d} := by
  have hlen : (C.sort (· ≤ ·)).length = 4 := by simp [h4]
  have hnd : (C.sort (· ≤ ·)).Nodup := C.sort_nodup (· ≤ ·)
  have hst : (C.sort (· ≤ ·)).Pairwise (· ≤ ·) := C.pairwise_sort (· ≤ ·)
  rcases hl : C.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · rw [hl] at hlen; simp at hlen
  · rw [hl] at hlen; simp at hlen
  · rw [hl] at hlen; simp at hlen
  · rw [hl] at hlen; simp at hlen
  · rw [hl] at hst hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hst
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    refine ⟨a, b, c, d,
      lt_of_le_of_ne hst.1.1 hnd.1.1,
      lt_of_le_of_ne hst.2.1.1 hnd.2.1.1,
      lt_of_le_of_ne hst.2.2.1 hnd.2.2.1, ?_⟩
    ext v
    have hv : v ∈ C ↔ v ∈ [a, b, c, d] := by
      rw [← C.mem_sort (· ≤ ·), hl]
    simp [hv]
  · rw [hl] at hlen; simp at hlen

lemma pairs_of_card_four_complete {S : Finset (Fin 64)} {a b c d : Vertex}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hS : ∀ i ∈ S, (edgeAt i).1 ∈ ({a, b, c, d} : Finset Vertex) ∧
                   (edgeAt i).2.1 ∈ ({a, b, c, d} : Finset Vertex)) :
    let P : Finset (Vertex × Vertex) := {(a, b), (a, c), (a, d), (b, c), (b, d), (c, d)}
    S.image (fun i => ((edgeAt i).1, (edgeAt i).2.1)) ⊆ P ∧ P.card = 6 := by
  intro P
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
    ⟨ne_of_lt hab, ne_of_lt (hab.trans hbc), ne_of_lt ((hab.trans hbc).trans hcd),
     ne_of_lt hbc, ne_of_lt (hbc.trans hcd), ne_of_lt hcd⟩
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨h1, h2⟩ := hS i hi
    have hlt := edgeAt_lt i
    simp only [mem_insert, mem_singleton] at h1 h2
    simp only [P, mem_insert, mem_singleton, Prod.mk.injEq]
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
      simp only [h1, h2] at hlt ⊢
    · exact False.elim (lt_irrefl _ hlt)
    · simp
    · simp
    · simp
    · exact False.elim (lt_asymm hab hlt)
    · exact False.elim (lt_irrefl _ hlt)
    · simp
    · simp
    · exact False.elim (lt_asymm (hab.trans hbc) hlt)
    · exact False.elim (lt_asymm hbc hlt)
    · exact False.elim (lt_irrefl _ hlt)
    · simp
    · exact False.elim (lt_asymm ((hab.trans hbc).trans hcd) hlt)
    · exact False.elim (lt_asymm (hbc.trans hcd) hlt)
    · exact False.elim (lt_asymm hcd hlt)
    · exact False.elim (lt_irrefl _ hlt)
  · simp [P, hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]

lemma compEdges_le_five_of_card_four (S : Finset (Fin 64)) {C : Finset Vertex}
    (hC : C ∈ comps S) (h4 : C.card = 4) : (compEdges S C).card ≤ 5 := by
  have hle6 : (compEdges S C).card ≤ 6 := by
    have := two_mul_compEdges_le S hC
    rw [h4] at this
    omega
  by_contra hgt
  have h6 : (compEdges S C).card = 6 := by omega
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := exists_sorted_four h4
  have hpair := pairs_of_card_four_complete hab hbc hcd (fun i hi => compEdges_both_mem hC hi)
  set P : Finset (Vertex × Vertex) := {(a, b), (a, c), (a, d), (b, c), (b, d), (c, d)}
  set img := (compEdges S {a, b, c, d}).image (fun i => ((edgeAt i).1, (edgeAt i).2.1))
  have himg_card : img.card = 6 := by
    rw [card_image_of_injective _ edgeAt_endpoints_inj, h6]
  have heq : img = P := Finset.eq_of_subset_of_card_le hpair.1 (by omega)
  have hasAdj (u v : Vertex) (hm : (u, v) ∈ P) : isAdj u v = true := by
    rw [← heq] at hm
    obtain ⟨i, _, hi⟩ := mem_image.mp hm
    exact (isAdj_iff u v).mpr ⟨i, Or.inl ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩⟩
  exact no_K4 a b c d hab hbc hcd
    ⟨hasAdj a b (by simp [P]), hasAdj a c (by simp [P]), hasAdj a d (by simp [P]),
     hasAdj b c (by simp [P]), hasAdj b d (by simp [P]), hasAdj c d (by simp [P])⟩

/-! ## Section 4: The 9-family partition of rank-≤3 edge subsets -/

def triEdgeSet (t : Vertex × Vertex × Vertex) : Finset (Fin 64) :=
  (triEdgeList t).toFinset

def sqEdgeSet (s : Vertex × Vertex × Vertex × Vertex) : Finset (Fin 64) :=
  (sqEdgeList s).toFinset

def diaEdgeSet (d : DiaData) : Finset (Fin 64) :=
  (diaEdgeList d).toFinset

lemma mem_triEdgeSet_iff {a b c : Vertex} {i : Fin 64} :
    i ∈ triEdgeSet (a, b, c) ↔
      edgeOfUnordered a b = some i ∨ edgeOfUnordered b c = some i ∨ edgeOfUnordered c a = some i := by
  simp [triEdgeSet, triEdgeList, eq_comm]

lemma mem_sqEdgeSet_iff {a b c d : Vertex} {i : Fin 64} :
    i ∈ sqEdgeSet (a, b, c, d) ↔
      edgeOfUnordered a b = some i ∨ edgeOfUnordered b c = some i ∨
      edgeOfUnordered c d = some i ∨ edgeOfUnordered d a = some i := by
  simp [sqEdgeSet, sqEdgeList, eq_comm]

lemma mem_diaEdgeSet_iff {d : DiaData} {i : Fin 64} :
    i ∈ diaEdgeSet d ↔ i ∈ triEdgeSet d.1 ∨ i ∈ triEdgeSet d.2 := by
  simp [diaEdgeSet, diaEdgeList, triEdgeSet]

lemma eq_of_perm_of_sorted {α : Type} [LinearOrder α] {l1 l2 : List α}
    (hp : l1.Perm l2) (h1 : l1.Pairwise (· ≤ ·)) (h2 : l2.Pairwise (· ≤ ·)) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => exact hp.nil_eq
  | cons a t1 ih =>
    cases l2 with
    | nil => exact (hp.symm.nil_eq).symm
    | cons b t2 =>
      have hab : a ≤ b := by
        have hb : b ∈ a :: t1 := hp.mem_iff.mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp hb with rfl | hbt
        · exact le_rfl
        · exact List.rel_of_pairwise_cons h1 hbt
      have hba : b ≤ a := by
        have ha : a ∈ b :: t2 := hp.mem_iff.mp (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha with rfl | hat
        · exact le_rfl
        · exact List.rel_of_pairwise_cons h2 hat
      have heq : a = b := le_antisymm hab hba
      subst heq
      congr 1
      exact ih ((List.perm_cons a).mp hp) (List.Pairwise.of_cons h1) (List.Pairwise.of_cons h2)

lemma sortEdges_eq_of_toFinset_eq {l1 l2 : List (Fin 64)}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : l1.toFinset = l2.toFinset) :
    sortEdges l1 = sortEdges l2 := by
  have hp1 : (sortEdges l1).Perm l1 := List.perm_insertionSort _ _
  have hp2 : (sortEdges l2).Perm l2 := List.perm_insertionSort _ _
  have hs1 : (sortEdges l1).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hs2 : (sortEdges l2).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hnd1 : (sortEdges l1).Nodup := hp1.nodup_iff.mpr h1
  have hnd2 : (sortEdges l2).Nodup := hp2.nodup_iff.mpr h2
  have hperm : (sortEdges l1).Perm (sortEdges l2) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    rw [hp1.mem_iff, hp2.mem_iff, ← List.mem_toFinset, ← List.mem_toFinset, heq]
  exact eq_of_perm_of_sorted hperm hs1 hs2

lemma triEdgeList_nodup {t} (ht : t ∈ allTris) : (triEdgeList t).Nodup ∧ (triEdgeList t).length = 3 := by
  have h : allTris.all (fun t => decide ((triEdgeList t).Nodup) && ((triEdgeList t).length == 3)) = true := by
    decide
  have := List.all_eq_true.mp h t ht
  simpa using this

lemma sqEdgeList_nodup {s} (hs : s ∈ allSqs) : (sqEdgeList s).Nodup ∧ (sqEdgeList s).length = 4 := by
  have h : allSqs.all (fun s => decide ((sqEdgeList s).Nodup) && ((sqEdgeList s).length == 4)) = true := by
    decide
  have := List.all_eq_true.mp h s hs
  simpa using this

lemma diaEdgeList_nodup {d} (hd : d ∈ allDias) : (diaEdgeList d).Nodup ∧ (diaEdgeList d).length = 5 := by
  have h : allDias.all (fun d => decide ((diaEdgeList d).Nodup) && ((diaEdgeList d).length == 5)) = true := by
    decide
  have := List.all_eq_true.mp h d hd
  simpa using this

lemma triEdgeSet_card {t} (ht : t ∈ allTris) : (triEdgeSet t).card = 3 := by
  obtain ⟨hnd, hlen⟩ := triEdgeList_nodup ht
  rw [triEdgeSet, List.toFinset_card_of_nodup hnd, hlen]

lemma sqEdgeSet_card {s} (hs : s ∈ allSqs) : (sqEdgeSet s).card = 4 := by
  obtain ⟨hnd, hlen⟩ := sqEdgeList_nodup hs
  rw [sqEdgeSet, List.toFinset_card_of_nodup hnd, hlen]

lemma diaEdgeSet_card {d} (hd : d ∈ allDias) : (diaEdgeSet d).card = 5 := by
  obtain ⟨hnd, hlen⟩ := diaEdgeList_nodup hd
  rw [diaEdgeSet, List.toFinset_card_of_nodup hnd, hlen]

lemma nodup_map_triEdgeSet : (allTris.map triEdgeSet).Nodup := by
  rw [List.nodup_map_iff_inj_on allTris_nodup]
  intro t1 h1 t2 h2 heq
  have hs := sortEdges_eq_of_toFinset_eq (triEdgeList_nodup h1).1 (triEdgeList_nodup h2).1 heq
  exact (List.nodup_map_iff_inj_on allTris_nodup).mp allTris_edgeList_nodup t1 h1 t2 h2 hs

lemma nodup_map_sqEdgeSet : (allSqs.map sqEdgeSet).Nodup := by
  rw [List.nodup_map_iff_inj_on allSqs_nodup]
  intro s1 h1 s2 h2 heq
  have hs := sortEdges_eq_of_toFinset_eq (sqEdgeList_nodup h1).1 (sqEdgeList_nodup h2).1 heq
  exact (List.nodup_map_iff_inj_on allSqs_nodup).mp allSqs_edgeList_nodup s1 h1 s2 h2 hs

lemma nodup_map_diaEdgeSet : (allDias.map diaEdgeSet).Nodup := by
  rw [List.nodup_map_iff_inj_on allDias_nodup]
  intro d1 h1 d2 h2 heq
  have hs := sortEdges_eq_of_toFinset_eq (diaEdgeList_nodup h1).1 (diaEdgeList_nodup h2).1 heq
  exact (List.nodup_map_iff_inj_on allDias_nodup).mp allDias_edgeList_nodup d1 h1 d2 h2 hs

def F0 : Finset (Finset (Fin 64)) := {∅}
def F1 : Finset (Finset (Fin 64)) := (Finset.univ : Finset (Fin 64)).powersetCard 1
def F2 : Finset (Finset (Fin 64)) := (Finset.univ : Finset (Fin 64)).powersetCard 2
def F3_tri : Finset (Finset (Fin 64)) := (allTris.map triEdgeSet).toFinset
def F3_for : Finset (Finset (Fin 64)) := (Finset.univ : Finset (Fin 64)).powersetCard 3 \ F3_tri
def F4_tri : Finset (Finset (Fin 64)) :=
  F3_tri.biUnion fun T => (Finset.univ \ T).image (fun i => insert i T)
def F4_sq_even : Finset (Finset (Fin 64)) := (evenSqs.map sqEdgeSet).toFinset
def F4_sq_odd : Finset (Finset (Fin 64)) := (oddSqs.map sqEdgeSet).toFinset
def F5_dia : Finset (Finset (Fin 64)) := (allDias.map diaEdgeSet).toFinset

lemma triEdgeSet_verts {t} {i : Fin 64} (hi : i ∈ triEdgeSet t) :
    (edgeAt i).1 ∈ ({t.1, t.2.1, t.2.2} : Finset Vertex) ∧
    (edgeAt i).2.1 ∈ ({t.1, t.2.1, t.2.2} : Finset Vertex) := by
  rcases mem_triEdgeSet_iff.mp hi with h | h | h <;>
    rcases (edgeOfUnordered_some_iff _ _ i).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [h1, h2]

lemma tri_of_three_verts {S : Finset (Fin 64)} {a b c : Vertex}
    (hab : a < b) (hbc : b < c) (hcard : S.card = 3)
    (hS : ∀ i ∈ S, (edgeAt i).1 ∈ ({a, b, c} : Finset Vertex) ∧
                   (edgeAt i).2.1 ∈ ({a, b, c} : Finset Vertex)) :
    (a, b, c) ∈ allTris ∧ S = triEdgeSet (a, b, c) := by
  let P : Finset (Vertex × Vertex) := {(a, b), (a, c), (b, c)}
  have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c := ⟨ne_of_lt hab, ne_of_lt (hab.trans hbc), ne_of_lt hbc⟩
  have hPcard : P.card = 3 := by simp [P, hne.1, hne.2.2]
  have hsub : S.image (fun i => ((edgeAt i).1, (edgeAt i).2.1)) ⊆ P := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨h1, h2⟩ := hS i hi
    have hlt := edgeAt_lt i
    simp only [mem_insert, mem_singleton] at h1 h2
    simp only [P, mem_insert, mem_singleton, Prod.mk.injEq]
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp only [h1, h2] at hlt ⊢
    · exact False.elim (lt_irrefl _ hlt)
    · simp
    · simp
    · exact False.elim (lt_asymm hab hlt)
    · exact False.elim (lt_irrefl _ hlt)
    · simp
    · exact False.elim (lt_asymm (hab.trans hbc) hlt)
    · exact False.elim (lt_asymm hbc hlt)
    · exact False.elim (lt_irrefl _ hlt)
  have himg_card : (S.image (fun i => ((edgeAt i).1, (edgeAt i).2.1))).card = 3 := by
    rw [card_image_of_injective _ edgeAt_endpoints_inj, hcard]
  have heq : S.image (fun i => ((edgeAt i).1, (edgeAt i).2.1)) = P :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hasEdge (u v : Vertex) (hm : (u, v) ∈ P) : ∃ i ∈ S, edgeOfUnordered u v = some i := by
    rw [← heq] at hm
    obtain ⟨i, hi, hp⟩ := mem_image.mp hm
    exact ⟨i, hi, (edgeOfUnordered_some_iff u v i).mpr
      (Or.inl ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩)⟩
  obtain ⟨i1, hi1, he1⟩ := hasEdge a b (by simp [P])
  obtain ⟨i2, hi2, he2⟩ := hasEdge b c (by simp [P])
  obtain ⟨i3, hi3, he3⟩ := hasEdge a c (by simp [P])
  have hmemT : (a, b, c) ∈ allTris := (mem_allTris_iff a b c).mpr
    ⟨hab, hbc,
     (isAdj_iff a b).mpr ⟨i1, (edgeOfUnordered_some_iff a b i1).mp he1⟩,
     (isAdj_iff a c).mpr ⟨i3, (edgeOfUnordered_some_iff a c i3).mp he3⟩,
     (isAdj_iff b c).mpr ⟨i2, (edgeOfUnordered_some_iff b c i2).mp he2⟩⟩
  refine ⟨hmemT, ?_⟩
  have hsubT : triEdgeSet (a, b, c) ⊆ S := by
    intro i hi
    rcases mem_triEdgeSet_iff.mp hi with h | h | h
    · rw [he1] at h; cases Option.some.inj h; exact hi1
    · rw [he2] at h; cases Option.some.inj h; exact hi2
    · have he3' : edgeOfUnordered c a = some i3 :=
        (edgeOfUnordered_some_iff c a i3).mpr (((edgeOfUnordered_some_iff a c i3).mp he3).symm)
      rw [he3'] at h; cases Option.some.inj h; exact hi3
  exact (Finset.eq_of_subset_of_card_le hsubT (by rw [triEdgeSet_card hmemT, hcard])).symm

lemma tri_share_two_edges_eq {T1 T2 : Finset (Fin 64)} (h1 : T1 ∈ F3_tri) (h2 : T2 ∈ F3_tri)
    (hinter : 2 ≤ (T1 ∩ T2).card) : T1 = T2 := by
  obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
  obtain ⟨t2, ht2, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (triEdgeSet t1 ∩ triEdgeSet t2).card)
  have hi1 := (mem_inter.mp hi).1
  have hi2 := (mem_inter.mp hi).2
  have hj1 := (mem_inter.mp hj).1
  have hj2 := (mem_inter.mp hj).2
  let V1 : Finset Vertex := {t1.1, t1.2.1, t1.2.2}
  let V2 : Finset Vertex := {t2.1, t2.2.1, t2.2.2}
  let E : Finset Vertex := {(edgeAt i).1, (edgeAt i).2.1, (edgeAt j).1, (edgeAt j).2.1}
  have hE1 : E ⊆ V1 := by
    intro v hv
    obtain ⟨a1, a2⟩ := triEdgeSet_verts hi1
    obtain ⟨b1, b2⟩ := triEdgeSet_verts hj1
    simp only [E, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hE2 : E ⊆ V2 := by
    intro v hv
    obtain ⟨a1, a2⟩ := triEdgeSet_verts hi2
    obtain ⟨b1, b2⟩ := triEdgeSet_verts hj2
    simp only [E, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hEcard : 3 ≤ E.card := by
    by_contra hlt
    have hle2 : E.card ≤ 2 := by omega
    have hsub2 : E ⊆ {(edgeAt i).1, (edgeAt i).2.1} := by
      have h2sub : ({(edgeAt i).1, (edgeAt i).2.1} : Finset Vertex) ⊆ E := by
        intro v hv; simp only [E, mem_insert, mem_singleton] at hv ⊢; rcases hv with rfl | rfl <;> simp
      have h2card : ({(edgeAt i).1, (edgeAt i).2.1} : Finset Vertex).card = 2 := by
        simp [edgeAt_ne i]
      exact (Finset.eq_of_subset_of_card_le h2sub (by omega)).symm.subset
    have hj1m : (edgeAt j).1 ∈ ({(edgeAt i).1, (edgeAt i).2.1} : Finset Vertex) :=
      hsub2 (by simp [E])
    have hj2m : (edgeAt j).2.1 ∈ ({(edgeAt i).1, (edgeAt i).2.1} : Finset Vertex) :=
      hsub2 (by simp [E])
    simp only [mem_insert, mem_singleton] at hj1m hj2m
    rcases hj1m with e1 | e1 <;> rcases hj2m with e2 | e2
    · exact edgeAt_ne j (e1.trans e2.symm)
    · exact hij (edgeAt_pair_inj e1.symm e2.symm)
    · exact hij (edgeAt_unordered_inj (Or.inr ⟨e2.symm, e1.symm⟩))
    · exact edgeAt_ne j (e1.trans e2.symm)
  obtain ⟨ha1, hb1, _, _, _⟩ := (mem_allTris_iff t1.1 t1.2.1 t1.2.2).mp ht1
  obtain ⟨ha2, hb2, _, _, _⟩ := (mem_allTris_iff t2.1 t2.2.1 t2.2.2).mp ht2
  have hV1c : V1.card = 3 := by
    simp [V1, ne_of_lt ha1, ne_of_lt (ha1.trans hb1), ne_of_lt hb1]
  have hV2c : V2.card = 3 := by
    simp [V2, ne_of_lt ha2, ne_of_lt (ha2.trans hb2), ne_of_lt hb2]
  have hVeq : V1 = V2 :=
    (Finset.eq_of_subset_of_card_le hE1 (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le hE2 (by omega))
  have ht_eq : t1 = t2 := by
    have hv1 : t1.1 = t2.1 ∧ t1.2.1 = t2.2.1 ∧ t1.2.2 = t2.2.2 := by
      have hs1 : [t1.1, t1.2.1, t1.2.2].Pairwise (· ≤ ·) := by
        simp [le_of_lt ha1, le_of_lt (ha1.trans hb1), le_of_lt hb1]
      have hs2 : [t2.1, t2.2.1, t2.2.2].Pairwise (· ≤ ·) := by
        simp [le_of_lt ha2, le_of_lt (ha2.trans hb2), le_of_lt hb2]
      have hnd1 : [t1.1, t1.2.1, t1.2.2].Nodup := by
        simp [ne_of_lt ha1, ne_of_lt (ha1.trans hb1), ne_of_lt hb1]
      have hnd2 : [t2.1, t2.2.1, t2.2.2].Nodup := by
        simp [ne_of_lt ha2, ne_of_lt (ha2.trans hb2), ne_of_lt hb2]
      have hperm : [t1.1, t1.2.1, t1.2.2].Perm [t2.1, t2.2.1, t2.2.2] := by
        rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
        intro x
        have : x ∈ V1 ↔ x ∈ V2 := by rw [hVeq]
        simpa [V1, V2] using this
      have hleq := eq_of_perm_of_sorted hperm hs1 hs2
      simp only [List.cons.injEq, and_true] at hleq
      exact hleq
    rcases t1 with ⟨a1, b1, c1⟩
    rcases t2 with ⟨a2, b2, c2⟩
    simp only at hv1
    rcases hv1 with ⟨rfl, rfl, rfl⟩
    rfl
  rw [ht_eq]

lemma F4_tri_disjoint_sq : Disjoint F4_tri (F4_sq_even ∪ F4_sq_odd) := by
  rw [Finset.disjoint_left]
  intro S htri hsq
  obtain ⟨T, hT, hST⟩ := mem_biUnion.mp htri
  obtain ⟨e, _, rfl⟩ := mem_image.mp hST
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
  have hsq' : ∃ s ∈ allSqs, sqEdgeSet s = insert e (triEdgeSet t) := by
    rcases mem_union.mp hsq with h | h
    · obtain ⟨s, hs, hseq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ⟨s, (perm_sortSqs allSqs).mem_iff.mp (List.mem_filter.mp hs).1, hseq⟩
    · obtain ⟨s, hs, hseq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ⟨s, (perm_sortSqs allSqs).mem_iff.mp (List.mem_filter.mp hs).1, hseq⟩
  obtain ⟨⟨a, b, c, d⟩, hs, hseq⟩ := hsq'
  obtain ⟨hab, hbd, _, hcb, hcd, _, _, _, _⟩ := (mem_allSqs_iff a b c d).mp hs
  -- A 4-cycle `(a, b, c, d)` is bipartite with parts `{a, c}` and `{b, d}`, so it contains no triangle.
  have hsub : triEdgeSet t ⊆ sqEdgeSet (a, b, c, d) := by rw [hseq]; exact subset_insert _ _
  let col (v : Vertex) : Bool := decide (v = a ∨ v = c)
  have hca : col a = true := by simp [col]
  have hcc : col c = true := by simp [col]
  have hcb_col : col b = false := by simp [col, ne_of_gt hab, hcb.symm]
  have hcd_col : col d = false := by simp [col, ne_of_gt (hab.trans hbd), hcd.symm]
  have hbip (i : Fin 64) (hi : i ∈ sqEdgeSet (a, b, c, d)) : col (edgeAt i).1 ≠ col (edgeAt i).2.1 := by
    rcases mem_sqEdgeSet_iff.mp hi with h | h | h | h <;>
      rcases (edgeOfUnordered_some_iff _ _ i).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2, hca, hcc, hcb_col, hcd_col]
  obtain ⟨_, _, hadj1, hadj2, hadj3⟩ := (mem_allTris_iff t.1 t.2.1 t.2.2).mp ht
  have diffCol (u v : Vertex) (h : isAdj u v = true)
      (hm : ∀ i, edgeOfUnordered u v = some i → i ∈ triEdgeSet t) : col u ≠ col v := by
    obtain ⟨i, hi⟩ := (isAdj_iff u v).mp h
    have hbi := hbip i (hsub (hm i ((edgeOfUnordered_some_iff u v i).mpr hi)))
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbi
    · exact hbi.symm
  have c12 := diffCol t.1 t.2.1 hadj1 (fun i hi => mem_triEdgeSet_iff.mpr (Or.inl hi))
  have c23 := diffCol t.2.1 t.2.2 hadj3 (fun i hi => mem_triEdgeSet_iff.mpr (Or.inr (Or.inl hi)))
  have c31 := diffCol t.2.2 t.1 (by
    obtain ⟨i, hi⟩ := (isAdj_iff t.1 t.2.2).mp hadj2
    exact (isAdj_iff t.2.2 t.1).mpr ⟨i, hi.symm⟩) (fun i hi => mem_triEdgeSet_iff.mpr (Or.inr (Or.inr hi)))
  cases h1 : col t.1 <;> cases h2 : col t.2.1 <;> cases h3 : col t.2.2 <;> simp_all

lemma F4_sq_disjoint : Disjoint F4_sq_even F4_sq_odd := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  obtain ⟨s1, hs1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
  obtain ⟨s2, hs2, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
  have hm1 : s1 ∈ allSqs := (perm_sortSqs allSqs).mem_iff.mp (List.mem_filter.mp hs1).1
  have hm2 : s2 ∈ allSqs := (perm_sortSqs allSqs).mem_iff.mp (List.mem_filter.mp hs2).1
  have hs_eq : s1 = s2 :=
    (List.nodup_map_iff_inj_on allSqs_nodup).mp nodup_map_sqEdgeSet s1 hm1 s2 hm2 heq.symm
  subst hs_eq
  have hb1 := (List.mem_filter.mp hs1).2
  have hb2 := (List.mem_filter.mp hs2).2
  simp [hb2] at hb1

lemma card_le_five_of_rank_le_three {S : Finset (Fin 64)} (hr : rank S ≤ 3) : S.card ≤ 5 := by
  rw [rank_eq_sum] at hr
  have hmax : ∀ C ∈ comps S, C.card ≤ 4 := by
    intro C hC
    have := Finset.single_le_sum (f := fun X : Finset Vertex => X.card - 1) (fun _ _ => Nat.zero_le _) hC
    omega
  by_cases h4 : ∃ C ∈ comps S, C.card = 4
  · obtain ⟨C, hC, hC4⟩ := h4
    have hother : ∀ C' ∈ comps S, C' ≠ C → C'.card = 1 := by
      intro C' hC' hne
      have hsum : (C.card - 1) + (C'.card - 1) ≤ ∑ X ∈ comps S, (X.card - 1) := by
        have hsub : ({C, C'} : Finset (Finset Vertex)) ⊆ comps S := by
          intro X hX; simp only [mem_insert, mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun X : Finset Vertex => X.card - 1)
          hsub (fun _ _ _ => Nat.zero_le _)
        simpa [hne.symm] using this
      have := comps_nonempty hC'
      omega
    have hS : S.card = (compEdges S C).card := by
      rw [← sum_compEdges_card S, Finset.sum_eq_single C]
      · intro C' hC' hne
        have h1 := hother C' hC' hne
        have := two_mul_compEdges_le S hC'
        rw [h1] at this
        omega
      · intro h; exact False.elim (h hC)
    rw [hS]
    exact compEdges_le_five_of_card_four S hC hC4
  · push Not at h4
    have hle3 : ∀ C ∈ comps S, C.card ≤ 3 := fun C hC =>
      Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (hmax C hC) (h4 C hC))
    by_cases h3 : ∃ C ∈ comps S, C.card = 3
    · obtain ⟨C, hC, hC3⟩ := h3
      have hrest : ∑ C' ∈ (comps S).erase C, (C'.card - 1) ≤ 1 := by
        have := Finset.add_sum_erase (comps S) (fun X => X.card - 1) hC
        omega
      have hrest_e : ∑ C' ∈ (comps S).erase C, (compEdges S C').card ≤ 1 := by
        have hle2 : ∀ C' ∈ (comps S).erase C, C'.card ≤ 2 := by
          intro C' hC'
          have := Finset.single_le_sum (f := fun X : Finset Vertex => X.card - 1)
            (fun _ _ => Nat.zero_le _) hC'
          omega
        calc ∑ C' ∈ (comps S).erase C, (compEdges S C').card
            ≤ ∑ C' ∈ (comps S).erase C, (C'.card - 1) := by
              apply Finset.sum_le_sum
              intro C' hC'
              have hc' := hle2 C' hC'
              have hne' := comps_nonempty (mem_of_mem_erase hC')
              have h2' := two_mul_compEdges_le S (mem_of_mem_erase hC')
              rcases (by omega : C'.card = 1 ∨ C'.card = 2) with hcard | hcard <;>
                rw [hcard] at h2' <;> omega
          _ ≤ 1 := hrest
      have hCe : (compEdges S C).card ≤ 3 := by
        have h2 := two_mul_compEdges_le S hC
        rw [hC3] at h2; omega
      have htot := Finset.add_sum_erase (comps S) (fun X => (compEdges S X).card) hC
      rw [sum_compEdges_card S] at htot
      omega
    · push Not at h3
      have hle2 : ∀ C ∈ comps S, C.card ≤ 2 := fun C hC =>
        Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (hle3 C hC) (h3 C hC))
      have hS_le : S.card ≤ ∑ C ∈ comps S, (C.card - 1) := by
        rw [← sum_compEdges_card S]
        apply Finset.sum_le_sum
        intro C hC
        have hc := hle2 C hC
        have hne := comps_nonempty hC
        have h2 := two_mul_compEdges_le S hC
        rcases (by omega : C.card = 1 ∨ C.card = 2) with hcard | hcard <;>
          rw [hcard] at h2 <;> omega
      omega

lemma rank_eq_card_of_card_le_two {S : Finset (Fin 64)} (h : S.card ≤ 2) : rank S = S.card := by
  have hle := rank_le_card S
  by_contra hne
  have hlt : rank S < S.card := by omega
  rw [rank_eq_sum] at hlt
  rw [← sum_compEdges_card S] at hlt
  have hex : ∃ C ∈ comps S, C.card - 1 < (compEdges S C).card := by
    by_contra hall
    push Not at hall
    have := Finset.sum_le_sum hall
    omega
  obtain ⟨C, hC, hgt⟩ := hex
  have h2 := two_mul_compEdges_le S hC
  have hCge3 : 3 ≤ C.card := by
    have hne' := comps_nonempty hC
    by_contra hc
    rcases (by omega : C.card = 1 ∨ C.card = 2) with hcard | hcard <;>
      rw [hcard] at h2 hgt <;> omega
  have hCe : (compEdges S C).card ≤ S.card := card_le_card (filter_subset _ _)
  omega

lemma card_three_forest_or_tri {S : Finset (Fin 64)} (h3 : S.card = 3) (hnt : S ∉ F3_tri) :
    rank S = 3 := by
  have hle := rank_le_card S
  by_contra hne
  have hlt : rank S < 3 := by omega
  rw [rank_eq_sum] at hlt
  have hex : ∃ C ∈ comps S, C.card - 1 < (compEdges S C).card := by
    by_contra hall
    push Not at hall
    have := Finset.sum_le_sum hall
    rw [sum_compEdges_card S, h3] at this
    omega
  obtain ⟨C, hC, hgt⟩ := hex
  have hC_le3 : C.card ≤ 3 := by
    have := Finset.single_le_sum (f := fun X : Finset Vertex => X.card - 1)
      (fun _ _ => Nat.zero_le _) hC
    omega
  have h2 := two_mul_compEdges_le S hC
  have hC3 : C.card = 3 := by
    have hne' := comps_nonempty hC
    by_contra hc
    rcases (by omega : C.card = 1 ∨ C.card = 2) with hcard | hcard <;>
      rw [hcard] at h2 hgt <;> omega
  have hCe3 : (compEdges S C).card = 3 := by
    have hleS : (compEdges S C).card ≤ 3 := (card_le_card (filter_subset _ _)).trans h3.le
    omega
  have hSeq : compEdges S C = S :=
    Finset.eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_three hC3
  have htri := tri_of_three_verts hab hbc h3 (fun i hi => by
    rw [← hSeq] at hi; exact compEdges_both_mem hC hi)
  exact hnt (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b, c), htri.1, htri.2.symm⟩))

def cnt6 (b01 b02 b03 b12 b13 b23 : Bool) : ℕ :=
  (if b01 then 1 else 0) + (if b02 then 1 else 0) + (if b03 then 1 else 0) +
  (if b12 then 1 else 0) + (if b13 then 1 else 0) + (if b23 then 1 else 0)

lemma bool6_card4 : ∀ b01 b02 b03 b12 b13 b23 : Bool,
    cnt6 b01 b02 b03 b12 b13 b23 = 4 →
    (b01 && b02 && b12) || (b01 && b03 && b13) || (b02 && b03 && b23) || (b12 && b13 && b23) ||
    (b01 && b12 && b23 && b03) || (b01 && b13 && b23 && b02) || (b02 && b12 && b13 && b03) = true := by
  decide

lemma bool6_card5 : ∀ b01 b02 b03 b12 b13 b23 : Bool,
    cnt6 b01 b02 b03 b12 b13 b23 = 5 →
    (b01 && b02 && b12) || (b01 && b03 && b13) || (b02 && b03 && b23) || (b12 && b13 && b23) = true := by
  decide

lemma card_eq_cnt6 {v0 v1 v2 v3 : Vertex} (h01 : v0 < v1) (h12 : v1 < v2) (h23 : v2 < v3)
    {img : Finset (Vertex × Vertex)}
    (hsub : img ⊆ ({(v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)} : Finset (Vertex × Vertex))) :
    img.card = cnt6 (decide ((v0, v1) ∈ img)) (decide ((v0, v2) ∈ img)) (decide ((v0, v3) ∈ img))
                    (decide ((v1, v2) ∈ img)) (decide ((v1, v3) ∈ img)) (decide ((v2, v3) ∈ img)) := by
  let P : Finset (Vertex × Vertex) := {(v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)}
  have heq : img = P.filter (· ∈ img) := by
    ext x; simp only [mem_filter]; exact ⟨fun hx => ⟨hsub hx, hx⟩, fun h => h.2⟩
  have hne01 : v0 ≠ v1 := ne_of_lt h01
  have hne02 : v0 ≠ v2 := ne_of_lt (h01.trans h12)
  have hne12 : v1 ≠ v2 := ne_of_lt h12
  have hne13 : v1 ≠ v3 := ne_of_lt (h12.trans h23)
  have hne23 : v2 ≠ v3 := ne_of_lt h23
  have hcard_eq : img.card = (P.filter (· ∈ img)).card := congrArg Finset.card heq
  rw [hcard_eq, Finset.card_filter]
  unfold P cnt6
  simp only [Finset.sum_insert, Finset.sum_singleton, mem_insert, mem_singleton,
    Prod.mk.injEq, hne01, hne02, hne12, hne13, hne23,
    and_false, false_and, or_self, not_false_eq_true, decide_eq_true_eq]
  omega

lemma card_four_classify {S : Finset (Fin 64)} (h4 : S.card = 4) (hr : rank S ≤ 3) :
    S ∈ F4_tri ∨ S ∈ F4_sq_even ∨ S ∈ F4_sq_odd := by
  rw [rank_eq_sum] at hr
  have hmax : ∀ C ∈ comps S, C.card ≤ 4 := by
    intro C hC
    have := Finset.single_le_sum (f := fun X : Finset Vertex => X.card - 1) (fun _ _ => Nat.zero_le _) hC
    omega
  by_cases hc4 : ∃ C ∈ comps S, C.card = 4
  · obtain ⟨C, hC, hC4⟩ := hc4
    have hother : ∀ C' ∈ comps S, C' ≠ C → C'.card = 1 := by
      intro C' hC' hne
      have hsub : ({C, C'} : Finset (Finset Vertex)) ⊆ comps S := by
        intro X hX; simp only [mem_insert, mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun X : Finset Vertex => X.card - 1)
        hsub (fun _ _ _ => Nat.zero_le _)
      simp only [Finset.sum_pair hne.symm] at hsum
      have := comps_nonempty hC'
      omega
    have hSeq : compEdges S C = S := by
      have hcard_eq : S.card = (compEdges S C).card := by
        rw [← sum_compEdges_card S]
        exact Finset.sum_eq_single C (fun C' hC' hne => by
          have h1 := hother C' hC' hne
          have := two_mul_compEdges_le S hC'
          rw [h1] at this; omega) (fun h => False.elim (h hC))
      exact Finset.eq_of_subset_of_card_le (filter_subset _ _) hcard_eq.le
    obtain ⟨v0, v1, v2, v3, h01, h12, h23, rfl⟩ := exists_sorted_four hC4
    have hverts : ∀ i ∈ S, (edgeAt i).1 ∈ ({v0, v1, v2, v3} : Finset Vertex) ∧
                           (edgeAt i).2.1 ∈ ({v0, v1, v2, v3} : Finset Vertex) := by
      intro i hi; rw [← hSeq] at hi; exact compEdges_both_mem hC hi
    have hpair := pairs_of_card_four_complete h01 h12 h23 hverts
    set P : Finset (Vertex × Vertex) := {(v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)}
    set img := S.image (fun i => ((edgeAt i).1, (edgeAt i).2.1))
    have himg_card : img.card = 4 := by
      rw [card_image_of_injective _ edgeAt_endpoints_inj, h4]
    -- Helper: if 3 of {v0,v1,v2,v3} have all 3 pairs in img, then S ∈ F4_tri
    have mkTri (a b c : Vertex) (hab : a < b) (hbc : b < c)
        (p1 : (a, b) ∈ img) (p2 : (a, c) ∈ img) (p3 : (b, c) ∈ img) : S ∈ F4_tri := by
      obtain ⟨i1, hi1, hp1⟩ := mem_image.mp p1
      obtain ⟨i2, hi2, hp2⟩ := mem_image.mp p2
      obtain ⟨i3, hi3, hp3⟩ := mem_image.mp p3
      let T : Finset (Fin 64) := {i1, i2, i3}
      have hne12 : i1 ≠ i2 := fun h => by
        subst h; exact ne_of_lt hbc ((congrArg Prod.snd hp1).symm.trans (congrArg Prod.snd hp2))
      have hne13 : i1 ≠ i3 := fun h => by
        subst h; exact ne_of_lt hab ((congrArg Prod.fst hp1).symm.trans (congrArg Prod.fst hp3))
      have hne23 : i2 ≠ i3 := fun h => by
        subst h; exact ne_of_lt hab ((congrArg Prod.fst hp2).symm.trans (congrArg Prod.fst hp3))
      have hTcard : T.card = 3 := by simp [T, hne12, hne13, hne23]
      have hTsub : T ⊆ S := by
        intro x hx; simp only [T, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hTv : ∀ i ∈ T, (edgeAt i).1 ∈ ({a, b, c} : Finset Vertex) ∧
                          (edgeAt i).2.1 ∈ ({a, b, c} : Finset Vertex) := by
        intro x hx; simp only [T, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨by simp [(Prod.mk.inj hp1).1], by simp [(Prod.mk.inj hp1).2]⟩
        · exact ⟨by simp [(Prod.mk.inj hp2).1], by simp [(Prod.mk.inj hp2).2]⟩
        · exact ⟨by simp [(Prod.mk.inj hp3).1], by simp [(Prod.mk.inj hp3).2]⟩
      obtain ⟨hmT, hTeq⟩ := tri_of_three_verts hab hbc hTcard hTv
      have hdiff : (S \ T).card = 1 := by
        rw [card_sdiff, inter_eq_left.mpr hTsub, h4, hTcard]
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff
      have heS : e ∈ S ∧ e ∉ T := mem_sdiff.mp (by rw [he]; simp)
      have hSeqT : S = insert e T := by
        ext x
        simp only [mem_insert]
        by_cases hxT : x ∈ T
        · exact ⟨fun _ => Or.inr hxT, fun _ => hTsub hxT⟩
        · constructor
          · intro hxS
            have : x ∈ S \ T := mem_sdiff.mpr ⟨hxS, hxT⟩
            rw [he, mem_singleton] at this
            exact Or.inl this
          · rintro (rfl | h)
            · exact heS.1
            · exact False.elim (hxT h)
      rw [hSeqT]
      exact mem_biUnion.mpr ⟨T, List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b, c), hmT, hTeq.symm⟩),
        mem_image.mpr ⟨e, mem_sdiff.mpr ⟨mem_univ e, heS.2⟩, rfl⟩⟩
    -- Helper: if 4 edges form a 4-cycle (a, b, c, d), then S ∈ F4_sq_even ∨ S ∈ F4_sq_odd
    have mkSq (a b c d : Vertex) (hab : a < b) (hbd : b < d) (hac : a < c) (hcb : c ≠ b) (hcd : c ≠ d)
        (e1 : (a, b) ∈ img ∨ (b, a) ∈ img) (e2 : (b, c) ∈ img ∨ (c, b) ∈ img)
        (e3 : (c, d) ∈ img ∨ (d, c) ∈ img) (e4 : (d, a) ∈ img ∨ (a, d) ∈ img) :
        S ∈ F4_sq_even ∨ S ∈ F4_sq_odd := by
      have hasE (u v : Vertex) (h : (u, v) ∈ img ∨ (v, u) ∈ img) :
          ∃ i ∈ S, edgeOfUnordered u v = some i := by
        rcases h with h | h
        · obtain ⟨i, hi, hp⟩ := mem_image.mp h
          exact ⟨i, hi, (edgeOfUnordered_some_iff u v i).mpr
            (Or.inl ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩)⟩
        · obtain ⟨i, hi, hp⟩ := mem_image.mp h
          exact ⟨i, hi, (edgeOfUnordered_some_iff u v i).mpr
            (Or.inr ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩)⟩
      obtain ⟨i1, hi1, he1⟩ := hasE a b e1
      obtain ⟨i2, hi2, he2⟩ := hasE b c e2
      obtain ⟨i3, hi3, he3⟩ := hasE c d e3
      obtain ⟨i4, hi4, he4⟩ := hasE d a e4
      have hs : (a, b, c, d) ∈ allSqs := (mem_allSqs_iff a b c d).mpr
        ⟨hab, hbd, hac, hcb, hcd,
         (isAdj_iff a b).mpr ⟨i1, (edgeOfUnordered_some_iff a b i1).mp he1⟩,
         (isAdj_iff b c).mpr ⟨i2, (edgeOfUnordered_some_iff b c i2).mp he2⟩,
         (isAdj_iff c d).mpr ⟨i3, (edgeOfUnordered_some_iff c d i3).mp he3⟩,
         (isAdj_iff a d).mpr ⟨i4, ((edgeOfUnordered_some_iff d a i4).mp he4).symm⟩⟩
      have hsubSq : sqEdgeSet (a, b, c, d) ⊆ S := by
        intro x hx
        rcases mem_sqEdgeSet_iff.mp hx with h | h | h | h
        · rw [he1] at h; cases Option.some.inj h; exact hi1
        · rw [he2] at h; cases Option.some.inj h; exact hi2
        · rw [he3] at h; cases Option.some.inj h; exact hi3
        · rw [he4] at h; cases Option.some.inj h; exact hi4
      have hSeqSq : S = sqEdgeSet (a, b, c, d) :=
        (Finset.eq_of_subset_of_card_le hsubSq (by rw [sqEdgeSet_card hs, h4])).symm
      rw [hSeqSq]
      have hsorted : (a, b, c, d) ∈ sortSqs allSqs := (perm_sortSqs allSqs).mem_iff.mpr hs
      by_cases htw : sqIsTwisted (a, b, c, d) = true
      · right
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b, c, d),
          List.mem_filter.mpr ⟨hsorted, htw⟩, rfl⟩)
      · left
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b, c, d),
          List.mem_filter.mpr ⟨hsorted, by simp [htw]⟩, rfl⟩)
    -- Every 4-element subset of the 6 pairs on 4 vertices contains a triangle or forms a 4-cycle.
    have hcnt := (card_eq_cnt6 h01 h12 h23 hpair.1).symm.trans himg_card
    have hdisj := bool6_card4 _ _ _ _ _ _ hcnt
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdisj
    rcases hdisj with (((((⟨⟨m01, m02⟩, m12⟩ | ⟨⟨m01, m03⟩, m13⟩) | ⟨⟨m02, m03⟩, m23⟩) | ⟨⟨m12, m13⟩, m23⟩) |
      ⟨⟨⟨m01, m12⟩, m23⟩, m03⟩) | ⟨⟨⟨m01, m13⟩, m23⟩, m02⟩) | ⟨⟨⟨m02, m12⟩, m13⟩, m03⟩
    · exact Or.inl (mkTri v0 v1 v2 h01 h12 m01 m02 m12)
    · exact Or.inl (mkTri v0 v1 v3 h01 (h12.trans h23) m01 m03 m13)
    · exact Or.inl (mkTri v0 v2 v3 (h01.trans h12) h23 m02 m03 m23)
    · exact Or.inl (mkTri v1 v2 v3 h12 h23 m12 m13 m23)
    · exact Or.inr (mkSq v0 v1 v2 v3 h01 (h12.trans h23) (h01.trans h12) (ne_of_gt h12) (ne_of_lt h23)
        (Or.inl m01) (Or.inl m12) (Or.inl m23) (Or.inr m03))
    · exact Or.inr (mkSq v0 v1 v3 v2 h01 h12 (h01.trans (h12.trans h23)) (ne_of_gt (h12.trans h23)) (ne_of_gt h23)
        (Or.inl m01) (Or.inl m13) (Or.inr m23) (Or.inr m02))
    · exact Or.inr (mkSq v0 v2 v1 v3 (h01.trans h12) h23 h01 (ne_of_lt h12) (ne_of_lt (h12.trans h23))
        (Or.inl m02) (Or.inr m12) (Or.inl m13) (Or.inr m03))
  · push Not at hc4
    have hle3 : ∀ C ∈ comps S, C.card ≤ 3 := fun C hC =>
      Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (hmax C hC) (hc4 C hC))
    have hex : ∃ C ∈ comps S, C.card - 1 < (compEdges S C).card := by
      by_contra hall
      push Not at hall
      have := Finset.sum_le_sum hall
      rw [sum_compEdges_card S, h4] at this
      omega
    obtain ⟨C, hC, hgt⟩ := hex
    have h2 := two_mul_compEdges_le S hC
    have hC3 : C.card = 3 := by
      have hne := comps_nonempty hC
      have hc := hle3 C hC
      by_contra h
      rcases (by omega : C.card = 1 ∨ C.card = 2) with hcard | hcard <;>
        rw [hcard] at h2 hgt <;> omega
    have hCe3 : (compEdges S C).card = 3 := by
      rw [hC3] at h2 hgt; omega
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_three hC3
    obtain ⟨hmT, hTeq⟩ := tri_of_three_verts hab hbc hCe3 (fun i hi => compEdges_both_mem hC hi)
    have hTsub : compEdges S {a, b, c} ⊆ S := filter_subset _ _
    have hdiff : (S \ compEdges S {a, b, c}).card = 1 := by
      rw [card_sdiff, inter_eq_left.mpr hTsub, h4, hCe3]
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff
    have heS : e ∈ S ∧ e ∉ compEdges S {a, b, c} := mem_sdiff.mp (by rw [he]; simp)
    have hSeq : S = insert e (compEdges S {a, b, c}) := by
      ext x
      simp only [mem_insert]
      by_cases hx : x ∈ compEdges S {a, b, c}
      · exact ⟨fun _ => Or.inr hx, fun _ => hTsub hx⟩
      · constructor
        · intro hxS
          have : x ∈ S \ compEdges S {a, b, c} := mem_sdiff.mpr ⟨hxS, hx⟩
          rw [he, mem_singleton] at this
          exact Or.inl this
        · rintro (rfl | h)
          · exact heS.1
          · exact False.elim (hx h)
    left
    rw [hSeq, hTeq]
    exact mem_biUnion.mpr ⟨triEdgeSet (a, b, c),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b, c), hmT, rfl⟩),
      mem_image.mpr ⟨e, mem_sdiff.mpr ⟨mem_univ e, hTeq ▸ heS.2⟩, rfl⟩⟩

lemma card_five_classify {S : Finset (Fin 64)} (h5 : S.card = 5) (hr : rank S ≤ 3) :
    S ∈ F5_dia := by
  rw [rank_eq_sum] at hr
  have hmax : ∀ C ∈ comps S, C.card ≤ 4 := by
    intro C hC
    have := Finset.single_le_sum (f := fun X : Finset Vertex => X.card - 1) (fun _ _ => Nat.zero_le _) hC
    omega
  have hc4 : ∃ C ∈ comps S, C.card = 4 := by
    by_contra hno
    push Not at hno
    have hle3 : ∀ C ∈ comps S, C.card ≤ 3 := fun C hC =>
      Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (hmax C hC) (hno C hC))
    by_cases h3 : ∃ C ∈ comps S, C.card = 3
    · obtain ⟨C, hC, hC3⟩ := h3
      have hrest : ∑ C' ∈ (comps S).erase C, (C'.card - 1) ≤ 1 := by
        have := Finset.add_sum_erase (comps S) (fun X => X.card - 1) hC
        omega
      have hrest_e : ∑ C' ∈ (comps S).erase C, (compEdges S C').card ≤ 1 := by
        have hle2 : ∀ C' ∈ (comps S).erase C, C'.card ≤ 2 := by
          intro C' hC'
          have := Finset.single_le_sum (f := fun X : Finset Vertex => X.card - 1)
            (fun _ _ => Nat.zero_le _) hC'
          omega
        calc ∑ C' ∈ (comps S).erase C, (compEdges S C').card
            ≤ ∑ C' ∈ (comps S).erase C, (C'.card - 1) := by
              apply Finset.sum_le_sum
              intro C' hC'
              have hc' := hle2 C' hC'
              have hne' := comps_nonempty (mem_of_mem_erase hC')
              have h2' := two_mul_compEdges_le S (mem_of_mem_erase hC')
              rcases (by omega : C'.card = 1 ∨ C'.card = 2) with hcard | hcard <;>
                rw [hcard] at h2' <;> omega
          _ ≤ 1 := hrest
      have hCe : (compEdges S C).card ≤ 3 := by
        have h2 := two_mul_compEdges_le S hC
        rw [hC3] at h2; omega
      have htot := Finset.add_sum_erase (comps S) (fun X => (compEdges S X).card) hC
      rw [sum_compEdges_card S, h5] at htot
      omega
    · push Not at h3
      have hle2 : ∀ C ∈ comps S, C.card ≤ 2 := fun C hC =>
        Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (hle3 C hC) (h3 C hC))
      have hS_le : S.card ≤ ∑ C ∈ comps S, (C.card - 1) := by
        rw [← sum_compEdges_card S]
        apply Finset.sum_le_sum
        intro C hC
        have hc := hle2 C hC
        have hne := comps_nonempty hC
        have h2 := two_mul_compEdges_le S hC
        rcases (by omega : C.card = 1 ∨ C.card = 2) with hcard | hcard <;>
          rw [hcard] at h2 <;> omega
      omega
  obtain ⟨C, hC, hC4⟩ := hc4
  have hother : ∀ C' ∈ comps S, C' ≠ C → C'.card = 1 := by
    intro C' hC' hne
    have hsub : ({C, C'} : Finset (Finset Vertex)) ⊆ comps S := by
      intro X hX; simp only [mem_insert, mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun X : Finset Vertex => X.card - 1)
      hsub (fun _ _ _ => Nat.zero_le _)
    simp only [Finset.sum_pair hne.symm] at hsum
    have := comps_nonempty hC'
    omega
  have hSeq : compEdges S C = S := by
    have hcard_eq : S.card = (compEdges S C).card := by
      rw [← sum_compEdges_card S]
      exact Finset.sum_eq_single C (fun C' hC' hne => by
        have h1 := hother C' hC' hne
        have := two_mul_compEdges_le S hC'
        rw [h1] at this; omega) (fun h => False.elim (h hC))
    exact Finset.eq_of_subset_of_card_le (filter_subset _ _) hcard_eq.le
  obtain ⟨v0, v1, v2, v3, h01, h12, h23, rfl⟩ := exists_sorted_four hC4
  have hverts : ∀ i ∈ S, (edgeAt i).1 ∈ ({v0, v1, v2, v3} : Finset Vertex) ∧
                         (edgeAt i).2.1 ∈ ({v0, v1, v2, v3} : Finset Vertex) := by
    intro i hi; rw [← hSeq] at hi; exact compEdges_both_mem hC hi
  have hpair := pairs_of_card_four_complete h01 h12 h23 hverts
  set P : Finset (Vertex × Vertex) := {(v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)}
  set img := S.image (fun i => ((edgeAt i).1, (edgeAt i).2.1))
  have himg_card : img.card = 5 := by
    rw [card_image_of_injective _ edgeAt_endpoints_inj, h5]
  -- Every 5-element subset of P contains a triangle (a < b < c) plus the 4th vertex d
  have fromTriAnd4th (a b c d : Vertex) (hab : a < b) (hbc : b < c)
      (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
      (hCeq : ({v0, v1, v2, v3} : Finset Vertex) = {a, b, c, d})
      (p1 : (a, b) ∈ img) (p2 : (a, c) ∈ img) (p3 : (b, c) ∈ img) : S ∈ F5_dia := by
    have hasAdj (u v : Vertex) (hm : (u, v) ∈ img) : isAdj u v = true := by
      obtain ⟨i, _, hp⟩ := mem_image.mp hm
      exact (isAdj_iff u v).mpr ⟨i, Or.inl ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩⟩
    have hmT : (a, b, c) ∈ allTris := (mem_allTris_iff a b c).mpr
      ⟨hab, hbc, hasAdj a b p1, hasAdj a c p2, hasAdj b c p3⟩
    have hchk1 := List.all_eq_true.mp allDias_complete_bool (a, b, c) hmT
    have hchk2 := List.all_eq_true.mp hchk1 d (List.mem_finRange d)
    have hcond : (d != a && d != b && d != c) = true := by simp [hda, hdb, hdc]
    simp only [hcond, ↓reduceIte] at hchk2
    let pairs := [(a, b), (b, c), (c, a), (a, d), (b, d), (c, d)]
    let es := pairs.filterMap (fun x => edgeOfUnordered x.1 x.2)
    have hSsub : S ⊆ es.toFinset := by
      intro i hi
      obtain ⟨h1, h2⟩ := hverts i hi
      rw [hCeq] at h1 h2
      have hne := edgeAt_ne i
      simp only [mem_insert, mem_singleton] at h1 h2
      simp only [es, pairs, List.mem_toFinset, List.mem_filterMap, List.mem_cons, List.not_mem_nil,
        or_false, Prod.exists]
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
      · exact False.elim (hne (h1.trans h2.symm))
      · exact ⟨a, b, Or.inl rfl, (edgeOfUnordered_some_iff a b i).mpr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨c, a, Or.inr (Or.inr (Or.inl rfl)), (edgeOfUnordered_some_iff c a i).mpr (Or.inr ⟨h1, h2⟩)⟩
      · exact ⟨a, d, Or.inr (Or.inr (Or.inr (Or.inl rfl))), (edgeOfUnordered_some_iff a d i).mpr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨a, b, Or.inl rfl, (edgeOfUnordered_some_iff a b i).mpr (Or.inr ⟨h1, h2⟩)⟩
      · exact False.elim (hne (h1.trans h2.symm))
      · exact ⟨b, c, Or.inr (Or.inl rfl), (edgeOfUnordered_some_iff b c i).mpr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨b, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), (edgeOfUnordered_some_iff b d i).mpr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨c, a, Or.inr (Or.inr (Or.inl rfl)), (edgeOfUnordered_some_iff c a i).mpr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨b, c, Or.inr (Or.inl rfl), (edgeOfUnordered_some_iff b c i).mpr (Or.inr ⟨h1, h2⟩)⟩
      · exact False.elim (hne (h1.trans h2.symm))
      · exact ⟨c, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), (edgeOfUnordered_some_iff c d i).mpr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨a, d, Or.inr (Or.inr (Or.inr (Or.inl rfl))), (edgeOfUnordered_some_iff a d i).mpr (Or.inr ⟨h1, h2⟩)⟩
      · exact ⟨b, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), (edgeOfUnordered_some_iff b d i).mpr (Or.inr ⟨h1, h2⟩)⟩
      · exact ⟨c, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), (edgeOfUnordered_some_iff c d i).mpr (Or.inr ⟨h1, h2⟩)⟩
      · exact False.elim (hne (h1.trans h2.symm))
    have hes_le5 : es.length ≤ 5 := by
      by_contra hgt
      have hlen6 : es.length = 6 := by
        have : es.length ≤ pairs.length := List.length_filterMap_le _ _
        simp [pairs] at this; omega
      have h6 : ∀ uv ∈ pairs, (edgeOfUnordered uv.1 uv.2).isSome = true := by
        have hlt_none : ∀ (l : List (Vertex × Vertex)),
            (∃ x ∈ l, edgeOfUnordered x.1 x.2 = none) →
            (l.filterMap (fun x => edgeOfUnordered x.1 x.2)).length < l.length := by
          intro l
          induction l with
          | nil => rintro ⟨_, hx, _⟩; cases hx
          | cons p ps ih =>
            rintro ⟨x, hx, hfx⟩
            rcases List.mem_cons.mp hx with rfl | hxps
            · simp only [List.filterMap_cons, hfx, List.length_cons]
              have := List.length_filterMap_le (fun x : Vertex × Vertex => edgeOfUnordered x.1 x.2) ps
              omega
            · have := ih ⟨x, hxps, hfx⟩
              simp only [List.filterMap_cons, List.length_cons]
              cases edgeOfUnordered p.1 p.2 <;> simp only [List.length_cons] <;> omega
        intro uv huv
        by_contra hnone
        have hnone' : edgeOfUnordered uv.1 uv.2 = none := by
          cases h : edgeOfUnordered uv.1 uv.2 <;> simp_all
        have hlt := hlt_none pairs ⟨uv, huv, hnone'⟩
        have hplen : pairs.length = 6 := rfl
        have hlt' : es.length < 6 := hplen ▸ hlt
        omega
      -- All 6 pairs of {v0, v1, v2, v3} are adjacent, contradicting no_K4!
      have hadj_ab : isAdj a b = true := h6 (a, b) (by simp [pairs])
      have hadj_bc : isAdj b c = true := h6 (b, c) (by simp [pairs])
      have hadj_ca : isAdj c a = true := h6 (c, a) (by simp [pairs])
      have hadj_ad : isAdj a d = true := h6 (a, d) (by simp [pairs])
      have hadj_bd : isAdj b d = true := h6 (b, d) (by simp [pairs])
      have hadj_cd : isAdj c d = true := h6 (c, d) (by simp [pairs])
      have hadj_all (u v : Vertex) (hu : u ∈ ({v0, v1, v2, v3} : Finset Vertex))
          (hv : v ∈ ({v0, v1, v2, v3} : Finset Vertex)) (huv : u ≠ v) : isAdj u v = true := by
        rw [hCeq] at hu hv
        simp only [mem_insert, mem_singleton] at hu hv
        have sym (x y : Vertex) (hx : isAdj x y = true) : isAdj y x = true := by
          obtain ⟨i, hi⟩ := (isAdj_iff x y).mp hx
          exact (isAdj_iff y x).mpr ⟨i, hi.symm⟩
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        · exact False.elim (huv rfl)
        · exact hadj_ab
        · exact sym _ _ hadj_ca
        · exact hadj_ad
        · exact sym _ _ hadj_ab
        · exact False.elim (huv rfl)
        · exact hadj_bc
        · exact hadj_bd
        · exact hadj_ca
        · exact sym _ _ hadj_bc
        · exact False.elim (huv rfl)
        · exact hadj_cd
        · exact sym _ _ hadj_ad
        · exact sym _ _ hadj_bd
        · exact sym _ _ hadj_cd
        · exact False.elim (huv rfl)
      exact no_K4 v0 v1 v2 v3 h01 h12 h23
        ⟨hadj_all v0 v1 (by simp) (by simp) (ne_of_lt h01),
         hadj_all v0 v2 (by simp) (by simp) (ne_of_lt (h01.trans h12)),
         hadj_all v0 v3 (by simp) (by simp) (ne_of_lt ((h01.trans h12).trans h23)),
         hadj_all v1 v2 (by simp) (by simp) (ne_of_lt h12),
         hadj_all v1 v3 (by simp) (by simp) (ne_of_lt (h12.trans h23)),
         hadj_all v2 v3 (by simp) (by simp) (ne_of_lt h23)⟩
    have hes_ge5 : 5 ≤ es.toFinset.card := by rw [← h5]; exact card_le_card hSsub
    have hes_len5 : es.length = 5 := by
      have := List.toFinset_card_le es
      omega
    have hes_eq : S = es.toFinset :=
      Finset.eq_of_subset_of_card_le hSsub (by rw [h5]; exact (List.toFinset_card_le es).trans hes_len5.le)
    have hcond5 : (([(a, b), (b, c), (c, a), (a, d), (b, d), (c, d)].filterMap
        fun x => edgeOfUnordered x.1 x.2).length == 5) = true := by
      simpa [es, pairs] using hes_len5
    simp only [hcond5, ↓reduceIte] at hchk2
    obtain ⟨D, hD, hDeq⟩ := List.any_eq_true.mp hchk2
    have hDeq' : sortEdges (diaEdgeList D) = sortEdges es := beq_iff_eq.mp hDeq
    have hS_eq_D : S = diaEdgeSet D := by
      rw [hes_eq, diaEdgeSet]
      ext x
      simp only [List.mem_toFinset]
      have hp1 : (sortEdges (diaEdgeList D)).Perm (diaEdgeList D) := List.perm_insertionSort _ _
      have hp2 : (sortEdges es).Perm es := List.perm_insertionSort _ _
      rw [← hp1.mem_iff, ← hp2.mem_iff, hDeq']
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨D, hD, hS_eq_D.symm⟩)
  -- Since img ⊆ P (6 elements) and img.card = 5, at least one of the 4 triangles of {v0,v1,v2,v3} is in img.
  have hcnt := (card_eq_cnt6 h01 h12 h23 hpair.1).symm.trans himg_card
  have hdisj := bool6_card5 _ _ _ _ _ _ hcnt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdisj
  rcases hdisj with ((⟨⟨m01, m02⟩, m12⟩ | ⟨⟨m01, m03⟩, m13⟩) | ⟨⟨m02, m03⟩, m23⟩) | ⟨⟨m12, m13⟩, m23⟩
  · exact fromTriAnd4th v0 v1 v2 v3 h01 h12 (ne_of_gt ((h01.trans h12).trans h23))
      (ne_of_gt (h12.trans h23)) (ne_of_gt h23) rfl m01 m02 m12
  · exact fromTriAnd4th v0 v1 v3 v2 h01 (h12.trans h23) (ne_of_gt (h01.trans h12))
      (ne_of_gt h12) (ne_of_lt h23)
      (by ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩)
      m01 m03 m13
  · exact fromTriAnd4th v0 v2 v3 v1 (h01.trans h12) h23 (ne_of_gt h01)
      (ne_of_lt h12) (ne_of_lt (h12.trans h23))
      (by ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩)
      m02 m03 m23
  · exact fromTriAnd4th v1 v2 v3 v0 h12 h23 (ne_of_lt h01)
      (ne_of_lt (h01.trans h12)) (ne_of_lt ((h01.trans h12).trans h23))
      (by ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩)
      m12 m13 m23

/-! Reverse direction: every member of the 9 families has `rank S ≤ 3` (i.e. `17 ≤ (comps S).card`) -/

lemma rank_le_of_support {S : Finset (Fin 64)} {V : Finset Vertex} (hV : V.Nonempty)
    (hS : ∀ i ∈ S, (edgeAt i).1 ∈ V ∧ (edgeAt i).2.1 ∈ V) :
    rank S ≤ V.card - 1 := by
  have hsingle : ∀ v ∉ V, compOf S v = {v} := by
    intro v hv
    ext w
    simp only [mem_compOf_iff, mem_singleton]
    constructor
    · intro hr
      unfold reachS at hr
      rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨u, hvu, _⟩
      · rfl
      · rcases hvu with ⟨i, hi, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact False.elim (hv (h1 ▸ (hS i hi).1))
        · exact False.elim (hv (h2 ▸ (hS i hi).2))
    · rintro rfl; exact Relation.ReflTransGen.refl
  have hsub : Finset.univ \ V ⊆ (Finset.univ.filter (fun v => compOf S v = {v})) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ v, hsingle v (mem_sdiff.mp hv).2⟩
  have hcard_iso : 20 - V.card ≤ ((Finset.univ \ V).image (compOf S)).card := by
    rw [card_image_of_injOn]
    · rw [card_sdiff, inter_eq_left.mpr (subset_univ V)]; simp
    · intro u hu v hv huv
      rw [hsingle u (mem_sdiff.mp hu).2, hsingle v (mem_sdiff.mp hv).2] at huv
      exact Finset.singleton_injective huv
  obtain ⟨v0, hv0⟩ := hV
  have hv0_not : compOf S v0 ∉ (Finset.univ \ V).image (compOf S) := by
    intro hmem
    obtain ⟨u, hu, heq⟩ := mem_image.mp hmem
    rw [hsingle u (mem_sdiff.mp hu).2] at heq
    have : v0 ∈ ({u} : Finset Vertex) := heq ▸ mem_compOf_self S v0
    rw [mem_singleton] at this
    exact (mem_sdiff.mp hu).2 (this ▸ hv0)
  have hcomps_ge : (20 - V.card) + 1 ≤ (comps S).card := by
    have hsub2 : insert (compOf S v0) ((Finset.univ \ V).image (compOf S)) ⊆ comps S := by
      intro C hC
      rcases mem_insert.mp hC with rfl | hC
      · exact mem_image_of_mem _ (mem_univ v0)
      · obtain ⟨u, _, rfl⟩ := mem_image.mp hC
        exact mem_image_of_mem _ (mem_univ u)
    have hcard := card_le_card hsub2
    rw [card_insert_of_notMem hv0_not] at hcard
    omega
  have hVle : V.card ≤ 20 := by
    calc V.card ≤ (Finset.univ : Finset Vertex).card := card_le_univ V
      _ = 20 := by simp
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨v0, hv0⟩
  unfold rank
  omega

lemma rank_tri {t} (_ht : t ∈ allTris) : rank (triEdgeSet t) ≤ 2 := by
  have h := rank_le_of_support (S := triEdgeSet t) (V := {t.1, t.2.1, t.2.2})
    ⟨t.1, by simp⟩ (fun _ hi => triEdgeSet_verts hi)
  have hV : ({t.1, t.2.1, t.2.2} : Finset Vertex).card ≤ 3 := by
    calc ({t.1, t.2.1, t.2.2} : Finset Vertex).card ≤ ({t.2.1, t.2.2} : Finset Vertex).card + 1 := card_insert_le _ _
      _ ≤ ({t.2.2} : Finset Vertex).card + 1 + 1 := by linarith [card_insert_le t.2.1 {t.2.2}]
      _ = 3 := by simp
  omega

lemma rank_sq {s} (_hs : s ∈ allSqs) : rank (sqEdgeSet s) ≤ 3 := by
  have h := rank_le_of_support (S := sqEdgeSet s) (V := {s.1, s.2.1, s.2.2.1, s.2.2.2})
    ⟨s.1, by simp⟩ (fun i hi => by
      rcases mem_sqEdgeSet_iff.mp hi with h | h | h | h <;>
        rcases (edgeOfUnordered_some_iff _ _ i).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
  have hV : ({s.1, s.2.1, s.2.2.1, s.2.2.2} : Finset Vertex).card ≤ 4 := by
    have := card_insert_le s.1 ({s.2.1, s.2.2.1, s.2.2.2} : Finset Vertex)
    have := card_insert_le s.2.1 ({s.2.2.1, s.2.2.2} : Finset Vertex)
    have := card_insert_le s.2.2.1 ({s.2.2.2} : Finset Vertex)
    simp at *; omega
  omega

lemma rank_dia {d} (hd : d ∈ allDias) : rank (diaEdgeSet d) ≤ 3 := by
  have hv := List.all_eq_true.mp allDias_valid d hd
  rcases d with ⟨⟨x, u1, u2⟩, ⟨x', v1, v2⟩⟩
  simp only [diaValidBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hsh⟩, _⟩ := hv
  let V : Finset Vertex := {x, u1, u2, v1, v2}
  have hVle : V.card ≤ 4 := by
    have h4 : V.card ≤ 4 := by
      rcases hsh with ((⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩
      · have : V = {x, u1, u2, v2} := by
          ext z; simp only [V, mem_insert, mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        rw [this]
        have := card_insert_le x ({u1, u2, v2} : Finset Vertex)
        have := card_insert_le u1 ({u2, v2} : Finset Vertex)
        have := card_insert_le u2 ({v2} : Finset Vertex)
        simp at *; omega
      · have : V = {x, u1, u2, v1} := by
          ext z; simp only [V, mem_insert, mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        rw [this]
        have := card_insert_le x ({u1, u2, v1} : Finset Vertex)
        have := card_insert_le u1 ({u2, v1} : Finset Vertex)
        have := card_insert_le u2 ({v1} : Finset Vertex)
        simp at *; omega
      · have : V = {x, u1, u2, v2} := by
          ext z; simp only [V, mem_insert, mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        rw [this]
        have := card_insert_le x ({u1, u2, v2} : Finset Vertex)
        have := card_insert_le u1 ({u2, v2} : Finset Vertex)
        have := card_insert_le u2 ({v2} : Finset Vertex)
        simp at *; omega
      · have : V = {x, u1, u2, v1} := by
          ext z; simp only [V, mem_insert, mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        rw [this]
        have := card_insert_le x ({u1, u2, v1} : Finset Vertex)
        have := card_insert_le u1 ({u2, v1} : Finset Vertex)
        have := card_insert_le u2 ({v1} : Finset Vertex)
        simp at *; omega
    exact h4
  have h := rank_le_of_support (S := diaEdgeSet ((x, u1, u2), (x, v1, v2))) (V := V)
    ⟨x, by simp [V]⟩ (fun i hi => by
      rcases mem_diaEdgeSet_iff.mp hi with h1 | h2
      · rcases mem_triEdgeSet_iff.mp h1 with h | h | h <;>
          rcases (edgeOfUnordered_some_iff _ _ i).mp h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
          simp [V, a1, a2]
      · rcases mem_triEdgeSet_iff.mp h2 with h | h | h <;>
          rcases (edgeOfUnordered_some_iff _ _ i).mp h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
          simp [V, a1, a2])
  omega

/-! ## Section 5: Exact cardinality formulas for `allMatchS` -/

def allMatchS (p : Cover q) (S : Finset (Fin 64)) (x : Assignment q) : Prop :=
  ∀ i ∈ S, matchEdge p (edgeAt i) x

lemma product_components_eq_card (p : Cover q) (S : Finset (Fin 64)) :
    product p (components (sublistEdges S)) =
      (Fintype.card {x : Assignment q // allMatchS p S x} : ℝ) := by
  rw [← forest_count p (sublistEdges S)]
  congr 1
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun x => by
    unfold allMatch allMatchS
    constructor
    · intro h i hi; exact h (edgeAt i) (mem_sublistEdges.mpr ⟨i, hi, rfl⟩)
    · intro h e he
      obtain ⟨i, hi, rfl⟩ := mem_sublistEdges.mp he
      exact h i hi

lemma letter_zero_eq : letter 0 = .one := by
  unfold letter
  have h0 : (0 : Fin 65) ∉ active := by decide
  simp [h0]

lemma letter_neg_run (p : Cover q) (n : ℤ) :
    (letter (-n)).run p = ((letter n).run p).symm := by
  by_cases hn0 : n = 0
  · subst hn0; simp [letter_zero_eq, Word.run]; rfl
  · unfold letter
    have habs : (-n).natAbs = n.natAbs := Int.natAbs_neg n
    simp only [habs]
    split_ifs with h1 h2 h3
    · omega
    · simp [Word.run]
    · simp [Word.run]
    · omega
    · simp [Word.run]; rfl

lemma path_filter_nonzero_run (p : Cover q) (l : List ℤ) :
    (path (l.filter (· != 0))).run p = (path l).run p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold path at ih ⊢
    by_cases ha : a = 0
    · subst ha
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.foldr_cons, Word.run, letter_zero_eq, one_mul]
      exact ih
    · have hne : (a != 0) = true := bne_iff_ne.mpr ha
      simp only [List.filter_cons, hne, ↓reduceIte, List.map_cons, List.foldr_cons, Word.run]
      rw [ih]

lemma matchEdge_iff_dirLabel (p : Cover q) (u v : Vertex) (i : Fin 64)
    (h : edgeOfUnordered u v = some i) (x : Assignment q) :
    matchEdge p (edgeAt i) x ↔ (letter (dirLabel u v)).run p (x u) = x v := by
  unfold matchEdge dirLabel
  cases hp : edgeOfPair u v with
  | some j =>
    obtain ⟨hj1, hj2⟩ := edgeOfPair_spec u v j hp
    have hij : j = i := by
      have : edgeOfUnordered u v = some j := by unfold edgeOfUnordered; simp [hp]
      rw [h] at this; exact (Option.some.inj this).symm
    subst hij
    rw [hj1, hj2]
  | none =>
    have hp2 : edgeOfPair v u = some i := by
      unfold edgeOfUnordered at h; rw [hp] at h; exact h
    obtain ⟨hi1, hi2⟩ := edgeOfPair_spec v u i hp2
    simp only [hp2, letter_neg_run, hi1, hi2]
    rw [eq_comm]
    exact (Equiv.symm_apply_eq ((letter (edgeAt i).2.2).run p)).symm

/-! Degree-1 leaf removal lemma -/

lemma card_erase_leaf (p : Cover q) (S : Finset (Fin 64)) (i : Fin 64) (hi : i ∈ S)
    (v : Vertex) (hv_end : (edgeAt i).1 = v ∨ (edgeAt i).2.1 = v)
    (hv_deg1 : ∀ j ∈ S.erase i, (edgeAt j).1 ≠ v ∧ (edgeAt j).2.1 ≠ v) :
    Fintype.card {x : Assignment q // allMatchS p (S.erase i) x} =
      q * Fintype.card {x : Assignment q // allMatchS p S x} := by
  let u : Vertex := if (edgeAt i).1 = v then (edgeAt i).2.1 else (edgeAt i).1
  have huv : u ≠ v := by
    unfold u
    split_ifs with h
    · exact (h ▸ edgeAt_ne i).symm
    · exact h
  have hui : edgeOfUnordered u v = some i := by
    apply (edgeOfUnordered_some_iff u v i).mpr
    unfold u
    rcases hv_end with h | h
    · simp [h]
    · have h1 : (edgeAt i).1 ≠ v := fun h' => edgeAt_ne i (h'.trans h.symm)
      simp [h1, h]
  let σ := (letter (dirLabel u v)).run p
  have hmatch (x : Assignment q) : matchEdge p (edgeAt i) x ↔ σ (x u) = x v :=
    matchEdge_iff_dirLabel p u v i hui x
  let Base := {y : {w : Vertex // w ≠ v} → Lab q //
    ∀ (j : Fin 64) (hj : j ∈ S.erase i),
      (letter (edgeAt j).2.2).run p (y ⟨(edgeAt j).1, (hv_deg1 j hj).1⟩) =
      y ⟨(edgeAt j).2.1, (hv_deg1 j hj).2⟩}
  let e1 : {x : Assignment q // allMatchS p (S.erase i) x} ≃ Lab q × Base :=
    { toFun := fun x =>
        (x.val v, ⟨fun w => x.val w.val, fun j hj => x.property j hj⟩)
      invFun := fun ⟨c, y⟩ =>
        ⟨fun w => if h : w = v then c else y.val ⟨w, h⟩, fun j hj => by
          obtain ⟨h1, h2⟩ := hv_deg1 j hj
          unfold matchEdge
          simp only [h1, h2, ↓reduceDIte]
          exact y.property j hj⟩
      left_inv := fun x => Subtype.ext (funext fun w => by by_cases h : w = v <;> simp [h])
      right_inv := fun ⟨c, y⟩ => by
        ext
        · simp
        · rename_i w; simp [w.property] }
  let e2 : {x : Assignment q // allMatchS p S x} ≃ Base :=
    { toFun := fun x => ⟨fun w => x.val w.val, fun j hj => x.property j (mem_of_mem_erase hj)⟩
      invFun := fun y =>
        ⟨fun w => if h : w = v then σ (y.val ⟨u, huv⟩) else y.val ⟨w, h⟩, fun j hj => by
          by_cases hji : j = i
          · subst hji
            rw [hmatch]
            simp [huv]
          · have hje : j ∈ S.erase i := mem_erase.mpr ⟨hji, hj⟩
            obtain ⟨h1, h2⟩ := hv_deg1 j hje
            unfold matchEdge
            simp only [h1, h2, ↓reduceDIte]
            exact y.property j hje⟩
      left_inv := fun x => Subtype.ext (funext fun w => by
        by_cases h : w = v
        · subst h
          simp only [↓reduceDIte]
          exact (hmatch x.val).mp (x.property i hi)
        · simp [h])
      right_inv := fun y => Subtype.ext (funext fun w => by simp [w.property]) }
  rw [Fintype.card_congr e1, Fintype.card_prod, Fintype.card_congr e2]
  simp [Lab]

lemma exists_leaf_of_forest {S : Finset (Fin 64)} (hS : S.Nonempty) (hf : rank S = S.card) :
    ∃ i ∈ S, ∃ v : Vertex, ((edgeAt i).1 = v ∨ (edgeAt i).2.1 = v) ∧
      ∀ j ∈ S.erase i, (edgeAt j).1 ≠ v ∧ (edgeAt j).2.1 ≠ v := by
  let deg (v : Vertex) : ℕ := (S.filter (fun i => (edgeAt i).1 = v ∨ (edgeAt i).2.1 = v)).card
  let V : Finset Vertex := Finset.univ.filter (fun v => 0 < deg v)
  have hhand : ∑ v ∈ V, deg v = 2 * S.card := by
    have hfull : ∑ v : Vertex, deg v = 2 * S.card := by
      unfold deg
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have h2 (i : Fin 64) :
          ∑ v : Vertex, (if (edgeAt i).1 = v ∨ (edgeAt i).2.1 = v then 1 else 0) = 2 := by
        have hset : Finset.univ.filter (fun v => (edgeAt i).1 = v ∨ (edgeAt i).2.1 = v) =
            {(edgeAt i).1, (edgeAt i).2.1} := by
          ext v; simp [eq_comm]
        rw [← Finset.card_filter, hset, Finset.card_pair (edgeAt_ne i)]
      simp [h2]
      ring
    rw [← hfull, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : 0 < deg v
    · simp [hv]
    · have hv0 : deg v = 0 := by omega
      simp [hv0]
  let Cnoniso := (comps S).filter (fun C => 2 ≤ C.card)
  have hCnoniso_ne : Cnoniso.Nonempty := by
    obtain ⟨i, hi⟩ := hS
    refine ⟨compOf S (edgeAt i).1, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩⟩
    have hsub : ({(edgeAt i).1, (edgeAt i).2.1} : Finset Vertex) ⊆ compOf S (edgeAt i).1 := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_compOf_self S _
      · exact mem_compOf_iff.mpr (.single ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)
    calc 2 = ({(edgeAt i).1, (edgeAt i).2.1} : Finset Vertex).card := (card_pair (edgeAt_ne i)).symm
      _ ≤ (compOf S (edgeAt i).1).card := card_le_card hsub
  have hVeq : V = Cnoniso.biUnion id := by
    ext v
    simp only [V, Cnoniso, mem_filter, mem_univ, true_and, mem_biUnion, id_eq]
    constructor
    · intro hpos
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      obtain ⟨hiS, hiv⟩ := mem_filter.mp hi
      refine ⟨compOf S v, ⟨mem_image_of_mem _ (mem_univ v), ?_⟩, mem_compOf_self S v⟩
      have hsub : ({(edgeAt i).1, (edgeAt i).2.1} : Finset Vertex) ⊆ compOf S v := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hiv with h1 | h2 <;> rcases hw with rfl | rfl
        · rw [h1]; exact mem_compOf_self S v
        · exact mem_compOf_iff.mpr (.single ⟨i, hiS, Or.inl ⟨h1, rfl⟩⟩)
        · exact mem_compOf_iff.mpr (.single ⟨i, hiS, Or.inr ⟨rfl, h2⟩⟩)
        · rw [h2]; exact mem_compOf_self S v
      calc 2 = ({(edgeAt i).1, (edgeAt i).2.1} : Finset Vertex).card := (card_pair (edgeAt_ne i)).symm
        _ ≤ (compOf S v).card := card_le_card hsub
    · rintro ⟨C, ⟨hC, hC2⟩, hvC⟩
      obtain ⟨w1, hw1, w2, hw2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
      have hexw : ∃ w ∈ C, w ≠ v :=
        if h : w1 = v then ⟨w2, hw2, fun h' => h12 (h.trans h'.symm)⟩ else ⟨w1, hw1, h⟩
      obtain ⟨w, hwC, hwv⟩ := hexw
      obtain ⟨u, _, rfl⟩ := mem_image.mp hC
      have hreach : reachS S v w :=
        (reachS_symm (mem_compOf_iff.mp hvC)).trans (mem_compOf_iff.mp hwC)
      have hstep : ∃ y, adjS S v y := by
        unfold reachS at hreach
        rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨y, hvy, _⟩
        · exact False.elim (hwv rfl)
        · exact ⟨y, hvy⟩
      obtain ⟨y, i, hiS, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := hstep
      · exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨hiS, Or.inl h1⟩⟩
      · exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨hiS, Or.inr h2⟩⟩
  have hVcard : V.card = ∑ C ∈ Cnoniso, C.card := by
    rw [hVeq, Finset.card_biUnion]
    · rfl
    · intro C1 h1 C2 h2 hne
      exact comps_disjoint (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne
  have hrank : rank S = ∑ C ∈ Cnoniso, (C.card - 1) := by
    rw [rank_eq_sum]
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro C hC hnot
    simp only [mem_filter, hC, true_and, not_le] at hnot
    have := comps_nonempty hC
    omega
  have hlt : rank S < V.card := by
    have hadd : ∑ C ∈ Cnoniso, (C.card - 1) + Cnoniso.card = ∑ C ∈ Cnoniso, C.card := by
      have : Cnoniso.card = ∑ _C ∈ Cnoniso, 1 := by simp
      rw [this, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro C hC
      have := (mem_filter.mp hC).2
      omega
    have hpos := Finset.card_pos.mpr hCnoniso_ne
    omega
  have hex : ∃ v ∈ V, deg v < 2 := by
    by_contra hall
    push Not at hall
    have hge : ∑ v ∈ V, 2 ≤ ∑ v ∈ V, deg v := Finset.sum_le_sum hall
    simp only [Finset.sum_const, smul_eq_mul] at hge
    omega
  obtain ⟨v, hvV, hdv2⟩ := hex
  have hdv1 : deg v = 1 := by
    have := (mem_filter.mp hvV).2
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hdv1
  have him : i ∈ S.filter (fun j => (edgeAt j).1 = v ∨ (edgeAt j).2.1 = v) := by
    rw [hi]; simp
  obtain ⟨hiS, hiend⟩ := mem_filter.mp him
  refine ⟨i, hiS, v, hiend, fun j hj => ?_⟩
  obtain ⟨hji, hjS⟩ := mem_erase.mp hj
  constructor <;> intro heq
  · have hjm : j ∈ S.filter (fun k => (edgeAt k).1 = v ∨ (edgeAt k).2.1 = v) :=
      mem_filter.mpr ⟨hjS, Or.inl heq⟩
    rw [hi, mem_singleton] at hjm
    exact hji hjm
  · have hjm : j ∈ S.filter (fun k => (edgeAt k).1 = v ∨ (edgeAt k).2.1 = v) :=
      mem_filter.mpr ⟨hjS, Or.inr heq⟩
    rw [hi, mem_singleton] at hjm
    exact hji hjm

lemma card_forest (p : Cover q) (hq : 0 < q) (S : Finset (Fin 64)) (hf : rank S = S.card) :
    (Fintype.card {x : Assignment q // allMatchS p S x} : ℝ) = (q : ℝ) ^ (20 - S.card) := by
  have hle : S.card ≤ 20 := by
    rw [← hf]; unfold rank; omega
  suffices hnat : Fintype.card {x : Assignment q // allMatchS p S x} = q ^ (20 - S.card) by
    exact_mod_cast hnat
  induction hcard : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp only [allMatchS, notMem_empty, false_implies, implies_true, Fintype.card_subtype_true,
      Fintype.card_fun, Fintype.card_fin, Nat.sub_zero]
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, v, hv_end, hv_deg1⟩ := exists_leaf_of_forest hne hf
    have hcard' : (S.erase i).card = k := by rw [card_erase_of_mem hi, hcard]; omega
    have hf' : rank (S.erase i) = (S.erase i).card := by
      have h1 := rank_le_card (S.erase i)
      have h2 := rank_insert_le (S.erase i) i
      rw [insert_erase hi, hf, hcard] at h2
      omega
    have hih := ih (S.erase i) hf' (by omega) hcard'
    have hleaf := card_erase_leaf p S i hi v hv_end hv_deg1
    rw [hih] at hleaf
    have hpow : q ^ (20 - k) = q * q ^ (20 - (k + 1)) := by
      have : 20 - k = (20 - (k + 1)) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow] at hleaf
    exact Nat.eq_of_mul_eq_mul_left hq hleaf.symm

/-! Explicit bijections for 3-cycles, 4-cycles, and diamonds -/

lemma card_cycle3 (p : Cover q) {a b c : Vertex} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : isAdj a b = true) (h2 : isAdj b c = true) (h3 : isAdj c a = true) :
    (Fintype.card {x : Assignment q // allMatchS p (triEdgeSet (a, b, c)) x} : ℝ) =
      weight p [path (cycle3Word (a, b, c))] * (q : ℝ) ^ 17 := by
  obtain ⟨i1, hi1⟩ := (isAdj_iff a b).mp h1
  obtain ⟨i2, hi2⟩ := (isAdj_iff b c).mp h2
  obtain ⟨i3, hi3⟩ := (isAdj_iff c a).mp h3
  have he1 := (edgeOfUnordered_some_iff a b i1).mpr hi1
  have he2 := (edgeOfUnordered_some_iff b c i2).mpr hi2
  have he3 := (edgeOfUnordered_some_iff c a i3).mpr hi3
  let σ1 := (letter (dirLabel a b)).run p
  let σ2 := (letter (dirLabel b c)).run p
  let σ3 := (letter (dirLabel c a)).run p
  have hrun : (path (cycle3Word (a, b, c))).run p = σ3 * (σ2 * σ1) := by
    unfold cycle3Word
    rw [path_filter_nonzero_run]
    simp [path, Word.run, σ1, σ2, σ3]
  let V : Finset Vertex := {a, b, c}
  have hVcard : V.card = 3 := by simp [V, hab, hac, hbc]
  let e : {x : Assignment q // allMatchS p (triEdgeSet (a, b, c)) x} ≃
      {z : Lab q // passes p [path (cycle3Word (a, b, c))] z} × ({v : Vertex // v ∉ V} → Lab q) :=
    { toFun := fun x =>
        (⟨x.val a, by
          intro w hw
          simp only [List.mem_singleton] at hw
          subst hw
          rw [hrun]
          have m1 : σ1 (x.val a) = x.val b :=
            (matchEdge_iff_dirLabel p a b i1 he1 x.val).mp
              (x.property i1 (mem_triEdgeSet_iff.mpr (Or.inl he1)))
          have m2 : σ2 (x.val b) = x.val c :=
            (matchEdge_iff_dirLabel p b c i2 he2 x.val).mp
              (x.property i2 (mem_triEdgeSet_iff.mpr (Or.inr (Or.inl he2))))
          have m3 : σ3 (x.val c) = x.val a :=
            (matchEdge_iff_dirLabel p c a i3 he3 x.val).mp
              (x.property i3 (mem_triEdgeSet_iff.mpr (Or.inr (Or.inr he3))))
          simp [Equiv.Perm.mul_apply, m1, m2, m3]⟩,
         fun v => x.val v.val)
      invFun := fun ⟨z, rest⟩ =>
        ⟨fun v =>
          if h : v = a then z.val
          else if h' : v = b then σ1 z.val
          else if h'' : v = c then σ2 (σ1 z.val)
          else rest ⟨v, by simp [V, h, h', h'']⟩,
         fun i hi => by
          have hz : σ3 (σ2 (σ1 z.val)) = z.val := by
            have := z.property (path (cycle3Word (a, b, c))) (by simp)
            rwa [hrun] at this
          rcases mem_triEdgeSet_iff.mp hi with h | h | h
          · rw [he1] at h; cases Option.some.inj h
            rw [matchEdge_iff_dirLabel p a b i1 he1]
            simp [hab.symm, σ1]
          · rw [he2] at h; cases Option.some.inj h
            rw [matchEdge_iff_dirLabel p b c i2 he2]
            simp [hab.symm, hac.symm, hbc.symm, σ2]
          · rw [he3] at h; cases Option.some.inj h
            rw [matchEdge_iff_dirLabel p c a i3 he3]
            simp [hac.symm, hbc.symm, hz, σ3]⟩
      left_inv := fun x => Subtype.ext (funext fun v => by
        have m1 : σ1 (x.val a) = x.val b :=
          (matchEdge_iff_dirLabel p a b i1 he1 x.val).mp
            (x.property i1 (mem_triEdgeSet_iff.mpr (Or.inl he1)))
        have m2 : σ2 (x.val b) = x.val c :=
          (matchEdge_iff_dirLabel p b c i2 he2 x.val).mp
            (x.property i2 (mem_triEdgeSet_iff.mpr (Or.inr (Or.inl he2))))
        by_cases k1 : v = a
        · rw [k1]; simp
        · by_cases k2 : v = b
          · rw [k2]; simp [hab.symm, m1]
          · by_cases k3 : v = c
            · rw [k3]; simp [hac.symm, hbc.symm, m1, m2]
            · simp [k1, k2, k3])
      right_inv := fun ⟨z, rest⟩ => by
        ext
        · simp
        · rename_i v
          have hv := v.property
          simp only [V, mem_insert, mem_singleton, not_or] at hv
          simp [hv.1, hv.2.1, hv.2.2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_coe, hVcard]
  simp only [Fintype.card_fin, Lab, Nat.cast_mul, Nat.cast_pow, weight, Fintype.card_subtype]

lemma card_tri_plus_edge (p : Cover q) (hq : 0 < q) {t} (ht : t ∈ allTris) {i : Fin 64}
    (hi : i ∉ triEdgeSet t) :
    (Fintype.card {x : Assignment q // allMatchS p (insert i (triEdgeSet t)) x} : ℝ) =
      weight p [path (cycle3Word t)] * (q : ℝ) ^ 16 := by
  rcases t with ⟨a, b, c⟩
  obtain ⟨hab, hbc, h1, h2, h3⟩ := (mem_allTris_iff a b c).mp ht
  have h3' : isAdj c a = true := by
    obtain ⟨j, hj⟩ := (isAdj_iff a c).mp h2
    exact (isAdj_iff c a).mpr ⟨j, hj.symm⟩
  -- At least one endpoint of `edgeAt i` lies outside `{a, b, c}`
  have hex : ∃ v, ((edgeAt i).1 = v ∨ (edgeAt i).2.1 = v) ∧
      v ∉ ({a, b, c} : Finset Vertex) := by
    by_contra hall
    push Not at hall
    have hv1 := hall (edgeAt i).1 (Or.inl rfl)
    have hv2 := hall (edgeAt i).2.1 (Or.inr rfl)
    simp only [mem_insert, mem_singleton] at hv1 hv2
    have hin : i ∈ triEdgeSet (a, b, c) := by
      rcases hv1 with e1 | e1 | e1 <;> rcases hv2 with e2 | e2 | e2
      · exact False.elim (edgeAt_ne i (e1.trans e2.symm))
      · exact mem_triEdgeSet_iff.mpr (Or.inl ((edgeOfUnordered_some_iff a b i).mpr (Or.inl ⟨e1, e2⟩)))
      · exact mem_triEdgeSet_iff.mpr (Or.inr (Or.inr ((edgeOfUnordered_some_iff c a i).mpr (Or.inr ⟨e1, e2⟩))))
      · exact mem_triEdgeSet_iff.mpr (Or.inl ((edgeOfUnordered_some_iff a b i).mpr (Or.inr ⟨e1, e2⟩)))
      · exact False.elim (edgeAt_ne i (e1.trans e2.symm))
      · exact mem_triEdgeSet_iff.mpr (Or.inr (Or.inl ((edgeOfUnordered_some_iff b c i).mpr (Or.inl ⟨e1, e2⟩))))
      · exact mem_triEdgeSet_iff.mpr (Or.inr (Or.inr ((edgeOfUnordered_some_iff c a i).mpr (Or.inl ⟨e1, e2⟩))))
      · exact mem_triEdgeSet_iff.mpr (Or.inr (Or.inl ((edgeOfUnordered_some_iff b c i).mpr (Or.inr ⟨e1, e2⟩))))
      · exact False.elim (edgeAt_ne i (e1.trans e2.symm))
    exact hi hin
  obtain ⟨v, hv_end, hv_out⟩ := hex
  have hleaf := card_erase_leaf p (insert i (triEdgeSet (a, b, c))) i (mem_insert_self _ _) v hv_end
    (fun j hj => by
      rw [erase_insert hi] at hj
      obtain ⟨h1', h2'⟩ := triEdgeSet_verts hj
      exact ⟨fun heq => hv_out (heq ▸ h1'), fun heq => hv_out (heq ▸ h2')⟩)
  rw [erase_insert hi] at hleaf
  have htri := card_cycle3 p (ne_of_lt hab) (ne_of_lt (hab.trans hbc)) (ne_of_lt hbc) h1 h3 h3'
  have hcast : (Fintype.card {x : Assignment q // allMatchS p (triEdgeSet (a, b, c)) x} : ℝ) =
      (q : ℝ) * (Fintype.card {x : Assignment q // allMatchS p (insert i (triEdgeSet (a, b, c))) x} : ℝ) := by
    exact_mod_cast hleaf
  rw [htri] at hcast
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have h17 : (q : ℝ) ^ 17 = (q : ℝ) * (q : ℝ) ^ 16 := by ring
  rw [h17] at hcast
  apply mul_left_cancel₀ hq0
  linarith

lemma weight_tri_add_broken (p : Cover q) (ht64 : p 64 = 1) {t} (ht : t ∈ allTris) :
    weight p [path (cycle3Word t)] + ((broken p (triToParTri t)).card : ℝ) = (q : ℝ) := by
  obtain ⟨hab, hbc, h1, h2, h3⟩ := (mem_allTris_iff t.1 t.2.1 t.2.2).mp ht
  have edge_run (u v : Vertex) (huv : u < v) (hadj : isAdj u v = true) :
      (letter (dirLabel u v)).run p = p (edgeFin65 u v) := by
    obtain ⟨i, hi⟩ := (isAdj_iff u v).mp hadj
    have hp : edgeOfPair u v = some i := by
      rcases hi with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [← h1', ← h2']; exact edgeOfPair_edgeAt i
      · exfalso
        have hlt : (edgeAt i).1.val < (edgeAt i).2.1.val := edgeAt_lt i
        have e1 : (edgeAt i).1.val = v.val := congrArg Fin.val h1'
        have e2 : (edgeAt i).2.1.val = u.val := congrArg Fin.val h2'
        have huv' : u.val < v.val := huv
        omega
    unfold dirLabel edgeFin65
    simp only [hp]
    rcases edgeAt_label_spec i with h0 | ⟨hpos, hact⟩
    · simp only [h0, beq_self_eq_true, ↓reduceIte, letter_zero_eq, Word.run, ht64]
    · have hne0 : ((edgeAt i).2.2 == 0) = false := by
        simp only [beq_eq_false_iff_ne, hpos]; omega
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      unfold letter
      have habs : (edgeAt i).2.2.natAbs = i.val + 1 := by omega
      have hidx : (⟨((edgeAt i).2.2.natAbs - 1) % 65, Nat.mod_lt _ (by decide)⟩ : Fin 65) =
          ⟨i.val, by omega⟩ := by
        ext; simp [habs]; omega
      have hnotneg : ¬ (edgeAt i).2.2 < 0 := by omega
      simp only [hidx, hact, ↓reduceDIte, hnotneg, ↓reduceIte, Word.run]
  have hr1 := edge_run t.1 t.2.1 hab h1
  have hr2 := edge_run t.2.1 t.2.2 hbc h3
  have hr3 := edge_run t.1 t.2.2 (hab.trans hbc) h2
  have hrev3 : dirLabel t.2.2 t.1 = -dirLabel t.1 t.2.2 := by
    obtain ⟨i, hi⟩ := (isAdj_iff t.1 t.2.2).mp h2
    have hp : edgeOfPair t.1 t.2.2 = some i := by
      rcases hi with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [← h1', ← h2']; exact edgeOfPair_edgeAt i
      · exfalso
        have hlt : (edgeAt i).1.val < (edgeAt i).2.1.val := edgeAt_lt i
        have e1 : (edgeAt i).1.val = t.2.2.val := congrArg Fin.val h1'
        have e2 : (edgeAt i).2.1.val = t.1.val := congrArg Fin.val h2'
        have hlt' : t.1.val < t.2.2.val := hab.trans hbc
        omega
    have hnone : edgeOfPair t.2.2 t.1 = none := by
      cases h : edgeOfPair t.2.2 t.1 with
      | none => rfl
      | some j =>
        obtain ⟨a1, a2⟩ := edgeOfPair_spec _ _ j h
        have hlt : (edgeAt j).1.val < (edgeAt j).2.1.val := edgeAt_lt j
        have e1 : (edgeAt j).1.val = t.2.2.val := congrArg Fin.val a1
        have e2 : (edgeAt j).2.1.val = t.1.val := congrArg Fin.val a2
        have hlt' : t.1.val < t.2.2.val := hab.trans hbc
        omega
    unfold dirLabel
    simp [hp, hnone]
  have hiff (z : Lab q) : passes p [path (cycle3Word t)] z ↔ ok p (triToParTri t) z := by
    simp only [passes, List.mem_singleton, forall_eq, cycle3Word]
    rw [path_filter_nonzero_run]
    simp only [path, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Word.run,
      mul_one, hrev3, letter_neg_run, hr1, hr2, hr3, Equiv.Perm.mul_apply, Equiv.symm_apply_eq]
    rfl
  unfold weight broken
  have hfilt : (univ.filter (passes p [path (cycle3Word t)])).card +
      (univ.filter (fun z => ¬ ok p (triToParTri t) z)).card = q := by
    have heq : univ.filter (passes p [path (cycle3Word t)]) = univ.filter (ok p (triToParTri t)) := by
      ext z; simp [hiff]
    rw [heq]
    simpa [Lab] using Finset.card_filter_add_card_filter_not (s := (univ : Finset (Lab q)))
      (ok p (triToParTri t))
  exact_mod_cast hfilt

lemma card_cycle4 (p : Cover q) {s} (hs : s ∈ allSqs) :
    (Fintype.card {x : Assignment q // allMatchS p (sqEdgeSet s) x} : ℝ) =
      weight p [path (cycle4Word s)] * (q : ℝ) ^ 16 := by
  rcases s with ⟨a, b, c, d⟩
  obtain ⟨hab, hbd, hac, hcb, hcd, h1, h2, h3, h4⟩ := (mem_allSqs_iff a b c d).mp hs
  have h4' : isAdj d a = true := by
    obtain ⟨i, hi⟩ := (isAdj_iff a d).mp h4
    exact (isAdj_iff d a).mpr ⟨i, hi.symm⟩
  obtain ⟨i1, hi1⟩ := (isAdj_iff a b).mp h1
  obtain ⟨i2, hi2⟩ := (isAdj_iff b c).mp h2
  obtain ⟨i3, hi3⟩ := (isAdj_iff c d).mp h3
  obtain ⟨i4, hi4⟩ := (isAdj_iff d a).mp h4'
  have he1 := (edgeOfUnordered_some_iff a b i1).mpr hi1
  have he2 := (edgeOfUnordered_some_iff b c i2).mpr hi2
  have he3 := (edgeOfUnordered_some_iff c d i3).mpr hi3
  have he4 := (edgeOfUnordered_some_iff d a i4).mpr hi4
  let σ1 := (letter (dirLabel a b)).run p
  let σ2 := (letter (dirLabel b c)).run p
  let σ3 := (letter (dirLabel c d)).run p
  let σ4 := (letter (dirLabel d a)).run p
  have hrun : (path (cycle4Word (a, b, c, d))).run p = σ4 * (σ3 * (σ2 * σ1)) := by
    unfold cycle4Word
    rw [path_filter_nonzero_run]
    simp [path, Word.run, σ1, σ2, σ3, σ4]
  have hne_ab : a ≠ b := ne_of_lt hab
  have hne_ac : a ≠ c := ne_of_lt hac
  have hne_ad : a ≠ d := ne_of_lt (hab.trans hbd)
  have hne_bc : b ≠ c := hcb.symm
  have hne_bd : b ≠ d := ne_of_lt hbd
  let V : Finset Vertex := {a, b, c, d}
  have hVcard : V.card = 4 := by simp [V, hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hcd]
  let e : {x : Assignment q // allMatchS p (sqEdgeSet (a, b, c, d)) x} ≃
      {z : Lab q // passes p [path (cycle4Word (a, b, c, d))] z} × ({v : Vertex // v ∉ V} → Lab q) :=
    { toFun := fun x =>
        (⟨x.val a, by
          intro w hw
          simp only [List.mem_singleton] at hw
          subst hw
          rw [hrun]
          have m1 : σ1 (x.val a) = x.val b :=
            (matchEdge_iff_dirLabel p a b i1 he1 x.val).mp
              (x.property i1 (mem_sqEdgeSet_iff.mpr (Or.inl he1)))
          have m2 : σ2 (x.val b) = x.val c :=
            (matchEdge_iff_dirLabel p b c i2 he2 x.val).mp
              (x.property i2 (mem_sqEdgeSet_iff.mpr (Or.inr (Or.inl he2))))
          have m3 : σ3 (x.val c) = x.val d :=
            (matchEdge_iff_dirLabel p c d i3 he3 x.val).mp
              (x.property i3 (mem_sqEdgeSet_iff.mpr (Or.inr (Or.inr (Or.inl he3)))))
          have m4 : σ4 (x.val d) = x.val a :=
            (matchEdge_iff_dirLabel p d a i4 he4 x.val).mp
              (x.property i4 (mem_sqEdgeSet_iff.mpr (Or.inr (Or.inr (Or.inr he4)))))
          simp [Equiv.Perm.mul_apply, m1, m2, m3, m4]⟩,
         fun v => x.val v.val)
      invFun := fun ⟨z, rest⟩ =>
        ⟨fun v =>
          if h1' : v = a then z.val
          else if h2' : v = b then σ1 z.val
          else if h3' : v = c then σ2 (σ1 z.val)
          else if h4' : v = d then σ3 (σ2 (σ1 z.val))
          else rest ⟨v, by simp [V, h1', h2', h3', h4']⟩,
         fun i hi => by
          have hz : σ4 (σ3 (σ2 (σ1 z.val))) = z.val := by
            have := z.property (path (cycle4Word (a, b, c, d))) (by simp)
            rwa [hrun] at this
          rcases mem_sqEdgeSet_iff.mp hi with h | h | h | h
          · rw [he1] at h; cases Option.some.inj h
            rw [matchEdge_iff_dirLabel p a b i1 he1]
            simp [hne_ab.symm, σ1]
          · rw [he2] at h; cases Option.some.inj h
            rw [matchEdge_iff_dirLabel p b c i2 he2]
            simp [hne_ab.symm, hne_ac.symm, hne_bc.symm, σ2]
          · rw [he3] at h; cases Option.some.inj h
            rw [matchEdge_iff_dirLabel p c d i3 he3]
            simp [hne_ac.symm, hne_ad.symm, hne_bc.symm, hne_bd.symm, hcd.symm, σ3]
          · rw [he4] at h; cases Option.some.inj h
            rw [matchEdge_iff_dirLabel p d a i4 he4]
            simp [hne_ad.symm, hne_bd.symm, hcd.symm, hz, σ4]⟩
      left_inv := fun x => Subtype.ext (funext fun v => by
        have m1 : σ1 (x.val a) = x.val b :=
          (matchEdge_iff_dirLabel p a b i1 he1 x.val).mp
            (x.property i1 (mem_sqEdgeSet_iff.mpr (Or.inl he1)))
        have m2 : σ2 (x.val b) = x.val c :=
          (matchEdge_iff_dirLabel p b c i2 he2 x.val).mp
            (x.property i2 (mem_sqEdgeSet_iff.mpr (Or.inr (Or.inl he2))))
        have m3 : σ3 (x.val c) = x.val d :=
          (matchEdge_iff_dirLabel p c d i3 he3 x.val).mp
            (x.property i3 (mem_sqEdgeSet_iff.mpr (Or.inr (Or.inr (Or.inl he3)))))
        by_cases k1 : v = a
        · rw [k1]; simp
        · by_cases k2 : v = b
          · rw [k2]; simp [hne_ab.symm, m1]
          · by_cases k3 : v = c
            · rw [k3]; simp [hne_ac.symm, hne_bc.symm, m1, m2]
            · by_cases k4 : v = d
              · rw [k4]; simp [hne_ad.symm, hne_bd.symm, hcd.symm, m1, m2, m3]
              · simp [k1, k2, k3, k4])
      right_inv := fun ⟨z, rest⟩ => by
        ext
        · simp
        · rename_i v
          have hv := v.property
          simp only [V, mem_insert, mem_singleton, not_or] at hv
          simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_coe, hVcard]
  simp only [Fintype.card_fin, Lab, Nat.cast_mul, Nat.cast_pow, weight, Fintype.card_subtype]

/-- Helper: given a 3-cycle `(x, u1, u2)` with vertices `{x, y, z}` where `y` is already
determined by edge `(x, y)`, the remaining 2 edges determine `z` uniquely from `x` iff
`(path (cycle3Word (x, u1, u2))).run p (val x) = val x`. -/
lemma dirLabel_symm_run (p : Cover q) (u v : Vertex) :
    (letter (dirLabel v u)).run p = ((letter (dirLabel u v)).run p).symm := by
  by_cases h : isAdj u v = true
  · obtain ⟨i, hi⟩ := (isAdj_iff u v).mp h
    have he1 := (edgeOfUnordered_some_iff u v i).mpr hi
    have he2 := (edgeOfUnordered_some_iff v u i).mpr hi.symm
    apply Equiv.ext
    intro z
    let x0 : Assignment q := fun w => if w = u then ((letter (dirLabel u v)).run p).symm z else z
    have h1 := matchEdge_iff_dirLabel p u v i he1 x0
    have h2 := matchEdge_iff_dirLabel p v u i he2 x0
    have huv : u ≠ v := by
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact edgeAt_ne i
      · exact (edgeAt_ne i).symm
    have hx1 : (letter (dirLabel u v)).run p (x0 u) = x0 v := by
      simp [x0, huv.symm]
    have hm : matchEdge p (edgeAt i) x0 := h1.mpr hx1
    have hx2 : (letter (dirLabel v u)).run p (x0 v) = x0 u := h2.mp hm
    simpa [x0, huv.symm] using hx2
  · have h1 : dirLabel u v = 0 := by
      unfold dirLabel
      cases hp : edgeOfPair u v with
      | some i =>
        exfalso; apply h
        obtain ⟨a1, a2⟩ := edgeOfPair_spec u v i hp
        exact (isAdj_iff u v).mpr ⟨i, Or.inl ⟨a1, a2⟩⟩
      | none =>
        cases hp2 : edgeOfPair v u with
        | some i =>
          exfalso; apply h
          obtain ⟨a1, a2⟩ := edgeOfPair_spec v u i hp2
          exact (isAdj_iff u v).mpr ⟨i, Or.inr ⟨a1, a2⟩⟩
        | none => rfl
    have h2 : dirLabel v u = 0 := by
      unfold dirLabel
      cases hp : edgeOfPair v u with
      | some i =>
        exfalso; apply h
        obtain ⟨a1, a2⟩ := edgeOfPair_spec v u i hp
        exact (isAdj_iff u v).mpr ⟨i, Or.inr ⟨a1, a2⟩⟩
      | none =>
        cases hp2 : edgeOfPair u v with
        | some i =>
          exfalso; apply h
          obtain ⟨a1, a2⟩ := edgeOfPair_spec u v i hp2
          exact (isAdj_iff u v).mpr ⟨i, Or.inl ⟨a1, a2⟩⟩
        | none => rfl
    rw [h1, h2, letter_zero_eq]; simp [Word.run]; rfl

lemma card_diamond (p : Cover q) {d} (hd : d ∈ allDias) :
    (Fintype.card {x : Assignment q // allMatchS p (diaEdgeSet d) x} : ℝ) =
      weight p [path (cycle3Word d.1), path (cycle3Word d.2)] * (q : ℝ) ^ 16 := by
  have hv := List.all_eq_true.mp allDias_valid d hd
  rcases d with ⟨⟨x, u1, u2⟩, ⟨x', v1, v2⟩⟩
  simp only [diaValidBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hxu1⟩, hxu2⟩, hu12⟩, hxv1⟩, hxv2⟩, hv12⟩,
    hax1⟩, ha12⟩, ha2x⟩, hbx1⟩, hb12⟩, hb2x⟩, hsh⟩, _⟩ := hv
  -- Identify the shared vertex `y` and the two non-shared vertices `z`, `w`
  have hxyzw : ∃ y z w : Vertex,
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      ((u1 = y ∧ u2 = z) ∨ (u1 = z ∧ u2 = y)) ∧
      ((v1 = y ∧ v2 = w) ∨ (v1 = w ∧ v2 = y)) := by
    rcases hsh with ((⟨rfl, hne⟩ | ⟨rfl, hne⟩) | ⟨rfl, hne⟩) | ⟨rfl, hne⟩
    · exact ⟨u1, u2, v2, hxu1, hxu2, hxv2, hu12, hv12, hne, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨u1, u2, v1, hxu1, hxu2, hxv1, hu12, hv12.symm, hne, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨u2, u1, v2, hxu2, hxu1, hxv2, hu12.symm, hv12, hne, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨u2, u1, v1, hxu2, hxu1, hxv1, hu12.symm, hv12.symm, hne, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hu_eq, hv_eq⟩ := hxyzw
  let L (a b : Vertex) := (letter (dirLabel a b)).run p
  have hL_symm (a b : Vertex) : L b a = (L a b).symm := dirLabel_symm_run p a b
  -- Exact triangle equivalence for any `(x, a1, a2)` with `{a1, a2} = {y, t}`:
  have tri_iff (a1 a2 t : Vertex) (ha : (a1 = y ∧ a2 = t) ∨ (a1 = t ∧ a2 = y))
      (hadj1 : isAdj x a1 = true) (hadj2 : isAdj a1 a2 = true) (hadj3 : isAdj a2 x = true)
      (val : Assignment q) (hval_y : L x y (val x) = val y) :
      allMatchS p (triEdgeSet (x, a1, a2)) val ↔
        val t = L x t (val x) ∧ (path (cycle3Word (x, a1, a2))).run p (val x) = val x := by
    obtain ⟨j1, hj1⟩ := (isAdj_iff x a1).mp hadj1
    obtain ⟨j2, hj2⟩ := (isAdj_iff a1 a2).mp hadj2
    obtain ⟨j3, hj3⟩ := (isAdj_iff a2 x).mp hadj3
    have je1 := (edgeOfUnordered_some_iff x a1 j1).mpr hj1
    have je2 := (edgeOfUnordered_some_iff a1 a2 j2).mpr hj2
    have je3 := (edgeOfUnordered_some_iff a2 x j3).mpr hj3
    have hrun : (path (cycle3Word (x, a1, a2))).run p = L a2 x * (L a1 a2 * L x a1) := by
      unfold cycle3Word; rw [path_filter_nonzero_run]; simp [path, Word.run, L]
    have hall_iff : allMatchS p (triEdgeSet (x, a1, a2)) val ↔
        L x a1 (val x) = val a1 ∧ L a1 a2 (val a1) = val a2 ∧ L a2 x (val a2) = val x := by
      unfold allMatchS
      constructor
      · intro h
        exact ⟨(matchEdge_iff_dirLabel p x a1 j1 je1 val).mp (h j1 (mem_triEdgeSet_iff.mpr (Or.inl je1))),
               (matchEdge_iff_dirLabel p a1 a2 j2 je2 val).mp (h j2 (mem_triEdgeSet_iff.mpr (Or.inr (Or.inl je2)))),
               (matchEdge_iff_dirLabel p a2 x j3 je3 val).mp (h j3 (mem_triEdgeSet_iff.mpr (Or.inr (Or.inr je3))))⟩
      · rintro ⟨m1, m2, m3⟩ i hi
        rcases mem_triEdgeSet_iff.mp hi with h | h | h
        · rw [je1] at h; cases Option.some.inj h; exact (matchEdge_iff_dirLabel p x a1 j1 je1 val).mpr m1
        · rw [je2] at h; cases Option.some.inj h; exact (matchEdge_iff_dirLabel p a1 a2 j2 je2 val).mpr m2
        · rw [je3] at h; cases Option.some.inj h; exact (matchEdge_iff_dirLabel p a2 x j3 je3 val).mpr m3
    rw [hall_iff, hrun, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · subst a1; subst a2
      constructor
      · rintro ⟨m1, m2, m3⟩
        refine ⟨?_, by rw [m1, m2, m3]⟩
        rw [hL_symm t x]
        exact (Equiv.eq_symm_apply _).mpr m3
      · rintro ⟨ht, hcyc⟩
        refine ⟨hval_y, ?_, ?_⟩
        · have h3 : L t x (val t) = val x := by
            rw [ht, hL_symm x t]; exact (L x t).symm_apply_apply _
          rw [← hval_y]
          exact (L t x).injective (hcyc.trans h3.symm)
        · rw [ht, hL_symm x t]; exact (L x t).symm_apply_apply _
    · subst a1; subst a2
      constructor
      · rintro ⟨m1, m2, m3⟩
        exact ⟨m1.symm, by rw [m1, m2, m3]⟩
      · rintro ⟨ht, hcyc⟩
        refine ⟨ht.symm, ?_, ?_⟩
        · have h3 : L y x (val y) = val x := by
            rw [← hval_y, hL_symm x y]; exact (L x y).symm_apply_apply _
          rw [ht]
          exact (L y x).injective (hcyc.trans h3.symm)
        · rw [← hval_y, hL_symm x y]; exact (L x y).symm_apply_apply _
  have hxy_edge : ∃ jy, edgeOfUnordered x y = some jy ∧ jy ∈ diaEdgeSet ((x, u1, u2), (x, v1, v2)) := by
    rcases hu_eq with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · obtain ⟨j, hj⟩ := (isAdj_iff x y).mp (hu1 ▸ hax1)
      have je := (edgeOfUnordered_some_iff x y j).mpr hj
      exact ⟨j, je, mem_diaEdgeSet_iff.mpr (Or.inl (mem_triEdgeSet_iff.mpr (Or.inl (hu1.symm ▸ je))))⟩
    · obtain ⟨j, hj⟩ := (isAdj_iff y x).mp (hu2 ▸ ha2x)
      have je := (edgeOfUnordered_some_iff y x j).mpr hj
      have je' := (edgeOfUnordered_some_iff x y j).mpr hj.symm
      exact ⟨j, je', mem_diaEdgeSet_iff.mpr (Or.inl (mem_triEdgeSet_iff.mpr (Or.inr (Or.inr (hu2.symm ▸ je)))))⟩
  obtain ⟨jy, hjy, hjy_mem⟩ := hxy_edge
  have hdia_iff (val : Assignment q) :
      allMatchS p (diaEdgeSet ((x, u1, u2), (x, v1, v2))) val ↔
        val y = L x y (val x) ∧ val z = L x z (val x) ∧ val w = L x w (val x) ∧
        passes p [path (cycle3Word (x, u1, u2)), path (cycle3Word (x, v1, v2))] (val x) := by
    have hsplit : allMatchS p (diaEdgeSet ((x, u1, u2), (x, v1, v2))) val ↔
        allMatchS p (triEdgeSet (x, u1, u2)) val ∧ allMatchS p (triEdgeSet (x, v1, v2)) val := by
      unfold allMatchS
      constructor
      · intro h
        exact ⟨fun i hi => h i (mem_diaEdgeSet_iff.mpr (Or.inl hi)),
               fun i hi => h i (mem_diaEdgeSet_iff.mpr (Or.inr hi))⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases mem_diaEdgeSet_iff.mp hi with hi1 | hi2
        · exact h1 i hi1
        · exact h2 i hi2
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      have hval_y : L x y (val x) = val y :=
        (matchEdge_iff_dirLabel p x y jy hjy val).mp
          (by rcases mem_diaEdgeSet_iff.mp hjy_mem with hm | hm
              · exact h1 jy hm
              · exact h2 jy hm)
      obtain ⟨hz, hcz⟩ := (tri_iff u1 u2 z hu_eq hax1 ha12 ha2x val hval_y).mp h1
      obtain ⟨hw, hcw⟩ := (tri_iff v1 v2 w hv_eq hbx1 hb12 hb2x val hval_y).mp h2
      refine ⟨hval_y.symm, hz, hw, ?_⟩
      intro wk hwk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwk
      rcases hwk with rfl | rfl
      · exact hcz
      · exact hcw
    · rintro ⟨hy, hz, hw, hpass⟩
      have hcz := hpass (path (cycle3Word (x, u1, u2))) (by simp)
      have hcw := hpass (path (cycle3Word (x, v1, v2))) (by simp)
      exact ⟨(tri_iff u1 u2 z hu_eq hax1 ha12 ha2x val hy.symm).mpr ⟨hz, hcz⟩,
             (tri_iff v1 v2 w hv_eq hbx1 hb12 hb2x val hy.symm).mpr ⟨hw, hcw⟩⟩
  let V : Finset Vertex := {x, y, z, w}
  have hVcard : V.card = 4 := by simp [V, hxy, hxz, hxw, hyz, hyw, hzw]
  let e : {val : Assignment q // allMatchS p (diaEdgeSet ((x, u1, u2), (x, v1, v2))) val} ≃
      {c : Lab q // passes p [path (cycle3Word (x, u1, u2)), path (cycle3Word (x, v1, v2))] c} ×
        ({v : Vertex // v ∉ V} → Lab q) :=
    { toFun := fun val =>
        (⟨val.val x, ((hdia_iff val.val).mp val.property).2.2.2⟩, fun v => val.val v.val)
      invFun := fun ⟨c, rest⟩ =>
        ⟨fun v =>
          if k1 : v = x then c.val
          else if k2 : v = y then L x y c.val
          else if k3 : v = z then L x z c.val
          else if k4 : v = w then L x w c.val
          else rest ⟨v, by simp [V, k1, k2, k3, k4]⟩,
         (hdia_iff _).mpr (by
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [hxy.symm]
          · simp [hxz.symm, hyz.symm]
          · simp [hxw.symm, hyw.symm, hzw.symm]
          · simpa using c.property)⟩
      left_inv := fun val => Subtype.ext (funext fun v => by
        obtain ⟨hy, hz, hw, _⟩ := (hdia_iff val.val).mp val.property
        by_cases k1 : v = x
        · rw [k1]; simp
        · by_cases k2 : v = y
          · rw [k2]; simp [hxy.symm, hy]
          · by_cases k3 : v = z
            · rw [k3]; simp [hxz.symm, hyz.symm, hz]
            · by_cases k4 : v = w
              · rw [k4]; simp [hxw.symm, hyw.symm, hzw.symm, hw]
              · simp [k1, k2, k3, k4])
      right_inv := fun ⟨c, rest⟩ => by
        ext
        · simp
        · rename_i v
          have hv := v.property
          simp only [V, mem_insert, mem_singleton, not_or] at hv
          simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_coe, hVcard]
  simp only [Fintype.card_fin, Lab, Nat.cast_mul, Nat.cast_pow, weight, Fintype.card_subtype]

/-! ## Section 6: Evaluating `evalTerms` and proving `LowTable` -/

lemma weight_nil (p : Cover q) : weight p [] = (q : ℝ) := by
  unfold weight passes
  simp [Lab]

lemma product_replicate_nil (p : Cover q) (n : ℕ) :
    product p (List.replicate n []) = (q : ℝ) ^ n := by
  induction n with
  | zero => simp [product]
  | succ n ih => simp [List.replicate_succ, product, weight_nil, ih, pow_succ']

lemma evalTerms_of_const_sign (p : Cover q) (ts : List Term) (c : ℝ)
    (hs : ∀ t ∈ ts, t.sign = c) :
    evalTerms p ts = c * ((ts.map Term.blocks).map (product p)).sum := by
  induction ts with
  | nil => simp [evalTerms]
  | cons t ts ih =>
    unfold evalTerms at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [hs t (by simp), ih (fun u hu => hs u (by simp [hu]))]
    ring

lemma product_cons_replicate_nil (p : Cover q) (b : List Word) (n : ℕ) :
    product p (b :: List.replicate n []) = weight p b * (q : ℝ) ^ n := by
  rw [← product_replicate_nil p n]
  rfl

lemma evalTerms_trianglePlusEdge (p : Cover q) :
    evalTerms p trianglePlusEdge =
      (allTris.map fun t => weight p [path (cycle3Word t)] * (q : ℝ) ^ 16).sum := by
  rw [evalTerms_of_const_sign p trianglePlusEdge 1 trianglePlusEdge_sign, one_mul,
    trianglePlusEdge_blocks_eq, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ => product_cons_replicate_nil p [path (cycle3Word t)] 16)

lemma evalTerms_untwistedSquares (p : Cover q) :
    evalTerms p untwistedSquares =
      (evenSqs.map fun s => weight p [path (cycle4Word s)] * (q : ℝ) ^ 16).sum := by
  rw [evalTerms_of_const_sign p untwistedSquares 1 untwistedSquares_sign, one_mul,
    untwistedSquares_blocks_eq, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun s _ => product_cons_replicate_nil p [path (cycle4Word s)] 16)

lemma evalTerms_diamonds (p : Cover q) :
    evalTerms p diamonds =
      -(allDias.map fun d => weight p [path (cycle3Word d.1), path (cycle3Word d.2)] * (q : ℝ) ^ 16).sum := by
  rw [evalTerms_of_const_sign p diamonds (-1) diamonds_sign, neg_one_mul,
    diamonds_blocks_eq, List.map_map]
  exact congrArg Neg.neg (congrArg List.sum (List.map_congr_left fun d _ =>
    product_cons_replicate_nil p [path (cycle3Word d.1), path (cycle3Word d.2)] 16))

lemma squaresValue_cube (p : Cover q) :
    squaresValue p cube.squares =
      (oddSqs.map fun s => weight p [path (cycle4Word s)]).sum := by
  unfold squaresValue
  rw [← oddSqs_blocks_eq, List.map_map]
  rfl

lemma evalTerms_append (p : Cover q) (a b : List Term) :
    evalTerms p (a ++ b) = evalTerms p a + evalTerms p b := by
  unfold evalTerms
  rw [List.map_append, List.sum_append]

lemma evalTerms_replicate_flatten (p : Cover q) (n : ℕ) (ts : List Term) :
    evalTerms p (List.replicate n ts).flatten = (n : ℝ) * evalTerms p ts := by
  induction n with
  | zero => simp [evalTerms]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, evalTerms_append, ih, Nat.cast_add,
      Nat.cast_one]
    ring

lemma lowTable_zero (p : Cover 0) :
    (edges.sublists.map (small p)).sum = shortTerms p := by
  have hsmall : ∀ s : List Edge, small p s = 0 := by
    intro s
    unfold small
    split_ifs with h
    · rfl
    · rw [← forest_count p s]
      have hemp : IsEmpty {x : Assignment 0 // allMatch p s x} :=
        ⟨fun x => Fin.elim0 (x.val 0)⟩
      simp
  have hlhs : (edges.sublists.map (small p)).sum = 0 := by
    have : edges.sublists.map (small p) = List.replicate edges.sublists.length 0 :=
      List.eq_replicate_iff.mpr ⟨by simp, fun y hy => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy; exact hsmall s⟩
    rw [this, List.sum_replicate, nsmul_zero]
  rw [hlhs]
  unfold shortTerms
  rw [evalTerms_append, evalTerms_append, evalTerms_replicate_flatten,
    evalTerms_trianglePlusEdge, evalTerms_untwistedSquares, evalTerms_diamonds]
  have hlow : low.eval (0 : ℝ) = 0 := by simp [low]
  simp only [Nat.cast_zero, hlow, zero_pow (by decide : 17 ≠ 0), zero_pow (by decide : 16 ≠ 0),
    mul_zero, zero_add, add_zero]
  simp

/-- Kernel-verified proof of `DP.Cube.LowTable`, discharging the finite rank-≤3 table bridge
completely inside Lean without Python or `native_decide`. -/
theorem lowTable : LowTable := by
  intro q p ht
  by_cases hq0 : q = 0
  · subst hq0; exact lowTable_zero p
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  rw [sum_sublists_edges]
  let g (S : Finset (Fin 64)) : ℝ := small p (sublistEdges S)
  change ∑ S : Finset (Fin 64), g S = shortTerms p
  -- Evaluate `g S` in terms of `comps` and `allMatchS`
  have hg (S : Finset (Fin 64)) :
      g S = if rank S ≤ 3 then (-1 : ℝ) ^ S.card * (Fintype.card {x : Assignment q // allMatchS p S x} : ℝ) else 0 := by
    unfold g small sign
    rw [components_length_eq S, sublistEdges_length S, product_components_eq_card p S]
    have h20 := comps_card_le_20 S
    by_cases h : (comps S).card ≤ 16
    · have hr : ¬ rank S ≤ 3 := by unfold rank; omega
      simp [h, hr]
    · have hr : rank S ≤ 3 := by unfold rank; omega
      simp [h, hr]
  -- Partition the support `{S | rank S ≤ 3}` into the 9 pairwise-disjoint families
  let Good : Finset (Finset (Fin 64)) := Finset.univ.filter (fun S => rank S ≤ 3)
  have hfilter : ∑ S : Finset (Fin 64), g S = ∑ S ∈ Good, g S := by
    symm
    apply Finset.sum_subset (subset_univ Good)
    intro S _ hnot
    simp only [Good, mem_filter, mem_univ, true_and] at hnot
    rw [hg]
    simp only [hnot, ↓reduceIte]
  rw [hfilter]
  -- Cardinality helpers for each family
  have hF0_card : ∀ S ∈ F0, S.card = 0 := by intro S hS; simp [F0] at hS; simp [hS]
  have hF1_card : ∀ S ∈ F1, S.card = 1 := fun S hS => (mem_powersetCard.mp hS).2
  have hF2_card : ∀ S ∈ F2, S.card = 2 := fun S hS => (mem_powersetCard.mp hS).2
  have hF3t_card : ∀ S ∈ F3_tri, S.card = 3 := by
    intro S hS
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    exact triEdgeSet_card ht
  have hF3f_card : ∀ S ∈ F3_for, S.card = 3 := fun S hS => (mem_powersetCard.mp (mem_sdiff.mp hS).1).2
  have hF4t_card : ∀ S ∈ F4_tri, S.card = 4 := by
    intro S hS
    obtain ⟨T, hT, hST⟩ := mem_biUnion.mp hS
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hST
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hF3t_card T hT]
  have hF4se_card : ∀ S ∈ F4_sq_even, S.card = 4 := by
    intro S hS
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    exact sqEdgeSet_card ((perm_sortSqs allSqs).mem_iff.mp (List.mem_filter.mp hs).1)
  have hF4so_card : ∀ S ∈ F4_sq_odd, S.card = 4 := by
    intro S hS
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    exact sqEdgeSet_card ((perm_sortSqs allSqs).mem_iff.mp (List.mem_filter.mp hs).1)
  have hF5d_card : ∀ S ∈ F5_dia, S.card = 5 := by
    intro S hS
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    exact diaEdgeSet_card hd
  -- `Good` is the exact disjoint union of the 9 families
  have hGood_eq : Good =
      F0 ∪ F1 ∪ F2 ∪ F3_tri ∪ F3_for ∪ F4_tri ∪ F4_sq_even ∪ F4_sq_odd ∪ F5_dia := by
    ext S
    simp only [Good, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro hr
      have hle5 := card_le_five_of_rank_le_three hr
      rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5) with
        hc | hc | hc | hc | hc | hc
      · have : S = ∅ := Finset.card_eq_zero.mp hc
        simp [F0, this]
      · simp [F1, mem_powersetCard, hc]
      · simp [F2, mem_powersetCard, hc]
      · by_cases htri : S ∈ F3_tri
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr htri)))))
        · have hf : S ∈ F3_for := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S, hc⟩, htri⟩
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))
      · rcases card_four_classify hc hr with h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
      · exact Or.inr (card_five_classify hc hr)
    · intro hmem
      rcases hmem with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
      · exact (rank_le_card S).trans (by rw [hF0_card S h]; decide)
      · exact (rank_le_card S).trans (by rw [hF1_card S h]; decide)
      · exact (rank_le_card S).trans (by rw [hF2_card S h]; decide)
      · exact (rank_le_card S).trans (by rw [hF3t_card S h])
      · exact (rank_le_card S).trans (by rw [hF3f_card S h])
      · obtain ⟨T, hT, hST⟩ := mem_biUnion.mp h
        obtain ⟨i, _, rfl⟩ := mem_image.mp hST
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
        exact (rank_insert_le _ i).trans (Nat.add_le_add_right (rank_tri ht) 1)
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact rank_sq ((perm_sortSqs allSqs).mem_iff.mp (List.mem_filter.mp hs).1)
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact rank_sq ((perm_sortSqs allSqs).mem_iff.mp (List.mem_filter.mp hs).1)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact rank_dia hd
  -- Disjointness by cardinality (plus explicit same-cardinality disjointness)
  have disj_by_card {A B : Finset (Finset (Fin 64))} {a b : ℕ}
      (hA : ∀ S ∈ A, S.card = a) (hB : ∀ S ∈ B, S.card = b) (hab : a ≠ b) : Disjoint A B :=
    Finset.disjoint_left.mpr fun S ha hb => hab ((hA S ha).symm.trans (hB S hb))
  rw [hGood_eq]
  rw [Finset.sum_union (by
        simp only [disjoint_union_left]
        refine ⟨⟨⟨⟨⟨⟨⟨disj_by_card hF0_card hF5d_card (by decide),
          disj_by_card hF1_card hF5d_card (by decide)⟩,
          disj_by_card hF2_card hF5d_card (by decide)⟩,
          disj_by_card hF3t_card hF5d_card (by decide)⟩,
          disj_by_card hF3f_card hF5d_card (by decide)⟩,
          disj_by_card hF4t_card hF5d_card (by decide)⟩,
          disj_by_card hF4se_card hF5d_card (by decide)⟩,
          disj_by_card hF4so_card hF5d_card (by decide)⟩)]
  rw [Finset.sum_union (by
        simp only [disjoint_union_left]
        refine ⟨⟨⟨⟨⟨⟨disj_by_card hF0_card hF4so_card (by decide),
          disj_by_card hF1_card hF4so_card (by decide)⟩,
          disj_by_card hF2_card hF4so_card (by decide)⟩,
          disj_by_card hF3t_card hF4so_card (by decide)⟩,
          disj_by_card hF3f_card hF4so_card (by decide)⟩,
          (Finset.disjoint_union_right.mp F4_tri_disjoint_sq).2⟩,
          F4_sq_disjoint⟩)]
  rw [Finset.sum_union (by
        simp only [disjoint_union_left]
        refine ⟨⟨⟨⟨⟨disj_by_card hF0_card hF4se_card (by decide),
          disj_by_card hF1_card hF4se_card (by decide)⟩,
          disj_by_card hF2_card hF4se_card (by decide)⟩,
          disj_by_card hF3t_card hF4se_card (by decide)⟩,
          disj_by_card hF3f_card hF4se_card (by decide)⟩,
          (Finset.disjoint_union_right.mp F4_tri_disjoint_sq).1⟩)]
  rw [Finset.sum_union (by
        simp only [disjoint_union_left]
        refine ⟨⟨⟨⟨disj_by_card hF0_card hF4t_card (by decide),
          disj_by_card hF1_card hF4t_card (by decide)⟩,
          disj_by_card hF2_card hF4t_card (by decide)⟩,
          disj_by_card hF3t_card hF4t_card (by decide)⟩,
          disj_by_card hF3f_card hF4t_card (by decide)⟩)]
  rw [Finset.sum_union (by
        simp only [disjoint_union_left]
        refine ⟨⟨⟨disj_by_card hF0_card hF3f_card (by decide),
          disj_by_card hF1_card hF3f_card (by decide)⟩,
          disj_by_card hF2_card hF3f_card (by decide)⟩,
          Finset.disjoint_sdiff⟩)]
  rw [Finset.sum_union (by
        simp only [disjoint_union_left]
        refine ⟨⟨disj_by_card hF0_card hF3t_card (by decide),
          disj_by_card hF1_card hF3t_card (by decide)⟩,
          disj_by_card hF2_card hF3t_card (by decide)⟩)]
  rw [Finset.sum_union (by
        simp only [disjoint_union_left]
        exact ⟨disj_by_card hF0_card hF2_card (by decide),
          disj_by_card hF1_card hF2_card (by decide)⟩)]
  rw [Finset.sum_union (disj_by_card hF0_card hF1_card (by decide))]
  -- Now evaluate each of the 9 sums!
  have hS0 : ∑ S ∈ F0, g S = (q : ℝ) ^ 20 := by
    rw [F0, Finset.sum_singleton, hg]
    have hr : rank ∅ = 0 := by simp [rank, comps_empty]
    have hr3 : rank ∅ ≤ 3 := by omega
    simp only [hr3, ↓reduceIte]
    rw [card_forest p hq ∅ (by simp [hr])]
    simp
  have hS1 : ∑ S ∈ F1, g S = -64 * (q : ℝ) ^ 19 := by
    have hcongr : ∑ S ∈ F1, g S = ∑ _S ∈ F1, -((q : ℝ) ^ 19) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hc := hF1_card S hS
      have hf := rank_eq_card_of_card_le_two (by omega : S.card ≤ 2)
      have hr3 : rank S ≤ 3 := by omega
      rw [hg]; simp only [hr3, ↓reduceIte]
      rw [card_forest p hq S hf, hc]
      ring
    rw [hcongr, Finset.sum_const, F1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hc1 : Nat.choose 64 1 = 64 := by decide
    rw [hc1]; norm_num
  have hS2 : ∑ S ∈ F2, g S = 2016 * (q : ℝ) ^ 18 := by
    have hcongr : ∑ S ∈ F2, g S = ∑ _S ∈ F2, (q : ℝ) ^ 18 := by
      apply Finset.sum_congr rfl
      intro S hS
      have hc := hF2_card S hS
      have hf := rank_eq_card_of_card_le_two (by omega : S.card ≤ 2)
      have hr3 : rank S ≤ 3 := by omega
      rw [hg]; simp only [hr3, ↓reduceIte]
      rw [card_forest p hq S hf, hc]
      ring
    rw [hcongr, Finset.sum_const, F2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hc2 : Nat.choose 64 2 = 2016 := by decide
    rw [hc2]; norm_num
  have hS3f : ∑ S ∈ F3_for, g S = -41616 * (q : ℝ) ^ 17 := by
    have hcongr : ∑ S ∈ F3_for, g S = ∑ _S ∈ F3_for, -((q : ℝ) ^ 17) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hc := hF3f_card S hS
      have hnt : S ∉ F3_tri := (mem_sdiff.mp hS).2
      have hf := card_three_forest_or_tri hc hnt
      have hr3 : rank S ≤ 3 := by omega
      rw [hg]; simp only [hr3, ↓reduceIte]
      rw [card_forest p hq S (by omega), hc]
      ring
    have hsub3 : F3_tri ⊆ (Finset.univ : Finset (Fin 64)).powersetCard 3 := fun S hS =>
      mem_powersetCard.mpr ⟨subset_univ S, hF3t_card S hS⟩
    have hF3t_sz : F3_tri.card = 48 := by
      rw [F3_tri, List.toFinset_card_of_nodup nodup_map_triEdgeSet, List.length_map, allTris_len]
    rw [hcongr, Finset.sum_const, F3_for, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub3,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hF3t_sz]
    have hc3 : Nat.choose 64 3 = 41664 := by decide
    rw [hc3]; norm_num
  have hS3t : ∑ S ∈ F3_tri, g S = -48 * (q : ℝ) ^ 18 + D p * (q : ℝ) ^ 17 := by
    rw [F3_tri, List.sum_toFinset _ nodup_map_triEdgeSet, List.map_map]
    have hlist : (allTris.map (g ∘ triEdgeSet)).sum =
        (allTris.map fun t => -((q : ℝ) ^ 18) + ((broken p (triToParTri t)).card : ℝ) * (q : ℝ) ^ 17).sum := by
      refine congrArg List.sum (List.map_congr_left fun t ht' => ?_)
      rcases t with ⟨a, b, c⟩
      simp only [Function.comp_apply]
      obtain ⟨hab, hbc, h1, h2, h3⟩ := (mem_allTris_iff a b c).mp ht'
      have h3' : isAdj c a = true := by
        obtain ⟨j, hj⟩ := (isAdj_iff a c).mp h2
        exact (isAdj_iff c a).mpr ⟨j, hj.symm⟩
      have hr3 : rank (triEdgeSet (a, b, c)) ≤ 3 := (rank_tri ht').trans (by decide)
      rw [hg]; simp only [hr3, ↓reduceIte]
      rw [triEdgeSet_card ht',
        card_cycle3 p (ne_of_lt hab) (ne_of_lt (hab.trans hbc)) (ne_of_lt hbc) h1 h3 h3']
      have hwb := weight_tri_add_broken p ht ht'
      have hwb' : weight p [path (cycle3Word (a, b, c))] = (q : ℝ) - ((broken p (triToParTri (a, b, c))).card : ℝ) := by
        linarith only [hwb]
      rw [hwb']
      ring
    rw [hlist]
    have hsplit_sum : ∀ l : List (Vertex × Vertex × Vertex),
        (l.map fun t => -((q : ℝ) ^ 18) + ((broken p (triToParTri t)).card : ℝ) * (q : ℝ) ^ 17).sum =
        -(l.length : ℝ) * (q : ℝ) ^ 18 + ((l.map fun t => ((broken p (triToParTri t)).card : ℝ)).sum) * (q : ℝ) ^ 17 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        ring
    rw [hsplit_sum, allTris_len]
    have hD : (allTris.map fun t => ((broken p (triToParTri t)).card : ℝ)).sum = D p := by
      unfold D defect
      rw [← allTris_eq_parity_triangles, List.sum_toFinset _ (by rw [allTris_eq_parity_triangles]; exact parity_triangles_nodup)]
      simp only [List.map_map, Nat.cast_list_sum, Function.comp_def]
    rw [hD]
    ring
  have hS4t : ∑ S ∈ F4_tri, g S = evalTerms p (List.replicate 61 trianglePlusEdge).flatten := by
    rw [evalTerms_replicate_flatten, evalTerms_trianglePlusEdge]
    rw [F4_tri, Finset.sum_biUnion]
    · rw [F3_tri, List.sum_toFinset _ nodup_map_triEdgeSet]
      have hmap : ((allTris.map triEdgeSet).map
          (fun T => ∑ S ∈ (Finset.univ \ T).image (fun i => insert i T), g S)).sum =
          61 * (allTris.map fun t => weight p [path (cycle3Word t)] * (q : ℝ) ^ 16).sum := by
        rw [List.map_map]
        have hcongr : allTris.map (fun t => ∑ S ∈ (Finset.univ \ triEdgeSet t).image (fun i => insert i (triEdgeSet t)), g S) =
            allTris.map (fun t => 61 * (weight p [path (cycle3Word t)] * (q : ℝ) ^ 16)) := by
          apply List.map_congr_left
          intro t ht'
          rw [Finset.sum_image]
          · have hsub : ∑ i ∈ Finset.univ \ triEdgeSet t, g (insert i (triEdgeSet t)) =
                ∑ _i ∈ Finset.univ \ triEdgeSet t, weight p [path (cycle3Word t)] * (q : ℝ) ^ 16 := by
              apply Finset.sum_congr rfl
              intro i hi
              have hiT : i ∉ triEdgeSet t := (mem_sdiff.mp hi).2
              have hr3 : rank (insert i (triEdgeSet t)) ≤ 3 :=
                (rank_insert_le _ i).trans (Nat.add_le_add_right (rank_tri ht') 1)
              rw [hg]; simp only [hr3, ↓reduceIte]
              rw [card_insert_of_notMem hiT, triEdgeSet_card ht', card_tri_plus_edge p hq ht' hiT]
              ring
            rw [hsub, Finset.sum_const, card_sdiff, inter_eq_left.mpr (subset_univ _),
              card_univ, Fintype.card_fin, triEdgeSet_card ht']
            norm_num
          · intro i hi j hj hij
            dsimp only at hij
            have hiT : i ∉ triEdgeSet t := (mem_sdiff.mp hi).2
            have hmem : i ∈ insert j (triEdgeSet t) := hij ▸ mem_insert_self i _
            rcases mem_insert.mp hmem with h | h
            · exact h
            · exact False.elim (hiT h)
        change (allTris.map fun t => ∑ S ∈ (Finset.univ \ triEdgeSet t).image (fun i => insert i (triEdgeSet t)), g S).sum = _
        rw [hcongr]
        induction allTris with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      exact hmap
    · intro T1 hT1 T2 hT2 hne
      change Disjoint ((Finset.univ \ T1).image (fun i => insert i T1)) ((Finset.univ \ T2).image (fun i => insert i T2))
      rw [Finset.disjoint_left]
      intro S h1 h2
      obtain ⟨i1, hi1, rfl⟩ := mem_image.mp h1
      obtain ⟨i2, hi2, heq⟩ := mem_image.mp h2
      have hsub : T1 ∪ T2 ⊆ insert i1 T1 :=
        Finset.union_subset (subset_insert _ _) (heq ▸ subset_insert _ _)
      have hunion : (T1 ∪ T2).card ≤ 4 :=
        (card_le_card hsub).trans (by rw [card_insert_of_notMem (mem_sdiff.mp hi1).2, hF3t_card T1 hT1])
      have hinter := Finset.card_union_add_card_inter T1 T2
      rw [hF3t_card T1 hT1, hF3t_card T2 hT2] at hinter
      exact hne (tri_share_two_edges_eq hT1 hT2 (by omega))
  have hS4se : ∑ S ∈ F4_sq_even, g S = evalTerms p untwistedSquares := by
    rw [evalTerms_untwistedSquares]
    have hnd : (evenSqs.map sqEdgeSet).Nodup := by
      have hsub : evenSqs.Sublist (sortSqs allSqs) := List.filter_sublist
      have hnd_all : ((sortSqs allSqs).map sqEdgeSet).Nodup :=
        ((perm_sortSqs allSqs).map sqEdgeSet).nodup_iff.mpr nodup_map_sqEdgeSet
      exact (hsub.map sqEdgeSet).nodup hnd_all
    rw [F4_sq_even, List.sum_toFinset _ hnd, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    have hsAll : s ∈ allSqs := (perm_sortSqs allSqs).mem_iff.mp (List.mem_filter.mp hs).1
    simp only [Function.comp_apply]
    have hr3 : rank (sqEdgeSet s) ≤ 3 := rank_sq hsAll
    rw [hg]; simp only [hr3, ↓reduceIte]
    rw [sqEdgeSet_card hsAll, card_cycle4 p hsAll]
    ring
  have hS4so : ∑ S ∈ F4_sq_odd, g S = squaresValue p cube.squares * (q : ℝ) ^ 16 := by
    rw [squaresValue_cube]
    have hnd : (oddSqs.map sqEdgeSet).Nodup := by
      have hsub : oddSqs.Sublist (sortSqs allSqs) := List.filter_sublist
      have hnd_all : ((sortSqs allSqs).map sqEdgeSet).Nodup :=
        ((perm_sortSqs allSqs).map sqEdgeSet).nodup_iff.mpr nodup_map_sqEdgeSet
      exact (hsub.map sqEdgeSet).nodup hnd_all
    rw [F4_sq_odd, List.sum_toFinset _ hnd, List.map_map]
    have hcongr : oddSqs.map (g ∘ sqEdgeSet) =
        oddSqs.map (fun s => weight p [path (cycle4Word s)] * (q : ℝ) ^ 16) := by
      apply List.map_congr_left
      intro s hs
      have hsAll : s ∈ allSqs := (perm_sortSqs allSqs).mem_iff.mp (List.mem_filter.mp hs).1
      simp only [Function.comp_apply]
      have hr3 : rank (sqEdgeSet s) ≤ 3 := rank_sq hsAll
      rw [hg]; simp only [hr3, ↓reduceIte]
      rw [sqEdgeSet_card hsAll, card_cycle4 p hsAll]
      ring
    rw [hcongr]
    induction oddSqs with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hS5d : ∑ S ∈ F5_dia, g S = evalTerms p diamonds := by
    rw [evalTerms_diamonds, F5_dia, List.sum_toFinset _ nodup_map_diaEdgeSet, List.map_map]
    have hcongr : allDias.map (g ∘ diaEdgeSet) =
        allDias.map (fun d => -(weight p [path (cycle3Word d.1), path (cycle3Word d.2)] * (q : ℝ) ^ 16)) := by
      apply List.map_congr_left
      intro d hd
      simp only [Function.comp_apply]
      have hr3 : rank (diaEdgeSet d) ≤ 3 := rank_dia hd
      rw [hg]; simp only [hr3, ↓reduceIte]
      rw [diaEdgeSet_card hd, card_diamond p hd]
      ring
    rw [hcongr]
    induction allDias with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hS0, hS1, hS2, hS3t, hS3f, hS4t, hS4se, hS4so, hS5d]
  unfold shortTerms
  rw [evalTerms_append, evalTerms_append]
  have hlow : low.eval (q : ℝ) =
      (q : ℝ) ^ 20 - 64 * (q : ℝ) ^ 19 + 1968 * (q : ℝ) ^ 18 - 41616 * (q : ℝ) ^ 17 := by
    simp [low]
  rw [hlow]
  ring

/-- Completely unconditional disproof of Kaul–Mudrock Question 7 for raw DP colorings
of the 20-vertex coned antipodal 4-cube (zero Python bridge, standard Lean axioms only). -/
theorem raw_not_eventually_polynomial_unconditional : ¬ RawEventual :=
  raw_not_eventually_polynomial lowTable

/-! ## Arbitrary Partial-Matching DP-Covers (`RawPartial`) -/

/-- An arbitrary partial `q`-fold DP-cover on the 64 edges of the 20-vertex coned antipodal 4-cube:
each edge receives an arbitrary partial matching (injective partial function `Lab q → Option (Lab q)`),
matching the standard Bernshteyn–Kostochka / Kaul–Mudrock definition. -/
structure RawPartial (q : ℕ) where
  matchFun : Edge → Lab q → Option (Lab q)
  inj : ∀ e a b c, matchFun e a = some c → matchFun e b = some c → a = b

def legalPartial {q : ℕ} (M : RawPartial q) (x : Assignment q) : Prop :=
  ∀ e ∈ edges, M.matchFun e (x e.1) ≠ some (x e.2.1)

def rawPartialCount {q : ℕ} (M : RawPartial q) : ℝ :=
  Fintype.card {x : Assignment q // legalPartial M x}

def Raw.toPartial {q : ℕ} (A : Raw q) : RawPartial q where
  matchFun e a := some (A e a)
  inj e a b c ha hb := by
    have h1 : A e a = c := Option.some.inj ha
    have h2 : A e b = c := Option.some.inj hb
    exact (A e).injective (h1.trans h2.symm)

lemma rawPartialCount_toPartial {q : ℕ} (A : Raw q) :
    rawPartialCount A.toPartial = rawCount A := by
  unfold rawPartialCount rawCount
  congr 1
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ => ⟨x, fun e he hm => hx e he (by simp [Raw.toPartial, hm])⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, fun e he hm => hx e he (Option.some.inj (by simpa [Raw.toPartial] using hm))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Every injective partial map on `Fin q` extends to a bijection `Equiv.Perm (Fin q)`. -/
private lemma extend_partial_perm {q : ℕ} (f : Lab q → Option (Lab q))
    (hinj : ∀ a b c, f a = some c → f b = some c → a = b) :
    ∃ π : Equiv.Perm (Lab q), ∀ a b, f a = some b → π a = b := by
  let dom : Finset (Lab q) := Finset.univ.filter (fun a => (f a).isSome)
  let rng : Finset (Lab q) := Finset.univ.filter (fun b => ∃ a, f a = some b)
  have hcard : dom.card = rng.card := by
    refine Finset.card_bij (fun a ha => (f a).get (Finset.mem_filter.mp ha).2) ?_ ?_ ?_
    · intro a ha
      simp only [rng, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, (Option.some_get (Finset.mem_filter.mp ha).2).symm⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Option.some_get (Finset.mem_filter.mp ha₁).2).symm
      have h2 := (Option.some_get (Finset.mem_filter.mp ha₂).2).symm
      rw [← heq] at h2
      exact hinj a₁ a₂ _ h1 h2
    · intro b hb
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hb).2
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [ha]⟩, by simp [ha]⟩
  have heq_card : Fintype.card {a : Lab q // a ∉ dom} = Fintype.card {b : Lab q // b ∉ rng} := by
    have h1 : Fintype.card {a : Lab q // a ∉ dom} = (Finset.univ \ dom).card := by
      rw [Fintype.card_subtype]; congr 1; ext a; simp
    have h2 : Fintype.card {b : Lab q // b ∉ rng} = (Finset.univ \ rng).card := by
      rw [Fintype.card_subtype]; congr 1; ext b; simp
    rw [h1, h2, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ dom),
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ rng), hcard]
  obtain ⟨eRem⟩ := Fintype.card_eq.mp heq_card
  let toFun (a : Lab q) : Lab q :=
    if h : a ∈ dom then (f a).get (Finset.mem_filter.mp h).2 else (eRem ⟨a, h⟩).val
  have hto_inj : Function.Injective toFun := by
    intro a₁ a₂ heq
    unfold toFun at heq
    by_cases h1 : a₁ ∈ dom <;> by_cases h2 : a₂ ∈ dom
    · simp only [h1, h2, ↓reduceDIte] at heq
      have e1 := (Option.some_get (Finset.mem_filter.mp h1).2).symm
      have e2 := (Option.some_get (Finset.mem_filter.mp h2).2).symm
      rw [← heq] at e2
      exact hinj a₁ a₂ _ e1 e2
    · simp only [h1, h2, ↓reduceDIte] at heq
      exfalso
      have hmem : (eRem ⟨a₂, h2⟩).val ∈ rng := by
        rw [← heq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a₁, (Option.some_get (Finset.mem_filter.mp h1).2).symm⟩⟩
      exact (eRem ⟨a₂, h2⟩).property hmem
    · simp only [h1, h2, ↓reduceDIte] at heq
      exfalso
      have hmem : (eRem ⟨a₁, h1⟩).val ∈ rng := by
        rw [heq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a₂, (Option.some_get (Finset.mem_filter.mp h2).2).symm⟩⟩
      exact (eRem ⟨a₁, h1⟩).property hmem
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eRem.injective (Subtype.ext heq))
  refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hto_inj), ?_⟩
  intro a b hab
  change toFun a = b
  have ha : a ∈ dom := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [hab]⟩
  simp only [toFun, ha, ↓reduceDIte]
  simp [hab]

theorem RawPartial.exists_full_extension {q : ℕ} (M : RawPartial q) :
    ∃ A : Raw q, rawCount A ≤ rawPartialCount M := by
  have hex : ∀ e : Edge, ∃ π : Equiv.Perm (Lab q), ∀ a b, M.matchFun e a = some b → π a = b :=
    fun e => extend_partial_perm (M.matchFun e) (M.inj e)
  choose A hA using hex
  refine ⟨A, ?_⟩
  unfold rawCount rawPartialCount
  refine Nat.cast_le.mpr (Fintype.card_le_of_injective
    (fun x : {x : Assignment q // legal A x} =>
      (⟨x.1, fun e he hm => x.2 e he (hA e (x.1 e.1) (x.1 e.2.1) hm)⟩ :
        {x : Assignment q // legalPartial M x}))
    (fun x y h => Subtype.ext (congrArg (fun z : {x : Assignment q // legalPartial M x} => z.1) h)))

/-- Minimizing over arbitrary partial DP-covers attains the exact same minimum as full DP-covers. -/
theorem rawPartial_isLeast_iff (q : ℕ) (z : ℝ) :
    IsLeast {w : ℝ | ∃ M : RawPartial q, rawPartialCount M = w} z ↔
    IsLeast {w : ℝ | ∃ A : Raw q, rawCount A = w} z := by
  constructor
  · rintro ⟨⟨M, rfl⟩, hlb⟩
    obtain ⟨A, hAle⟩ := M.exists_full_extension
    have hge : rawPartialCount M ≤ rawCount A :=
      hlb ⟨A.toPartial, rawPartialCount_toPartial A⟩
    have heq : rawCount A = rawPartialCount M := le_antisymm hAle hge
    refine ⟨⟨A, heq⟩, ?_⟩
    rintro w ⟨B, rfl⟩
    exact hlb ⟨B.toPartial, rawPartialCount_toPartial B⟩
  · rintro ⟨⟨A, rfl⟩, hlb⟩
    refine ⟨⟨A.toPartial, rawPartialCount_toPartial A⟩, ?_⟩
    rintro w ⟨M, rfl⟩
    obtain ⟨B, hBle⟩ := M.exists_full_extension
    exact (hlb ⟨B, rfl⟩).trans hBle

/-- Literal partial-cover eventual polynomiality statement (arbitrary partial matchings per edge). -/
def RawPartialEventual : Prop :=
  ∃ (P : Polynomial ℝ) (N : ℕ), ∀ q ≥ N,
    IsLeast {z : ℝ | ∃ M : RawPartial q, rawPartialCount M = z} (P.eval (q : ℝ))

/-- **Completely unconditional disproof of Kaul–Mudrock Question 7 over arbitrary partial DP-covers**
directly inside `kaul-mudrock-dp-coloring` (zero Python bridge, standard Lean axioms only). -/
theorem raw_partial_not_eventually_polynomial_unconditional : ¬ RawPartialEventual := by
  rintro ⟨P, N, hp⟩
  exact raw_not_eventually_polynomial_unconditional
    ⟨P, N, fun q hq => (rawPartial_isLeast_iff q (P.eval (q : ℝ))).mp (hp q hq)⟩

end
end DP.Cube
