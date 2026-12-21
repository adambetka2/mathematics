import dpcoloring.correspondence

namespace DP.Cube
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-!
# Finite graph data and kernel-verified tables for `DP.Cube.LowTable`

All finite `decide` checks on the 20-vertex, 64-edge coned antipodal 4-cube live here,
with zero `sorry`, zero `native_decide`, and zero custom axioms.
-/

/-! ## Section 1: Reindexing `List.sublists` by `Finset (Fin l.length)` -/

def sublistOf {α : Type} (l : List α) (S : Finset (Fin l.length)) : List α :=
  ((List.finRange l.length).filter (fun i => decide (i ∈ S))).map (fun i => l[i])

lemma sublistOf_length {α : Type} (l : List α) (S : Finset (Fin l.length)) :
    (sublistOf l S).length = S.card := by
  unfold sublistOf
  rw [List.length_map]
  have hnd : ((List.finRange l.length).filter (fun i => decide (i ∈ S))).Nodup :=
    (List.nodup_finRange l.length).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

lemma mem_sublistOf {α : Type} {l : List α} {S : Finset (Fin l.length)} {x : α} :
    x ∈ sublistOf l S ↔ ∃ i ∈ S, l[i] = x := by
  unfold sublistOf
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

private lemma sublistOf_cons_map_succ {α : Type} (a : α) (l : List α) (S : Finset (Fin l.length)) :
    sublistOf (a :: l) (S.map (Fin.succEmb l.length)) = sublistOf l S := by
  unfold sublistOf
  simp only [List.length_cons, List.finRange_succ, List.filter_cons]
  have h0 : decide ((0 : Fin (l.length + 1)) ∈ S.map (Fin.succEmb l.length)) = false := by
    simp
  rw [h0]
  simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp [Function.comp]

private lemma sublistOf_cons_insert_zero {α : Type} (a : α) (l : List α) (S : Finset (Fin l.length)) :
    sublistOf (a :: l) (insert 0 (S.map (Fin.succEmb l.length))) = a :: sublistOf l S := by
  unfold sublistOf
  simp only [List.length_cons, List.finRange_succ, List.filter_cons]
  have h0 : decide ((0 : Fin (l.length + 1)) ∈ insert 0 (S.map (Fin.succEmb l.length))) = true := by
    simp
  rw [h0]
  simp only [↓reduceIte, List.map_cons, List.filter_map, List.map_map]
  congr 2
  apply List.filter_congr
  intro i _
  simp [Function.comp]

def finsetSuccEquiv (n : ℕ) : Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) where
  toFun
    | (false, S) => S.map (Fin.succEmb n)
    | (true, S) => insert 0 (S.map (Fin.succEmb n))
  invFun T :=
    (decide ((0 : Fin (n + 1)) ∈ T),
      (Finset.univ : Finset (Fin n)).filter (fun i => i.succ ∈ T))
  left_inv := by
    rintro ⟨b, S⟩
    cases b
    · ext
      · simp
      · simp
    · ext
      · simp
      · simp
  right_inv T := by
    by_cases h0 : (0 : Fin (n + 1)) ∈ T
    · simp only [decide_eq_true h0]
      ext x
      refine Fin.cases ?_ ?_ x
      · simp [h0]
      · intro i
        simp
    · simp only [decide_eq_false h0]
      ext x
      refine Fin.cases ?_ ?_ x
      · simp [h0]
      · intro i
        simp

theorem sum_sublists_eq_sum_finset {α : Type} (l : List α) (f : List α → ℝ) :
    (l.sublists.map f).sum = ∑ S : Finset (Fin l.length), f (sublistOf l S) := by
  rw [((List.sublists_perm_sublists' l).map f).sum_eq]
  induction l generalizing f with
  | nil =>
    simp only [List.sublists'_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [mem_univ, mem_singleton, true_iff]
      ext i
      exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton]
    rfl
  | cons a l ih =>
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map]
    rw [ih f, ih (f ∘ List.cons a)]
    have heq : ∑ S : Finset (Fin (a :: l).length), f (sublistOf (a :: l) S) =
        ∑ x : Bool × Finset (Fin l.length),
          f (sublistOf (a :: l) (finsetSuccEquiv l.length x)) :=
      (Fintype.sum_equiv (finsetSuccEquiv l.length)
        (fun x => f (sublistOf (a :: l) (finsetSuccEquiv l.length x)))
        (fun S => f (sublistOf (a :: l) S)) (fun _ => rfl)).symm
    rw [heq, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [finsetSuccEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    have h1 : ∑ y : Finset (Fin l.length),
        f (sublistOf (a :: l) (insert 0 (y.map (Fin.succEmb l.length)))) =
        ∑ y : Finset (Fin l.length), f (a :: sublistOf l y) :=
      Finset.sum_congr rfl fun y _ => congrArg f (sublistOf_cons_insert_zero a l y)
    have h2 : ∑ y : Finset (Fin l.length),
        f (sublistOf (a :: l) (y.map (Fin.succEmb l.length))) =
        ∑ y : Finset (Fin l.length), f (sublistOf l y) :=
      Finset.sum_congr rfl fun y _ => congrArg f (sublistOf_cons_map_succ a l y)
    rw [h1, h2, add_comm]

/-! ## Section 2: Concrete 20-vertex cube graph lookup and exact cycle/diamond enumeration -/

theorem edges_length_eq : edges.length = 64 := by decide

def edgeAt (i : Fin 64) : Edge :=
  edges[i.val]'(by rw [edges_length_eq]; exact i.isLt)

def edgeOfPair (u v : Vertex) : Option (Fin 64) :=
  match u.val, v.val with
  | 0, 1 => some ⟨0, by decide⟩
  | 0, 2 => some ⟨1, by decide⟩
  | 0, 4 => some ⟨2, by decide⟩
  | 0, 7 => some ⟨3, by decide⟩
  | 1, 3 => some ⟨4, by decide⟩
  | 1, 5 => some ⟨5, by decide⟩
  | 1, 6 => some ⟨6, by decide⟩
  | 2, 3 => some ⟨7, by decide⟩
  | 2, 5 => some ⟨8, by decide⟩
  | 2, 6 => some ⟨9, by decide⟩
  | 3, 4 => some ⟨10, by decide⟩
  | 3, 7 => some ⟨11, by decide⟩
  | 4, 5 => some ⟨12, by decide⟩
  | 4, 6 => some ⟨13, by decide⟩
  | 5, 7 => some ⟨14, by decide⟩
  | 6, 7 => some ⟨15, by decide⟩
  | 0, 8 => some ⟨16, by decide⟩
  | 1, 8 => some ⟨17, by decide⟩
  | 2, 8 => some ⟨18, by decide⟩
  | 3, 8 => some ⟨19, by decide⟩
  | 4, 9 => some ⟨20, by decide⟩
  | 5, 9 => some ⟨21, by decide⟩
  | 6, 9 => some ⟨22, by decide⟩
  | 7, 9 => some ⟨23, by decide⟩
  | 0, 10 => some ⟨24, by decide⟩
  | 1, 10 => some ⟨25, by decide⟩
  | 4, 10 => some ⟨26, by decide⟩
  | 5, 10 => some ⟨27, by decide⟩
  | 2, 11 => some ⟨28, by decide⟩
  | 3, 11 => some ⟨29, by decide⟩
  | 6, 11 => some ⟨30, by decide⟩
  | 7, 11 => some ⟨31, by decide⟩
  | 0, 12 => some ⟨32, by decide⟩
  | 1, 12 => some ⟨33, by decide⟩
  | 7, 12 => some ⟨34, by decide⟩
  | 6, 12 => some ⟨35, by decide⟩
  | 2, 13 => some ⟨36, by decide⟩
  | 3, 13 => some ⟨37, by decide⟩
  | 5, 13 => some ⟨38, by decide⟩
  | 4, 13 => some ⟨39, by decide⟩
  | 0, 14 => some ⟨40, by decide⟩
  | 2, 14 => some ⟨41, by decide⟩
  | 4, 14 => some ⟨42, by decide⟩
  | 6, 14 => some ⟨43, by decide⟩
  | 1, 15 => some ⟨44, by decide⟩
  | 3, 15 => some ⟨45, by decide⟩
  | 5, 15 => some ⟨46, by decide⟩
  | 7, 15 => some ⟨47, by decide⟩
  | 0, 16 => some ⟨48, by decide⟩
  | 2, 16 => some ⟨49, by decide⟩
  | 7, 16 => some ⟨50, by decide⟩
  | 5, 16 => some ⟨51, by decide⟩
  | 1, 17 => some ⟨52, by decide⟩
  | 3, 17 => some ⟨53, by decide⟩
  | 6, 17 => some ⟨54, by decide⟩
  | 4, 17 => some ⟨55, by decide⟩
  | 0, 18 => some ⟨56, by decide⟩
  | 4, 18 => some ⟨57, by decide⟩
  | 7, 18 => some ⟨58, by decide⟩
  | 3, 18 => some ⟨59, by decide⟩
  | 1, 19 => some ⟨60, by decide⟩
  | 5, 19 => some ⟨61, by decide⟩
  | 6, 19 => some ⟨62, by decide⟩
  | 2, 19 => some ⟨63, by decide⟩
  | _, _ => none

def edgeOfUnordered (u v : Vertex) : Option (Fin 64) :=
  match edgeOfPair u v with
  | some i => some i
  | none => edgeOfPair v u

def isAdj (u v : Vertex) : Bool :=
  (edgeOfUnordered u v).isSome

def dirLabel (u v : Vertex) : ℤ :=
  match edgeOfPair u v with
  | some i => (edgeAt i).2.2
  | none =>
    match edgeOfPair v u with
    | some i => -(edgeAt i).2.2
    | none => 0

theorem edgeAt_lt : ∀ i : Fin 64, (edgeAt i).1 < (edgeAt i).2.1 := by decide
theorem edgeAt_ne (i : Fin 64) : (edgeAt i).1 ≠ (edgeAt i).2.1 := ne_of_lt (edgeAt_lt i)

theorem edgeOfPair_edgeAt : ∀ i : Fin 64, edgeOfPair (edgeAt i).1 (edgeAt i).2.1 = some i := by
  decide

theorem edgeOfPair_spec : ∀ u v : Vertex, ∀ i : Fin 64,
    edgeOfPair u v = some i → (edgeAt i).1 = u ∧ (edgeAt i).2.1 = v := by
  decide

theorem edgeAt_pair_inj {i j : Fin 64}
    (h1 : (edgeAt i).1 = (edgeAt j).1) (h2 : (edgeAt i).2.1 = (edgeAt j).2.1) : i = j := by
  have hi := edgeOfPair_edgeAt i
  rw [h1, h2, edgeOfPair_edgeAt j] at hi
  exact Option.some.inj hi.symm

theorem edgeAt_unordered_inj {i j : Fin 64}
    (h : ((edgeAt i).1 = (edgeAt j).1 ∧ (edgeAt i).2.1 = (edgeAt j).2.1) ∨
         ((edgeAt i).1 = (edgeAt j).2.1 ∧ (edgeAt i).2.1 = (edgeAt j).1)) : i = j := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact edgeAt_pair_inj h1 h2
  · exfalso
    have hi : (edgeAt i).1.val < (edgeAt i).2.1.val := edgeAt_lt i
    have hj : (edgeAt j).1.val < (edgeAt j).2.1.val := edgeAt_lt j
    have h1' : (edgeAt i).1.val = (edgeAt j).2.1.val := congrArg Fin.val h1
    have h2' : (edgeAt i).2.1.val = (edgeAt j).1.val := congrArg Fin.val h2
    omega

theorem edgeOfUnordered_some_iff (u v : Vertex) (i : Fin 64) :
    edgeOfUnordered u v = some i ↔
      ((edgeAt i).1 = u ∧ (edgeAt i).2.1 = v) ∨ ((edgeAt i).1 = v ∧ (edgeAt i).2.1 = u) := by
  unfold edgeOfUnordered
  cases h1 : edgeOfPair u v with
  | some j =>
    obtain ⟨hj1, hj2⟩ := edgeOfPair_spec u v j h1
    constructor
    · intro h
      cases Option.some.inj h
      exact Or.inl ⟨hj1, hj2⟩
    · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact congrArg some (edgeAt_pair_inj (hj1.trans h1'.symm) (hj2.trans h2'.symm))
      · exfalso
        have hltj : (edgeAt j).1.val < (edgeAt j).2.1.val := edgeAt_lt j
        have hlti : (edgeAt i).1.val < (edgeAt i).2.1.val := edgeAt_lt i
        have e1 : (edgeAt j).1.val = (edgeAt i).2.1.val := congrArg Fin.val (hj1.trans h2'.symm)
        have e2 : (edgeAt j).2.1.val = (edgeAt i).1.val := congrArg Fin.val (hj2.trans h1'.symm)
        omega
  | none =>
    cases h2 : edgeOfPair v u with
    | some j =>
      obtain ⟨hj1, hj2⟩ := edgeOfPair_spec v u j h2
      constructor
      · intro h
        cases Option.some.inj h
        exact Or.inr ⟨hj1, hj2⟩
      · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
        · exfalso
          have hltj : (edgeAt j).1.val < (edgeAt j).2.1.val := edgeAt_lt j
          have hlti : (edgeAt i).1.val < (edgeAt i).2.1.val := edgeAt_lt i
          have e1 : (edgeAt j).1.val = (edgeAt i).2.1.val := congrArg Fin.val (hj1.trans h2'.symm)
          have e2 : (edgeAt j).2.1.val = (edgeAt i).1.val := congrArg Fin.val (hj2.trans h1'.symm)
          omega
        · exact congrArg some (edgeAt_pair_inj (hj1.trans h1'.symm) (hj2.trans h2'.symm))
    | none =>
      constructor
      · intro h; cases h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rw [edgeOfPair_edgeAt] at h1; cases h1
        · rw [edgeOfPair_edgeAt] at h2; cases h2

theorem isAdj_iff (u v : Vertex) :
    isAdj u v = true ↔ ∃ i : Fin 64,
      ((edgeAt i).1 = u ∧ (edgeAt i).2.1 = v) ∨ ((edgeAt i).1 = v ∧ (edgeAt i).2.1 = u) := by
  unfold isAdj
  cases h : edgeOfUnordered u v with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro i hi
    have := (edgeOfUnordered_some_iff u v i).mpr hi
    rw [h] at this; cases this
  | some i =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨i, (edgeOfUnordered_some_iff u v i).mp h⟩

theorem edgeAt_label_spec : ∀ i : Fin 64,
    (edgeAt i).2.2 = 0 ∨
      ((edgeAt i).2.2 = (i.val : ℤ) + 1 ∧ (⟨i.val, by omega⟩ : Fin 65) ∈ active) := by
  decide

/-! Exact computable lists of all triangles, squares, and diamonds -/

def allTris : List (Vertex × Vertex × Vertex) :=
  (List.finRange 20).flatMap fun a =>
    (List.finRange 20).flatMap fun b =>
      if a < b && isAdj a b then
        (List.finRange 20).filterMap fun c =>
          if b < c && isAdj a c && isAdj b c then some (a, b, c) else none
      else []

theorem allTris_len : allTris.length = 48 := by decide
theorem allTris_nodup : allTris.Nodup := by decide

theorem mem_allTris_iff (a b c : Vertex) :
    (a, b, c) ∈ allTris ↔ a < b ∧ b < c ∧ isAdj a b = true ∧ isAdj a c = true ∧ isAdj b c = true := by
  unfold allTris
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a', b', h⟩
    split_ifs at h with hab
    · simp only [List.mem_filterMap, List.mem_finRange, true_and] at h
      rcases h with ⟨c', hc⟩
      split_ifs at hc with hbc
      · simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hab hbc
        exact ⟨hab.1, hbc.1.1, hab.2, hbc.1.2, hbc.2⟩
    · simp at h
  · rintro ⟨hab, hbc, h1, h2, h3⟩
    refine ⟨a, b, ?_⟩
    have hcond1 : (decide (a < b) && isAdj a b) = true := by simp [hab, h1]
    rw [ite_eq_left hcond1]
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    refine ⟨c, ?_⟩
    have hcond2 : (decide (b < c) && isAdj a c && isAdj b c) = true := by simp [hbc, h2, h3]
    rw [ite_eq_left hcond2]

theorem no_K4 :
    ∀ a b c d : Vertex, a < b → b < c → c < d →
      ¬(isAdj a b = true ∧ isAdj a c = true ∧ isAdj a d = true ∧
        isAdj b c = true ∧ isAdj b d = true ∧ isAdj c d = true) := by
  have hcheck :
      allTris.all (fun ⟨a, b, c⟩ =>
        (List.finRange 20).all fun d =>
          !(isAdj a d && isAdj b d && isAdj c d)) = true := by decide
  intro a b c d hab hbc _ ⟨h1, h2, h3, h4, h5, h6⟩
  have ht : (a, b, c) ∈ allTris := (mem_allTris_iff a b c).mpr ⟨hab, hbc, h1, h2, h4⟩
  have h1' := List.all_eq_true.mp hcheck (a, b, c) ht
  have h2' := List.all_eq_true.mp h1' d (List.mem_finRange d)
  simp [h3, h5, h6] at h2'

def allSqs : List (Vertex × Vertex × Vertex × Vertex) :=
  (List.finRange 20).flatMap fun a =>
    (List.finRange 20).flatMap fun b =>
      if a < b && isAdj a b then
        (List.finRange 20).flatMap fun d =>
          if b < d && isAdj a d then
            (List.finRange 20).filterMap fun c =>
              if a < c && c != b && c != d && isAdj b c && isAdj c d then
                some (a, b, c, d)
              else none
          else []
      else []

theorem allSqs_len : allSqs.length = 192 := by decide
theorem allSqs_nodup : allSqs.Nodup := by decide

theorem mem_allSqs_iff (a b c d : Vertex) :
    (a, b, c, d) ∈ allSqs ↔
      a < b ∧ b < d ∧ a < c ∧ c ≠ b ∧ c ≠ d ∧
      isAdj a b = true ∧ isAdj b c = true ∧ isAdj c d = true ∧ isAdj a d = true := by
  unfold allSqs
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a', b', h1⟩
    split_ifs at h1 with hab
    · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h1
      rcases h1 with ⟨d', h2⟩
      split_ifs at h2 with hbd
      · simp only [List.mem_filterMap, List.mem_finRange, true_and] at h2
        rcases h2 with ⟨c', h3⟩
        split_ifs at h3 with hcd
        · simp only [Option.some.injEq, Prod.mk.injEq] at h3
          rcases h3 with ⟨rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hab hbd hcd
          exact ⟨hab.1, hbd.1, hcd.1.1.1.1, hcd.1.1.1.2, hcd.1.1.2, hab.2, hcd.1.2, hcd.2, hbd.2⟩
      · simp at h2
    · simp at h1
  · rintro ⟨hab, hbd, hac, hcb, hcd, e1, e2, e3, e4⟩
    refine ⟨a, b, ?_⟩
    have hc1 : (decide (a < b) && isAdj a b) = true := by simp [hab, e1]
    rw [ite_eq_left hc1]
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨d, ?_⟩
    have hc2 : (decide (b < d) && isAdj a d) = true := by simp [hbd, e4]
    rw [ite_eq_left hc2]
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    refine ⟨c, ?_⟩
    have hc3 : (decide (a < c) && (c != b) && (c != d) && isAdj b c && isAdj c d) = true := by
      simp [hac, hcb, hcd, e2, e3]
    rw [ite_eq_left hc3]

/-! Diamonds: pairs of triangles in `allTris` sharing an edge, with canonical root `x = min shared` -/

def listPairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ listPairs l

def triVerts (t : Vertex × Vertex × Vertex) : List Vertex := [t.1, t.2.1, t.2.2]

abbrev DiaData := (Vertex × Vertex × Vertex) × (Vertex × Vertex × Vertex)

def mkDia (t1 t2 : Vertex × Vertex × Vertex) : Option DiaData :=
  let vs1 := triVerts t1
  let vs2 := triVerts t2
  let sh := vs1.filter (fun v => vs2.contains v)
  match sh with
  | [x, _] =>
    let r1 := vs1.filter (· != x)
    let r2 := vs2.filter (· != x)
    match r1, r2 with
    | [u1, u2], [v1, v2] => some ((x, u1, u2), (x, v1, v2))
    | _, _ => none
  | _ => none

def allDias : List DiaData :=
  (listPairs allTris).filterMap (fun ⟨t1, t2⟩ => mkDia t1 t2)

theorem allDias_len : allDias.length = 96 := by decide
theorem allDias_nodup : allDias.Nodup := by decide

/-! Edge lists for triangles, squares, and diamonds -/

def sortEdges (l : List (Fin 64)) : List (Fin 64) :=
  l.insertionSort (· ≤ ·)

def triEdgeList (t : Vertex × Vertex × Vertex) : List (Fin 64) :=
  ([edgeOfUnordered t.1 t.2.1, edgeOfUnordered t.2.1 t.2.2, edgeOfUnordered t.2.2 t.1]).filterMap id

def sqEdgeList (s : Vertex × Vertex × Vertex × Vertex) : List (Fin 64) :=
  ([edgeOfUnordered s.1 s.2.1, edgeOfUnordered s.2.1 s.2.2.1,
    edgeOfUnordered s.2.2.1 s.2.2.2, edgeOfUnordered s.2.2.2 s.1]).filterMap id

def diaEdgeList (d : DiaData) : List (Fin 64) :=
  (triEdgeList d.1 ++ triEdgeList d.2).eraseDups

theorem allTris_edgeList_nodup : (allTris.map (fun t => sortEdges (triEdgeList t))).Nodup := by
  decide

theorem allSqs_edgeList_nodup : (allSqs.map (fun s => sortEdges (sqEdgeList s))).Nodup := by
  decide

theorem allDias_edgeList_nodup : (allDias.map (fun d => sortEdges (diaEdgeList d))).Nodup := by
  decide

def diaValidBool (d : DiaData) : Bool :=
  let (x, u1, u2) := d.1
  let (x', v1, v2) := d.2
  x == x' &&
  x != u1 && x != u2 && u1 != u2 &&
  x != v1 && x != v2 && v1 != v2 &&
  isAdj x u1 && isAdj u1 u2 && isAdj u2 x &&
  isAdj x v1 && isAdj v1 v2 && isAdj v2 x &&
  (((u1 == v1) && (u2 != v2)) || ((u1 == v2) && (u2 != v1)) ||
   ((u2 == v1) && (u1 != v2)) || ((u2 == v2) && (u1 != v1))) &&
  (diaEdgeList d).length == 5

theorem allDias_valid : allDias.all diaValidBool = true := by decide

/-- Every 5-edge subgraph on 4 vertices (a triangle plus a 4th vertex adjacent to 2 of its vertices)
appears in `allDias` with the exact same 5-edge set. -/
theorem allDias_complete_bool :
    allTris.all (fun ⟨a, b, c⟩ =>
      (List.finRange 20).all fun d =>
        if d != a && d != b && d != c then
          let pairs := [(a, b), (b, c), (c, a), (a, d), (b, d), (c, d)]
          let es := (pairs.filterMap fun (u, v) => edgeOfUnordered u v)
          if es.length == 5 then
            allDias.any (fun D => sortEdges (diaEdgeList D) == sortEdges es)
          else true
        else true) = true := by
  decide

/-! Word extraction and kernel equality with `expansion.lean` and `parity.lean` -/

def cycle3Word (t : Vertex × Vertex × Vertex) : List ℤ :=
  ([dirLabel t.2.2 t.1, dirLabel t.2.1 t.2.2, dirLabel t.1 t.2.1]).filter (· != 0)

def cycle4Word (s : Vertex × Vertex × Vertex × Vertex) : List ℤ :=
  ([dirLabel s.2.2.2 s.1, dirLabel s.2.2.1 s.2.2.2,
    dirLabel s.2.1 s.2.2.1, dirLabel s.1 s.2.1]).filter (· != 0)

def edgeFin65 (u v : Vertex) : Fin 65 :=
  match edgeOfPair u v with
  | some i => if (edgeAt i).2.2 == 0 then 64 else ⟨i.val, by omega⟩
  | none => 64

def triToParTri (t : Vertex × Vertex × Vertex) : Tri :=
  (edgeFin65 t.1 t.2.1, edgeFin65 t.2.1 t.2.2, edgeFin65 t.1 t.2.2)

theorem allTris_eq_parity_triangles : allTris.map triToParTri = triangles := by decide

theorem parity_triangles_nodup : triangles.Nodup := by decide

def sqIsTwisted (s : Vertex × Vertex × Vertex × Vertex) : Bool :=
  (path (cycle4Word s)).bit

def sort3 (x y z : Vertex) : Vertex × Vertex × Vertex :=
  let (a, b) := if x ≤ y then (x, y) else (y, x)
  let (b', c) := if b ≤ z then (b, z) else (z, b)
  let (a', b'') := if a ≤ b' then (a, b') else (b', a)
  (a', b'', c)

def sqKey (s : Vertex × Vertex × Vertex × Vertex) : ℕ :=
  let (v1, v2, v3) := sort3 s.2.1 s.2.2.1 s.2.2.2
  (((((s.1.val * 20 + v1.val) * 20 + v2.val) * 20 + v3.val) * 20 +
    s.2.1.val) * 20 + s.2.2.1.val) * 20 + s.2.2.2.val

def sqLe (s1 s2 : Vertex × Vertex × Vertex × Vertex) : Bool :=
  decide (sqKey s1 ≤ sqKey s2)

def insertSq (s : Vertex × Vertex × Vertex × Vertex) :
    List (Vertex × Vertex × Vertex × Vertex) → List (Vertex × Vertex × Vertex × Vertex)
  | [] => [s]
  | x :: xs => if sqLe s x then s :: x :: xs else x :: insertSq s xs

def sortSqs : List (Vertex × Vertex × Vertex × Vertex) → List (Vertex × Vertex × Vertex × Vertex)
  | [] => []
  | x :: xs => insertSq x (sortSqs xs)

lemma perm_insertSq (s : Vertex × Vertex × Vertex × Vertex) (l) :
    (insertSq s l).Perm (s :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold insertSq
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap s x xs)

lemma perm_sortSqs (l) : (sortSqs l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (perm_insertSq x (sortSqs xs)).trans (List.Perm.cons x ih)

def evenSqs : List (Vertex × Vertex × Vertex × Vertex) :=
  (sortSqs allSqs).filter (fun s => !sqIsTwisted s)

def oddSqs : List (Vertex × Vertex × Vertex × Vertex) :=
  (sortSqs allSqs).filter sqIsTwisted

def wordEq : Word → Word → Bool
  | .one, .one => true
  | .edge i _, .edge j _ => i == j
  | .rev u, .rev v => wordEq u v
  | .mul u1 u2, .mul v1 v2 => wordEq u1 v1 && wordEq u2 v2
  | _, _ => false

lemma wordEq_eq : ∀ u v : Word, wordEq u v = true → u = v
  | .one, .one, _ => rfl
  | .edge i _, .edge j _, h => by
    simp only [wordEq, beq_iff_eq] at h
    subst h
    rfl
  | .rev u, .rev v, h => congrArg Word.rev (wordEq_eq u v h)
  | .mul u1 u2, .mul v1 v2, h => by
    simp only [wordEq, Bool.and_eq_true] at h
    exact congrArg₂ Word.mul (wordEq_eq u1 v1 h.1) (wordEq_eq u2 v2 h.2)
  | .one, .edge _ _, h => by cases h
  | .one, .rev _, h => by cases h
  | .one, .mul _ _, h => by cases h
  | .edge _ _, .one, h => by cases h
  | .edge _ _, .rev _, h => by cases h
  | .edge _ _, .mul _ _, h => by cases h
  | .rev _, .one, h => by cases h
  | .rev _, .edge _ _, h => by cases h
  | .rev _, .mul _ _, h => by cases h
  | .mul _ _, .one, h => by cases h
  | .mul _ _, .edge _ _, h => by cases h
  | .mul _ _, .rev _, h => by cases h

def blockEq : Block → Block → Bool
  | [], [] => true
  | u :: us, v :: vs => wordEq u v && blockEq us vs
  | _, _ => false

lemma blockEq_eq : ∀ b1 b2 : Block, blockEq b1 b2 = true → b1 = b2
  | [], [], _ => rfl
  | u :: us, v :: vs, h => by
    simp only [blockEq, Bool.and_eq_true] at h
    exact congrArg₂ List.cons (wordEq_eq u v h.1) (blockEq_eq us vs h.2)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def blocksEq : List Block → List Block → Bool
  | [], [] => true
  | a :: as, b :: bs => blockEq a b && blocksEq as bs
  | _, _ => false

lemma blocksEq_eq : ∀ l1 l2 : List Block, blocksEq l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [blocksEq, Bool.and_eq_true] at h
    exact congrArg₂ List.cons (blockEq_eq a b h.1) (blocksEq_eq as bs h.2)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def blocksListEq : List (List Block) → List (List Block) → Bool
  | [], [] => true
  | a :: as, b :: bs => blocksEq a b && blocksListEq as bs
  | _, _ => false

lemma blocksListEq_eq : ∀ l1 l2 : List (List Block), blocksListEq l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [blocksListEq, Bool.and_eq_true] at h
    exact congrArg₂ List.cons (blocksEq_eq a b h.1) (blocksListEq_eq as bs h.2)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem oddSqs_blocks_eq :
    oddSqs.map (fun s => [path (cycle4Word s)]) = cube.squares :=
  blocksEq_eq _ _ (by decide)

theorem trianglePlusEdge_blocks_eq :
    trianglePlusEdge.map Term.blocks =
      allTris.map (fun t => [path (cycle3Word t)] :: List.replicate 16 []) :=
  blocksListEq_eq _ _ (by decide)

theorem untwistedSquares_blocks_eq :
    untwistedSquares.map Term.blocks =
      evenSqs.map (fun s => [path (cycle4Word s)] :: List.replicate 16 []) :=
  blocksListEq_eq _ _ (by decide)

theorem diamonds_blocks_eq :
    diamonds.map Term.blocks =
      allDias.map (fun d => [path (cycle3Word d.1), path (cycle3Word d.2)] :: List.replicate 16 []) :=
  blocksListEq_eq _ _ (by decide)

theorem trianglePlusEdge_sign : ∀ t ∈ trianglePlusEdge, t.sign = 1 := by
  intro t ht
  simp only [trianglePlusEdge, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem untwistedSquares_sign : ∀ t ∈ untwistedSquares, t.sign = 1 := by
  intro t ht
  simp only [untwistedSquares, List.mem_cons, List.not_mem_nil, or_false] at ht
  repeat' (rcases ht with rfl | ht; · rfl)

theorem diamonds_sign : ∀ t ∈ diamonds, t.sign = -1 := by
  intro t ht
  simp only [diamonds, List.mem_cons, List.not_mem_nil, or_false] at ht
  repeat' (rcases ht with rfl | ht; · rfl)

end
end DP.Cube
