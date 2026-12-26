module

public import Conway99.RowMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Rigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

lemma row_profile (h : G.IsSRGWith 99 14 1 2) {S : Finset V} (H : SimpleGraph V) [DecidableRel H.Adj] (v : V)
    (no : ∀ x ∈ S, G.Adj v x → ¬ H.Adj v x) (x : V) (hx : x ∈ S) :
    hit G (removed G H v) x + mark (removed G H v) x +
      hit G (G.neighborFinset v ∩ H.neighborFinset v) x = (if x = v then 12 else 0) + 2 := by
  have e : mark (removed G H v) x = edge G x v := by
    rw [symm]
    by_cases q : G.Adj v x
    · simp [mark, removed, edge, q, no x hx q]
    · simp [mark, removed, edge, q]
  rw [e]
  have K : hit G (removed G H v) x + hit G (G.neighborFinset v ∩ H.neighborFinset v) x =
      hit G (G.neighborFinset v) x := by
    unfold hit
    rw [← sum_union (removed_disjoint G H v), removed_split]
  linarith [hit_nbr h v x]

lemma low_count (h : G.IsSRGWith 99 14 1 2) (k : H.IsSRGWith 99 14 1 2)
    {S : Finset V} (a : agrees G H S) (hs : S.card ≤ 25)
    (floor : ∀ x ∈ S, 5 ≤ (removed G H x).card) (hn : S.Nonempty) : False := by
  obtain ⟨p, hp⟩ := hn
  have eleven : 11 ≤ S.card := by
    have d : Disjoint (removed G H p) (removed H G p) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
    have r := removed_sub (G := H) (H := G) (S := S) (fun x hx y => (a x hx y).symm) p
    have e := card_le_card (show insert p ((removed G H p ∪ removed H G p)) ⊆ S from
      insert_subset hp (union_subset (removed_sub a p) r))
    rw [card_insert_of_notMem (by simp [removed]), card_union_of_disjoint d, removed_card h k] at e
    have := floor p hp
    omega
  have low (x : V) (hx : x ∈ S) : 5 ≤ hit G S x := by
    have := floor x hx
    have := row_size a x
    omega
  obtain ⟨v, hv, hl⟩ := degree_floor h (by omega : S.card ≤ 25) eleven
  have ht : (removed G H v).card = 5 := by
    have := floor v hv
    have := row_size a v
    omega
  have full := full_row a v (by rw [ht]; have := low v hv; omega)
  have no (x : V) (hx : x ∈ S) (e : G.Adj v x) : ¬ H.Adj v x := by
    have m : x ∈ S.filter (G.Adj v) := mem_filter.mpr ⟨hx, e⟩
    rw [full] at m
    exact fun f => (mem_sdiff.mp m).2 ((H.mem_neighborFinset v x).mpr f)
  have b : agrees H G S := fun x hx y => (a x hx y).symm
  have hd : Disjoint (removed G H v) (removed H G v) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have cv (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
      (e : (removed A B v).card = 5) : hit A (removed A B v) v = 5 := by
    have q : (removed A B v).filter (A.Adj v) = removed A B v :=
      filter_true_of_mem fun y hy => (A.mem_neighborFinset v y).mp (mem_sdiff.mp hy).1
    simp only [hit, edge, ← sum_filter, q]
    norm_num [e]
  have hv' : hit G (removed H G v) v = 0 := by
    exact sum_eq_zero fun y hy => ite_eq_right
      (fun e => (mem_sdiff.mp hy).2 ((G.mem_neighborFinset v y).mpr e))
  have o := fun x hx => outside h k (a x hx) v
  have m : 25 ≤ mass G S (removed G H v) := by
    rw [mass_symm, mass]
    have K := sum_le_sum (s := removed G H v) (fun x hx => low x (removed_sub a v hx))
    simpa [ht] using K
  have p := row_profile h (S := S) H v no
  have q := row_profile k (S := S) G v (fun x hx f e => no x hx e f)
  have same (x : V) : hit G (G.neighborFinset v ∩ H.neighborFinset v) x =
      hit H (H.neighborFinset v ∩ G.neighborFinset v) x := by
    rw [inter_comm]
    refine sum_congr rfl fun y hy => ?_
    have yy := mem_inter.mp hy
    have out : y ∉ S := fun hy' => no y hy' ((G.mem_neighborFinset v y).mp yy.2)
      ((H.mem_neighborFinset v y).mp yy.1)
    rw [symm (G := G), symm (G := H)]
    simp only [edge, a y out x]
  have cn := (removed_card h k v).trans ht
  apply row_obstruction h k ht cn hd (removed_sub a v) (removed_sub b v) hv
    (by simp [removed]) (by simp [removed]) (cv G H ht) (cv H G cn) _ _ hv' o
    (fun x hx => (o x hx).trans (hit_ext (a x hx) _)) m hs
  · intro x hx
    have p' := p x hx
    rw [same] at p'
    linarith [q x hx]
  · intro x hx e
    have p' := p x hx
    rw [ite_eq_right e] at p'
    linarith [hit_nonneg (G := G) (G.neighborFinset v ∩ H.neighborFinset v) x]

theorem unique_completion (h : G.IsSRGWith 99 14 1 2) (k : H.IsSRGWith 99 14 1 2)
    (S : Finset V) (hs : S.card ≤ 25) (ha : ∀ x ∉ S, ∀ y, G.Adj x y ↔ H.Adj x y) :
    G = H := by
  classical
  let T := S.filter fun x => ¬ ∀ y, G.Adj x y ↔ H.Adj x y
  have a : agrees G H T := by
    intro x hx y
    by_cases e : x ∈ S
    · by_contra hb
      exact hx (mem_filter.mpr ⟨e, fun hxy => hb (hxy y)⟩)
    exact ha x e y
  have ht := le_trans (card_le_card (show T ⊆ S from filter_subset _ _)) hs
  have floor (x : V) (hx : x ∈ T) : 5 ≤ (removed G H x).card :=
    (row_change h k a (by omega) x hx).resolve_left (mem_filter.mp hx).2
  ext x y
  exact a x (fun hx => low_count h k a ht floor ⟨x, hx⟩) y

omit [DecidableEq V] in
lemma relabel (h : G.IsSRGWith 99 14 1 2) (f : Equiv.Perm V) :
    (G.comap f).IsSRGWith 99 14 1 2 := by
  have K (x y : V) : Fintype.card ((G.comap f).commonNeighbors x y) =
      Fintype.card (G.commonNeighbors (f x) (f y)) := by
    exact Fintype.card_congr (f.subtypeEquiv (fun _ => Iff.rfl))
  refine ⟨h.card, ?_, ?_, ?_⟩
  · intro x
    rw [← h.regular (f x), ← SimpleGraph.card_neighborSet_eq_degree,
      ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (f.subtypeEquiv (fun _ => Iff.rfl))
  · intro x y he
    rw [K]
    exact h.of_adj _ _ he
  · intro x y hne he
    rw [K]
    exact h.of_not_adj (f.injective.ne hne) he

theorem sharp_completion (h : G.IsSRGWith 99 14 1 2) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (S : Finset V),
      H.IsSRGWith 99 14 1 2 ∧ G ≠ H ∧ S.card = 26 ∧
        ∀ x ∉ S, ∀ y, G.Adj x y ↔ H.Adj x y := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [h.card]; decide)
  have size (w : V) : (G.neighborFinset w).card = 14 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, h.regular w]
  obtain ⟨y, hy⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x (G.neighborFinset x)).card < (univ : Finset V).card by
      rw [card_insert_of_notMem (by simp), size, card_univ, h.card]; decide)
  simp only [mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hy
  have e : x ≠ y := Ne.symm hy.2.1
  have n : ¬ G.Adj x y := hy.2.2
  have n' : ¬ G.Adj y x := fun a => n a.symm
  let P := G.neighborFinset x \ G.neighborFinset y
  let N := G.neighborFinset y \ G.neighborFinset x
  have c : (G.neighborFinset x ∩ G.neighborFinset y).card = 2 := by
    have hc := h.of_not_adj e n
    rw [← Set.toFinset_card] at hc
    rw [← hc]
    congr 1
    ext z
    simp [SimpleGraph.mem_commonNeighbors]
  have pc : P.card = 12 := by unfold P; rw [card_sdiff, inter_comm, c, size]
  have nc : N.card = 12 := by unfold N; rw [card_sdiff, c, size]
  let S := insert x (insert y (P ∪ N))
  refine ⟨G.comap (Equiv.swap x y), inferInstance, S, relabel h _, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := card_pos.mp (show 0 < P.card by omega)
    simp only [P, mem_sdiff, SimpleGraph.mem_neighborFinset] at hz
    have zx := hz.1.ne.symm
    have zy : z ≠ y := fun eq => n (eq ▸ hz.1)
    intro eq
    have H' : (G.comap (Equiv.swap x y)).Adj x z := eq ▸ hz.1
    rw [SimpleGraph.comap_adj, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne zx zy] at H'
    exact hz.2 H'
  · have d : Disjoint P N := disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
    unfold S
    rw [card_insert_of_notMem (by simp [P, N, e, n']),
      card_insert_of_notMem (by simp [P, N, n]), card_union_of_disjoint d, pc, nc]
  · intro u hu w
    simp only [S, mem_insert, mem_union, not_or] at hu
    have q : G.Adj u x ↔ G.Adj u y := by
      rw [G.adj_comm (u := u) (v := x), G.adj_comm (u := u) (v := y)]
      have z := hu.2.2
      simp only [P, N, mem_sdiff, SimpleGraph.mem_neighborFinset] at z
      tauto
    rw [SimpleGraph.comap_adj, Equiv.swap_apply_of_ne_of_ne hu.1 hu.2.1]
    by_cases wx : w = x
    · subst w; rwa [Equiv.swap_apply_left]
    by_cases wy : w = y
    · subst w; rw [Equiv.swap_apply_right]; exact q.symm
    rw [Equiv.swap_apply_of_ne_of_ne wx wy]

#print axioms unique_completion
#print axioms sharp_completion

end Conway99.Rigidity
