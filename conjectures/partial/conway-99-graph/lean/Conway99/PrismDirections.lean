module

public import Conway99.PrismFrame

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

lemma frame_closes (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) (q : common G x z = tips G x y) (p : directions G x y = 2)
    (r : 0 < directions G x z) : turn G y x z = 2 := by
  have t := opposite_link h xy xz q p r
  have l := (turn_bounds h (reverse xy) z).2
  by_contra e
  have b : turn G y x z = 1 := by omega
  have fz := corner_far h xy xz q (by omega)
  have f' : z ∈ far G y x := by rwa [far_symm]
  have k : ∃ v ∈ tips G y x, ¬ G.Adj z v := by
    by_contra! a
    have d : tips G y x ⊆ G.neighborFinset z := fun v hv => (G.mem_neighborFinset _ _).mpr (a v hv)
    rw [turn, hit_all d, tips_card h (reverse xy)] at b
    omega
  obtain ⟨v,hv,nv⟩ := k
  have d : directions G y x = 2 := by rwa [direction_symm]
  have k := all_linked h (reverse xy) d hv
  obtain ⟨u,hu,vu⟩ := hit_pos.mp (show 0 < hit G (tips G x y) v by omega)
  have zu := (mem_common.mp (show u ∈ common G x z by rwa [q])).2
  have V : hit G (frame G x y z) v = 3 := by
    rw [frame_symm, frame_tip h (reverse xy) f' d hv]
    simp [edge,nv]
  have U : hit G (frame G x y z) u = 4 := by
    rw [frame_tip h xy fz p hu]
    simp [edge,zu]
  have Z : hit G (frame G x y z) z = 3 := by rw [frame_opposite h xy fz q,b]; rfl
  have e := frame_mass h xy fz p q
  rw [b] at e
  have vS : v ∈ frame G x y z := by simp only [mem_frame,hv,or_true]
  have zS : z ∈ frame G x y z := by simp only [mem_frame,true_or,or_true]
  have uS : u ∈ frame G x y z := by simp only [mem_frame,hu,true_or,or_true]
  norm_num only at e
  have vz := missing_edge h (frame_size h xy fz) e vS zS uS V Z U vu zu
  exact missing_tip h xy q (vz ▸ hv)

lemma closes_triple (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) (q : common G x z = tips G x y) (p : directions G x y = 2)
    (r : 0 < directions G x z) : 1 ≤ coveredTriples G x y := by
  have fz := corner_far h xy xz q (by omega)
  have u := (full_turn h xy xz).mpr q
  have v := frame_closes h xy xz q p r
  have w := (last_turn h xy fz u v).trans p
  have m : ∀ t ∈ far G x y, 0 ≤ closed (turn G x y t) (turn G y x t) (turn G t x y) := by
    intro t _
    unfold closed
    split <;> norm_num
  have k := single_le_sum m fz
  simpa only [u,v,w, closed, and_self, ↓reduceIte, coveredTriples] using k

lemma direction_cost (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) (q : common G x z = tips G x y) :
    directions G x y + directions G x z ≤ 2 + coveredTriples G x y + coveredTriples G x z := by
  have u := direction_bounds h xy
  have v := direction_bounds h xz
  have l := closes_triple h xy xz q
  have m := closes_triple h xz xy (switch_tips h xy xz q).symm
  have n (a b : V) : 0 ≤ coveredTriples G a b := by
    apply sum_nonneg
    intro t _
    unfold closed
    split <;> norm_num
  have H := n x y
  have J := n x z
  by_cases a : directions G x y = 2
  · by_cases b : directions G x z = 2
    · have := l a (by omega)
      have := m b (by omega)
      omega
    by_cases c : 0 < directions G x z
    · have := l a c
      omega
    omega
  by_cases b : directions G x z = 2
  · by_cases c : 0 < directions G x y
    · have := m b c
      omega
    omega
  omega

lemma sum_opposite (h : G.IsSRGWith 99 14 1 2) (x : V)
    (f : V → V) (e : ∀ y ∈ across G x, f y ∈ across G x ∧ common G x (f y) = tips G x y)
    (g : V → ℤ) : (∑ y ∈ across G x, g (f y)) = ∑ y ∈ across G x, g y := by
  have inv (y : V) (hy : y ∈ across G x) : f (f y) = y := by
    obtain ⟨fy,ef⟩ := e y hy
    obtain ⟨ffy,eg⟩ := e _ fy
    exact corner_unique h ffy hy (eg.trans (switch_tips h hy fy ef))
  refine sum_bij (fun y _ => f y) (fun y hy => (e y hy).1) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb k
    exact (inv a ha).symm.trans ((congrArg f k).trans (inv b hb))
  · exact fun b hb => ⟨f b,(e b hb).1,inv b hb⟩

lemma direction_total (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ y ∈ across G x, directions G x y ≤ 84 + ∑ y ∈ across G x, coveredTriples G x y := by
  have E : ∀ y, ∃ z, y ∈ across G x → z ∈ across G x ∧ common G x z = tips G x y := by
    intro y
    by_cases m : y ∈ across G x
    · obtain ⟨z,hz,q⟩ := other_corner h m
      exact ⟨z,fun _ => ⟨hz,q⟩⟩
    exact ⟨x,fun a => (m a).elim⟩
  choose f e using E
  have L := sum_le_sum (s := across G x) fun y hy => direction_cost h hy (e y hy).1 (e y hy).2
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_opposite h x f e,
    sum_opposite h x f e, sum_const, count_across h, nsmul_eq_mul] at L
  omega

theorem prism_capacity (h : G.IsSRGWith 99 14 1 2) : prisms G ≤ 8316 + triples G := by
  have K := sum_le_sum (s := univ) fun x _ => direction_total h x
  rw [sum_add_distrib, sum_const, card_univ, h.card, nsmul_eq_mul] at K
  unfold prisms triples
  unfold coveredTriples at K
  omega

theorem prism_squares (h : G.IsSRGWith 99 14 1 2) : 13 * prisms G + squares G ≤ 133056 := by
  linarith [prism_moment h, prism_capacity h]

end Conway99.Diagonal
