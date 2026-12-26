module

public import Conway99.TripleCounts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Independent

open Finset Rigidity

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {x y z a b c : V}

open Diagonal (across mem_across)

variable [Fintype V]

theorem triple_extension (h : G.IsSRGWith 99 14 1 2)
    (hs : G.IsNIndepSet 3 S) : ∃ T : Finset V, S ⊆ T ∧ G.IsNIndepSet 15 T := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp hs.card_eq
  have i := hs.isIndepSet
  have e : y ∈ across G x := mem_across.mpr ⟨xy, i (by simp) (by simp) xy⟩
  have f : z ∈ remnant G (across G x) y :=
    mem_remnant.mpr ⟨mem_across.mpr ⟨xz, i (by simp) (by simp) xz⟩, yz.symm,
      i (by simp) (by simp) yz⟩
  obtain ⟨U,hu,iu⟩ := twelve_remaining h e f
  obtain ⟨hv,iv⟩ := Table.extend_one f hu iu
  obtain ⟨hw,iw⟩ := Table.extend_one e hv iv
  rw [show across G x = remnant G univ x by ext; simp [ne_comm]] at hw
  obtain ⟨_,it⟩ := Table.extend_one (mem_univ x) hw iw
  exact ⟨_, by simp [insert_subset_iff], it⟩

theorem independent_fifteen (n : 98 ≤ Fintype.card V) (hd : ∀ x, G.degree x ≤ 14)
    (hc : ∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton) :
    ∃ T : Finset V, G.IsNIndepSet 15 T := by
  obtain ⟨S,_,s⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 98)
    (by simpa using n)
  have bd (x : V) : hit G S x ≤ 14 := by
    refine le_trans (hit_mono (subset_univ S) x) ?_
    rw [← card_adj, show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast hd x
  by_contra no
  have P : G.IndepSetFreeOn S 15 := fun T _ ht => no ⟨T,ht⟩
  have B := Table.bound14 S s.le hc bd P
  have C : mass G S S ≤ 1372 := by
    apply le_trans (sum_le_sum (s := S) fun x _ => bd x)
    simp [s]
  have F : triples G S ≤ mass G S S := sum_le_sum fun x _ => fan_le hc _ x
  have cert : Table.row14.line = 4 ∧ Table.row14.face = 1 ∧ 3000 < Table.row14.floor 98 :=
    by decide +kernel
  simp only [Table.total, Table.charge, s, cert.1, cert.2.1] at B
  omega

omit [Fintype V] [DecidableEq V] in
lemma independent_hit (hi : G.IsIndepSet S) (hx : x ∈ S) : hit G S x = 0 := by
  refine sum_eq_zero fun y hy => ?_
  have a : ¬G.Adj x y := fun e => hi hx hy e.ne e
  simp [edge, a]

theorem independent_moment (h : G.IsSRGWith 99 14 1 2) (hi : G.IsIndepSet S) :
    ∑ x, (11 * hit G S x + 44 * mark S x - 2 * S.card)^2 =
      154 * (S.card : ℤ) * (22 - S.card) := by
  have H (x : V) :
      (11 * hit G S x + 44 * mark S x - 2 * S.card)^2 =
        121 * (hit G S x * hit G S x) + (1936 - 176 * (S.card : ℤ)) * mark S x +
          4 * (S.card : ℤ)^2 - (44 * (S.card : ℤ)) * hit G S x := by
    by_cases hx : x ∈ S
    · simp [independent_hit hi hx, mark, hx]; ring
    simp [mark,hx]; ring
  have M : mass G S S = 0 := sum_eq_zero fun _ hx => independent_hit hi hx
  simp only [H, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, h.card,
    nsmul_eq_mul, moment h, M, mark_sum, total h, inter_self]
  ring

theorem indep_bounds (h : G.IsSRGWith 99 14 1 2) :
    15 ≤ G.indepNum ∧ G.indepNum ≤ 22 := by
  constructor
  · obtain ⟨T,ht⟩ := independent_fifteen (by rw [h.card]; decide)
      (fun x => (h.regular x).le) (sparse_links h)
    exact ht.card_eq ▸ ht.isIndepSet.card_le_indepNum
  obtain ⟨T,ht⟩ := G.exists_isNIndepSet_indepNum
  have P := independent_moment h ht.isIndepSet
  have A : 0 ≤ 154 * (T.card : ℤ) * (22 - T.card) := P ▸ sum_nonneg fun _ _ => sq_nonneg _
  rw [← ht.card_eq]
  by_contra! h'
  exact (not_lt.mpr A) (mul_neg_of_pos_of_neg (by omega) (by omega))

end Conway99.Independent
