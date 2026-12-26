module

public import Conway99.DeletionBounds
public import Conway99.Diagonal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Independent

open Finset Rigidity

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {x y z a b c : V}

open Diagonal (across mem_across common mem_common)

variable [Fintype V] (h : G.IsSRGWith 99 14 1 2)

include h

lemma sparse_links ⦃u v : V⦄ (e : G.Adj u v) : (G.commonNeighbors u v).Subsingleton :=
  fun _ a _ b => Diagonal.unique h e a.1 a.2 b.1 b.2

omit h [Fintype V] [DecidableEq V] in
lemma uniform_sum {f : V → ℤ} {n : ℤ} (e : ∀ u ∈ S, f u = n) (x : V) :
    (∑ u ∈ S, edge G x u * f u) = hit G S x * n := by
  rw [hit, sum_mul]
  exact sum_congr rfl fun u hu => by rw [e u hu]

omit h [Fintype V] [DecidableEq V] in
lemma min_sum {f : V → ℤ} {n : ℤ} (e : ∀ u ∈ S, n ≤ f u) (x : V) :
    hit G S x * n ≤ ∑ u ∈ S, edge G x u * f u := by
  rw [hit, sum_mul]
  refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (e u hu) ?_
  unfold edge
  split <;> norm_num

omit [DecidableEq V] in
lemma at_most (S : Finset V) (x : V) : hit G S x ≤ 14 :=
  (hit_mono (subset_univ S) x).trans (degree h x).le

lemma fan_full (x : V) : fan G univ x = 14 := by
  have E : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  unfold fan mass
  rw [E, sum_congr (g := fun _ => (1 : ℤ)) rfl (fun y hy => ?_), sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, h.regular]
  · norm_num
  have xy : G.Adj x y := by simpa using hy
  rw [hit_nbr h, ite_eq_right xy.ne']
  simp [edge, xy.symm]

omit h in
lemma hit_remnant (e : y ∈ across G x) (S : Finset V) :
    hit G (remnant G S x) y + ((S ∩ common G x y).card : ℤ) = hit G S y := by
  have a : ((remnant G S x).filter (G.Adj y)) ∪ (S ∩ common G x y) = S.filter (G.Adj y) := by
    ext z
    by_cases hz : z = x
    · simp [hz, (mem_across.mp (Diagonal.reverse e)).2]
    by_cases g : G.Adj x z <;> simp [hz,g]
  have b : Disjoint ((remnant G S x).filter (G.Adj y)) (S ∩ common G x y) := by
    exact disjoint_left.mpr fun _ u v =>
      (mem_remnant.mp (mem_filter.mp u).1).2.2 (mem_common.mp (mem_inter.mp v).2).1
  rw [← card_adj, ← card_adj, ← Nat.cast_add, ← card_union_of_disjoint b, a]

lemma degree_across (e : y ∈ across G x) : hit G (across G x) y = 12 := by
  have E := hit_remnant e univ
  rw [show remnant G univ x = across G x by ext; simp [ne_comm],
    univ_inter, Diagonal.two h e, show hit G univ y = 14 from degree h y] at E
  omega

lemma sum_fan_across (x : V) : triples G (across G x) = 840 := by
  have E := triples_remnant (sparse_links h) (mem_univ x)
  rw [show remnant G univ x = across G x by ext; simp [ne_comm],
    uniform_sum (f := fan G univ) (fun u _ => fan_full h u) x, fan_full h,
    show hit G univ x = 14 from degree h x] at E
  simp only [triples, fan_full h, sum_const, card_univ, h.card, nsmul_eq_mul] at E ⊢
  norm_num at E
  exact E

lemma fan_across (e : y ∈ across G x) : fan G (across G x) y = 10 := by
  have ge u (hu : u ∈ across G x) : 10 ≤ fan G (across G x) u := by
    have H := fan_loss (sparse_links h) (subset_univ (across G x)) u
    rw [fan_full h, degree_across h hu, show hit G univ u = 14 from degree h u] at H
    omega
  by_contra ne
  have t := sum_lt_sum ge ⟨y,e,lt_of_le_of_ne (ge y e) (Ne.symm ne)⟩
  rw [sum_const, Diagonal.count_across h, nsmul_eq_mul, ← triples, sum_fan_across h] at t
  norm_num at t

lemma pair_size (e : y ∈ across G x) :
    (remnant G (across G x) y).card = 71 := by
  have E := card_remnant (G := G) e
  rw [degree_across h e, Diagonal.count_across h] at E
  omega

lemma pair_mass (e : y ∈ across G x) :
    mass G (remnant G (across G x) y) (remnant G (across G x) y) = 730 := by
  have M : mass G (across G x) (across G x) = 1008 := by
    unfold mass
    rw [sum_congr rfl fun _ hy => degree_across h hy, sum_const, Diagonal.count_across h]
    norm_num
  rw [mass_remnant, M, uniform_sum (fun _ hw => degree_across h hw) y, fan_across h e,
      degree_across h e]
  norm_num

lemma pair_triples (e : y ∈ across G x) : triples G (remnant G (across G x) y) = 510 := by
  rw [triples_remnant (sparse_links h) e, sum_fan_across h,
    uniform_sum (fun _ hw => fan_across h hw) y, fan_across h e, degree_across h e]
  norm_num

lemma shared_across (e : y ∈ across G x) (f : z ∈ across G x) (g : z ∈ across G y) :
    ((across G x ∩ common G y z).card : ℤ) ≥ 1 := by
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (Diagonal.two h g)
  have ac : a ∈ common G y z := by simp [eq]
  have bc : b ∈ common G y z := by simp [eq]
  have ay := (mem_common.mp ac).1.symm
  have by' := (mem_common.mp bc).1.symm
  have hz : y ≠ z := (mem_across.mp g).1
  have ha : x ≠ a := by rintro rfl; exact (mem_across.mp e).2 ay
  have hb : x ≠ b := by rintro rfl; exact (mem_across.mp e).2 by'
  suffices 0 < (across G x ∩ common G y z).card by omega
  by_cases xa : G.Adj x a
  swap
  · exact card_pos.mpr ⟨a,mem_inter.mpr ⟨mem_across.mpr ⟨ha,xa⟩,ac⟩⟩
  by_cases xb : G.Adj x b
  swap
  · exact card_pos.mpr ⟨b,mem_inter.mpr ⟨mem_across.mpr ⟨hb,xb⟩,bc⟩⟩
  have ax : x ∈ common G a b := mem_common.mpr ⟨xa.symm,xb.symm⟩
  have ay' : y ∈ common G a b := mem_common.mpr ⟨ay,by'⟩
  have az : z ∈ common G a b :=
    mem_common.mpr ⟨(mem_common.mp ac).2.symm,(mem_common.mp bc).2.symm⟩
  have u : ({x,y,z} : Finset V) ⊆ common G a b := by
    simp [insert_subset_iff, ax, ay', az]
  have p := card_le_card u
  rw [card_insert_of_notMem (by simp [(mem_across.mp e).1,(mem_across.mp f).1]),
    card_pair hz, Diagonal.two h (mem_across.mpr ⟨ab,Diagonal.independent h g ac bc⟩)] at p
  omega

lemma pair_degree (e : y ∈ across G x) (f : z ∈ remnant G (across G x) y) :
    10 ≤ hit G (remnant G (across G x) y) z ∧ hit G (remnant G (across G x) y) z ≤ 11 := by
  obtain ⟨xz,zy,yz⟩ := mem_remnant.mp f
  have g : z ∈ across G y := mem_across.mpr ⟨zy.symm,yz⟩
  have t := hit_remnant g (across G x)
  rw [degree_across h xz] at t
  have u := card_le_card (show across G x ∩ common G y z ⊆ common G y z from inter_subset_right)
  rw [Diagonal.two h g] at u
  have l := shared_across h e xz g
  omega

lemma pair_fan (e : y ∈ across G x) (f : z ∈ remnant G (across G x) y) :
    6 ≤ fan G (remnant G (across G x) y) z ∧ fan G (remnant G (across G x) y) z ≤ 10 := by
  have xz := (mem_remnant.mp f).1
  have a := fan_loss (sparse_links h) (S := remnant G (across G x) y) remnant_subset z
  have b := fan_mono (G := G) (S := remnant G (across G x) y) remnant_subset z
  rw [fan_across h xz, degree_across h xz] at a
  rw [fan_across h xz] at b
  have := pair_degree h e f
  omega

lemma triple_cost (e : y ∈ across G x) (f : z ∈ remnant G (across G x) y) :
    let U := remnant G (remnant G (across G x) y) z
    (U.card = 60 ∧ 6 * mass G U U + triples G U ≤ 3600) ∨
    (U.card = 59 ∧ 6 * mass G U U + triples G U ≤ 3462) := by
  let W := remnant G (across G x) y
  have a := min_sum (G := G) (f := hit G W) (S := W) (fun _ hw => (pair_degree h e hw).1) z
  have b := min_sum (G := G) (f := fan G W) (S := W) (fun _ hw => (pair_fan h e hw).1) z
  have c := pair_degree h e f
  have d := pair_fan h e f
  have k := card_remnant (G := G) f
  rw [pair_size h e] at k
  dsimp only [W] at a b
  dsimp only
  rw [mass_remnant, triples_remnant (sparse_links h) f, pair_mass h e, pair_triples h e]
  omega

lemma twelve_remaining (e : y ∈ across G x) (f : z ∈ remnant G (across G x) y) :
    ∃ T ⊆ remnant G (remnant G (across G x) y) z, G.IsNIndepSet 12 T := by
  let U := remnant G (remnant G (across G x) y) z
  have E : (U.card = 60 ∧ 6 * mass G U U + triples G U ≤ 3600) ∨
    (U.card = 59 ∧ 6 * mass G U U + triples G U ≤ 3462) := triple_cost h e f
  by_contra no
  have P : G.IndepSetFreeOn U 12 := fun T sub i => no ⟨T,sub,i⟩
  have C := Table.bound11 U (by omega) (sparse_links h) (at_most h U) P
  have L : Table.row11.line = 2 := by decide +kernel
  have F : Table.row11.face = 1 := by decide +kernel
  simp only [Table.total, Table.charge, L, F] at C
  have K : 600 < Table.row11.floor 60 ∧ 577 < Table.row11.floor 59 := by decide +kernel
  rcases E with ⟨s,t⟩ | ⟨s,t⟩ <;> rw [s] at C <;> omega
end Conway99.Independent
