module

public import Conway99.CornerMoves

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

open Spots

variable {p q : Spot}

def Clean (i j : Node) := i ≠ j ∧ ¬r.arc i j ∧ ¬r.arc j i

noncomputable def tile (i j : Node) (p : Spot) := r.point i j p.1 p.2

lemma tile_mem (i j : Node) (p : Spot) : r.tile i j p ∈ r.cell i j :=
  r.belongs _ _ _ _

lemma tile_inj (ij : i ≠ j) : Function.Injective (r.tile i j) :=
  fun _ _ h => Prod.ext (r.point_inj ij h).1 (r.point_inj ij h).2

lemma tile_step (a : r.Clean i j) (p : Spot) (s : Bool) :
    G.Adj (r.tile i j p) (r.tile i j (step s p)) := by
  obtain ⟨ij,m,n⟩ := a
  rcases p with ⟨u,v⟩
  cases s
  · exact (r.bond_iff i j u v).mp (by by_contra h; exact n (r.of_missing ij.symm h))
  · change G.Adj (r.point i j u v) (r.point i j (!u) v)
    rw [r.point_swap i j u v,r.point_swap i j (!u) v]
    exact (r.bond_iff j i v u).mp (by by_contra h; exact m (r.of_missing ij h))

lemma tile_connect (a : r.Clean i j) (n : q ≠ p) (u : q ≠ opp p) :
    G.Adj (r.tile i j p) (r.tile i j q) := by
  have K : ∀ p q : Spot, q ≠ p → q ≠ opp p → ∃ t, q = step t p := by decide
  obtain ⟨t,rfl⟩ := K p q n u
  exact r.tile_step a p t

lemma step_tip (a : r.Clean i j) (p : Spot) (s : Bool) :
    r.tile i j (step s p) ∈ tips G (r.tile i j p) x := by
  refine mem_tips.mpr ⟨r.tile_step a p s,?_⟩
  cases s
  · exact ⟨_,mem_common.mpr ⟨(r.sides a.1 p.1 p.2).2.1,r.touch _ _⟩,
      (r.sides a.1 p.1 (!p.2)).2.1⟩
  · exact ⟨_,mem_common.mpr ⟨(r.sides a.1 p.1 p.2).2.2,r.touch _ _⟩,
      (r.sides a.1 (!p.1) p.2).2.2⟩

lemma tile_tips (a : r.Clean i j) (p : Spot) :
    tips G (r.tile i j p) x =
      {r.tile i j (step true p),r.tile i j (step false p)} := by
  have n := (r.tile_inj a.1).ne
    ((by decide : ∀ q, step true q ≠ step false q) p)
  exact (eq_of_subset_of_card_le
    (insert_subset (r.step_tip a p true) (singleton_subset_iff.mpr (r.step_tip a p false)))
    (by rw [tips_card r.h (reverse (r.cell_across a.1 (r.tile_mem _ _ _))),card_pair n])).symm

lemma clean_inside (a : r.Clean i j) (m : y ∈ r.cell i j) : 0 ≤ r.vec i j y := by
  obtain ⟨u,v,rfl⟩ := r.mem_cell.mp m
  let p : Spot := (u,v)
  have S : tips G (r.tile i j p) x ⊆ r.cell i j := by
    rw [r.tile_tips a]
    exact insert_subset (r.tile_mem _ _ _) (singleton_subset_iff.mpr (r.tile_mem _ _ _))
  have L := hit_sub (G := G) (y := r.tile i j p) S
  have M : hit G (tips G (r.tile i j p) x) (r.tile i j p) = 2 := by
    rw [hit_eq,inter_eq_left.mpr (tips_sub G _ _),tips_card r.h
      (reverse (r.cell_across a.1 (r.tile_mem _ _ _)))]
    rfl
  change 0 ≤ r.vec i j (r.tile i j p)
  rw [r.vec_inside a.1 (r.tile_mem _ _ p)]
  omega

lemma clean_zero (a : r.Clean i j) (y : V) : r.vec i j y = 0 := by
  have h := r.gram a.1 a.1
  have l := sum_nonneg fun z m => r.clean_inside a (y := z) m
  have K := single_le_sum (f := fun z => r.vec i j z * r.vec i j z)
    (fun z _ => mul_self_nonneg _) (mem_univ y)
  nlinarith

def Remote (i j : Node) (y : V) := y ∈ across G x ∧ ¬r.uses i y ∧ ¬r.uses j y

lemma remote_cell (m : y ∈ r.cell k l) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) : r.Remote i j y :=
  ⟨r.cell_across kl m,by simp [r.cell_uses kl m,ik,il],by simp [r.cell_uses kl m,jk,jl]⟩

lemma off_cell (ij : i ≠ j) (m : r.Remote i j y) : y ∉ r.cell i j :=
  fun p => m.2.1 ((r.cell_uses ij p).mpr (Or.inl rfl))

lemma clean_excludes (a : r.Clean i j) (m : y ∈ across G x)
    (p : r.uses i y ∨ r.uses j y) (n : y ∉ r.cell i j) (z' : z ∈ r.cell i j) :
    ¬G.Adj y z := by
  have K := r.vec_touch a.1 m p n
  rw [r.clean_zero a] at K
  intro yz
  have := hit_pos.mpr ⟨_,z',yz⟩
  omega

lemma clean_hit (a : r.Clean i j) (m : r.Remote i j y) : hit G (r.cell i j) y = 1 := by
  have t := r.vec_disjoint a.1 m.1 m.2.1 m.2.2
  rw [r.clean_zero a] at t
  omega

noncomputable def shadow (i j : Node) (y : V) : V :=
  if p : 0 < hit G (r.cell i j) y then (hit_pos.mp p).choose else x

lemma shadow_spec (a : r.Clean i j) (m : r.Remote i j y) :
    r.shadow i j y ∈ r.cell i j ∧ G.Adj y (r.shadow i j y) := by
  have p : 0 < hit G (r.cell i j) y := by rw [r.clean_hit a m]; decide
  rw [shadow,dite_eq_left p]
  exact (hit_pos.mp p).choose_spec

lemma shadow_eq (a : r.Clean i j) (m : r.Remote i j y) (n : z ∈ r.cell i j)
    (p : G.Adj y z) : r.shadow i j y = z := by
  have K := r.clean_hit a m
  rw [hit_eq] at K
  have l : (r.cell i j ∩ G.neighborFinset y).card ≤ 1 := by omega
  have b := r.shadow_spec a m
  exact card_le_one.mp l _ (mem_inter.mpr ⟨b.1,(G.mem_neighborFinset _ _).mpr b.2⟩)
    _ (mem_inter.mpr ⟨n,(G.mem_neighborFinset _ _).mpr p⟩)

lemma shadow_back (a : r.Clean i j) (b : r.Clean k l) (m : y ∈ r.cell i j)
    (n : r.Remote k l y) : r.shadow i j (r.shadow k l y) = y := by
  obtain ⟨u,v⟩ := r.shadow_spec b n
  have h := n.2
  rw [r.cell_uses a.1 m,r.cell_uses a.1 m] at h
  exact r.shadow_eq a (r.remote_cell u b.1 (by tauto) (by tauto) (by tauto) (by tauto)) m v.symm

end Root

end Conway99.Cells
