module

public import Conway99.BareParity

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

noncomputable def indexAt (i j : Node) (y : V) : Spot :=
  if m : y ∈ r.cell i j then ((r.mem_cell.mp m).choose,(r.mem_cell.mp m).choose_spec.choose)
  else (false,false)

lemma tile_index (m : y ∈ r.cell i j) : r.tile i j (r.indexAt i j y) = y := by
  rw [indexAt,dite_eq_left m]
  exact (r.mem_cell.mp m).choose_spec.choose_spec

lemma index_tile (ij : i ≠ j) (p : Spot) : r.indexAt i j (r.tile i j p) = p :=
  r.tile_inj ij (r.tile_index (r.tile_mem _ _ _))

noncomputable def other (i j : Node) (y : V) := r.tile i j (opp (r.indexAt i j y))

lemma other_mem (i j : Node) (y : V) : r.other i j y ∈ r.cell i j :=
  r.tile_mem _ _ _

lemma other_tile (ij : i ≠ j) (p : Spot) : r.other i j (r.tile i j p) = r.tile i j (opp p) := by
  rw [other,r.index_tile ij]

lemma other_other (ij : i ≠ j) (m : y ∈ r.cell i j) : r.other i j (r.other i j y) = y := by
  unfold other
  rw [r.index_tile ij,opp_opp,r.tile_index m]

lemma other_ne (ij : i ≠ j) (m : y ∈ r.cell i j) : r.other i j y ≠ y := by
  obtain ⟨b,c,rfl⟩ := r.mem_cell.mp m
  change r.other i j (r.tile i j (b,c)) ≠ r.tile i j (b,c)
  rw [r.other_tile ij]
  exact (r.tile_inj ij).ne (opp_ne _)

lemma tile_neighbor (a : r.Clean i j) (m : y ∈ r.cell i j) (n : z ∈ r.cell i j)
    (d : z ≠ y) (e : z ≠ r.other i j y) : G.Adj y z := by
  obtain ⟨b,c,h⟩ := r.mem_cell.mp m
  obtain ⟨s,t,u⟩ := r.mem_cell.mp n
  change r.tile i j (b,c) = y at h
  change r.tile i j (s,t) = z at u
  subst y z
  rw [r.other_tile a.1] at e
  exact r.tile_connect a (fun k => d (congrArg _ k)) (fun k => e (congrArg _ k))

lemma tile_tip (a : r.Clean i j) (m : y ∈ r.cell i j) (n : u ∈ tips G y x) :
    u ∈ r.cell i j ∧ u ≠ r.other i j y := by
  obtain ⟨s,t,h⟩ := r.mem_cell.mp m
  change r.tile i j (s,t) = y at h
  subst y
  rw [r.tile_tips a,mem_insert,mem_singleton] at n
  rw [r.other_tile a.1]
  rcases n with rfl|rfl <;> exact ⟨r.tile_mem _ _ _,(r.tile_inj a.1).ne (step_opp _ _)⟩

lemma encounter (a : r.Clean i j) (m : r.Remote i j y) (n : z ∈ r.cell i j)
    (e : r.shadow i j y = r.other i j z) : turn G z x y = 0 := by
  refine hit_zero fun w t yw => ?_
  have h := r.tile_tip a n t
  exact h.2 ((r.shadow_eq a m h.1 yw).symm.trans e)

lemma required_hit (s : Silent G x) (a : r.Clean i j) (m : r.Remote i j y)
    (n : z ∈ r.cell i j) (e : r.shadow i j y = r.other i j z) : 0 < turn G y x z := by
  refine r.silent_hit s m.1 (r.cell_across a.1 n) ?_ ?_ (r.encounter a m n e)
  · intro l ly lz
    rcases (r.cell_uses a.1 n).mp lz with rfl|rfl
    · exact m.2.1 ly
    · exact m.2.2 ly
  · intro yz
    exact r.other_ne a.1 n (e.symm.trans (r.shadow_eq a m n yz))

lemma forced_tip (s : Silent G x) (a : r.Clean i j) (m : r.Remote i j y)
    (hy : y ∈ active G x) :
    G.Adj (r.inner y) (r.other i j (r.shadow i j y)) ∨
      G.Adj (r.mate y) (r.other i j (r.shadow i j y)) := by
  have E := r.required_hit s a m (r.other_mem i j (r.shadow i j y))
    (r.other_other a.1 (r.shadow_spec a m).1).symm
  by_contra! h
  rw [r.no_turn hy h.1 h.2] at E
  exact (lt_irrefl _ E)

end Root

end Conway99.Cells
