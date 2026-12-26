module

public import Conway99.CellOpposites

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node}

namespace Root

variable (r : Root G x)

open Spots

variable {p q : Spot}

open Axis (blockMatrix)

structure FourAxes (r : Root G x) : Prop where
  silent : Silent G x
  base : r.Clean 0 1
  clean : ∀ {i j : Node}, 3 ≤ i.val → 3 ≤ j.val → i ≠ j → r.Clean i j
  arrows : ∀ i : Node, r.arc i 2 ↔ 3 ≤ i.val

lemma four_axes (s : Silent G x) (h : r.matrix = blockMatrix) : r.FourAxes := by
  have K : ∀ i j : Node, 3 ≤ i.val → 3 ≤ j.val → blockMatrix i j ≠ 1 := by decide +kernel
  refine ⟨s,⟨by decide,?_,?_⟩,?_,?_⟩
  · rw [← r.matrix_one,h]
    decide +kernel
  · rw [← r.matrix_one,h]
    decide +kernel
  · intro i j hi hj n
    exact ⟨n,by rw [← r.matrix_one,h]; exact K i j hi hj,
      by rw [← r.matrix_one,h]; exact K j i hj hi⟩
  · simp only [← r.matrix_one,h]
    decide +kernel

structure Ends (i j : Node) : Prop where
  left : 3 ≤ i.val
  right : 3 ≤ j.val
  ne : i ≠ j

lemma Ends.symm (e : Ends i j) : Ends j i := ⟨e.right,e.left,e.ne.symm⟩

noncomputable def basePt (p : Spot) := r.tile 0 1 p
noncomputable def location (y : V) := r.indexAt 0 1 (r.shadow 0 1 y)
noncomputable def imageAt (i j : Node) (p : Spot) := r.shadow i j (r.basePt p)
noncomputable def projectedIndex (i j : Node) (y : V) := r.location (r.shadow i j y)
noncomputable def transfer (i j : Node) (p : Spot) :=
  r.location (r.other i j (r.imageAt i j p))

lemma base_mem (p : Spot) : r.basePt p ∈ r.cell 0 1 := r.tile_mem _ _ _

lemma base_inj : Function.Injective r.basePt := r.tile_inj (by decide : (0 : Node) ≠ 1)

lemma base_remote (e : Ends i j) (p : Spot) : r.Remote i j (r.basePt p) := by
  have := e.left
  have := e.right
  exact r.remote_cell (r.base_mem p) (by decide) (by simp only [Ne,Fin.ext_iff]; omega) (by simp only [Ne,Fin.ext_iff]; omega) (by simp only [Ne,Fin.ext_iff]; omega) (by simp only [Ne,Fin.ext_iff]; omega)

lemma remote_base (e : Ends i j) (m : y ∈ r.cell i j) : r.Remote 0 1 y := by
  have := e.left
  have := e.right
  exact r.remote_cell m e.ne (by simp only [Ne,Fin.ext_iff]; omega) (by simp only [Ne,Fin.ext_iff]; omega) (by simp only [Ne,Fin.ext_iff]; omega) (by simp only [Ne,Fin.ext_iff]; omega)

lemma arc_base (e : 3 ≤ i.val) (m : y ∈ r.cell i 2) : r.Remote 0 1 y :=
  r.remote_cell m (by simp only [Ne,Fin.ext_iff]; omega) (by simp only [Ne,Fin.ext_iff]; omega) (by decide) (by simp only [Ne,Fin.ext_iff]; omega) (by decide)

lemma arc_remote (e : Ends i j) (t : 3 ≤ k.val) (a : k ≠ i) (b : k ≠ j)
    (m : y ∈ r.cell k 2) : r.Remote i j y := by
  have := e.left
  have := e.right
  exact r.remote_cell m (by simp only [Ne,Fin.ext_iff]; omega) a.symm (by simp only [Ne,Fin.ext_iff]; omega) b.symm (by simp only [Ne,Fin.ext_iff]; omega)

namespace FourAxes

variable {r : Root G x} (f : r.FourAxes)
include f

lemma flat (e : Ends i j) : r.Clean i j := f.clean e.left e.right e.ne

lemma image_spec (e : Ends i j) (p : Spot) :
    r.imageAt i j p ∈ r.cell i j ∧ G.Adj (r.basePt p) (r.imageAt i j p) :=
  r.shadow_spec (f.flat e) (r.base_remote e p)

lemma base_location (m : r.Remote 0 1 y) : r.basePt (r.location y) = r.shadow 0 1 y :=
  r.tile_index (r.shadow_spec f.base m).1

lemma located (m : r.Remote 0 1 y) : G.Adj y (r.basePt (r.location y)) := by
  rw [f.base_location m]
  exact (r.shadow_spec f.base m).2

lemma image_location (e : Ends i j) (p : Spot) : r.location (r.imageAt i j p) = p := by
  apply r.base_inj
  rw [f.base_location (r.remote_base e (f.image_spec e p).1)]
  exact r.shadow_back f.base (f.flat e) (r.base_mem p) (r.base_remote e p)

lemma location_back (e : Ends i j) (m : y ∈ r.cell i j) :
    r.imageAt i j (r.location y) = y := by
  rw [imageAt,f.base_location (r.remote_base e m)]
  exact r.shadow_back (f.flat e) f.base m (r.remote_base e m)

lemma image_inj (e : Ends i j) : Function.Injective (r.imageAt i j) :=
  (show Function.LeftInverse r.location (r.imageAt i j) from f.image_location e).injective

lemma transfer_back (e : Ends i j) (p : Spot) :
    r.imageAt i j (r.transfer i j p) = r.other i j (r.imageAt i j p) :=
  f.location_back e (r.other_mem _ _ _)

lemma involution (e : Ends i j) (p : Spot) : r.transfer i j (r.transfer i j p) = p := by
  unfold transfer
  rw [f.location_back e (r.other_mem _ _ _),r.other_other e.ne (f.image_spec e p).1,
    f.image_location e]

lemma moves (e : Ends i j) (p : Spot) : r.transfer i j p ≠ p := by
  intro t
  have h := f.transfer_back e p
  rw [t] at h
  exact r.other_ne e.ne (f.image_spec e p).1 h.symm

end FourAxes

end Root

end Conway99.Cells
