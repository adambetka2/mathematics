module

public import Conway99.FourAxes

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

noncomputable def axisColor (i j : Node) : Bool :=
  decide (r.transfer i j (false,false) = step true (false,false))

lemma other_symm (ij : i ≠ j) (m : y ∈ r.cell i j) :
    r.other j i y = r.other i j y := by
  obtain ⟨s,t,u⟩ := r.mem_cell.mp m
  have v : r.tile j i (t,s) = y := (r.point_swap j i t s).trans u
  change r.tile i j (s,t) = y at u
  rw [← v,r.other_tile ij.symm,v,← u,r.other_tile ij]
  exact r.point_swap j i (!t) (!s)

lemma at_most_two (h : G.IsSRGWith 99 14 1 2) (n : y ≠ z)
    (u : V) (w : V) (yu : G.Adj y u) (zu : G.Adj z u) (yw : G.Adj y w)
    (zw : G.Adj z w) (uw : u ≠ w) (ya : G.Adj y a) (za : G.Adj z a) :
    a = u ∨ a = w := by
  have t := mem_common.mpr ⟨ya,za⟩
  rwa [two_eq h n uw yu zu yw zw,mem_insert,mem_singleton] at t

namespace FourAxes

variable {r : Root G x} (f : r.FourAxes)
include f

lemma turns (e : Ends i j) (p : Spot) : r.transfer i j p ≠ opp p := by
  intro t
  let z := r.imageAt i j p
  have m : z ∈ r.cell i j := (f.image_spec e p).1
  have n : r.shadow i j (r.basePt (opp p)) = r.other i j z := by
    rw [← t]
    exact f.transfer_back e p
  have b : r.shadow 0 1 z = r.other 0 1 (r.basePt (opp p)) := by
    rw [← f.base_location (r.remote_base e m),basePt,basePt,r.other_tile f.base.1,opp_opp]
    change r.tile 0 1 (r.location (r.imageAt i j p)) = _
    rw [f.image_location e]
  have k := r.required_hit f.silent (f.flat e) (r.base_remote e (opp p)) m n
  rw [r.encounter f.base (r.remote_base e m) (r.base_mem _) b] at k
  exact lt_irrefl _ k

lemma transfer_eq (e : Ends i j) (p : Spot) : r.transfer i j p = step (r.axisColor i j) p := by
  obtain ⟨a,u⟩ := pairings _ (f.involution e) (f.moves e) (f.turns e)
  rw [u,axisColor,u]
  cases a <;> rfl

lemma image_symm (e : Ends i j) (p : Spot) : r.imageAt i j p = r.imageAt j i p :=
  r.shadow_eq (f.flat e) (r.base_remote e p)
    (by rw [r.swap_cell]; exact (f.image_spec e.symm p).1) (f.image_spec e.symm p).2

lemma color_symm (e : Ends i j) : r.axisColor i j = r.axisColor j i := by
  rw [axisColor,axisColor,transfer,transfer,← f.image_symm e,
    r.other_symm e.ne (f.image_spec e _).1]

lemma shade_symm (e : Ends i j) (m : r.Remote i j y) : r.projectedIndex i j y = r.projectedIndex j i y := by
  have u := r.shadow_spec (f.flat e.symm) (show r.Remote j i y from ⟨m.1,m.2.2,m.2.1⟩)
  exact congrArg r.location (r.shadow_eq (f.flat e) m (by rw [r.swap_cell]; exact u.1) u.2)

lemma shaded (e : Ends i j) (m : r.Remote i j y) :
    G.Adj y (r.imageAt i j (r.projectedIndex i j y)) := by
  have n := r.shadow_spec (f.flat e) m
  rw [projectedIndex,f.location_back e n.1]
  exact n.2

lemma opposite_image (e : Ends i j) (p : Spot) :
    r.other i j (r.imageAt i j p) = r.imageAt i j (step (r.axisColor i j) p) := by
  rw [← f.transfer_eq e,f.transfer_back e]

lemma image_link (e : Ends i j) (n : q ≠ p) (u : q ≠ step (r.axisColor i j) p) :
    G.Adj (r.imageAt i j p) (r.imageAt i j q) := by
  refine r.tile_neighbor (f.flat e) (f.image_spec e _).1 (f.image_spec e _).1
    ((f.image_inj e).ne n) ?_
  rw [f.opposite_image e]
  exact (f.image_inj e).ne u

lemma image_off (e : Ends i j) (p q : Spot) : r.imageAt i j p ≠ r.basePt q := by
  intro u
  exact r.off_cell f.base.1 (r.remote_base e (f.image_spec e p).1) (u.symm ▸ r.base_mem q)

lemma allowed (e : Ends i j) (m : r.Remote i j y) (n : r.Remote 0 1 y) :
    Fits (r.location y) (r.axisColor i j) (r.projectedIndex i j y) := by
  let p := r.location y
  let q := r.projectedIndex i j y
  have a : y ≠ r.basePt q := fun t => r.off_cell f.base.1 n (t.symm ▸ r.base_mem q)
  have b : y ≠ r.imageAt i j p :=
    fun t => r.off_cell e.ne m (t.symm ▸ (f.image_spec e p).1)
  have c := f.image_spec e p
  by_contra h
  unfold Fits at h
  push Not at h
  have E := at_most_two r.h (f.image_off e q p).symm _ _
    (r.tile_connect f.base h.1 h.2.1) (f.image_spec e q).2.symm
    c.2 (f.image_link e h.1 h.2.2).symm (f.image_off e p q).symm
    (f.located n).symm (f.shaded e m).symm
  exact E.elim a b

end FourAxes

end Root

end Conway99.Cells
