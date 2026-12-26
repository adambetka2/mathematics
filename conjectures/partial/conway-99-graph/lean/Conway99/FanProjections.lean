module

public import Conway99.CellDirections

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

lemma tip_different (m : y ∈ active G x) (t : z = r.inner y ∨ z = r.mate y)
    (xz : w ∈ across G x) (yw : G.Adj y w) (zw : G.Adj z w) : False := by
  have E (i : Node) (a : r.uses i y) (e : z = r.alongAxis i false y) : False := by
    obtain ⟨_,yz,s,u,v⟩ := r.follows (active_xy m) a false
    rw [← e] at yz v
    have d := unique r.h yz yw zw u v
    exact (mem_across.mp xz).2 (d.symm ▸ r.touch i s)
  rcases t with h|h
  · exact E _ ((r.active_uses m).mpr (Or.inl rfl)) h
  · exact E _ ((r.active_uses m).mpr (Or.inr rfl)) h

lemma fan_info (m : y ∈ r.fan 2) : r.arc (r.tail y) 2 ∧ y ∈ r.cell (r.tail y) 2 := by
  obtain ⟨p,q⟩ := r.in_fan.mp m
  rw [← q]
  exact r.label_spec p

lemma inner_fan (m : y ∈ r.fan 2) : r.inner y ∈ r.fan 2 := by
  obtain ⟨p,q⟩ := r.in_fan.mp m
  have E := r.inner_data p
  exact r.in_fan.mpr ⟨E.1,E.2.2.trans q⟩

lemma fan_avoids (m : y ∈ r.fan 2) (d : Ends i j) (n : z ∈ r.cell i j) : y ≠ z := by
  have a : r.uses 2 y := r.fan_uses m
  have := d.left
  have := d.right
  intro l
  rw [l,r.cell_uses d.ne n] at a
  simp only [Fin.ext_iff] at a
  omega

lemma sides_ne (m : y ∈ r.cell i j) (n : z ∈ r.cell k l) (d : i ≠ j) (t : k ≠ l)
    (q : ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k))) : y ≠ z := by
  rintro rfl
  exact q (r.cell_eq_or d t m n)

namespace FourAxes

variable {r : Root G x} (f : r.FourAxes)
include f

lemma high (m : y ∈ r.fan 2) : 3 ≤ (r.tail y).val := (f.arrows _).mp (r.fan_info m).1

lemma away (m : y ∈ r.fan 2) : r.Remote 0 1 y := r.arc_base (f.high m) (r.fan_info m).2

lemma away_pair (m : y ∈ r.fan 2) (e : Ends i j) (a : r.tail y ≠ i) (b : r.tail y ≠ j) :
    r.Remote i j y := r.arc_remote e (f.high m) a b (r.fan_info m).2

lemma by_base (m : y ∈ r.fan 2) (n : z ∈ r.fan 2)
    (t : z = r.inner y ∨ z = r.mate y) : r.location y ≠ r.location z := by
  intro k
  have b := f.located (f.away m)
  rw [k] at b
  exact r.tip_different (r.in_fan.mp m).1 t
    (r.cell_across f.base.1 (r.base_mem _)) b (f.located (f.away n))

lemma by_cell (m : y ∈ r.fan 2) (t : z = r.inner y ∨ z = r.mate y)
    (e : Ends i j) (p : r.Remote i j y) (q : r.Remote i j z) : r.projectedIndex i j y ≠ r.projectedIndex i j z := by
  intro k
  have b := f.shaded e p
  rw [k] at b
  exact r.tip_different (r.in_fan.mp m).1 t (r.cell_across e.ne (f.image_spec e _).1)
    b (f.shaded e q)

lemma base_forced (m : y ∈ r.fan 2) :
    r.location (r.inner y) = opp (r.location y) ∨
    r.location (r.mate y) = opp (r.location y) := by
  have L := r.forced_tip f.silent f.base (f.away m) (r.in_fan.mp m).1
  rw [← f.base_location (f.away m),basePt,r.other_tile f.base.1] at L
  have E (z : V) (n : z ∈ r.fan 2) (h : G.Adj z (r.basePt (opp (r.location y)))) :
      r.location z = opp (r.location y) :=
    r.base_inj ((f.base_location (f.away n)).trans
      (r.shadow_eq f.base (f.away n) (r.base_mem _) h))
  exact Or.imp (E _ (r.inner_fan m)) (E _ (r.mate_fan m)) L

lemma other_adj (e : Ends i j) (m : r.Remote i j y) (b : r.Remote i j z)
    (a : G.Adj y (r.other i j (r.shadow i j z))) :
    r.projectedIndex i j y = step (r.axisColor i j) (r.projectedIndex i j z) := by
  have n := r.shadow_eq (f.flat e) m (r.other_mem _ _ _) a
  unfold projectedIndex
  rw [n]
  have u := (r.shadow_spec (f.flat e) b).1
  exact (congrArg (fun w => r.location (r.other i j w)) (f.location_back e u).symm).trans
    (f.transfer_eq e _)

end FourAxes

end Root

end Conway99.Cells
