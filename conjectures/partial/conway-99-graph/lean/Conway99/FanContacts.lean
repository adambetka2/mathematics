module

public import Conway99.FanProjections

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

namespace FourAxes

variable {r : Root G x} (f : r.FourAxes)
include f

lemma label_avoid (m : y ∈ r.fan 2) (n : z ∈ r.fan 2) (d : G.Adj y z)
    (u : r.location z ≠ r.location y) (b : r.location z ≠ opp (r.location y))
    (e : Ends i j) (p : r.Remote i j y) : r.projectedIndex i j y ≠ r.location z := by
  intro h
  have E := f.shaded e p
  rw [h] at E
  have A : z ∉ r.cell 0 1 := r.off_cell f.base.1 (f.away n)
  have K := at_most_two r.h (show y ≠ r.basePt (r.location z) from
    fun t => r.off_cell f.base.1 (f.away m) (t.symm ▸ r.base_mem _))
    (r.imageAt i j (r.location z)) z E (f.image_spec e _).2 d (f.located (f.away n)).symm
    (r.fan_avoids n e (f.image_spec e _).1).symm
    (f.located (f.away m)) (r.tile_connect f.base u b).symm
  exact K.elim (f.image_off e _ _).symm (fun t => A (t ▸ r.base_mem _))

lemma base_witness (m : y ∈ r.fan 2) (p : Spot) (n : p ≠ r.location y) :
    ∃ z, G.Adj y z ∧ G.Adj (r.basePt p) z ∧ (z ∈ r.cell 0 1 ∨ z ∈ r.fan 2) := by
  by_cases q : p = opp (r.location y)
  · subst p
    have d := (r.in_fan.mp m).1
    rcases f.base_forced m with h|h
    · rw [← h]
      exact ⟨_,r.inner_adj d,(f.located (f.away (r.inner_fan m))).symm,Or.inr (r.inner_fan m)⟩
    · rw [← h]
      exact ⟨_,r.mate_adj d,(f.located (f.away (r.mate_fan m))).symm,Or.inr (r.mate_fan m)⟩
  · exact ⟨_,f.located (f.away m),(r.tile_connect f.base n q).symm,Or.inl (r.base_mem _)⟩

lemma distinct_shades (m : y ∈ r.fan 2) (d : Ends i j) (e : Ends k l)
    (a : r.Remote i j y) (b : r.Remote k l y)
    (q : ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k))) : r.projectedIndex i j y ≠ r.projectedIndex k l y := by
  intro t
  let p := r.projectedIndex k l y
  have u := f.shaded d a
  rw [t] at u
  have n : r.imageAt i j p ≠ r.imageAt k l p :=
    r.sides_ne (f.image_spec d _).1 (f.image_spec e _).1 d.ne e.ne q
  by_cases h : p = r.location y
  · have H := f.located (f.away m)
    rw [← h] at H
    exact n (unique r.h H u (f.image_spec d _).2 (f.shaded e b) (f.image_spec e _).2)
  obtain ⟨w,yw,pw,v⟩ := f.base_witness m p h
  have ne (i j : Node) (D : Ends i j) : w ≠ r.imageAt i j p := by
    rcases v with v|v
    · exact fun E => r.off_cell f.base.1 (r.remote_base D (f.image_spec D p).1) (E ▸ v)
    · exact r.fan_avoids v D (f.image_spec D _).1
  have A : y ≠ r.basePt p :=
    fun s => r.off_cell f.base.1 (f.away m) (s.symm ▸ r.base_mem p)
  exact (at_most_two r.h A _ _ u (f.image_spec d _).2 (f.shaded e b)
    (f.image_spec e _).2 n yw pw).elim (ne _ _ d) (ne _ _ e)

lemma inner_away (m : y ∈ r.fan 2) (e : Ends i j) (n : r.Remote i j y) :
    r.Remote i j (r.inner y) := by
  have M := (r.in_fan.mp m).1
  have h := (r.inner_data M).2.1
  apply f.away_pair (r.inner_fan m) e
  · rw [h]
    exact fun t => n.2.1 ((r.active_uses M).mpr (Or.inl t.symm))
  · rw [h]
    exact fun t => n.2.2 ((r.active_uses M).mpr (Or.inl t.symm))

lemma inner_color (m : y ∈ r.fan 2) (e : Ends i j) (n : r.Remote i j y)
    (q : r.tail (r.mate y) = i ∨ r.tail (r.mate y) = j) :
    r.projectedIndex i j (r.inner y) = step (r.axisColor i j) (r.projectedIndex i j y) := by
  have z := r.mate_fan m
  have Z := (r.in_fan.mp z).1
  have T : r.uses i (r.mate y) ∨ r.uses j (r.mate y) := by
    rw [r.active_uses Z,r.active_uses Z]
    exact q.elim (fun h => Or.inl (Or.inl h.symm)) (fun h => Or.inr (Or.inl h.symm))
  have X : r.mate y ∉ r.cell i j := fun t => r.fan_avoids z e t rfl
  have H := r.forced_tip f.silent (f.flat e) n (r.in_fan.mp m).1
  exact f.other_adj e (f.inner_away m e n) n
    (H.resolve_right (r.clean_excludes (f.flat e) (active_xy Z) T X (r.other_mem _ _ _)))

end FourAxes

end Root

end Conway99.Cells
