module

public import gromov.curved.orbit.normal

@[expose] public section

/-! Specialization of the centered equations. Only sums, products and a unit denominator are required. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

open Quadratic SymbolPair
open Mixed (H Data Block nxt prv axial quadLine skewOf pairing)
variable {K : Type} [Field K] {Ω : Form K} {v : Value K} {U : Data K}

open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red)
variable {V : ValuationSubring K} {D : Data (ResidueField V)}
    {r : K} {s : ResidueField V} {w : State K} {w' : State (ResidueField V)}

structure Near (V : ValuationSubring K) (U : Data K) (D : Data (ResidueField V)) : Prop where
  a : ∀ i, Red V (U.1 i) (D.1 i)
  b : ∀ i j, Red V (U.2.1 i j) (D.2.1 i j)
  c : ∀ i, Red V (U.2.2 i) (D.2.2 i)

lemma red0 (V : ValuationSubring K) : Red V 0 0 := ⟨0,rfl,map_zero _⟩
lemma red2 (V : ValuationSubring K) : Red V 2 2 := by
  have hh : Red V 1 1 := ⟨1,rfl,map_one _⟩
  simpa only [one_add_one_eq_two] using hh.add hh
lemma red_neg (h : Red V r s) : Red V (-r) (-s) := by simpa using (red0 V).sub h

lemma red_diag (h : Red V r s) (i j) : Red V (diag i j r) (diag i j s) := by
  unfold diag
  split
  · exact h
  exact red0 _

lemma red_pair {a b : H → K} {c d : H → ResidueField V}
    (h : ∀ i, Red V (a i) (c i)) (g : ∀ i, Red V (b i) (d i)) :
    Red V (pairing a b) (pairing c d) :=
  (((h _).mul (g _)).add ((h _).mul (g _))).add ((h _).mul (g _))

lemma Near.ax (h : Near V U D) (i) :
    Red V (axial U.2.1 i) (axial D.2.1 i) := (h.b _ _).sub (h.b _ _)

lemma Near.move (h : Near V U D) (l j) {a : H → K} {b : H → ResidueField V}
    (g : ∀ i, Red V (a i) (b i)) :
    Red V (Mixed.transport U.2.1 l j a) (Mixed.transport D.2.1 l j b) :=
  ((h.b _ _).mul (g _)).sub ((h.b _ _).mul (g _))

lemma Near.read (h : Near V U D) (hv : ∀ i, Red V (w i) (w' i)) :
    Red V (balance U w) (balance D w') :=
  ((((hv _).add (hv _)).add (hv _)).add
    (red_pair h.ax (fun i => hv (.inr false,i)))).add (red_pair h.c (fun i => hv (.inr true,i)))

lemma Near.act (h : Near V U D) (hr : Red V r s) (hv : ∀ i, Red V (w i) (w' i)) (l i) :
    Red V (advance U r l w i) (advance D s l w' i) := by
  have he (i j) : Red V (X w i j) (X w' i j) := hv _
  have hm (j) : Red V (Y w j) (Y w' j) := hv _
  have hu (j) : Red V (Z w j) (Z w' j) := hv _
  rcases i with ⟨i|(_|_),j⟩
  · exact ((h.move l j (he i)).add ((h.a i).mul ((red_diag (red_pair h.c hm) l j).sub
      (((red2 V).mul (h.c l)).mul (hm j))))).sub ((hr.mul (h.c l)).mul (he i j))
  · exact (((((he l j).add ((h.ax l).mul (hm j))).add (h.move l j hm)).add
      (red_diag (red_pair h.c hu) l j)).sub ((h.c l).mul (hu j))).sub ((hr.mul (h.c l)).mul (hm j))
  exact (((((((red2 V).mul (h.a l)).mul (hm j)).sub (red_diag (red_pair h.a hm) l j)).add
    (((red2 V).mul (h.ax l)).mul (hu j))).sub (red_diag (red_pair h.ax hu) l j)).add
      (h.move l j hu)).sub ((hr.mul (h.c l)).mul (hu j))

theorem Cycle.reduce (h : Cycle U r w) (hu : Near V U D) (hr : Red V r s)
    (hv : ∀ i, Red V (w i) (w' i)) : Cycle D s w' := by
  obtain ⟨P,hp,ho,hx,hs⟩ := h
  refine ⟨fun z => ∃ a, P a ∧ ∀ i, Red V (a i) (z i),⟨w,hp,hv⟩,?_,?_,?_⟩
  · rintro z ⟨a,ha,hh⟩
    exact (hu.read hh).zero (ho _ ha)
  · rintro z ⟨a,ha,hh⟩ j
    exact (((hh _).mul (hu.c _)).sub ((hh _).mul (hu.c _))).zero (hx _ ha j)
  rintro z ⟨a,ha,hh⟩ l
  exact ⟨_,hs _ ha l,hu.act hr hh l⟩

end Gromov.Curved.Conormal.Orbit
end
