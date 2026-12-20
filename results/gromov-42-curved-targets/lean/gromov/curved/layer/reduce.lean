module

public import gromov.curved.layer.weight
public import gromov.curved.orbit.boundary

@[expose] public section

/-! The observation equations commute with reduction of the three coefficient blocks. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial pairing transport change)
variable {K : Type} [Field K]

variable {B T : Block K} {C : H → K} {v : Signal K}

open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red Pole pole)
open Orbit (red0 red2 red_diag red_pair)
variable {V : ValuationSubring K} {D E : Block (ResidueField V)} {A : H → ResidueField V}
    {w : Signal (ResidueField V)}

lemma red_step (hb : ∀ i j, Red V (B i j) (D i j)) (hc : ∀ i, Red V (C i) (A i))
    (ht : ∀ i j, Red V (T i j) (E i j)) (hv : ∀ i, Red V (v i) (w i)) (l i) :
    Red V (step B C T l v i) (step D A E l w i) := by
  have hd (j) : Red V (axial B j) (axial D j) := (hb _ _).sub (hb _ _)
  have hu (j) : Red V (last v j) (last w j) := hv _
  have hm (i j) : Red V (mix v i j) (mix w i j) := hv _
  have hq (i j) : Red V (quad v i j) (quad w i j) := hv _
  have hL (j) := ((red2 V).mul ((hd l).mul (hu j))).sub (red_diag (red_pair hd hu) l j)
  have move (j) {a : H → K} {b : H → ResidueField V} (h : ∀ i, Red V (a i) (b i)) :
      Red V (transport B l j a) (transport D l j b) :=
    ((hb _ _).mul (h _)).sub ((hb _ _).mul (h _))
  rcases i with ⟨_|_,i,j⟩|j
  · have hh : Red V (Mixed.change T l i (fun k => quad v k j))
        (Mixed.change E l i (fun k => quad w k j)) :=
      ((ht _ _).mul (hq _ _)).sub ((ht _ _).mul (hq _ _))
    exact (((((hd i).mul (hm l j)).add hh).add (move j (hm i))).add
      ((hd i).mul ((red_diag (red_pair hc hu) l j).sub
        (((red2 V).mul (hc l)).mul (hu j))))).add ((hc i).mul (hL j))
  · exact (move i (fun k => hq k j)).add (move j (hq i))
  exact (hL j).add (move j hu)

lemma Blind.down (h : Blind B C T v) (hb : ∀ i j, Red V (B i j) (D i j))
    (hc : ∀ i, Red V (C i) (A i)) (ht : ∀ i j, Red V (T i j) (E i j))
    (hv : ∀ i, Red V (v i) (w i)) : Blind D A E w := by
  refine ⟨fun i j => sub_eq_zero.mp (((hv _).sub (hv _)).zero
    (sub_eq_zero.mpr (h.1 i j))),fun a => ?_⟩
  have hh (l : List H) (i) : Red V (run B C T v l i) (run D A E w l i) := by
    induction l generalizing i with
    | nil => exact hv _
    | cons l a ih => exact red_step hb hc ht ih l i
  exact (((hh a _).add (hh a _)).add (hh a _)).zero (h.2 a)

end Gromov.Curved.Conormal.Layer
end
