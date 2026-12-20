module

public import gromov.curved.symbol_pair.affine
public import gromov.curved.symbol_pair.endpoint

@[expose] public section

/-! The single spare condition leaves a nonzero direction in the same pencil as for the quadratic representation. Here the transported values have twelve coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Quadratic IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red CanMove plane scaled_plane reduce_line)
variable {K : Type} [Field K] {Ω : Form K} {z : Value K}
variable {V : ValuationSubring K} {W : Form (ResidueField V)} {w : Value (ResidueField V)}

lemma action_red (ho : ∀ i j, Red V (Ω i j) (W i j)) (hz : ∀ j, Red V (z j) (w j))
    (i : Cut) (j : Coord) : Red V (action Ω i z j) (action W i w j) := by
  have ht (a : Quadratic.Pair) : Red V (term Ω a z j) (term W a w j) :=
    ((ho _ _).mul (hz _)).add ((ho _ _).mul (hz _))
  refine ((ht (left i)).sub (ht (right i))).sub ?_
  unfold twist
  split
  · exact ((ho _ _).mul (hz _)).add (((ho _ _).sub (ho _ _)).mul (hz _))
  exact (ho _ _).mul (hz _)

lemma Hidden.down (h : Hidden Ω z) (ho : ∀ i j, Red V (Ω i j) (W i j))
    (hz : ∀ j, Red V (z j) (w j)) : Hidden W w := by
  intro a i
  have hh (l : List Cut) (j) : Red V (iter Ω z l j) (iter W w l j) := by
    induction l generalizing j with
    | nil => exact hz _
    | cons b l ih => exact action_red ho ih b j
  exact ((hh a (fstCol i,false)).add (hh a (sndCol i,true))).zero (h a i)

variable [CharZero K]

theorem line {x y : K} (hn : x ≠ 0 ∨ y ≠ 0)
    (h : Hidden (plane x y) z) : z = 0 := by
  by_cases hx : x = 0
  · have hy := hn.resolve_left (not_not.mpr hx)
    have hh := h.scale y⁻¹ 1
    rw [scaled_plane,hx,mul_zero,inv_mul_cancel₀ hy,one_smul] at hh
    exact endpoint hh
  have hh := h.scale x⁻¹ 1
  rw [scaled_plane,inv_mul_cancel₀ hx,one_smul] at hh
  exact affine _ hh

theorem plane_test (hd : CanMove Ω) (h : Hidden Ω z) : z = 0 := by
  obtain ⟨δ,a,b,hn,hδ⟩ := hd
  have hx : δ (Ω 0 4) = a := by rw [hδ]; simp [plane]
  have hy : δ (Ω 1 5) = b := by rw [hδ]; simp [plane]
  by_contra hz
  obtain ⟨V,_,x,y,w,s,t,hxy,hw,ho,hv⟩ :=
    reduce_line (Ω := Ω) (δ := δ) (x := Ω 0 4) (y := Ω 1 5)
      (fun i j => by rw [hx,hy,hδ]) (by rwa [hx,hy]) hz
  exact hw (line hxy ((h.scale s t).down ho hv))

end Gromov.Curved.Conormal.SymbolPair
end
