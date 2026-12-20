module

public import gromov.curved.layer.center

@[expose] public section

/-! Changing the generator pair also changes its connection. Add a common scalar to recover the centered equations. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block Data nxt prv axial)
variable {R S M K : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M] [Field K]

namespace Grid
variable (G : Grid R S M K)

namespace Lift
variable {G : Grid R S M K} {l : H} (D : G.Lift l)

def shifted : Flow S M where
  rate := D.L.rate
  map := {
    toFun := fun z => D.L.map z + (G.w * G.C l) • z
    map_zero' := by simp
    map_add' := by intro x y; rw [map_add,smul_add]; abel }
  prod := by
    intro a z
    change D.L.map (a • z) + (G.w * G.C l) • (a • z) =
      _ + a • (D.L.map z + (G.w * G.C l) • z)
    rw [D.L.prod,smul_comm (G.w * G.C l) a,smul_add,add_assoc]

lemma shifted_x : D.shifted.map G.x =
    G.C l • (G.y + G.w • G.x) - (G.right (prv l) • D.h - G.right (nxt l) • D.k) := by
  change D.L.map G.x + (G.w * G.C l) • G.x = _
  rw [D.dx]
  module

lemma shifted_y : D.shifted.map (G.y + G.w • G.x) =
    -(G.top l • G.x) + axial G.cross l • (G.y + G.w • G.x) + D.L.rate G.w • G.x -
    (G.left (nxt l) • D.k - G.left (prv l) • D.h) := by
  change D.L.map (G.y + G.w • G.x) + (G.w * G.C l) • (G.y + G.w • G.x) = _
  rw [map_add,D.L.prod,D.dx,D.dy,G.axial_cross]
  simp only [top,left,right]
  module

include D in
theorem motion : Nonempty (G.frame.Motion l) := by
  obtain ⟨u,v,he⟩ := D.expression G.w
  exact ⟨⟨D.shifted,D.L.rate G.w,G.second,u,v,D.h,D.k,D.fixed,he,D.dg,D.df,D.da,
    D.shifted_x,D.shifted_y⟩⟩

end Lift

lemma cross_image [CharZero K] : Frame.image G.frame.p G.frame.b =
    (Orbit.center (send (G.p.comp G.j) G.U) (G.p G.w)).2.1 := by
  funext i j
  change G.p (G.cross i j) = (G.p.comp G.j) (G.P (G.f i) (G.g j)) -
    G.p G.w * Mixed.skewOf (Mixed.encode G.P (G.p.comp G.j) G.f G.g).2.2 i j
  rw [← Mixed.outer_skew G.anti]
  simp [cross,pulse]

lemma nested_image : Frame.image G.frame.p G.frame.t =
    Mixed.atBlock (G.p.comp G.j) (G.p G.w) (Mixed.triple G.P G.f G.g) := by
  funext i j
  change G.p (G.nested i j) = _
  simp [Mixed.atBlock,Mixed.triple,Mixed.pulse,nested,U,blocks,pulse]
  ring

theorem exclude [CharZero K] (h : G.frame.Broken) (hL : ∀ l, Nonempty (G.Lift l))
    (hd : Driven (Orbit.center (send (G.p.comp G.j) G.U) (G.p G.w)).2.1
      (send (G.p.comp G.j) G.U).2.2
      (Mixed.atBlock (G.p.comp G.j) (G.p G.w) (Mixed.triple G.P G.f G.g))) : False := by
  apply impossible h (fun l => Classical.choice (Classical.choice (hL l)).motion)
  rw [G.cross_image,G.nested_image]
  exact hd

end Grid

end Gromov.Curved.Conormal.Layer
end
