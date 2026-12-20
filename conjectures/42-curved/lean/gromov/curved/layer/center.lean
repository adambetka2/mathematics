module

public import gromov.curved.layer.minor

@[expose] public section

/-! Differentiate the centered columns and the three frozen alternating brackets. Keep the derivative of the moving center explicit. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block Data nxt prv axial)
variable {R S M K : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M] [Field K]

namespace Grid
variable (G : Grid R S M K)

def second (i k) :=
  G.back k (G.U.1 i) - G.w * G.back k (G.P (G.g (nxt i)) (G.f (prv i))) -
    G.w * (G.back k (G.U.2.1 (nxt i) (prv i)) - G.w * G.back k (G.U.2.2 i))

lemma diagonal (i) : G.D i = -G.j (G.P (G.g (nxt i)) (G.f (prv i))) -
    G.j (G.U.2.1 (nxt i) (prv i)) := by
  simp only [D,axial,U,blocks,map_sub,G.anti (G.g (nxt i)) (G.f (prv i)),map_neg,neg_neg]

namespace Lift
variable {G : Grid R S M K} {l : H} (D : G.Lift l)

lemma dg (j) : D.L.rate (G.right j) =
    turn G.cross l j G.right + pin l j (dot G.C G.left) - G.C l * G.left j := by
  have hh := skew_turn G.gg G.C G.left (fun _ => rfl)
    (fun i => by simp [gg,G.zero]) (fun i j => by rw [gg,gg,G.anti,map_neg]) l j
  change D.L.rate (G.j (G.g j)) = _
  rw [D.raw]
  simp only [back,turn,cross,smul_eq_mul,swing,gg] at hh ⊢
  linear_combination -hh

lemma df (j) : D.L.rate (G.left j) =
    G.top l * G.right j - pin l j (dot G.top G.right) + across G.cross l j G.left -
      D.L.rate G.w * G.right j := by
  have hh := skew_turn G.ff G.top G.right G.ff_top G.ff_zero G.ff_anti l j
  have hb (i) : G.back i (G.f j) - G.w * G.back i (G.g j) = G.cross j i := by
    simp only [back,cross,pulse]
    rw [G.anti (G.g i) (G.f j),G.anti (G.g i) (G.g j),map_neg,map_neg]
    ring
  change D.L.rate (G.j (G.f j) - G.w * G.j (G.g j)) = _
  rw [Rate.sub,Rate.mul,D.raw,D.raw]
  simp only [swing,ff,across,smul_eq_mul] at hh ⊢
  rw [← hb,← hb,show G.j (G.g j) = G.right j from rfl]
  linear_combination hh

lemma da (i) : D.L.rate (G.top i) = across G.nested l i G.right + across G.second l i G.left +
    axial G.cross i * D.L.rate G.w := by
  rw [top,G.axial_cross,G.diagonal,A,C,pow_two]
  simp only [Rate.add,Rate.mul,Rate.sub,show ∀ z, D.L.rate (-z) = - D.L.rate z from
    fun _ => map_neg D.L.rate.toAddMonoidHom _,D.raw,swing,nested,second,across,smul_eq_mul]
  ring

end Lift

end Grid

end Gromov.Curved.Conormal.Layer
end
