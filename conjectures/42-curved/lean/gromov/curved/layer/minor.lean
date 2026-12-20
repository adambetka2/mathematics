module

public import gromov.curved.layer.grid

@[expose] public section

/-! The Hamiltonian of a minor is a combination of the centered columns, even on fractions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block Data nxt prv axial)
variable {R S M K : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M] [Field K]

namespace Grid
variable (G : Grid R S M K)

def back (i) (z : R) := -G.j (G.P (G.g i) z)
def swing (l : H) (u v : H → S) := u (nxt l) * v (prv l) - u (prv l) * v (nxt l)
def minor (l) := G.f (nxt l) * G.g (prv l) - G.f (prv l) * G.g (nxt l)

structure Lift (l : H) where
  L : Flow S M
  h : M
  k : M
  clear : ∀ a, ∃ z t, a * G.j t = G.j z ∧ IsUnit (G.j t)
  raw : ∀ z, L.rate (G.j z) = swing l (fun i => G.pulse i z) G.right +
    swing l (fun i => G.back i z) G.left
  dx : L.map G.x = G.C l • G.y - (G.right (prv l) • h - G.right (nxt l) • k)
  dy : L.map G.y = -(G.A l • G.x) + G.D l • G.y -
    (G.j (G.f (nxt l)) • k - G.j (G.f (prv l)) • h)

namespace Lift
variable {G : Grid R S M K} {l : H} (D : G.Lift l)

lemma expression (a : S) : ∃ u v, D.L.rate a = swing l u G.right + swing l v G.left := by
  obtain ⟨z,t,ht,hunit⟩ := D.clear a
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hunit
  have he := congrArg D.L.rate ht
  rw [Rate.mul,D.raw,D.raw] at he
  refine ⟨fun i => b * (G.pulse i z - a * G.pulse i t),
    fun i => b * (G.back i z - a * G.back i t),?_⟩
  unfold swing at he ⊢
  linear_combination b * he - D.L.rate a * hb

lemma fixed (a : S) : G.p (D.L.rate a) = 0 := by
  obtain ⟨u,v,he⟩ := D.expression a
  rw [he]
  simp [swing,left,right,G.vf,G.vg]

end Lift

def ff (i j) := G.pulse i (G.f j) - G.w * G.pulse i (G.g j)
def gg (i j) := G.j (G.P (G.g i) (G.g j))

lemma ff_top (i) : G.ff (nxt i) (prv i) = G.top i := by
  simp only [ff,top,A,D,C,axial,pulse,U,blocks,map_sub]
  rw [G.anti (G.g (nxt i)) (G.f (prv i)),map_neg]
  ring

lemma ff_zero (i) : G.ff i i = 0 := by
  simp [ff,pulse,G.zero,G.anti (G.g i) (G.f i)]

lemma ff_anti (i j) : G.ff i j = -G.ff j i := by
  simp only [ff,pulse]
  conv_lhs =>
    rw [G.anti (G.f i) (G.f j),G.anti (G.g i) (G.f j),
      G.anti (G.f i) (G.g j),G.anti (G.g i) (G.g j)]
  simp only [map_neg]
  ring

lemma skew_turn (B : Block S) (a v : H → S)
    (ht : ∀ i, B (nxt i) (prv i) = a i)
    (hz : ∀ i, B i i = 0) (ha : ∀ i j, B i j = -B j i) (l j) :
    swing l (fun i => B i j) v = a l * v j - pin l j (dot a v) := by
  have h0 : B 1 2 = a 0 := ht 0
  have h1 : B 2 0 = a 1 := ht 1
  have h2 : B 0 1 = a 2 := ht 2
  fin_cases l <;> fin_cases j <;>
    simp [swing,nxt,prv,hz,ha 2 1,ha 0 2,ha 1 0,h0,h1,h2,pin,dot] <;> ring

end Grid

end Gromov.Curved.Conormal.Layer
end
