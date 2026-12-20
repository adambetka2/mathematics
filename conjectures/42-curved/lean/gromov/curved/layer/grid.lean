module

public import gromov.curved.layer.direction

@[expose] public section

/-! Separate the original ring, where the brackets are taken, from the localized ring and the residue field. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block Data nxt prv axial)
variable {R S M K : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M] [Field K]

def blocks (P : R → R → R) (f g : H → R) : Data R :=
  (fun i => P (f (nxt i)) (f (prv i)),fun i j => P (f i) (g j),
    fun i => P (g (nxt i)) (g (prv i)))

def send (p : R →+* S) (U : Data R) : Data S :=
  (p ∘ U.1,fun i j => p (U.2.1 i j),p ∘ U.2.2)

lemma send_axial (p : R →+* S) (U : Data R) (i) :
    axial (send p U).2.1 i = p (axial U.2.1 i) := (map_sub p _ _).symm

lemma send_den (p : R →+* S) (U : Data R) :
    Orbit.den (send p U) = p (Orbit.den U) := by
  simp only [Orbit.den,send_axial,map_sub,map_mul]; rfl

lemma send_num (p : R →+* S) (U : Data R) :
    Orbit.num (send p U) = p (Orbit.num U) := by
  simp only [Orbit.num,send,Function.comp_apply,map_sub,map_mul]

structure Grid (R S M K : Type) [CommRing R] [CommRing S] [AddCommGroup M] [Module S M] [Field K] where
  P : R → R → R
  f : H → R
  g : H → R
  j : R →+* S
  p : S →+* K
  w : S
  x : M
  y : M
  anti : ∀ a b, P a b = -P b a
  zero : ∀ a, P a a = 0
  live : ∀ s, p s ≠ 0 → IsUnit s
  spans : spans S x y
  row : ∀ i, j (f i) • x + j (g i) • y = 0
  vf : ∀ i, p (j (f i)) = 0
  vg : ∀ i, p (j (g i)) = 0
  tie : w * j (Orbit.den (blocks P f g)) = j (Orbit.num (blocks P f g))
  root : Orbit.Root (send (p.comp j) (blocks P f g))

namespace Grid
variable (G : Grid R S M K)

def U := blocks G.P G.f G.g
def A (i) := G.j (G.U.1 i)
def B (i j) := G.j (G.U.2.1 i j)
def C (i) := G.j (G.U.2.2 i)
def D (i) := G.j (axial G.U.2.1 i)
def left (i) := G.j (G.f i) - G.w * G.j (G.g i)
def right (i) := G.j (G.g i)
def top (i) := G.A i + G.w * G.D i + G.w^2 * G.C i
def pulse (j) (z : R) := G.j (G.P (G.f j) z) - G.w * G.j (G.P (G.g j) z)
def cross (i j) := G.pulse i (G.g j)
def nested (i k) :=
  G.pulse k (G.U.1 i) - G.w * G.pulse k (G.P (G.g (nxt i)) (G.f (prv i))) -
    G.w * (G.pulse k (G.U.2.1 (nxt i) (prv i)) - G.w * G.pulse k (G.U.2.2 i))

lemma axial_cross (i) : axial G.cross i = G.D i + 2 * G.w * G.C i := by
  simp only [axial,cross,pulse,D,C,U,blocks,map_sub]
  rw [G.anti (G.g (prv i)) (G.g (nxt i)),map_neg]
  ring

lemma ratio : G.p G.w * Orbit.den (send (G.p.comp G.j) G.U) =
    Orbit.num (send (G.p.comp G.j) G.U) := by
  rw [send_den,send_num,RingHom.comp_apply,RingHom.comp_apply,← map_mul]
  exact congrArg G.p G.tie

lemma vanishes (i) : G.p (G.top i) = 0 := by
  have hh := G.root.2 _ G.ratio i
  simp only [Mixed.quadLine,send_axial] at hh
  simp only [top,map_add,map_mul,map_pow]
  exact hh

lemma aligned : G.top 0 * G.C 1 = G.top 1 * G.C 0 := by
  have hh : G.w * (G.D 0 * G.C 1 - G.D 1 * G.C 0) = G.A 1 * G.C 0 - G.A 0 * G.C 1 := by
    simpa only [Orbit.den,Orbit.num,map_sub,map_mul,D,A,C,U] using G.tie
  unfold top
  linear_combination hh

lemma separate : G.p (axial G.cross 0 * G.C 1 - axial G.cross 1 * G.C 0) ≠ 0 := by
  have hh : axial G.cross 0 * G.C 1 - axial G.cross 1 * G.C 0 = G.j (Orbit.den G.U) := by
    simp only [axial_cross,Orbit.den,map_sub,map_mul,D,C]
    ring
  rw [hh]
  have ht := G.root.1
  rw [send_den] at ht
  exact ht

def frame : Frame S M K where
  p := G.p
  f := G.left
  g := G.right
  x := G.x
  y := G.y + G.w • G.x
  a := G.top
  b := G.cross
  c := G.C
  t := G.nested
  live := G.live
  spans := by
    intro z
    obtain ⟨a,b,he⟩ := G.spans z
    refine ⟨a-b*G.w,b,?_⟩
    rw [he]; module
  row := by
    intro i
    rw [← G.row i]
    unfold left right
    module
  vf := by intro i; simp [left,G.vf,G.vg]
  vg := G.vg
  va := G.vanishes
  tie := G.aligned
  sep := G.separate

end Grid

end Gromov.Curved.Conormal.Layer
end
