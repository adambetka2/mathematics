module

public import gromov.curved.layer.clear_result

@[expose] public section

/-! A centered frame for two surviving generators. The three minor flows retain the derivative of the center and the unknown lower layers. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial)
variable {R M K : Type} [CommRing R] [AddCommGroup M] [Module R M] [Field K]

def dot (a : H → R) (v : H → M) := a 0 • v 0 + a 1 • v 1 + a 2 • v 2
def pin (l j : H) (v : M) := if j = l then v else 0
def turn (B : Block R) (l j : H) (v : H → M) :=
  B (nxt l) j • v (prv l) - B (prv l) j • v (nxt l)
def across (B : Block R) (l j : H) (v : H → M) :=
  B j (nxt l) • v (prv l) - B j (prv l) • v (nxt l)

structure Frame (R M K : Type) [CommRing R] [AddCommGroup M] [Module R M] [Field K] where
  p : R →+* K
  f : H → R
  g : H → R
  x : M
  y : M
  a : H → R
  b : Block R
  c : H → R
  t : Block R
  live : ∀ s, p s ≠ 0 → IsUnit s
  spans : spans R x y
  row : ∀ i, f i • x + g i • y = 0
  vf : ∀ i, p (f i) = 0
  vg : ∀ i, p (g i) = 0
  va : ∀ i, p (a i) = 0
  tie : a 0 * c 1 = a 1 * c 0
  sep : p (axial b 0 * c 1 - axial b 1 * c 0) ≠ 0

namespace Frame

variable (F : Frame R M K)

def d := axial F.b
def G (i : H) := F.g i • F.x
def V (i : H) := -(F.g i • F.y)
def U (i : H) := -(F.f i • F.y)
def A (i j : H) := F.a i • F.G j
def Q (i j : H) := F.g i • F.G j

lemma middle (i : H) : F.f i • F.x = F.V i := eq_neg_of_add_eq_zero_left (F.row i)

lemma exchange (i j : H) (v : M) : F.f i • F.g j • v = F.g i • F.f j • v := by
  obtain ⟨s,t,rfl⟩ := F.spans v
  have hx : F.f i • F.g j • F.x = F.g i • F.f j • F.x := by
    rw [smul_comm (F.f i),F.middle,F.middle,V,V,smul_neg,smul_neg,smul_comm]
  have hy : F.f i • F.g j • F.y = F.g i • F.f j • F.y := by
    rw [show F.g j • F.y = -(F.f j • F.x) from eq_neg_of_add_eq_zero_right (F.row j),
      smul_comm (F.g i),show F.g i • F.y = -(F.f i • F.x) from eq_neg_of_add_eq_zero_right (F.row i),
      smul_neg,smul_neg,smul_comm]
  simp only [smul_add,smul_comm (F.g j) s,smul_comm (F.g j) t,smul_comm (F.f j) s,smul_comm (F.f j) t,
    smul_comm (F.g i) s,smul_comm (F.g i) t,smul_comm (F.f i) s,smul_comm (F.f i) t,hx,hy]

structure Motion (l : H) where
  L : Flow R M
  r : R
  s : Block R
  dr : H → R
  er : H → R
  h : M
  k : M
  fixed : ∀ z, F.p (L.rate z) = 0
  ratio : r = dr (nxt l) * F.g (prv l) - dr (prv l) * F.g (nxt l) +
    (er (nxt l) * F.f (prv l) - er (prv l) * F.f (nxt l))
  dg : ∀ j, L.rate (F.g j) =
    turn F.b l j F.g + pin l j (dot F.c F.f) - F.c l * F.f j
  df : ∀ j, L.rate (F.f j) =
    F.a l * F.g j - pin l j (dot F.a F.g) + across F.b l j F.f - r * F.g j
  da : ∀ i, L.rate (F.a i) = across F.t l i F.g + across s l i F.f + F.d i*r
  dx : L.map F.x = F.c l • F.y - (F.g (prv l) • h - F.g (nxt l) • k)
  dy : L.map F.y = -(F.a l • F.x) + F.d l • F.y + r • F.x -
    (F.f (nxt l) • k - F.f (prv l) • h)

end Frame

end Gromov.Curved.Conormal.Layer
end
