module

public import gromov.curved.surface_rows

@[expose] public section

/-! Scalar connection on the line left by the two normal rows, with every denominator retained. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Derivation ℚ R R} {L : Fin 2 → W →+ W}
    {A : Data R} {e : Triple W} {P : Ideal R}

def divergence (D : Fin 2 → Derivation ℚ R R) (A : Data R) : Fin 2 → R :=
  ![D 0 (A.b 0) + D 1 (A.b 1) + eval A.a A.b,
    D 0 (A.b 1) + D 1 (A.b 2) + eval A.t A.b]

def rot (b : Triple R) (g : Fin 2 → R) : Fin 2 → R :=
  ![b 2 * g 0 - b 1 * g 1, b 0 * g 1 - b 1 * g 0]

def rate (D : Fin 2 → Derivation ℚ R R) (A : Data R) := rot A.b (divergence D A)

def obstacle (D : Fin 2 → Derivation ℚ R R) (A : Data R) :=
  let r := rate D A
  A.Δ * (D 0 (r 1) - D 1 (r 0)) - r 1 * D 0 A.Δ + r 0 * D 1 A.Δ

lemma System.carries (H : System D L A e) (j : Fin 3) (a : Triple R) :
    A.b j • eval a e = eval a A.b • e j := by
  simp only [eval,smul_add,smul_eq_mul,add_smul,mul_smul]
  rw [smul_comm (A.b j) (a 0),smul_comm (A.b j) (a 1),smul_comm (A.b j) (a 2),
    H.prop j 0,H.prop j 1,H.prop j 2]

lemma System.move (H : System D L A e) (j : Fin 3) (d : Fin 2) (i : Fin 3) :
    A.b j • L d (e i) =
      D d (A.b i) • e j + A.b i • L d (e j) - D d (A.b j) • e i := by
  have he := congrArg (L d) (H.prop j i)
  rw [H.product,H.product,add_comm] at he
  exact eq_sub_of_add_eq he

lemma System.transport (H : System D L A e) (j : Fin 3) (d : Fin 2) :
    (A.b j * A.Δ) • L d (e j) =
      (A.Δ * D d (A.b j) - A.b j * rate D A d) • e j := by
  have h := congrArg (A.b j • ·) H.left
  have k := congrArg (A.b j • ·) H.right
  simp only [smul_add,H.carries,smul_zero] at h k
  rw [H.move j 0 0,H.move j 1 1] at h
  rw [H.move j 0 1,H.move j 1 2] at k
  have h' := congrArg (A.b j • ·) h
  have k' := congrArg (A.b j • ·) k
  simp only [smul_add,smul_sub,smul_zero] at h' k'
  have hk (r : R) (l : Fin 3) : A.b j • r • e l = r • A.b l • e j := by
    rw [smul_comm,H.prop]
  rw [hk _ 0,hk _ 1] at h'
  rw [hk _ 1,hk _ 2] at k'
  have step (x y : W) (hx : x = 0) (hy : y = 0) (s t : R) : s • x - t • y = 0 :=
    by rw [hx,hy,smul_zero,smul_zero,sub_zero]
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hd with rfl|rfl
  · rw [← sub_eq_zero,← step _ _ h' k' (A.b 2) (A.b 1)]
    simp only [rate,rot,divergence,Data.Δ,disc,Matrix.cons_val_zero,Matrix.cons_val_one]
    module
  · rw [← sub_eq_zero,← step _ _ k' h' (A.b 0) (A.b 1)]
    simp only [rate,rot,divergence,Data.Δ,disc,Matrix.cons_val_zero,Matrix.cons_val_one]
    module

end Gromov.Curved.Surface
end
