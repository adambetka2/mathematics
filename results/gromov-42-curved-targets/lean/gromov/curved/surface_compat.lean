module

public import gromov.curved.surface_connection

@[expose] public section

/-! The scalar curvature of the line equation gives a polynomial multiplier before any specialization. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Derivation ℚ R R} {L : Fin 2 → W →+ W}
    {A : Data R} {e : Triple W} {P : Ideal R}

def curl (D : Fin 2 → Derivation ℚ R R) (t : R) (u : Fin 2 → R) :=
  t * (D 0 (u 1) - D 1 (u 0)) - D 0 t * u 1 + D 1 t * u 0

lemma System.step (H : System D L A e) {w : W} {t : R} {u : Fin 2 → R}
    (h : ∀ i, t • L i w = u i • w) (i j : Fin 2) :
    (t * D i (u j) - D i t * u j + u j * u i) • w = t • t • L i (L j w) := by
  have he := congrArg (L i) (h j)
  rw [H.product,H.product] at he
  have ha := congrArg (t • ·) he
  simp only [smul_add] at ha
  rw [smul_comm t (D i t),h j,smul_comm t (u j),h i] at ha
  rw [show t • t • L i (L j w) = _ from eq_sub_of_add_eq' ha]
  module

lemma System.flat (H : System D L A e) {w : W} {t : R} {u : Fin 2 → R}
    (h : ∀ i, t • L i w = u i • w) : curl D t u • w = 0 := by
  have h0 := H.step h 0 1
  have h1 := H.step h 1 0
  rw [H.commute,← h1,← sub_eq_zero] at h0
  rw [← h0,curl]
  module

lemma rescale (H : System D L A e) (j : Fin 3) :
    curl D (A.b j * A.Δ) (fun i => A.Δ * D i (A.b j) - A.b j * rate D A i) =
      -(A.b j)^2 * obstacle D A := by
  simp only [curl,obstacle,map_sub,Derivation.leibniz,smul_eq_mul,H.commuteD]
  ring

theorem System.compatibility (H : System D L A e) (j : Fin 3) :
    (A.b j)^3 * obstacle D A ∈ kill R e := by
  have h := H.flat (u := fun i => A.Δ * D i (A.b j) - A.b j * rate D A i) (H.transport j)
  rw [rescale H,neg_mul,neg_smul,neg_eq_zero] at h
  intro i
  have he := congrArg (A.b i • ·) h
  rw [smul_zero] at he
  rw [show (A.b j)^3 * obstacle D A = (A.b j^2 * obstacle D A) * A.b j by ring,
    mul_smul,H.prop,smul_comm]
  exact he

end Gromov.Curved.Surface
end
