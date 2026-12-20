module

public import gromov.curved.minor_improved
public import Mathlib.Tactic.Module

@[expose] public section

/-! Four normalized adjoint rows on a surface. The two normal rows constrain three density entries. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

abbrev Triple (E : Type*) := Fin 3 → E

structure Data (R : Type*) where
  a : Triple R
  t : Triple R
  u : Triple R
  v : Triple R

def cross (u v : Triple R) : Triple R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def eval (u : Triple R) (e : Triple W) := u 0 • e 0 + u 1 • e 1 + u 2 • e 2

def Data.b (A : Data R) := cross A.u A.v

def disc (b : Triple R) := b 0 * b 2 - b 1 * b 1

def Data.Δ (A : Data R) := disc A.b

structure System (D : Fin 2 → Derivation ℚ R R) (L : Fin 2 → W →+ W)
    (A : Data R) (e : Triple W) : Prop where
  product : ∀ i r w, L i (r • w) = D i r • w + r • L i w
  commute : ∀ w, L 0 (L 1 w) = L 1 (L 0 w)
  commuteD : ∀ r, D 0 (D 1 r) = D 1 (D 0 r)
  left : L 0 (e 0) + L 1 (e 1) + eval A.a e = 0
  right : L 0 (e 1) + L 1 (e 2) + eval A.t e = 0
  up : eval A.u e = 0
  down : eval A.v e = 0

def kill (R : Type*) [CommRing R] [Module R W] (e : Triple W) : Ideal R where
  carrier := {r | ∀ i, r • e i = 0}
  add_mem' := fun {a b} ha hb i => by rw [add_smul,ha,hb,add_zero]
  zero_mem' := fun i => zero_smul _ _
  smul_mem' := fun a b hb i => by rw [smul_eq_mul,mul_smul,hb,smul_zero]

variable {D : Fin 2 → Derivation ℚ R R} {L : Fin 2 → W →+ W}
    {A : Data R} {e : Triple W} {P : Ideal R}

omit [Algebra ℚ R] in
lemma parallel (u v : Triple R) (e : Triple W) (hu : eval u e = 0) (hv : eval v e = 0)
    (i j : Fin 3) : cross u v i • e j = cross u v j • e i := by
  have H (k : Fin 3) : v k • eval u e - u k • eval v e = 0 := by
    rw [hu,hv,smul_zero,smul_zero,sub_zero]
  have h01 : cross u v 0 • e 1 - cross u v 1 • e 0 = 0 := by
    rw [← H 2]
    simp [cross,eval]
    module
  have h02 : cross u v 0 • e 2 - cross u v 2 • e 0 = 0 := by
    rw [← (show -(v 1 • eval u e - u 1 • eval v e) = 0 by rw [H,neg_zero])]
    simp [cross,eval]
    module
  have h12 : cross u v 1 • e 2 - cross u v 2 • e 1 = 0 := by
    rw [← H 0]
    simp [cross,eval]
    module
  have h1 := sub_eq_zero.mp h01
  have h2 := sub_eq_zero.mp h02
  have h3 := sub_eq_zero.mp h12
  fin_cases i <;> fin_cases j <;> first | rfl | exact h1 | exact h2 | exact h3 | exact h1.symm | exact h2.symm | exact h3.symm

lemma System.prop (H : System D L A e) (i j : Fin 3) :
    A.b i • e j = A.b j • e i :=
  parallel _ _ _ H.up H.down _ _

end Gromov.Curved.Surface
end
