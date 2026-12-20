module
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval
variable (D : Type) [TopologicalSpace D]

/-- A disk with four pairs of oppositely traversed edges. The frame
transition rotates through an increasing net angle on each first edge. -/
structure Octagon where
  vertex : Fin 8 → D
  edge : Fin 8 → C(I, D)
  start : ∀ i, edge i 0 = vertex i
  finish : ∀ i, edge i 1 = vertex (i+1)
  angle : Fin 4 → C(I, ℝ)
  turn : ∀ i, angle i 0 < angle i 1

variable {D}
structure Form (D : Type) [TopologicalSpace D] where
  a : C(D, ℝ)
  b : C(D, ℝ)
  c : C(D, ℝ)

def Form.det (B : Form D) (x : D) := B.a x * B.c x - B.b x ^ 2

/-- B at the source equals the pullback of B at the paired point. -/
def Matches (B : Form D) (x y : D) (θ : ℝ) : Prop :=
  let u := Real.cos θ
  let v := Real.sin θ
  B.a x = B.a y*u^2 + 2*B.b y*u*v + B.c y*v^2 ∧
  B.b x = (B.c y-B.a y)*u*v + B.b y*(u^2-v^2) ∧
  B.c x = B.a y*v^2 - 2*B.b y*u*v + B.c y*u^2

/-- Necessary second fundamental form data in the oriented normal
frame starting at the elliptic normal. We only need gluing for B. -/
def EllipticData (P : Octagon D) : Prop :=
  ∃ A B : Form D, (∀ x, A.a x > 0 ∧ A.det x > 0) ∧
    (∀ x, A.det x + B.det x = -1) ∧
    ∀ (i : Fin 4) (t : I), Matches B (P.edge (Fin.castAdd 4 i) t)
      (P.edge (Fin.natAdd 4 i) (unitInterval.symm t)) (P.angle i t)
end Wave3.Elliptic
