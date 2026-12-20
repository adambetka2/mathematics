module
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import wave3.representation_topology.proof
@[expose] public section
noncomputable section
namespace Wave3.Width
abbrev V := Fin 5 → ℝ
def Cubic (A C : V) (t : ℝ) := ∑ i, (A i + t * C i)^3

/-- At fixed x, a reparametrized affine line has horizontal differential
A+tC modulo the vertical direction B. The mixed cubic must vanish. -/
def RuledObstruction : Prop :=
  ∀ A B C : V, (∀ i, B i = 0 → C i = 0) →
    (∀ t s : ℝ, ∑ i, B i * (A i + t*C i + s*B i)^2 = 0) →
    ∃ t, HasDerivAt (Cubic A C) 0 t

open scoped ContDiff
def Five : Prop := ∃ H : (ℝ × ℝ) → V, ContDiff ℝ ∞ H ∧
  ∀ x y u v : ℝ, ∑ i, (fderiv ℝ H (x,y) (u,v) i)^3 = y*u^3
end Wave3.Width
