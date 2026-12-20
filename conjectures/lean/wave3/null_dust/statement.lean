module
public import wave3.free_tori.modulation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace Wave3.Dust
open Wave3.FreeTori
open scoped ContDiff

abbrev I := Fin 3
abbrev X := Space I
abbrev Field := X → ℝ
abbrev Smooth (u : Field) := ContDiff ℝ ∞ u
abbrev Slot := I ⊕ I × I
abbrev Coeff := Slot → Field

/-- Scalar Laplace-type principal and drift terms in coordinates. -/
def jet (u : Field) : Slot → Field
  | .inl i => D u i
  | .inr (i,j) => H u i j

def lap (A : Coeff) (u : Field) (x : X) := ∑ s, A s x * jet u s x

def principal (v : Field) : Slot → Field
  | .inl _ => 0
  | .inr (i,j) => D v i * D v j

def energy (A : Coeff) (v : Field) (x : X) := ∑ s, A s x * principal v s x

/-- One spatial phase. A phase shift of −π/2 converts cosine to sine. -/
structure Mode where
  phase : Field
  offset : ℝ
  source : Field

def Regular (A : Coeff) (m : Mode) : Prop :=
  Smooth m.phase ∧ Smooth m.source ∧ ∀ x, energy A m.phase x ≠ 0

def angle (m : Mode) (l : ℝ) (x : X) := m.phase x / l + m.offset

def forcing (m : Mode) (l : ℝ) (x : X) := m.source x * Real.cos (angle m l x)

/-- Two oscillatory orders in the conformal ansatz of Touati, Appendix B.
The principal equation and first transport correction are solved together.
The residual majorant is uniform in wavelength and locally bounded in space. -/
def Parametrix (A : Coeff) {J : Type} [Fintype J] (m : J → Mode) : Prop :=
  ∃ (a b : J → Field) (C : Field), (∀ j, Smooth (a j) ∧ Smooth (b j)) ∧ Continuous C ∧
    ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ x : X,
      |lap A (fun y => ∑ j, (l^2 * (a j y * Real.cos (angle (m j) l y)) +
        l^3 * (b j y * Real.sin (angle (m j) l y)))) x -
        ∑ j, forcing (m j) l x| ≤ l^2 * C x

def OscillatoryRepair : Prop :=
  ∀ (A : Coeff), (∀ s, Smooth (A s)) →
    ∀ {J : Type} [Fintype J] (m : J → Mode), (∀ j, Regular A (m j)) → Parametrix A m

end Wave3.Dust
