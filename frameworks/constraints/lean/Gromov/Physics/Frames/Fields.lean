module

public import Gromov.Physics.Moments.Evaluate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Frames
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors

abbrev Field (E : Type) := ℝ → Vec 3 → E

structure Expansion where
  n0 : ℝ → ℝ
  v0 : ℝ → Vec 3
  n1 : Field ℝ
  v1 : Field (Vec 3)
  n2 : Field ℝ
  v2 : Field (Vec 3)
  n3 : Field ℝ
  v3 : Field (Vec 3)
  n4 : Field ℝ
  v4 : Field (Vec 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Smooth (f : Field E) : Prop := ContDiff ℝ ∞ (fun w : ℝ × Vec 3 => f w.1 w.2)
theorem Smooth.at_t {f : Field E} (h : Smooth f) (t : ℝ) : ContDiff ℝ ∞ (f t) :=
  ContDiff.comp (f := fun x => (t,x)) h (by fun_prop)

structure Regular (F : Expansion) : Prop where
  n0 : ContDiff ℝ ∞ F.n0
  v0 : ContDiff ℝ ∞ F.v0
  n1 : Smooth F.n1
  v1 : Smooth F.v1
  n2 : Smooth F.n2
  v2 : Smooth F.v2
  n3 : Smooth F.n3
  v3 : Smooth F.v3
  n4 : Smooth F.n4
  v4 : Smooth F.v4

def N (F : Expansion) (t r : ℝ) (x : Vec 3) : ℝ :=
  F.n0 t + r * (F.n1 t x + r * (F.n2 t x + r * (F.n3 t x + r * F.n4 t x)))

def V (F : Expansion) (t r : ℝ) (x : Vec 3) : Vec 3 :=
  F.v0 t + r • (F.v1 t x + r • (F.v2 t x + r • (F.v3 t x + r • F.v4 t x)))

variable {F : Expansion}

theorem Regular.lapse (h : Regular F) (t r : ℝ) : ContDiff ℝ ∞ (N F t r) := by
  have h₁ := h.n1.at_t t
  have h₂ := h.n2.at_t t
  have h₃ := h.n3.at_t t
  have h₄ := h.n4.at_t t
  unfold N
  fun_prop

theorem Regular.shift (h : Regular F) (t r : ℝ) : ContDiff ℝ ∞ (V F t r) := by
  have h₁ := h.v1.at_t t
  have h₂ := h.v2.at_t t
  have h₃ := h.v3.at_t t
  have h₄ := h.v4.at_t t
  unfold V
  fun_prop

def Represents (F : Expansion) (i : Fin 10) : Prop :=
  ∀ s t : ℝ, ∀ (x : Vec 3) (a : ℝ) (b : Vec 3),
    s^2 * (a * N F t (s^2) x + euclInner b (V F t (s^2) x)) =
      Projected.Dipole.polynomial (raw (Moments.atPoint x a b)) i s t

def pairing (F : Expansion) (t r : ℝ) := Sensors.measure (N F t r) (V F t r)

theorem matches_field {i : Fin 10} (h : Regular F) (hp : Represents F i) (s t : ℝ) (z : Y) :
    s^2 * pairing F t (s^2) z = Projected.Dipole.polynomial (raw (Moments.table z)) i s t :=
  Moments.pointwise (h.lapse t _).continuous (h.shift t _).continuous _ s t (hp s t) z

end Gromov.Physics.Frames
