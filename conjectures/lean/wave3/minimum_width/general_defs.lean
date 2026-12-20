module
public import wave3.minimum_width.curves
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
namespace Wave3.Width.General
open HigherOrderPDE.Waring.Cone (Plane e v)
open scoped ContDiff

def A (H : Plane → V) (z : Plane) := fderiv ℝ H z e
def B (H : Plane → V) (z : Plane) := fderiv ℝ H z v
def C (H : Plane → V) (z : Plane) := fderiv ℝ (B H) z v
def P (w : V) := ∑ i, (w i)^3
def T (w u r : V) := ∑ i, w i * u i * r i

/-- All vertical velocity and acceleration combinations are null. -/
def NullPlane (H : Plane → V) : Prop :=
  ∀ z (r s : ℝ), P (r • B H z + s • C H z) = 0

def Obstruction : Prop :=
  ∀ H : Plane → V, ContDiff ℝ ∞ H → Realizes H → ¬ NullPlane H

def Quadratic : Prop :=
  ∀ (D E F : ℝ → V), ContDiff ℝ ∞ D → ContDiff ℝ ∞ E → ContDiff ℝ ∞ F →
    ¬ Realizes (fun z => D z.1 + z.2 • E z.1 + z.2^2 • F z.1)
end Wave3.Width.General
