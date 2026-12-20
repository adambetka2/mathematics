module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
@[expose] public section
noncomputable section
namespace Wave3.Warp
open Real Function
open scoped ContDiff
abbrev P := 2 * Real.pi
structure Speed where
  f : ℝ → ℝ
  pos : ∀ t, 0 < f t
  smooth : ContDiff ℝ ω f
  per : Periodic f P
abbrev X (m : ℕ) := ℝ × (Fin m → ℝ)
variable {m : ℕ}
def Translates (x y : X m) :=
  (∃ k : ℤ, y.1 = x.1 + k*P) ∧ ∀ i, ∃ k : ℤ, y.2 i = x.2 i + k*P
def energy (F : X m → ℝ × ℝ) (x v : X m) :=
  (deriv (fun s : ℝ => (F (x + s • v)).1) 0)^2 +
  (deriv (fun s : ℝ => (F (x + s • v)).2) 0)^2

def Warped (a : Speed) (f : Fin m → Speed) : Prop :=
  ∃ F : Option (Fin m) → X m → ℝ × ℝ,
    (∀ i, ContDiff ℝ ω (F i)) ∧ (∀ x y, Translates x y → ∀ i, F i y = F i x) ∧
    ∀ x v, (∑ i, energy (F i) x v) =
      (a.f x.1 * v.1)^2 + ∑ i, ((f i).f x.1 * v.2 i)^2
end Wave3.Warp
