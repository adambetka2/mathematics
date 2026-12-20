module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
namespace Wave3.Lift
open Function
variable {A : Type} [TopologicalSpace A]
abbrev Fam (A : Type) := A → ℝ → ℝ
def D (f : Fam A) : Fam A := fun a => deriv (f a)
def Diff (f : Fam A) := ∀ a, Differentiable ℝ (f a)
def Jet : ℕ → Fam A → Prop
  | 0,f => Continuous (uncurry f)
  | n+1,f => Continuous (uncurry f) ∧ Diff f ∧ Jet n (D f)
def Smooth (f : Fam A) := ∀ n, Jet n f
structure Speed (u : Fam A) : Prop where
  sm : Smooth u
  pos : ∀ a x, 0 < u a x
  per : ∀ a, Periodic (u a) 1
variable {q : ℕ}
structure Curve (F : Fin q → Fam A) (u : Fam A) : Prop where
  sm : ∀ i, Smooth (F i)
  per : ∀ i a, Periodic (F i a) 1
  metric : ∀ a x, ∑ i, D (F i) a x ^ 2 = u a x ^ 2
  free : ∀ a x, ∃ i j, D (F i) a x * D (D (F j)) a x - D (F j) a x * D (D (F i)) a x ≠ 0

def Transport (A : Type) [TopologicalSpace A] (q : ℕ) : Prop :=
  ∀ (u v : Fam A), Speed u → Speed v → ∀ F : Fin q → Fam A, Curve F u →
    ∃ G : Fin q → Fam A, Curve G v ∧ ∀ a, u a = v a → ∀ i, G i a = F i a
end Wave3.Lift
