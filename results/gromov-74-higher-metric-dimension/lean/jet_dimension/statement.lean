module
public import higher_order_pde.defs.higher_isometric
public import higher_order_pde.waring.algebra
public import gromov.seed
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section
noncomputable section
namespace Wave3.JetDimension
open Gromov Gromov.Jets HigherOrderPDE HigherOrderPDE.HigherIsometric HigherOrderPDE.Waring
variable {n q : ℕ}

abbrev Rows (n : ℕ) := SymSlotP n 2 ⊕ SymSlotP n 4
abbrev Data (n k : ℕ) := (Rows n × Box n k) → ℝ

/-- Raw derivatives at one point. Multiplication is the iterated Leibniz rule. -/
def gram (z : Jet n (Fin q) ℝ) (I : Fin 4 → Fin n) (a : MI n) : ℝ :=
  ∑ r, times (delta (I 0) (delta (I 1) (z r)))
    (delta (I 2) (delta (I 3) (z r))) a

def rows (z : Jet n (Fin q) ℝ) : Rows n → MI n → ℝ
  | .inl t, a => ∑ r, times (delta (repT t 0) (z r)) (delta (repT t 1) (z r)) a
  | .inr t, a =>
    let I := repT t
    (1 / 3 : ℝ) * (gram z I a + gram z ![I 0,I 2,I 1,I 3] a + gram z ![I 0,I 3,I 1,I 2] a)

def observe (k : ℕ) (z : Jet n (Fin q) ℝ) : Data n k :=
  fun p => rows z p.1 (coord p.2)

/-- Even allowing all formal source jets, nonempty interior in one sufficiently
large box requires at least as many components as independent tensor entries. -/
def Bound : Prop :=
  ∀ n q k : ℕ, (q+1)*n*2 < k →
    (interior (Set.range (observe (n := n) (q := q) k))).Nonempty → qThreshold n ≤ q
end Wave3.JetDimension
