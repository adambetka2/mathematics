module

public import JetDimension.HigherJets
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


abbrev Steps (n j : ℕ) := Σ i : Fin j, SymSlotP n (i.val+1)

def key {j : ℕ} (a : Steps n j) : MI n := indices (repT a.2)

abbrev Ambient (q : ℕ) := EuclideanSpace ℝ (Fin q)

def vector (z : Jet n (Fin q) ℝ) (a : MI n) : Ambient q :=
  WithLp.toLp 2 fun r => z r a

def independent (j : ℕ) (z : Jet n (Fin q) ℝ) : Prop :=
  LinearIndependent ℝ (fun i : Steps n j => vector z (key i))

def osculating (j : ℕ) (z : Jet n (Fin q) ℝ) : Submodule ℝ (Ambient q) :=
  Submodule.span ℝ (Set.range fun i : Steps n j => vector z (key i))

def residual (j : ℕ) (z : Jet n (Fin q) ℝ) (a : MI n) : Ambient q :=
  vector z a - (osculating j z).starProjection (vector z a)

def normal (z : Jet n (Fin q) ℝ) (t : Labels n m) : ℝ :=
  mean (components t) fun s =>
    inner ℝ (residual t.1.val z s.1) (residual t.1.val z s.2)

variable {O : Set (Space n)}

def quotientOutput (m k : ℕ) (p x : O) (f : Fin q → O → ℝ) :
    Output n k (Labels n m) := fun y =>
  lift p (fun u => normal (liftAll p f u) y.1) x (coord y.2)

def quotientImage (m q k j : ℕ) (p x : O) : Set (Output n k (Labels n m)) :=
  {y | ∃ f : Fin q → O → ℝ, (∀ r, Smooth p (f r)) ∧
    (∀ t : Labels n m, ContDiffAt ℝ ∞
      (fun u => normal (liftAll p f (retract p u)) t) x.val) ∧
    independent j (liftAll p f x) ∧ quotientOutput m k p x f = y}

def QuotientThreshold : Prop :=
  ∀ n m q : ℕ, 0 < n → 0 < m →
  ∀ O : Set (Space n), IsOpen O → ∀ (p x : O) (k : ℕ),
    let A := (interior (quotientImage m q k 0 p x)).Nonempty
    let B := (interior (quotientImage m q k m p x)).Nonempty
    (count n m ≤ q → A ∧ B) ∧
    ((q+1)*n*m < k → (A ↔ count n m ≤ q) ∧ (B ↔ count n m ≤ q))

end Wave3.JetDimension.Graded
end
