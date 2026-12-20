module
public import wave3.weighted_pullbacks.statement
public import higher_order_pde.engine.spencer_bound

@[expose] public section
noncomputable section
namespace Wave3.Mixed
open Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks
variable {n a b d : ℕ} {O : Set (Space n)}

def assign (a b : ℕ) : Assignment a (a+b) :=
  Fin.addCases (fun i => some i) (fun _ => none)

def JetBound : Prop := ∀ n a b k : ℕ, (2*a+b+1)*n*2 < k →
  (interior (Set.range (observe (assign a b) n k))).Nonempty → symDim n 2 ≤ 2*a+b

abbrev Vars (a d : ℕ) := Fin a ⊕ Fin d

def weight (w : Fin a → O → ℝ) : Option (Fin a) → O → ℝ
  | none => fun _ => 1
  | some i => w i

def change (v : Vars a d → O → ℝ) : Option (Fin a) → O → ℝ
  | none => fun _ => 0
  | some i => v (.inl i)

/-- First variation of Σ wᵣ dzᵣ², with fixed ordinary weights equal to one. -/
def linear (p : O) (c : Assignment a d) (w : Fin a → O → ℝ) (z : Fin d → O → ℝ)
    (v : Vars a d → O → ℝ) (x : O) (i j : Fin n) : ℝ :=
  ∑ r, (partialD p i (z r) x * partialD p j (z r) x * change v (c r) x +
    (weight w (c r) x * partialD p j (z r) x * partialD p i (v (.inr r)) x +
     weight w (c r) x * partialD p i (z r) x * partialD p j (v (.inr r)) x))

def Inverse (p : O) (c : Assignment a d) (w : Fin a → O → ℝ) (z : Fin d → O → ℝ) : Prop :=
  ∃ R : Vars a d → List (ChartTerm p (SymSlotP n 2)),
    ∀ h : SymSlotP n 2 → O → ℝ, (∀ t, Smooth p (h t)) → ∀ x t,
      linear p c w z (fun s => evalRow p (R s) h) x (repT t 0) (repT t 1) = h t x

def Strict : Prop := ∀ n a b : ℕ, 0 < n → ∀ (O : Set (Space n)), IsOpen O →
  ∀ (p : O) (w : Fin a → O → ℝ) (z : Fin (a+b) → O → ℝ),
    (∀ i, Smooth p (w i)) → (∀ r, Smooth p (z r)) →
    Inverse p (assign a b) w z → symDim n 2 < 2*a+b
end Wave3.Mixed
