module
public import wave3.jet_dimension.proof
@[expose] public section
noncomputable section
namespace Wave3.Pullbacks
open Gromov Gromov.Jets HigherOrderPDE HigherOrderPDE.Waring
variable {a d n : ℕ}

abbrev Data (n k : ℕ) := (SymSlotP n 2 × Box n k) → ℝ
abbrev Assignment (a d : ℕ) := Fin d → Option (Fin a)

/-- Each coordinate may be unweighted or share a scalar weight with any
number of others. Free weights include squares of smooth functions. -/
def term (w : Jet n (Fin a) ℝ) (u : Option (Fin a)) (b : Scalar n ℝ) : Scalar n ℝ :=
  match u with
  | none => b
  | some i => times (w i) b

def rows (c : Assignment a d) (w : Jet n (Fin a) ℝ) (z : Jet n (Fin d) ℝ)
    (t : SymSlotP n 2) (m : MI n) : ℝ :=
  ∑ r, term w (c r) (times (delta (repT t 0) (z r)) (delta (repT t 1) (z r))) m

def observe (c : Assignment a d) (n k : ℕ)
    (u : Jet n (Fin a) ℝ × Jet n (Fin d) ℝ) : Data n k :=
  fun p => rows c u.1 u.2 p.1 (coord p.2)

def Bound : Prop :=
  ∀ a d n k : ℕ, ∀ c : Assignment a d, (a+d+1)*n*2 < k →
    (interior (Set.range (observe c n k))).Nonempty → symDim n 2 ≤ a+d
end Wave3.Pullbacks
