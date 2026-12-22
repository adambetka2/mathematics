module

public import HigherOrderPDE.HigherIsometric.SkipResult

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.HigherIsometric.AllDimensions

def AllPointsOpen (n q : ℕ) : Prop :=
  ∃ (d : ℕ) (S : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
    StrongGeneric n q U ∧
    ∀ X ∈ U,
      (∀ x : R n, jet d X x ∈ S.domain) ∧
      ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
        UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L

def AllPointsOpen29 : Prop := AllPointsOpen 2 9

def AllPointsOpenAbove : Prop :=
  ∀ {n q : ℕ}, 0 < n → qThreshold n < q → AllPointsOpen n q

def IdealAvoids (n q : ℕ) : Prop :=
  ∀ B : Finset (Gromov.Universal.Index n q), B.card ≤ n →
    ∃ f ∈ idealPsi2 n q, f ≠ 0 ∧ Disjoint f.vars B

def HasRegularCover (n q : ℕ) : Prop :=
  ∃ (b : Gromov.Universal.RingX n q) (S : Finset (Gromov.Universal.Index n q))
    (G : Finset (Gromov.Universal.RingX n q)),
    S.Nonempty ∧ b ∈ idealPsi2 n q ∧ Gromov.Curved.Poly.Cover S G b

end HigherOrderPDE.HigherIsometric.AllDimensions
end
