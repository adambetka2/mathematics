module

public import higher_order_pde.higher_isometric.skip_result

@[expose] public section

/-!
Exact target propositions for all-points global strong Whitney openness of the
Gromov 73–74 (`l = 2`) higher isometric immersion operator
`Ψ₂(f) = (g(f), K⁺(f)) : C^∞(ℝⁿ, ℝ^q) → C^∞(ℝⁿ, Mat n × TenP n 4)`:

- `AllPointsOpen n q`: there exist ONE common finite jet order `d : ℕ`, ONE smooth
  right-inverse machine `S : GenMachine (psi2Op n q) d`, and ONE strong Whitney-open
  dense subset `U ⊆ C^∞(ℝⁿ, ℝ^q)` (`StrongGeneric n q U`) on ALL of `ℝⁿ` such that
  for EVERY `X ∈ U`:
  1. EVERY point `x : R n` satisfies `jet d X x ∈ S.domain`, and
  2. EVERY compact pair `K ⊆ interior L` admits `UniformCompactOpen Psi2 ValidTarget2 X K L`.
- `AllPointsOpen29`: the first above-threshold case `n = 2, q = 9` (`qThreshold 2 = 3 + 5 = 8 < 9`).
- `AllPointsOpenAbove`: all `n ≥ 1` and all `q > qThreshold n = s_{n,2} + s_{n,4}`.

This file contains definitions and statement propositions only. All definitions are
audited independently in `statement_audit.lean` before any main theorems are proved.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.HigherIsometric.AllDimensions

/-- All-points global strong Whitney openness for Gromov 73–74 (`l = 2`, `Ψ₂`):
a single finite order `d`, a single smooth `GenMachine (psi2Op n q) d`, and a single
strong Whitney-open dense set `U ⊆ C^∞(ℝⁿ, ℝ^q)` covering EVERY point `x : R n`
and EVERY compact pair `K ⊆ interior L` simultaneously for the same `X ∈ U`. -/
def AllPointsOpen (n q : ℕ) : Prop :=
  ∃ (d : ℕ) (S : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
    StrongGeneric n q U ∧
    ∀ X ∈ U,
      (∀ x : R n, jet d X x ∈ S.domain) ∧
      ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
        UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L

/-- First above-threshold case `n = 2, q = 9` (`qThreshold 2 = s_{2,2} + s_{2,4} = 3 + 5 = 8 < 9`). -/
def AllPointsOpen29 : Prop := AllPointsOpen 2 9

/-- General all-points openness statement for all `n ≥ 1` and all `q > qThreshold n`. -/
def AllPointsOpenAbove : Prop :=
  ∀ {n q : ℕ}, 0 < n → qThreshold n < q → AllPointsOpen n q

/-- Auxiliary algebraic avoidance statement for `idealPsi2 n q`:
every set `B` of at most `n` jet coordinates is avoided by a nonzero polynomial
multiplier in `idealPsi2 n q`. -/
def IdealAvoids (n q : ℕ) : Prop :=
  ∀ B : Finset (Gromov.Universal.Index n q), B.card ≤ n →
    ∃ f ∈ idealPsi2 n q, f ≠ 0 ∧ Disjoint f.vars B

/-- Auxiliary finite regular codimension-`(n + 1)` cover statement for `idealPsi2 n q`:
there exists a multiplier `b ∈ idealPsi2 n q` whose real zero locus admits a finite
regular codimension-`(n + 1)` cover `Gromov.Curved.Poly.Cover S G b`. -/
def HasRegularCover (n q : ℕ) : Prop :=
  ∃ (b : Gromov.Universal.RingX n q) (S : Finset (Gromov.Universal.Index n q))
    (G : Finset (Gromov.Universal.RingX n q)),
    S.Nonempty ∧ b ∈ idealPsi2 n q ∧ Gromov.Curved.Poly.Cover S G b

end HigherOrderPDE.HigherIsometric.AllDimensions
end
