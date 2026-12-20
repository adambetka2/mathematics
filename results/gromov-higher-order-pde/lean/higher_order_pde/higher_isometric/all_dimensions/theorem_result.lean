module

public import higher_order_pde.higher_isometric.all_dimensions.avoid
public import gromov.curved.certificate

@[expose] public section

/-!
Main global strong Whitney openness theorems for Gromov 73–74 (`l = 2`) higher isometric
immersions `Ψ₂(f) = (g(f), K⁺(f))`, removing the fixed-point restriction simultaneously for
all points `x ∈ ℝⁿ` and all compact pairs `K ⊆ interior L`:

1. `hasRegularCover_above` / `hasRegularCover_two_nine`: constructs an explicit universal
   multiplier `b ∈ idealPsi2 n q` (a finite sum of squares of avoiding multipliers from
   `idealAvoids_above`) carrying a finite regular codimension-`(n + 1)` cover
   `Gromov.Curved.Poly.Cover S G b` of its real failure locus `{p | p b = 0}`.
2. `allPointsOpen_above` / `allPointsOpen_two_nine`: compiles that cover via
   `higher_isometric_global_openness_of_cover` into ONE common finite order `d`, ONE smooth
   `GenMachine (psi2Op n q) d`, and ONE strong Whitney-open dense set `U ⊆ C^∞(ℝⁿ, ℝ^q)`
   covering every point `x : R n` and every compact pair `K ⊆ interior L` simultaneously
   for the same `X ∈ U`.
-/

set_option autoImplicit false
noncomputable section

open Gromov.Curved.Poly
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.AllDimensions

/-- **Finite Regular Codimension-`(n + 1)` Cover Theorem above threshold**:
for every `n ≥ 1` and `q > qThreshold n = s_{n,2} + s_{n,4}`, there exists an actual
multiplier `b ∈ idealPsi2 n q` together with a finite regular codimension-`(n + 1)` cover
`Gromov.Curved.Poly.Cover S G b` of its failure set `{p | p b = 0}`. -/
theorem hasRegularCover_above {n q : ℕ} (hn : 0 < n) (hq : qThreshold n < q) :
    HasRegularCover n q := by
  have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  obtain ⟨b, hb_mem, S, G, hS_ne, _, hcov⟩ :=
    Gromov.Curved.Poly.certificate_of hq_pos (idealPsi2 n q) (idealAvoids_above hn hq)
  exact ⟨b, S, G, hS_ne, hb_mem, hcov⟩

/-- First above-threshold case `n = 2, q = 9`: finite regular codimension-3 cover of `idealPsi2 2 9`. -/
theorem hasRegularCover_two_nine : HasRegularCover 2 9 :=
  hasRegularCover_above (by omega : 0 < 2) (by decide : qThreshold 2 < 9)

/-- **Main All-Points Global Strong Whitney Openness Theorem (General `n ≥ 1`, `q > qThreshold n`)**:
removes the fixed-point restriction for Gromov 73–74 (`l = 2`, `Ψ₂`). -/
theorem allPointsOpen_above : AllPointsOpenAbove := by
  intro n q hn hq
  obtain ⟨b, S, G, hS_ne, hb_mem, hcov⟩ := hasRegularCover_above hn hq
  exact higher_isometric_global_openness_of_cover hS_ne hb_mem hcov

/-- **Main All-Points Global Strong Whitney Openness Theorem (`n = 2, q = 9`)**:
first above-threshold case `qThreshold 2 = 3 + 5 = 8 < 9`, removing the fixed-point restriction on `ℝ²`. -/
theorem allPointsOpen_two_nine : AllPointsOpen29 :=
  allPointsOpen_above (by omega : 0 < 2) (by decide : qThreshold 2 < 9)

end HigherOrderPDE.HigherIsometric.AllDimensions
end
