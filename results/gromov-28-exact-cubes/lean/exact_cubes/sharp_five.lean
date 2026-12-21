module

public import exact_cubes.proof
public import minimum_width.global_five

@[expose] public section

/-!
# Sharp Noncompact Exact-Cubes Bound `5(S_3 + n)` for Gromov 28

Using the global smooth 5-component cubic realization `Wave3.Width.five` of `y (dx)^3` on `ℝ²`
(proved in Gromov 44, `minimum_width.global_five`), we eliminate the compact-support factor of `6`
and prove `CubicBound M (5 * (symDim n 3 + n))` for **ALL** smooth manifolds `M` (including
noncompact second-countable Hausdorff smooth `n`-manifolds), matching the compact bound `5(S_3 + n)`!
-/

set_option autoImplicit false
noncomputable section

namespace Wave3.Waring

open HigherOrderPDE Gromov.Targets Wave3.Global
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  [IsManifold 𝓘(ℝ, R n) ∞ M] [T2Space M] [SecondCountableTopology M]

local notation "I" => 𝓘(ℝ, R n)

omit [IsManifold 𝓘(ℝ, R n) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- Every smooth weighted exact cube `a(x) (dz)^3` on ANY smooth manifold `M` (compact or noncompact)
decomposes into **5** global exact cubes via `Wave3.Width.five`. -/
theorem general_cost_cubic_five {z a : M → ℝ}
    (hz : ContMDiff I 𝓘(ℝ) ∞ z) (ha : ContMDiff I 𝓘(ℝ) ∞ a) :
    Decomposes 3 5 (fun w : TM I M => a w.1 * d I z w ^ 3) := by
  obtain ⟨H, hh, he⟩ := Wave3.Width.five
  simpa only [one_pow, one_mul] using transfer (p := 3) hz ha 1 H
    (fun _ => hh.contDiffAt) (fun x v => he (z x) (a x) v.1 v.2)

/-- **Sharp General (Noncompact) Exact-Cubes Upper Bound (`5(S_3 + n)`):**
Improves `cubes_general` from `6 * (symDim n 3 + n)` down to `5 * (symDim n 3 + n)` for EVERY
second-countable Hausdorff smooth `n`-manifold `M` (`n ≥ 1`), with no compactness assumption! -/
theorem cubes_general_five (hn : 0 < n) :
    CubicBound (n := n) M (5 * (symDim n 3 + n)) := by
  obtain ⟨z, hz, hs⟩ := spanning (M := M) hn 3
  intro g hg
  obtain ⟨c, hc, he⟩ := coefficients hn (by decide : 2 ≤ 3) hz hs hg
  exact assemble (a := fun i w => c i w.1 * d I (z i) w ^ 3)
    (fun i => general_cost_cubic_five (hz i) (hc i)) he

end Wave3.Waring
