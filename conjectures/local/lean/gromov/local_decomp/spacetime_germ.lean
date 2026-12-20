module

public import gromov.local_decomp.spacetime_germ.statement
public import gromov.local_decomp.spacetime_germ.immersion
public import gromov.local_decomp.spacetime_germ.upper_bound
public import gromov.local_decomp.spacetime_germ.lower_bound
public import gromov.local_decomp.spacetime_germ.machine

@[expose] public section

/-!
# Explicit Regular Flat Lorentzian 4-Metric Germ (`ℝ^{3,1} → ℝ^{10,1}`)

Entry point `Gromov.LocalDecomp.SpacetimeGerm` exporting:
- `spacetimeMap : R 4 → R 11`: the explicit 7-step null-cone immersion (`cov1`–`cov7` in
  time-first signature, permuted to Lean's time-last convention).
- `contDiff_spacetimeMap` and `spacetimeMap_isometry`: smoothness and global flat Lorentzian
  isometry `pseudoPhi 10 1 spacetimeMap x = pseudoFlatMatrix 3 1`.
- `exists_U_good_mapStep7_zero`: kernel-verified mod-19 rank (`5364 ≤ M_19.rank`,
  `119 ≤ (I8_mat B0_19).rank`, nonvanishing cubic minor `w_19 3`) lifted through `ℤ[1/6]` to `ℝ`.
- `mapStep7_machine` and `spacetimeMap_machine`: smooth Euclidean `Gromov.Nash.Machine 4 11 26`
  covering an open jet neighborhood of `jet 26 mapStep7 0` and `jet 26 spacetimeMap 0`.
- `explicitSpacetimeGerm : ExplicitSpacetimeGerm`.
- `spacetimeFlatGerm : SpacetimeFlatGerm` (`Gromov.LocalDecomp.RegularPseudoFlatGerm 3 1 10 1`).
- `spacetimeLocalEmbed : SpacetimeLocalEmbed`: every smooth Lorentzian 4-metric germ near `0 ∈ ℝ⁴`
  admits a local smooth isometric embedding into `ℝ^{10,1}`.
-/

end
