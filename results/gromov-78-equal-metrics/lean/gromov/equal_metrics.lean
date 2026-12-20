module

public import gromov.equal_metrics.statement
public import gromov.equal_metrics.diff_invariant
public import gromov.equal_metrics.obstruction
public import gromov.equal_metrics.hprinciple
public import gromov.equal_metrics.gromov78
public import gromov.equal_metrics.gromov78_tuples

@[expose] public section

/-!
Root module for `78-equal-metrics` (`Gromov.EqualMetrics`), collecting all formalized results for:
1. `DiffInvariant`: `Diff(M)`-invariant open jet relation `Ω_inv` upgrading the regular locus in
   `Gromov.Lifting` (`diff_invariant_regular_locus`).
2. `HPrinciple`: Holonomic R-approximation near cubes `I^k ⊂ ℝ^n` (`k < n`) and Gromov's
   open-manifold h-principle for isotropic & submersion metrics (`holonomic_r_approximation`,
   `open_manifold_submersion_h_principle`).
3. `Obstruction`: Sharp infinitesimal obstruction at `q_+ + q_- ≤ s_n + n`
   (`isotropic_infinitesimal_obstruction`), sharpness witness at `(2, 3)`
   (`isotropic_invertible_witness_23`), disproof of `C^0`-density of equal-metric immersions
   at `q = n` (`equal_metric_immersion_obstruction_at_n`), and compact Cartan rigidity test
   for `q < s_n` (`compact_rigidity_test_below_sn`).
4. `Gromov78`: Non-immersion `C^0`-density at `(1, 1)` on `ℝ` and `S¹`
   (`gromov78_dim1_non_immersion`), positive Gromov 78 `C^0`-density by equal-metric joint
   immersions for `q > s_n` on both open `ℝ^n` and compact `T^n` (`gromov78_above_sn`), and
   the microextension corollary for `q > s_{n+1}` (`gromov78_via_microextension`).
-/
