module

public import ym_frontier_push.simplicial_4d_brickwork
public import ym_frontier_push.finite_k_rg_ir_basin
public import ym_frontier_push.frontier_beta_10235
public import ym_frontier_push.cert_10235_witness

/-!
Barrel module for `Res_ym_frontier_push`:
1. `ym_frontier_push.simplicial_4d_brickwork`: Unconditional 4D `ℤ⁴` simplicial staggered
   brickwork geometry (`M_4` `L = 5` pure 3D-wall nerve, `max_v = 5`, `max_l = 4`, `max_p = 3`,
   `max_k4 = 2`, `≤ 10` touching pairs vs Cartesian `16/8/4/16/120`, plus `L = 4` `M_3`).
2. `ym_frontier_push.finite_k_rg_ir_basin`: Unconditional finite-`K` two-scale Poincaré RG
   recursion (no continuum `θ < 4` restriction), direct wiring to `SU2Separation` IR basin
   perturbation slack, unconditional Gate-1 `4D U(1)` Coulomb non-entry, and transfer-operator
   `TransferGap` bridge.
3. `ym_frontier_push.frontier_beta_10235`: Literal `β = 2047/2000 = 1.0235` Bessel/character
   enclosures, unconditional `DMAX = 3` bare `6j²` contraction, unconditional Gate-1 controls
   (4A `U(1)` divergence + 4B Abelianized `SU(2)` global failure), and honest external-cert
   master bridge into `TransferGap` and `SelectedSectorGap`.
4. `ym_frontier_push.cert_10235_witness`: Auto-generated `ymcore` rational witness at
   `β = 1.0235` double-certified in both `cert-gpu` (Metal) and `cert-cpu` (ARM64 `FPCR`).
-/
