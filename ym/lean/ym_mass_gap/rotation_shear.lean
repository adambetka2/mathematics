module

public import ym_mass_gap.rotation_shear.geometry
public import ym_mass_gap.rotation_shear.shear_engine
public import ym_mass_gap.rotation_shear.contraction
public import ym_mass_gap.rotation_shear.spectral_sum_rule
public import ym_mass_gap.rotation_shear.critical_window
public import ym_mass_gap.rotation_shear.two_mode_witness
public import ym_mass_gap.rotation_shear.noncircular_bridge
public import ym_mass_gap.rotation_shear.falsification
public import ym_mass_gap.rotation_shear.lattice_shear_reduction
public import ym_mass_gap.rotation_shear.lattice_hypercubic_geometry
public import ym_mass_gap.rotation_shear.lattice_bridge
public import ym_mass_gap.rotation_shear.dgtg_clover_invariants

/-!
# Quantum rigidity, flexibility, and rotation-shear contraction (`ym_mass_gap.rotation_shear`)

Public entry point for Independent Attack Route 2 on continuum 4D Yang–Mills
`YMMassGap.ContinuumTarget.Theory R` and its 3-step lattice generalization:

- `rotation_shear.geometry`: exact `SO(4)` rotation-shear constants `K_rot`,
  `lam_rot`, `contractionConst`, exact 4D diagonal-transport & coordinate-plane
  rotation-flux identities in any real vector space `V`, explicit 3-variable Hopf
  `S³` surface integrals (`Vol(S³) = 2π²`, `∫ ‖ω₁₂ n‖ = 4π²/3`,
  `∫ z(T(n, ω₁₂ n)) ≤ 2π(3 O + D)`), the 4D polarization Frobenius identity &
  `√(13/2)` bound, and 1D cell-bracketing clearance (`3/28` beyond `1/7`).
- `rotation_shear.shear_engine`: first-principles analytic mechanisms derived
  without external axioms — `‖S.T t‖ ≤ 1` and derived scale-4 heat-padding
  monotonicity `sector_paddedOp_opNorm_mono`, depth-`j` Option 1 & Option 2 tree
  evaluations, full-support `IsOpenPosMeasure` character extraction
  (`character_pointwise_of_full_support`), transverse-reflection spectral-radius
  bound (`opNorm_le_of_even_powers_dense`), `15/16` torus extension, opposite-slab
  rank-one cut inequality, and gapped converse decay `L⁴ e^{-m L} ‖S₀‖ → 0`.
- `rotation_shear.contraction`: complete dyadic tree contraction, inter-scale
  heat-padding interpolation, Cesàro `Axis.SmallMean` transfer,
  `mass_gap_of_rotation_shear_contraction`, the first-principles end-to-end
  theorem `mass_gap_of_semigroup_character_tree` wired directly to `Final.from_shear`,
  and the exact gapped converse dichotomy `gapped_theory_padded_shear_smallMean`.
- `rotation_shear.spectral_sum_rule`: 4D conserved Källén–Lehmann stress-tensor
  decomposition into spin-2 (`ρ₂`) and spin-0 trace (`ρ₀`), exact channel sum
  rule `9 s² Π_{01,01} = 12 s p² Π_{12,12} + E² p² Π_trace`, direct `Theory R`
  trace-anomaly state construction (`theory_exists_nonzero_trace_state`,
  `theory_trace_detector_edge_bound`, `theory_stress_conserved_inner`), and
  massive exponential decay vs. exact massless `10080 / L⁸` Laplace scaling.
- `rotation_shear.critical_window` & `two_mode_witness`: sharp analysis of the
  critical spacing window (`h_n ~ κ_n⁻¹` to `κ_n^(-1/2)`), separating the
  2-moment `κ_n h_n` wall from the physical semigroup `κ_n h_n²` wall
  (`δ < Γ − (α/6) Γ²`), with an explicit 2-mode witness comparing both slopes.
- `rotation_shear.noncircular_bridge`: non-circular equal-time discharges of
  `Final.from_flexibility`, `Final.from_returns`, and volume-independent
  `from_local_magnetic_floor` via cubic `SU(2)` Gauss/Bochner geometry
  (`vacuum/gauss.lean`) and localized magnetic floors (`Core.localFloor`),
  non-abelian vs. Abelian `MatrixValley` & `Infrared.Discriminating` contrasts,
  `Coherent → SemigroupPredictions` inclusion, and the unified 4-regime phase diagram.
- `rotation_shear.falsification`: falsification-first Lean proofs deriving
  exact 4D Euclidean massless propagator derivatives (`laplacian_freeProp4_zero`),
  exact Wick contractions (`S_Maxwell = −2 d_A / (π⁴ L⁸)`,
  `S_scalar_improved = −1 / (6 π⁴ L⁸)`, exact CFT central-charge ratio `12`),
  propagator-derived shear floors escaping `Final.from_shear`, plus trace-anomaly,
  non-abelian bending, and gapless-spectrum escapes from `Final.from_flexibility`
  and `Final.from_returns`.
- `rotation_shear.lattice_shear_reduction` (**Lattice Generalization Step 1**):
  infinite-dimensional signed symmetric Hilbert–Schmidt circle power bound
  (`circle_even_nonneg_and_pow_le`, no positivity or spectral theorem needed),
  4-axis decorated torus reduction (`decorated_four_axis_reduction`), exact
  `1 + 2 + 4 + 8 = 15` empty-torus extension (`torus_empty_extension_fifteen_sixteenths`)
  on `Torus.Action G` for every compact gauge group `G`, exact normalized 16-cell
  lattice bound (`lattice_shear_16cell_bound`, `lattice_shear_16cell_of_projDiam`,
  `lattice_shear_16cell_of_plaquette_osc`), infinite-dimensional opposite-slab cut
  ratio (`lattice_shear_16cell_opposite_slab_bound`), and direct wiring to
  `Axis.CutoffMean` → `Axis.SmallMean` → `Final.from_shear`
  (`mass_gap_of_lattice_16cell_shear`).
- `rotation_shear.lattice_hypercubic_geometry` (**Lattice Generalization Step 2**):
  finite 4D hypercubic symmetry group `B₄` (`card_B4 = 384`), exact representation
  collapse of all 10 stress components onto the two lattice orbits `O` and `D`
  (`B4_invariant_seminorm_collapse`), integer-shift lattice cell-bracketing clearance
  (`lattice_cell_bracketing_clearance`, seam clearance `≥ L/4 − 1/2`, exceeding
  dyadic subtree radii by `≥ 1` lattice unit for `L ≥ 14`), discrete 1D & 4D
  reflection log-convexity 16-corner maximum principle (`discrete_4d_logConvex_le_corners`),
  exact `B₄` discrete shell rotation-flux averages (`faceShell_rotFlux_avg`,
  `cornerShell_rotFlux_avg`, `edgeShell_rotFlux_avg`, `discrete_shell_rotFlux_bound`),
  and integer-scale dyadic lattice decay (`discrete_lattice_dyadic_decay`).
- `rotation_shear.lattice_bridge` (**Lattice Generalization Step 3**):
  concrete 4D `SU(2)` Wilson lattice clover field strength & shear stress tensor
  (`su2CloverShear`, `su2CloverDiagDiff`) with exact local gauge invariance,
  uniform bounds (`|T_{3k}| ≤ 1`, `|D_{μν}| ≤ 3/2`), site-centered time-reflection
  oddness, and all-`β` vanishing Wilson expectation (`wilson4D_cloverShear_expect_zero`);
  Otto–Reznikoff strong-coupling (`β < √3/9`) and Birkhoff projective-diameter
  lattice shear `Axis.SmallMean` discharges (`su2_strong_coupling_lattice_shear_smallMean`,
  `birkhoff_projDiam_lattice_shear_smallMean`); universal 4D IR-CFT and `N = 2`
  Seiberg–Witten shear obstruction (`universal_ir_cft_escapes_rotation_shear`,
  `seiberg_witten_escapes_rotation_shear`); and direct adapters into
  `MasterAssembly.Route2ShearContract`, `MasterAssembly.Route2FlexibilityContract`,
  `ContinuumBridge.OSContinuumInput`, and `NonabelianRigidity.multiscale_rg_continuum_mass_gap`.
-/
