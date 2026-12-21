module

public import ym_mass_gap.middle_bridge.upper_flow_bridge
public import ym_mass_gap.middle_bridge.nonlinear_kp_split
public import ym_mass_gap.middle_bridge.upper_bridge_master
public import ym_mass_gap.middle_bridge.lower_bridge_pincer
public import ym_mass_gap.middle_bridge.concave_decimation_bridge
public import ym_mass_gap.middle_bridge.bare_peierls_bridge

/-!
# Middle-Window Bridge (`ym_mass_gap.middle_bridge`)

Root module for the Two-Sided Middle-Window Bridge and the Unconditional Literal Bare 4D `SU(2)`
Wilson Peierls Bridge down to `β = 3.85`:
- `upper_flow_bridge.lean`: Bridge 1 exact $S^3$ Laplacians, quartic zero-UV-distortion flow
  (`3.85 → 2.00` while raising the antipodal Peierls barrier `7.70 → 9.92`), all-orders
  Wilson-flow pullback identity, positive-UV partial flow dichotomy, exact-$Z$ $S^3$ Möbius
  diffeomorphism (`D(s, x)⁻³` vs Gate-1 `S¹` `D(s, x)⁻¹`), and 8-color 4D plaquette disjointness.
- `nonlinear_kp_split.lean`: Bridge 4 general shape-weighted nonlinear Knaster–Tarski KP theorem,
  4-shape 4D perimeter witness, smooth $C^1$ cubic Hermite small/large-field reference splitting,
  sharp Gaussian `su2Z1` asymptotic upper bound, 3-rational-chord lower bound, and zero-blowup
  3-link Peierls bounds down to `β = 3.85`.
- `upper_bridge_master.lean`: Finite-step compact middle-window transfer, `3.85 → 2.0` continuum
  anchor wiring (`upper_to_middle_window_two_loop_continuum_gap`), exact-$Z$ coarse multi-plaquette
  KP → sharp `log 2` bare-torus rigidity wiring (`upper_bridge_coarse_kp_fires_log2_rigidity`),
  5-pillar Gate-1 4D `U(1)` separation, and unified `middle_bridge_upper_master`.
- `lower_bridge_pincer.lean`: Companion Lower Bridge from below (`1.045 → 2.0 → 2.75`), exact
  closed-form $S^3$ Möbius residual oscillation collapse (`-k²/6 ≤ R_{SU(2)} ≤ 0`), strict all-`k`
  Gate-1 `U(1)` Möbius oscillation separation (`3 * h(k/3) < h(k)`), perturbed exact-$Z$ coarse
  KP → `log 2` bare-torus rigidity wiring, and unified `middle_bridge_two_sided_pincer_master`.
- `concave_decimation_bridge.lean`: Exact $S^3$ Weyl Riccati ODE monotonicity (`(m(κ)/κ)' ≤ 0`),
  strict lower bound `1 - 3/(2κ) < m(κ)`, exact concave `n`-staple decimation (eliminating secant
  loss), double Red-Black 2D gauged spin decimation on arbitrary gauge backgrounds, and the
  unconditional literal 4D 5-plane upper bound on `Config4 (2 * L) (2 * L)`.
- `bare_peierls_bridge.lean`: Exact global axial-slab spanning-tree gauge fixing (`N⁴ - 1` tree
  links, `3 N⁴ + 1` free links), quadratic-bonus Peierls–Bogoliubov lower bound on literal
  `wilsonDefPartition4 N N β`, and unconditional shattered bare 4D `SU(2)` local polymer Peierls
  certificates down to `β = 3.85` (`880 * β^(5/16) * exp(-β * η)` universal law, `(2/3)^|A|` at
  `β ≥ 3.85, η = 2`, `(5/6)^|A|` at `β ≥ 5, η = 3/2`, `(3/5)^|A|` at `β ≥ 8, η = 1`).
-/
