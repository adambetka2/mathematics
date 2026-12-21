module

public import ym_mass_gap.compensation.split
public import ym_mass_gap.compensation.flow
public import ym_mass_gap.compensation.controls
public import ym_mass_gap.compensation.strain
public import ym_mass_gap.compensation.dilation
public import ym_mass_gap.compensation.wilson_flow_gap
public import ym_mass_gap.compensation.models
public import ym_mass_gap.compensation.nonlocal_semigroup_flow
public import ym_mass_gap.compensation.two_scale_rg_lift

/-! How much of an excitation's cost the vacuum can cancel.

For a lattice Hamiltonian `(s/2) E + (1/s) B` the mass of an excitation is the
sum of an electric and a magnetic part, each measured against the vacuum, and
the slope of the mass in the logarithm of the squared coupling is their
difference. The magnetic part can be negative. The vacuum then gives back part
of the electric cost. If it gives back at most a fixed fraction, the mass obeys
a power law in the coupling. With the fraction of asymptotic scaling it obeys
the scaling law. If the gap closes at a positive coupling the cancellation is
complete there in the limit.

This package formalizes the complete program of `docs/ym/compensation.md`:

- `split.lean`, `flow.lean`, `controls.lean`: bounded-operator Hellmann–Feynman
  split (`μ = K + U`, `s μ' = K - U`), surviving-fraction flow laws, and
  two-level crossing / scaling controls.
- `strain.lean`: the geometric strain identity (§3 eqs. (3)–(5)) on any
  bi-invariant compact Lie-group frame `G^E` (proving exact Lie-bracket
  cancellation with zero curvature error), flow-field gauge freedom, horizontal
  reduction, non-differentiable level-crossing envelope bounds, ground-state
  Schrödinger-to-Dirichlet transformation, and an unconditional FTC realization
  on the circle `S¹ = [0, 2π]`.
- `dilation.lean`: exact `D`-dimensional non-abelian covariant dilation
  horizontal strain `(1 - D / 2) ‖a‖²` independent of background connection `A`
  (with `D = 2, 3, 4` dichotomy `0, -1/2, -1`), plus genuine left-invariant
  `SU(2)` calculus on `YMMassGap.SU2`: `[X_a, X_b] = -2 ε_{abc} X_c`, Haar
  integration by parts, exact 4D plaquette Laplacian `-Δ_{4-link} P = 12 P`
  (showing leading Lüscher trivializing flow = Wilson flow `u₀ = P / 12`), and
  explicit Bakry–Émery Hessian indefiniteness (`-1` vs `+1`).
- `wilson_flow_gap.lean`: exact equivalence between Hamiltonian surviving
  fraction and strain stretching rate, propagation of the unconditional
  volume-uniform strong-coupling 4D `SU(2)` Poincaré anchor
  `3 (1 - 3 √3 β₀) > 0` (`0 < β₀ < √3 / 9`) to arbitrary weak coupling, 4D
  2-loop asymptotic-scaling strain criteria for `SU(2)` (`c_∞ = 3 π² / 11`) and
  every Clay compact simple gauge group `g : ContinuumTarget.Gauge`, and an
  end-to-end bridge to `HasContinuousGap` and `RotationShear.paddedOpReal`
  (`Axis.SmallMean`).
- `models.lean`: critical-point stretching divergence obstruction (Ising / 4D
  `U(1)`), exact `d`-dimensional Gaussian contraction, large-`N` `O(N)` rotor
  chain uniform strain bound and UV compression, and the exact `SU(2)`
  character-basis one-plaquette model (strictly positive-definite SOS for all
  truncations `N`, plus non-commuting rotating-eigenvector 2-level `Branch`
  proving `magnetic > 0` for all `lam ≠ 0`).
- `nonlocal_semigroup_flow.lean`: generalized connection-independent covariant
  spacetime-diffeomorphism strain and periodic-torus zero-mean obstruction,
  exact Stochastic Langevin-Semigroup (`u_T^Lang = ∫₀ᵀ e^{-t L_β} P_c dt`) and
  `m`-fold iterated resolvent calculus with zero `Δ u_T` residual, universal
  fourth-moment Dirichlet identity `⟨h² |∇h|²⟩ = (f/3) ⟨h⁴⟩`, multi-scale
  dyadic RG-shell telescoping, exact non-Abelian polarized Bochner–strain
  identity isolating `c_A`, sharp half-compressed logarithmic mixing-time IR
  closure (`T_* ~ log(L) / f`), all-`β → ∞` continuation absorbing `O(1/β²)` UV
  defects, two-scale crossover-to-infinity bridge, non-Abelian Ricci-assisted
  strain margin, and end-to-end continuum OS mass-gap and rotation-shear bridges.
- `two_scale_rg_lift.lean`: proves the naive Cauchy–Schwarz two-scale square-root
  loss obstruction (`(1 + √ρ_cf)²`), introduces the orthogonal Pythagorean
  Fiber-Poisson Transport Lift annihilating the covariance error and square-root
  loss (`γ + ρ_fib`), establishes the exact 4D 2-to-1 lift factor `γ_lift(4) = 4`,
  proves explicit `O(1/β²)` RG-ladder summability and infinite step-scaling
  induction to `β_k → ∞, L_k = 2^k L₀ → ∞` wired directly into `HasContinuousGap`
  and `Axis.SmallMean`, and verifies Gate 1/3 Abelian zero-drift collapse.

The remaining open dynamical estimate for 4D continuum Yang–Mills is isolated
cleanly in two equivalent formulations: (a) bounding the integrated Stochastic
Langevin-Semigroup Hessian strain along the weak-coupling ray `[β_cr, ∞)` up to
an `O(1/β²)` UV defect, or (b) certifying a 1-loop-corrected covariant `2^4`
fiber-Poisson transport lift with `ρ_fib(β) = O(1/β²)` and asymptotically free
coarse drift `Δβ_RG = 2 κ b₀ log 2 + O(1/β)`. -/
