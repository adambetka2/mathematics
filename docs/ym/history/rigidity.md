# Earlier quantum rigidity module descriptions

These descriptions accompanied the original imports. Some conclusions require extra assumptions. Use the [current route guide](../quantum-rigidity.md) and check the theorem statements before using a result.

1. `su_n_algebra`: First-principles construction of `su(N)` (`N ≥ 2`, specializing to
   `su(2)`, `su(3)`, `su(4)`) vs. Abelian `u(1)`, proving exact orthonormal completeness,
   fundamental Casimir `(N² - 1)/(2 N)`, adjoint Casimir `C_A = N`, simplicity of `su(N)`,
   and the 4D one-loop beta/strip-width separation (`β₀ > 0 ↔ C_A > 0`).
2. `general_vacuum`: General-`C_A` link Ricci curvature `(C_A / 4) κ M`, 4D two-layer
   Gauss-law bending floor `(4 C_A / 9) κ M + (22/15) κ² D₀ + V ≤ R`, exact forced-skew
   cancellation, 4D Rosetta Stone continuum–lattice bridge, general-`C_A` prediction
   flexibility & spacing obstruction, all-`SU(N)` Wilson virial bound, and Abelian `U(1)`
   massless Gaussian contrast.
3. `vacuum_rearrangement_su_n`: Exact all-`SU(N)` two-plaquette orientation-rearrangement
   theorem generalizing `39/40` to `r_real(N)` (`39/40`, `11781/11890`, `4697/4720`) and
   `r_full(N)` (`39/40`, `43197/43600`, `61061/61364`), with exact `L D Lᵀ` positivity,
   universal hierarchy `39/40 ≤ r_full(N) ≤ r_real(N) < 1`, `O(1/N²)` convergence to `1`,
   and Abelian `U(1)` orientation-fiber collapse.
4. `reciprocal_rigidity`: Exact reciprocal rigidity–flexibility conservation law
   `1 / M(u) - 1 / M(T) = ∫_T^u Φ(t) dt`, sharp `L¹` integrability dichotomy for `S.edge > 0`,
   positivity-trapping 4D reciprocal mass-shell Fisher & trace-anomaly rigidity, two-mass
   crossover dominance witness, and sharp gapless counterexamples (4D Maxwell and `√(a/t)`).
5. `zn_flux_thermal`: General `ℤ_N` (`N ≥ 2`) 3D paired-flux Fourier transform, exact full
   `S₄` wedge covariance and invariance across all 24 permutations for all `N ≥ 2`, and
   direct bridge into `FluxPairSharp.ConvexLaw` (`log (125/32) / τ`).
6. `thermal_vacuum_bridge`: Exact unitary matrix defect identity, all-`SU(N)` 4D
   Schwinger–Dyson non-freezing floor `(N² - 1)/(12 β + N² - 1)` (surviving at `λ/(12 + λ)`
   in the 't Hooft large-`N` limit), 4D thermal corridor response formula, joint
   vacuum–thermal–reciprocal master theorem, and unified four-route continuum mass-gap
   certification theorem.
7. `su4_local_rigidity`: Concrete compact Lie group `SU(4)` with normalized Haar measure and
   4D `SU(4)` Wilson lattice Gibbs expectation, 15-element Pauli-tensor involutory rotation
   family, exact Schur/Parseval identities (`32 ‖V_tl‖²` and `60`), 4D `SU(4)` prediction–
   noncommutation rigidity, gauge-invariant commutator floor (`240`), spatial low-energy
   form (`120`), and infinite-time transfer low-energy band commutator floor for `SU(2)` & `SU(4)`.
8. `signed_response`: General-index signed two-slice & four-slice response identity (Eq. 3),
   exact `f(Y)²` cancellation, eigenvalue decomposition and falsifiable color-transport
   threshold, exact Gaussian negative-response theorem, continuous-time Bochner unification
   (`→ -V_vac(f)`), full Lean 4 proof of the `SU(2)` two-well slow scalar mode counterexample
   (`λ_scalar / λ_0 ≥ 1 - 2 m⁻¹ exp(-5t/32)`), and general `SU(N)` fundamental 1-well vs.
   adjoint `N`-well center degeneracy.
9. `continuum_obstruction`: Reflection-positivity midpoint convexity ⇒ convexity, convex
   bounded zero-slope rigidity, sharp `o(u⁻²)` 4D spherical time-correlator short-distance
   derivative vanishing, bounded-covariance continuum renormalization obstruction & divergent
   covariance corollary, and exact multiplicative renormalization invariance of reciprocal
   rigidity ratios.
10. `minimal_continuum_bridge`: Minimal IR-neutral constructive interface (`MinimalRatioSeed`)
    extracting only pointwise convergence of renormalization-invariant bare-lattice separated
    ratios (no polymer RG, no OPE/perturbative tables, no `Z_n`), pure discrete bare-lattice
    reciprocal flexibility telescoping (`DiscreteLatticeLaw`), direct transfers of discrete
    reciprocal rigidity, signed four-slice response, and `ℤ_N` thermal rigidity into
    `Sector.HasGap` and `Final.AtMass`, plus an explicit gapless anti-tautology witness
    (`minimal_seed_gapless_witness`) carrying arbitrary divergent `Z_n → ∞`.
11. `su4_reflection_positivity`: Concrete 4D `SU(4)` all-`β` gauge-projected Lüscher transfer
    kernel `su4WilsonKernel`, exact 32-term real Frobenius factorization, exact 64-element `ℤ₄³`
    spatial center symmetry, compact self-adjoint positive transfer operator `su4TransferCLM`,
    all-`β` bare correlator log-convexity and concrete `MinimalBridge.DiscreteLatticeLaw`
    instantiation (`su4BareDiscreteLatticeLaw`), exact `T`-step periodic partition trace identity,
    and all-`β` `ℤ₄³` center-twist trace inequality.
12. `su4_strong_coupling`: General finite-graph `SU(4)` Dobrushin contraction, unconditional 4D
    `SU(4)` strong-coupling (`0 < β < 1/72`) uniform-in-volume exponential covariance decay at
    rate `-log(72 β)`, exact all-`β` `ℤ₄` center-symmetry Polyakov vanishing and strong-coupling
    Polyakov confinement, constant-free iterated log-convexity upgrade to a finite bare discrete
    reciprocal flexibility budget, and crossing of the `1/1000` thermal defect threshold.
13. `weak_coupling_scaling`: Exact 4D `SU(N)` (`N ≥ 2`) 1-loop asymptotic-freedom scale
    separation (`c_N = 12 π² / (11 N²)`), perturbative residual infinite-mass no-go, all-orders
    cancellation law for Astra's signed four-slice vacuum readjustment, physical-scale blocking
    amplification (`t₀(β) = ⌊τ / a(β)⌋`) into the `1/1000` thermal threshold, bare
    Schwinger–Dyson domination, and sharp `SU(N)` vs. Abelian `U(1)` scaling dichotomy.
14. `coupling_flow_strain`: Exact non-Abelian Lie-frame coupling-flow strain identity on any
    compact metric Lie algebra (`SU(N)` and `U(1)`), invariance under `ν`-divergence-free
    Gromov flow perturbations, Witten–Bochner flow-energy identity, universal critical-point
    trace-floor obstruction (`12 / (N² - 1) > c_N`), exact `SU(N)` plaquette Hessian curl² +
    sign-indefinite commutator split vs. Abelian vanishing, 4D Langevin Poincaré gap vs.
    transfer susceptibility & `U(1)` `O(L⁻²)` massless collapse, and end-to-end strain bridge
    from the bare 4D `SU(4)` strong-coupling anchor to uniform bare reciprocal budgets.
15. `thermal_characteristics`: Exact thermodynamic characteristic propagation
    (`∂_β H + γ(β) t ∂_t H ≤ 0 ⇒ H(t₀ exp(Γ(β) - Γ(β₀)), β) ≤ H(t₀, β₀)`), volume-free
    spectral thermal characteristic law, critical-point blowup vs. asymptotic-freedom ratio
    dichotomy, general single-passage attenuation-scale law, and literal 4D `SU(4)` torus
    Wilson action, exact two-box plaquette-difference derivative, finite-box pressure ladder,
    and single-passage exact 1-loop asymptotic-freedom certification (`c₄ = 12 π² / 176`).
16. `bianchi_frustration`: Exact closed-surface non-Abelian Bianchi frustration theorem across
    all `SU(N)` (`N ≥ 2`): exact `SU(2)` quaternion figure-eight collapse (`O₈ = 2 P_r - S₁`)
    slashing orientation arbitrage from `39/40 = 97.5%` to `0%`, exact physical QCD `SU(3)`
    baryon left-eigenvector (`v_b = (0,-6,1,1)ᵀ`, eigenvalue `4`) and ratios `1377/3614 ≈ 38.10%`
    / `46767/88126 ≈ 53.07%`, exact closed-form `SU(N)` (`N ≥ 4`, including `SU(4)` `1705/4816`)
    Bianchi variational laws with 4-pivot `L D Lᵀ` positivity and source leakage onto `S₁`,
    universal ceiling `1/3 < r_Bianchi^ℂ(N) < r_Bianchi^ℝ(N) < 2/5 < 39/40 ≤ r_tree^ℂ(N) < 1`,
    and exact planar large-`N` convergence to `1/3` (permanently destroying `2/3` of orientation
    arbitrage).
17. `vacuum_convexity_ceiling`: Exact global Lie-frame concavity (`E[Δℓ] = -2 E[|∇ℓ|²] ≤ 0`),
    vacuum-convexity deficit identity & gap equivalence, sign-inversion forcing theorem proving
    no log-concave (`∇²ℓ ≤ 0`) vacuum can host a finite-mass 4D `SU(N)` continuum excitation
    (`V_conv > 0`), Abelian linear (`B = 0`) vs. non-Abelian gauge-singlet quadratic bending
    (`B/M₁ = Δ/2`) dichotomy, moving-frame convexity jump via `Turning.LinkBudget` (`3/2 - Δ/κ`
    and `3 - Δ/κ`), exact two-well tunneling-neck blowup (`ℓ''(0) = γ² → +∞`), and direct
    continuum bridge from a uniform vacuum-convexity ceiling into `Final.AtMass`.
18. `gauge_tensor_geometry`: Minimal core of Gauge Tensor Geometry (GTG) & exact `K`-interlocking
    Bianchi frustration: exact local gauge-frame invariance of the cyclic Bianchi tensor `Cyc_k(d)`
    (Strassen's `⟨d,d,d⟩` at `k = 3`), exact Frobenius submultiplicativity & injective tensor norm
    `d^{-k/2}`, exact Kronecker-power multiplicativity (zero asymptotic collapse), irreducible
    multi-leg Bianchi excess `(k - 2) log d` (`0` for `U(1)` & open pairs, `4 log N` on a 3-cube)
    with face-gluing additivity and `1/d` contraction, exact multi-scale 3D blocked-cube
    non-Abelian Bianchi identity (`F_z0 F_y1 F_x0 F_z1 F_y0 F_x1 = 1`), and exact `K`-link
    interlocking Bianchi frustration (`m = K - 2` spheres per face) with 4-cycle cancellation,
    exact `SU(4)` 3D (`6820/31199`) & 4D (`6820/55069`) ratios, strict antitone decay, planar
    large-`N` law `1 / (2 m + 1)`, and dense interlocking annihilation `→ 0`.
19. `gtg_convexity_bridge`: Connects Gauge Tensor Geometry (GTG) directly to the vacuum-convexity
    deficit ceiling and `Final.AtMass`: exact Casimir–derivation commutation (`X_i(Δf) = Δ(X_i f)`),
    exact vacuum Riccati gradient equation (`H(X_i ℓ) = -X_i V_B`), exact Riccati–Bochner
    Antisymmetric-Commutator Tax (`lieBending(ℓ) + (cA/4) E[|∇ℓ|²] = (1/2) E[Δ V_B]`, `0%` on
    `U(1)` vs. strictly positive tax on `SU(N)`), Riccati-budget + kurtosis bridge to the
    convexity ceiling, exact GTG multi-scale commutator-doubling descent in `1/√C(2^k)`, linear
    `O(β)` starting RG depth from our unconditional 4D `SU(4)` commutator floor, exact 1-loop
    asymptotic-freedom scale crossing to a uniform physical gap and `Final.AtMass` (plus Abelian
    `U(1)` obstruction), and exact UV Gaussian (`4N²/(N²-1)`) vs. IR Haar (`1 - 1/N²`) GTG
    scale benchmarks.
20. `unified_flow_rigidity`: Unifies Front 1 (Bochner balance), Front 2 (coupling-flow strain
    & `compensation.md` §8), Front 3 (`StripResponse.Reached` & `Final.from_calibration`), and
    1-step Wilson/Lüscher flows: exact Weighted Korn–Bochner–Rigidity identity for general
    non-gradient vector fields on compact metric Lie algebras (`symStrainNormSq + (cA/4)|v|² +
    vacConcavity = E[(div_ν v)²] + covVorticityNormSq`), gradient vorticity vanishing, Killing
    Ricci vorticity floor, Gromov divergence-free flow tradeoff, approximate-flow residual
    decomposition & optimal 1-step Wilson-flow screening cosine `R²_scr`, exact finite-step
    quantum transport–rigidity master inequality (`f₀ ≤ E_kin + 2 δE₀ + cov`), UV-screened
    variational slope bound closing the exact `L²` shortfall of `compensation.md` §8, flow-
    screened corridor slope invariance wired directly into `StripResponse.Reached`, and the
    sharp `SU(N)` asymptotic scaling vs. `U(1)` critical-stall corridor dichotomy.
21. `gtg_rigidity_flexibility`: Extends Quantum Rigidity & Flexibility directly into Gauge
    Tensor Geometry (GTG): exact nonlinear quartic Bianchi curvature obstruction
    `Ω_Bianchi(Z) = ∑_{r<m} [Z_r, Z_m]` (identically `0` on `U(1)` and open `k = 2` pairs,
    exact commutator `[Z₀, Z₁]` on closed 3-face Bianchi spheres `k = 3`, strictly positive
    quartic rigidity wall `(1/(8N)) ‖Ω_Bianchi‖² > 0` for all `SU(N)`, `N ≥ 2`, plus closed
    4-leg formula), exact Wilson-measure Korn–Bochner–GTG unit-sum budget
    (`E[‖Hess_sym P‖²]/vL + (cA/4) c₁* + (-β σ_WF) = 1`) and unconditional compressive–Ricci
    cap, Euclidean cooling low-band amplification escaping `blocked-color.md`, UV-finite
    Wilson-flowed GTG asymptotic-freedom growth (`t⁴ C_WF(t) ∝ g⁴(t)` at twice the logarithmic
    rate of Lüscher's `t² E_WF(t)`), and cooled GTG reciprocal flexibility bridge into
    `Final.AtMass`.
22. `complex_flow_shield`: Complex Lüscher contour deformation (`G^E ⊂ G_ℂ^E`), Flow-Screened
    Complex Variance Shield (`(1 - V_A/2) M_A ≤ ‖Z‖`), exact `1 / √(1 - R²_scr)` radius boost,
    order-`k` holomorphic Lüscher flow ladder (`L⁻² → L⁻²/³ → L⁻²/⁵ → L^{-2/(2k+1)}`), direct
    wiring of `TorusContourShield` into `StripResponse.Guarded` and `StripResponse.Reached`,
    multi-operator Lüscher + chair + GTG screening monotonicity and strict non-Abelian GTG
    improvement vs. `U(1)` nullity, and exact 4D `SU(2)` GTG commutator analytic geodesic
    second derivative, 8-link Laplacian `Δ_full (2|p⃗×q⃗|²) = 32(|p⃗|² + |q⃗|²) - 64 (2|p⃗×q⃗|²)`,
    and all-`β` Schwinger–Dyson drift identity.
23. `continuum_gtg_master`: Universal `Ad`-equivariance of `g.alg.bracket` for every compact
    simple `g : ContinuumTarget.Gauge`, native gauge-invariant continuum GTG `g.Label`s
    (`dim = 6` cubic Bianchi `⟨[F, F], F⟩` and `dim = 8` commutator `‖[F, F]‖²`) proven
    strictly positive on explicit smooth 4D connections `ContDiff ℝ ∞ A` for every `g : Gauge`
    vs. identically `0` on `U(1)` and contained in every `Reference g` filtration, faithful
    fundamental `SU(2)` (`su2Fund_sized`) complex flow-shield endpoint into `Final.AtMass`,
    and the unified 6-route master synthesis (`quantum_rigidity_master_problem`) targeting
    `YMMassGap.Final.Problem tables` and `ContinuumTarget.AllGroups tables` with zero hidden
    assumptions.
24. `stripped_continuum_core`: Minimal ~5% IR-neutral continuum core stripping away all UV
    perturbative/OPE/MS-bar bloat from OpenAI's 4D continuum existence construction: universal
    faithful-matrix Hilbert–Schmidt Wilson identity `1 - Re Tr(U)/d = ‖U - I‖_HS²/(2d)`,
    adjoint commutator lower bound `‖U X Uᴴ - X‖_HS² ≤ 8 d f(U) ‖X‖_HS²`, skew-Hermitian
    exponential upper bound `‖exp X - I‖_HS² ≤ ‖X‖_HS²`, tighter `1900/96` pressure-to-purity
    rates and reserve across ALL odd-factor mesh multiples `3 ∣ s`, signed finite-size plaquette
    integral, and the `StrippedSpectralCore` / `StrippedContinuum` interfaces.
25. `continuum_spectrum_bridge`: Complete Lean 4 formalization of `calibration-to-spectrum.md`
    §§2–5 on `StrippedContinuum`: exact periodic trace-to-ground-state inequality
    `‖F - h₀‖² ≤ ε (G - ‖F‖²) ≤ ε G`, exponential train clustering ⇒ unique observable vacuum
    phase (`Subsingleton C.Character`), spectral strip exclusion from compact Laplace support
    `K_δ = [0, e^{-δ}] ∪ {1}` and from bump-test annihilation, nontriviality ⇒ unique finite
    sharp positive mass edge `m ≥ δ > 0`, and direct wiring of both thermal calibration and
    Quantum Rigidity / Reciprocal Flexibility into `StrippedContinuum` (independently verified
    against OpenAI's pinned upstream `Geometry`, `Wightman`, and `WilsonLattice` via
    `checks/openai_continuum.sh`).
26. `multiscale_complex_riccati_bridge`: Paired complex contour shield, Gevrey-1 optimal
    truncation and summability dichotomy, 4D `SU(2) → SL(2,ℂ)` complex link Cauchy homology,
    `SU(2)` IBP kernel ODE and bounds, and localized `LieFrame` Riccati / UV-screened thermal
    characteristic propagation.
27. `nonabelian_bianchi_twist_rg`: Universal all-`SU(N)` non-Abelian 3D Bianchi telescoping
    defect `‖U P Uᴴ - P‖_HS² = 2 d · C_GTG^(d)(U, P)` and exact adjoint color-coherence
    scrambling law (`‖∑ w_s Ad(W_s)(P_⊥)‖_HS² = ‖P_⊥‖_HS² - d ∑ w_s w_t C_GTG`), all-`SU(N)`
    't Hooft `ℤ_N` twisted-torus zero-action Weyl clock–shift GTG flat connection with exact
    sharp toron spectral gap `4 sin²(π/d)` (`4`, `3`, `2` for `SU(2)`, `SU(3)`, `SU(4)` — zero
    continuous toron moduli!) and finite-group Weyl color annihilation vs. the universal
    Abelian `U(1)` `ℤ_N` classical twist barrier `M ∑ (1 - cos θ_k) ≥ 8/N² > 0` uniformly in
    `M = L²`, exact all-`SU(N)` electric–magnetic reciprocal rigidity–flexibility duality
    (`(e^{F_mag} - 1)(e^{F_elec} - 1) = N` exact for `SU(2), SU(3)`, `≥ N/(N-1)` for all `N ≥ 2`),
    and exact transfer-eigenvalue softening RG induction (`seed(9^k t₀; b_k) ≤ 1/1900`,
    `pressure(3 · 9^k t₀; b_k) ≤ 1/2000`) plus relativistic dispersion fixed-size invariance.
28. `paramagnetic_gtg_blocking`: Multi-scale non-Abelian paramagnetic anti-screening,
    non-perturbative Gibbs–Bogoliubov–Peierls blocking, BCH commutator & adjoint decoherence,
    and breaking the `1/β` perturbative barrier: exact all-orders concave log-det anti-screening
    for traceless and `±`-paired spectra, explicit 4D Lorentz-involution `±`-pairing theorem
    (`J_Lor M = -M J_Lor`, `Tr M = 0`), exact `ad(F)` Casimir Hilbert–Schmidt identity
    (`Tr((ad_F)ᵀ ad_F) = cA ‖F‖²`), Nielsen–Hughes `11 = 12 - 1` net drift, exact measure-
    theoretic Gibbs–Bogoliubov–Peierls upper bound & even-measure cubic vertex cancellation,
    real horizontal complex-coupling drift & two-box bulk cancellation, `2×2` blocking BCH
    commutator at zero linear flux (`blockSum4 = 0`, `blockBCHComm4 = [u, v] ≠ 0`), two-path
    adjoint color decoherence (`-(d/2) C_GTG`), breaking the `1/β` barrier vs. Abelian `U(1)`
    permanent trapping, and simultaneous bridges into all three native engines (`Final.AtMass`,
    `StripResponse.Reached`, and `StrippedContinuum`).
29. `nonperturbative_rg_step`: Non-perturbative two-sided single-block free-energy sandwich
    (measure-theoretic small-field / large-field split + explicit flat-background lower bound +
    curved Gibbs–Bogoliubov–Peierls upper bound cancelling `-log Z_G` identically above an
    explicit closed-form finite-`β` threshold `β_crit`), volume-uniform 4D lattice Combes–Thomas
    exponential propagator decay (`‖G x y₀‖ ≤ (2/m²) exp(-α d x y₀)`, instantiated on the
    Balaban-pinned charged-gluon operator `H_orb + P_spin + m_pin² I`), exact multi-block
    characteristic partition of unity, Peierls large-field verification of 4D `KPMargin` firing
    `ScaleStep.one_scale_4d_self_reproducing` (`c + log 16 ≤ μ`), all-orders paramagnetic
    acceleration (`log(1 - u) ≤ -∑ u^{n+1}/(n+1)`), exponential `e^{-2αR}` decay of nonlocal
    paramagnetic loop tails, literal `SU(2)` Wilson coercivity (`c₀ = 1/12`) & Peierls floor
    (`c₁ = 2/π²`), literal `ExactBlocking.fluctWeight` SF/LF split, exact quartic-GTG stabilized
    Nielsen–Olesen crossover (`β^{-1/4}` scaling, `-(1/4) log β` super-1-loop drop, and
    `-μ_-²/(4 c_GTG)` double-well condensation), and full UV-to-crossover RG induction.
30. `dobrushin_paramagnetic_shift_bridge`: Sharp all-`r` `SU(2)` (`S³`) Riccati susceptibility
    ceiling (`su2Var V (qdot · w) ≤ (1/4) ‖w‖²` for ALL `V, w ∈ ℝ⁴`, zero Bessel functions),
    exact all-`r` Total-Variation Lipschitz bound (`1/4`), unconditional 4D `SU(2)` Wilson
    Dobrushin push to `|β| < 1/9` (full 4D, 2× `1/18` and 8× `1/72`) and `|β| < 1/7` (temporal
    axial gauge, 2.57× `1/18` and 10.3× `1/72`), literal finite-lattice 4D background-field
    covariant Laplacian Hermiticity/PSD, magnetic-field invariance of BOTH first two traces
    (`Tr = 4 L²`, `‖·‖_HS² = 20 L²`), and Lorentz-paired paramagnetic spin anti-screening
    (`≤ -2 sin² B ∑ E_a⁻² < 0`), Giusti–Meyer shifted-boundary spectral identity, zero-momentum
    cancellation, massless `U(1)` power-law obstruction (`≥ c₀/R_p²`), thermal-RG exponential
    decay (`exp(log(1900/96) · R_p) · D ≤ 1/24`), sharp all-`β` `SU(2)` character ratio
    (`su2Mean β ≤ β/4`) & `L²` character-excess bound (`Z(2β)/Z(β)² - 1 ≤ exp(β²/4) - 1 < (1/6)²`
    for `β ≤ 3/10`), and unified UV paramagnetic-to-Dobrushin-`1/9`/`1/7` master bridge.
31. `bkar_tree_vortex_bridge`: Small-field BKAR Schur-product PSD invariance under convex
    combinations of block-cluster partitions, exact FTC cluster decoupling, sharp `1/e`
    Lambert-`W` Brydges tree-graph fixed point and 4D `KPMargin` verification firing
    `ScaleStep.one_scale_4d_self_reproducing` above explicit Combes–Thomas coupling threshold
    `β_tree`, all-`β` reflection-positivity magnetic vortex positivity (`|Z_twist| ≤ Z_per`,
    `F_vort ≥ 0`), exact `SU(2)` 't Hooft `tanh` electric–magnetic duality
    (`exp(-F_elec) = tanh(F_vort/2) ≤ F_vort/2`, area-law confinement from vortex condensation vs.
    `U(1)` twist-barrier obstruction), discrete maximum-principle proof of finite-block
    Dobrushin–Shlosman mixing ⇒ volume-uniform exponential clustering, and complete three-regime
    mass-gap synthesis.
