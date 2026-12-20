# How far are the two Yang–Mills attempts from a proof?

18 December 2026 · Working tree in spacelab/math · [File inventory](../../../ym/analysis/inventory.tsv) · [Vacuum extension](charged-shells.md) · [Thermal extension](paired-boxes.md)

## Judgment

There are already **two serious conditional proof attempts**. The best current route to a theorem is the thermal argument. The best current route to explaining a physical mechanism is the vacuum argument. The finite-torus work substantially strengthens the thermal version. The stress and shear work offers another way to establish whole-sector control within the first program. None yet derives an infrared scale in a four-dimensional continuum Yang–Mills theory.

The decisive distinction is between proving a criterion for a gap and explaining why **this action** satisfies it. Your finite-box theorem crosses part of that divide. Its premise involves finite integrals of specified functions over a compact group and its conclusion controls arbitrarily larger boxes. The core vacuum equivalence alone does not cross it. The charged equation and the localized magnetic calculations start to.

| Question | Vacuum version | Thermal version |
|---|---|---|
| What must remain positive? | Energy left after the same disturbance and its vacuum response are combined | Loss of memory over a bounded physical time, certified by a small thermal defect |
| Where does the action enter? | The ground-state equation, derivatives of the magnetic potential, Gauss identities | The actual Wilson Haar integrals on two boxes |
| What is the strongest useful reduction? | Replace unknown derivatives of the vacuum by a charged local approximation with a measurable error | One passed box gives contraction on every sufficiently large even spatial cube |
| What remains before there is an infrared proof? | Realize the algebra, control the signed neutral response and errors after filtering in common physical units | Find successful boxes on the independently fixed running trajectory, with bounded physical duration |
| What then remains? | Identify the filtered Hamiltonian observables with a dense family in one continuum theory | Identify the periodic or slab correlations with that same kind of family and select a vacuum phase |
| Main false positive | A positive cost in each direction while the infimum is zero | A passing box at each cutoff obtained by tuning the coupling or changing the clock |

I would allocate most proof effort to the thermal trajectory and the continuum identification. I would maintain a smaller, focused vacuum program on the charged equation. Additional general theory should earn its place by improving one of the explicit estimates below. There is no defensible percentage completion. The finite-to-larger-volume implication is proved. The physical crossover is still a major research problem, and the identification work is mathematically substantial even if the crossover succeeds.

## The target and the construction that can be reused

[Jaffe and Witten, §§3–5](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf) ask for a nontrivial quantum theory on four-dimensional flat spacetime for every compact simple gauge group, with the required axiomatic strength and a positive finite spectral threshold. A single isolated particle at that edge is unnecessary. Confinement and an isolated particle would be additional results.

The local [target](../../../ym/lean/ym_mass_gap/shared/target.lean) handles continuous thresholds correctly. It excludes every energy in (0,m) for every state and requires some spectral weight arbitrarily close above m, allowing the witnessing state to change. Uniqueness refers to m for a given theory. The ultraviolet reference is supplied first. The [foundations file](../../../ym/lean/ym_mass_gap/continuum_target/foundations.lean) goes further than some summaries suggest. It provides an SU(2) presentation, a cutoff witness, nonvanishing leading trace tests and results excluding excited spatial momentum atoms under the field hypotheses. This discharges the nonempty gauge type. It does not construct an interacting field theory or prove that every intended presentation has been covered.

The [November public comparator](https://github.com/yang-mills-group/OpenAI-YM-20261104) reports separated fixed-volume convergence for renormalized local operators and subsequential infinite-volume Wightman vacuum sectors for compact matrix groups with simple Lie algebra. It explicitly leaves the gap and uniqueness open. This is worth using as a precisely specified external starting point. I checked the local [comparison](../../../ym/lean/wightman/wightman_gap.lean) against its two pinned interface files. It identifies the mass definitions under W0 and matching real-time autocorrelations on total families. It imports no external existence theorem. I did not validate the full external construction.

**Avoid duplicating the whole existence program first.** Prove the gap against the external spectral interface conditional on the precise construction results actually needed. In parallel maintain a correspondence table for the stronger [local formulation](../continuum-target.md). In particular track the group representation, the free-field quotient versus local labels on smooth connections, operator mixing and null relations, the total stress Ward identity, all prescribed ultraviolet coefficients, the trace test and the OPE with the required uniformity. Changing the reference after observing the answer would forfeit the intended identification. Existence for a supplied group and the full local `Problem tables` are different milestones.

## Attempt 1 · How the vacuum responds to the same disturbance

### The exact part

The [hypothesis](../rigidity.md) has a precise formulation. Remove the vacuum component of a probe, giving y. Write
$$
D(t)=\langle y,e^{-tH}y\rangle,\qquad M(t)=-D'(t)/D(t).
$$
M is the mean energy in the state filtered by half the time and normalized. It also measures the infinitesimal two-sided prediction loss. In the coherent semigroup model the squared prediction error before dividing by h is the expectation of $\tanh(hH)$ in that filtered state. This is a linear prediction experiment in a Hilbert space. It does not require simultaneous measurements of incompatible observables.

At a regulator with the SU(2) conventions of [balance](../../../ym/lean/ym_mass_gap/vacuum/balance.lean), write
$$
R_n=B_n+\kappa_n M_n/2+V_n=D_n''/D_n.
$$
The terms are bending, link curvature and signed vacuum response. The algebraic split is input at this level. In [the magnetic route](../../../ym/lean/ym_mass_gap/vacuum/magnetic.lean) it is derived from stronger ground-state and derivation hypotheses. The geometric realization still has to be provided.

If separated readings converge and the kinetic coefficient diverges, then at fixed positive time
$$
(B_n+V_n)/\kappa_n\longrightarrow-M(t)/2.
$$
Thus even a massive continuum theory must cancel the leading curvature. A fixed positive fraction of that diverging curvature surviving on a matched finite-energy probe would itself contradict the match. This is one of the most informative results of the project.

After refinement at fixed t, the ratio $R_n/M_n$ tends to $D''/(-D')$. This is the mean of E under the positive law proportional to $E e^{-tE}d\mu_y$. Its late-time limit is the visible lower edge. Multiplication by E preserves that edge for a centered nonzero probe even when the edge is zero. For instance $D(t)=(1+t)^{-1}$ has $M=1/(1+t)$ and $R/M=2/(1+t)$. Every finite reading is positive while the spectrum reaches zero. The [sector theorem](../../../ym/lean/ym_mass_gap/vacuum/sector.lean) correctly requires one common threshold for a family whose span is dense.

### What the prediction and Gauss versions actually buy

* [Prediction](../../../ym/lean/ym_mass_gap/vacuum/prediction.lean) requires one spacing schedule and $B_n+V_n+(\kappa_n/2-\delta)q_n\ge0$ for each nonzero centered probe at arbitrarily late fixed times and then arbitrarily fine cutoffs. The subsequence may depend on the probe and time. The implication uses $q_n\le M_n$. This is stronger at finite spacing than the desired spectral inequality.
* [Spacing](../../../ym/lean/ym_mass_gap/vacuum/spacing.lean) and [recovery](../../../ym/lean/ym_mass_gap/vacuum/recovery.lean) quantify that strength. For coherent readings, vanishing spacing and finite $\alpha=\liminf\kappa_n h_n^2$, passing at every rate below δ corresponds under the stated assumptions to $\Gamma_y-\alpha\Gamma_y^2/6\ge\delta$ for the tested probes. At zero α the test recovers the gap. A large α can exclude a massive system. The [incoherent example](../../../ym/lean/ym_mass_gap/vacuum/coherence.lean) shows why the time composition law matters. Do not spend the next research cycle optimizing the clock.
* [Gauss](../../../ym/lean/ym_mass_gap/vacuum/gauss.lean) uses more of the action's geometry. The [paper inequality](../bending/gauss-cost.md) forces mixed derivatives through noncommutation of color rotations. In the specified normalization the reduced expression is $8\kappa M/9+22\kappa^2D_0/15+V$. If discarded positive terms diverge while the exact cost stays finite, this lower estimate goes to minus infinity. Keep all terms that cancel at the target order.
* [Crossing](../crossing.md), [turning](../turning.md) and [self-rotor](../self-rotor.md) address the apparent freedom to follow a moving low-cost direction. The charged Casimir estimate controls an intermediate state. A pair of expensive colored insertions can return to a slow singlet. The modified double well is a concrete warning. The neutral connected four-point remainder is the object to bound.

### The strongest independent calculation to pursue

The charged equation $Hg_i=F_i$ for $g_i=X_i\log\psi$ and $F_i=-X_iV$ is useful because its source is known. The original force-only bound loses information. [magnetic_bounds.lean](../../../ym/lean/ym_mass_gap/vacuum/magnetic_bounds.lean) shows a two-site Gaussian with actual energy 2 and estimated floor −254/257. It also shows a loss growing like the square root of the number of copies and a local repair for decoupled copies. This is a stronger diagnosis than the earlier numerical note alone. The local estimate still contains an unknown far contact. [two_stars.lean](../../../ym/lean/ym_mass_gap/vacuum/two_stars.lean) gives a conditional small-branch detector bound $3\kappa/14$ at $0\le b<1/98$ and proves that a nontrivial matched detector must exit that branch as κ diverges.

I derived a [shell estimate](charged-shells.md) and [checked its local inequalities in Lean](../../../ym/analysis/tail.lean). A trial for the charged score gives a measurable squared residual using just force and equilibrium correlations. Different trials can be used at different distances. Read the bound together with its fourth-moment cost. Locality and decay sufficient for summing the errors in space still leave the more demanding physical accuracy after multiplication by κ. The next test is on coupled squares sharing a link, keeping the near terms signed and testing the bound on a known slow singlet.

### Stress as an alternative detector

[Recovery](../recovery.md) seeks to use the total stress because it translates every local disturbance. Under the Ward, locality and spectrum hypotheses its edge can locate the sector edge within a factor two. A generic scalar probe lacks that guarantee. [Descent](../descent.md), [construction](../construction.md) and [axis](../axis.md) turn the same idea into sufficient norm estimates. The dyadic formulation requires a mean at most $10^{-25}$ for arbitrarily large prefixes, yielding a passing scale with bound $1/(2L_j)$. Small vacuum two-point functions alone do not control the operator norm between arbitrary boundary states. [Shear](../shear.md), [rotation](../rotation.md), [row](../row.md) and [walls](../walls.md) refine how to measure it. Eliminating almost all interior links can leave a network carrying long-range fluctuations. The missing result is suppression on that network. I would keep this program as a way to reduce the family of probes if matching every word becomes the dominant obstruction.

## Attempt 2 · From thermal purity to a common physical scale

### The finite theorem is substantive

In the [torus conventions](../../../ym/lean/ym_mass_gap/torus/box.lean), t counts pairs of links. The actual short and long boxes are $(6t)^3\times2t$ and $(6t)^3\times4t$. These factors matter when comparing to a one-link clock. Define
$$
\Psi_t=2\log Z_S-\log Z_L\le 10^{-3}.
$$
In transfer language, normalize the positive block by its trace to get a density matrix ρ. Then $e^{-\Psi_t}=\mathrm{Tr}\,\rho^2$. Passing means almost all the thermal weight sits in one state. The hard volume step uses gluing, reversal, and exchange of temporal and spatial axes to propagate control to larger even cubes. [one_box](../../../ym/lean/ym_mass_gap/torus/box.lean) works with the actual Haar integrals and arbitrary compact groups under the listed topological and measure assumptions and class of actions. It gives the rate $c=\log(125/98)\simeq0.24335$ across the test block. A finite-system transfer gap by compactness alone would not have done this.

Suppose the same regulated actions admit passing boxes with $2a_nt_n\to\tau\in(0,\infty)$. [Match](../../../ym/lean/ym_mass_gap/torus/limit.lean) requires convergence of two consecutive correlation losses, at continuum step $2\tau$, on a dense test set. The squared contraction factor then yields $m\ge c/\tau$ through [from_boxes](../../../ym/lean/ym_mass_gap/final/boxes.lean). Neither a successful box at one spacing nor a new clock chosen to make every box look successful establishes this.

A useful check is the [three-time argument](../final/three-times.md). For $L_x(s)=D_x(s)-D_x(s+h)$ the desired inequality is
$$
L_x(s+h)\le e^{-h\delta} L_x(s).
$$
Subtract the right-hand side. The spectral multiplier is $e^{-sE}(1-e^{-hE})(e^{-hE}-e^{-h\delta})$. It is positive exactly in the forbidden open band. If that band has weight, a vector projected into it violates the test. Continuity extends from a dense set. This explains both the economy of three times and the demand for **all superpositions**, including cross terms. Individual basis vectors at three times do not suffice. The asymptotic vacuum argument can instead use individual probes with dense span because it excludes a spectral projection separately on each one.

### Where the second proof stops

The [thermal bridge](../thermal.md) has several ways to reach the same successful-box condition. They need different estimates.

1. **Physical response.** With L in individual links, the symmetric pressure $P_L=81\log Z(L^4)-\log Z((3L)^4)$ cancels any extensive vacuum counterterm. At $L=2t$, $P_L\le3/2000$ suffices. For SU(2) half trace, $P_L'=486L^4(\langle p\rangle_L-\langle p\rangle_{3L})$. The [control](../../../ym/lean/ym_mass_gap/thermal_bridge/scale.lean) asks in the corridor $e^{-L}<P_L<3/2000$ for
$$
P_L'\le\Phi'(b)P_L(z+C\sqrt z),\qquad z=-\log P_L .
$$
   The [calibration](../../../ym/lean/ym_mass_gap/thermal_bridge/trajectory.lean) must also bound the growth of Φ along the actual bare trajectory by $\log D_N+B$ in the prescribed units. The derivative of $-2\log(\sqrt z+C)$ along the pressure curve is exactly the normalized response. Crossing would spend order $\log L$ of this scale. This is why a fixed multiplicative loss in the leading coefficient can ruin physical scaling. The proof does not need monotonicity of the plaquette difference.
2. **The ladder.** The [first-crossing argument](../../../ym/lean/ym_mass_gap/torus/ladder.lean) shows that a bound growing only logarithmically in L over a bounded coupling interval can rule out a soft coupling there. This is a credible intermediate theorem. Even proving it on every finite interval gives no physical rate without controlling the dependence on the interval. [Weak coupling](../../../ym/lean/ym_mass_gap/torus/weak.lean) forces failure in any *fixed lattice box* for the sized actions. Increasing threshold couplings need not have the requisite growth.
3. **Calibration by construction.** The [adjoint calibration](../../../ym/lean/ym_mass_gap/final/boxes.lean) finds a passing sequence. There is no proof it follows the ultraviolet prescription. The adjoint action is blind to central elements. Even divergence and the correct leading logarithm would be insufficient. For example if the required coupling is $\sigma\log D$ and the crossing were $\sigma\log t-\sqrt{\log t}$, the slopes agree yet no fixed multiple of D reaches that crossing for large D. This is an illustration of the rate issue, not a prediction. [Crossing slope](../../../ym/lean/ym_mass_gap/thermal/crossing_slope.lean) constrains the opposite direction under its assumptions.
4. **Bulk, paths and strip.** The [bulk dichotomy](../../../ym/lean/ym_mass_gap/torus/bulk.lean) concerns the absolute finite-size remainder of log Z tending to zero, much stronger than the free energy per site converging. [Complex continuation](../../../ym/lean/ym_mass_gap/torus/strip.lean) requires common constants, the correct domain and a bound after subtracting the bulk term. A zero-free disc near zero, or finite-volume analyticity on the real axis, cannot justify this. [Blocked](../../../ym/lean/ym_mass_gap/torus/blocking.lean) assumes the exact endpoint relation and paths. It does not derive a closed family of blocked actions.
5. **Compare one fixed physical box across meshes.** The [refinement theorem](../../../ym/lean/ym_mass_gap/torus/scaling.lean) needs one certified starting value plus a cumulative upper error budget. The [paired-box calculation](paired-boxes.md) gives a new way to test this input. It includes a Lean bound, an analytic two-dimensional non-Abelian control and a negative test showing why simply reconnecting the time circles is too expensive. Exact blocking closes on single plaquettes in that control. Four-dimensional links couple several faces. That is the missing analysis.

**Priority within version 2.** I would attempt the physical pressure response and the fixed-box comparison first. The former specifies a sharp scaling target. The latter tests whether corrections can actually be built. In cases where a coarse-to-fine relative entropy accumulates extensively, discontinue that particular map and preserve the signed response program. Do not equate failure of an upper bound with a physical phase transition.

### Matching can fail independently of the scale estimate

The [periodic route](../../../ym/lean/ym_mass_gap/torus/cubes.lean) needs the normalized readings, a fourfold reflection bound and increasing spatial size relative to the test block. The quantifiers in `from_cubes` allow separate witnesses for each state. A physical implementation should construct all of them from the same action, clocks and field prescription. Similarly `Match` by itself places no microscopic locality requirement on its probe map. Under the assumed convergence the spectral inference is valid. The interpretation needs provenance.

The [positive-time proposal](../wightman/positive-time.md) is the right place to work. Establish separated smeared insertions first. Prove density, the continuation and the matching of products with common regulators and time orientation. Control the reflected fourfold terms and pass from a periodic mixture to the selected phase. One averaged inequality for a mixture can hide a slow component. The proposed argument uses repeated comparisons, positivity, continuity and support. Track the subsequence of periods before using arbitrarily fine cutoffs at fixed period. A joint diagonal limit cannot be silently substituted for that order.

## What the rest of the project contributes

| Work | What carries forward | Boundary |
|---|---|---|
| [76](../../../results/gromov-76-cartan-rigidity/README.md), [77](../../../results/gromov-77-microflexibility/README.md), [multiplicity](../../../results/gromov-77-multiplicity/README.md), [openness](../../../results/de-leo-smooth-openness/README.md) | Distinguish an inverse on observed data from motions in its kernel. Quantify correction after quotienting symmetries. | The Euclidean threshold $q=n(n+1)/2$ counts metric data. It predicts no energy in Yang–Mills. Equality is a separate multiplicity problem. |
| [42](../../../results/gromov-42-curved-targets/README.md), [nonlinear lifting](../../../results/gromov-42-smooth-targets/README.md), [shared methods](../../../methods/README.md), [higher PDE](../../../results/gromov-higher-order-pde/README.md) | Adjoint recovery, rank variation, jet avoidance and controlling a nonlinear remainder suggest how to design local corrections. | Generic finite-jet invertibility says little about rare sets weighted by an interacting measure or constants under refinement. Completing every remaining dimension is unnecessary for the present endpoint. |
| [Local](../../../results/gromov-local-embeddings/README.md), [Lorentz](../../../results/gromov-lorentzian-lifting/README.md), [equal metrics](../../../results/gromov-78-equal-metrics/README.md) | A prescribed bend suggests a specific stress measurement. [Helix](../../../ym/lean/ym_mass_gap/bending/helix.lean) uses geometry directly. | A local embedding, even a Lorentzian one, supplies neither the Yang–Mills vacuum nor its spectrum. |
| [Constraints](../../../constraints/README.md), [classical Yang–Mills](../overview.md) | Locality, obstruction spaces, sharp costs near degeneracy, Gauss gluing and explicit fields. | A classical covariant derivative and the quantum Hamiltonian are different operators on different spaces. |
| [Quantum experiments](../../../quantum/README.md), [transfer](../../../quantum/lean/gromov/quantum/transfer.lean) | Specify the observable algebra, invisible directions, allowed motions and repair norm. | Bounded repairs of the full centered transfer block already characterize the gap. A chosen counting-measure quantization does not select the Wilson law. |
| [Weak plaquettes](../../quantum/plaquettes.md), [slabs](../../quantum/wilson-slabs.md), [wrapping](../../quantum/wrapping.md), [slab angle](../../quantum/slab-angle.md) | Concrete response estimates for restricted sources or parts of an interpolation. | Normalizing after propagation can amplify a tiny slow component. Selected couplings, endpoint control and full trajectory control are distinct. |
| [Strong coupling](../../../ym/lean/ym_mass_gap/lattice/wilson4_d.lean), [survival](../../../ym/lean/ym_mass_gap/lattice/survival.lean), [crossover](../crossover.md) | A genuine SU(2) infinite-lattice OS result for $0<\beta<1/72$, with rate $-\log(72\beta)$ in lattice units. Survival tests expose the need for nonzero physical correlations. | At fixed strong coupling and vanishing spacing, a fixed physical time contains infinitely many steps. The old unrestricted crossover witness can sample the desired semigroup itself. |
| [Matrix valley](../bending/matrix-valley.md), [weak box](../bending/weak-box.md), [three colors](../bending/three.md) | A physical mechanism in restricted models, warnings about flat directions and visible sectors, and fixed-spacing operator estimates. | The homogeneous model drops spatial modes. The weak-box estimate assumes a restrictive volume regime. The SU(3) paper realization and scalar checks are separate. |

The distinction is visible in the [inventory](../../../ym/analysis/inventory.tsv). Under a syntactic scan the final import closure has 282 local files. The vacuum module reaches 211, including 51 from 77-micro. The boxes endpoint reaches 87, with just the classical calculus and Yang–Mills definitions from constraints outside ym and quantum. Imports may bring in unused declarations. They establish neither necessity nor a derivation of the quantum result from the geometry.

## Why might a gap exist?

I interpret “chronodynamics” as quantum chromodynamics. The Clay target here is pure gauge theory, with SU(3) the gluonic case relevant to QCD. Quarks, explicit quark masses and the chiral limit change the spectrum. This program should state its explanation first for pure Yang–Mills.

Classically a field restricted to commuting color directions can avoid a commutator cost. When a noncommuting transverse direction fluctuates, keeping that fluctuation narrow costs kinetic energy. The [matrix calculation](../bending/matrix-valley.md) makes that reasoning quantitative in a homogeneous system. In the full field theory a disturbance can instead spread, rotate its color locally, correlate many cells or tunnel between configurations. The vacuum can reorganize along with it. Running of the coupling can define a physical scale Λ. That fact alone leaves open whether the dimensionless ratio $m/\Lambda$ is strictly positive.

A precise candidate explanation is that the **non-Abelian constraints on spatially correlated fluctuations leave a strictly positive energy after the optimal vacuum readjustment of every normalized neutral disturbance**. The first version asks which term prevents complete cancellation. The second asks whether the number and weight of low excitations on a physical box are small enough to prevent their return as the system grows. The two questions become a joint explanation only when the regulated observables match. [of_windows](../../../ym/lean/ym_mass_gap/final/windows.lean) identifies three matching readings. It does not derive either input from the other.

A serious negative control is the four-dimensional Abelian Coulomb regime, alongside a neutral double well and decoupled copies. A mechanism that can never distinguish those cases has omitted some essential dynamics. Similarly, neither a trace anomaly by itself, the cost of a colored leg, nor a positive string tension measurement in an external-source sector excludes all neutral states with energies near zero.

## A practical sequence of results

1. **Freeze one SU(2) action and one independent physical clock.** Record the precise relationship between Wilson β, the lattice stride, the Hamiltonian coefficient κ and the continuum units. If using different regulators, leave that relation open until proved. Pick one construction and one subsequence protocol. Do not tune the coupling against the quantity to be bounded.
2. **Construct the observable map.** Start with one smeared curvature-pair word, its polarization with another word and the three reflected readings. Prove the bound required for fourfold reflection. Then extend to finite words and a total family. Write the intermediate theorem conditional only on named external construction results.
3. **Attempt one dynamical estimate on that same action.** Test the normalized pressure derivative on the crossing corridor with correlated uncertainties. Separately test a local correction on the fixed physical box. Raw independent estimates of two O(1) mean plaquettes are a poor strategy for an $O(L^{-4})$ difference. Numerical failures are informative. A positive numerical fit needs certified tails and explicit analytic error control.
4. **Run the charged-shell program in parallel as mathematics.** Obtain a volume-uniform bound on a coupled graph, then test physical accuracy on the slowest neutral modes. Compare to the three thermal readings only after matching the two regulators. An estimate on a fixed graph can falsify the method but cannot settle the target.
5. **Promote only an independently derived physical bound.** A passing sequence on the prescribed trajectory plus the continuum identification would constitute a serious single-group result. Audit the ultraviolet and field obligations before generalizing to other compact simple groups. Track normalization of the Casimir, the center, faithful versus adjoint actions and local sector selection separately.

**My criterion for the next milestone** is a proof that exploits the non-Abelian action and remains informative while both the number of links across a fixed physical interval and the physical volume can grow. A first result with one of those limits still fixed is worth reporting with that scope. A new equivalence to the full gap is chiefly useful if it identifies a quantity that can actually be estimated.

## Scope of verification

I used the live working tree, including untracked files. I did not synchronize the other checkout or alter the original proofs. Several central files, including the torus directory and later vacuum improvements, were untracked at review time. A clean checkout may lack them. Preserve them in a reproducible snapshot before circulating the claims.

The [inventory script](../../../ym/analysis/inventory.py) records file hashes, names, headings and import reachability for the pre-existing non-hidden tree outside this analysis directory. It counts 1,845 Lean files, 202 Markdown files and 61 Python files. I examined the main statements, dependencies, selected implementations, notes and failure examples. This is not a line-by-line independent validation of every geometry proof, informal argument, experiment or claim of originality. I did not rerun every regional target. I did not modify the global verification registry.

The final endpoint check passed 65 audited roots and all four kernels. The pinned Wightman interface comparison passed four roots and all four kernels. The new standalone files were checked by Lean with warnings as errors and explicit axiom prints. The control script checks the formulas against direct convolution and 4,096 configurations on a small torus. The analytic trial constructions beyond the Lean statements are paper arguments for review. See [check record](checks.md).
