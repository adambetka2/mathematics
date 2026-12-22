# The local mass gap from real-time data

[`problem_iff_halving`](../../ym/lean/MassGap/Derived/Halving.lean) gives an equivalent form of the [local problem](final.md). Two tasks remain for each gauge presentation.

1. Supply the [real-time theory](../../ym/lean/MassGap/Derived/RealTimeModel.lean) in the conventions of the local reference tables.
2. Find a fixed positive integer time step $a$ for which the weighted correlation below halves at arbitrarily late indices.

[`RealTimeModel.atMass_iff`](../../ym/lean/MassGap/Derived/RealTimeModel.lean) preserves the sharp mass under reconstruction. The [pinned Wightman run](wightman.md#an-exact-test-on-any-one-refinement) has a separate three-time test on each individual word. It assumes `run.Realizes B`. Neither test establishes its own physical decay bound.

## A finite list at each time

Take any sequence $v_j$ with dense complex span. [Separability and cyclicity](../../ym/lean/MassGap/Derived/CompactSamples.lean) allow a choice of individual field words smeared with compactly supported tests. Write $y_j=v_j-\langle\Omega,v_j\rangle\Omega$. For a standard Cauchy variable $r$ and nonnegative integer $t$, set

$$
C_j(t)=\operatorname{Re}\Big\langle y_j,\mathbb E_r[U(tr,0,0,0)y_j]\Big\rangle,\qquad
W_k(t)=\sum_{j=0}^{k-1}\frac{2^{-j-1} C_j(t)}{1+\lVert y_j\rVert^2}.
$$

The [finite sum](../../ym/lean/MassGap/Derived/FiniteProbes.lean) is nonnegative and $W_k(0)\le 1$. Each term still requires an exact continuum correlation integrated over real time.

For **each** positive integer $a$, [`gap_iff_halving`](../../ym/lean/MassGap/Derived/Halving.lean) proves

$$
\text{no spectrum in }(0,\log(2)/a)
\quad\Longleftrightarrow\quad
\forall R\ \exists n\ge R,\quad
W_{an}\big(a(n+1)\big)\le\tfrac12 W_{an}(an).
$$

Both sums use the **same first $an$ probes**. A successful comparison [propagates backwards](../../ym/lean/MassGap/Derived/ReadingStep.lean) through that prefix. For $q=1/2$, the second difference with coefficients $1,-2q,q^2$ integrates a nonnegative exponential times $(e^{-aE}-q)^2$. Thus $W_{an}(an)\le 2^{-n}$. Every member of the chosen sequence eventually appears with a fixed positive weight, so positivity bounds it along the same unbounded sequence. Density gives the gap. Conversely, [the gap controls the extra time step](../../ym/lean/MassGap/Derived/ReadingGap.lean).

For an exact mass measurement, [`atMass_iff_reading`](../../ym/lean/MassGap/Derived/SharpReading.lean) proves $W_{k(n)}(n)^{1/n}\to e^{-m}$ precisely at the sharp positive mass $m$. In a gapless theory the limit is one. Here $k(n)$ can tend to infinity arbitrarily slowly.

### What a cutoff calculation must establish

Write $F(a,n,i)$ for a regulated observable at refinement index $i$. Suppose for each fixed $a,n$ it converges to $W_{an}(a(n+1))-\tfrac12 W_{an}(an)$. Then [`massive_iff_regulated_halving`](../../ym/lean/MassGap/Derived/Halving.lean) proves that a positive gap is equivalent to

$$
\exists a\ge1\quad \forall R\ \exists n\ge R\quad
\forall I\ \exists i\ge I,\qquad F(a,n,i)<0.
$$

The cutoff may depend on $n$, with no required convergence rate. A single diagonal choice $i=i(n)$ cannot certify this. For sufficiency, nonpositive values already give $m\ge\log(2)/a$ by [`mass_of_regulated_halving`](../../ym/lean/MassGap/Derived/Halving.lean). The converse may enlarge $a$ for strict negativity. Identifying a physical regulator, proving convergence and establishing the sign remain open.

## What the spectral construction derives

[`OneFrame`](../../ym/lean/MassGap/ContinuumBridge/OneFrame.lean) starts with additive unitary translations, continuous Lorentz covariance, and a common finite lower bound $b$ on $\operatorname{Im}\frac{d}{dt}\langle x,U(t,0,0,0)x\rangle|_{t=0}$ divided by $\lVert x\rVert^2$ wherever the derivative exists for nonzero $x$. The bound can be negative.

| Derived result | Argument |
|---|---|
| [Strong continuity of translations](../../ym/lean/MassGap/ContinuumBridge/TimeContinuity.lean) | Two oppositely boosted spatial shifts give a pure time shift. Boosting time shifts then gives spatial shifts. |
| [Finite joint energy–momentum laws](../../ym/lean/MassGap/ContinuumBridge/Joint.lean) | [Wave packets](../../ym/lean/MassGap/ContinuumBridge/Packets.lean) approximate unitary matrix coefficients. Mathlib’s [Plancherel theorem](../../ym/lean/MassGap/ContinuumBridge/Plancherel.lean), [Lévy convergence and Prokhorov compactness](../../ym/lean/MassGap/ContinuumBridge/Levy.lean) provide the measure. |
| [Forward cone](../../ym/lean/MassGap/ContinuumBridge/BoostCone.lean) | A [compact energy filter](../../ym/lean/MassGap/ContinuumBridge/TimeFilter.lean) rules out [support below $b$](../../ym/lean/MassGap/ContinuumBridge/LowerEnergy.lean). Covariance moves this bound to [all frames on a common support](../../ym/lean/MassGap/ContinuumBridge/Frames.lean). Opposite boosts force nonnegative energy. Three axes give the full cone. |
| [Euclidean semigroup and vacuum atom](../../ym/lean/MassGap/ContinuumBridge/RealTime.lean) | The [Cauchy characteristic function](../../ym/lean/MassGap/ContinuumBridge/Cauchy.lean) turns real-time characters into $e^{-tE}$ for $t,E\ge0$. With a unique invariant vacuum line the strong limit along integer times projects onto that line. |
| [Energy projections](../../ym/lean/MassGap/ContinuumBridge/EnergyProjection.lean) | Approximate indicator functions by [polynomials in $e^{-E}$](../../ym/lean/MassGap/ContinuumBridge/LaplaceDense.lean) simultaneously for finite sets of vectors. The strong limits are orthogonal projections with [countable additivity](../../ym/lean/MassGap/ContinuumBridge/ProjectionLaws.lean). |
| [Other interfaces](../../ym/lean/MassGap/Derived/SpectralLinks.lean) | The same projections work in the Euclidean and opposite-slice tests. The Euclidean rotation action remains an input. The $SU(2)$ opposite-slice bound $m\ge\log(5)/(2A)$ still requires recurrent angular calibration and matching to the same theory. |

The construction still needs a unit vacuum spanning the invariant vectors, [fields and stress](../../ym/lean/MassGap/ContinuumTarget/Fields.lean) with their locality, covariance, excitation, cyclicity and Ward conditions, the trace asymptotic, and the prescribed [ultraviolet and OPE data](../../ym/lean/MassGap/ContinuumTarget/ShortDistance.lean). The reference tables need independent justification.

An alternative [individual probe test](../../ym/lean/MassGap/QuantumRigidity/IndividualBudgets.lean) lets the starting time, observation times and integral bound for $\operatorname{Var}_t(E)/\mathbb E_t(E)^2$ depend on the probe. It requires a nonmeagre set of successes. A [Baire-generic probe](../../ym/lean/MassGap/Derived/Ratio.lean) sees the sharp edge through the limit of consecutive correlations. A particular chosen local field may miss it.

## Regulated vacuum estimates

* [Wilson virial](../../ym/lean/MassGap/Infrared/WilsonVirial.lean) derives the link Laplacian and the virial identity from the ground-state core, fundamental insertions, and the link dependence of the potential. For four incident faces, the [Lie-frame split](../../ym/lean/MassGap/Infrared/WilsonHessian.lean) gives $H_e+(N/4)G_e\le 2C_F b$, with $H_e$ the squared symmetric Hessian and $G_e$ the mean squared link gradient of the log vacuum. In $SU(2)$ this gives $H_e+G_e/2\le 3b/2$ and $G_e\le\min(3b,\sqrt{9b/8})$. These estimates still require a regulated core realizing the equations.
* [Cubic Gauss counting](../../ym/lean/MassGap/Vacuum/Assembly/CubicGauss.lean) bounds the incident squared norm by $47/8$ times the disjoint one on side five and $41/7$ times it on larger tori. For matched frames, an excited detector and divergent kinetic scale, this rules out the reduced Gauss test. It leaves the signed vacuum response open.

## Verification

Run `./verify.sh ym-derived` at the repository root for the [import module](../../ym/lean/MassGap/Derived.lean), [statement checks](../../ym/lean/MassGap/Derived/StatementAudit.lean), [axiom audit](../../ym/lean/MassGap/Derived/Audit.lean) and independent kernel replay. The existing `./verify.sh ym-final` checks the original endpoint separately.
