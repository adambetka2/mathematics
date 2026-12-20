# Quantum rigidity and flexibility

[Classical experiment](../geometry/methods/unification.md) · [Lean imports](../../quantum/lean/gromov/quantum.lean) · [Two-qubit calculation](../../quantum/experiments/experiment.py) · [Time-block tests](blocks.md) · [Infinitesimal bending at the vacuum](vacuum-jet.md) · [Statement checks](../../quantum/lean/gromov/quantum/statement_audit.lean) · [Proof roots](../../quantum/lean/gromov/quantum/audit.lean)

**Which changes can we prescribe, which can we detect, and how much does either cost?** A quantum experiment needs three choices before we can answer. Specify the state space, the measurements and the allowed operations. Changing just one can reverse the answer.

Consider a pair of qubits. Measure the three Pauli expectations of the first qubit on separately prepared copies. Can we recover the correlation $Z\otimes Z$? The following states share both one-qubit marginals, yet the correlation is $+1$ in one and $-1$ in the other.

$$
\rho_\pm=\tfrac14(I\pm Z\otimes Z).
$$

| Pulses available before reading qubit 1 | Independent readings through successive depths | Directions still invisible |
| --- | --- | --- |
| Hadamard and phase on qubit 1 | 3 | 12 |
| Also swap the qubits | 3, 6 | 9 |
| Also allow CNOT from 1 to 2 | 3, 8, 12, 15 | 0 |

In the last row, apply CNOT, swap, then measure $Z$ on qubit 1. The resulting expectation is exactly the original $Z\otimes Z$. The [calculation](../../quantum/experiments/experiment.py) uses symbolic matrices, checks the decoder and verifies that the final span is closed under every allowed pulse. Below we explain why finite stopping works, why the same strategy fails for intrinsic metric probes, and what changes when the state approaches rank loss.

## 1. A finite experiment decides the whole controlled problem

Work in dimension $d$ with a density matrix $\rho$. Write a difference of states as $x\in V=\{x\in M_d(\mathbb C)\mid x=x^*,\ \mathrm{tr}\,x=0\}$. This is a real space of [dimension $d^2-1$](../../quantum/lean/gromov/quantum/states.lean). A list of Hermitian probes gives a real linear map $A$ with components $\mathrm{tr}(H_j x)$. Let $E$ be the target, possibly just one further expectation. Each command is a [unitary conjugation](../../quantum/lean/gromov/quantum/dynamics.lean) $T_i x=U_i xU_i^*$. A word $w$ means applying commands in order to a freshly prepared state, then measuring. Write $T_w$ for the resulting map.

**[Finite experiment theorem](../../quantum/lean/gromov/quantum/experiment.lean).** Put $k=\dim\ker A$. There is one set $D$ of at most $k$ additional words, each of length at most $k$, such that the original readings and those after $D$ have the same kernel as the readings after **all** finite words. The alphabet can be infinite. The choice works simultaneously for every target and every reference state, including singular states.

For the stacked readings $S$ of this finite design there are two exclusive alternatives for each linear target.

* **Recovery.** Some real linear decoder $B$ satisfies $BS=E$. Add the known reference offset to recover the original expectation.
* **Flexibility.** There is an operator-norm unit vector $x\in V$ with $A T_w x=0$ for every word and $E x\ne0$. At every full-rank reference with $\rho\ge rI$, all states $\rho+t x$, $|t|\le r$, have identical controlled readings. Every nonzero $t$ changes the target.

The first alternative concerns classical processing of expectation values. It supplies no physical channel that reverses a measurement on a single copy. There is no assumption of joint measurement of noncommuting probes.

**Why it stops.** Replace the classical operation of differentiating the equations by applying another pulse before reading. The blind subspaces obey

$$
K_0=\ker A,\qquad K_{j+1}=K_0\cap\bigcap_i T_i^{-1}K_j .
$$

One equality makes $K_j$ invariant under every command. Each strict inclusion costs at least one dimension. After at most $k$ steps we therefore have the largest invariant subspace of $\ker A$. Starting at $K_0$, retain a word only if it cuts the current space down. This also takes at most $k$ choices. [Prolongation](../../quantum/lean/gromov/quantum/prolongation.lean) proves both arguments for arbitrary linear commands. The last step is the same factorization used for adjoint jets, $\ker S\subseteq\ker E\iff E=BS$.

**Both bounds are sharp for unitaries.** On $k+2$ levels measure every off-diagonal entry and the first population. Each complex coherence is a pair of real Hermitian readings. One command cycles the levels. Each further word can supply just one new population. Depth below $k$ misses the difference of the last two basis projectors. At depth $k$ the trace fixes the remaining population. [Cycle](../../quantum/lean/gromov/quantum/cycle.lean) proves nullity, completeness and both lower bounds. The counts concern additional settings and maximum pulse depth, independent of how many copies are needed to estimate an expectation.

## 2. Prescribing changes and measuring their cost

[Recovery](../../quantum/lean/gromov/quantum/recovery.lean) splits the real variation space using a right inverse $R$ on the attainable readings. The complementary projection $P=I-RA$ has image $\ker A$. Given $AR=I$ on the chosen data space, $\|R y\|\le C\|y\|$ and $\rho\ge rI$, we obtain an **exact** state and the desired change of readings whenever

$$
\sigma=\rho+R y+z,\qquad Az=0,\qquad C\|y\|+\|z\|\le r.
$$

This is a local prescription in the convex state space. A unitary orbit has the additional constraint of fixed spectrum. The operator norm controls positivity, including at the closed edge of this ball. The full rank-nullity count is $\dim\operatorname{im}A+\dim\ker A+1=d^2$.

For a scalar target $E$, a state ball of radius $r$ within that margin and additive reading error of norm at most $\varepsilon$, [Minimax](../../quantum/lean/gromov/quantum/minimax.lean) gives the exact worst-case error

$$
\inf_{b}\ \sup_{\|x\|\le r,\ \|w\|\le\varepsilon}
  |E x-b(Ax+w)|
=\sup_{\|x\|\le r,\ \|Ax\|\le\varepsilon}|E x|.
$$

The infimum ranges over arbitrary decoders. Opposite perturbations hidden by opposite noise give the lower bound. On the product of the state and noise balls, extend the target restricted to the kernel by Hahn–Banach without increasing its norm. The difference factors through the noisy data, so a linear decoder attains the bound. This models deterministic bounded error.

**Exact stopping can be a poor rule under noise.** In [the second example](../../quantum/experiments/experiment.py), restrict to $\rho(t)=(I+t Z\otimes Z)/4$, $|t|\le1$. A weak pulse $U=\exp(-i\theta\,Y\otimes Z/2)$ with $\tan(\theta/2)=1/1000$ gives the reading $t\sin(j\theta)$ after $j$ repetitions of $U$ followed by $X\otimes I$. At any nonzero response the exact kernel on this line has already vanished. For one reading with error at most $10^{-3}$, division by the response or the zero estimator gives the better bound $\min(1,10^{-3}/|\sin(j\theta)|)$. Opposite choices of $t$ hidden by the noise attain it.

| Pulse count | Response | Worst-case error |
| ---: | ---: | ---: |
| 1 | 0.00200000 | 0.50000050 |
| 10 | 0.01999866 | 0.05000335 |
| 100 | 0.19866927 | 0.00503349 |

## 3. Two ways a quantum constraint changes the answer

**Positivity at a face.** Let $P$ be an orthogonal projector, $P\rho=\rho$ and $\rho\ge rP$ for some $r>0$. Suppose the readings determine the weight of $Q=I-P$, equivalently $\ker A\subseteq\ker(x\mapsto\mathrm{tr}(Qx))$. Any competing state $\sigma$ at the same readings has $\mathrm{tr}(Q\sigma)=0$. Positivity forces $Q\sigma=0$, including the cross terms. Conversely every Hermitian direction supported on $P$ can move a small distance in both signs. The [exposed-face theorem](../../quantum/lean/gromov/quantum/faces.lean) therefore decides uniqueness of the target against competitors of **any rank** by

$$
\ker A\cap\{x:Qx=0\}\subseteq\ker E.
$$

The weight certificate is a hypothesis. Without it, a competitor can acquire population outside the original support.

[The qubit calculation](../../quantum/lean/gromov/quantum/boundary.lean) shows the sharp cost of a small leak. Measuring the second population $p=0$ pins the whole state to $|0\rangle\langle0|$. For $0\le p\le\delta\le1/2$, the best worst-case error for estimating Pauli $X$ from the exact $p$ is $2\sqrt{\delta(1-\delta)}$. Indeed $|\rho_{01}|^2\le p(1-p)$ by positivity. The pure kets $(\sqrt{1-\delta},\pm\sqrt{\delta})$ have the same population and attain opposite extremes. Rigidity at zero thus has only square-root stability here.

**Fixing operators.** In a complex unital Banach star algebra, let $\varphi$ be a continuous state and $M$ the measured operators. Restrict interventions to unitaries fixing each member of $M$ under conjugation. [Commutant](../../quantum/lean/gromov/quantum/commutant.lean) proves that such an intervention can move the state exactly when some self-adjoint $h\in M'$ and self-adjoint probe $b$ satisfy

$$
\left.\frac{d}{dt}\right|_{0}\varphi(e^{-ith}b e^{ith})=i\varphi(bh-hb)\ne0.
$$

Exponentiation gives an exact path. For the converse split a preserving unitary and a test into real and imaginary parts. Vanishing of all these commutators forces invariance under the unitary. On a qubit, fixing Pauli $X$ and the projector onto level zero fixes every state under these interventions. Two states can still agree on both expectations and disagree on Pauli $Y$. The two experiments quantify over different motions.

## 4. What the classical geometry contributes

Take the [classical anchored fibre](../geometry/methods/unification.md) of all smooth realizations of one metric that agree with the reference near a chosen point. A concrete kinematic choice assigns it the complex Hilbert space $\ell^2$ with counting measure. Distinct configurations are orthogonal. Under the original connected manifold, positive dimension and immersion hypotheses, with $s=n(n+1)/2$ and $q\ne s$, [Fibres](../../quantum/lean/gromov/quantum/fibres.lean) proves the following generic dichotomy.

* For $q<s$ each anchored sector is one-dimensional. Every bounded operator on it is scalar.
* For $q>s$ every nonempty open region missing the anchor supports an entire classical path with a common compact support and pairwise inequivalent realizations, even modulo rigid motions. It supplies orthogonal kets for arbitrary finite codes.

Every diagonal observable depending only on the metric and anchored germ acts as a scalar. On each finite code [Intrinsic](../../quantum/lean/gromov/quantum/intrinsic.lean) compresses it to $f(X)I$. For every family of unitary pulses internal to the code, every nonconstant real linear target has a blind line even after **all** finite words. The two-qubit experiment can succeed because it has access to additional probes.

This representation also gives an obstruction. A continuous normalized superposition rotates between endpoint kets with unchanged intrinsic readings. No strongly continuous operator path can follow all the intermediate sharp kets, even up to phase. Their overlap with the initial ket drops immediately to zero. A theory with continuous motion of localized wave packets needs additional structure, such as a measure and an evolution law. The equality case remains open.

## 5. The corresponding inverse for a quantum field

Pass to the Osterwalder–Schrader (OS) Hilbert space after removing null states. For a given positive symmetric transfer semigroup fixing the unit vacuum $\Omega$, choose one physical time $\tau>0$. On $\Omega^\perp$ put $D=I-T_\tau$ and $d=1-e^{-m\tau}$ with $m>0$. Fix any $0\le\varepsilon<1$.

[Transfer](../../quantum/lean/gromov/quantum/transfer.lean) proves the equivalence of the following tests for this system.

1. For all $t\ge0$, $\langle x,T_t x\rangle\le e^{-mt}\|x\|^2$ on the vacuum complement.
2. $\langle x,Dx\rangle\ge d\|x\|^2$, equivalently $\|Dx\|\ge d\|x\|$ there.
3. There is a bounded reduced inverse $R$ with $DR=RD=I-|\Omega\rangle\langle\Omega|$, $R\Omega=0$ and $\|R\|\le1/d$.
4. For each centered $x$ one can choose a correction $y$, possibly nonlinearly, satisfying
   $$
   \|x-Dy\|\le\varepsilon\|x\|,\qquad d\|y\|\le(1-\varepsilon)\|x\|.
   $$

The dual estimate $\|x\|^2\le\|x\|\|x-Dy\|+\|Dx\|\|y\|$ explains the price. If a candidate rate fails, one unit excitation defeats every repair at that price. Iterating one physical block and using dyadic Cauchy–Schwarz removes the rounding factor in the all-time bound.

The cylinder character model passes the repair test exactly for $m\le3g^2 L/8$. The four-dimensional Wilson result gives $\|R\|\le(1-72\beta)^{-1}$ for $0<\beta<1/72$ at **fixed spacing**. The [integration test](../../checks/integration.lean) applies this inverse to the existing nonzero centered plaquette.

The cutoff result `continuous_of_cutoff_repairs` requires a supplied continuum OS system. For every centered observable vector $x$ one needs cutoff vectors $v_j$ with $\|v_j\|\to\|x\|$ and $\|(I-T_j)v_j\|\to\|Dx\|$, and repair estimates along an unbounded subsequence with prices $d_j\to d$. The good subsequence can depend on the observable. The corrections need not converge. For physical blocks the squared change is a combination of autocorrelations at $0,\tau,2\tau$. A three-time check for one observable cannot certify the bound on a dense class.

The [finite matrix test](blocks.md) turns the last criterion into two positive-semidefinite inequalities for a chosen source space and trial corrections. The [symbolic example](../../quantum/experiments/blocks.py) passes on the visible sources with exactly the same correlation matrices while a missed excitation becomes arbitrarily slow.

**Open physics problem.** A static fibre cannot set the energy scale. On the same space one may assign any decay rate $m\ge0$ to the vacuum complement by taking $T_t=P_\Omega+e^{-mt}(I-P_\Omega)$. For [continuum Yang–Mills](../ym/bending/results.md) the dynamics and observable maps must come from the theory. We still need a nontrivial limit, a surviving excitation and a uniform physical estimate.

## Local corrections under refinement

[The refinement argument](refinement.md) relates a time-odd local reading to energy loss on the physical Hilbert space. A local change of variables can preserve every future reading while its odd component detects an excitation. [Three-slice currents](currents.md) and [time-odd observables](odd.md) give two tests for a uniform physical rate. The [Wilson pressure argument](plaquettes.md) gives affordable corrections on a restricted source space at selected isotropic weak couplings. The signal of those sources can vanish at positive time. The decisive test is on states normalized after propagation or smearing.

[Two reflection directions](cone.md) give a correction for spatial differences that still works on those normalized states. It is uniform in the coupling, mesh and support. Its price uses the norm before taking the difference. The [oscillating source argument](slab-angle.md) and [reflection comparison](spatial-average.md) extend the estimate to all three spatial axes in every translation-invariant Wilson Gibbs state for a faithful representation. The same calculation gives a time-local correction with a common price on fixed finite source spaces when the limiting spatial correlations cluster and the physical Gram matrix stays nonsingular. A sequence evading contraction must concentrate near zero physical momentum. A massless free field passes this bound, so an additional dynamical estimate is necessary.

[Electric response at zero momentum](zero-response.md) bounds how much of a normalized state’s angular gradient can be predicted from its neighbors and any ordered sequence of earlier links. An unsuppressed gradient after propagation requires a compensating magnetic force response. The estimates leave the size of the full gradient open.

[Conditional stars](star-response.md) restrict the collective dependence needed for a large one-slice derivative. The [Gaussian bridge](gaussian-bridge.md) moves the state onto two neighboring slices and bounds the **entire** gradient there by its one-step loss. A [local resampling test](local-sweep.md) then compares $n$ transfer steps with $O(n^2)$ rounds of Wilson heat-bath updates, uniformly in coupling and volume. The [two-sided estimate](local-sweep.md#direct-local-trials) also bounds the transferred norm by a local fitting error and a sum of per-link costs. The [support and cost theorem](correction-radius.md) localizes any fixed improvement to a bounded physical neighborhood of the source. A uniform improvement on surviving sources remains to be proved.

[Compensating the slab interior](slab-interior.md) controls a modified interpolation at weak coupling and isolates a remaining interaction across the seam. [Neutral purity](neutral-purity.md) reduces the flux test to a neutral trace ratio and one opposite pair of twists. The available estimates do not reach boxes of fixed physical size under refinement.

[Paired flux sectors](flux-pair.md) give a sufficient test for the neutral gap using two finite tori at one coupling. It accommodates a [multiplet of low flux states](flux-phases.md) that need not occur in local readings. [Transverse reflection](twist-limit.md) compares local limits with and without center projection. The weak-coupling bound on neutral purity and sector overlap remains open.

[Spacelike displacements](rapidity.md) give an exact representation of Euclidean time loss. In a supplied relativistic theory, the spatial response of a single faithful ensemble after long propagation determines the full centered spectral threshold, including when it is zero. This uses a continuum average over boosts. A uniform positive Yang–Mills response is still needed.

## Infinitesimal bending at the vacuum

[The vacuum calculation](vacuum-jet.md) applies the metric-prescription question to pure quantum states. At a fixed vacuum the energy has zero first derivative in every direction. We prescribe the two quadratic coefficients instead, measuring distance from the vacuum and loss in one Euclidean time block.

The [sharp comparison theorem](../../quantum/lean/gromov/quantum/vacuum_jet.lean) equates a bound on the fractional change of loss under infinitesimal rotations with a lower bound comparing any two directions of equal length. It recovers the exact threshold on the two-dimensional Yang–Mills cylinder. A [two-time test](../../quantum/experiments/vacuum_jet.py) illustrates how a gapless component of weight $10^{-30}$ can escape detection for a long time. Establishing the bound from four-dimensional continuum gauge dynamics remains open.

## Changing the vacuum with a source

[Vacuum interactions](interactions.md) asks how much energy the field can release when a static source moves its ground state. For a centered probe $V$, divide that energy release by squared strength times $\langle V^2\rangle$. If the vectors $V\Omega$ are dense in the excitation space, the supremum of the weak-source responses is exactly the reciprocal gap. The [finite-strength theorem](../../quantum/lean/gromov/quantum/interactions/static.lean) works even if the lowest excited energy is never attained.

[Rigidity and flexibility in the vacuum](vacuum-balance.md) gives a criterion for lowering energy while fixing the full distribution of a set of readings. Two adjacent loops can retain $39/40$ of their leading interaction energy through changes in relative orientation alone. A loop around both squares can detect this correlation.

The [source inverse](vacuum-control.md) prescribes a full array of small plaquette means with constants independent of lattice volume. The [two-source experiment](vacuum-strip.md) leaves a positive leading interaction between distant faces even when every other elementary mean stays fixed. The $SU(2)$ derivations assume a fixed spatial cutoff. [Verification scope](vacuum-strip.md#verification).

[Relative orientations under refinement](thermal-response.md) converts separated Wilson action correlations into correlations of neighboring loop orientations. A bound on three such measurements at each step suffices for a uniform physical gap. The strong-coupling interval is controlled. Uniform control of their spatial sum at weak coupling remains open.

## Context and checks

The work draws on [controlled quantum observability](https://arxiv.org/abs/quant-ph/0307127), [dynamical tomography and recoverable expectations](https://arxiv.org/abs/2509.24636), [tomography under prior information](https://arxiv.org/abs/1109.5478), [positivity and strict completeness](https://arxiv.org/abs/1605.02109) and [optimal recovery on symmetric convex sets](https://foucart.github.io/publi/OR_NonlinearQ_v3.pdf). Scalar compression of the intrinsic probes alone gives no error-correction guarantee for arbitrary noise. The [Knill–Laflamme conditions](https://arxiv.org/abs/quant-ph/9604034) involve products of error operators. We make no priority claim.

Run the following from `math`. The Python examples use SymPy, NumPy, SciPy and mpmath. The optional plot uses Matplotlib.

```sh
lake build +gromov.quantum
./verify.sh quantum
./verify.sh interactions
./verify.sh vacuum-balance
./verify.sh thermal-response
./verify.sh refinement
./verify.sh lattice-cone
./verify.sh flux-pair
./verify.sh spatial-average
./verify.sh rapidity
./verify.sh gaussian-bridge
./verify.sh local-sweep
sh checks/integration.sh
uv run python -B quantum/experiments/experiment.py
uv run python -B quantum/experiments/blocks.py
uv run python -B quantum/experiments/vacuum_jet.py
uv run python -B quantum/experiments/interactions.py
uv run python -B quantum/experiments/vacuum_balance.py
uv run python -B quantum/experiments/thermal_response.py
uv run python -B quantum/experiments/currents.py
uv run python -B quantum/experiments/wilson_slabs.py
uv run python -B quantum/experiments/cone.py
uv run python -B quantum/experiments/wrapping.py
uv run python -B quantum/experiments/slab_angle.py
uv run python -B quantum/experiments/zero_response.py
uv run python -B quantum/experiments/flux_pair.py
uv run python -B quantum/experiments/spatial_average.py
uv run python -B quantum/experiments/rapidity.py
uv run python -B quantum/experiments/gaussian_bridge.py
uv run python -B quantum/experiments/locality_check.py
uv run python -B quantum/experiments/star_response.py
uv run python -B quantum/experiments/slab_interior.py
uv run python -B quantum/experiments/neutral_purity.py
```

The [interaction statements](../../quantum/lean/gromov/quantum/interactions/statement_audit.lean) include the static gap equivalence. The [vacuum calculation](vacuum-balance.md#checks-and-scope) separates the variational results from the gauge field calculation. The [flux hypotheses](../../quantum/lean/gromov/quantum/flux_pair/statement_audit.lean) are distinct from their Wilson application. Reflection and Gibbs-state arguments for spatial averages, along with the integral and continuum arguments for rapidity, remain on paper.
