# What can we change, and what can we detect?

[Results](../../README.md) · [Local inverses](../geometry/methods/unification.md) · [Einstein data](../constraints/observation.md) · [Quantum rigidity](../../quantum/README.md) · [Yang–Mills](../../ym/README.md)

Our starting question was whether different bends of an immersed spacetime could look identical to someone measuring only distances along it. We now have four ways to make the question precise. Each involves a choice of what we observe and a test for what the observation loses.

## 1. Which changes of geometry can we prescribe?

Write $L=D\Phi$ at the map of interest. A right inverse $R$ gives two identities.

$$
LR=I,\qquad P=I-RL,\qquad P^2=P,\qquad \operatorname{im}P=\ker L.
$$

We use $R$ to change the measured data and $P$ to move while preserving them to first order. To infer rigidity we must analyze the latter motions modulo symmetries. To obtain genuine nonlinear freedom we must also control the error of linearization. [Localized bendings](../geometry/methods/bendings.md) and [nonlinear constraint coordinates](../constraints/nonlinear.md) do this under different hypotheses.

One way to find $R$ is to let $A$ send a finite jet of an adjoint field $u$ to the differentiated equations for $L^*u$, and let $E$ extract $u$ at the point. In finite dimensions

$$
E(\ker A)=0\quad\Longleftrightarrow\quad E=BA\ \text{for some linear }B.
$$

Indeed $B(Az)=Ez$ is then well defined on the image and extends linearly. This pointwise argument leaves smooth dependence, uniform order and control near rank loss to be proved. When a smooth differential recovery rule $BL^*=I$ exists, formal transposition gives $R=B^*$. Reconstructing every derivative of $u$ can cost more than recovering its value.

**Three tests of this idea.** The [two proofs for the second-order metric operator](../geometry/pde/axis.md) keep one finite rule across the whole source. For [smooth curved targets](../geometry/nonlinear/next42.md) we can sometimes exclude a persistent defect even while another obstruction remains. For [Einstein data](../constraints/vacuum.md), differentiating the equations once restores missing rank in a vacuum example. The [projected Taylor calculation](../constraints/projected.md) then predicts which sources pay for a near symmetry.

### Why eleven dimensions entered the question

A spacetime metric in four dimensions has ten components. Eleven is the first target dimension strictly above that count. In signature $(10,1)$ we have [short lifting on the regular class](../../results/gromov-lorentzian-lifting/lean/gromov/lorentz/lorentzian_lifting.lean#L273). The [seven null bends](../../results/gromov-local-embeddings/lean/gromov/local_decomp/spacetime_germ/statement.lean) give a regular intrinsically flat germ. A [finite-order inverse on a ball](../../results/gromov-local-embeddings/lean/gromov/local_decomp/spacetime_germ/machine.lean) lets us apply the [local embedding argument](../../results/gromov-local-embeddings/lean/gromov/local_decomp/pseudo_embed.lean#L322) to every smooth metric germ of signature $(3,1)$. The outstanding smooth case $11\to67$ of item 42 has **source** dimension eleven and is a different question.

There is a useful check on the physics. Suppose an action depends on the immersion only through its metric. Write $e$ for its metric Euler–Lagrange expression. On a regular patch the immersion equation $L^*e=0$ forces $e=R^*L^*e=0$ by testing with compactly supported variations. So the freedom to bend by itself supplies neither a new force law nor an energy scale. A proposed physical effect needs additional structure and an observable that can distinguish it.

## 2. Can finite observations recover the geometry?

The [flat Einstein solver](../../constraints/lean/gromov/physics/einstein/flat_correction/solver.lean#L154) separates ten obstruction moments. On a particular varying vacuum background, [ten weighted measurements](../constraints/cost-law.md) and the norm of the source control the cost of a repair. Yet on the same nonlinear constraint surface, [any finite collection of continuous measurements](../constraints/observation.md) can miss two solutions with quantitatively separated curvature components. The distinction is between estimating the cost of reaching a fibre and identifying a point in it.

## 3. Which quantum changes stay invisible?

The [quantum framework](../../quantum/README.md) gives two continuations of the anchored experiment. First, place complex amplitudes on the classical realizations of one metric with one germ fixed. In this representation every intrinsic diagonal reading is scalar. Above the classical threshold the resulting localized subspaces have arbitrary finite dimension. Even allowing every unitary internal to such a subspace cannot reveal its state through these readings.

Second, choose additional observables and specify which operations are available. For density matrices the real variation space is traceless and Hermitian. Replace differentiated equations by readings after short sequences of unitary pulses. If the first experiment misses $k$ directions, [at most $k$ further sequences](../../quantum/lean/gromov/quantum/experiment.lean), each of length at most $k$, have the same kernel as all sequences together. A [cyclic shift](../../quantum/lean/gromov/quantum/cycle.lean) attains both bounds. As in the classical problem, finite recovery and a uniform bound on its cost are separate.

## 4. Does a quantum excitation survive at a physical scale?

For the Osterwalder–Schrader (OS) form, first quotient out zero-norm observations and complete. Then restrict the positive transfer operator to $v\perp\Omega$, where $\Omega$ is the vacuum. On this space a one-step bound at spacing $a$ and physical rate $\delta$ reads

$$
\langle v,(I-T_a)v\rangle \ge (1-e^{-\delta a})\lVert v\rVert^2.
$$

For a given OS semigroup we now have an [exact inverse criterion](../../quantum/lean/gromov/quantum/transfer.lean) for the [Dirichlet formulation](../../ym/lean/ym_mass_gap/lattice/mass_gap_transfer.lean). At a single physical time $\tau>0$, set $d=1-e^{-m\tau}$. A rate of at least $m>0$ is equivalent to an inverse of $I-T_\tau$ on the vacuum complement with norm at most $1/d$. Even source-dependent approximate corrections suffice if the cost falls in proportion to the required improvement. The classical adjoint, gauge directions, OS null space and vacuum line are distinct objects. No theorem here transfers classical rigidity into a quantum gap.

There are **two bounds to earn**. We want sufficiently fast decay to give a positive physical gap. We also need some fluctuation to remain at positive physical time. [Sampling a given semigroup](../ym/crossover.md) shows why the old abstract crossover assumption can hide the entire first bound. [Survival](../../ym/lean/ym_mass_gap/lattice/survival.lean) shows why a one-step estimate can be too strong for the second. With convergence of the specified correlations, if a centered vector survives and $m_k$ are proven one-step rates, then

$$
m_k < C a_k \quad\text{eventually}.
$$

Our Wilson estimate $m_k=-\log(72\beta_k)$ therefore rules out a surviving limit along any sequence staying uniformly below $1/72$. This tests one range of one estimate. It gives no critical coupling and leaves the weak-coupling problem open.

## What the tests showed

| Starting point | Result | Remaining question |
| --- | --- | --- |
| [Wilson observables](../../ym/lean/ym_mass_gap/lattice/excitation.lean) | The centered spatial plaquette has positive OS norm throughout the proved interval. Its one-step correlation is positive on a smaller interval. | Can a renormalized observable keep a nonzero correlation at a fixed physical time as the spacing shrinks? |
| [Block estimates](../../ym/lean/ym_mass_gap/lattice/survival.lean) | A fixed coupling in the proved interval rules out survival under the stated convergence assumptions. | For integer blocks with $b_k a_k\to\tau>0$, can we bound the centered block transfer by a contraction independent of the mesh while retaining a nonzero signal? |
| [Higher curvature derivatives](../../constraints/lean/gromov/physics/yang_mills/prolonged.lean) | A cubic connection loses rank in the first test and recovers it with $D_A^2F_A$. The resulting right inverse is gauge-covariant. | Which higher derivatives suffice at other singular connections? |
| [Weak Gauss law](../../constraints/lean/gromov/physics/yang_mills/weak_gauss.lean) | Three charges obstruct flat recovery. Along a specific family, each fixed charged source costs order $1/\lvert\varepsilon\rvert$ in the solution norm. | Which costs persist for nonlinear corrections in weak norms? |
| [Smooth item 42](../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/eleven.lean) | The moving obstruction is excluded at $11\to67$. A failure would have to be persistent. | Can we produce a universal multiplier that stays nonzero upon projection to the flat case? |

For a continuum claim we still need independently specified lattice dynamics and observable maps, a nontrivial limit, continuity at zero, the required field theory axioms and a uniform positive physical gap. The [Jaffe–Witten statement](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) covers every compact simple gauge group.

## Geometry behind the Euclidean and curved results

We fix one patch of a connected Euclidean immersion and ask whether we can move a second patch without changing the metric. Write $\Phi_h(f)=f^*h$, $L_f=d\Phi_h(f)$ and $s=n(n+1)/2$. We work with smooth manifolds without boundary and strong Whitney genericity. The comparison assumes the source admits an immersion.

* **Below $s$** we proved [Cartan rigidity, 76](../../results/gromov-76-cartan-rigidity/lean/gromov/rigidity/manifold.lean#L83). For a generic immersion, any smooth competitor inducing the same metric agrees locally up to a Euclidean motion. [On a connected domain](../../methods/lean/gromov/unification/continuation.lean) the motions agree. Fixing an open patch fixes the entire map. [Infinitesimal bendings](../../methods/lean/gromov/bendings/below.lean) are also restrictions of ambient infinitesimal motions.
* **Above $s$** we constructed [one finite-order differential rule](../../results/gromov-77-microflexibility/lean/gromov/micro.lean#L100) giving $L_fR_f=1$ throughout an open dense Euclidean family. This is the infinitesimal assertion of [77](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69). We separately proved [De Leo’s smooth openness statement](../../results/de-leo-smooth-openness/README.md), so every sufficiently small metric change is attained exactly nearby. [Parametric lifting](../../results/gromov-77-microflexibility/lean/gromov/lifting/conclusion.lean#L124) extends local isometric paths for one common short time over compact parameter spaces, assuming regular solutions and common open representatives.
* **At $s$** a [finite differential right inverse is impossible](../../results/gromov-77-microflexibility/lean/gromov/lower.lean#L59), even for one Euclidean map on a nonempty open patch. This leaves nonlinear openness and generic uniqueness at equality undecided in our work.

We can [move the second patch](../../methods/lean/gromov/unification/threshold.lean#L64) above the threshold. In fact, for every finite $k$ we can fit a continuous $[0,1]^k$ family of pairwise noncongruent realizations into any nonempty proper open region. The [second question numbered 77](../../results/gromov-77-multiplicity/README.md) is broader. We proved this for the metric of a generic smooth immersion, with the source parametrization fixed. Arbitrary prescribed metrics and analytic realizations remain separate questions.

## What connects the three problems

Wherever we have the inverse, $P_f=1-R_fL_f$ projects variations onto infinitesimal bendings. Locality keeps the correction within the original support. Around any point, let $m_k$ count the dimension of the span of derivative arrays of such localized bendings, using $0\le\alpha_i<k$ in every direction. We proved

$$
\lim_{k\to\infty}\frac{m_k}{k^n}=q-s.
$$

[This count](../../results/gromov-77-multiplicity/lean/gromov/freedom/density.lean#L60) works in curved targets wherever we have inversion. For regular Euclidean maps [actual initial velocities have the same finite derivative spans](../../results/gromov-77-multiplicity/lean/gromov/freedom/paths.lean). Thus $4\to11$ gives one independent degree of freedom per derivative index asymptotically. The [equivalences](../../results/gromov-77-multiplicity/lean/gromov/freedom/multiplicity.lean#L102) use the common dimension bound. No implication yet transfers all flat deformations to arbitrary curved targets.

## Exactly how much of 42 we have

[Gromov 42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) asks for generic **infinitesimal** inversion. Our [Lean definition](../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean#L94) allows any target signature. Put $r=q-s>0$.

1. For **every** smooth nondegenerate target metric we proved [the union of ranges](../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/range.lean#L17)
   $$
   n\le9\quad\text{or}\quad n\le3r+5\quad\text{or}\quad n\le\min(4r+3,3r+8).
   $$
2. In **every** dimension we proved [a sufficient condition on a common family of chart metrics](../geometry/curved/background.md). For example, on $\mathbb R^q$ it suffices that the metric coefficients belong to a finitely generated real algebra of smooth functions closed under coordinate derivatives. This covers [$(2+\sin y_1)I$ even at $10\to56$](../../results/gromov-42-curved-targets/lean/gromov/curved/background/periodic.lean#L105).
3. [`remaining42`](../../methods/lean/gromov/unification/background.lean#L63) isolates exactly the cases still required by our proof. The metric must lie outside that chart criterion and
   $$
   n\ge10,\quad 1\le r\le\lfloor(n-6)/3\rfloor,\quad
   (n\ge4r+4\ \text{or}\ n\ge3r+9).
   $$

## Earlier approach to $10\to56$

The [full proof](../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/ten_fifty_six_full.lean) supersedes this approach.

**First look for a single scalar bending that survives flattening.** Write $F^a(E)$ for the universal adjoint equations on a symmetric density $E$. We proved by [counting differentiated rows](../../results/gromov-42-curved-targets/lean/gromov/curved/syzygy/box.lean) that $q>s$ gives a nonzero polynomial relation
$$
\sum_{a,\alpha}c_{a\alpha}D^\alpha F^a(E)=0.
$$
[Transposing](../../results/gromov-42-curved-targets/lean/gromov/curved/syzygy/bending.lean#L63) produces an infinitesimal bending from a scalar input. If a highest-order coefficient survives at a jet, [some input moves the map there](../../results/gromov-42-curved-targets/lean/gromov/curved/syzygy/witness.lean#L78). More surprisingly, [a power of that same coefficient](../../results/gromov-42-curved-targets/lean/gromov/curved/syzygy/principal.lean#L144) lets us recover **every** density component from the selected rows. This supplies a local inverse wherever the coefficient is nonzero.

Our next test would compare ranks before and after setting the connection and all its derivatives to zero. We would seek a small family of rows with a maximal-rank minor still nonzero after flattening and a spare row of highest order. If the minor retains the full universal rank of this family, cofactors give a relation whose coefficient on the spare row survives. We would test small examples first, then seek a symbolic construction. A relation obtained only after flattening does not suffice.

**Then attack the possible kernel jump.** [The dilation theorem](../../results/gromov-42-curved-targets/lean/gromov/curved/dilation/criterion.lean#L84) gives two necessary alternatives for failure. One surviving coefficient would [eliminate persistence](../../results/gromov-42-curved-targets/lean/gromov/curved/syzygy/criterion.lean#L66), leaving a symbol kernel whose dimension jumps from one to two. At $10\to56$ the two-dimensional kernel already costs six of ten available conditions. We would combine [permutations of the same three rows](../geometry/curved/reorder.md) with [coupled third and fourth derivatives](../geometry/curved/coupled.md) and try to force a fifth independent condition beyond those six. We have no proof of that fifth condition. A failed rank test alone would provide no geometric counterexample.

For the full conjecture the stronger [`all_targets` criterion](../../results/gromov-42-curved-targets/lean/gromov/curved/syzygy/criterion.lean#L58) asks for a surviving highest-order coefficient at each exceptional prime lacking sufficient independent map tests. The [regional approach](../../results/gromov-42-curved-targets/lean/gromov/curved/region/laws.lean#L88) finds a smaller open region with finite tests inside any nonempty open chart region. The [regional program](../../results/gromov-42-curved-targets/lean/gromov/curved/region/program.lean#L71) supplies one correction rule there on jets passing its tests. Even if good regions are dense, maps can still be forced to cross the exceptional set.

These results concern induced metrics. They supply no gravitational field equation or evidence for the original gravity hypothesis.
