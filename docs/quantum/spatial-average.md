# Local corrections in every translation-invariant Wilson Gibbs state

[Source estimate](slab-angle.md) · [Momentum bound](cone.md) · [Lean](../../quantum/lean/gromov/quantum/spatial_average.lean) · [Statement checks](../../quantum/lean/gromov/quantum/spatial_average/statement_audit.lean)

**Paper argument for review.** For the four-dimensional isotropic $SU(2)$ Wilson interaction at any fixed $0<\beta<\infty$ we obtain the following conclusions.

1. Every translation-invariant Gibbs state has site, link and diagonal reflection positivity on local gauge-invariant observables. This removes the special boundary construction from the [cone argument](cone.md). The three spatial estimates hold in the same state.
2. In a translation-ergodic Gibbs state every centered physical vector has local approximate corrections to arbitrary relative accuracy. For a local source the correction uses only time translates of that source. An explicit cost uses a finite matrix of **spatial** correlations.
3. For each fixed finite source space whose limiting physical Gram matrix is positive definite and whose limiting spatial correlations cluster, the cost is uniform under refinement. It may grow with the source space. This distinction leaves the mass gap open.

The arguments also apply to a compact matrix group with the Wilson interaction from a faithful unitary representation and normalized real trace, using the density observation in [SlabAngle §2](slab-angle.md#2-consequence-for-all-spatial-axes). At $\beta=0$ the product law is immediate. The Lean proof checks the Hilbert-space correction and constants given the translated differences. The Gibbs and limiting arguments are on paper.

## 1. Moving the mirror away from the test

Write $\theta$ for a reflection, including complex conjugation on observables. The mirror can be an axial site or link plane, or $x_a\pm x_b=c$ with $c$ integral. For an axial link plane omit the crossing links from the half-space algebra. Take a continuous gauge-invariant local $F$ in one closed half and put
$$
 G=\operatorname{Re}((\theta F)F).
$$
This is a real reflection-even interaction. The expectation of $(\theta F)F$ in a translation-invariant Gibbs state $\mu$ is real by the [reflection symmetry argument](slab-angle.md#2-consequence-for-all-spatial-axes). Reflection symmetry alone does not determine its sign.

Let $m(z)$ be $z_a$ or $z_a\pm z_b$, the displacement of the mirror under translation by $z$. Choose an integer $R$ strictly larger than the normal support radius of $G$ around the original mirror. With $G_z=\tau_zG$, use two sets of translates
$$
 S_0=\sum_{m(z)=0\bmod 2R} G_z,\qquad
 S_1=\sum_{m(z)=R\bmod 2R} G_z.
$$
Use compatible periodic tori, tilted for the diagonals so the opposite mirror has no tangential shift. Take both mirror spacings divisible by $2R$. Write $P(A)$ for the finite log integral with added exponent $A$.

For $\lambda>0$ the perturbed measure with $A=-\lambda S_0$ has reflection positivity through every mirror of $S_1$. Indeed the term $S_0$ consists of interactions strictly inside the two halves paired by that reflection. Its weight factors as a half weight times its reflected copy. It never changes the crossing kernels. At a diagonal the [crossing square](polarization.md#3-cauchyschwarz-across-a-diagonal) contributes a positive dot-product kernel on the two paths. At a site one conditions on the shared tangential links. At a link mirror the usual dot-product kernels commute with Haar gauge projection on the boundary. All assertions include the opposite seam, and the torus can be chosen arbitrarily large compared with the support. Thus $\langle S_1\rangle_A\ge0$.

Convexity, or Jensen at the perturbed measure, gives
$$
 P(-\lambda S_0)\ \le\
 P(\lambda(S_1-S_0))-\lambda\langle S_1\rangle_A
 \ \le\ P(\lambda(S_1-S_0)).
$$
The signed mask on the right has sum zero along every line in direction $a$. By [the pressure estimate](slab-angle.md#1-removing-a-periodic-source-to-first-order), its limiting pressure increment is $o(\lambda)$. On the left the Gibbs conditional density in a large box costs only a boundary term compared to periodic conditions. Jensen in $\mu$ bounds the increment per vertex from below by $-\lambda\mu(G)/(2R)$. The limits are first volume to infinity, then $\lambda\downarrow0$, with $R$ fixed. Consequently
$$
 \boxed{\mu((\theta F)F)\ge0.}
$$
This argument does not require independence of two infinite half-spaces after conditioning on their common plane. Approximation on a fixed set of links extends it to bounded measurable local readings. By the [two-transfer estimate](cone.md#3-two-descriptions-of-the-same-array), every such state therefore has
$$
 -\log q\ \ge\ \frac{\log 2}{18\pi}\max_i |p_i|
$$
on the joint support of the one-step time transfer and the three spatial translations, in lattice units. Here $p_i\in[-\pi,\pi]$ and $0<q\le1$.

## 2. Why a translation-ergodic Gibbs state clusters

There is a useful strengthening of the periodic-source calculation. For a real continuous local observable $F$, any coordinate unit vector $e$ and cubes $\Lambda$ tending to the lattice,
$$
 \lim_{\Lambda\uparrow\mathbb Z^4}\
 \sup_{\nu\ {\rm Gibbs}}\frac1{|\Lambda|}
 \sum_{z\in\Lambda}|\nu(F_z)-\nu(F_{z+e})|=0 .
 \tag{1}
$$
The supremum includes Gibbs states with no translation symmetry. A single interface of zero density is compatible with (1).

Here are the uniformity details. One can first average $F$ over the finite set of vertex gauges touching its links. Local gauge changes preserve the Gibbs specifications, hence all the expectations. Use temporal gauge along $e$. Conditional on the temporal links, changing the remaining variables by temporal transport preserves their Haar measures. Inside any finite box their spatial-link conditional densities have the spin interaction of [SlabAngle §1](slab-angle.md#1-removing-a-periodic-source-to-first-order). Transport can be defined along each full line from a fixed reference level. The transformed local gauge-invariant word has the same local expression everywhere. For conditional identities, the change in finitely many spatial links involves only finitely many original spatial links once the temporal links are fixed.

Given $\epsilon>0$, approximate the expectation of the word at every translate to error $\epsilon$ by a fixed two-slice finite-spin insertion $G_H$ as there. This uses only the unperturbed conditional laws, with no bound needed on the norm of the approximant as $\epsilon\to0$. Choose $h_z$ to be the sign of the expectation difference of $F$ in (1), supported in the interior with a fixed collar for the insertions. Then
$$
 \sum_z h_z\,[\nu((G_H)_z)-\nu((G_H)_{z+e})]
 =\sum_z (h_z-h_{z-e})\nu((G_H)_z).
$$
A common offset of the approximant can be absorbed into the indices. The periodic extension by zero at the boundary has primitive bounded by one on every line, even when the coefficients vary across the box.

In the finite-spin trace argument only this primitive bound, $|h_z-h_{z-e}|\le2$, and a bounded number of transverse colors enter the exponential estimate. The symmetric insertions are conjugated by the bounded primitive. The skew insertions are orthogonal. One may use cubes of side a multiple of the fixed color periods, since the omitted strips have vanishing density. Thus the log moment of the right-hand source on a periodic spin box is bounded by $C_H\lambda^2|\Lambda|$ for sufficiently small $\lambda$, uniformly in the sign choices. Compare the unperturbed conditional density to that box by dropping boundary interactions, then apply Jensen. The average in (1) is at most
$$
 2\epsilon + C_H\lambda + O_H\left(\frac{|\partial\Lambda|}{\lambda|\Lambda|}\right).
$$
Take the volume limit, then $\lambda\downarrow0$, finally $\epsilon\downarrow0$. This proof supplies no rate uniform in $\beta$ or in word size.

Let $\mathcal T$ be the exterior tail sigma algebra and $\mu$ a translation-invariant Gibbs state. Conditional laws $\nu_\omega=\mu(\cdot\mid\mathcal T)(\omega)$ are Gibbs almost surely. Indeed the finite conditional kernel identities still hold after testing against a tail event, by the tower law. A countable determining class of continuous cylinder tests and exterior multipliers suffices simultaneously on all finite regions. One may construct these laws by the reverse martingale limits on a countable dense class on the compact configuration space.

Apply (1) to $\nu_\omega$ and integrate in $\omega$. Translation invariance makes the integrated summands equal since the tail is translation stable. Their common value must be zero. Thus each $\mathbb E_\mu[F\mid\mathcal T]$ is translation invariant almost surely. If $\mu$ is translation ergodic it is constant. By density this holds for all bounded observables, so the tail is trivial. In particular for each bounded local $F$,
$$
 \big\|\mathbb E_\mu[F\mid\text{outside }\Lambda]-\mu(F)\big\|_1\longrightarrow0 .
$$
This implies clustering against arbitrary uniformly bounded exterior tests, without a decay rate. In the time-reflection Hilbert space, a centered local vector $x$ therefore has $\langle x,S^j x\rangle\to0$ for any nonzero spatial step. The reflected word remains fixed while the other word recedes. Isometry and density extend this to all centered vectors. This also excludes an additional exact fixed vector of time translation in this space, by clustering in time. Spectral accumulation at one is still possible.

## 3. A finite correction and its price

Choose a positive integer block length $b$. Write $T$ for $b$ steps in time and $S$ for $b$ steps in one spatial direction. Take any $M\ge1$ and integer $s\ge0$, and put
$$
 A_M x=\frac1M\sum_{j=0}^{M-1}S^j x,\qquad
 N=(s+2)(M-1),\qquad y=\sum_{i=0}^{N-1}T^i x .
$$
For **every** physical vector,
$$
 \boxed{\quad \|y\|\le N\|x\|,\qquad
 \|x-(I-T)y\|\le\|A_M x\|+\sqrt{8/(s+1)}\,\|x\|.\quad} \tag{2}
$$
For $1\le j<M$, apply the [filtered estimate](../../quantum/lean/gromov/quantum/propagation.lean) at block length $jb$. It bounds $\|(S^j-I)T^{(s+2)j}x\|$ by the second term on the right. Contract the remaining $N-(s+2)j$ time steps. Now average over $j$, using $A_M T^N=T^N A_M$ and $x-(I-T)y=T^N x$. This is [`Cone.local_correction`](../../quantum/lean/gromov/quantum/spatial_average.lean). Neither a spatial average nor any inverse appears in the correction itself. For a local word it enlarges the support only in time. For a general vector the time sum need not be local. To obtain a local correction, first target half the desired residual, then replace the input to the time sum by a centered local vector $x'$ of the same norm with $\|x-x'\|$ below the remaining tolerance. This is possible by density and rescaling. The residual changes by at most $\|(I-T^N)(x-x')\|\le\|x-x'\|$ by positivity and contractivity. The cost bound is unchanged.

For a centered vector in an ergodic state,
$$
 \|A_M x\|^2=\frac{\|x\|^2}M+
  \frac2{M^2}\sum_{j=1}^{M-1}(M-j)\operatorname{Re}\langle x,S^jx\rangle
 \longrightarrow0 .
$$
Thus given $0<\varepsilon<1$ take $M$ so the first term of (2) is at most $\varepsilon\|x\|/2$, and $s+1\ge32/\varepsilon^2$. The integer $M$ measures the spatial averaging length **for this vector**, including when normalized after time propagation.

## 4. Refinement and the missing uniformity

Let $ab\to u>0$ under refinement. Consider a fixed finite list of centered cutoff vectors $x_i$ such that the matrices $G_{ij}(k)=\langle x_i,S^k x_j\rangle$ converge at every fixed integer $k\ge0$. Assume the limiting $G(0)$ is positive definite and every limiting entry tends to zero as $k\to\infty$. These are assumptions on the chosen physical normalization and limit. At one finite $M$ the limiting Gram matrix of $A_M x_i$ is then strictly below $\varepsilon^2G(0)/4$ as a quadratic form. Strictness persists for sufficiently fine meshes by convergence of the finitely many matrices involved. Equation (2) with the same $M,s$ works for **every linear combination**, at a common price $N$ and physical time extension at most $Nab$. This uses the infinite-volume cutoff states above. A finite torus at a varying cutoff needs a separate comparison.

One cannot simply demand a uniform spatial averaging length over the full space. Even a massive translation spectrum can have arbitrarily small spatial momentum. For vectors supported near $p=0$, a fixed $A_M$ is close to the identity whatever the energy. The [paired thermal criterion](flux-pair.md) targets precisely the time cost that the spatial argument misses. A uniform estimate on increasingly rich source spaces, a nontrivial continuum limit and the dynamical weak-coupling bound remain open.

## Numerical checks

[The check script](../../quantum/experiments/spatial_average.py) compares the two displaced sources on a finite ferromagnetic spin ring, including examples in which the pairing on a marked site becomes negative. It also checks the operator norm bound on a two-dimensional space of massless wave packets at four meshes. In that example $M=64$, $s=127$, and the same $N=8127$ gives a residual below one half on the fixed space. Concentrating a unit vector into a momentum interval of width parameter $10^{-6}$ raises the residual to $0.99595$ at that price. These are checks on the mechanism in simpler models. Run `uv run python -B quantum/experiments/spatial_average.py` and `./verify.sh spatial-average` from `math`.
