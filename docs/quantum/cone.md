# Uniform local correction of spatial differences

[Refinement](refinement.md) · [Lean imports](../../quantum/lean/gromov/quantum/lattice_cone.lean) · [Statements](../../quantum/lean/gromov/quantum/lattice_cone/statement_audit.lean) · [Checks](../../quantum/experiments/cone.py)

The obstruction in the [two-mode test](refinement.md#why-a-successful-microscopic-correction-can-miss-the-gap) is a tiny slow component that dominates after time propagation. The estimate below applies to **any physical vector**, including a vector normalized after arbitrarily long propagation. It controls spatial differences along one chosen axis. The low-momentum part that is almost unchanged by such differences remains the main problem.

**Scope.** We give a paper construction of a translation-invariant infinite-volume Wilson Gibbs state at each fixed coupling, chosen to admit two reflection directions. The implication from two Hilbert-space representations to a uniform physical estimate is formalized in Lean, as are the planar cutoff estimates and the scalar spectral calculations. The Gibbs measure construction, the identification of the two representations and the joint spectral theorem step are on paper. No uniqueness or identification with a prescribed continuum trajectory is assumed.

## 1. What can be corrected?

Let $T_0$ be the positive one-step time transfer, $U$ translation by one spatial step on a chosen axis. Fix **any** integer block length $L\ge1$. Write $T=T_0^L$ and $S=U^L$. In the state constructed below,
$$
 \boxed{\quad\|(I-S)T^{s+2}x\|^2\le\frac{8}{s+1}\|x\|^2
       \quad(s=0,1,\ldots).\quad} \tag{1}
$$
Neither the support nor the ordinary path variance enters. Two consequences give local corrections in different senses.

* If $\|x-Sx\|^2\ge d\|x\|^2$, the approximate solution $y=x$ for $I-T^{s+2}$ has squared relative residual at most $1-(d-8/(s+1))/4$. This follows from the parallelogram law and contraction on $x+Sx$. For $d=2,\ s=7$ the factor is $3/4$. The same label suffices, without any added support. See [`Tilt.repair`](../../quantum/lean/gromov/quantum/propagation.lean).
* For a prescribed spatial difference $f=(I-S)z$, however small, take
  $$
    y_N=\sum_{j=0}^{N-1}T^j(I-S)z.
  $$
  Its cost and residual satisfy
  $$
   \boxed{\quad\|y_N\|\le36\pi\|z\|,\qquad
   \|f-(I-T)y_N\|\le\frac{36\pi}{N+1}\|z\|.\quad} \tag{2}
  $$
  The bounds are relative to the **primitive** $z$. If it is a local gauge-invariant word, the correction uses just two spatial translates and $N$ time translates. If $aL$ is bounded in physical units, a fixed tolerance in units of $\|z\|$ requires only a fixed physical slab. The exact limiting inverse on these differences is bounded in the same units, but need not be local.

The result holds for the isotropic four-dimensional Wilson action at all $\beta\ge0$. Use Haar probability and the normalized real trace in a fixed finite-dimensional unitary representation of a compact matrix group. The construction below needs only one time-space plane. For a faithful representation the [oscillating source argument](slab-angle.md#2-consequence-for-all-spatial-axes) and [mirror comparison](spatial-average.md) give the estimate simultaneously along all three axes in every translation-invariant Gibbs state. At $\beta=0$ permutation symmetry follows directly from product Haar.

## 2. Selecting a state with two mirrors

The ordinary periodic square has a problem for diagonal reflection. The far mirror can translate vertices along itself. A twisted seam can invalidate the needed positive pairing. The [tilted torus](polarization.md) solves that problem for pressure but changing shapes separately does not supply two representations of **one** correlation. Here we change the boundary construction.

Keep the chosen time-space plane $\mathbb Z^2$ infinite. Give the other two axes the same even period $M\ge4$. For simple nearest-neighbor random walk on the plane set
$$
 G_N(z)=\sum_{j=0}^{N}\Pr(X_j=z\mid X_0=0),\qquad h_N(z)=G_N(z)/G_N(0).
$$
Then $0\le h_N\le1$, it has finite support, and $h_N\to1$ at every fixed site. Indeed $G_N(0)$ diverges by the lower bound $(4n+1)^{-1}$ on the return probability at $2n$, and a first hit of $z$ leaves at most $N$ further steps. Alternatively the maximum principle puts the maximum at zero. Telescoping the walk equation gives
$$
 4h_N(z)-\sum_{d=\pm e_0,\pm e_1}h_N(z+d)
 =4\frac{\mathbf1_{z=0}-\Pr(X_{N+1}=z)}{G_N(0)},\qquad
 \|\Delta h_N\|_1\le 8/G_N(0). \tag{3}
$$
Because $h_N(0)=1$ and the neighboring defects from one are nonnegative, the vanishing Laplacian propagates convergence across any fixed number of steps. These assertions are [checked in Lean](../../quantum/lean/gromov/quantum/green.lean).

Extend $h_N$ to the half-grid of projected plaquette centers by bilinear interpolation. This preserves the planar symmetries and commutes with integer translation. On each fixed offset class the $\ell^1$ estimate (3) still holds by averaging. Weight a plaquette $p$ with projected center $z_p$ and normalized real trace $P_p$ by $\exp(\beta h_N(z_p)P_p)$. Only finitely many faces have nonzero coefficient. Outside take independent Haar links. Call the law $\mu$ and denote by $\mu_d$ its translate by one planar step, using the convention that the translated profile is $h_N(z+d)$.

**The signed estimate.** Let $v,w_d$ be the respective square roots of the normalized densities in ordinary product Haar $L^2$. The full log partition function $p_0$ is unchanged by translation. The overlap is $\exp(m_d-p_0)$ for the log partition function $m_d$ of the averaged profile. Jensen gives
$$
 m_d-p_0\ge \tfrac12\beta\sum_p\mathbb E_\mu[P_p]\,(h_N(z_p+d)-h_N(z_p)).
$$
The expectations here are the **same in all four directions**. Use $1-e^u\le-u$, sum first and only then take absolute values. With six orientations and $M^2$ transverse positions,
$$
  \sum_d\|v-w_d\|^2\le48\beta M^2/G_N(0). \tag{4}
$$
Equivalently, move the interpolation onto the face coefficients. At any planar vertex the sum of absolute coefficients is at most $6\beta M^2$. This gives exactly the input to [`Green.hellinger_bound`](../../quantum/lean/gromov/quantum/green.lean). Taking the absolute value on every first difference would lose the cancellation.

Choose $M\to\infty$ and $N$ with $M^2/G_N(0)\to0$ at fixed $\beta$. Equivalently take $N\to\infty$ first at each $M$, then $M\to\infty$. Compactness on each finite set and diagonal extraction give a local limit. The limit is a Gibbs state for the homogeneous Wilson action, since every finite conditional kernel depends continuously on finitely many links and those couplings tend to $\beta$. Transverse translation invariance holds already. Equation (4) and Cauchy–Schwarz give invariance under the two remaining generators. This is a state selection, with no assertion about every Gibbs state or the order of limits in a continuum construction.

**Reflection positivity.**

1. For the site mirrors through zero the profile is invariant. Condition on tangential links in the separating plane, or in both planes for a transverse periodic direction. The two halves are reflected product integrals. The single diagonal $m=t+x=0$ interchanges and reverses the two chosen axes. An elementary face meeting both open halves is necessarily in that plane of directions and splits along a diagonal into two transporters with common endpoints. The crossing trace is the real matrix inner product of those unitary transporters divided by the representation dimension. Its exponential at nonnegative coupling is a positive kernel by the tensor power series. All other faces are internal to a half or fixed. This is the [diagonal crossing calculation](polarization.md#3-cauchyschwarz-across-a-diagonal), here without a far seam.
2. For the time link mirror replace the profile by the average with its one-step translate chosen so the reflection plane is $t=1/2$. This gives the normalized geometric mean of $\mu$ and the translated law. Its total variation distance from $\mu$ tends to zero by (4), since $\|v w_d-v^2\|_1\le\|w_d-v\|_2$ and $\langle v,w_d\rangle\to1$. Integrate the crossing links on that mirror. The product of tangential dot-product kernels is positive and commutes with simultaneous boundary gauge transformations, including with location-dependent coefficients. Haar averaging one side is the commuting orthogonal gauge projection. This proves link reflection positivity on the usual half excluding crossing links. The same proof works in the spatial direction, while the two transverse directions already have constant profiles along their normals.
3. All of these inequalities pass on bounded local tests. Translation gives every integer site mirror and every integer diagonal mirror. In particular $m=1$ is available, even though its normal is not a lattice unit vector. We need only this one family of diagonals.

The construction uses no mixing or pressure regularity. For the $SU(2)$ case see also [the infinite-volume pressure estimate](transport.md) for what the coordinate mirrors imply about local plaquette tails.

## 3. Two descriptions of the same array

Use real gauge-invariant bounded local future labels first. Let $\theta$ be time reflection and $x=[F]$ the physical vector. Spatial translation gives a unitary $U$. The one-step time transfer is positive by link reflection. For the diagonal OS space take the positive half $t+x\ge0$ and translate by $(1,1)$. This gives a positive transfer $D_0$ since reflection through $m=1$ maps the shifted half back to the reflected unshifted one. Both shifts are contractions. For either shift the squared norms of successive translates are bounded by the ordinary second moment and log-convex by reflection Cauchy–Schwarz. This kills null labels under translation and forces monotonicity. The constant label is a unit fixed vector in both spaces.

Take $D=D_0^L$. For $k,i,j\ge0$ define
$$
 g_k(i,j)=\langle S^k x,T^{(2s+2)k+i+j} S^i x\rangle .
$$
At fixed $i$ this is a time-transfer matrix element with at least $sk$ initial steps and vector norm product at most $\|x\|^2$. At fixed $j$, the translations in $i$ advance diagonally. For every sufficiently large $k$ the entire ray has the form
$$
 g_k(i,j)=\langle u_{kj},D^{sk+i}v_{kj}\rangle_{\rm diag},
 \qquad \|u_{kj}\|\|v_{kj}\|\le\mathbb E |F|^2. \tag{5}
$$
To check the supports, before reflection into the diagonal space the left insertion is $\theta F$ translated by $(0,kL)$. On the right remove the displacement $(sk+i)L(1,1)$. The residual displacement is $((s+2)kL+jL,0)$. Thus the leftmost support of the right word in $m$ exceeds the rightmost support of the left word by at least $(k+j)L-O_F(1)$. Take an integer diagonal mirror between them. Translation identifies this mirror with zero and reflection moves the left test to its positive side. Ordinary Cauchy–Schwarz bounds the two diagonal norms independently of $i,j,k$. The ordinary norm may be very large compared with the physical one.

## 4. Finite differences remove the ordinary cost

Write $A,B$ for the forward shifts of the array in $i,j$. The difference $A-B$ moves spatially because both increments advance time equally. For a positive contraction $V$,
$$
 \|V^s(I-V)\|\le1/(s+1).
$$
Indeed the decreases of $\langle u,V^i u\rangle$ are nonnegative and decreasing. The first $s+1$ pay for the last one $s+1$ times. The operator is positive, so this bounds the norm. Thus every pure $k$th difference in either direction of the grid is bounded by $M_F/(s+1)^k$ with $M_F=\max(\mathbb E|F|^2,\|x\|^2)$, from (5) and the time representation.

Expand $(A-B)^{2k}=((A-I)+(I-B))^{2k}$. In each term at least $k$ differences use the same direction. Apply the pure estimate there and pay at most two for each of the other $k$ differences. The sum of the binomial coefficients is $4^k$. This gives [the grid estimate](../../quantum/lean/gromov/quantum/cone.lean)
$$
 |(A-B)^{2k}g_k(0,0)|\le M_F\left(\frac8{s+1}\right)^k .
$$
The left side is exactly $\|R^k x\|^2$ for $R=(S-I)T^{s+2}$. Indeed $(S-I)^*=-S^{-1}(S-I)$ and $S,T$ commute. The sign $(-1)^k$ disappears in absolute value. The numbers $a_k=\|R^kx\|^2$ satisfy $a_k^2\le a_0a_{2k}$. Iterating this inequality at $k=1,2,4,\ldots$ removes $M_F$ and ignores any finite number of exceptional powers. This proves (1), first on each local label, then on the entire completion by continuity. The [Lean proof](../../quantum/lean/gromov/quantum/propagation.lean) makes no assertion that the two OS spaces coincide. In particular a divergence of $\mathbb E|F|^2/\|x\|^2$ with the cutoff is harmless.

## 5. Joint spectrum and the actual correction

Complexify the physical space and use the joint spectral theorem for the commuting unitary $U$ and positive contraction $T_0$. Let $p\in[-\pi,\pi]$ be the translation phase and $q\in[0,1]$ the time ratio. From (1) at $s=7$,
$$
 (2-2\cos(Lp))q^{18L}\le1\qquad\text{for every }L\ge1.
$$
This holds on the joint spectral support by continuity. For $p\ne0$, choose $L=1$ when $|p|\ge\pi/2$ and otherwise $L=\lceil\pi/(2|p|)\rceil$. Then $\pi/2\le L|p|\le\pi$ and $q^{18L}\le1/2$. Bernoulli and the logarithm give respectively
$$
 \boxed{|p|\le36\pi(1-q),\qquad
  -\log q\ge\frac{\log2}{18\pi}|p| \quad(q>0).} \tag{6}
$$
The inequalities persist at $p=0$. They apply also to the joint spectrum of every blocked pair $S,T$, by using all multiples of the block. The [scalar Lean proof](../../quantum/lean/gromov/quantum/dispersion.lean) uses no spectral-measure regularity.

For that pair let $p,q$ now denote the blocked symbols. Multiply $|1-e^{ip}|\le36\pi(1-q)$ by the geometric sum and by $q^N$ to obtain (2), since $(N+1)(1-q)q^N\le1$. The sum converges on each $z$ by dominated convergence, with multiplier zero at $q=1$. The time residual is exactly $T^N(I-S)z$.

In physical units (6) gives $E\ge c|p_{\rm phys}|$ with $c=\log2/(18\pi)$, independent of coupling and spacing. For any normalized state, including one normalized **after** propagation, let $\eta$ be its spectral weight where $|p_{\rm phys}|\ge P>0$. At $b$ steps the same-support correction has squared residual at most
$$
 1-\eta(1-e^{-2cabP}).
$$
Thus any sequence of unit sources defeating contraction over fixed positive physical time must concentrate at zero **physical** momentum in the chosen direction. This is a necessary restriction even when the ordinary norms of label representatives diverge. Scaling the energy and phase by $1/a$ here is a statement at each cutoff, with no assumed existence of a continuum field.

## 6. The remaining zero-momentum problem

A useful consequence for the correction framework is that one can tolerate spatial difference errors. If at one fixed physical block
$$
 x=(I-T)y+(I-S)z+e,\quad
 \|y\|\le A\|x\|,\quad \|z\|\le B\|x\|,\quad \|e\|\le\varepsilon\|x\|,
$$
then $y+y_N(z)$ costs at most $(A+36\pi B)\|x\|$ and has relative error at most $\varepsilon+36\pi B/(N+1)$. Hence the remaining correction may be sought modulo translations **with a controlled primitive**. Merely knowing that a vector belongs to the closure of the differences does not give that bound.

There is no lower mass in (6). A nearest-neighbor massless Gaussian field has $E(p)=2\operatorname{arsinh}|\sin(p/2)|$ on this momentum axis, satisfies both reflection estimates and approaches zero. For comparison see [Qiu, §§2–4](https://arxiv.org/abs/2611.35889) on coordinate and diagonal mirrors in scaling limits of classical spin correlations. The argument here uses high finite differences of arbitrary local words at fixed lattice spacing. The positive-kernel method belongs to [the classical reflection positivity framework](https://www.math.caltech.edu/SimonPapers/93.pdf). We make no priority claim. An estimate pinning the energy of the remaining nearly homogeneous modes, and the identification with a nontrivial interacting continuum theory, are still needed.

## Verification

From `math/`, run `./verify.sh lattice-cone` and `uv run python -B quantum/experiments/cone.py`. On 16 December 2026 the [audit](../../quantum/lean/gromov/quantum/lattice_cone/audit.lean) checked 44 roots using only `propext`, `Classical.choice` and `Quot.sound`. The [statement checks](../../quantum/lean/gromov/quantum/lattice_cone/statement_audit.lean) expose the second transfer representation and the separate scalar symbol hypothesis. The script checks exact random walk and finite-difference identities, the massless dispersion and a two-mode example that escapes detection as its momentum concentrates at zero.
