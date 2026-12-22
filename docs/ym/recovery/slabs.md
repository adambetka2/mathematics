# The two boundaries and a constructive sufficient inequality

[Overview](../recovery.md) · [One test per box](test.md) · [Recovery](recovery.md)

## 1. An identity on the actual Wilson measure

Work at finite cutoff on a periodic box of temporal circumference $2L$. Use a physical block step $b$ rounded to lattice units. Let $U_s$ denote **all spatial links** in the plane at time $s$. Write $\Pi_s$ for conditional expectation given the two planes $\Sigma_s=(U_s,U_{s+L})$. The symbol $L$ here denotes the half-period, unrelated to the tile size of the short-distance comparison.

The Wilson action is a sum over faces. Conditioning on two slices separates the two open time arcs including the temporal links in each. For opposite slices the two halves are reflected copies. Thus the reflected norm of [the stress difference](test.md) is $D_n=\|\Pi_0 G_n\|_2^2$. All norms below are ordinary probability norms, with no division by the cutoff.

Fix $n$ such that $G=G_{n+1}$ lies inside the arc $(b,L)$. Use
$$
Y=\mathbb E[G\mid U_b,U_L].
$$
Conditional independence of this arc from its complement given its end slices implies $\Pi_0 G=\Pi_0Y$ and $\Pi_b G=\Pi_bY$. Translation invariance gives $\|\Pi_b G\|^2=D_n$. Consequently
$$
\boxed{D_n-D_{n+1}
=\underbrace{\|(I-\Pi_0)Y\|^2}_{\text{near boundary loss}}
-\underbrace{\|(I-\Pi_b)Y\|^2}_{\text{far boundary loss}}.} \tag{1}
$$
In the first term $U_L$ is retained and $U_b$ is averaged out. In the second $U_b$ is retained and $U_L$ is averaged out. Both losses are nonnegative. The sign of their difference matters. This identity is exact without assumptions about a phase, a continuum limit or a mixing time.

## 2. A sufficient condition with room for approximation

Seek a real gauge-invariant predictor $v=v(U_b)$ and let
$$
W=\|(I-\Pi_0)v\|,\qquad e=\|Y-v\|.
$$
Since $v$ is measurable at $\Sigma_b$, the far loss is at most $e^2$. The near loss is at least $(W-e)_+^2$. When $e<W/2$ this gives
$$
D_n-D_{n+1}\ge W^2-2We.
$$
It suffices on the selected sequence of boxes to find nonzero $v$ and constants $\eta>0$, $0\le\theta<1/2$ independent of both cutoffs with
$$
W\ge \eta\|v\|,\qquad e\le\theta W.
\tag{2}
$$
Then $D_n\le(\|v\|+e)^2\le(1+\theta)^2\|v\|^2$, so [the required contraction](test.md) follows with
$$
q=1-\frac{(1-2\theta)\eta^2}{(1+\theta)^2}.
\tag{3}
$$
If this gives zero, use any larger $q<1$. This suffices for a lower mass bound in the continuum under that note's assumptions. We are asking how much of one predicted signal a physical slab erases. A uniform estimate for every boundary observable is stronger than we need.

One natural choice is $v=\mathbb E[G\mid U_b]$, the least-squares predictor using just that slice. It minimizes $e$, though it may not maximize $W$. In this case $e^2$ is the gain from also seeing $U_L$. This interpretation suggests checking how the two numbers vary with increasing distance to the far plane before attempting a uniform proof.

## 3. Replace conditional expectations by trial fields

There is a way to prove (2) using only unconditional finite Wilson integrals. This is the connection with our earlier work on differential right inverses. It uses a different operator.

Write the density as $Z^{-1}e^{-S}$ against product Haar, and choose left-invariant derivatives $X_\ell^i$ on a set $J$ of links, in an orthonormal Lie algebra basis. Define the adjoint
$$
\mathcal D_J^*u=\sum_{\ell\in J,i}\big[(X_\ell^i S)u_\ell^i-X_\ell^i u_\ell^i\big].
$$
Haar integration by parts gives $\mathbb E[f\mathcal D_J^*u]=\mathbb E[\mathcal D_J f\cdot u]$. The adjoint therefore has conditional mean zero given every link outside $J$. Vector fields may depend on **all** links.

* Take $J$ disjoint from $\Sigma_0$ and $Z=\mathcal D_J^*u\ne0$. Then $\Pi_0 Z=0$ and
  $$
  W\ge w:=\frac{|\mathbb E[\mathcal D_Jv\cdot u]|}{\|Z\|}.
  $$
  The useful starting choice for $J$ is the slab between the fixed planes that contains $U_b$. Taking derivatives only on the fresh time slice could give a vanishing fraction as the mesh shrinks.
* Take $K$ disjoint from the spatial links at $b,L$. With any trial field $j$,
  $$
  e\le r:=\|G-v-\mathcal D_K^*j\|.
  $$
  Indeed condition this residual on the two end slices. Conditional expectation contracts the norm and kills the adjoint term.

Thus $w\ge\eta\|v\|$ and $r\le\theta w$ certify (2). The fields can be chosen separately. No bound on $\|j\|$ is required. The hard error is **relative to the small signal** $w$. An absolute approximation error that merely tends to zero cannot suffice.

There is no hidden finite-dimensional solvability assumption in these tests. If the group is connected and $J$ contains every unfixed link, the closed span of the adjoint images equals the orthogonal complement of the functions of the fixed links. Indeed a function perpendicular to all such images has all those weak derivatives zero by testing with smooth fields. The smooth positive Wilson density is bounded above and below at fixed box and cutoff, and smooth Haar tests can absorb it. Invariance under the resulting one-parameter subgroups then gives independence of those coordinates almost everywhere. Orthogonal complementation proves the assertion. This permits near-optimal recovery at fixed box, with **no** uniform estimate implied.

Another useful formula for real gradient trial fields $u=\mathcal D_J v$ is
$$
w^2=\frac{(\mathbb E|\mathcal D_J v|^2)^2}{\mathbb E|\mathcal D_J^*\mathcal D_J v|^2}.
$$
More generally one can optimize over a span of smooth trial fields by a positive Gram system. For trial images $Z_i$ with $A_{ij}=\mathbb E[Z_i Z_j]$ and $c_i=\mathbb E[vZ_i]$, the optimal squared lower bound is $c^\top A^+c$. For the residual, use the same least-squares formula with $G-v$ in place of $v$ and subtract the captured norm from $\|G-v\|^2$. Contact subtractions and cancellation can make that latter computation ill-conditioned. Computing a residual directly is preferable.

## 4. Falsification in a solvable chain

Take a symmetric stationary two-state Markov chain on a circle with transition $P(x,y)=(1+\lambda xy)/2$ for $x,y=\pm1$ and $0<\lambda<1$. Give each periodic path probability proportional to the product of its transitions. Use $b=2$, $B_j=\sigma_{2j+1}$, and $G_j=B_j-B_{j+1}$. Diagonalizing the two by two matrix gives
$$
D_j=\frac{(1-\lambda^2)^2}{1+\lambda^{2L}}
\big(\lambda^{4j+2}+\lambda^{2L-4j-6}\big).
$$
For $L=4n+6$ the two terms exchange places at $n+1$. The ratio is one even when the infinite chain is gapped. The two boundary losses cancel exactly.

[The independent checks](../../../ym/experiments/wilson_recovery.py) sum the four endpoint probabilities and compute the conditional expectations via finite bridges. These numbers are ratios to $D_n$, not fractions of the original unsmeared variance.

| $L$ | $n$ | $\lambda$ | near loss | far loss | $D_{n+1}/D_n$ |
|---:|---:|---:|---:|---:|---:|
| 36 | 3 | 0.7 | 0.759900 | 0.000002 | 0.240103 |
| 22 | 4 | 0.94 | 0.223754 | 0.223754 | 1.000000 |
| 72 | 4 | 0.99995 | 0.0571431 | 0.0571426 | 0.9999995 |

For fixed $\lambda<1$ and $n\to\infty$ with $L-4n\to\infty$, the ratio tends to $\lambda^4$. In this model (2) indeed succeeds. To see it, the conditional spin at distances $s,t$ from fixed endpoints $x,y$ is $(x\lambda^s+y\lambda^t)/(1+xy\lambda^{s+t})$. Choose $v=(1-\lambda^2)\lambda^{2n+1}\sigma_2$ in $Y$. The far term relative to $v$ is of order $\lambda^{L-4n-6}$ and the denominator tends uniformly to one. Hence $e/\|v\|\to0$ and $W^2/\|v\|^2\to1-\lambda^4$. For a cutoff-dependent chain with time step $a$, use $b/a$ steps of transition $\lambda_a=e^{-a\mu}$ and an insertion halfway into a block. At even integral $b/a$ this is precisely the same chain after sampling every half-block, with $\lambda=e^{-b\mu/2}$. The resulting rate for the measured vector is $\mu$. If $\mu\to0$, the uniform contraction disappears.

## Where the proposal can fail

The one-plane approximation is a sufficient condition and can fail in a mixture with persistent phase information at the other boundary. The exact test (1) remains available. Large ultraviolet noise might also spoil a trial field restricted to one layer of links. The next calculation should use fields extended through a whole physical slab, and vary their support before trying to improve any numerical constant. No inequality of the form (2) has yet been obtained for the four-dimensional weak-coupling Wilson sequence.
