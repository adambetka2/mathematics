# From separated Wilson measurements to vectors in a vacuum phase

[Single target](../../../ym/lean/ym_mass_gap/final.lean) · [Checked scalar estimates](../../quantum/periodic-limit.md) · [Definition comparison](../wightman.md)

This is a conditional argument on paper for the **external** Wightman
formulation. The Gaussian continuation and identification of lattice
insertions below have not been formalized. They do not construct the
independently prescribed local `Reference` or an instance of the local
`Theory`.

## The scale estimate still needed

Fix one group and one run with the
[November matching data](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching.lean).
Write $D_N$ for its mesh denominator, $R_p$ for its physical period and
$b_{N,p}$ for its actual Wilson coefficient. For the auxiliary Haar
integrals use exactly the [same Wilson energy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonLattice.lean)
on rectangular boxes. The sufficient condition is

$$
\begin{gathered}
\exists h>0,\quad\exists p_1<p_2<\cdots,\quad
\forall i,\quad\text{for arbitrarily large } N,\quad
\exists t\in\mathbb N,\quad 3\le t\le hD_N,\\
2\log Z_{b_{N,p_i}}(3t,3t,3t,t)-
 \log Z_{b_{N,p_i}}(3t,3t,3t,2t)\le10^{-3}. \tag{1}
\end{gathered}
$$

No independent tuning of the auxiliary boxes is allowed. Take the run's
refinement of this very sequence of periods. Under (1) the proposed lower
bound on its selected mass is $\log(125/98)/h$. The finite-box crossing
in [CompactGauge](../../quantum/compact-gauge.md) leaves (1) open.

## A total family using only separated Euclidean points

Use the [phase sources](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean).
Fix a phase $\alpha$, field labels $a_1,\ldots,a_m$, spatial positions
$\mathbf x_j$ and complex times $z_j$ with
$0<\operatorname{Im} z_1<\cdots<\operatorname{Im} z_m$.
Use unit-integral real Gaussian tests in four coordinates, analytically
translated to centers $(z_j,\mathbf x_j)$, with positive width $\sigma$.
At every fixed width these are Schwartz tests even at complex centers.
Apply the ordered product of the smeared fields to the vacuum.

**Existence of point vectors.** In an inner product of two such vectors,
the first set of times is reversed and conjugated and the first labels
are adjointed. Thus the concatenated imaginary heights are strictly
ordered. By `tensor` and `boundary`, compute the inner product by initially
evaluating the wave at times $x+i r\eta$ with these ordered heights
$\eta$, and sending $r$ down to zero. For $0<r<1$, move the real time
integration contours by $i(1-r)\eta$. The heights stay ordered if the
negative ones are moved from the left and the positive ones from the
right. For each fixed $r$, `sliceGrowth` bounds the wave on the contour
strips. The Gaussian tails kill the vertical ends. At the final heights
this bound is independent of $r$, and the shifted tests converge with
Gaussian domination at fixed widths. The resulting inner product is the
ordinary real Gaussian average of the wave at those heights.

Let the two widths tend to zero independently. By `continuous` and the
same slice bound the inner products converge to the wave at the prescribed
centers. Using this for both norms and the mixed term gives a Cauchy
family. Call its Hilbert limit $V_\alpha(z,\mathbf x;a)$. Inner products
of these vectors are precisely the concatenated waves.

**Totality.** The vectors are holomorphic in their time variables.
Indeed the scalar products against the span of the constructed vectors
are holomorphic by the wave formula, and their norms are locally bounded
by the diagonal formula. Approximation in the closed span, with its
orthogonal complement contributing zero, gives weak holomorphy against
every vector. A vector orthogonal to the pure imaginary-time members
is then orthogonal to the whole family by the identity theorem, applied
one variable at a time on open boxes of strictly ordered heights.

To see that no Hilbert directions were missed, integrate the vectors at
fixed heights against products of real Gaussian tests in the real centers.
The result is the original finite-width Gaussian word at complex centers.
Indeed the squared norms and mixed inner product all equal the same
double Gaussian average, by the contour computation above. The integral
is well defined by bounded norms at fixed heights and norm continuity
from the kernel. For fixed widths the smeared words are entire in the
complex centers, including across zero height. One can check this weakly
against the cyclic domain by `surface` and `tensor`, then extend by
the local norm bound from the doubled tensor test. Hence orthogonality
extends to real-centered Gaussian words. Linear combinations of translated
Gaussians of variable widths are dense in Schwartz space by convolution
with an approximate identity and approximation of each convolution by
finite sums. The doubled tensor formula gives norm continuity for products
of tests. W1 cyclicity proves totality. Include the empty word.

**Energy law.** Real time translation shifts all centers by the same real
number by W2 and `PhaseSource.translations`. W0 identifies the diagonal
matrix element with the characteristic function of its energy law.
The wave obtained by shifting the second word extends holomorphically to
the upper half-plane and continuously to the real axis. The positive
spectral integral does too. Their difference vanishes on the real axis,
so reflection across any real interval gives uniqueness. At shift $iu$,
$u\ge0$, the reflected Euclidean product consequently equals
$$
 D_\alpha(u)=\int e^{-u E}\,d\rho_{\alpha,V}(E).
$$
There is no evaluation of an unsmeared field at real coincident times.
The [hierarchy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean)
makes $D_\alpha(u)$ continuous in $\alpha$ for pure imaginary centers
and represents the unselected reflected value by its phase integral.

## Use the same symmetric torus throughout

Choose microscopic tokens lifting the labels using `covers` and
`represents`. The [lattice laws](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean)
identify the mirror tokens with the common phase adjoints. Round a fixed
positive-time word to the grid inside a slab with strictly positive
physical padding at both ends. The fixed stencils lie inside for all
sufficiently large $N$. The reflection identities hold eventually for
the finite token list. Translation moves a whole word exactly.

Cut along the spatial slices and integrate the intervening links, giving
each boundary half its spatial action. The empty slab gives a power of
the positive transfer operator. A slab containing the word gives a kernel
$B$ after division by the same power of the top eigenvalue. Its adjoint
is the reflected, conjugate kernel by changing variables on all links.
At each finite cutoff these integrations are legitimate by continuity on
a compact configuration space. Gluing kernels integrates the shared
slice, restoring its complete weight. With the earlier time as the row
index, the two slabs across a gap of $k$ steps give $B^*R^kB$.

Write $n=R_pD_N$ and $l=\lceil h D_N\rceil$. For the three separations
$j l,(j+1)l,(j+2)l$ use the same insertion and the same coupling.
For all large periods $n\ge3t$. The thermal estimate at $t$ gives
$r_i^l\le r_i^t\le q=98/125$ and trace excess at most
$\exp[-\log(1/q)R_p/(6h)]$. Thus the three-term inequality in
[the square comparison](../../quantum/periodic-limit.md#three-separations-on-the-same-square-torus)
holds with step $l$. The [Lean comparison](../../../ym/lean/ym_mass_gap/thermal/periods.lean)
allows $l\ge t$ by monotonicity of $r_i^l$ at fixed spatial box.
For each fixed $j$, the required reflected fourth moments on the
original torus consist of four padded copies of the word. All insertions
remain separated, including at the join of adjacent slabs.

Apply [`fixedPeriod`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FiniteVolume.lean)
to these finitely many point configurations. For each sufficiently large
period the rounded locations tend to the prescribed positions, and we
can pass along its cofinal good meshes. Then use
[`ContinuumLimit.pointwise`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean)
on the selected refinement of the periods. This bounds the normalized
fourth moments at each fixed $j$. For clarity, one can pick a mesh in
each period with all those point errors below the inverse period index,
after first ensuring the fixed-period estimates. The trace excess then
vanishes on this sequence. No uniformity in $j$, control of operator
norms, or continuum limit on stretched rectangular boxes is used.

The resulting mixture losses satisfy
$\int f_{j+1}\,d\nu\le q\int f_j\,d\nu$, where
$f_j(\alpha)=D_\alpha(jh)-D_\alpha((j+1)h)$.
The [phase argument](../../quantum/periodic-limit.md#passing-from-a-mixture-to-a-selected-phase)
gives the same bound at every phase. For each selected point vector,
$f_j\le q^j f_0$ excludes weight on $0<E<\log(1/q)/h$. Indeed any
compact band there with positive weight gives a slower exponential
lower bound through the positive factor $1-e^{-hE}$. Countable exhaustion
and totality exclude the entire strip. The selected centered trace has
zero vacuum expectation and a nonzero short-distance two-point function
by `TraceTest`. W0 and the forward cone identify zero energy with the
vacuum line. Thus the spectrum cannot consist solely of zero.

The missing dynamical step is (1) for the actual matched run. The separate
question of transporting its full field, reference and OPE data into
[the local formulation](../wightman.md#what-this-checks-for-clay) remains.

## A consistency check on how fast the crossing can move

This corollary depends on the preceding paper argument. With the convention
$\inf\varnothing=+\infty$, let
$$
 \theta_{N,p}=\inf\{t/D_N:t\ge3\text{ integral},\
       \Psi_t(b_{N,p})\le10^{-3}\},\qquad
 \Theta=\liminf_{p\to\infty}\liminf_{N\to\infty}\theta_{N,p}.
$$
Choose one strictly increasing sequence of periods on which the inner
lower limits converge to $\Theta$. Fix its continuum refinement once.
If $\Theta<\infty$, **every** $h>\Theta$ works in (1) on a tail of
this same sequence. Finite prefixes are immaterial to the argument.
Hence $\Theta=0$ would force an infinite edge in one fixed nontrivial
theory. Thus $\Theta>0$. What remains is $\Theta<\infty$. If both
hold, the selected mass is at least $\log(125/98)/\Theta$.

There is also a constraint in lattice units. Let $b_t^*$ denote the first
crossing in [CompactGauge](../../quantum/compact-gauge.md) at a fixed
$0<\alpha<1/1568$. Let $\sigma>0$ denote the actual uniform asymptotic
slope of $b_{N,p}/\log D_N$ from
[`WilsonData.running`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean).
Then the above obstruction implies
$$
 \limsup_{t\to\infty}\frac{b_t^*}{\log t}\le \sigma.
$$
Indeed, suppose the quotient exceeds $\sigma+\eta$ along an unbounded
sequence for some $\eta>0$. Choose $\gamma>0$ with
$(1+\gamma)\sigma<\sigma+\eta$. At each such $t$ take the least $N$
with $D_N\ge t^{1+\gamma}$. By divisibility and
[`WilsonTrajectory.gentle`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CutoffTrajectory.lean),
$\log D_N/\log D_{N-1}\to1$. Minimality gives
$\log D_N/\log t\to1+\gamma$. Therefore $0<b_{N,p}<b_t^*$ eventually
uniformly in $p$, and the first-crossing property gives
$\Psi_t(b_{N,p})<\alpha$. Yet $t/D_N\le t^{-\gamma}\to0$, forcing
$\Theta=0$. This rules out a proof strategy that tries to beat the
bare logarithmic slope by a fixed positive margin. It gives no lower
bound on that slope for the crossings.
