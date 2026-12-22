# A neutral test with one opposite pair of twists

[Paired test](flux_pair.md) · [Thermal recursion](thermal.md) · [Local comparison](twist_limit.md) · [Finite checks](../../quantum/experiments/neutral_purity.py)

**Paper results.** For the neutral gap we can replace the full two-copy overlap by a difference of two Wilson integrals. This works on either flux branch. At weak coupling and fixed lattice size the difference and the full overlap are small, but the neutral purity cost diverges. We give bounds retaining their volume dependence. They do not control the large boxes needed on a continuum trajectory.

## 1. One copy and one extra measurement

Use the zero-theta $SU(2)$ Wilson conventions of [FluxPair](flux_pair.md#1-two-copies-restore-axis-symmetry). A pair $ij$ denotes a twist in that plane. Let $Z_{\{12,03\}}$ denote the integral with both indicated twists. On spatial side $3t$ and time length $t\ge3$ set
$$
 W=\frac{Z_{\{12\}}-Z_{\{12,03\}}}{2},\qquad
 \Psi_0=2\log Z_0^0(t)-\log Z_0^0(2t).
$$
A sufficient condition for the neutral gap on all spatial cubes $n\ge3t$ is
$$
 \boxed{\quad\Psi_0+\log\!\left(1+7W/Z_0^0(t)\right)\le10^{-3}.\quad} \tag{1}
$$
This adds only the two integrals defining $W$ to the temporal twists at $t,2t$ needed for $\Psi_0$.

**Symmetric trace.** For each rectangle use
$$
 \mathcal D=\sum_m Z_m^m
   =\frac18\sum_{m,k}(-1)^{m\cdot k} Z(m,k).
$$
The parity $m\cdot k$ counts occupied opposite-edge pairs in the graph on the four axes, so the signed expression is invariant under every permutation. This is the mod-two Pfaffian of the twist. For background on the electric and magnetic sector selection by discrete theta angles see [Aharony, Seiberg and Tachikawa, §6](https://arxiv.org/pdf/1305.0318#page=37). The first expression is a positive transfer trace on the direct sum of sectors with matching electric and magnetic labels. It contains the neutral vacuum once. The periodic eigenvalue $\lambda$ bounds every other eigenvalue by the [twist comparison](flux_pair.md#1-two-copies-restore-axis-symmetry).

**Projection bound.** For any nonempty magnetic label $m$, choose $i$ with $m_i=1$ and denote its unit bit by $u_i$. Positivity gives
$$
 Z_m^m\le\sum_{e:\,e_i=1}Z_m^e=\tfrac12\big[Z(m,0)-Z(m,u_i)\big]\le W. \tag{2}
$$
For the last inequality take $i$ as transfer time. The difference divided by two inserts the orthogonal projector onto odd parity for the $0i$ seam. Of the original magnetic edges just one avoids $i$, namely the edge complementary to $0i$. All others insert commuting involutions in the trace with that projector. Dropping their signs only increases it, by simultaneous diagonalization with the positive transfer. This leaves precisely $W$ after a spatial permutation. In particular $W\ge0$. This proof does not exchange the long and short lengths of the seed while keeping the twist labels fixed.

Write $N=Z_0^0(t)/\lambda^t$. Since $\log N\le\Psi_0$, (2) bounds $\log(\mathcal D/\lambda^t)$ by the left side of (1). The [thermal iteration](thermal.md#doubling-and-controlling-all-larger-cubes) now gives energy at least $\log(125/98)/(at)$ for every nonvacuum state in the matching sectors, where $a$ is the spacing. The same trace tail on the symmetric torus bounds the neutral tail by positivity. For local periodic correlations use the **positive neutral ensemble** as in [TwistLimit](twist_limit.md). A signed sum over all twists is not a probability domination argument.

This tests a different spectrum from [FluxPair](flux_pair.md). It does not by itself count an eight-state multiplet or bound the two-copy overlap. The factor seven in (2) summed over labels is sharp for pointwise flux algebra. Indeed $Z(m,k)=1-d\,\mathbf1_{\{m\cdot k=1\}}$ gives $Z_m^m=W=d/2$ for all $m\ne0$, for $0\le d\le1$.

## 2. What one neutral cylinder can miss

A finite-dimensional test illustrates the extra information needed beyond the neutral trace at one spatial size. Fix $n=3t$, $\rho=(\sqrt2-1)^{1/n}$ and give each sector a single eigenvalue $\rho^{|m|+|e|}$, using Hamming weights. This comes from a strictly positive transfer kernel on three bits, the product of two-state symmetric Markov matrices with eigenvalues $1,\rho$, multiplied by $\rho^{|m|}$ in background $m$. Let the involutions flip the bits. At any time length $l$ write $x=\rho^l$. Then
$$
 Z(m,k;l)=(1+x)^3 x^{|m|}\left(\frac{1-x}{1+x}\right)^{|k|}.
$$
Every raw twist integral is positive. Fourier transformation in the three incident edges at **any** vertex gives nonnegative sectors since the six edge weights in the product are in $(0,1)$. At $l=n$ the two weights agree, so the cube has exact permutation symmetry. Nevertheless $N(l)=1$ for every $l$, $\Psi_0=0$ and
$$
 W=x^2(1+x)^2,\quad \mathcal D-1=(1+x^2)^3-1,\quad
 \epsilon=(1+x^2)^6-1.
$$
In the last line evaluate at $l=t$ for the seed. This rules out a deduction from these single-cylinder data, even including the symmetric cube and all pointwise Fourier signs. It supplies neither a common local action nor consistent transfer powers at **all other** spatial sizes. Whether the neutral test alone suffices under the full Wilson assumptions remains open here.

## 3. Analytic Wilson bounds at weak bare coupling

Give every plaquette weight $\exp[-\beta(1-\sigma_p P_p)]$, with $\sigma_p=\pm1$ the prescribed twist signs and $P_p$ the normalized real trace. The extra volume constant cancels from the ratios above. Let $V$ be the number of sites of a rectangular four-torus with all lengths $L_i$ at least three, and set $P_*=\max_{i<j} L_i L_j$. In this section $f\asymp_V g$ means
$e^{-CV}g\le f\le e^{CV}g$ with an absolute constant $C$ independent of the lengths and $\beta$. For $\beta\ge2$,
$$
 \begin{aligned}
 Z_\varnothing&\asymp_V \beta^{-(9V-3)/2}(1+\log\beta),\\
 Z_{\{12\}}&\asymp_V \beta^{-9V/2},\\
 Z_b&\le e^{CV}\beta^{-9V/2} &&(b\ne\varnothing),\\
 Z_{\{12,03\}}&\le e^{CV}\beta^{-9V/2}\exp(-c\beta V/P_*^2)
 \end{aligned} \tag{3}
$$
for $c>0$ absolute. The periodic logarithmic correction in four dimensions goes back to [González-Arroyo, Jurkiewicz and Korthals-Altes, *Ground State Metamorphosis*](https://ntrl.ntis.gov/NTRL/dashboard/searchResults/titleDetail/DE82903177.xhtml). Below is an elementary estimate for the volumes and twists used here.

### 3.1 Separating four holonomies

Choose a coordinate order and the spanning tree of nonwrapping positive $i$-links for which all later coordinates vanish. Gauge it to identity. Haar invariance leaves $3V+1$ independent Haar link coordinates before weighting. Reserve the four origin-based winding holonomies $H_i$, now equal to the wrapping links on the four coordinate axes. The other $M=3V-3$ coordinates may be replaced by distinct plaquette matrices preserving product Haar measure.

* First recover every remaining nonwrapping $i$-link with a positive later coordinate $j$ from the $ji$ square one step back in $j$, using the last such $j$. The two $j$-links are in the tree. The earlier parallel $i$-link is known by increasing the sum of later coordinates.
* For wrapping $i$-links with all later coordinates zero, start at $H_i$ and move in the earlier coordinates by squares. The transverse links are nonwrapping and already known. Extend wrapping links to the remaining sites by the first rule.

Each step solves for one new variable by translation and possibly inversion. The signs can be included as central factors. This proves the claimed change of variables, without treating all plaquettes as independent.

Write $S=\sum_p(1-\sigma_pP_p)$, and use Euclidean quaternion distance. Put
$$
 D_b(H)=\max_{i<j}|H_iH_j-(-1)^{b_{ij}}H_jH_i|.
$$
Tile the fundamental $ij$ rectangle based at the origin. Its boundary is the commutator of the two holonomies. In the product of transported face holonomies the signs are central and multiply to $(-1)^{b_{ij}}$. The triangle inequality, invariance of distance under multiplication, and $|1-\sigma_p U_p|^2=2(1-\sigma_pP_p)$ give $D_b^2\le2VS$. The $M$ independent plaquette costs also sum to at most $S$. Use half the exponent for each estimate. Integrating a single Haar quaternion against $\exp[-(\beta/2)(1-P)]$ costs at most $C\beta^{-3/2}$ by the spherical volume element. Hence
$$
 Z_b\le(C\beta^{-3/2})^M\int \exp[-\beta D_b(H)^2/(4V)]\,dH . \tag{4}
$$

For the reverse comparison use the original tree-gauge links. Put all nonwrapping links at identity and every wrapping $i$-link at $H_i$. Choose twist stacks at the wrap intersections. The only possible costs now come from the corresponding signed commutators. Restrict $D_b\le\beta^{-1/2}$ and allow each of the $M$ other links to vary within $\beta^{-1/2}$ of this prescription. Every signed face stays within $5\beta^{-1/2}$ of identity, so $\beta S\le75V$. Haar balls of radius $r\le1$ have volume at least $cr^3$. Thus
$$
 Z_b\ge e^{-75V}(c\beta^{-3/2})^M
       \Pr(D_b\le\beta^{-1/2}). \tag{5}
$$
The probability in (5) uses four independent Haar holonomies.

### 3.2 Small balls on four quaternions

In this paragraph implicit constants are absolute. For $0<r\le1$,
$$
 \Pr(D_\varnothing\le r)\asymp r^6(1+|\log r|),\qquad
 \Pr(D_{\{12\}}\le r)\asymp r^9,\qquad
 \Pr(D_b\le r)\lesssim r^9\quad (b\ne\varnothing). \tag{6}
$$
For the first estimate write $H_i=(s_i,v_i)$ in real and imaginary parts. The commutator difference has length $2|v_i\times v_j|$. The density of $v_i$ in the unit ball is proportional to $(1-|v_i|^2)^{-1/2}$. Choose a longest vector of length $u$. If $u\le\sqrt r$, the four-vector volume is $O(r^6)$ for small $r$. Otherwise each remaining vector has transverse part at most $r/(2u)$ and length at most $u$. Its probability is at most $Cr^2/u$, by bounded density for $u\le1/2$, and by the uniform marginal on a two-dimensional disk for $u\ge1/2$. Integrating the three factors against $Cu^2(1-u^2)^{-1/2}du$ gives the logarithm. For a lower bound take $2\sqrt r\le u\le1/2$ for the first vector and restrict the others to axial lengths at most $u/2$ and transverse radii at most $r/(8u)$. Every pair then passes the commutator test. The integral is bounded below by a constant times $r^6\int_{2\sqrt r}^{1/2}du/u$ for small $r$. Adjust constants at larger radii.

For any twisted edge, say $12$, the anticommutator has length at most $r$. Conjugating one quaternion by the other therefore sends it within $r$ of its negative. Both real parts are $O(r)$, and the imaginary unit directions have dot product $O(r)$ by the scalar part of the anticommutator. The first pair costs $O(r^3)$ in Haar probability. Fix those two directions, orthogonalizing the second by an $O(r)$ change. Each remaining quaternion must commute or anticommute to within $O(r)$ with both imaginary units as prescribed. In the basis $1,I,J,IJ$ the two conjugations have four distinct pairs of signs. Thus each remaining quaternion is within $O(r)$ of one of two opposite basis elements and costs $O(r^3)$. This gives the upper bound. For the single twist take real parts and the dot product bounded by a sufficiently small constant times $r$ and the remaining quaternions within the same radius of identity. This gives the lower bound. For the opposite pair $12,03$ an exact solution would force $H_0,H_3$ to commute with both $I,J$ and hence be central, contradicting their anticommutation. Compactness gives $D_{\{12,03\}}\ge c_0>0$.

**Opposite twists have a size-independent action cost at fixed shape.** In fact take $c_0=1/2$. If every error were at most $1/2$, anticommutation on $12,03$ would force all four real parts to have absolute value at most $1/4$, and $|v_1\cdot v_2|\le5/16$. Yet commutation with $H_0$ puts both $v_1,v_2$ within $1/\sqrt{15}$ of the line through $v_0$, since $|v_0|\ge\sqrt{15}/4$. Their absolute dot product is then at least $15/16-2/15$, a contradiction.

Apply the test at every vertex $x$, using fundamental loops based there. Write $S_{ij}(x)$ for the sum of the signed plaquette costs on the coordinate $ij$ torus through $x$. At each vertex one pair violates its commutation rule by at least $c_0$, so $c_0^2\le2\sum_{i<j}L_iL_j S_{ij}(x)$. Summing over vertices counts every $ij$ plaquette $L_iL_j$ times, giving
$$
 S\ge V/(8P_*^2).
$$
In the seed shape this gives $S\ge1/24$.

Using (6) in (4) by integration over radii gives a factor at most $C(V/\beta)^3(1+\log\beta)$ periodically and $C(V/\beta)^{9/2}$ with a twist. For opposite twists first reserve half the original exponent for the action lower bound and apply (4) at $\beta/2$. Absorb powers of $V$ into $e^{CV}$ and use (5) for the lower estimates. This proves (3).

### 3.3 Consequences for the thermal input

Since $Z_\varnothing/8\le Z_0^0\le Z_\varnothing$, applying (3) at volumes $V,2V$ gives
$$
 \boxed{\quad \Psi_0=\tfrac32\log\beta+\log(1+\log\beta)+O(V).\quad} \tag{7}
$$
For the [paired overlap](flux_pair.md#2-a-finite-test-for-physical-energies), put $u=\max_{b\ne\varnothing}Z_b/Z_\varnothing$. Relative to $Z_0^0$, every entry in a nonzero magnetic row is at most $8u$ and every row-zero entry at most one. Counting the two kinds of terms gives
$$
 \epsilon\le14(8u)+49(8u)^2,\qquad
 \frac W{Z_0^0}\le4u,\qquad
 u\le e^{CV}\frac{\beta^{-3/2}}{1+\log\beta}.
$$
At fixed volume both $\epsilon$ and $W/Z_0^0$ are of order $\beta^{-3/2}/(1+\log\beta)$. For the lower bounds use the single twist in (3), exponential suppression of the opposite pair, $Z_m^0\ge Z(m,0)/8$ and $Z_0^e/Z_0^0\to1$.

Thus in the range $V=o(\log\beta)$ the flux cost vanishes but the neutral cost diverges. A successful weak-coupling seed must leave that regime. The factors $e^{CV}$ prevent use of these estimates at fixed physical size in asymptotically free refinement. Extending the bounds there, or deriving (1) without the extra twist measurement, remains open.

Run `uv run python -B quantum/experiments/neutral_purity.py` from `math` to check the signs, the cylinder example, the quaternion representatives of flat twists and the triangular coordinates on 81 rectangles. The finite checks do not prove the integration estimates.
