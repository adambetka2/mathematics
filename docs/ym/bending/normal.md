# One normal displacement and four boosts

[Summary](../bending.md) · [Einstein correction](ball.md) · [Earlier threshold proof](../recovery/ward.md)

## 1. Recover just the source we need

The metric-inducing operator sends an immersion $X$ to its pullback metric. Write $L_X$ for [its first variation](../../../results/gromov-77-microflexibility/lean/gromov/jet_rule.lean#L94). At an immersion into a flat space, split a variation into a tangent vector field and normal components,
$$
V=dX(v)+\sum_a w_a n_a,\qquad
(L_X V)_{ij}=\nabla_i v_j+\nabla_j v_i-2\sum_a w_a\,\mathrm{II}^a_{ij}.
$$
Here the normals are spacelike and $\mathrm{II}^a_{ij}=n_a\cdot\partial_i\partial_j X$. Differentiate the pullback and the orthogonality of $n_a$ to the tangents. Pairing against a conserved stress tensor kills the tangent term for compact variations away from other insertions. The normal response is $-\mathrm{II}^a:T$ in the convention $\delta S=\frac12\int T^{ij}\delta g_{ij}\,dV$. This contraction is familiar in [embedding formulations of gravity](https://www.mdpi.com/2073-8994/12/5/722). We use it only as a linear source for a flat-space field. Our arguments require no quantum functional on arbitrary curved metrics.

Take a four-dimensional flat spacetime embedded in $\mathbb R^{10,1}$ by
$$
X(x)=(x^0,a\cos(\omega x^1),a\sin(\omega x^1),d x^1,x^2,x^3,0^5),
\quad a,\omega,d>0,\quad a^2\omega^2+d^2=1.
$$
This is a product of a unit-speed helix and straight directions. The positive pitch prevents self-intersection. Its metric is precisely Minkowski. The inward radial normal $n$ has $\mathrm{II}=\kappa(dx^1)^2$, $\kappa=a\omega^2$. The same formulas hold after choosing a Euclidean time coordinate. For every scalar test $w$,
$$
L_X\left(-\frac{w}{2\kappa}n\right)=w(dx^1)^2. \tag{1}
$$
This is a support-preserving order-zero right inverse **on one row of the metric equation**. It is singular as the helix straightens. We can pair against $T_{11}$, and choosing $w=-\partial_1 f$ pairs against $\partial_1 T_{11}$ by integration by parts. The coupling requires only a specified stress tensor with that normalization. If the theory has a local metric source, mixed responses for disjoint supports have no local second-variation contact between the profiles.

The [generic inverse and lifting results](../../geometry/methods/unification.md) motivate the question. Their genericity hypotheses do not certify this particular immersion. Here we can exhibit exactly why a full inverse fails. A constant stress with only spatial $22$ entry is divergence-free and has zero contraction against every normal second form. It annihilates the image of compactly supported variations. Our one desired row escapes this obstruction.

Even the finite version of (1) can fail. A compact perturbation preserving the exact $22$ component would leave the speed of every line in direction $x^2$ equal to one. In Euclidean signature its exterior endpoints are still joined by a straight segment of the same length. Equality of length and chord forces every such line to stay fixed. This rules out a nontrivial compact pure $11$ change on this embedding in the Euclidean problem. The explicit path $X+\epsilon vn$ has second-order metric term $\epsilon^2(dv\otimes dv+\omega^2 v^2(dx^1)^2)$, consistent with the obstruction. We require only its first derivative. The Euclidean length proof makes no claim about arbitrary Lorentzian perturbations.

Five ambient directions are unused. The construction already works in six dimensions, or locally in five using a circular arc. Eleven dimensions are allowed. The calculation does not select them.

## 2. A single measured derivative sees the energy-density threshold

Assume a symmetric Lorentz-covariant local stress tensor in a positive-energy vacuum representation with tempered vacuum spectral distributions, as well as the assumptions of [Ward](../recovery/ward.md) for the eventual conclusion about all states. Work in a single phase. For a local field $A$ write $\gamma(A)$ for the infimum of positive energies in the support of its vacuum two-point measure. Use $+\infty$ for empty positive support. Equivalently a band is absent if its spectral projector kills $A(g)\Omega$ for all compact spacetime tests $g$.

Let $B=\partial_1T_{11}$. For a real spatial tilt velocity $|u|<1$ put $v(u)=e_1+u e_0$, using Minkowski tangent vectors, and form the field
$$
P(u)=\partial_{v(u)}T(v(u),v(u))
=(\partial_1+u\partial_0)(T_{11}+2uT_{01}+u^2T_{00}).
$$
All indices are covariant in this formula. Dividing $v(u)$ by $\sqrt{1-u^2}$ gives a unit spacelike vector obtained by a boost of rapidity $\operatorname{arctanh}u$. Therefore $P(u)$ is a transformed copy of $B$ times $(1-u^2)^{3/2}$, with the test coordinates transformed too. We do not assume that a fixed test vector is invariant under boosts.

The last coefficient of this cubic is $\partial_0T_{00}$. With $0<r<1$, interpolation gives the distribution identity
$$
\boxed{\partial_0 T_{00}=
\frac{2}{3r^3}\left[P(r)-2P(r/2)+2P(-r/2)-P(-r)\right].} \tag{2}
$$

If $B$ has no weight in $0<E<M$, then each of the four fields has no weight in
$$
0<E< M e^{-\operatorname{arctanh}r}.
$$
Indeed, a boost with rapidity $\eta$ changes a forward-cone energy by a factor between $e^{-|\eta|}$ and $e^{|\eta|}$. Absence on a band means a vector is zero after projection, so (2) transfers the absence without any independence assumptions. For any strictly smaller band choose $r$ small **but fixed**. Thus $\partial_0T_{00}$ has no weight in the original open band. Its positive spectral measure is that of $T_{00}$ multiplied by $E^2$, which proves $\gamma(T_{00})\ge\gamma(B)$. No division at the vacuum or passage to a limit of ill-conditioned vector combinations is required.

In the opposite direction use $T(e_0+u e_1,e_0+u e_1)$. Its top quadratic coefficient is $T_{11}$ and all the directions are timelike. Three arbitrarily small boosts recover that coefficient. Hence $\gamma(T_{11})\ge\gamma(T_{00})$. A derivative cannot add spectral support. We obtain
$$
\boxed{\gamma(B)=\gamma(T_{11})=\gamma(T_{00})=:\Gamma.} \tag{3}
$$
The same timelike argument in every spatial direction and polarization gives a common lower bound for all stress components. The collection in [Width](../recovery/width.md) therefore has the same threshold. This part uses covariance and the spectral cone. The stronger inference
$$
\Gamma/2\le m\le\Gamma
$$
uses [the earlier proposed locality and Ward theorem](../recovery/ward.md), with the translation identity for **all** generating labels. A gapped decoupled sector has a stress tensor of its own, but it does not generate translations of the spectator sector.

## 3. The exact cost of the recovery

This is a concrete specialization of [our projected source calculation](../../constraints/projected.md). Let $s=(-1,-1/2,1/2,1)$ and map four reconstruction weights $w_i$ to the coefficients of the functional on cubics,
$$
L(r)w=\left(r^j\sum_i s_i^j w_i\right)_{j=0}^3
=\operatorname{diag}(1,r,r^2,r^3)Vw.
$$
The constant Vandermonde matrix $V$ is invertible. This finite-dimensional polynomial family satisfies the expansion and finite-completion requirements of [the order test](../../../constraints/lean/gromov/physics/projected/rates.lean#L91). At truncation order three all sources are recoverable since the inverse has at most cubic growth. A nonzero fixed target $y$ costs exactly $\Theta(r^{-j})$ where $j$ is its highest nonzero slot, by $w=V^{-1}\operatorname{diag}(1,r^{-1},r^{-2},r^{-3})y$. The nested codimensions are $3,2,1,0$. This also checks the conclusion directly, without invoking a theorem about a varying right-hand side.

For extracting the leading coefficient from arbitrary cubics under uniform measurement error, (2) has optimal amplification $4/r^3$ in the unscaled polynomial samples $P(u)$. Its weights have this absolute sum. The cubic $4(u/r)^3-3(u/r)$ is bounded in absolute value by one on the interval and has leading coefficient $4/r^3$. Thus even sampling the full interval cannot improve this worst-case constant. Fewer than four distinct samples cannot recover the coefficient for arbitrary cubics, as a monic cubic can vanish on the sample points. These optimality statements concern interpolation. Additional constraints on realizable stress tensors could reduce the set of allowable data.

The four boosts are a device in the proof. Only **one** Euclidean observable is needed in the experiment. No continuation of noisy lattice data to real boosted momenta is proposed.
