# The sign of a doubling for the actual Wilson-flowed plaquettes

20 December 2026 · [Direct approach](gtg-direct.md) · [Original GTG flow test](gtg-rigidity-flexibility.md) · [Bare interaction](gtg-wilson-interaction.md) · [Heat integral in Lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_heat_kernel.lean)

**Paper calculation for review.** For the raw commutator measurement in the [project experiment](../../../ym/experiments/gtg_rigidity_flexibility_probe.py#L299) the first continuous Wilson-flow doublings can go the **wrong way** even on the interacting Wilson law. This happens in a window which grows in lattice units and shrinks in physical units. In this calculation the inverse coupling tends to infinity together with the volume. There is no assumption of a beta function, of a local RG expansion, of a gap, or of a distribution of boundary fields. It is important to distinguish a lattice cutoff effect from a claim about continuum running.

## 1. Statement

Use the normalized real trace $\tau$ of a fixed faithful finite-dimensional unitary representation of a compact matrix group with simple non-Abelian Lie algebra. Use the induced metric $|X|^2=-\tau(X^2)$, put $d=\dim\mathfrak g$, and write $c_A$ for the adjoint Casimir in this metric. Use product probability Haar times
$$
                  \exp\left(-\beta\sum_p(1-\tau(P_p))\right)
$$
after normalization, on a four-dimensional periodic rectangle of minimum side at least $\beta$ links. The latter condition can be weakened. It covers the large bare boxes on the [selected history](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L208-L232) since $\beta\sim\sigma\log D_N$ and the sides are at least $D_N$. The proof below concerns the original law on each such box.

Evolve the links for time $s$ by negative gradient flow of the **unit coefficient** plaquette action in the product metric. The linearized link equation at identity is $\partial_s A=-\delta_c d_{\rm lat} A$, where $d_{\rm lat}$ denotes cubical exterior difference and $\delta_c$ its counting-measure adjoint. This fixes all factors of the time convention. It agrees with the unit-quaternion update direction in [the code](../../../ym/experiments/gtg_rigidity_flexibility_probe.py#L260). Use any pair of complementary positive plaquettes $P_s,Q_s$ at one site and take expectations before taking the ratio,
$$
 D_s=\mathbb E[1-\tau(P_s)],\qquad C_s=\mathbb E[1-\tau(P_s Q_s P_s^{-1} Q_s^{-1})],
 \qquad \mathcal C(s)=s^4 C_s.
$$
The same estimates apply to the plane averages in the experiment. Define
$$
 L=\lfloor\beta^{1/32}\rfloor,\quad
 a(x)=\frac{1}{\pi}\int_0^\pi e^{-x(1-\cos\theta)}\,d\theta,\quad
 v(s)=\frac{s^2}{2}\,a(4s)^4,\quad v_\infty=\frac1{128\pi^2}.
$$
Uniformly for $1/4\le s\le L^{1/16}$ and all sufficiently large $\beta$ the calculation gives
$$
 \boxed{\quad
   \beta s^2 D_s=\frac d2 v(s) + O\!\left(s^2\sqrt{\log\beta/L}\right),\qquad
   \beta^2\mathcal C(s)=\frac{d c_A}{2}v(s)^2+O\!\left(s^4\sqrt{\log\beta/L}\right).
 \quad}                                                               \tag{1}
$$
In particular whenever $s\to\infty$ and $4s\le L^{1/16}$,
$$
 \boxed{\quad
 \frac{C_s}{D_s^2}=\frac{2c_A}{d}+o(s^{-2}),\qquad
 \frac{\mathcal C(4s)}{\mathcal C(s)}
                     =1-\frac{3}{16s}+O(s^{-2}).
 \quad}                                                               \tag{2}
$$
For fundamental $SU(2)$ one has $c_A=8,d=3$, giving $16/3$ in the first formula. Time $4s$ doubles the diffusion length. In particular $1/\sqrt{\mathcal C}$ **increases** on these steps. The additive GTG descent condition does not hold for this choice of uncorrected observable over all the early doublings. The [Lean one-loop growth theorem](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_rigidity_flexibility.lean#L445) concerns its stated continuum running model. These two statements use different limits.

The proof below controls the error of replacing the nonlinear action and flow by their Gaussian calculation within a restricted joint limit. For comparison the $1/(8s)$ cutoff term in the **energy** factor is the Wilson–Wilson–plaquette coefficient in [Fodor et al., table 1 and eq. (3.27)](https://arxiv.org/pdf/1406.0827#page=8). No claim of novelty is made for that coefficient.

## 2. A uniform one-face estimate

Here is a version of the [periodic face argument](../wightman/shift-walls.md#3-periodic-fields-at-the-given-couplings) that also permits odd periods. Write $V$ for the number of vertices and $w_p=\beta(1-\tau(P_p))$. Then
$$
                         \mathbb E e^{w_p/2}\le C .                     \tag{3}
$$

To see this, reduce the coupling on this face to $\beta/2$. Repeat the marked pattern successively along each axis using the trace Hölder inequality. In an axis of length $n$ the partition integral is the trace of the product of $n$ positive layer operators $A_j$. It is at most $\prod_j(\operatorname{Tr} A_j^n)^{1/n}$. Each trace on the right repeats one layer along that axis. In each repetition the only marked faces have the original orientation.

* For either axis in the marked plane the modified part is in the kinetic kernel of the layer. The spatial factors are the same in all layers and are split equally between the ends. Before averaging time links the kinetic part is a product of link convolutions by the central functions $\exp(b\tau(g)-b)$, one coefficient per spatial link. These kernels are positive by the tensor power series of the real matrix inner product, with nonnegative coefficients. They are trace class by the same series, since the total integral of the diagonal is finite. Integrating time links composes this product with the orthogonal projection onto vertex-gauge invariants. Centrality makes them commute even with nonconstant link couplings. Sandwich by the two identical spatial factors to obtain $A_j$.
* For either perpendicular axis the kinetic kernel $K$ is common. The varying spatial factor $M_j$ is a bounded nonnegative multiplication. Now use $A_j=K^{1/2}M_jK^{1/2}$ and cyclicity. This gives the same repeated-layer interpretation.

Thus the partition ratio is at most $(Z_{\rm rep}/Z)^{1/V}$, with the whole orientation at half coupling in $Z_{\rm rep}$. Bound this by $(Z_{\beta/2}/Z_\beta)^{1/V}$ using the nonnegative action. In a spanning tree gauge constraining all $3V+1$ remaining links to a ball of radius $\beta^{-1/2}$ gives $Z_\beta\ge e^{-CV}\beta^{-d(3V+1)/2}$. For the reverse bound at half coupling, gauge time links to one except across one cut and keep only temporal squares away from that cut. Integrate the spatial links successively from one end using $\int e^{-\beta(1-\tau(g))/2}dg\le C\beta^{-d/2}$ by the identity chart and compactness. This gives $Z_{\beta/2}\le(C\beta^{-d/2})^{3V(1-1/n)}$. The remaining $(\log\beta)/n$ in the intensive bound is bounded. This proves (3).


## 3. Coupling curvature with an infinite Gaussian lattice field

Put the internal links of an open $L^4$ cube in a coordinate tree gauge based at its low corner. Write $F_p$ for $\sqrt\beta$ times the projected skew part of a plaquette in this gauge. Thus it transforms by common conjugation under a change of the frame at the root and $|F_p|^2\le2 w_p$. We claim that there is a coupling of the true cube marginal with the restriction $Z$ of an infinite centered Gaussian two-form, satisfying
$$
      \mathbb E\sum_{p\ \mathrm{internal}} |F_p-Z_p|^2
                         \le C L^3\log\beta .                        \tag{4}
$$
The covariance of $Z$ is the orthogonal projection $\Pi$ onto the closure of curls of finite edge arrays on the infinite lattice, independently for each color. We give the comparison in detail because a qualitative local limit with no rate would not determine the sign in (2). The pressure argument is related to the [open cube calculation for fixed patches](../wightman/gtg-decoupling.md#proof-of-3).

**Open cube.** Let $\eta$ be the Wilson law using only internal faces and probability Haar on internal links. The tree links can be integrated out by independent Haar frame variables at the nonroot sites, leaving $b_L=4(L-1)L^3-L^4+1$ off-tree variables. Put them in the identity chart $\exp(A_e/\sqrt\beta)$ with zero entries on the tree. The map $A\mapsto d_{\rm lat}A$ is injective on these coordinates. To see the quantitative inverse, insert an off-tree edge between the two tree routes for its endpoints. Interchanging the extra step with the remaining coordinate steps uses at most $4L$ squares. This writes $A_e$ as a signed sum of at most $4L$ curls. It also bounds the chord of each tree-gauged group link by the sum of that many face chords.

On the box $|A_e|\le C_0 L^{7/2}$ the log density against the flat Lebesgue measure, apart from the constant Haar factor, is
$$
    -\tfrac12\|d_{\rm lat} A\|_2^2+
       O(L^4 L^{21/2}/\sqrt\beta+ L^4 L^7/\beta)
          =-\tfrac12\|d_{\rm lat} A\|_2^2+O(L^{-3/2}).
$$
Use the third-order remainder for the action on four near-identity links, and smoothness and inversion symmetry of the Haar Jacobian in exponential coordinates. If every face chord is at most $L^{5/2}/\sqrt\beta$, the tree argument ensures this chart condition for a suitable $C_0$. Thus the omitted open-cube Haar integral is at most $e^{-c L^5}$. The retained Gaussian normalizer with its Haar factors is at least $e^{-C L^4\log\beta}$ by restricting every $A_e$ to the unit ball. The full Gaussian curl has covariance the orthogonal projection onto the open curl space, so its individual face variances are bounded. The inverse tree formula and Gaussian tails show that the Gaussian mass outside the chart is at most $C L^4 e^{-c L^5}$. These bounds prove the uniform comparison of normalized densities on the chart, including the normalization on the entire group.

**Cost of the cuts.** Tile the rectangle by disjoint cubes of $L$ vertices per side, leaving boundary strips shorter than $L$. Let there be $n$ cubes. Compare the full law with the product of $n$ open laws and independent Haar on all remaining links. The number of faces or edges outside the cubes is $O(n L^3)$, counting also all faces crossing a cut, since the side lengths are at least $\beta$. The density relative to the product is the exponential of minus the extra nonnegative costs divided by its mean. That mean is at least $\exp(-C n L^3\log\beta)$, for the following reasons.

* In each cube require all off-tree boundary links (both endpoints on the boundary suffices) to have $|A_e|\le1$. In the open Gaussian coordinates this costs probability at most a factor $\exp(C L^3\log L)$. Indeed their joint covariance has eigenvalues bounded below by a positive constant by boundedness of the difference operator. The diagonal entries are at most $CL^2$ by the inverse tree formula. The determinant is bounded by the product of these entries. Integrating the joint density over the product of unit balls gives the lower bound. The Gaussian tail outside the chart is negligible compared with this probability, and the density comparison transfers it to the open Wilson law.
* Require also that the frames at boundary vertices lie within $\beta^{-1/2}$ of one. In the original coordinates every internal boundary link is then within $C/\sqrt\beta$ of identity. Require the remaining Haar links outside the cubes to satisfy the same condition. This costs a factor at most $\exp(C n L^3\log\beta)$. Every extra face now has bounded cost, since any of its internal edges is on a cube boundary.

The relative entropy of the full law with respect to the product is consequently at most $C n L^3\log\beta$. Entropy dominates the sum of the relative entropies of the individual cube marginals, and translation invariance makes these equal. Passing to tree gauge can only decrease relative entropy. For the true gauge-fixed marginal $\rho$ of one cube this yields
$$
                         \operatorname{Ent}(\rho\mid\eta)
                              \le C L^3\log\beta .
$$

**Transport.** By (3) and the tree estimate the true marginal is outside the chart with probability at most $C L^4 e^{-c L^5}$. Condition on the chart. The entropy chain rule on that event and the density comparison just proved bound the conditional relative entropy in the variable $d_{\rm lat}A$ against the standard Gaussian on the open curl space by $C L^3\log\beta$. Here injectivity makes the change one to one onto its image. The [Gaussian transport inequality](https://arxiv.org/pdf/1003.3852#page=6) couples these variables with expected squared Euclidean cost at most twice that entropy. The constant is dimension independent by tensorization. Equivalently one can couple successive conditional coordinates by monotone transport and sum the one-dimensional bounds using the entropy chain rule.

On the chart each projected face differs from its linear curl by at most $CL^7/\sqrt\beta$, hence the total squared error is $O(L^{18}/\beta)$. On the omitted event use a fresh copy of the Gaussian, bounding $|F|\le C\sqrt\beta$ there. This couples the true $F$ to the open Gaussian at the required cost.

**Removing the boundary of the Gaussian.** Couple both the open Gaussian and the infinite one by projecting the same white noise on faces. The interior curl space consists of curls of edges all of whose incident faces are inside the cube, extended by zero. It is contained in both projection ranges and has dimension at least $d(3L^4-O(L^3))$, since only $O(L^3)$ edge directions were dropped. The trace of the open projection is $d b_L$. The infinite projection has diagonal $1/2$ per component and color by axis symmetry and symbol rank three on the six-dimensional two-form space at every nonzero frequency. Its trace restricted to internal faces is $3dL^4+O(L^3)$. Subtract the common interior projection from both and use the squared triangle inequality. The expected squared difference on the cube is $O(L^3)$. Composing the couplings gives (4).


## 4. Controlling the actual flow on the coupled cube

Take $x$ uniformly among origins in the central cube of half the side, independently of the fields. All expectations of the original invariant readings are unchanged by this choice by translation invariance. Extend the tree gauge transformation on the cube to the entire torus. By covariance of Wilson flow the readings at $x$ are unchanged. In these coordinates use
$$
     X_{ij}(s,x)=s\sqrt\beta\ \operatorname{curv}(P_{ij}(s,x)),\qquad
     Z_{ij}(s,x)=s(e^{-s\Delta} Z)_{ij}(x).
$$
Here $\operatorname{curv}$ projects $(P-P^{-1})/2$ orthogonally to the Lie algebra, and $\Delta=d_{\rm lat}\delta_c+\delta_c d_{\rm lat}$ is the nonnegative lattice Laplacian. We show that
$$
           \|X_{ij}(s,x)- Z_{ij}(s,x)\|_{L^2}
                      \le Cs\sqrt{\log\beta/L}.                    \tag{5}
$$
In addition $\|X_{ij}(s,x)\|_{L^p}\le C_p s$ for every fixed finite $p$. These norms include the random choice of $x$.

**Locality.** Retain just the tree-gauged interior links as initial conditions and set all others on the infinite cover to identity. The change this makes at the marked plaquettes is $O_M(L^{-M})$ for every $M$. Indeed the Wilson force is smooth, of fixed range and uniformly Lipschitz in matrix chord on the compact group. Lift the actual flow periodically. The differences of these two solutions are bounded by the initial differences propagated by the exponential of a fixed nonnegative bounded finite-range matrix on edges. This follows by iterating the integral inequalities for the differences. No term of order below $cL$ reaches the center, so the bound is $C\sum_{j\ge c L}(Cs)^j/j!$ for the entire time range. One may equally use a large periodic extension and take a limit by this same bound. In particular this estimate does not require the exterior to be in the identity chart.

**Nonlinear control.** Work first on the chart event from section 3. Use unscaled link logarithms $a(s)$ in the truncated initial problem, so $\|a(0)\|_\infty\le C L^{7/2}/\sqrt\beta=:\epsilon$. In the chart,
$$
        a'=-\delta_c d_{\rm lat} a+\mathcal N(a),\qquad
                   \|\mathcal N(a)\|_\infty\le C\|a\|_\infty^2 .
$$
The linear term is the Hessian at the critical identity, obtained by expanding the action to $\sum |d_{\rm lat}a|^2/2$. The quadratic bound has a fixed constant by locality. The linear propagator on edges has supremum norm at most $1+Cs$, since
$$
 e^{-s\delta_c d_{\rm lat}}
       =I-\delta_c\int_0^s e^{-r\Delta}d r\, d_{\rm lat}
$$
and the ordinary heat operator is a contraction in supremum norm. The identity follows by power series, using $d_{\rm lat}^2=0$. Duhamel's formula gives $\sup_{r\le s}\|a(r)\|_\infty\le C'(1+s)\epsilon$ by continuity, since $s(1+s)^2\epsilon=o(1)$. The error from the linear flow is at most $C s(1+s)^3\epsilon^2$. Expanding the final curvature and commuting the curl through the linear evolution now give, in scaled colors before the outer factor $s$,
$$
 \sqrt\beta\ \operatorname{curv}(P_{ij}(s,x))
          =(e^{-s\Delta}F)_{ij}(x)
             +O\!\left((1+s)^4 L^7/\sqrt\beta\right)+O_M(L^{-M}).
$$
Here $F$ can be set to zero outside the internal faces. Indeed the curl of the truncated logarithms and the initial projected curvature differ by $O(\epsilon^2)$ before scaling on all internal faces, and the heat tails across the remaining distance are smaller than any power. The omitted chart event has probability $O(L^4 e^{-cL^5})$ by (3), so polynomially bounded errors there do not affect any fixed moment. This also proves the claimed $L^p$ bound by (3) and contraction, with a negligible contribution from the omitted event.

**Using (4).** The scalar heat kernel is a probability kernel in each orientation and color. The expected sum of squared errors on the internal faces after averaging is bounded by the same sum in (4), extending the initial difference by zero. The exterior Gaussian tail has negligible $L^2$ norm at the marked points by the heat tail estimate and the uniform one-site variance. Divide by the order-$L^4$ number of allowed origins. The deterministic error above is smaller than the resulting root mean square bound, proving (5). In particular no pointwise estimate on the true law conditioned on a specially selected boundary is needed.


## 5. Evaluation with the actual complementary planes

For the infinite field use Fourier variables $k\in[-\pi,\pi]^4$, $\zeta_j=e^{ik_j}-1$, $\lambda=\sum_j|\zeta_j|^2$. The projection onto curls has symbol exterior multiplication by $\zeta$ followed in operator notation by its adjoint on the right, divided by $\lambda$. Its $ij$ diagonal is $(|\zeta_i|^2+|\zeta_j|^2)/\lambda$ and its entries between disjoint planes are zero. With the heat factors the diagonal integrates to
$$
     \frac{s^2}{2}\int e^{-2s\lambda}\frac{d^4k}{(2\pi)^4}
                            =\frac{s^2}{2}a(4s)^4.
$$
Thus the two Gaussian marks in (5) are independent with the same per-color variance $v(s)$. They give the moments
$$
 \mathbb E \frac12|Z_{12}(s,x)|^2=\frac d2 v(s),\qquad
 \mathbb E\frac12|[Z_{12}(s,x),Z_{34}(s,x)]|^2
       =\frac12\sum_{ij}|[e_i,e_j]|^2 v(s)^2=\frac{d c_A}{2}v(s)^2.
$$
This independence uses the complementary choice. Shared-edge plaquettes may have nonzero covariance at finite flow time in lattice units.

Replacing each factor of a homogeneous polynomial of degree $k=2,4$ in turn by its coupled partner costs at most $C s^k\sqrt{\log\beta/L}$ in expectation by (5), Cauchy and the $L^{2(k-1)}$ bounds. Finally the price and commutator price in the group have these precise quadratic and quartic leading terms in projected curvature coordinates. Indeed the projected curvature at the identity has derivative the identity, the group commutator starts with the Lie bracket, and the price is half the squared chord. By Taylor expansion on the chart the respective scaled errors cost at most $C s^2/\sqrt\beta$ and $C s^4/\sqrt\beta$ in expectation, using the moment bounds and the fact that the final links stay near identity there. Bad events are negligible as in section 4. This proves (1).

The expansion at infinity can be obtained without any group calculation. In $a(x)$ put $y=\sqrt{2x}\sin(\theta/2)$. The resulting measure is $\sqrt{2/x}\,e^{-y^2}(1-y^2/(2x))^{-1/2}dy/\pi$. On $y^2\le x$ expand the last factor as $1+y^2/(4x)+O(y^4/x^2)$ and on the rest bound the exponential by $e^{-x}$ before integrating the square root singularity. Hence
$$
       a(x)=(2\pi x)^{-1/2}(1+1/(8x)+O(x^{-2})),\qquad
       v(s)=v_\infty(1+1/(8s)+O(s^{-2})).
$$
The errors in (1) are $o(s^{-2})$ uniformly, since $s^6\sqrt{\log\beta/L}\to0$ in the stated range. This proves (2). In the inverse coordinate the change is
$$
   \frac1{\sqrt{\mathcal C(4s)}}-\frac1{\sqrt{\mathcal C(s)}}
        =\frac{3\beta}{32s\sqrt{d c_A/2}\ v_\infty}(1+O(1/s)).
$$
In particular this lattice contribution can dominate an additive order-one running effect even when the smoothing width in links tends to infinity.

## 6. A uniform sign test for the heat factor

There is a direct inequality which also covers bounded flow times. Put
$$
    q=1-\cos\theta,\qquad I_j(x)=\int_0^\pi q^j e^{-xq}\,d\theta,\qquad
    F(x)=x^4 I_0(x)^8 .
$$
Thus $F(4s)=1024\pi^8 v(s)^2$. Differentiation gives $I_j'=-I_{j+1}$. Integrating the derivative of $\sin\theta\,e^{-xq}$ gives $I_0-(1+2x)I_1+xI_2=0$. At $x=1$ integrate instead the derivative of
$$
 \left(\sin\theta\cos\theta+\frac{\sin^3\theta}{3}
                  -\frac73\sin\theta\right)e^{-q}.
$$
The derivative is $e^{-q}\big(7q/3-5/4-(\sin^2\theta-1/2)^2/3\big)$. This proves $28 I_1(1)\ge15 I_0(1)$. Now
$$
 \frac{d}{dx}\left[e^{2x}\big((x-1/16)I_1-I_0/2\big)\right]
                   = e^{2x}(6I_1+I_2)/16\ge0.
$$
The bracket starts nonnegative at one. Hence $(32x+1)I_0\le64x^2 I_1$ and $8x^2 F'(x)\le-F(x)$ for $x\ge1$. The mean value theorem gives
$$
       3 F(4x)\le128 x\,(F(x)-F(4x)).
$$
Even relative errors of size $1/(400x)$ on both readings leave the sign strict. Since $v$ is bounded below away from zero in (1), we conclude
$$
 \boxed{\qquad \mathcal C(4s)<\mathcal C(s)
           \quad(1/4\le s,\ 4s\le L^{1/16},\ \beta\ \text{sufficiently large}).\qquad}
$$

The [Lean verification](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_heat_kernel.lean) covers the angular integrals, the sign and its stability given the indicated relative errors. The coupling, nonlinear comparison and Wilson identification in (1) are on paper. [The independent numerical checks](../../../ym/experiments/gtg_heat_kernel.py) compare the linearized force and third-order time step with the existing quaternion code, integrate the angular moments and evaluate the lattice heat multiplier. They use no sampling from the Wilson ensemble.

The two flow times $0.4$ and $0.8$ in the [small-box experiment](gtg-rigidity-flexibility.md) give the limiting ratio $\mathcal C(0.8)/\mathcal C(0.4)\simeq0.5977774$ from (1). The small-box values at $\beta=2.25$ in the experiment rise instead. Neither the volume nor the weak-coupling limit of (1) is established by that data.

For testing a physical running claim, one can divide $\mathcal C(s)$ by the calculable factor $(v(s)/v_\infty)^2$. This removes the specific lattice effect isolated here. The remaining error in (1) is too large to infer an order-one additive change in the inverse coordinate for that corrected observable. This calculation rules out using the **raw** observable on those early steps. It neither rules out positive physical mass nor gives a lower bound for the [late, filtered comparison](../wightman/gtg-smoothed-history.md#7-a-lower-comparison-sequence-for-the-gtg-step).

The [crossing analysis](gtg-crossing-budget.md#4-clover-averaging-changes-the-sign) gives the opposite sign for clover and shows why a gain can be too large. [Fixed and varying translation filters](gtg-finite-stencils.md) separate a more general obstruction from a way to suppress the cutoff effect.
