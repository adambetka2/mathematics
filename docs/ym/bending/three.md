# A weighted estimate for three colors

[Research map](results.md) · [Lean channel table and two orders](../../../ym/lean/joint/three.lean) · [Lean sign argument and ten orders](../../../ym/lean/joint/orders3.lean) · [Independent integer check](../../../ym/experiments/bending/colors.py)

**Scope, 16 December 2026.** This is a fixed-spacing Hamiltonian calculation. The mathematical argument uses the parallel YMSpin notes on compact Fourier series, exterior powers, static charges and plaquettes. Our contribution here is the price for three colors, a sign argument valid at every order and a ten-term bound. The last two Lean files import the actual parallel project. They prove the scalar and norm implications below. The realization by group Fourier series, projection rules and elliptic operators in sections 1–4 remains a mathematical argument for review.

## 1. Units and target

On an even periodic cubic spatial lattice of side at least six take the electric operator $T=-\sum_e\Delta_e$ in the metric $-\operatorname{Re}\operatorname{tr}(XY)$ and

$$
H=T-b\sum_p\operatorname{Re}\operatorname{tr}_{\mathbf 3} U_p,\qquad 0\le b\le 0.282 .
$$

Use the **unnormalized** trace, one orientation per face, an equal real coupling and continuous time. We obtain the following sufficient estimates in these electric units, conditional on the operator realization explained below.

| Upper limit on $b$ | Lower bound on the physical excitation energy | Certificate |
|---:|---:|---|
| 0.25 | 3.46 | Two orders |
| 0.28 | 0.679 | Two orders |
| 0.2812 | 0.064 | Two orders |
| 0.282 | 0.101 | Ten orders |

The last row is stronger because the estimate pays for more coefficients. These endpoints concern the estimates. There is no asserted transition there. The ten-order calculation retains at least $0.00947$ of the free lower bound in any sector satisfying the drift hypotheses. For a fundamental static pair at graph distance $d$, the free cost is at least $8d/3$ by the center charge on successive distance cuts. This last interpretation needs the sector construction. The result does not identify a physical lattice spacing, a renormalized coupling or an interacting continuum limit.

## 2. A small basis of representations

For an irreducible label $(a,b')$ its Casimir and its degree are

$$
C(a,b')=\tfrac23(a^2+ab'+b'^2+3a+3b'),\qquad n=a+b'.
$$

Let $F,S,A$ stand for $\mathbf 3,\mathbf 6,\mathbf 8$ and allow conjugates. The second is the symmetric square and the third the adjoint. For an edge pair $V,W$ write $H(V,W)$ for the mean of the absolute symbol over the two orientations of $V$. On a summand $Z$ of $V\otimes W$ the symbol is $(C_V+C_W-C_Z)/2$ with probability $\dim Z/(\dim V\dim W)$ per copy. The signed mean vanishes by tracelessness. Conjugating both sides preserves the distribution. Write $\kappa=5/48$.

Fix $p_F=C_F=8/3$. For each of the three letters choose the **least** price permitted by the pair with $F$, namely $p_X=H(F,X)/(\kappa p_F)$. This gives

$$
 (p_F,p_S,p_A)=(8/3,14/3,9/2).
$$

It works simultaneously for the other three pairs.

| Pair | $H$ | $\kappa p_Xp_Y$ |
|---|---:|---:|
| $F,F$ | $20/27$ | $20/27$ |
| $F,S$ | $35/27$ | $35/27$ |
| $F,A$ | $5/4$ | $5/4$ |
| $S,S$ | $19/9$ | $245/108$ |
| $S,A$ | $2$ | $35/16$ |
| $A,A$ | $27/16$ | $135/64$ |

For example $F\otimes S$ has dimensions 10 and 8, and $\bar F\otimes S$ has dimensions 15 and 3. Their absolute means are $40/27$ and $10/9$. The Lean table checks the arithmetic, both orientations, each dimension sum and the minimality assertion from the supplied entries. [colors.py](../../../ym/experiments/bending/colors.py) derives the entries independently using the two-row Jacobi–Trudi formula and horizontal strips, checking zero mean and variance $C_V C_W/8$ as well.

For arbitrary $(a,b')$, match $k=\min(a,b')$ opposite factors into adjoints and write $|a-b'|=2j+i$ with $i=0$ or $1$. Take the highest-weight summand in the product of $i$ fundamentals, $j$ symmetric squares and $k$ adjoints, conjugating the first two if needed. Set

$$
 p(a,b')=\tfrac83 i+\tfrac{14}3 j+\tfrac92 k.
$$

To see why the estimate survives this step, restrict the tensor symbol to the two highest-weight subspaces. It is the compression of a sum of pair symbols. In a unit eigenbasis of the compression, the absolute value of each diagonal entry is bounded by the sum of the diagonal entries of the absolute individual symbols. The normalized projection to each highest-weight subspace has scalar reduced density on each factor by irreducibility. The two inputs are independent under the product projection. Consequently the trace bound is a sum of the letter bounds, with the two orientations averaged together. Hence $H(V,W)\le\kappa p(V)p(W)$.

The price is at most the Casimir. For $n\ge2$ it has room on both sides,

$$
p+\tfrac23\le\tfrac83 n,\qquad C\ge\tfrac83 n+\tfrac23 .
$$

These inequalities are checked in `Three.expensive`. The compression step is an input to `Three.compression`. The estimate applies to unbounded labels. As a finite cross-check, all 4,225 ordered pairs through $a+b'\le10$ passed an independent calculation. The potentially cheaper assignment $p(V)=H(F,V)/(\kappa p_F)$ on **every** representation also passed that finite test. Its general validity is a separate question, unused here.

## 3. A discount at every order

Use an even-to-odd orientation on all links. For a nonconstant multiedge representation $\nu$ put $P_\nu=\sum_e p(\nu_e)$ and $D_\nu=\sum_e C(\nu_e)$. In the compact Fourier algebra convention $f(U)=\sum_\nu\operatorname{tr}(A_\nu\pi_\nu(U))$, charge a vacuum coefficient $\|A_\nu\|_1 P_\nu/D_\nu$. Here $\|\cdot\|_1$ is the trace norm. The ordinary Fourier norm uses $\|A_\nu\|_1$. Put

$$
 L_e(z)=\sum_{\nu\ne0}\frac{p(\nu_e)}{D_\nu}\|A_\nu(z)\|_1 .
$$

Use the weighted sum per edge for the spatially symmetric, gauge-invariant, real vacuum space $X$, and the ordinary total norm on the mean-zero excitation space $Y$. Constants are removed by the Haar projection $\Pi$. With $\Gamma$ here denoting the gradient pairing, set $B(x,y)=\Pi\Gamma(T^{-1}x,T^{-1}y)$ and use $C$ for the mixed map on $X\times Y$.

For singular vectors of a gauge-invariant input, the left and right reduced densities on each edge are scalar by the two endpoint actions. For an arbitrary other input, partial trace of a summand projection over the invariant input is scalar on the other irreducible. Thus both left and right marginal laws are the dimension law. In a full output channel the norm contribution of a rank-one product is at most the geometric mean of the two projection probabilities, hence at most their arithmetic mean. This does not require independence between different links. Average the first real input with its conjugate, preserving each singular value. The ordinary output norm is at most $\kappa\sum_e L_e(x)L_e(y)$. By symmetry each $L_e(x)$ is $\|x\|_X$. The weighted output is cheaper, so both bilinear estimates have constant $\kappa$ in the indicated spaces. The ordinary output bound also lets the bilinear map extend by truncation despite the weights tending to zero.

Here is the useful extra observation. If a link multiplier is **negative**, the output Casimir exceeds the sum of the two input Casimirs. Both inputs must be nontrivial, so the output is neither trivial nor fundamental. The negative part pays **exactly half** of the absolute first moment because the signed mean vanishes. This remains true for each marginal separately.

At order $d$ the sum of degrees over all links is at most $4d$. Indeed a face has four fundamental labels, and degree is subadditive under tensor products since subtracting either simple root lowers the sum of the Dynkin labels by one. With at least one high label the two inequalities of section 2 give

$$
\frac{P_\nu}{D_\nu}\le \frac{32d-2}{32d+2}=1-\frac{2}{16d+1}.
$$

Apply this **before** summing the edge costs. On each edge the negative terms earn the discount, and on the rest use $P_\nu/D_\nu\le1$. [Orders3.sign](../../../ym/lean/joint/orders3.lean) checks this for arbitrary finite signed lists. Thus whenever the input orders add to $d$, the weighted bilinear cost has factor

$$
 \kappa_d=\kappa\left(1-\frac1{16d+1}\right).
$$

This argument needs no higher tensor enumeration. It applies to the vacuum coefficients with their degree bound. On an arbitrary excitation we still use $\kappa$.

## 4. Paying for the first two orders

Let $v=b\sum_p\operatorname{Re}\operatorname{tr} U_p$. On a cubic torus the number of faces equals the number of edges. A fundamental face trace has Fourier norm $3^2$ by contracting the unit invariant tensors at the corners. Thus $\|v\|_X\le9b$. For $B(v,v)$ the two electric denominators give $(4C_F)^2$. Disjoint faces contribute zero. A repeated face uses the character product over all four edges. Delete its constant summand. In a distinct adjacent pair only the shared link is fused, and the six other links cost 16 in total. For one ordered choice the respective bounds before division are

$$
\begin{aligned}
S_0&=2\left(\tfrac23\,6^2\frac{p_S}{20/3}+\tfrac43\,3^2+
\tfrac13\,8^2\frac{p_A}{6}\right)=\frac{448}{5},\\
S_1&=\frac{81}{2}\left[\frac49\left(1+\frac{16+p_S}{16+20/3}\right)
+\frac8{27}\left(1+\frac{16+p_A}{16+6}\right)\right]=\frac{10770}{187}.
\end{aligned}
$$

The coefficients $4/9,8/27$ are the individual absolute channel contributions in the two orientations. Twelve ordered neighbors per face give

$$
 \|B(v,v)\|_X\le A b^2,\qquad A=\frac{S_0+12S_1}{(4C_F)^2}=\frac{821223}{119680}.
$$

## 5. From the coefficients to an excitation bound

Take $z_1=v$, $z_n=\sum_{i=1}^{n-1}B(z_i,z_{n-i})$ and $z_0=0$. The norm recursion of section 3 bounds the coefficients from $n=3$ onward. For $w=\sum_{i=1}^N z_i$, the residual $v+B(w,w)-w$ consists exactly of the ordered terms with $i+j>N$. If $u_i$ dominate the norms, write

$$
 M=\sum_{i=1}^N u_i,\qquad r=\kappa\sum_{1\le i,j\le N,\ i+j>N}u_i u_j .
$$

When $r+2\kappa Mh+\kappa h^2\le h$ and $2\kappa(M+h)<1$, the equation $z=v+B(z,z)$ has a solution within $h$ of $w$ by contraction. For $N=2$ we can use $\kappa_3,\kappa_4$ also in $r$. The smaller quadratic root then gives the retained fraction $\sqrt{(1-2\kappa M)^2-4\kappa r}$.

For $N=10$ and $b=0.282$ rounding each $u_i$ **up** to billionths gives $M=3.986537697$ and $r<0.068704$. The rational choice $h=0.768$ retains at least $0.00947$. [Orders3.sectors](../../../ym/lean/joint/orders3.lean) verifies the induction, all ten weights, the unpaid sum and the contraction, taking the graded norm estimates and the residual identity as hypotheses.

For the operator interpretation, $z$ is in the ordinary Fourier algebra by the stronger unweighted output estimate. Set $u=T^{-1}z$. In finite volume the two invariant derivatives of $u$ converge uniformly since each second derivative costs at most $D_\nu$. Then $e^{-u}H e^u1=Tu-\Gamma(u,u)-v$ is constant. The positive eigenfunction is a ground state by the gradient form identity. Elliptic regularity gives smooth eigenfunctions. Divide another eigenfunction by this ground state and subtract the Haar constant. For the resulting $f$ put $y=Tf\ne0$. Its projected equation is

$$
y-2C(z,y)=\lambda f,\qquad G\|f\|_Y\le\|y\|_Y.
$$

Hence $\lambda\ge G[1-2\kappa(M+h)]$. For the physical sector a nonconstant invariant label must have a cycle since a degree-one vertex cannot carry a singlet. The minimum cycle length is four, so $G=4C_F=32/3$. This completes the conditional calculation. Constructing the actual Fourier spaces and proving the representation-to-operator estimates inside Lean is still work to do. Even with that done, the fixed-spacing interval would leave the continuum problem open.

## 6. Cross-check with the parallel calculation

The two projects now contain byte-identical copies of `three.lean` and `orders3.lean`. The parallel YMSpin calculation subsequently continued the upper bounds to degree 192. We independently reproduced the three positive lower comparisons for three colors and continued the same recurrence to 1,024 in [colors.py](../../../ym/experiments/bending/colors.py). The extra rows are **integer checks outside Lean**. They count terms of a majorant, not exact coefficients of a wavefunction.

Use $Q=10^{36}$ and $W_i=\lceil Q u_i\rceil$ for the two seeds. Thereafter take

$$
 W_d=\left\lceil\frac{80d\sum_{i=1}^{d-1}W_iW_{d-i}}{48(16d+1)Q}\right\rceil,\quad
 P=\sum_{i\le N}W_i,\quad U=P^2-\sum_{i+j\le N}W_iW_j.
$$

We also recalculate $U$ by summing the complementary triangle directly. Check $10P<48Q$ and $(48Q-10P)^2-100U>(48Q s)^2$ exactly. The lower comparisons are

| $b$ | Orders | $s$ exceeds | $4C_F s$ exceeds |
|---:|---:|---:|---:|
| 0.282 | 192 | 0.0272 | $544/1875$ |
| 0.2822 | 192 | 0.0098 | $196/1875$ |
| 0.2822 | 1,024 | 0.01024 | $1024/9375$ |
| 0.282232 | 1,024 | 0.00124 | $124/9375$ |

This is a small gain in the allowed **bare** parameter. Its physical interpretation needs all the same hypotheses as the ten-order calculation. Increasing the expansion length does not compare the same theory at two lattice spacings.

## Scope of the estimates

| Question | Lean entry points | Boundary |
|---|---|---|
| Does a bend really use the previous geometry? | [Helix](../../../ym/lean/ym_mass_gap/bending/helix.lean), [Correction](../../../ym/lean/ym_mass_gap/bending/correction.lean), [Boost](../../../ym/lean/ym_mass_gap/bending/boost.lean) | Exact metric variation, scalar solver and jet algebra. Quantum metric coupling and covariance still need a field construction. |
| Can the detector miss low energy? | [Orders](../../../ym/lean/ym_mass_gap/bending/orders.lean), [Sharp](../../../ym/lean/ym_mass_gap/bending/sharp.lean), [Bridge](../../../ym/lean/ym_mass_gap/bending/bridge.lean) | See [the full list of hypotheses](orderings.md). Abstract packets by themselves are equivalent to the threshold inequality. |
| How can we read out an edge? | [Spectrum](../../../ym/lean/ym_mass_gap/bending/spectrum.lean), [Ball](../../../ym/lean/ym_mass_gap/bending/ball.lean), [Corners](../../../ym/lean/ym_mass_gap/bending/corners.lean), [Mixture](../../../ym/lean/ym_mass_gap/bending/mixture.lean), [Relative](../../../ym/lean/ym_mass_gap/bending/relative.lean) | Conditional radial and Gram identifications. The affine angular measure reduction, arbitrary polynomial degrees, infinite-dimensional extension of the geometric solver and free-field calculations are not completely formalized. |
| Can finite data settle the problem? | [Adaptive](../../../ym/lean/ym_mass_gap/identifiability/adaptive.lean), [Shape](../../../ym/lean/ym_mass_gap/bending/shape.lean), [Strain](../../../ym/lean/ym_mass_gap/bending/strain.lean) | A general impossibility result for positive spectra. A separate falsification test for radial data. No claim that all such spectra arise in Yang–Mills. |
| What estimate would suffice? | [Current](../../../ym/lean/ym_mass_gap/bending/current.lean), [Slabs](../../../ym/lean/ym_mass_gap/bending/slabs.lean), [Boxes](../../../ym/lean/ym_mass_gap/bending/boxes.lean), [Price](../../../ym/lean/ym_mass_gap/bending/price.lean) | The witnesses, physical matching and operator realizations remain inputs. See [derivations](returns.md). |
| What did the parallel calculation add? | [TimeBlocks](../../../ym/lean/joint/time_blocks.lean), [StressShape](../../../ym/lean/joint/stress_shape.lean), [ShortScale](../../../ym/lean/joint/short_scale.lean), [ResponsePrice](../../../ym/lean/joint/response_price.lean) | Actual imports of the time-block estimate, shear formula, limiting kernel and variational bounds. |
| What does the lattice result prove? | [Two colors](../../../ym/lean/ym_mass_gap/bending/spin/fifth.lean), [three colors](../../../ym/lean/joint/three.lean), [ten orders](../../../ym/lean/joint/orders3.lean) | Verified norm implications at fixed spacing. See [the group and operator steps still on paper](three.md). |

## The two-color starting point

The [Spin directory](../../../ym/lean/ym_mass_gap/bending/spin) contains four adapted dependencies from the parallel project, `Casimir`, `Fusion`, `Newton` and `Gap`. Each carries the original source hash and the scope of adaptations. Our [weight](../../../ym/lean/ym_mass_gap/bending/spin/weight.lean) for twice-spin $n$ is $p_n=n(n+2)/(n+1)$, with Casimir $c_n=n(n+2)/2$. The fundamental input fixes the least product prices when $p_1=3/2$. For both labels at least two the second moment suffices. The resulting absolute edge bound is $p_n p_m/3$.

[Grade](../../../ym/lean/ym_mass_gap/bending/spin/grade.lean) discounts a high output among at most twelve fundamental factors by $4/57$. Half of the absolute fundamental interaction pays it. At second order a repeated face has ratio $2/3$, a distinct adjacent one has ratios $1$ and $35/39$. This gives the coefficient $A=161/39$. With a second-order center the discriminant is

$$
D(b)=1-\tfrac{16}3b+\left(\tfrac{64}9-\tfrac43 A\right)b^2+
\tfrac{32}9 A\,\tfrac2{57}b^3.
$$

[Fifth.physical](../../../ym/lean/ym_mass_gap/bending/spin/fifth.lean) gives $6\sqrt{D(b)}$ as a lower bound for represented excitations through $b=0.2003$ with the required [fusion estimates](../../../ym/lean/ym_mass_gap/bending/spin/fusion_bound.lean), second-order and drift inputs. At $b=1/5$ this is greater than $0.249$. The [three-color integer check](#6-cross-check-with-the-parallel-calculation) reproduces the parallel degree-192 lower comparisons and extends the calculation to degree 1,024 outside Lean. We did not audit the entirety of the parallel project. The coupling conventions here and in [Three](three.md) are distinct from the earlier four-dimensional Euclidean Wilson estimate.
