# A directional purity test in four dimensions

[Physical Wilson problem](../status.md) · [Earlier thermal comparison](thermal-calibration.md) · [Shifted boundary theorem](shift-edge.md) · [Opposite slices](opposite-bounds.md)

**Paper result.** A log inverse purity at most $\log(2601/2501)\simeq 0.0392053$ on one rectangular pair suffices for exponential decay of the shifted Wilson partition contrast. The first rectangle has a spatial side twice its time length. The second is a cube. The proof below applies to the actual Haar integrals and uses the running coupling unchanged on both boxes. It has not been formalized in Lean.

**Open estimate.** No physical size passing this test along the required refinements is known here. Sections 4–6 give a way to split the problem into locality of the eliminated variables and dependence of two regions of the remaining field. The latter can retain long-range correlations even when the first estimate is excellent.

## 1. Statement and normalization

Fix a compact matrix group and its faithful Wilson action. At each pair $(p,N)$ use $b=b_{N,p}$ from the [pinned run](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/PublishedLattice.lean). Write $D_N$ for the inverse mesh, $R_p$ for the physical period and $L=R_pD_N$ for the main side in links. The [cutoff schedule](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CutoffTrajectory.lean) gives $4\mid R_p$. Use the natural logarithm throughout.

Inside $F$ measure every length in **pairs of links**. Thus $F(n;a,b',c)$ is the log of the unnormalized partition function with probability Haar measure and link lengths $(2n,2a,2b',2c)$. Set

$$
 D(n;\Sigma)=2F(n;\Sigma)-F(2n;\Sigma),\qquad
 d(r)=\log\frac{(1+r)^2}{1+r^2}.
$$

Here $D(n;\Sigma)$ is a log inverse purity, distinct from the mesh denominator $D_N$. The sufficient condition is

$$
 \boxed{\exists A\in\mathbb N_{>0}\quad
 \exists^\infty p\quad\exists^\infty N,\quad
 s=A D_N,\qquad D(s;2s,2s,2s)\le d(1/50).}                 \tag{1}
$$

The physical lengths are $(2A,4A,4A,4A)$ and $(4A,4A,4A,4A)$. These auxiliary boxes need not be periods of the published sequence. The two unbounded quantifiers are nested. Every retained period admits arbitrarily fine successful meshes. We may restrict to $R_p\ge4A$ and $s\ge200$.

On those same indices the ordinary main partition function $Z$ and the one with the closing seam shifted by $D_N$ spatial links satisfy

$$
 0\le 2(1-Z_{D_N}/Z)\le 4\exp\{-R_p/(5A)\}.              \tag{2}
$$

Given the upstream continuum input, [seam_edge](../../../ym/lean/wightman/shift_edge.lean) therefore yields a selected sharp edge at least $1/(5A)$ on a refinement.

The [existing Lean comparison](../../../ym/lean/ym_mass_gap/thermal_bridge/defect.lean) uses $D(s;3s,3s,3s)\le 1/50$. Its theorem `threshold` gives excited trace at most $1/98$, `scale` propagates for $s\ge2000$, and `standard` recovers the older $1/1000$ bound at $148s$. Here $1/50$ bounds the **excited trace** at the initial scale. The permitted log inverse purity is larger and the spatial box is smaller. Since the geometries differ, the two hypotheses need not be ordered at fixed $s$. The [symmetric pressure](thermal-calibration.md) $81\log Z_{2s}-\log Z_{6s}$ in link lengths is a third quantity.

The method builds on the [OpenAI Haldane argument](https://github.com/openai/math/blob/main/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026/paper.pdf), [Grover's higher-dimensional extension](https://arxiv.org/abs/2611.07400), and in particular [Francescato, Lemmas 3.1–3.5](https://hexagonmath.org/pdf/2612.03348v1#page=7), following the three-dimensional work of [Sussman and Alpöge](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment). Francescato's preprint reports model review only. We give the estimates needed here, including the third transverse step and the conversion to physical units, independently of any numerical seed from those works.

## 2. Two moves on a rectangular torus

Keep the coupling fixed in this section and the next. The [two-link transfer expansion](../../../ym/lean/ym_mass_gap/torus/spectrum.lean) and [axis symmetry](../../../ym/lean/ym_mass_gap/torus/box.lean) apply on each of the rectangles. With time length $n$ and spatial slice $\Sigma$, let $\lambda_0>0$ be the top two-link eigenvalue. Remove one copy and put

$$
 x_0=1,\qquad x_i=(\lambda_i/\lambda_0)^n\quad (i\ge1),\qquad
 S_a=\sum_{i\ge1}x_i^a .
$$

All $x_i\in[0,1]$ and the sums converge for $a\ge1$. Then
$F(n;\Sigma)=n\log\lambda_0+\log(1+S_1)$ and $e^D=(1+S_1)^2/(1+S_2)$. For $0<r\le0.022$, $D\le d(r)$ implies $S_1\le r$. Indeed $e^D\ge1+S_1$ first gives $S_1<1$. Then $S_2\le S_1^2$ gives $d(S_1)\le D$ and $d$ increases on $[0,1]$.

### Widen a side

Set $q=1+1/n$. When one transverse side is $2n$, widen it to $2qn=2n+2$, with all other lengths fixed. Denote the new defect by $D'$. In the first log partition function, reading time along that side gives $F(n;2qn,\ldots)\le q F(n;2n,\ldots)$ by the power-sum inequality. In the second one exchange the widened side with the time side $2n$. Both terms can now be bounded using the old spectrum, giving

$$
 D'-D\le \frac{2}{n}\log(1+S_1)
                +\log\frac{1+S_2}{1+S_{2q}}.
$$

For $S_1\le r\le0.022$, the last term is bounded by

$$
 S_2-S_{2q}\le \frac{2}{n}\sum_{i\ge1}x_i^2\log(1/x_i)
            \le \frac{2}{n}r^2\log(1/r).
$$

Use $1-e^{-u}\le u$, extend the summand by zero at zero, and use that $x\log(1/x)$ is increasing up to $1/e$. Consequently $D'-D\le 2.2r/n$. On the interval in question

$$
 d'(r)=\frac{2(1-r)}{(1+r)(1+r^2)}\ge1.90.
$$

As $1.90\cdot1.16>2.2$, we may replace $r$ by $r(1+1.16/n)$ after each widening, provided the new value remains at most $0.022$. Starting from $r\le0.02$ and $n\ge200$, all three widenings fit, with final bound $v=r e^{3.48/n}\le0.02036$.

### Extend time

For a fixed slice suppose $D(n;\Sigma)\le d(v)$ with $0<v\le0.022$. Now $x_i$ and $S_a$ refer to this slice. We claim

$$
 D(n+1;\Sigma)\le d(v^q).
$$

Put $C=(1+v^2)/(1+v^{2q})$. As above, $\log C\le2(q-1)v^2\log(1/v)$. The function $f(x)=x-Cx^{2q-1}$ increases on $[0,v]$ because

$$
 \log((2q-1)Cv^{2q-2})\le2(q-1)[1-(1-v^2)\log(1/v)]<0.
$$

Thus $S_2-CS_{2q}=\sum_{i\ge1}x_i f(x_i)\le v f(v)=C-1$. In every pair $i<j$ at least one index is excited, so $x_i x_j\le v$. Write $D_+=D(n+1;\Sigma)$. Then

$$
 e^{D_+}-1=\frac{2\sum_{0\le i<j}(x_i x_j)^q}{1+S_{2q}}
 \le v^{q-1} C(e^D-1)\le\frac{2v^q}{1+v^{2q}}=e^{d(v^q)}-1.
$$

The factor $C$ keeps the loss proportional to $q-1$. A fixed loss per step would accumulate as the mesh is removed.

## 3. Propagation and the shifted seam

Starting from (1), put $r_s=1/50$ and $r_{n+1}=(e^{3.48/n} r_n)^{1+1/n}$. If $r_n\le1/50$ then

$$
 \log(r_{n+1}/r_n)\le[-\log 50+3.48(1+1/n)]/n<0.
$$

Induction using the two moves gives $D(n;2n,2n,2n)\le d(r_n)$ for every $n\ge s$. In particular

$$
 \frac{\log r_m}{m}
 =\frac{-\log50}{s}+3.48\sum_{n=s}^{m-1}\frac1{n^2}
 \le\frac{-\log50+3.48(1+1/s)}{s}<-\frac{0.4}{s}.
$$

At $m=R_pD_N/4$ the main cube has side $2m$ in pairs of links. Its full excited trace relative to the top is at most $r_m^2$ by squaring the weights at time $m$. The positive top vector is unique since the excited trace is less than one. Spatial translation commutes with the transfer and preserves this nonnegative unit vector. Each excited term in the real part of the shifted trace differs from its unshifted value by at most twice its weight. The [seam comparison](shift.md) gives $2(1-Z_{D_N}/Z)\le4r_m^2\le4e^{-0.8m/s}$, which proves (2). No spectral comparison between different spatial slices was used.

## 4. A single probability law for the test

Work on the shorter auxiliary rectangle of (1). Let $X,Y$ be the entire spatial slices at times zero and $s$ **links**. Their joint law $P$ has density $K(x,y)^2/Z_{\rm rect}$ with $K$ the symmetric, pointwise positive half-period kernel and $Z_{\rm rect}$ the shorter rectangle's partition function. Let $Q=P_X\otimes P_Y$. Write $h(P,Q)=1-\int\sqrt{dP\,dQ}$ and $H=\sqrt h$. The fourth powers of the singular values of $K/\sqrt{Z_{\rm rect}}$ sum to $e^{-D}$. Its largest singular value bounds the pairing with the two unit square roots of the marginal densities, hence is at least $1-h(P,Q)$. Jensen's inequality gives $1-h(P,Q)\ge e^{-I(X;Y)/2}$ for mutual information in nats. As in the [opposite-slice argument](../../quantum/wrapping.md), this proves

$$
 D\le-4\log(1-h(P,Q))\le2 I(X;Y).
$$

Either $I(X;Y)\le0.0196$ or $\|P-Q\|_{\rm TV}\le0.0097$ suffices for (1), where total variation is half the $L^1$ distance and $h\le\|P-Q\|_{\rm TV}$. A measurement of a small number of plaquettes gives a lower bound on dependence. An upper bound needs control of the discarded variables.

## 5. Retain the coarse field

Consider any joint law of a fine and coarse configuration, including a randomized blocking. At the fine level let $X,Y$ denote two disjoint regions surrounding the two slices. Let $C$ be the full coarse configuration, with $U,V$ the restrictions to enlarged, still disjoint regions. Call these regions collars. Choose local conditional kernels $K_X(\cdot|U),K_Y(\cdot|V)$ and let

$$
 J=\mathbb E_C\,\mathrm{KL}\big(P_{XY|C}\ \Vert\ K_X(\cdot|U)\otimes K_Y(\cdot|V)\big).
$$

By the chain rule, comparing the lifted law of $(C,X,Y)$ with the law that keeps $P_C$ and draws independently from these two kernels, one obtains

$$
 J= I(X;Y|C)+\mathbb E_C\mathrm{KL}(P_{X|C}\Vert K_X(\cdot|U))
                 +\mathbb E_C\mathrm{KL}(P_{Y|C}\Vert K_Y(\cdot|V)).
$$

The minimum is attained by $K_X=P_{X|U}$ and $K_Y=P_{Y|V}$. The last two terms then equal $I(X;C|U)$ and $I(Y;C|V)$. For these kernels, compare $(U,X,V,Y)$ to $P_U K_X\otimes P_V K_Y$. Its relative entropy against that product is at most $I(U;V)+J$ by dropping the rest of $C$ in the conditional comparison. Dropping $U,V$ gives

$$
 \boxed{I(X;Y)\le I(U;V)+J.}                                      \tag{3}
$$

The same bound holds for every choice of kernels by minimality. With the minimizing kernels there is also a bounded-error version. Write $b(X,Y)=\|P_{XY}-P_X\otimes P_Y\|_{\rm TV}$ and $\epsilon=\mathbb E_C\|P_{XY|C}-K_X\otimes K_Y\|_{\rm TV}$. The approximate joint law has exactly the desired marginals. Contraction of total variation under the product channel and the triangle inequality imply $b(X,Y)\le b(U,V)+\epsilon$. A bad set of coarse configurations costs at most its probability in $\epsilon$.

Iterate (3) from the fine slices to a fixed coarse level. A sufficient budget is $I_{\rm coarse}+\sum J\le0.0196$. At a fixed physical size the coarse problem has finitely many sites, but its law still depends on the cutoff and the period through the starting coupling. Exact comparison with the same auxiliary rectangles on the given trajectory is essential. The [published blocking history described here](shift-color.md#7-the-actual-published-blocking-kernels) on the main cube does not by itself supply that comparison on other boxes.

### A variant on the main cube

The [exact seam identity](shift.md) on the main cube is $2(1-Z_{D_N}/Z)=2H(P,\tau P)^2$, where $P$ is the opposite-slice law and $\tau$ moves only the second slice by one physical unit. Now take any local kernels as above with the second kernel equivariant under this displacement from the coarse to the fine level. Write $Q_*=(K_X\otimes K_Y)P_{UV}$ and $\tau'$ for the coarse displacement on $V$. Data processing and the triangle inequality for $H$ give

$$
 H(P_{XY},\tau P_{XY})\le H(P_{UV},\tau' P_{UV})+2H(P_{XY},Q_*),
 \qquad H(P_{XY},Q_*)^2\le\min\{J/2,\epsilon\}.                   \tag{4}
$$

Here the second inequality uses Jensen and contraction after marginalizing $C$. The first uses $\tau Q_*=(K_X\otimes K_Y)(\tau' P_{UV})$. For an actual hierarchy one must check the alignment of the collars and the equivariance of the kernels, including any shared frame choices.

For example, on a schedule $D_k\ge3^k$ the enlargement at a step down to level $k$ can have width $w_k=\lceil R_p\sqrt{D_k}/64\rceil$ coarse links on each side. The total physical width per side is at most $R_p/[64(1-3^{-1/2})]+3/2$, less than $R_p/4$ for sufficiently large periods. Extra bounded rounding costs per level are summable. A uniform estimate $H(P_{XY},Q_*)\le C(1+R_p D_k)^a e^{-c w_k}$, for fixed $a,c,C>0$, would therefore make the sum of all errors exponentially small in $R_p$. The exponential absorbs the polynomial and the remaining series is bounded by a geometric series since $\sqrt{D_k}\ge3^{k/2}$.

The outstanding large-distance estimate for (4) is exponential suppression of the **one-sided displacement** of the final coarse collars. Translation-invariant sectors may contribute to (3) and cancel in (4), as suggested by the [finite-group example](shift-finite-group.md). Neither bound follows from decay of a charged propagator.

## 6. What mixed derivatives can establish

The following calculation applies within a smooth Euclidean chart with a strongly convex conditional law. For an antecedent see [Baptista, Morrison, Zahm and Marzouk, Theorem 2](https://jmlr.org/papers/volume25/21-0022/21-0022.pdf#page=5). We use a one-sided argument for vector blocks. Fix $C=c$ and let $W(x,y,z;c)$ be the negative log density of all remaining variables on a Euclidean product, with Hessian at least $\kappa I>0$. Assume differentiability and integrability sufficient to differentiate under the integral, for example smooth derivatives of polynomial growth. Put $U_c(x,y)=-\log\int e^{-W(x,y,z;c)}\,dz$.

Strong convexity survives marginalization by applying Prékopa's theorem after taking out the quadratic in the retained variables. The $X$ marginal thus satisfies the logarithmic Sobolev inequality with constant $1/\kappa$ in the convention $\mathrm{KL}(\mu\Vert\nu)\le(2\kappa)^{-1}\mathbb E_\mu |\nabla\log(d\mu/d\nu)|^2$. Apply it to $P_{X|Y,c}$ against $P_{X|c}$. The score is the negative of $\nabla_X U_c$ centered conditionally on $X$. Apply the Poincaré inequality to $Y$ given $X,c$, component by component. This yields

$$
 I(X;Y\mid C=c)\le\frac1{2\kappa^2}
                 \mathbb E[\|\nabla^2_{XY}U_c\|_{\rm HS}^2\mid c].
$$

For the unobserved $z$ variables the exact formula is

$$
 \nabla^2_{XY} U_c=\mathbb E[W_{XY}\mid x,y,c]
              -\operatorname{Cov}(W_X,W_Y\mid x,y,c).
$$

Suppose the second derivatives of $W$ have uniform exponential row bounds on a lattice of polynomial growth, so $\sup_i\sum_j e^{a\,{\rm dist}(i,j)}\|W_{ij}\|\le M$ at every configuration for some $a>0$. Use bounded block dimensions. The [localized covariance inequality](shift-block-derivatives.md#2-localization-of-cumulants) applies uniformly **after pinning** $x,y$. Here is a justification under these hypotheses. Every principal Hessian $B$ still satisfies $B\ge\kappa I$. Conjugate it by the diagonal weight $E_{ii}=\exp(\eta\,{\rm dist}(i,j_0))$ around a fixed site $j_0$. The row and column sums of $EBE^{-1}-B$ are at most $C_a M\eta$ for $0<\eta\le a/2$, using $|e^u-1|\le |u|e^{|u|}$. Choose $\eta$ so this operator norm is at most $\kappa/2$. The derivative flow $\dot J=-B(t)J$ of Langevin diffusion in the free variables then satisfies $\|EJ(t)E^{-1}\|\le e^{-\kappa t/2}$. Varying $j_0$ bounds each entry by $e^{-\kappa t/2-\eta\,{\rm dist}(i,j)}$. Integrating $\mathbb E[\nabla P_t f\cdot\nabla g]$ from time zero to infinity for the stationary semigroup of $\Delta-\nabla W\cdot\nabla$, with Cauchy–Schwarz and stationarity, bounds the covariance by

$$
 \frac2\kappa\sum_{i,j}e^{-\eta\,{\rm dist}(i,j)}
                    \|\partial_i f\|_2\|\partial_j g\|_2 .
$$

The derivatives in $z$ of the two force components are Hessian rows. The covariance bound thus convolves three exponentially decaying kernels. At a smaller exponent the convolution is bounded by a constant times an exponential in the distance of the two component sites, by the triangle inequality and summability. Summing squares costs at most a constant times $|X| e^{-c'\operatorname{dist}(X,Y)}$ for some $c'>0$.

For the other errors let $C,C'$ be conditionally independent given the coarse collar $U$, and draw $X$ given $C$. In common local coordinates write $p_c$ for the conditional density of $X$. Convexity of relative entropy in the second measure and the same logarithmic Sobolev inequality give

$$
 I(X;C\mid U)\le\mathbb E\,\mathrm{KL}(p_C\Vert p_{C'})
 \le\frac1{2\kappa}\mathbb E\|\nabla\log p_C(X)-\nabla\log p_{C'}(X)\|^2.
$$

One sufficient hypothesis is that when $c,c'$ agree on the coarse collar $U$, the difference $B=W(\cdot;c')-W(\cdot;c)$ has $|\partial_i B|\le M e^{-a\,{\rm dist}(i,U^c)}$ in the same distance units. Interpolate the two potentials by $W_t=W(\cdot;c)+tB$, preserving both Hessian hypotheses. For $G_t(x)=-\log\int e^{-W_t(x,y,z)}\,dy\,dz$,

$$
 \partial_t\nabla_X G_t
 =\mathbb E_t[B_X\mid X]-\operatorname{Cov}_t((W_t)_X,B\mid X).
$$

The pinned covariance estimate makes each component exponentially small in its distance from $U^c$, uniformly in $t$. Integrating and summing squares bounds the information by a constant times $|X|e^{-c'\operatorname{dist}(X,U^c)}$. The same calculation applies at $V$. A change of coordinates depending on the entire background can leak information about the far collar. The map back to the measured variables must be local in the retained data, or its additional error must be included.

For total variation one may use only Poincaré. For a reference law $\nu$ with constant $1/\kappa$ and smooth positive density ratio,

$$
 \|\mu-\nu\|_{\rm TV}^2
 \le 1-\left(\int\sqrt{d\mu\,d\nu}\right)^2
 =\operatorname{Var}_{\nu}\sqrt{d\mu/d\nu}
 \le(4\kappa)^{-1}\mathbb E_\mu\|\nabla\log(d\mu/d\nu)\|^2 .
$$

The first inequality is Cauchy–Schwarz on the difference and sum of square roots. Applied to the two comparisons above, it avoids an entropy penalty for rare bad backgrounds when combined with the bounded total variation estimate.

These are sufficient estimates under explicit chart hypotheses. The [small-field calculations](shift-block-chart.md) concern extended actions in a limited range of scales. They do not give a uniformly controlled decomposition of the true conditional Wilson laws through the physical scale. One must still handle bad patches, shared choices, and the residual coarse dependence. A lower bound on local commutator energy alone does not bound any of these three contributions.
