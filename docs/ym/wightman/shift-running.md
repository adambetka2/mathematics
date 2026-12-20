# Running of a noncommuting response of the blocked Wilson law

[Shifted boundary problem](shift-edge.md) · [GTG coordinate](../rigidity/gtg-convexity-bridge.md) · [Logarithm on a box with walls](shift-walls.md)

Here is a UV result using the *interior* of the published construction. It is stronger than reading off a parameter of a represented action. We measure the coefficient of a non-Abelian deformation by **ratios of ordinary probability densities**. Both the measurement and its normalization can be specified without access to the RG representation, its path choices, the temperature or the shooting parameter. On the constructed histories it recovers the effective inverse coupling to **additive** $o(1)$, uniformly in the period and in the number of finer levels.

There are two versions. One is a fourth derivative at identity. The other uses nine finite measurements, with noise at the natural plaquette size, evaluated on the *same* field. A change of scale of that noise is essential to the argument. Either version sees the full universal slope between consecutive sufficiently fine levels. This answers a running question on the UV part of the [GTG route](../rigidity/gtg-convexity-bridge.md#2-bridge-b--exact-multi-scale-gtg-commutator-doubling-bridge-into-finalatmass). The response is distinct from the expectation of the square of a commutator of two sampled loops. We prove bounds for the latter separately below.

The input includes the constructed history, **including** its proved transfer and one-loop drift estimates. This is a deduction about observable responses from those estimates, not an independent proof of the beta function. It neither continues the trajectory past its last weak scale nor establishes a spectral gap there.

## 1. Measures and readings

Use an admitted cutoff $N$, period index $p$, and $0\le m\le N$. Put $B=\log D_m$ for $m>0$, $n=R_pD_m$, and $v=n^4$. Start with the fine Wilson field and apply the actual normalized blocking kernels down to level $m$. Let $\rho$ be the resulting density against normalized product Haar and $\ell=-v^{-1}\log\rho$. These are functions on the original compact group, with no choice of gauge fixing. The positive continuous version is unique. For instance, a ratio $\rho(U)/\rho(V)$ is the limit of ratios of probabilities of equal-radius product balls about the two configurations. Write $\beta_m$ for the scalar of this representation of the density at $(N,p,m)$.

Use on the Lie algebra the invariant norm $|X|^2=-\operatorname{Re}\mathrm{Tr}(X^2)/d$ in the given faithful unitary representation of dimension $d$. Take a fixed quadruple of Lie elements $X=(X_1,\ldots,X_4)$ with
$$
      c_X=\frac12\sum_{i<j}|[X_i,X_j]|^2>0,\qquad
      Q_X(z)_{x,i}=\exp(z X_i).
$$
Two noncommuting entries suffice. The deformations give zero curvature for an Abelian group. Our derivative reading is
$$
               K^0_m = \frac{[z^4]\ell(Q_X(z))}{c_X}.
\tag{1}
$$
Here $[z^4]$ means the fourth derivative divided by $24$. Our finite reading takes as input any field $W$ of link perturbations. Write $h=B^{-1/4}$, and for $j=1,2,3$ set
$$
 d_j(W)=\frac{B}{c_X j^2}
 \left(\frac{\ell(W^j Q_X(\sqrt{j}h))+\ell(W^j Q_X(-\sqrt{j}h))}{2}
                       -\ell(W^j)\right), \qquad
 K_m(W)=3d_1(W)-3d_2(W)+d_3(W).
\tag{2}
$$
Products and powers of link arrays are componentwise. All density normalizations cancel, including the intensive vacuum term of the effective action.

**Theorem.** For the construction described in section 2, uniformly for $N\ge m$ and all $p$, as $m\to\infty$,

$$
 \begin{split}
 |K^0_m-\beta_m| &\le C B^{9/10}\exp(-c\,n/(\log B)^2),\\
 |K_m(W)-\beta_m| &\le C B^{-1/10}
       + C B^2\,v^{-1}\#\{e:\operatorname{chord}(W_e)>B^{-1/2}(\log B)^{13}\}.
 \end{split}
\tag{3}
$$

The first line holds for $m=N$ with error zero. The second line gives, for every fixed $1\le r<\infty$,
$$
                  \|K_m(W)-\beta_m\|_r=O_r(B^{-1/10})             \tag{4}
$$
for each of the following choices.

* $W_e$ is any fixed incident plaquette at the starting site of $e$ of the actual level $m$ field. The readings need a common frame for $X$ and the link perturbations. One can first randomly gauge-transform the sample, or average (2) over those transformations.
* $W$ is the actual link noise of the last blocking operation, when $m<N$. The estimate is then conditional on all finer data and the prediction tags. It also works with a fresh product noise of density proportional to $\exp(-B\,\mathrm{price})$ per link or with $W=1$.
* Any coupling of perturbations with a superpolynomially small expected fraction above the threshold in (3) works. There is no independence requirement. In particular (4) also holds when perturbations are taken from a fixed finite collection per link by a choice depending on the entire sample.

Let $L_m=D_{m+1}/D_m$ and $\sigma=11 C_A/(24\pi^2)$ in the same normalization. For $K$ equal to (1), the mean of (2) in (4), or the random reading in (4),
$$
      \frac{K_{m+1}-K_m}{\log L_m}=\sigma+o(1),
      \qquad K_m/\log D_m=\sigma+o(1).                         \tag{5}
$$
The first assertion is uniform for $N>m$, and the errors are in $L^r$ for random readings. In particular for every $\epsilon\in(0,\sigma)$ there is a fixed $m_0$ so that for all $N\ge b>a\ge m_0$, the deterministic readings satisfy
$$
 (\sigma-\epsilon)\log(D_b/D_a)\le K_b-K_a
                \le(\sigma+\epsilon)\log(D_b/D_a).
\tag{6}
$$
The summed absolute-error loss in (6) is controlled even for a run starting at arbitrarily large $N$. The ratio of any two adjacent inverse spacings here is the published $L_m$, which need not be two.


## 2. Inputs from the constructed history

We specify the dependency more narrowly than the continuum interface `Realizes`. The references in this section are to the pinned source. The upstream construction itself is not replayed here.

* The [published lattice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/PublishedLattice.lean#L14) uses the [chosen construction](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Integration/WilsonGraphPaperCorrelations.lean#L75) $E$. Use $E.\mathrm{paths}.\mathrm{family}.\mathrm{path}$ and [`Makes.wilson`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Source/Construction.lean#L44). The additional calendar conditions needed below are supplied by $E$'s [receipts](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/SignedWilsonExpansion/Public/World.lean#L43). In the [election notation](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/SignedWilsonExpansion/Warehouse/Election.lean#L48) $p'=E.\mathrm{receipts}$, the two projections are `p'.paid.support` and `p'.way.paid.stoves`, also used together in [Market](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/SignedWilsonExpansion/Vault/Market.lean#L31). These give support exponent $100$ and [`Therm.Poetry`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Request.lean#L14). Thus the theorem also applies to any selected history with those bounds. A fixed positive lower bound on the support exponent suffices.
* [`History.Selected`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L197) gives equality of the pushed densities, $\widehat\beta_m=\bar\beta+\sigma B$, $\widehat\beta_m/2\le\beta_m\le2\widehat\beta_m$, $\beta_m=\widehat\beta_m+o(B)$ and
$$
 |\beta_{m+1}-\beta_m-\sigma\log L_m|
              \le \operatorname{drift}_{m+1}
              \le (\log L_m)/J_{m+1}^2
$$
by [`Calendar.Fits`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L80), with $J_m\to\infty$. The gentle schedule implies $\beta_{m+1}=O(B)$ when $m<N$. The group slope is defined in [`Gauge.Colors`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Gauge/Colors.lean#L184).
* At $m<N$, the [exact transition](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Block.lean#L48) is a positive mixture of products of translates of the single-link probability density proportional to $\exp(-\kappa\beta_{m+1}\mathrm{price})$, with $\kappa>0$ fixed. Here $\mathrm{price}(g)=1-\operatorname{Re}\mathrm{Tr}(g)/d=\operatorname{chord}(g)^2/2$. This gives positivity and smoothness for each finite volume by differentiation on the compact group. If two link arrays differ on $q$ links then
$$
                    |\ell(U)-\ell(V)|\le C B q/v.              \tag{7}
$$
Indeed their likelihoods for every fixed prediction are within the same multiplicative factor $\exp(2\kappa\beta_{m+1}q)$ in both directions. The original Wilson density satisfies (7) as each link is in six squares.
* The [actual chord probability estimate](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Rite.lean) `Therm.rare` bounds the probability for a given coarse plaquette to have chord above $\widehat\beta_m^{-1/2}(\log\widehat\beta_m)^{12}$ by $\exp[-(\log\widehat\beta_m)^2]$, eventually uniformly. This uses the calendar conditions just specified. We need it only for the first example of (4). The noise example follows from the product formula and the lower bound $c B^{-\dim G/2}$ on the single-link normalizer by a ball at identity.

We give the action details that matter for both calculations. For arrays with all chords of plaquettes below
$\tau=\widehat\beta_m^{-1/2}\exp((\log\log\widehat\beta_m)^2)$, all masks are one and the forced gas is exactly one by [`Activities.gas_one`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Activities.lean#L135). Up to a field-independent summand the negative log density per site equals
$$
        \ell= v^{-1}\left(\operatorname{av}_s A(sU)+\sum_a E_a(U)\right).
\tag{8}
$$
Here $s$ ranges over the signed axis permutations, including their changes of anchors. The [path action](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/PathActions.lean#L137) $A$ consists of

1. $\beta_m/2$ times the sum over faces of $c_0\operatorname{chord}^2$ plus the sum of squared norms of transported linear combinations of curvatures,
2. a sum of bilinear curvature atoms with arbitrary transport paths,
3. $\beta_m$ times sums of trilinear and quadrilinear curvature atoms.

The curvature coordinate has derivative the identity in the [normalized color frame](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Gauge/Colors.lean#L64). Write $R_{\alpha\alpha'}$ for the sum of the coefficients in row $\alpha$ reading orientation $\alpha'$. With no spatial frequency, the two identities we use are
$$
           c_0 I+R^\top R=I,\qquad
           \sum_{a:\,\mathrm{types}=(\alpha,\alpha')} b_{a;ij}=0
             \quad\text{for all }\alpha,\alpha',i,j.          \tag{9}
$$
The second refers to the bilinear atoms. These are `metric_zero` and the zeroth order part of `loop_jets`. In particular $0<c_0\le1$. For every fixed $k$, the sums of absolute coefficients times $(1+\mathrm{path\ length})^k$ in each row or each collection of atoms at a site are $B^{o(1)}$. Indeed the [budgets](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/PathActions.lean#L160) include exponential weights of width $\omega$, and the calendar gives $\omega^{-1}$ and the rows, cubic and quartic budgets $O(\log\widehat\beta_m)$. The loop cap is at most $2\exp((\log\log\widehat\beta_m)^2)$.

The remaining [regular activities](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Activities.lean#L70) have $\sum_a\sup|E_a|\le v\delta$ on healthy fields with $\delta=\widehat\beta_m^{-11/10}$. Their derivatives and the additional exponential weights on supports will only be needed for (1).


## 3. Cancellation for an arbitrary small rough field

First suppose every link is below the threshold in (3). Write $W_e=\exp(h^2 a_e)$, so $\|a\|_\infty\le C(\log B)^{13}$. Consider the two curves
$$
          U(z)_{x,i}=\exp(z^2 a_{x,i})\exp(z X_i), \qquad
          U_0(z)_{x,i}=\exp(z^2 a_{x,i}).
$$
They give exactly the arrays in (2) at $z=\pm\sqrt j h$. Write
$$
          f_{ij}(x)=a_{x,i}+a_{x+i,j}-a_{x+j,i}-a_{x,j},
                   \qquad b_{ij}=[X_i,X_j].
$$
The second order coefficient of the face matrix minus identity on the first curve is $f_{ij}(x)+b_{ij}$. On the second curve it is $f_{ij}(x)$. Indeed the first order terms cancel, multiplication of the four exponentials in $X$ gives the bracket, and all $a$'s enter at second order. Each field on $|z|\le\sqrt3 h$ has plaquette chords $O(B^{-1/2}(1+\log^{13} B))<\tau$ eventually. Use (8) throughout. At order two the choice of transport path in a curvature slot has no effect except for the position of its endpoint.

Since $\sum_x f_{ij}(x)=0$ on a torus, all mixed terms at order four between $f$ and $b$ vanish after the spatial sum. The same cancellation holds for every pair of slots at fixed offsets, including those with winding paths. Thus the difference in the two path actions, divided by $v$, starts with
$$
    \frac{z^4\beta_m}{2}\big(c_0 |b|^2+|Rb|^2\big)
                 + z^4 \sum_{a;ij} b_{a;ij}
                   (b_{\alpha_a})_i (b_{\alpha'_a})_j
       = z^4\beta_m c_X .                                    \tag{10}
$$
This is (9). The cubic and quartic terms cannot contribute at this order. A signed change of axes just gives the same calculation with a permuted and signed constant part and a zero-average curl. For example reversing a link reverses the order of its two factors but has the same second order rule. This proves (10) after taking the signed average.

The tenth derivative of the path part per site on the above interval is $O(B^{1+o(1)})$. To see this, differentiating a path product $k$ times costs at most $C_k(1+\|a\|_\infty)^k(1+\mathrm{length})^k$ by unitarity, also for an adjoint transport. Curvature projection is linear on the antisymmetric part, squared chords are smooth, and the coefficient sums following (9) justify all differentiations with that majorant, including the square of a row. The even part of the difference of the path actions per site is consequently
$$
           \beta_m c_X z^4 + d z^6 + e z^8
                            + O(B^{1+o(1)} |z|^{10}).         \tag{11}
$$
The same $a$ appears at all arguments, so $d,e$ are common coefficients. We do not Taylor expand the regular activities at finite amplitude. They cost at most $2\delta$ in the difference. Dividing by $c_X z^4$ gives
$$
      d_j(W)=\beta_m+d' j+e' j^2+
                O(B^{-1/2+o(1)}+B\delta).
$$
The three weights in (2) cancel both unknown coefficients. This proves the claimed error for every good array. Replace each exceptional $W_e$ by $1$ to treat arbitrary arrays, and use (7) for each density in (2). In an $L^r$ estimate the fraction of bad links is bounded by four, so its $r$-th moment is at most $4^{r-1}$ times its mean. This proves the second line of (3) and (4). In particular one need not assume the whole sample contains no exceptional plaquette, which would be problematic at these volumes.

## 4. The derivative, including winding supports

The path contribution in (1) is exactly $\beta_m$ by (10). Each regular activity $E$ has a support $P$ with anchor $o$. By [`RegularFamily`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Activities.lean#L70) it is gauge invariant and its Hessian at the identity vanishes on pairs of affine directions in the lift about $o$, provided $10\,\mathrm{dist}(x,o)< n$ for every $x\in P$. The first derivative at identity is zero by simultaneous conjugation invariance and simplicity of the Lie algebra.

On such a support perform the vertex gauge transformation $g_x=\exp(z A_x)$ with $A_x=\sum_i\operatorname{lift}(x-o)_i X_i$. All edges with both endpoints in $P$ satisfy $A_{x+i}=A_x+X_i$. Their new logarithms start with $z^2[A_x,X_i]/2$. Thus the linear part of the new link field is zero and the quadratic part is an affine direction. The fourth order coefficient of the activity vanishes by the two derivative facts above. This argument uses only the edges with both endpoints in $P$ by the locality convention. It also works if one changes the sign convention for the gauge transformation by replacing $g$ by its inverse.

For the other supports use the actual exponential weight. By the [connected cover definition](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Lattice/Support.lean#L53), a union of $k$ max-distance balls of radius $M=\lceil(\log\widehat\beta_m)^2\rceil$ with connected union has diameter at most $(2M+1)k$. Thus $k\ge n/(10(2M+1))$ on every such support. On the curve $Q_X$ the fourth derivative of a given activity costs at most $C_X \tau^{-4}$ times its [undiscounted bound](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Masks.lean#L155) by four left increments in the same direction. The weighted sum of those bounds is at most $v\delta$ by [`EBound`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Activities.lean#L98). The same majorant at fixed $m$ justifies differentiation on a neighborhood. After division by $v$ and by $24 c_X$, this gives
$$
          C_X \tau^{-4}\delta\exp(-c\, n/(\log B)^2),
$$
proving the first line of (3). At the bare cutoff the Wilson product directly gives $\beta_N$ with zero error.

Combining either estimate with `History.Transfer` proves (5) since $\log L_m\ge\log 3$ and $J_{m+1}\to\infty$. Summing the consecutive inequalities telescopes the logarithms exactly and proves (6).


## 5. Direct commutators in the sample

Here is a separate estimate for actual measured plaquette matrices. Take two distinct elementary squares at a common basepoint, each with a private link, and set
$$
     H=\operatorname{chord}(P Q P^{-1}Q^{-1}).
$$
Use $b=1+\log D_m$ at all levels including $m=0$. Let $d_G=\dim G$ and let $r$ be the least dimension of a noncentral conjugacy class. Then $2\le r<d_G$. In fact $I-\mathrm{Ad}_P$ has even rank by connectedness and orthogonality, and each element lies in a maximal torus. For $0<u\le1$,
$$
     \Pr\{b H\le u\mid\text{all but the two private links}\}
                                \le C u^r .                    \tag{12}
$$
This remains true after conditioning on finer fields and tags when $m<N$. Constants throughout may depend on the constructed schedule and the fixed group. We require the two squares to have the indicated distinct links, as holds on the periods in question.

**Proof.** By the [conditional averaging inequality](shift-color.md#2-a-local-estimate-uniform-in-all-exterior-data), the probability is at most a constant times the supremum of the probability under two independent Lie ball perturbations of radius $t=c/\sqrt b$ of fixed matrices $P,Q$. Indeed each matrix can be used as the variable for its private link, with Haar preserved and isometric left or right changes of frame. The conditional log Hessian bound follows from bounded incidence at level $N$, and from the product noise and the gentle schedule at the other levels. Mixtures preserve the probability inequality.

For the perturbed $P$ put $a=\operatorname{dist}(P,Z(G))$ in a fixed bi-invariant metric. Then $\Pr\{a\le t s\}\le C s^{d_G}$ for $0<s\le1$, because the perturbation has bounded density after rescaling and the center is finite. For fixed $P$ the $r$-th largest singular value of $X\mapsto [X,P]$ is at least $c_1 a$. Away from the center this is compactness. Near it write $P=z\exp Y$, with $z$ central. The linear map on the Lie algebra is, up to isometries, $I-\exp(\operatorname{ad}Y)$. Its $r$-th singular value divided by $|Y|$ stays bounded below by compactness of the unit sphere, since $\operatorname{rank}(\operatorname{ad}Y)\ge r$ for nonzero $Y$ by testing $\exp(\epsilon Y)$.

Condition on $P$ and perturb $Q$ by $Q_0\exp(tX)$. The function
$$
                  X\longmapsto Q_0\exp(tX)P\exp(-tX)Q_0^{-1}
$$
has $r$ singular values at least $c_1 t a$ at $0$. Its second derivative on the unit ball has norm at most $C t^2 a$, by first subtracting a nearest central matrix from $P$. Restrict to the $r$ right singular directions and project onto the corresponding left ones. Integrating the difference from the fixed derivative at zero along a line segment gives a lower Lipschitz bound $c_1 t a/2$ on every parallel slice for $c$ small. The preimage of a ball of radius $u/b$ about $P$ has measure at most $C \min(1,(ut/a)^r)$ after slicing. Its defining distance is $H$ up to the fixed normalization. Integrate in $P$ using $r<d_G$ and the preceding small-ball estimate. This proves (12).

Consequently for each fixed $q>0$ the actual plaquettes satisfy
$$
    c_q b^{-q}\le\mathbb E H^q
       \le C_q b^{-q}(1+\log b)^{24q}.                        \tag{13}
$$
For the upper bound use $PQ-QP=(P-I)(Q-I)-(Q-I)(P-I)$ and the two chord tails of section 2. At the bare cutoff the [periodic moment estimate](shift-walls.md#3-periodic-fields-at-the-given-couplings) removes the logarithmic loss. The finitely many early levels are covered by compactness and (12).

There is also a volume estimate. Place $M$ copies on disjoint sets of links. For some fixed $u_0,c>0$ the probability that fewer than half satisfy $bH>u_0$ is at most $e^{-cM}$. Iterate (12) on any prescribed failing subset of size $\lceil M/2\rceil$ and use the union bound with $C u_0^r<1/8$. No translation or independence assumption is needed beyond the conditional estimates.

In particular $\log\mathbb E H^2/\log b\to -2$ uniformly, and a positive fraction of the volume has noncommuting readings at the predicted scale. These facts alone do not control the **difference** of $(\mathbb E H^2)^{-1/2}$ at two levels. That finer, additive conclusion was proved above for (1) and (2) only.


## 6. Checks and limits of the result

[The Lean file](../../../ym/lean/ym_mass_gap/shift/running.lean) checks `Running.square`, `Running.cancels`, `Running.cross` for arbitrary translation invariant bilinear forms and `Running.extrapolate` for the three readings. Run `./verify.sh ym-shift`. The bounds on the represented law and probability estimates in this note are on paper.

The [finite experiment](../../../ym/experiments/shifted_running.py) checks (2) on $SU(2)$ through $SU(6)$ for the Wilson density and a separately manufactured action with transported rows and two-, three- and four-slot terms. It tests gauge invariance before the extrapolation. At the last size parameter $B=16^7$ the [recorded absolute errors](../../../ym/data/shifted-running.txt) of (2) are below $0.0007$, while the single $d_1$ errors exceed $6\,000$. This tests the cancellation. No numerical evaluation of a nontrivial published blocked density is claimed.

The limit in (5) concerns a local term in a weakly coupled effective action. The estimate [needed for the gap](shift-edge.md) compares partition functions on two different gluings of a physical torus, including the sum over all remaining soft fields. No bound on that sum follows here.

