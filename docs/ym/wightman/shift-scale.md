# Locating the weak thermal scale of the Wilson integral

[Block step and stopping length](shift-volume-step.md) · [Earlier range](shift-exponential.md) · [Physical test](shift-edge.md) · [Running of the published law](shift-running.md)

These are research notes with a paper proof, subject to checking the block estimates. The scale below is defined using the original Wilson coupling, without assuming that any box passes the mass-gap test. It is also measurable by finite-volume pressures. It is a scale at which those pressures cease to diverge. There is a significant difference between a bounded pressure and the small pressure required by the test.

## 1. Statements

Fix the connected compact group with simple Lie algebra and the faithful trace normalization in [the thermal calculation](shift-thermal.md). Write $Z(L,k)$ for the Wilson integral on $L^3\times kL$, where $L,kL$ are integers. All bare coefficients in a comparison are the same $\beta$. Write
$$
     f_\infty(\beta)=\lim_{L\to\infty}L^{-4}\log Z(L,1),\qquad
     Q_\beta(L,k)=\log Z(L,k)-kL^4 f_\infty(\beta).
$$
The limit exists and $Q_\beta\ge0$ by [positivity of the transfer in each axis](shift-block-rectangles.md#4-removing-mesh-divisibility) and boundedness of the action per site. Use $d=\dim_{\mathbb R}\mathfrak g$, $\iota={\bf1}_{d=3}$, $\sigma=11 C_A/(24\pi^2)$ and the constants $C_0,D(k),\gamma_*$ in [the rectangle formula](shift-block-rectangles.md#1-statement). Take $D_\circ=m^{J_\circ}$ of [the volume-independent calculation](shift-volume-step.md#6-stopping-at-a-fixed-weak-coupling). In particular $\log D_\circ=\beta/\sigma+O(\log\beta)$.

Let $\beta,L\to\infty$. For **every** $L=o(D_\circ)$ put
$$
   u=\sigma\log(D_\circ/L),\qquad
         N=C_0\,u^{d/2}(\log u)^\iota .
$$
For $k$ in compact subintervals of $(0,\infty)$ and $\lambda_0$ the largest physical one-link transfer eigenvalue at spatial side $L$,
$$
 \boxed{\quad
     Q_\beta(L,k)=\log N-d\log D(k)+o(1),\qquad
     L\log\lambda_0-L^4 f_\infty=d\gamma_*+o(1).
 \quad}                                                               \tag{1}
$$
In particular [the level counts and opposite-slice formulas](shift-block-spectrum.md) hold in this full range with $N$ in place of $N_L$. For example, with $E_i=L\log(\lambda_0/\lambda_i)$ and $0<v<2\pi$ fixed,
$$
     \#\{i:0<E_i\le v\}\sim N\,v^{3d/2}/\Gamma(1+3d/2).
$$
The symmetric and rectangular pressure defects obey
$$
 \begin{split}
   P(L)=81\log Z(L,1)-\log Z(3L,1)
       &=80\log N-80d\log D(1)+o(1),\\
   2\log Z(3L,1/3)-\log Z(3L,2/3)
       &=\log N+d\log(D(2/3)/D(1/3)^2)+o(1).
 \end{split}                                                         \tag{2}
$$
For instance, take any $\log L/\beta\to a<1/\sigma$. Then $u\sim (1-\sigma a)\beta$. This includes every fixed fraction less than one of the leading exponent of the published inverse spacing. Formula (1) also covers $u$ tending to infinity arbitrarily slowly.

On the other hand, for any fixed $0<c<C<\infty$, all of $Q_\beta(L,k)$, $P(L)$ and $\log\sum_i e^{-k E_i}$ are bounded for
$$
              cD_\circ\le L\le C D_\circ,\qquad c\le k\le C.          \tag{3}
$$
In particular the number of levels below any fixed $E_i\le v$ in this range is bounded uniformly in the cutoff. The bounds in (3) need not be small. Sections 5–6 give a bound for still larger boxes, a characterization using only $P$, and a signed result for shears.

## 2. Finishing the weak integral

Apply the exact density formula [(1) of the volume step](shift-volume-step.md#3-representation-of-the-exact-density) through $j$ steps. Denote $n=m^j,\ b=b_j,\ K=K_j$ (kinetic coefficient one), $t=b^{-1/2+1/100}$. First use aligned periods, so the final mesh has integer periods. In this section take $b\to\infty$ and all sides between $(\log b)^2$ and some fixed power of $\log b$, also allowing the shear in section 6. The earlier minimum-side requirements hold automatically for large $b$: $b_{j-a}\le b+C_m a$ by the bounded step, and the lengths are multiplied by $m^a$. Write $w$ for the final volume and remove the common exponential $\exp(w d_{\rm vac})$.

On these tori the integral can be evaluated with the ordinary local action
$$
          H^{\rm loc}=\tfrac12\sum_q a f_q^2+
             \tfrac12\sum_q |(R X)_{2,q}|^2+C_{\rm uncut}
$$
with signed-axis averaging as in the volume step. Use $e^{-b H^{\rm loc}}$ restricted to all chords $\le\delta$ with $\delta>0$ small and fixed. Here $a$ is the constant in [the two rows of the cost](shift-face-group.md#2-a-cost-and-its-dual-tests). On this restriction $H^{\rm loc}\ge c\sum f_q^2$. Indeed each transported monomial of degree at least three is bounded by the product of two chords times $O_m(\delta)$, and the quadratic correction has coefficient sums $O_m(1/b)$. Use the two squares bound on the two chords and sum translates. The first row thus suffices.

Here are the errors in this replacement. The integral with all chords $\le t/2$ is at least $\exp(-C_m w\log b)$, by putting every link within a small constant times $b^{-1/2}$ of identity. For the exact expression, summing absolute values over coverings at a fixed pattern costs at most $\exp(w b^{-M})$ by (2) of the volume step and the exponential series, and similarly for the small log terms. The status weights sum to one. The bound $E_G^\Lambda\ge c\sum \min(f^2,t f)$ and the global $o_m(1)$ per site of $b(C+E)$ therefore give a relative bound $\exp(-c' b^{1/50})$ on the contribution with any chord $>t/2$. This uses the polylogarithmic size of $w$ only at the **last** scale. The same tail estimate follows from coercivity for the restricted local integral. In the remaining part all statuses are ordinary, the cost is quadratic in its rows, and the only log errors have size
$$
             O_m\big(w ((1+\log b)^C b t^8+b^{-M})\big)=o(1/b^2).
$$
This proves the replacement and its relative precision. For the bare step $j=0$ one may instead keep the Wilson action itself.

We spell out why the last integral calculations apply uniformly to this family of actions.

* The restriction, coercivity and derivative bounds on the local expression are the ones used in [normal integration](shift-block-shape.md#4-normal-integration), with $b$ in place of the old $\beta$ and $\eta=1$. The smooth uncut terms have uniformly bounded moments of the derivatives through order five by the construction. At a flat field the action and current vanish exactly. All flat derivatives are exactly those of the periodized tensors in a local flat gauge, since the finite range is smaller than the injectivity radius. At constant fields in a twisted chart the calculation of the quartic term applies by the same gauge identity. Alternatively, each face commutator has leading value $[A_\mu,A_\nu]/r^2$ and the zero-momentum quadratic form on faces is the identity by signed symmetry and normalization. Here $r$ denotes the residual spatial side. At central twists the local action on such fields is identical for the two shears at equal volume. This is the cancellation required in the signed correction.
* The Hessian $K$ obeys the ellipticity and parity bounds for the determinant by (4) of the volume step. In detail the perturbation kills gradients, and its symbol is $O_m(|p|^2/b)$ by the zeroth and first Taylor cancellations and the second moment bound. The ring estimates for $h_K$ and its first two derivatives in [the shape calculation](shift-block-shape.md#1-removing-the-determinant-of-the-eliminated-variables) need only a fixed number of further moments, say through order 30. This follows by using ten integrations by parts on each ring, with the rescaled derivative estimates there. The same estimates are Lipschitz with these moments for differences. Thus no fixed analytic strip of the actual $K$ is needed.
* All remaining chart and zero-mode estimates in [sections 2–5 of that calculation](shift-block-shape.md#2-constant-fields) use the indicated local agreement, the bounds through order five, powers of the side times a negative power of $b$, and the Wilson geometry of the restriction. The change to bounded time aspect $k$ and the long-rectangle upper estimate use [sections 2–3 of the rectangle calculation](shift-block-rectangles.md#2-aligned-rectangles). The latter uses a net of nearly commuting period transports and an upper Gaussian integral on the complementary high eigenspace. These arguments use only coercivity and the same flat derivative bounds. No reflection or repair on the auxiliary action is required.

Consequently for bounded aspect on such an aligned rectangle,
$$
 \begin{split}
 f_j&=n^{-4}\left(d_{\rm vac}+\log A_{b,K}\right),\\
 \log Z(nr,k)&=k(nr)^4 f_j+
                \log\left(C_0 b^{d/2}(\log b)^\iota\right)-d\log D(k)+o(1),
 \end{split}                                                         \tag{4}
$$
using $A_{b,K}$ of [the last integral](shift-block-shape.md#5-last-integral-and-shape-difference). Also
$$
  \log Z(nr,k)-k(nr)^4 f_j
       \le d k\gamma_*+O_m(\log b+\log k+k/r^2)+o(1),
            \qquad k=\lceil(\log b)^2\rceil .                         \tag{5}
$$
At $j=0$, (4)–(5) also hold when the minimum side tends to infinity arbitrarily slowly below $(\log b)^2$, by the direct versions of those arguments. There $f_0=\log a_\beta$.

## 3. Identifying the infinite-volume term

For every fixed $A>0$, uniformly at these weak stages,
$$
                 n^4|f_\infty-f_j|=O_{m,A}((\log b)^{-A}).            \tag{6}
$$
One direction follows from (4) and monotonicity on a much larger aligned residual cube of side $R=\lceil(\log b)^{A+5}\rceil$. For the other, use a collar of width $4\mathcal L_b+10$ along all cuts of that same cube. Partition the group into sets of diameter $\le b^{-4}$ with at most $b^{C_G}$ cells, by compact smooth coordinates. For the local action on the cube restricted to chords $\le t/2$, some assignment of cells to all the collar links takes at least the fraction
$$
                   \exp(-C_m R^3(1+\log b)^2)
$$
of its mass by the count of such links. Use the same assignment in each of $h^4$ cubes tiled into an $hR$ torus. Assign each oriented link to the tile containing its initial site. The product integrals then use independent links.

Every short stencil based in a given tile now differs from that on its own periodically extended field only on collar links within $b^{-4}$ of the corresponding links of that extension. This includes stencils crossing more than one cut. Thus all chords are $\le t$; the exact expression on the large volume has just the empty status and its empty covering. The local action in log units differs by at most $C_m b^{-3}$ per site by the absolute derivative bounds, and the two remaining log errors per site are bounded by the estimate of section 2. The exact vacuum densities on both volumes agree. We have proved
$$
  \frac{\log Z(hnR,1)}{(hR)^4}
      \ge n^4 f_j
        -O_m\left(\frac{(1+\log b)^2}{R}
                +\frac{\log b}{R^4}+b^{-2}\right)
$$
using (4) at $R$. Take $h\to\infty$ first. The same proof for $j=0$ uses just the Wilson action on the tiled fields. This proves (6). In particular $f_j$ in (4)–(5) may be replaced by $f_\infty$, taking $A$ sufficiently large. Positivity on the **original** lattice was used for the opposite inequality. No monotonicity of the auxiliary laws is needed.


## 4. All spatial sizes below the stopping length

Let $L=o(D_\circ)$. Put $h=(\log u)^3$ for large $u$. If $L\ge 2h$, choose $j$ so that
$$
                          2h\le L/m^j<2m h .
$$
This has $j\le J_\circ$, and [(7) of the volume step](shift-volume-step.md#6-stopping-at-a-fixed-weak-coupling) gives $b_j=u+O_m(1+\log u)$. In particular $b_j/u\to1$. With this choice the rounded lengths are in the range of (4)–(5). If $L<2h$ use $j=0$ and the direct versions, since then $\beta/u\to1$ and $L$ grows at most polylogarithmically in $\beta$.

Round the spatial and time lengths up and down in units $m^j$, independently for (4) and preserving the integer ratio for (5). Bracket the per-site logarithm on the original lattice. After subtracting $f_\infty$, multiplication by the original volume changes the right side of (4) by $O(\log b/h)+o(1)=o(1)$ from relative volume and continuity of $D$. For (5) the extra error is $o(k)$. This proves the first formula of (1). For the second, $\lambda_0^{kL}\le Z(L,k)$ and (5) give the upper bound. The lower bound follows from $Z(L,k+1)\le\lambda_0^L Z(L,k)$ at any fixed integer $k$ followed by $k\to\infty$ in (1). Indeed $D(k)/D(k+1)\to e^{\gamma_*}$. The normalized traces therefore converge as in [(3) of the level calculation](shift-block-spectrum.md#1-levels-on-the-scale-of-the-box). Their inversion uses just positivity and polynomial approximation, as in [the Lean proof](../../../ym/lean/ym_mass_gap/shift/levels.lean). A bounded change in the logarithmic length makes a relative $o(1)$ change in $N$, so (2) follows as well.

## 5. Heights and a characterization of the length

For (3), take $j=J_\circ-a$ with a fixed sufficiently large integer $a$. Then $b_j$ stays between two positive constants depending on $a$, by (5) of the volume step. The upper one grows at most linearly in $a$. The residual sides in (3) are of order $m^a$, so can be rounded down or up with the size conditions satisfied. On each rounded box the exact integral after removing the vacuum is between $\exp(-C_a w)$ and $\exp(C_a w)$, even for arbitrarily large $w$. For the lower bound restrict all links to a fixed ball around identity making all statuses ordinary. For the upper use the absolute sum of the coverings, the global bounds on the short terms and the nonnegative discounted cost. Take the infinite-side limit in the lower bound, using the same $j$ for all multiples, and the per-site upper bound at the rounded smaller side. This yields (3) and more generally
$$
      0\le \log Z -(\mathrm{volume}) f_\infty
                    \le C_c\,(\mathrm{volume})/D_\circ^4               \tag{7}
$$
on arbitrary ordinary rectangles with every side at least $cD_\circ$. The top-normalized log trace is at most this excess, since $\log\lambda_0\ge L^3 f_\infty$ by sending the time side to infinity. Thus the count up to $v$ is at most $\exp(kv+Q_\beta(L,k))$. This proves all assertions of (3).

For a characterization using **only bare integrals**, there is a fixed finite $H$ such that the first integer $L\ge 4$ with $P(L)\le H$ is comparable with $D_\circ$ as $\beta\to\infty$. One may restrict to even $L$ in this assertion. The upper bound follows from (7) at the next even length above $D_\circ$, choosing $H$ large enough. A failure of the lower bound would give a subsequence with $L=o(D_\circ)$ and bounded $P(L)$. This contradicts (2) if $L\to\infty$. At each fixed $L$ the same divergence follows from the flat-sector powers in [the direct integral](shift-thermal.md#2-assembly-from-the-gauge-charts), or the [fixed-side pressure proof](../../../ym/lean/ym_mass_gap/torus/weak.lean) at even length. Equivalently, two different valid choices in the block calculation cannot produce lengths with unbounded ratio. At sides near the shorter one, (7) for it and (2) for the other would contradict each other. No monotonicity in $\beta$ is used.

For **any fixed finite** pressure target, in particular the much smaller $0.00151$, passing at $L=2t$ thus requires $L\ge c_H D_\circ$ for a fixed $c_H>0$ depending on the target. For the inverse first crossing $B(t)$ in [the calibration note](thermal-calibration.md#2-a-ladder-on-the-actual-mesh-sequence) we obtain
$$
                        B(t)\le\sigma\log(2t)+O(\log\log t).          \tag{8}
$$
Indeed evaluate (2) at $\beta=\sigma\log(2t)+C\log\log(2t)$ with $C$ large in view of the error in $\log D_\circ$. The value there diverges. The comparison with a large $H$ does **not** give an upper bound on the first length passing at $0.00151$.

## 6. Shear and remaining range

For $L=o(D_\circ)$ take aligned periods $L=m^jr$, $s=m^j s'$ with $(\log b_j)^2\le r\le C(\log b_j)^B$ for fixed $B\ge2$ and $b_j\to\infty$. Require $s/L\to\theta\ne0$, $|s|\le L/2$. Then the [signed shear formula](shift-exponential.md#1-statement) holds with $u$ in place of its $b$:
$$
 \log\frac{Z_{L,0}}{Z_{L,s}}=d\,\Xi_{L,s}-
       \begin{cases}
           (\mathcal I(\theta)+o(1))/\log u,&d=3,\\
           (C_A m_2\,\mathcal J(\theta)+o(1))/(8\sqrt u),&d>3 .
       \end{cases}                                                    \tag{9}
$$
To check the precision, use (11)–(12) of [the shape calculation](shift-block-shape.md#5-last-integral-and-shape-difference) after section 2 above. Its free determinant at the last mesh must still be compared with the **original lattice**. The linear Schur identity (3) of that calculation applies at each mesh with the new prediction since only an endpoint gradient changed. There is also a shorter comparison here. By (4) of the volume step, $K_j-K_j^0$ is $O_m(1/b_j)$ in sufficiently many moments. The shape error from replacing $K_j$ by $K_j^0$ is $O_m(1/(b_j r^2))$ by the ring estimate. In the exact **reference** iteration the massive conditional determinants have uniform exponential rows in their log symbols, as in the linear calculation, since the reference class has a fixed strip. Hence the telescoped error is $O_m(\sum_{a\ge0}e^{-c_m r m^a})$. This is $o(b_j^{-1/2})$, and $b_j/u\to1$ by (7) of the volume step. There is no tile restriction on $r$ in (9).

These results leave the following issue on [the published sequence](shift-running.md#2-inputs-from-the-constructed-history). Its leading bare asymptotic implies only $\log D_\circ(\beta_{N,p})/\log D_N\to1$. This alone permits ratios $D_\circ/D_N$ tending either to zero or to infinity. Also, a bound of order one in (3), or the volume bound (7), cannot replace the strictly small threshold or the exponential estimate in [the continuum implication](shift-edge.md). Even if the two lengths are comparable, an additional argument is needed to control the long-distance dynamics.

