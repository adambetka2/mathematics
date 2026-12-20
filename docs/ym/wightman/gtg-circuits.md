# A reflected walk on the Wilson stress predictions

[Physical endpoint](../status.md) · [Gauge tensor geometry](../rigidity/gauge-tensor-geometry.md) · [Radial estimate](stress-radial.md) · [Checks](../../../ym/experiments/gtg_circuits.py)

**Paper results.** One can test for a fixed positive stress threshold using only two-point readings whose time separations lie in $[k^{-1/2},2k^{-1/2}]$. The test has explicit real coefficients and an equivalent version using the norm of a single linear combination of pin predictions. Its effective time grows as $k^{1/4}$. The proven Wilson estimate below saves eight powers of this time but leaves an exponential factor. Neither the needed signed bound nor a Yang–Mills gap is proved.

Two circuit ideas are useful here. [Vandenberghe, Boyd and El Gamal](https://stanford.edu/~boyd/papers/pdf/rc_final.pdf) separate the slowest decay of an RC interconnect from shorter transient measurements. [Odabasioglu, Celik and Pileggi](https://www2.ee.washington.edu/research/ssrl/workspace/mor/public/biblio/prima.pdf) use a Krylov projection that preserves passivity. We apply the projection idea to a positive stress measure. [Szegedy's product of reflections](https://arxiv.org/abs/quant-ph/0401053) and [Apers and Miclo's Chebyshev representation](https://arxiv.org/abs/2402.07809) give an explicit polynomial for this problem. Section 3 computes its stability under the change needed for a positive threshold.

## 1. A test in a shrinking interval

Fix the realizing run, the refined periods and the stress lift in [the stress theorem](../../../ym/lean/wightman/shift_stress.lean). Write $D(t)$ for the unselected energy-density pair with the unit spatial difference, so $D(n+2)=D_n$. Use the positive spectral representation from [the boost argument](stress-boost-bound.md) and let
$$
 D(t)=\int_{[0,\infty)}e^{-tE}\,d\sigma(E),\qquad
 g=\inf\operatorname{supp}\sigma .
$$
Here the spatial factor $2(1-\cos p_1)$ is included in $\sigma$. One may first average the finite measures damped at any positive time. Their integrals against polynomials in $e^{-E}$ are measurable by separated-point convergence and determine these measures, giving consistent undamped measures by restriction to compact energy intervals. The reading is nonzero and finite for all $t>0$. As $t\downarrow0$, $D(t)=O(t^{-8})$ follows by bounding the squared norm of the spatial difference by four times the undifferenced norm, using [the pinned short-distance law](stress-invariant.md#6-the-high-energy-normalization-and-the-two-coefficients).

For a trial threshold $a>0$, degree $k$, spacing $h>0$ and base separation $t>0$, set
$$
 p_k(x)=T_k(2e^{ah}x-1)=\sum_{i=0}^k c_i x^i,\qquad
 W_k(t,h;a)=\frac{\sum_{i=0}^k c_iD(t+ih)}{D(t)} .
$$
$T_k$ is the Chebyshev polynomial of the first kind. For $E\ge a$ its value at $2e^{h(a-E)}-1$ is in $[-1,1]$. For $E<a$ that value is
$$
 \cosh\!\left(2k\,\operatorname{arcosh} e^{h(a-E)/2}\right).
$$
Hence $g\ge a$ implies $|W_k|\le1$ at every degree. More precisely, for $t=k^{-1/2}$ and $h=t/k$,
$$
 \boxed{\quad\lim_{k\to\infty}
 \frac{\log(1+\max(0,W_k))}{k^{1/4}}=2\sqrt{(a-g)_+}.\quad} \tag{1}
$$
Indeed $k\sqrt h=k^{1/4}$, and the maximum exponent on the support divided by $k\sqrt h$ tends to the right side. If $g<a$, every $[g,g+\delta]$ with $0<\delta<a-g$ has positive finite mass. Restrict the positive part of the integral to it and subtract at most one after normalization. The logarithm of the normalization costs only $O(\log k)$. Let $\delta\downarrow0$. This proof also works at fixed $t>0$ with $h=L/k$ and denominator $\sqrt{kL}$ in (1).

**Actual finite test.** On each box use the ordinary Wilson expectation $B(s;j,N)$ of the [reflected quartet](../../../ym/lean/wightman/shift_read.lean) with height tending to $s/2$. For real $s>0$ use the same token, reflected token and spatial shifts as there, for instance with height $\lfloor sD_N/2\rfloor+1$ links and its exact reflection. The [track lemma](../../../ym/lean/wightman/shift_track.lean) allows these integer lifts. For fixed $k$ all stencils fit eventually and the finitely many readings converge by the separated-point hypothesis. The following test is equivalent to $g\ge a$ under these assumptions.
$$
 \exists^\infty k\quad\exists^\infty j\quad\exists^\infty N,\qquad
 \sum_{i=0}^k c_i B(t+ih;j,N)\le 2 B(t;j,N),\qquad B(t;j,N)>0 . \tag{2}
$$
The three quantifiers are nested. The slack between one and two handles the equality case at the threshold. In particular (2) gives $D_{n+1}\le e^{-a}D_n$ for every $n$ and therefore a selected sharp edge $m\ge a/2$ by the existing [stress implication](../status.md#proof-dependencies). This is a threshold for the unselected channel. Failure of (2) need not imply gaplessness of the selected phase.

For a **squared-norm version** let $F_i$ be the conditional prediction from both antipodal pins of the same spatial difference at height tending to $t/2+ih$. Reflection, conditional independence and common translation give
$$
 \lim_{\mathcal F}\left\|\sum_i c_i F_i\right\|_2^2
   =\sum_{i,l} c_i c_l D(t+(i+l)h)
   =D(t)\frac{1+W_{2k}(t,h;a)}2 .
$$
Here $\mathcal F$ takes the mesh limit before the period limit, with $k$ fixed. The last equality uses $2T_k^2=1+T_{2k}$. In (2) one can instead require this finite squared norm to be at most $2\|F_0\|^2$ with $\|F_0\|>0$. Use $h=t/(2k)$ to keep all separations in $[t,2t]$. The proof of (1) with degree $2k$ and this $t$ still gives divergence whenever $g<a$. No convergence of conditional probability kernels is required.

## 2. How much time this test measures

There is a quantitative comparison with the actual long-distance stress reading. Put
$$
 G=2k\,\operatorname{arcosh} e^{ah/2},\qquad
 \tau=\frac{kh}{\sqrt{1-e^{-ah}}}.
$$
Then
$$
 \boxed{\quad
 \frac{e^G}{2}\frac{D(t+G/a)}{D(t)}-\frac32
 \le W_k
 \le 1+e^G\frac{D(t+\tau)}{D(t)}
 \le 1+e^G\left(\frac{t+1}{t+\tau+1}\right)^8 .\quad}        \tag{3}
$$
On $[0,a]$ the exponent in §1 is concave in $E$. Its tangent at zero is $G-\tau E$ and its chord is $G-(G/a)E$. Bound the hyperbolic cosine between half the exponential and the exponential. On $E>a$ the lower comparison exponential divided by two is at most $1/2$, while the polynomial is at least $-1$. This proves both integral comparisons. The last step is the [radial boost estimate](stress-radial.md) at positive real times. The inequality transfers at fixed $k$ to the finite quartet readings with any strictly positive additive slack on the ordered filter.

For (1), $G\sim2\sqrt a\,k^{1/4}$ and $\tau\sim k^{1/4}/\sqrt a$. The upper bound supplies algebraic suppression. The conserved massless improvement tensor in the radial note has $D(t)\asymp t^{-8}$ at large $t$. At fixed $t>0$ and $h=L/k$, the two bounds capture the same power $e^G\tau^{-8}$ for that control. It does not have the full Wilson dynamics or translation charge.

There is also a conditioning problem. All roots of $p_k$ are positive, so its coefficients alternate and
$$
 \sum_i |c_i|=T_k(2e^{ah}+1)
     \sim \tfrac12(3+\sqrt8)^k
 \qquad(h=k^{-3/2}).
$$
This is the exact worst-case amplification of independent absolute errors bounded by one in the input readings, with the denominator held fixed. The errors in an actual spectral measure are correlated. Even with positivity, adding an arbitrarily small measure on energies below $a$ changes the limiting exponent. For example, add $\epsilon$ times the positive measure of the massless control to a gapped stress reading. On any fixed compact interval of positive times the change is $O(\epsilon)$, and for the control it is $O(\epsilon t^{-6})$ at short times. Yet (1) sees $g=0$ for every $\epsilon>0$. This is a test of the available **two-point estimates**, not a construction of another realizing Wilson run. Fixed-order short-distance information cannot by itself justify a bound for the signed sum.

## 3. What the product of reflections cancels

Work first in the continuum cyclic space $L^2(\sigma)$, put $P=e^{-hH}$ with $H$ multiplication by $E$, and use the vector $v_t(E)=e^{-tE/2}$. The Gram matrix of $P^iv_t$ is precisely the limit of the pin Gram matrix above. Define isometries to two copies of the space by
$$
 J_0u=(u,0),\qquad J_1u=(\sqrt P\,u,\sqrt{I-P}\,u),\qquad
 R_i=2J_iJ_i^*-I .
$$
On each spectral fiber $R_1R_0$ is a rotation with diagonal $2P-I$, so
$$
 J_0^*(R_1R_0)^k J_0=T_k(2P-I).
$$
This eliminates coefficient growth for the undilated polynomial. Replacing $P$ by $e^{ah}P$ requires $I-e^{ah}P\ge0$ on this cyclic space, which is exactly the missing threshold. These isometries realize the limiting Gram data. Identifying them with orthogonal projections on finite periodic slices would be an extra claim. In a finite trace a movement of the insertion changes powers on opposite sides in opposite directions and can give an eigenvalue **ratio** larger than one.

One can compute the obstruction without assuming the dilated operator is a contraction. Set $X'=2e^{ah}P-I$, $0<r<1$, $A_r=(1-r)^2I+4r(I-P)$. For sufficiently small $r$ the Chebyshev generating function gives
$$
 \sum_{k\ge0} r^k T_k(X')
 =\frac I2+\frac{1-r^2}{2} A_r^{-1}
                  \sum_{\ell\ge0}\left[4r(e^{ah}-1)P A_r^{-1}\right]^\ell .
 \tag{4}
$$
Every term after expansion in the return count $\ell$ is positive as an operator. The gain per return increases as $r\uparrow1$ to
$$
 \frac{e^{ah}-1}{e^{hE}-1},
$$
which tends to $a/E$ as $h\downarrow0$ for $E>0$. No convergent geometric series at $r=1$ has been assumed. If the detector sees any positive mass below $a$, the gain exceeds one on a set of positive weight for some $r<1$. The indicated part of the series then diverges.

For $0<q<8$ the radial estimate does give finite inverse moments
$$
 \int E^{-q}e^{-tE}\,d\sigma(E)
 =\frac1{\Gamma(q)}\int_0^\infty u^{q-1}D(t+u)\,du .
$$
The control in §2 diverges at $q=8$. A fixed number of spatial differences or time derivatives can remove additional finite powers. Multiplication by $E^{2b}$ leaves the infimum of positive support unchanged, and the shell density below gives the same conclusion for additional nonzero spatial differences. The charge argument transfers an exclusion once proved. Its conclusion does not supply estimates on every power of the return gain. Localization of the original token does not localize the repeated reflections in physical time, as (3) makes quantitative.

### A GTG obstruction on the actual four-dimensional boxes

Let $\pi$ have dimension $d>1$, $\Omega=d^{-1/2}\operatorname{vec}(I)$ and let $\gamma$ be any link path. The unitary $V_\gamma=\pi(U_\gamma)\otimes\overline{\pi(U_\gamma)}$ fixes $\Omega$ pointwise. For the actual Wilson mark $A$ and **any** conditioning $\mathcal Y$,
$$
 \mathbb E[V_\gamma(A\Omega)\mid\mathcal Y]
       =\mathbb E[A\mid\mathcal Y]\,\Omega,\qquad
 \|\mathbb E[V_\gamma(A\Omega)\mid\mathcal Y]\|_2
       =\|\mathbb E[A\mid\mathcal Y]\|_2 .
$$
The statement remains true for successive paired transports at any scales, for signed sums of the translated marks, and when the full mark has zero spatial average. Color singlet and spatially constant are different restrictions. On a closed cube the corresponding scalar identity is $d^{-1}\operatorname{Tr}\prod_i\pi(U_i)=1$ for the correctly based and ordered faces. Both identities hold before integration at every coupling.

The [GTG injective norm](../rigidity/gauge-tensor-geometry.md#2-exact-strassen-geometry-of-the-k-face-cyclic-bianchi-tensor-hatc_kd) tests separate unit inputs. The paired input here is entangled. No strictly smaller multiplier on the scalar prediction follows just from inserting paired color transport or additional closed cubes. This does not demonstrate a slowly propagating state. It identifies exactly the scalar response still to be estimated after the color contraction. Similarly, the [noisy-circuit inequality of Evans and Schulman](https://users.cms.caltech.edu/~schulman/Papers/evansS99.pdf) uses conditional gate structure. Shared plaquettes and repeated use of the same field do not supply independent gate failures. In the through-singlet direction the color operation itself has gain one.

## 4. Optimizing every coefficient in a bounded window

The shell representation in [the invariant-mass calculation](stress-invariant.md#2-positive-shell-measures) gives more structure. For the unselected reading, average the shell measures there, or first apply the argument phasewise and average the resulting densities. Writing $r_M=\sqrt{E^2-M^2}$ gives
$$
 d\sigma(E)=\rho(E)\,dE,\qquad
 \rho(E)=4\pi\int_{[0,E]} r_M^5\left(1-\frac{\sin r_M}{r_M}\right)d\nu(M).
$$
This follows by changing the radial variable in $d^3p/(2E)$ to $E$. The integrand at $r_M=0$ is zero. Its radial derivative is $r_M^4(4w(r_M)+1-\cos r_M)\ge0$ with $w(r)=1-\sin(r)/r$. Thus $\rho$ is nondecreasing. To average without choosing representatives of the shell measures, take right limits of the phase differences $\sigma_\chi([E,E+\epsilon])/\epsilon$ as $\epsilon\downarrow0$, which are measurable by the damped-measure argument in §1. Monotonicity and finiteness of $D(u)$ for $u>0$ give
$$
 \rho(E)\ge c_\delta>0\quad(E\ge g+\delta),\qquad
 \rho(E)\le C_\epsilon e^{\epsilon E}\quad(\epsilon>0).
$$
For the upper bound integrate over $[E,E+1]$ in $D(\epsilon)$.

At fixed $h,t>0$, let $u_j$ be the norm of the residual of $P^j v_t$ after projecting off all earlier columns. The measure in $x=e^{-hE}$ has strictly positive density on $(0,b)$ and support $[0,b]$, $b=e^{-hg}$. Orthogonalize these columns to unit vectors $q_j$ with positive leading coefficients. The Jacobi matrix of multiplication by $x$ has off-diagonal $u_{j+1}/u_j$ by leading coefficients. Rescaling $[0,b]$ to $[-2,2]$, both the essential spectrum and the essential support of the absolutely continuous part are the full interval. The [Denisov–Rakhmanov theorem, as stated by Remling, Theorem 1.1](https://arxiv.org/pdf/1006.2780#page=2) gives
$$
 \lim_j\frac{u_{j+1}}{u_j}=\frac b4,\qquad
 \lim_j\langle q_j,Pq_j\rangle=\frac b2 .
$$
These are limits at **fixed spacing**. They cannot simply be differentiated in $h$ or evaluated at a spacing depending on $j$.

For a bounded time window there is a direct estimate. Fix $t>0$, $h=h_k>0$ with $kh_k\to L\in[0,\infty)$. Define
$$
 \Lambda_k=\min_{\deg p\le k,\ p(1)=1}\int e^{-tE}|p(e^{-hE})|^2\,d\sigma(E).
$$
The constraint retains unit response at zero energy. The minimum uses only the pin Gram matrix $D(t+(i+j)h)$, hence separations in $[t,t+2kh]$. It is the reciprocal of $\mathbf 1^*G^{-1}\mathbf 1$ for that matrix $G$. Positive density makes $G$ strictly positive definite. The corresponding finite Wilson minima converge for each fixed $k$ by convergence of the Gram matrix and continuity of inversion. Then
$$
 \boxed{\quad\lim_{k\to\infty}\frac{-\log\Lambda_k}{\sqrt k}
                       =4\sqrt{(t+L)g}.\quad}                \tag{5}
$$
In particular even $L=0$ works with $t$ fixed. A recurring bound $\Lambda_k\le e^{-c\sqrt k}$ with $c>0$ on the nested finite filter gives $m\ge c^2/[32(t+L)]$. The same follows with the right side multiplied by the finite $\|F_0\|^2$ since this converges to $D(t)>0$.

**Proof.** By the density bounds sandwich the quadratic form, up to fixed multipliers, below by integration of $e^{-tE}|p(e^{-hE})|^2$ against $dE$ on $[g+\delta,\infty)$ and above by integration of $e^{-(t-\epsilon)E}|p(e^{-hE})|^2$ on $[g,\infty)$, $0<\epsilon<t$. Compute the minimum for either comparison, denoting its damping time by $s>0$ and its endpoint by $M\ge0$. Use $x=e^{-h(E-M)}$, $\alpha=s/h$, $z=e^{Mh}$. The resulting measure is $e^{-sM}x^{\alpha-1}dx/h$ on $[0,1]$ and the polynomial has prescribed value one at $z$.

The shifted Jacobi polynomials $R_j(x)=P_j^{(0,\alpha-1)}(2x-1)$ have squared norm $1/(2j+\alpha)$ against $x^{\alpha-1}dx$ by [Jacobi orthogonality](https://dlmf.nist.gov/18.3). Expanding the polynomial in this basis and applying Cauchy with equality gives the minimum
$$
 \frac{e^{-sM}}{\sum_{j=0}^k(2hj+s)R_j(z)^2}.
$$
By [the Jacobi series](https://dlmf.nist.gov/18.5.E7),
$$
 R_j(z)=\sum_{l=0}^j\frac{(z-1)^l}{(l!)^2}
                   \prod_{i=0}^{l-1}(j-i)(j+\alpha+i).
$$
Put $S=(z-1)k(k+\alpha)$. Every factor in the product is at most $k(k+\alpha)$, so $R_j(z)\le e^{2\sqrt S}$ by the exponential series squared. Also $S/k\to M(L+s)$. If $M>0$, retain $j=k$, $l=\lfloor\sqrt S\rfloor$. The product divided by $[k(k+\alpha)]^l$ is at least $\prod_{i<l}(1-i/k)\ge e^{-O(l^2/k)}$. Stirling's formula gives $\log R_k(z)\ge 2\sqrt S-O(\log k)$ for large $k$. At $M=0$ each $R_j(1)=1$. Since $s\le2hj+s\le s+O(1)$, the comparison limit is $4\sqrt{M(L+s)}$. Send $\delta,\epsilon\downarrow0$ to obtain (5).

This optimization quantifies the best possible cancellation on a bounded interval without a coefficient budget. It does not derive (2) or a positive exponent in (5) from leading ultraviolet asymptotics. Either assertion still needs a bound on the actual Wilson scalar channel.

## Checks

Run `uv run python -B ym/experiments/gtg_circuits.py` from the repository root with mpmath installed. The checks use a discrete positive spectral law and the continuous comparison weight in §4. They compare finite sums, reflection matrices, both bounds in (3) before the radial step, and two independent calculations of the optimal residual. They also show the effect of adding a small low-energy component. These are algebra and sensitivity checks, not Wilson simulations or Lean verifications.
