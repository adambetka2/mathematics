# Finite-size terms at the last weak scale

[Real integration](shift-block-chart.md) · [Derivative bounds](shift-block-derivatives.md) · [Energy and vacuum](shift-block-energy.md) · [Original torus calculation](shift-thermal.md)

Take a last side $r$ with $(\log\beta)^2\le r\le C(\log\beta)^B$ for any fixed $B\ge2$ and $C$. Let the original side and shift be $L=m^J r$, $s=m^J s'$ where $|s'|\le r/2$. We use the blocking estimates through $J\le c_0\beta$ steps and put
$$
      K=K_J,\qquad \eta=\eta_J,\qquad b=\beta\eta.
$$
Write $P(r)$ below for a bound $C(1+r)^C$ whose constants may change, independent of the number of steps. A term with such a bound times $e^{-c r}$ stays exponentially small in $r$ even after multiplication by any fixed power of $\beta$ here. We keep the original lattice shape with error smaller than $1/\sqrt\beta$. A continuum approximation of the last lattice determinant alone would not have that precision.

## 1. Removing the determinant of the eliminated variables

For each real nonzero momentum let
$$
  \mathcal L_K(p)=\tfrac12\log\!\left(\det(K(p)+d(p)d(p)^*)/\lambda(p)^4\right),
       \quad F_K(p)=\log\lambda(p)+\mathcal L_K(p),\quad
       h_K(p)=\mathcal L_K(p)-\tfrac32\log\eta.
$$
Here $d(p)$ is the gradient column, $\lambda=d^*d$, and the determinant is over the four link directions for **one** color. The ordinary Lie dimension is still denoted by $d$ without argument. Use $h_K(0)=0$. With the midpoint parity in [the derivative argument](shift-block-derivatives.md#3-what-enters-the-first-five-derivatives), $K-\eta D$ is order four at zero in midpoint phases. By ellipticity, exponential rows and differentiation on rings, $|\partial^a h_K(p)|\le C_a |p|^{2-|a|}$ near the origin. Differences of two such $h$'s have the same bounds times the exponential row distance between their kernels. For example factor the transverse determinant by $\eta\lambda$ on the complement of the gradient line, adding identity on that line. The error from identity is $O(|p|^2)$ with the indicated rescaled derivative bounds and is Lipschitz in the kernels. Away from the origin use compactness and ellipticity.

On any momentum grid of side $l$ and allowed shear and character shift,
$$
     \sum_p h_K(p)=l^4\int h_K+O(l^{-2}),                            \tag{1}
$$
where integrals on the Brillouin torus have probability normalization. This follows by the [ring quadrature estimate](shift-twisted.md#proof-of-3), summing $C_N l^4 t^6(1+lt)^{-N}$ over rings of radius $t\gtrsim 1/l$ and bounding the innermost terms directly. For second derivatives the error after division by $l^2$ is again $O(l^{-2})$ on the trivial-character grid omitting zero. The integral of those derivatives vanishes. The analogous version for differences of the $h$'s retains their Lipschitz factor.

For a kernel $K_i$ write
$$
    \mathcal D_i=
          \left(\sum_{p\ne0}^{(s/m^i)}-\sum_{p\ne0}^{(0)}\right)
                              F_{K_i}(p)
$$
on the corresponding side $l_i=L/m^i$. Then
$$
             \mathcal D_J=\Xi_{L,s}
                              +O(1/(\beta r^2)+e^{-c r}).            \tag{2}
$$
To see the cancellation take the exact linear map $\mathcal R$ of the Fourier note. For every $p\ne0$,
$$
          \sum_l F_{K_i}(q_l)= F_{\mathcal R K_i}(p)
                             +\tfrac12\log\det M_0(p)+c_m.           \tag{3}
$$
Here $l$ indexes the aliases of $p$ and $c_m$ is independent of momentum. This identity is just nonsingular Gaussian elimination on the complement of gradients. For details, the Euclidean integral of a physical Gaussian divided by vertex gauge volume contributes the product of $\sqrt\lambda$ and the inverse square root of the transverse determinant, hence the factor $e^{-F_K}$ apart from dimension constants. Insert an independent normalized Gaussian penalty $\|\mathcal Q A-v\|^2/2$ and integrate in $v$. Alternatively gauge-fix the fine block trees with vertex parameters vanishing at each center, of triangular Jacobian one. Decomposing all vertex parameters into these and their values at the centers also has determinant one. This leaves coarse gradient freedom in $v$, whose quotient volume contributes exactly the coarse $\sqrt\lambda$. Integration in all remaining fine tree variables gives $(\det M_0)^{-1/2}$ and the minimized form. The affine shifts of the fine variables when fixing the coarse gauge have Jacobian one. These computations use orthonormal Fourier coordinates, or one real conjugate pair followed by square roots. The change to nonunit alias coordinates contributes only a dimension constant. This proves (3). Equivalently use Hermitian Gaussian integration on each complex fiber with the logarithm divided by two.

The coarse zero alias bundle omitted in summing (3) has identical high frequencies for both geometries and cancels. The conditional matrix is positive on the real torus with bounded holomorphic inverse on a strip. Its log determinant there has exponentially decaying Fourier coefficients by shrinking the strip, with constants allowed to depend on the fixed $m$. Therefore its shear difference is $O(e^{-c l_{i+1}})$. The replacement of $\mathcal R K_i$ by $K_{i+1}$ costs $O(1/(\beta l_{i+1}^2))$ by [(1) of the derivative note](shift-block-derivatives.md#1-statement) and (1) above. Constant log factors cancel. Summing the geometric estimates and using $K_0=D$ gives (2) by the [temporal product](shift-twisted.md#1-scalar-determinant-and-the-shape-factor).

## 2. Constant fields

Let $H_J$ denote the normalized action, and $H$ a commuting holonomy tuple labeling a [uniform torus chart](shift-torus.md#1-twisted-coordinates). In that chart write the link logs as $A/r+u$, $A\in\mathfrak k^4$ the constant component times $r$, $u$ normal, and put $Q(A)=\frac12\sum_{\mu<\nu}|[A_\mu,A_\nu]|^2$. The kinetic estimate we need is
$$
    H_J(A/r)=\eta Q(A)+O_H(|A|^5/r)+O_H(e^{-c_H r}) .                \tag{4}
$$
For a **flat** field the action is $O(r^4 e^{-c r})$, including possibly disconnected flat sectors. Indeed the center (5) of the chart note is zero and the minimizing lift differs from the flat $L(V)$ by exponentially small link logs by (9) there. Use the bounded current, the near-zero penalty and Jacobian, and (3) of the [vacuum calculation](shift-block-energy.md#1-fluctuation-pressure). Induct from the Wilson action, absorbing the previous error at side $mr$ as in the energy estimate. At a flat field the current is exponentially small by local agreement with identity in a flat gauge. Higher derivatives through order four agree in that local gauge up to exponentially small tails with the infinite flat derivatives, by the difference quotient and localization estimates in the chart note.

Here is a derivation of the fourth-order coefficient. Subtract $\eta$ times the original Wilson action from the infinite flat derivatives. Its quadratic kernel difference is $O(|p|^4)$ at zero. The momentum form of the infinitesimal gauge identity for three slots contracts the first slot of the cubic tensor with $d(p_1)$, giving a sum of the quadratic differences at the other momenta with bounded analytic vertex factors. This follows by differentiating the displayed infinitesimal log gauge vector of [the Ward argument](shift-block-derivatives.md#5-third-and-fourth-order-at-flat-identity) twice. A derivative on that vector forces the specified index onto that very link, so its factors are polynomials in the link phases. Use $p_1+p_2+p_3=0$. The constant cubic tensor vanishes since its contraction with arbitrary $p_1$ vanishes. Its linear term must also vanish. Indeed writing it as a linear part in $p_1$ plus a linear part in $p_2$, contraction with $p_1$ first kills the $p_2$ part by the mixed term, and contraction in the second slot with $p_2$ then kills the $p_1$ part. At four slots the contracted identity has only cubic and quadratic differences at partial sums of the momenta, with bounded factors by the same link argument. These are at least second order. The constant fourth tensor therefore vanishes too. Exponential rows justify those analytic Fourier identities by first taking finitely supported variations and using translation invariance. The Wilson fourth term on a constant tuple is $Q$. This proves (4) by Taylor with the fifth derivative bound and $r^4$ sites. For constant logs commuting with the twists, local frames remove the twist without changing the constant components.

For $d=3$ we need the sharper consequence
$$
   H_J(A/r)=\eta Q(A)+O_H(|A|\,Q(A)/r)+O_H(e^{-c_H r}).              \tag{5}
$$
On the unit sphere commuting tuples in the three-dimensional algebra are the rank-one matrices of four columns. Their distance is bounded by $C\sqrt Q$ there, by projecting onto a column of length at least $1/2$ and using the cross product with that column. Thus choose commuting $A_0$ with $|A-A_0|\le C\sqrt{Q(A)}/|A|$ and $|A_0|\le |A|$. The difference in (4) has value and gradient exponentially small at $A_0$, and Hessian along the segment bounded by $C_H |A|^3/r+O_H(e^{-c_H r})$ by the same Taylor argument. This proves (5). For one-dimensional centralizers everything commutes already.

For two **central** charts at the same side with the same $A$ but different shears or central twists the two actions in (4) themselves differ by $O(e^{-c r})$ uniformly throughout a common small ball. Compare the currents along the path $t A/r$ in local untwisted gauges on balls of radius proportional to $r$, then use the flat values at $t=0$. This cancellation will keep the possibly larger remainder of (4) out of the signed comparison.


## 3. Normal determinant on the last lattice

Use the slice, $T$, $J(a)$ and $k=\dim\mathfrak k$ from [the volume formula](shift-torus.md#3-volume-and-normal-integration), using $r$ for side and writing $J(a)$ only for the log Jacobian in this section. Put
$$
      M(A)=T^*H_J''(A/r) T,\qquad
      \Gamma(A)=\tfrac12\log\frac{\det M(A)}{\det M(0)}-J(A/r).
$$
All statements about noncommuting $A$ below need only $Q(A)\le\beta^{-1/4}$. The usual character split of the twists and the agreement of flat derivatives show
$$
   (\det M(0))^{-1/2}
       =\exp\left(-\sum_{\chi}\sum_{p\ne0}^{\chi}\mathcal L_K(p)\right)
                                                        (1+O(e^{-c_H r})),       \tag{6}
$$
where character spaces are counted with multiplicity and only actual zero frequencies are omitted. Indeed extend the exponential flat kernel on local patches and periodize in the twisted frames. The error in the original matrix has exponentially small rows, and the change to the curl metric costs at most $C_H r^2$ in operator norm. At a small **commuting** $A$ diagonalize also $\operatorname{ad}_{A_\mu}$ in each character space, with eigenvalues $i t_\mu$. Then
$$
   \Gamma(A)=
       \sum_{\chi,t}\sum_{p\ne0}^{\chi}
             \big(F_K(p+t/r)-F_K(p)\big)
                   -\log j_{\mathfrak k^4}(A/r)+O_H(e^{-c_H r}).      \tag{7}
$$
The last log is the volume map on the zero modes only. The sign of $t$ corresponds to the convention for parallel transport. This is [the flat-mode cancellation](shift-twisted.md#proof-of-3) with the three equal transverse eigenvalues replaced by the determinant of $K$ on the shifted transverse space. More explicitly, on each nonzero mode in translated link coordinates the gauge column has length $\sqrt{\lambda(p+t/r)}$. Project the three reference transverse columns onto its orthogonal complement. Their volume occurs once in the gauge Jacobian and once in the square root of the transverse Hessian. They cancel. The gauge column and transverse determinant thus give $F_K$. The change from link logs to translated coordinates includes the Haar volume in $J$. The error from the exponentially small flat current multiplying the second derivative of that coordinate change is also exponentially small. The bounds on all inverses here are polynomial in $r$. In fact the normal matrices $M(A)$ at commuting $A$ are uniformly positive and bounded for small chart radii. The shift of the gradient line is at most $C_H |A|$ in operator norm by the lower bound on $r|p|$, and the shifted eigenvalues are comparable to $\lambda(p)$.

The log in (7) is bounded by $C_H |A|+O_H(e^{-c_H r})$, and by $C_H|A|^2+O_H(e^{-c_H r})$ at central twists. For the $\log\lambda$ part this follows from the [commuting determinant estimate](shift-twisted.md#2-turning-on-the-constants). For $h_K$ differentiate the sum with respect to the shift, omitting the same zero modes. The integrals of the first and second momentum derivatives vanish. Ring summation as in (1) gives $O_H(1/r^2)$ for their scaled sums, uniformly for the allowed small shifts. The omitted zero, if moved, changes the bound by at most this order, treating its small neighborhood separately. At central twists the first derivative cancels by parity.

On the required region, the [distance estimate](shift-zero.md#1-commuting-tuples-in-a-lie-algebra) places $A$ within $C_H Q(A)^{1/4}$ of a commuting tuple, in a slightly larger chart. For completeness when using that estimate for another centralizer, apply it on each compact simple ideal and keep the abelian part. The uniform derivative bounds (1) of the derivative note give polynomial-in-$r$ bounds on the variation of $M$ and on its derivatives through order three. The commutator distance is $O(\beta^{-1/16})$, so the intervening segment still has uniform positivity. Hence throughout that region
$$
   |\Gamma(A)|\le C_H |A|+P(r) Q(A)^{1/4}+O_H(e^{-c_H r}),             \tag{8}
$$
with $|A|^2$ in the first term for central charts. We can choose the approximating commuting tuple of norm at most a constant times $|A|$ by using zero if that is closer. At a central chart the first derivative is zero by simultaneous conjugation. Taylor along the segment from zero to $A$ gives an error $P(r)|A|^3$ after the quadratic term. That segment remains in the required region.

The central quadratic term $P_2^K$ is determined on four multiples of one generator by conjugation invariance of bilinear forms on the simple algebra. Using (7) and the Casimir identity gives
$$
 P_2^K(A)=\frac{C_A}{2r^2}\sum_{\mu,\nu}\langle A_\mu,A_\nu\rangle
             \sum_{p\ne0}\partial_\mu\partial_\nu F_K(p)
           +\frac{C_A}{24r^2}\sum_\mu |A_\mu|^2 + O(e^{-c r}|A|^2).
$$
One can take second derivatives of the exponentially accurate comparison by centered finite differences of exponentially small step and the polynomial third derivative bounds, reducing $c$. The terms involving $h_K$ cost $O(r^{-2}|A|^2)$ by (1). Thus the [reciprocal sum](shift-twisted.md#3-sign-of-the-first-shape-correction) gives
$$
  \left\langle P^K_{2,s'}-P^K_{2,0}\right\rangle_Q
              =-C_A m_2\,\mathcal J(s/L)/8+O(r^{-2})\qquad (d>3),    \tag{9}
$$
where $m_2$ is the normalized second moment of the quartic integral, unrelated to the block factor.

## 4. Normal integration

The geometry of the chart cover is unchanged. The restriction $\max f\le\delta$ at this level can be imposed throughout. Outside $\beta^{-1/3}\ge S$ the energy bound gives a contribution at most $e^{-c\beta^{2/3}}$ in absolute units, negligible even after multiplication by $e^{P(r)(1+\log\beta)}$. One can equivalently use rectangular cutoffs $Q(A)\le\beta^{-1/4}$ and $\|d_1u\|_2\le\beta^{-1/4}$ inside the charts. Indeed for the original Wilson $S$ on a sufficiently small fixed chart,
$$
            S\asymp_H Q(A)+\|d_1u\|_2^2
$$
by the constant action estimate and strict normal convexity and stationarity there. Discarding the rest costs $e^{-c_H\sqrt\beta}$ before normalization. The rectangular tubes fit in the restriction for large $\beta$. For upper and lower bounds on the union of charts, one may take their full small fixed domains first and apply this truncation separately on each domain.

The first derivative of $H_J$ at $A/r$ in the normal variables is zero. Translation invariance in the twisted frames follows from ordinary translation invariance and gauge invariance under the change in cut, and a shift fixes the constant tuple. The invariant tangent directions are exactly the constants in $\mathfrak k$. The normal Hessian is uniformly positive on the rectangular tube by section 3 and the polynomial bounds on its variation. Consequently the chart integral is (5) of the [torus calculation](shift-torus.md#3-volume-and-normal-integration), with the following replacements.
* Multiply the prefactor by (6).
* Use $\beta H_J(A/r)$ for the constant action and the present $\Gamma$.
* Restrict to $Q(A)\le\beta^{-1/4}$ and use relative normal error $O(P(r)/\beta)$.

For the last assertion one can use only finite-dimensional Taylor bounds. In normal coordinates $u=\beta^{-1/2} T M(A)^{-1/2}Y$ split at $|Y|=\beta^{1/16}$. The exterior inside the tube has relative Gaussian tail at most $e^{-c\beta^{1/8}+P(r)}$ by uniform convexity, the bounds on the Jacobian and the dimension. The ball fits inside the rectangular tube. On it the cubic term of the action and linear term of the log Jacobian are odd and bounded by $P(r)(|Y|+|Y|^3)/\sqrt\beta$. The remaining error in the exponent costs $P(r)(|Y|^2+|Y|^4)/\beta$. These are uniformly small on the ball, and integrating their Taylor bound proves the assertion. Polynomial bounds on the Jacobian follow directly from the slice formula and the spectral lower bound for the gauge columns. The error estimates also give concentration of the normal coordinates for continuous localization tests as in [the regular density proof](shift-toron-sign.md#using-the-density-on-the-moduli-space).


## 5. Last integral and shape difference

Let $Z^{\rm last}_{r,s'}$ be the Haar integral of $e^{-\beta H_J}$ with the last small-plaquette restriction. With $a_\beta,D_{r,s'},C_0$ as in [the thermal calculation](shift-thermal.md#2-assembly-from-the-gauge-charts) define
$$
     A_{\beta,K}=a_\beta\exp\left(-d\int\mathcal L_K\right),
       \qquad
     D^K_{r,s'}=D_{r,s'}\exp\left(\sum_{p\ne0}^{(s')}h_K(p)
                                                         -r^4\int h_K\right).
$$
Then
$$
  Z^{\rm last}_{r,s'}=
      A_{\beta,K}^{r^4} C_0\, b^{d/2} (D^K_{r,s'})^{-d}\,
         \begin{cases}
             \log b+O(1),&d=3,\\
             1+o(1),&d>3 .
         \end{cases}                                                \tag{10}
$$
In a chart of centralizer dimension $k$, (6) adds the extensive term and the factor $\eta^{3k/2}$ from omission of the zero modes, up to bounded shape terms by (1). Thus the powers $\beta^{3k/2}$ left from the normal integrals combine with these to give $b^{3k/2}$. In the central charts (6) gives precisely the $h_K$ correction in $D^K$. The quotient of the two shape factors satisfies
$$
                   \log(D^K_{r,s'}/D^K_{r,0})=\mathcal D_J .
$$

Here is the remaining integration. Bound the total integrand on the constant coordinates by $C_H e^{-c\beta Q(A)}$ using (1) of the energy note, the Wilson constant action estimate and (8) above on the truncated tube. By the [shell estimate and centralizer count](shift-zero.md#2-consequences-for-lattice-chart-integrals), for $d>3$ noncentral charts contribute at most $O((1+\log\beta)^C/\beta)$ in the normalization of (10). For central charts set $X=b^{1/4} A$. Equation (4) gives pointwise convergence of the rescaled weight to $e^{-Q(X)}$ with domination by $C e^{-c Q(X)}$ including a uniform second moment. This proves (10) for $d>3$.

There is more precision in the **difference** of the two normalized weights. The two constant actions differ by an exponentially small error by section 2. Thus keep one common, possibly $\beta$-dependent, classical weight. After multiplication by $\sqrt b$, replacing each exponential $e^{-\Gamma}$ by $1-P_2^K$ costs $o(1)$ in the normalized integral. Indeed on the tube the third and higher error is bounded by $P(r)|A|^3$ by Taylor and (8). The third moment in $X$ is finite by the shell estimate and $\sqrt b\,b^{-3/4}P(r)\to0$. The normal integration errors and noncentral charts are negligible at this precision too. The uniformly bounded quadratic coefficients permit the preceding dominated convergence in second moments. The common constant term drops out. Taking logs, (9) gives
$$
   \log\frac{Z^{\rm last}_{r,0}}{Z^{\rm last}_{r,s'}}
       = d\,\mathcal D_J-\frac{C_A m_2}{8\sqrt b}\mathcal J(s/L)
                           +o(\beta^{-1/2})\qquad (d>3).             \tag{11}
$$

For $d=3$, (5) permits the same substitution with the logarithmically divergent quartic integral. In a central chart the error from the classical action against the wider exponential is bounded by $C |A|\,Q(X)/r$ plus an exponentially small term. Every positive power of $|A|$ has bounded integral on this scale by the shell estimate, also with a factor $Q(X)$. The $P(r) Q(A)^{1/4}$ term in (8) costs at most $P(r)b^{-1/4}\log b=o(1)$. The central integral after the powers of $b$ therefore has the same logarithmic coefficient and bounded remainder as in [the zero-mode proof](shift-zero.md#3-leading-integral-and-first-correction-at-the-centers). The other charts cost $O(1)$ in (10), proving that formula.

On a compact regular part of the rank-one commuting moduli space the full normalized density, with $b$ replacing $\beta$, is (2) of [the regular density calculation](shift-toron-sign.md#1-the-regular-flat-density) times $1+o(1)$. Indeed (6)–(7) shift the two charged determinants to the actual displaced phases. At those phases each $h_K$ contributes just its volume integral and $O(r^{-2})$ by (1). The constant $\frac32\log\eta$ accounts for the replacement of the remaining power of $\beta$ by $b$ already made. The normal concentration and the bounded density argument near the finite exceptional points are unchanged. In a central chart use the common angular cutoff of [the matched integral](shift-toron-sign.md#2-matching-the-two-central-singularities). Its replacement by a function of $|A|$ costs $o(1)$ for each fixed cutoff radius, by concentration near commuting tuples and the common value one in the inner ball. The common classical weight cancels by section 2. On $|A|<C\rho$ the two changes from replacing $e^{-\Gamma}$ by one cost $O(\rho^2)+o(1)$ by (8) and the same shell estimate. Letting $\rho\downarrow0$ gives, for $s/L\to\theta\ne0$,
$$
        \log\frac{Z^{\rm last}_{r,0}}{Z^{\rm last}_{r,s'}}
            = 3\,\mathcal D_J-\frac{\mathcal I(\theta)+o(1)}{\log b}. \tag{12}
$$
The coefficient uses exactly the matched difference, with the time coordinate shifted in the momentum grid as in that calculation. No divergent unpaired integrals are subtracted.

For pressure, (10) also gives the last integral on side $3r$ with the same $K,\eta$ when starting on side $3L$ and performing the same number of steps. Formula (1) implies $\log D^K_{r,0}=\mathcal B_0(0)+O(r^{-2})$ and similarly at $3r$. Hence, with $\iota={\bf1}_{d=3}$,
$$
       81\log Z^{\rm last}_{r,0}-\log Z^{\rm last}_{3r,0}
         =40d\log b+80\iota\log\log b+80(\log C_0-d\mathcal B_0(0))+o(1).
                                                                    \tag{13}
$$

