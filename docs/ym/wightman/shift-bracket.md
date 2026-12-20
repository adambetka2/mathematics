# Two plaquettes generate a single electric rotation

[The one-form identity](shift-hodge.md) · [Arbitrary adaptive variations](shift-adaptive.md) · [Gauge tensor geometry](../rigidity/gauge-tensor-geometry.md) · [Continuum gap test](shift-edge.md)

This calculation gives an explicit estimate at **all couplings and volumes** for gradients on the Wilson ensemble. It needs no bound on concentration of their norm. It also works on the three-dimensional spatial slice with the exact vacuum weight. There is an estimate on any one-form with an extra exterior derivative cost in configuration space. The [longer rank argument](shift-adaptive.md) treats arbitrary one-forms without that exterior derivative cost and with a concentration hypothesis.

## 1. The estimate

Let $G$ be compact connected simple with its fixed faithful representation and normalized real trace $\tau$. The metric on its algebra is $-\tau(XY)$. Write $r=\dim G$, take an orthonormal basis $E_a$, and put
$$
      \sum_{a,b}\langle v,[E_a,E_b]\rangle^2=C_A |v|^2,\qquad
      \kappa=C_A/4 .
$$
Here $C_A>0$ by simplicity and invariance, and $\kappa$ is the Ricci constant. For the unit quaternion convention $r=3$ and $C_A=8$.

Use a periodic four-dimensional lattice with sides at least three. The Wilson action is $S=\sum_p(1-\tau(U_p))$, with one term per unoriented square. Write $\mu=Z^{-1}e^{-\beta S}dU$, $L_\mu=d_\mu^*d$ on functions, and use $\mathbb E$ for the Gibbs integral. The coupling $\beta\ge0$ need not be small or large.

For every real smooth $f$, write $h=df$ in left multiplication coordinates, $N=\mathbb E\|df\|_2^2$, $J=\mathbb E|L_\mu f|^2$ and $K=\mathbb E\|\nabla df\|_2^2$ with Levi-Civita connection on the product. Set $D=\mathbb E\|d_1 h\|_2^2$ using the [spacetime covariant curl](shift-hodge.md#1-statement). Then
$$
 \boxed{\quad
     D (J+33\beta N)
        \ \ge\ D (K+\kappa N+9\beta N)
        \ \ge\ \frac{3C_A}{32(r-1)}\,N^2 .
 \quad}                                                       \tag{1}
$$
In particular on $J\le\lambda N$,
$$
             \beta D\ \ge\
       \frac{3C_A}{32(r-1)}\frac{\beta}{\lambda+33\beta}\,N
             \qquad(\beta>0).
             \tag{2}
$$
For $\mathrm{SU}(2)$ at $\lambda\le\beta$, the coefficient is at least $3/272$. No additive error involving the scalar observable appears. The result holds without gauge invariance of $f$. For a gauge-invariant $f$, $d_0^*df=0$ and $D$ includes the full one-form Hodge energy in spacetime. Throughout, $d$ on the configuration manifold is distinct from $d_j$ in spacetime.

## 2. A bracket localized to one link

Take a link $e=(v,i)$ and a transverse direction $j$. Consider the face based at $x=v-\hat j$ running in directions $i,j$. Label its links
$$
       A=U_i(x),\quad B=U_j(x),\quad C=U_j(x+\hat i),\quad E=U_i(v).
$$
For a color $a$ of unit norm let $b=\operatorname{Ad}_B a$. Define a vector field $Z_{e,j,a}$ with left multiplication velocities on $(A,B,C,E)$ given by
$$
                     (b,-b,\operatorname{Ad}_{A^{-1}}b,-a).       \tag{3}
$$
Zero velocities are understood on all other links. Each velocity is constant along its own flow. Indeed $B(t)=B e^{-ta}$, so $b$ stays fixed, and $A(t)=e^{tb}A$, so $\operatorname{Ad}_{A(t)^{-1}}b$ stays fixed. The flow is a geodesic and preserves Haar measure, as is also seen by successively changing $B,A,C,E$ in its triangular formula. Its speed is two. Pairing with any one-form gives
$$
 h(Z_{e,j,a})=
 \left\langle b,\,h_i(x)+\operatorname{Ad}_A h_j(x+\hat i)
                      -h_j(x)-\operatorname{Ad}_B h_i(v)\right\rangle .
$$
Thus the sum of squares over the colors is the squared norm of the curl on this face.

For $i,j,k$ distinct, the two stencils $p=(e,j)$, $q=(e,k)$ share exactly the link $e$. All their coefficients are independent of that link and of the other stencil's private links. With $X_{e,a}$ denoting the vector field $aE$ on $e$,
$$
            [Z_{p,a},Z_{q,b}] = - X_{e,[a,b]} .                 \tag{4}
$$
The sign follows from the bracket of the right-invariant fields $aE,bE$ acting as derivations. The two velocities at $E$ both carry a minus sign. This is the step that fails for an Abelian group.

## 3. Weighted adjoints with explicit costs

First allow an arbitrary smooth density $e^{-V}$ relative to probability Haar, with normalization understood. Suppose $Z^2 V\le M$ for every vector field in (3) and unit color. Since $Z$ is Haar divergence free, $Z^*=-Z+Z V$ in the weighted space, with $Z V$ acting by multiplication. Therefore
$$
                  \|Z^*s\|_2^2
                      =\|Zs\|_2^2+\mathbb E (Z^2 V)s^2
                      \le\|Zs\|_2^2+M\|s\|_2^2 .               \tag{5}
$$
This avoids the square of a drift of size $\beta$.

For the Wilson action, $M=36\beta$ works. Each distinct face other than the chosen face touching the four links uses just one of them. There are $4(6-1)=20$ such faces. The central face has second derivative in absolute value at most 16, and the others at most one each. In fact a trace product with unitary factors and geodesic multipliers of speeds $s_i$ has second derivative bounded by $(\sum_i s_i)^2$. For cross terms use trace Cauchy–Schwarz and for a repeated derivative use the trace norm of $-X_i^2$. The same bounds hold for any choice of individual couplings in $[0,\beta]$.

Write $K_L$ for the summed squared derivatives of the left-frame coefficients of $h$, integrated against the density. For $h=df$,
$$
                         K_L=K+\kappa N .                      \tag{6}
$$
Indeed the correction from Levi-Civita is half the bracket on each link. It is skew in the two derivative indices and orthogonal to the symmetric Hessian. Its square is $C_A N/4$ by the color identity. For comparison the full weighted Bochner identity is $J=K+\kappa N+\mathbb E\nabla^2 V[h,h]$. A face gives $\nabla^2 S_p[h,h]\ge-4\sum_{e\in p}|h_e|^2$ by the trace estimate. Thus $K_L\le J+24\beta N$ for the four-dimensional Wilson law.

The same $M=36\beta$ bounds $Z^2 V$ for any **marginal on spatial links of a time slice** with spatial stencils (3). Differentiating the negative log of the integral gives the conditional mean of $Z^2 V_{\rm full}$ minus the conditional variance of $Z V_{\rm full}$. The bound also holds when fixing exterior links. For the infinite-time ground-state marginal use the two-sided stationary transfer construction at finite spatial volume. The central density is proportional to the spatial Wilson weight times the two half-chain integrals against the positive end amplitudes. Keep the two nearest layers in the integral. The derivatives on the central slice still meet only the same incident plaquettes. This argument makes no assertion of a lower pointwise Hessian bound for the marginal.

## 4. Counting the mixed derivatives

Let $m\ge3$ be the number of directions in which we take curl and gradient. This is four in the full lattice and three on a spatial slice. The next inequality applies to any smooth density with (5). For each link $e$ independently choose an ordered pair $j,k$ of distinct transverse directions uniformly, and average the resulting inequalities over the choices. Set $s_e^{ab}=\langle h_e,[E_a,E_b]\rangle$. In all sums use $a\ne b$. For any assignment of transverse directions, (5) implies
$$
 \sum_{e,a\ne b}\|Z_{p,E_a}^*s_e^{ab}\|_2^2
 \le C_A(4K_L+MN).
$$
Indeed the derivative along a vector of length two costs at most four times the entire squared gradient of that component. Sum the color identity after differentiating the coefficient vector $h_e$. The analogous estimate for $Z_{q,E_b}$ is identical. On average over the choices,
$$
  \operatorname{avg}\sum_{e,a\ne b}\mathbb E|h(Z_{q,E_b})|^2
             =\frac{2(r-1)}{m-1}D .
$$
Each unoriented face is reached from two possible far edges, with probability $1/(m-1)$ each. Reversing the index order changes the sign of the curl and preserves its squared norm.

For a closed form in configuration space, (4) gives
$$
        -s_e^{ab}= Z_{p,E_a} h(Z_{q,E_b})- Z_{q,E_b} h(Z_{p,E_a}).
$$
Multiply by $-s_e^{ab}$, sum, integrate and use (5) and Cauchy–Schwarz including the average over the choices. This gives
$$
 C_A N\le 2\sqrt{C_A(4K_L+MN)}\sqrt{\frac{2(r-1)}{m-1}D}.
$$
Consequently
$$
 \boxed{\qquad D (K_L+MN/4)\ge
                     \frac{(m-1) C_A}{32(r-1)}N^2 .\qquad}      \tag{7}
$$
This proves (1) by (6). In three dimensions with the actual ground-state density we get $D(K+\kappa N+9\beta N)\ge C_A N^2/(16(r-1))$.

For a general one-form the missing term is $d h(Z_{p,E_a},Z_{q,E_b})$. With the usual exterior norm (one copy per unordered pair), the averaged sum of its squares over all $e,a,b$ is at most $128\|d h\|_2^2$. Indeed each color-to-velocity map has norm two, giving a factor 16 in the matrix square on the two stencils. For an upper bound keep the first index restricted to the first stencil and release the second index. In the average a fixed link belongs to four first stencils by counting two possible far edges in each of $2(m-1)$ incident faces, each taken with probability $1/(m-1)$. Converting the full array to the exterior norm costs another factor two. Thus
$$
 \sqrt{C_A}\, N\le
   2\sqrt{4 K_L+MN}\sqrt{\frac{2(r-1)}{m-1}D}
                 +\sqrt{128N}\,\|d h\|_2.                     \tag{8}
$$
For the full Wilson one-form Witten Laplacian $\mathcal W$, $\|d h\|_2^2\le\langle h,\mathcal W h\rangle$, and
$K_L\le2K+2\kappa N\le2\langle h,\mathcal W h\rangle+48\beta N$.
Hence every nonzero one-form with $\langle h,\mathcal W h\rangle\le C_A N/512$ has
$$
             D\left(8\langle h,\mathcal W h\rangle+228\beta N\right)
                 \ge\frac{3C_A}{32(r-1)} N^2 .                \tag{9}
$$
This is again independent of all concentration assumptions.


## 5. All frequencies at once

In (4) differentiate $f$, but multiply by the bracket coefficients of $dg$ for another scalar $g$. The identical proof gives
$$
      |\langle df,dg\rangle_\mu|^2
       \le c_G^{-1} D_f
             \left(\|L_\mu g\|_2^2+33\beta\|dg\|_2^2\right),
       \qquad c_G=\frac{3C_A}{32(r-1)}.
$$
Here and below $D_f=\mathbb E\|d_1(df)\|_2^2$. Take $g=(L_\mu+33\beta)^{-1}f$, using the inverse on the orthogonal complement of constants at zero coupling. Spectral calculus yields a simultaneous bound
$$
  \boxed{\quad
     D_f\ge c_G\left\langle f,\frac{L_\mu}{L_\mu+33\beta} f\right\rangle_\mu .
  \quad}                                                     \tag{10}
$$
At $\beta=0$ the fraction is the projection off constants. The denominator is interpreted by the spectral theorem. In particular components at high configuration frequencies cannot dilute a bound on a specified low band.

There is a spatial version on the **full** Wilson torus. If $f$ depends only on one spatial slice, in the bilinear proof use only that slice's three-dimensional plaquettes and pair with a general $dg$ on the full torus. The sum of test-component derivatives over this slice is at most the full cost for $g$. The pairing still gives the full $\langle df,dg\rangle_\mu$. Hence the purely spatial curl of $df$ bounds the right side of (10) with constant $C_A/(16(r-1))$. This avoids a pointwise lower Hessian assumption for the marginal.

## 6. Finite rotations along the same stencils

We can charge a sum over **all** individual links, at the cost of a smaller range of rotation. The following comparison may use nonexplicit constants $c,C>0$ depending only on the group. Write $\Delta_e(k)f(U)=f(k\cdot_e U)-f(U)$, with left multiplication only at $e$. For $B=1+\beta$ and $0<s\le c/B$,
$$
 \boxed{\quad
    \sum_e\sup_{\operatorname{dist}(k,1)\le s}
               \|\Delta_e(k) f\|_{L^2(\mu)}^2
       \le C s\, D_f .
  \quad}                                                      \tag{11}
$$
In the slice version take $f$, the sum and $D_f$ on the spatial slice. The law may be the full four-dimensional Wilson measure or its actual stationary spatial marginal. To prove the latter use (11) in the two-sided stationary integral, with the end amplitudes held fixed.

For a fixed link, use two transverse stencils as in (4). Flow successively along $Z_{p,a},Z_{q,b},-Z_{p,a},-Z_{q,b}$ for time $t$ each. Only $e$ changes at the end, by a group commutator of $e^{ta},e^{tb}$. In the convention (3) the multiplier is
$$
              k=e^{tb} e^{ta} e^{-tb}e^{-ta}.
$$
Every private link returns **exactly** since the flows on the private variables of the two faces are independent, including independence from $e$. All maps along the four segments preserve probability Haar. The vectors $a,b$ can have any norm bounded by a fixed constant.

We need a uniform estimate of the density **along** the path. A bound by its Lipschitz constant would lose $e^{C\beta t}$. Instead consider the four increments of $-S$ predicted by the initial derivatives, times $t$. They sum to zero. Start just after the smallest partial sum, so every partial sum of the cyclic ordering is nonnegative, including at intermediate points of the linear segments. A cyclic shift conjugates $k$ by a partial product $H$ within $O(t)$ of identity. Conjugate the two colors by the inverse of that conjugator to restore the desired $k$ exactly. This changes their initial velocities by $O(t)$. The entire path therefore has $S\le S(U)+C t^2$. To justify the uniform remainder, on the four smooth arcs the fields, their first derivatives, and the first two derivatives of the part of $S$ involving the seven links are bounded by local constants. Taylor expand each increment and use that the previous arcs moved the coordinates by $O(t)$. All other plaquettes are unchanged.

For $t^2\le c/B$, the original density is at most a constant times the density at every point along this chosen path. Although the cyclic ordering depends on $U$, it takes only four values. Split the integral by that choice, change variables along each fixed Haar preserving flow, then drop the restriction. Cauchy–Schwarz in the arc parameter bounds the squared difference by $C t^2$ times the sum of the two integrated face curl squares. Velocities with general color are controlled by the face norm and the fixed color bound.

To obtain a whole group ball, take $r$ pairs of algebra elements with brackets forming a basis, possible since the bracket spans the algebra. Use the product of their commutators with the first color in each pair multiplied by a real coordinate $u_j$. In exponential coordinates, divide the logarithm of the product by $t^2$. It extends smoothly to $t=0$, with limit an invertible linear function of $u$ by the second derivative of the commutator. It is zero at $u=0$ for every $t$. The inverse function theorem with parameter gives all elements of distance at most $c' t^2$ with bounded coordinates. The intermediate endpoints rotate the single link by $O(t^2)$ and have bounded density ratios by the elementary gradient bound on the incident plaquettes. Telescope the fixed number of differences and take $t^2=s/c'$. Finally sum over links. Each chosen face occurs only a bounded number of times. This proves (11).

## 7. A local spectral consequence

Let $L_e$ be the one-link weighted Laplacian with all other links fixed. For $s$ as in (11),
$$
       \sum_e\left\langle f,\frac{L_e}{L_e+s^{-2}}f\right\rangle_\mu
                       \le C s\, D_f .                         \tag{12}
$$
Indeed, the summand is the infimum of $\|f-g\|_2^2+s^2\|d_e g\|_2^2$ by the spectral theorem. Use for $g$ a smooth probability convolution in link $e$ supported in the ball of radius $s$. In exponential coordinates a rescaled bump has right derivatives of $L^1$ norm at most $C/s$. Differentiating the convolution by changing variables on the group, those derivatives have integral zero. Both terms are thus bounded by a constant times the corresponding supremum in (11). This proof needs no uniform bound on the full density relative to Haar.

In particular for $\mathrm{SU}(2)$ let $r_e$ be the norm of the conditional field, so the one-link log density is a linear tilt of $S^3$ of size $0\le r_e\le6\beta$. The scalar conditional gap is $\ge c(1+r_e)$. Here is a proof of the linear growth to supplement [the small-tilt bound](shift-curvature-local.md#1-the-tilted-three-sphere). For a real one-form $Y$ after conjugation to round volume the form is
$$
       \int |\nabla Y|^2+\big(2+\tfrac14 r_e^2(1-h^2)-\tfrac12 r_e h\big)|Y|^2 ,
$$
where $h$ is the height. Completing the square with $(r_e/2)\nabla h$ in the derivative gives a lower bound $2+r_e h$ in the sense of multiplication forms, using $\Delta_{\rm div} h=-3h$. On $h>1/4$ this is sufficient. On $h<-1/4$ use the original potential directly, and on $|h|<1/2$ use its positive quadratic term. A smooth squared partition of unity subordinate to these three regions costs a bounded derivative error independent of $r_e$. This proves the claimed growth for large $r_e$, with the gap three covering bounded $r_e$.

Take $s=c/B$ in (12), then apply this conditional spectral estimate. The result on the full torus is
$$
 \boxed{\quad
 D_f\ \ge\ c'\sum_e\mathbb E\left[
             \frac{1+r_e}{1+\beta}\,
             \operatorname{Var}_{\mu(\cdot\mid U_{\ne e})}(f)
             \right] .\quad}                                \tag{13}
$$
Thus the cost controls a full sum of one-link conditional variances with order-one coefficient where the staples are aligned. Equations (1)–(13) concern the actual Wilson measure. They control the positive squared differential in its second variation. The other signed term in [the Hessian](shift-hodge.md#7-which-part-of-the-wilson-action-is-covered) and correlations of conditional expectations still enter a proof of a physical transfer gap.


## 8. Lean and numerical checks

[Finite plaquette rotations](../../../ym/lean/ym_mass_gap/shift/turns.lean) checks the finite action on the seven links, its inverse, the change in the plaquette at the tip, the exact commutator on the target link, all three further cyclic starts with the conjugation correction, linearized descent and product Haar preservation. [The bracket estimate](../../../ym/lean/ym_mass_gap/shift/bracket.lean) proves (7) for a pre-Hilbert space with the individual rotation identities, including the upper second derivative bound, and the Lie-frame and Casimir identities. Its proof pairs the transverse faces cyclically, which gives the same count as the average. `Bracket.shared` reduces the operator commutator to the common link. The application of these identities to smooth Wilson functions, the estimates of the second derivatives of the log densities and the analytic passage to (11)–(13) are on paper.

Run `./verify.sh ym-shift`. The [independent SU(2) test](../../../ym/experiments/shifted_bracket.py) checks curl duality, the actual flow velocities and all four cyclic orderings using quaternion products and the literal plaquette action. In the [recorded run](../../../ym/data/shifted-bracket.txt) the maximum link error at the endpoint was below $2\times10^{-15}$. At $t=0.0008$ the largest sampled increase of $S$ divided by $t^2$ was about $6920$ in the fixed order and $1.78$ in the corrected order. The proof of the uniform estimate uses the Taylor remainder and does not rely on these samples.

