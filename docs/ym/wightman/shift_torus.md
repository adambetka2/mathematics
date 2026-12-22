# A uniform gauge slice near the flat fields on a sheared four-torus

[Thermal calculation](shift_thermal.md) · [Local cube](shift_gauge.md) · [Nonconstant determinant](shift_twisted.md)

This note deals with the gauge changes, orbit volume and Gaussian integration used in the thermal calculation. Write $G$ for a compact connected matrix group with simple non-Abelian Lie algebra of dimension $d$. Use the metric induced by normalized real matrix trace, Riemannian volume $v_G$ on the group, probability Haar on each positive link, and
$$
      S=\tfrac12\sum_p\|I-U_p\|^2
       =\sum_p(1-\operatorname{Re}\operatorname{Tr}(U_p)/\dim).
$$
Here $\dim$ in the denominator is the dimension of the faithful matrix representation. The side is $L\ge4$ with $V=L^4$ vertices. The periods are $v_i=L e_i$ for the three spatial directions and $v_4=L e_4-s e_1$, $|s|\le L/2$. Nothing about the time holonomy is fixed in the integral. The letter $H$ will designate a *chart center*, not a restriction on holonomies.

## 1. Twisted coordinates

For any commuting tuple $H=(H_1,\ldots,H_4)$ put $H_n=\prod H_i^{n_i}$, $v n=\sum v_i n_i$, $K=\bigcap_i Z_G(H_i)$ and $k=\dim K$. Work on the covering lattice with
$$
        U(x+v n,i)=H_n U(x,i)H_n^{-1}.
$$
Read a positive link in a representative cell, with head $y+v n$ and $y$ in that cell, as $U(x,i)H_n$ on the ordinary torus. This bijection preserves product Haar and the action, by cancelling the constant factors around each face. Twisted gauge transformations are just arbitrary elements of $G^V$ extended by the same rule. The identity array in these coordinates represents a flat connection with holonomies $H$. This also works for nontoral commuting tuples.

Use $d_0$ for the ordinary vertex differential in these frames, $\delta=d_0^*$, $d_1$ for curl and $\Delta_H=\delta d_0$. The kernel consists of constant $\mathfrak k=\operatorname{Lie}K$ vectors. Use sums on one period and
$$
       \|a\|_{\mathcal H}^2=L^{-2}\|a\|_2^2+\|\nabla a\|_2^2
$$
on bond arrays. In this expression $\nabla$ means all ordinary lattice differences in the twisted extension. We have
$$
 \|a\|_4\le C\|a\|_{\mathcal H},\qquad
 \|\phi\|_4\le C_H\|d_0\phi\|_2\ \ (\phi\perp\ker d_0),\qquad
 \|a\|_{\mathcal H}\le C_H(\|d_1a\|_2+\|\delta a\|_2+L^{-1}\|\Pi a\|_2). \tag{1}
$$
Here $\Pi$ projects onto the four copies of $\mathfrak k$ at zero frequency. For the first estimate extend to a fixed multiple of the cell and apply the [cube inequality](shift_gauge.md#1-norms-and-projections). For the others simultaneously diagonalize the four commuting adjoint maps. In a character with phases $\alpha_i$, momenta satisfy $p\cdot v_i=2\pi n_i+\alpha_i$. The sum of the curl and divergence squares has multiplier $\lambda(p)=\sum_i4\sin^2(p_i/2)$ on every one-form component. Nonzero frequencies have $\lambda\ge c_H/L^2$ uniformly in $s$. These arguments apply also to arbitrary matrix arrays with conjugation by $H$.

**Small chart.** The slice in log coordinates is
$$
         a=A/L+u,\quad A\in\mathfrak k^4,\quad
         u\in\mathcal W_H=\ker\delta\cap\ker\Pi .
$$
For small fixed radii take $|A|<\rho_H$, $\|d_1u\|_2<\rho_H$. Close it under all gauge transformations. The only duplications are the simultaneous action of the constant subgroup $K$ on the slice and the corresponding right translation of the gauge variable.

Here are details. In small logs the derivative of the gauge action is $D(a)=d_0+E(a)$ with $|E(a)\phi|_{xy}\le C|a_{xy}|(|\phi_x|+|\phi_y|)$. Thus $\delta D(a)$ on the complement of the constants in $\mathfrak k$ is invertible by (1). For uniqueness suppose $g_y=e^{-a_{xy}}g_x e^{b_{xy}}$ with both arrays in the slice. There is an estimate
$$
 g_y-g_x=-a_{xy}g_x+g_x b_{xy}
         +O((|a_{xy}|+|b_{xy}|)|g_y-g_x|).                  \tag{2}
$$
Indeed expand the exponential of the sum of the commuting left and right generators acting on $g_x$. The error is bounded by the generator norm times the norm of its first term, comparable to the norm of the difference. Pair with $g_y-g_x$ and sum. In the two linear terms one may subtract from $g_x$ its orthogonal projection onto the parallel **matrix** fields, by the two divergence conditions. Hölder and (1) now give
$\|d_0 g\|_2^2\le C_H(\|a\|_4+\|b\|_4)\|d_0 g\|_2^2$.
Hence $g$ is constant in $K$, as claimed. For **different central tuples** a putative transformation obeys mixed left and right twists. The matrix representation of the four periods on such maps is still unitary and commuting. The same proof with its fixed Poincaré constant gives constant $g$, which cannot conjugate different central tuples. There are finitely many of them, so choose the central charts disjoint.

To put a preliminary small log $a^0$ into the slice, it suffices that $\|a^0\|_4+\|d_1a^0\|_2$ be sufficiently small depending on $H$. Follow $\exp(t a^0)$, $0\le t\le1$, using the invertible gauge derivative. Along a local continuation in Coulomb gauge,
$$
                        \|a(t)\|_2\le t\|a^0\|_2 .
$$
For the derivative of the squared norm, pairing the logarithm with a log-coordinate velocity is the same as pairing it with the translated group velocity, by bi-invariance. Pure gauge velocities pair to zero since $\delta a=0$. The remaining velocity has norm $\|a^0\|_2$. Thus the harmonic term in (1) is small. The bound
$\|d_1a\|_2\le C(\sqrt S+\|a\|_4^2)$
and the uniform smallness of $S$ on the original path give a strict improvement in a sufficiently small ball. Continuation follows by compactness at each finite lattice and local invertibility. One can choose the component of the infinitesimal gauge parameter parallel to $\mathfrak k$ to be zero throughout. The a priori bound stays strictly inside the chart of invertibility, so this finite-dimensional differential equation continues to time one.

## 2. A finite cover with uniform size in the action

There is a finite list of these charts, including the central ones, and $\epsilon_0>0$ independent of $L,s$, whose union covers **every field** with $S<\epsilon_0$. We include the argument because a loss of $\log L$ in this assertion would restrict the range of the result.

Lift to a large box about the origin of side $C_0 L$, for a sufficiently large absolute $C_0$. Its total action is at most $C S$. In a [free Coulomb gauge](shift_gauge.md#2-a-small-energy-representative-with-free-boundary) the log $a$ on this box has $\|a\|_{\mathcal H}\le C\sqrt S$ and interior divergence zero. Use the same norm with $L$ in the lower-order term. For the gauge change $h$ producing $a$, set $g_n(x)=h(x+v n)h(x)^{-1}$. On an overlap, $g_n$ relates two Coulomb representatives. For each of the boundedly many shifts needed on the smaller boxes below, (2) in one of the two orientations yields
$$
 \|\nabla g_n\|_4\le C\sqrt S,\qquad
 |\Delta g_n(x)|\le C\sum_{y\sim x}(|a_{xy}|+|a_{x+v n,y+v n}|)
                                    |g_n(y)-g_n(x)|.            \tag{3}
$$
For the second inequality use (2) on all outgoing and reversed edges at $x$. Both linear terms vanish by the two divergence conditions. Also $\|\nabla^2g_n\|_2\le C\sqrt S$ on a buffered overlap, by differencing the exact group formula once more and using (1) on the box for $a$.

Here is a uniform supremum bound. Suppress the subscript $n$. On an interior box of side comparable to $L$ let $c$ be the average of $g$ on a fixed enlargement. Put $w=\chi(g-c)$ with cutoff supported in that enlargement and equal to one on the box. Its first two differences cost $C/L,C/L^2$. By (3), the product rule and Poincaré,
$$
 \|\Delta w\|_{12/5}\le C\sqrt S\,\|\nabla w\|_6
                  + C L^{-1/3}\sqrt S .
$$
Indeed $L^{-1}\|\nabla g\|_{12/5}$ and $L^{-2}\|g-c\|_{12/5}$ cost $CL^{-1/3}\sqrt S$ by the $\ell^4$ bounds. Replacing $\chi\nabla g$ by $\nabla w$ adds at most $C L^{-1}\sqrt S\|g-c\|_6$ of the same size, by the scaled $W^{1,12/5}\to L^6$ bound for the mean-zero array on a box. This last bound follows by multilinear interpolation and the usual Sobolev and Poincaré inequalities on a rescaled fixed cube, with equivalence of polynomial norms on the unit cells.

On $\mathbb Z^4$ the estimate $\|\nabla w\|_6\le C\|\Delta w\|_{12/5}$ follows from the kernel bound $C(1+|x|)^{-3}$ for $\nabla\Delta^{-1}$. For the kernel decompose the Fourier multiplier in smooth dyadic rings of radius $r$. Each ring costs $C_N r^3(1+r|x|)^{-N}$ by integration by parts. For the convolution split at radius $b$ and sum dyadic shells. The inner part is bounded by $Cb\,\mathcal M f$ with the lattice maximal average, the outer by $C b^{-2/3}\|f\|_{12/5}$ by Hölder. Balancing and applying the maximal inequality gives the stated exponents. The lattice maximal inequality follows by extending by constants on unit cubes and comparing to enlarged continuous balls. Absorb the small term in (3)'s consequence. Morrey's inequality on a box, again by interpolation, now gives
$$
             \operatorname{osc}g\le C L^{1/3}\|\nabla w\|_6
                           \le C\sqrt S .
$$
Smaller or larger buffered boxes with fixed ratios give the same conclusion.

The cocycle law $g_{m+n}(x)=g_m(x+v n)g_n(x)$ makes the four approximate constants almost commute. As $S\to0$, compactness places them arbitrarily close to some commuting tuple. All finitely many transitions used below are then uniformly close to the corresponding $H_n$. To get a finite list, for each commuting tuple take a neighborhood small enough for its small chart and the following patching estimates, and select a finite subcover of the compact commuting set. A still smaller common positive action suffices by compactness.

For clarity, choose a smooth nonnegative partition with $\sum_n\chi(x+v n)=1$, supported in a box of side $C L$, with first two differences bounded by $C/L,C/L^2$. Normalize a rescaled bump positive on a fundamental cell by the sum of its translates. On a buffered cell form
$$
       b(x)=\operatorname{proj}_G\sum_n\chi(x+v n)H_n^{-1}g_n(x).
$$
The sum lies in a fixed tubular neighborhood of $I$, and nearest projection commutes with unitary left and right group multiplications. The cocycle gives $b(x+v m)=H_m b(x)g_m(x)^{-1}$ wherever the two arrays are used. Thus $b h$ is a change to the required twisted frames. The first differences of $b$ in $\ell^4$ and second differences in $\ell^2$ are bounded by $C(\sqrt S+\max_n\|H_n^{-1}g_n-I\|_\infty)$ by the preceding estimates, partition derivatives and the chain rule. In particular the resulting link logs have arbitrarily small $\ell^4$ norm and curl in $\ell^2$. Section 1 puts them in the chart. All boxes and transitions in this argument use only fixed multiples of $L$ and boundedly many periods.

## 3. Volume and normal integration

Write $m=3(dV-k)$ for the dimension of $\mathcal W_H$. In the chart define
$$
 \begin{split}
 J(a)&=\sum_e\log j(a_e)+\log\det(\Delta_H^{-1/2}\delta D(a)\Delta_H^{-1/2}),\\
 M(A)&=T^* S''(A/L)T,\qquad
 \Gamma_H(A)=\tfrac12\log\det M(A)-J(A/L).
 \end{split}                                                    \tag{4}
$$
Here $j$ is the Riemannian volume density in exponential coordinates, $j(0)=1$. All inverse powers use the complements of the indicated kernels. The columns of $T$ are an orthonormal basis of $\mathcal W_H$ for the curl norm. Double primes are in log coordinates. $M(0)=I$, $\Gamma_H(0)=0$.

For $\beta\ge C_H V$, the integral on this chart with the stated product of open balls is
$$
 \boxed{\quad
  \frac{v_G^{-3V}}{\operatorname{vol} K}\,
  \frac{L^{2k}}{\det'\Delta_H}\,
  (2\pi/\beta)^{3(dV-k)/2}
  \int_{|A|<\rho_H} e^{-\beta S(A/L)-\Gamma_H(A)}
                           (1+O_H(V/\beta))\,dA .
 \quad}                                                         \tag{5}
$$
$\operatorname{vol} K$ includes all components, with counting measure in dimension zero. The error is uniform in $A,s,L$.

To check the prefactor, project the gauge columns in log coordinates onto $d_0\Delta_H^{-1/2}$ as in the [cube Jacobian](shift_gauge.md#6-volume-element-in-the-slice). This gives $(\det'\Delta_H)^{1/2}$ times the normalized determinant in (4). The volume of $G^V$ divided by that of the constant subgroup in its induced metric gives $v_G^V/(V^{k/2}\operatorname{vol} K)$. This division holds also when $K$ acts nontrivially on the slice. One integrates using local sections of $G^V/K$, and a change of section acts by an isometry of the slice. The normalized link measure contributes $v_G^{-4V}$. The harmonic coordinate $A/L$ contributes $(\sqrt V/L)^{4k}$, giving $L^{2k}$ after the division by $V^{k/2}$. The transverse coordinate change $T$ costs $(\det'\Delta_H)^{-3/2}$, by the three transverse directions at each nonzero momentum. Together these give the factor in (5).

For fixed $A$, $u=0$ is stationary in $\mathcal W_H$. The first derivative is invariant under ordinary lattice shifts in the twisted extension. Only the constant $\mathfrak k$ directions are invariant. The local smooth face formula and (1) show, on the small chart, that the Hessian on $\mathcal W_H$ is within $C_H\rho_H$ of the identity in curl metric, exactly as for [the cube action](shift_gauge.md#5-classical-minimizer). Shrink the fixed radii wherever needed before selecting the finite cover.

Here are details justifying the use of the [signed Gaussian remainder](shift_saddle.md) uniformly on these tori. Use $u=\beta^{-1/2}Z Y$, $Z=T M^{-1/2}$, and standard normal $Y$.
* For $J$ the derivative bounds [(10) for the slice volume](shift_gauge.md#6-volume-element-in-the-slice) at orders $\ge2$ apply directly. Indeed the rows of $\Delta_H^{-1/2}$ are bounded by summing $V^{-1}\lambda(p)^{-1}$ over nonzero momenta with multiplicity. First derivatives at $A/L$ on $\mathcal W_H$ vanish by translation invariance.
* The operator $T$ maps the Euclidean norm into $\mathcal H$ boundedly. The modes in an annulus $\sqrt\lambda\sim r$ have cardinality at most $C_H V r^4$, normalized supremum at most $C V^{-1/2}$ and inverse square root multiplier $O(1/r)$. This proves the bounded row estimate and the dyadic bound $\sum_{e,f}|(T B T^*)_{ef}|^3\le C_H V\|B\|_{\rm op}^3$ by the argument of [(5) in the saddle calculation](shift_saddle.md). The cubic $S'''(A/L)[Z Y,Z Y,Z Y]$ has zero linear contraction since the covariance and center are translation invariant and the variable has no zero mode. Its squared Gaussian norm is thus at most $C_H V$ by Wick pairing across two triples. This avoids any need to estimate traces of first derivatives in nontrivial flat sectors.
* Consequently the odd correction to the Gaussian exponent has every fixed $L^p$ norm bounded by $C_{H,p}\sqrt{V/\beta}$. The remaining correction is bounded by $C_H(\|ZY\|_4^4+\|ZY\|_2^2)/\beta$, with $L^p$ norm $O_{H,p}(V/\beta)$. On a ball of radius $\kappa\sqrt\beta$ the exponential moment at twice the absolute correction is bounded by the small-Hessian Gaussian entropy estimate and the Lipschitz $\ell^4$ estimate of the [saddle proof](shift_saddle.md). The same proof applies with these operator and row bounds. Use the inner ball inside the image of the normal chart. Outside that ball but inside the chart, strict convexity gives $e^{-c_H |Y|^2}$ and the Jacobian change is bounded by $\exp(C_H L^2 |Y|^2/\beta)$. This costs $e^{C_H V-c'_H\beta}$ after normalization. The odd term integrates to zero on the inner ball. Taylor's inequality for the exponential and Cauchy–Schwarz give the claimed relative error.

## 4. Exterior of all charts

On the omitted set extract $\exp(-\beta\epsilon_0/2)$ and discard all wrapping faces in the remaining half action. A free $L^4$ cube permits the [triangular Haar estimate](../wilson_filling.md#2-integrating-the-large-fields) with $3V-4L^3+1$ faces. Indeed take the lower three-dimensional slice, build it by the same rule recursively, gauge all joining vertical links to identity, then read the new horizontal links in successive layers from their vertical squares. Each nongauge link occurs in one selected face with all other factors already known. Integrating in reverse order costs at most $C\beta^{-d/2}$ per selected face, by the quadratic minimum and compactness. This proves an exterior bound
$$
     \beta^{-3dV/2}\exp(-c\beta+C V)
$$
since $L^3\log\beta\le C_\epsilon V+\epsilon\beta$ for any fixed $\epsilon>0$. This proof does not divide by an unestimated small probability of remaining in the charts.

