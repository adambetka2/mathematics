# The part of the cost forced by Gauss's law

16 December 2026 · [Self-interaction](self-interaction.md) · [Vacuum equation](hamiltonian.md) · [Weak-coupling test](weak-box.md) · [Lean inequalities](../../../ym/lean/ym_mass_gap/bending/gauss_cost.lean)

**Paper estimate.** On a cubic SU(2) spatial torus with side $N\ge5$, a gauge-invariant deformation cannot vary on one link without varying its derivatives on other links. At every configuration, with the radius-two link metric, every real smooth invariant $f$ satisfies
$$
\boxed{\sum_{e\ne d}\|\nabla_e\nabla_d f\|_{\rm HS}^2
\ \ge\ \frac7{18}|\nabla f|^2+\frac7{15}\sum_e\|\nabla_e^2 f\|_{\rm HS}^2 .} \tag{1}
$$
The sum is over ordered pairs. No vacuum or coupling occurs in (1). The first term comes from the noncommutativity of color rotations. The sign of a different term, involving how the vacuum changes from link to link, decides how much of this cost remains in the spectrum. Section 3 describes that distinction.

This question is related to [Mondal's weighted orbit curvature approach](https://doi.org/10.1007/JHEP12(2023)191) and [work on gauge-orbit improvements to lattice curvature](https://www.cambridge.org/engage/coe/article-details/6afe4106dde969e144c1da6e). Here we work on the product of links with the actual Hamiltonian ground-state density. We use only two layers of the graph and the symmetry of the Hessian. We make no priority claim.

## 1. Six links at a vertex

Orient all six incident links outward at the chosen vertex, using inversion, an isometry, where needed. At that vertex use the orthonormal frame $X_a(U)=aU$ in each outgoing link with $a$ in the Lie algebra. Denote the six gradient vectors by $h_i$, the Hessian blocks by $H_{ij}$ and $D_i=H_{ii}$. In other frames the norms are unchanged. We have
$$
\sum_i h_i=0,\qquad \sum_j H_{ij}=J_i,\qquad
J_i^\top=-J_i,\qquad \|J_i\|_{\rm HS}^2=|h_i|^2/2 . \tag{2}
$$
Indeed the vector field $Y_a$ of a gauge transformation at the vertex has component $aU_j$ on every outgoing link. Differentiate $df(Y_a)=0$ in direction $bU_i$. For the bi-invariant metric $\nabla_{X_b}X_a=-[b,a]U_i/2$. Consequently $b\cdot J_i a=\langle h_i,[b,a]\rangle/2$. In our normalization the bracket is the three-dimensional vector product. This proves (2). For an abelian group $J_i=0$.

Write $A_{ij}$ for the skew part of the individual $3\times3$ block $H_{ij}$ and $S_{ij}$ for its symmetric part. Symmetry of the total Hessian implies $A_{ji}=-A_{ij}$, a useful constraint lost by bounding one row at a time. We have $A_{ii}=0$ and $\sum_j A_{ij}=J_i$. Expand the nonnegative sum
$$
\sum_{i,j}\left\|A_{ij}-\frac{J_i-J_j}{6}\right\|^2
=\sum_{i,j}\|A_{ij}\|^2-\frac13\sum_i\|J_i\|^2 .
$$
Here $\sum_i J_i=0$ and the inner product is Hilbert–Schmidt. Also $\sum_{j\ne i} S_{ij}=-D_i$, so Cauchy–Schwarz costs a factor of five on these terms. The two parts are orthogonal. Summing over vertices counts each link twice and each ordered pair of distinct incident links once. Therefore
$$
A:=\sum_{e,d\text{ distinct, incident}}\|H_{ed}\|^2
\ge \tfrac13 |\nabla f|^2+\tfrac25\sum_e\|D_e\|^2. \tag{3}
$$
The skew matrix forced by (2) also has a cancellation. Apply the decomposition to the log vacuum $\ell$ and contract the forced part with any invariant gradient $h$ at the same vertex. Then
$$
\sum_{i,j} h_i^\top(J_i(\ell)-J_j(\ell))h_j=0
$$
by $\sum_i h_i=0$. Thus this component costs energy in the Hessian of $f$ while its analogue in the vacuum Hessian makes no contribution to the signed contraction.

## 2. Continuing to the next vertices

Fix one row link $e=(u,v)$. The ten other links incident at $u$ or $v$ reach ten distinct vertices $w$ in a set $B_e$. Each such $w$ has one edge $d(w)$ back to the endpoints. Differentiate the gauge equation at $w$ in the $e$ direction, keeping the row frame fixed. No connection term occurs because $e$ is not incident at $w$. Hence
$$
H_{e,d(w)}O_{d(w),w}=-\sum_{k\ni w,\ k\ne d(w)} H_{ek} O_{k,w},
$$
where each $O$ is an orthogonal change of column frame. The five other links are disjoint from the endpoints of $e$. At most one of them joins two vertices of $B_e$. To see this take $u=0,v=e_1$. The vertices are $-e_1,2e_1,\pm e_2,\pm e_3,e_1\pm e_2,e_1\pm e_3$. The only internal edges join the four matched transverse pairs for every $N\ge5$.

Assign each remaining link $k$ weight $m_k$ equal to its number of endpoints in $B_e$. Then $\sum_{k\ni w,\ k\ne d(w)}m_k\le6$. Weighted Cauchy–Schwarz bounds the squared left side by $6\sum_k\|H_{ek}\|^2/m_k$ over the five terms. Summation over $w$ cancels those multiplicities exactly. Thus $A\le 6 F$ where $F$ sums all ordered disjoint pairs. Combining $A+F\ge7A/6$ with (3) proves (1).

The argument extends with $\|J_i\|^2=C_{\rm ad}|h_i|^2/4$ on a compact simple group with bi-invariant metric and adjoint Casimir $C_{\rm ad}$. The first coefficient in (1) becomes $7C_{\rm ad}/36$. Only the SU(2) normalization is used below.

## 3. What the interacting vacuum can cancel

Write $H/\kappa=-\Delta-bW$ as in [Vacuum geometry](vacuum-geometry.md), $\ell=\log\Psi$, $d\rho=\Psi^2dU$, $A_e=-\Delta_e-2\nabla_e\ell\cdot\nabla_e$, and $A_\rho=\sum_e A_e$. Put $h=\nabla f$ in the following formulas and $Q=\int |h|^2d\rho$. Define the signed response
$$
B(f)=2\int\sum_{e\ne d} h_e^\top (\nabla_e\nabla_d\ell)h_d\,d\rho .
$$
Subtract the integrated one-link Bochner identities, conditioned on all other links, from the full one. This cancels the Ricci and diagonal vacuum terms exactly and gives
$$
\|A_\rho f\|_\rho^2=\sum_e\|A_e f\|_\rho^2+
\int\sum_{e\ne d}\|H_{ed}\|^2d\rho-B(f). \tag{4}
$$
There is a positive lower bound for the first sum at **every** $b$, independent of $N$. To see it fix a geodesic unit invariant field $X$ on one link. Twice differentiating the equation for $\ell$ by this Killing field gives
$$
A_\rho(X^2\ell)=b X^2 W+2|\nabla X\ell|^2.
$$
This uses the commutation of $X$ with the Laplacian and the metric product rule for Killing fields. At a minimum of $X^2\ell$ the left side is nonpositive. Each of four faces contributes at most $1/4$ to $|X^2W|$ in absolute value, and $|\nabla X\ell|^2\ge(X^2\ell)^2$. Hence $\nabla_e^2\ell\ge-\sqrt{|b|/2}\,g_e$ at every configuration. Integrating along the shortest geodesic from a conditional maximum of $\ell$ gives $\operatorname{osc}_e 2\ell\le4\pi^2\sqrt{|b|/2}$ using diameter $2\pi$.

The conditional Poincaré gap is at least the Haar gap $3/4$ times the minimum-to-maximum density ratio, by comparing the energy and the variance minimized over constants. Thus $\|A_e f\|_\rho^2\ge d_b\|\nabla_e f\|_\rho^2$ by conditioning and Cauchy–Schwarz, where $d_b=\tfrac34\exp(-4\pi^2\sqrt{|b|/2})$. Equations (1) and (4) yield
$$
\boxed{\|A_\rho f\|_\rho^2\ge
(7/18+d_b)Q+\tfrac7{15}\int\sum_e\|D_e\|^2d\rho-B(f).} \tag{5}
$$
In particular a normalized eigenfunction $A_\rho f=\lambda f$ with $\lambda>0$ must have $B(f)/Q\ge7/18+d_b-\lambda$. For the seven soft [flux sectors](weak-box.md) this forces an order-one response even as $\lambda$ goes to zero. This quantifies why controlling each conditional link separately misses the obstruction.

The original full Bochner identity gives an alternative all-coupling inequality,
$$
\|A_\rho f\|_\rho^2\ge
\tfrac89 Q + \tfrac{22}{15}\int\sum_e\|D_e\|^2d\rho
-2\int\nabla^2\ell(h,h)d\rho .
$$
The $8/9$ includes $1/2$ from link Ricci curvature. These are sufficient lower estimates. They need not be sharp even at $b=0$, where the actual physical gap is $3\kappa$.

## 4. A target that survives the flux test

For a uniform rate $m>0$ on a chosen invariant sector it would suffice to prove, for example,
$$
 B(f)\le (7/18+d_b-m/\kappa)Q+\tfrac7{15}\int\sum_e\|D_e\|^2d\rho
$$
on the centered smooth functions in that sector. Apply (5) to its eigenfunctions. One can retain the positive remainders in (1) or (4) if needed. No gap or mixing hypothesis was used to prove (1)–(5). The new target still requires bounding the **collective** response, and it can be stronger than a gap. In particular a bound independent of $b$ with $m/\kappa$ fixed in the entire periodic Hilbert space fails the flux test. The vacuum sector on growing boxes is the relevant next case for contractible observables.

[Checks and limits of formalization](weak-box.md)
