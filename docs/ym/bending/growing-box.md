# Allowing the number of spatial sites to grow

16 December 2026 · [Fixed box and notation](weak-box.md) · [Local cost](gauss-cost.md) · [Measurement limits](local-visibility.md) · [Verification](weak-box.md)

**Proposed quantitative extension, for review.** Write $h=b^{-1/2}$ and keep the metric and all other conventions of [the fixed-box argument](weak-box.md). There are absolute constants $c,C>0$ and, for fixed $j$, constants $c_j,C_j>0$ such that, for $N\ge5$ and $N^{84}h\le c_j$,
$$
\boxed{
\begin{aligned}
\left|\frac{E_{\chi,j}}{\kappa}-\sqrt b\,e_N
             -\frac{b^{1/3}}{N}\mu_j\right|
    &\le C_j\frac{b^{1/3}}{N}(N^{84}h)^{1/6},\\
0<\frac{E_{\chi,0}-E_{+,0}}{\kappa}
    &\le \frac C N \exp(-c b^{1/4})\qquad (\chi\ne+) .
\end{aligned}} \tag{1}
$$
In the second line take the smallness constant for $j=0$. In particular the ratio $N(E_{+,1}-E_{+,0})/(\kappa b^{1/3})$ tends to the strictly positive matrix gap whenever $N^{84}/\sqrt b\to0$. The exponent 84 is a conservative bookkeeping choice. **This is a very small box in coupling-dependent units.** Even doubling $N$ requires increasing $b$ by a factor $2^{168}$ to preserve this sufficient condition. There is no estimate as $N\to\infty$ at fixed $b$, and no claim that this is a physical continuum tuning.

Set
$$
R=h^{1/6},\qquad \epsilon=N^7 h^{1/12},\qquad
D=h^{4/3}/N.
$$
Thus $\epsilon^2=N^{14}R$. Work with $P_h$ before dividing by $h^2$. Constants below are independent of $N,h$ for sufficiently small $\epsilon$, with $j$ dependence only in the min–max comparisons. We will allow errors $C_j\epsilon^2 D$ in the low eigenvalues.

## 1. A direct lower bound away from the central orbits

Let $d$ be product geodesic distance to the union of the eight central gauge orbits. For either $s=R$ or $s=\sqrt N/8$, we claim
$$
P_h[u]\ge h(e_N+c s/N^{3/2})\|u\|^2
\quad\text{on support } d\ge s. \tag{2}
$$
It suffices to prove this on the full product, with no gauge restriction.

**Approximate flatness.** If $V\le h(e_N+1)$ then each plaquette holonomy has distance at most $C\sqrt V$ from the identity. After a vertex gauge transformation there is a flat configuration within
$$
C(N^2\sqrt V+ N V^{1/4})\le C N^{7/4}h^{1/4} \tag{3}
$$
in the maximum over links. Here $e_N\le C N^3$ follows from the frequency sum.

To see (3), transport along the coordinate-ordered path from the origin to each representative with coordinates in $[0,N-1]$. Every transformed link is the holonomy of that path, the link and the reverse path from its endpoint. By swapping adjacent perpendicular steps and cancelling inverse steps, it reduces to the identity or to the based straight winding $L_i$ at a wrap. Each swap inserts a conjugated plaquette or its inverse. At most $C N^2$ swaps suffice since the word has length $O(N)$. The same argument bounds the distance of each $[L_i,L_j]$ from identity by $C N^2\sqrt V$. Write $L_i$ as unit quaternions with vector parts $v_i$. The chord length of the commutator from identity is $2|v_i\times v_j|$. If all pairwise cross products have norm at most $a$, either all $|v_i|\le\sqrt a$ and we use the nearest signs, or projection onto the longest axis costs at most $\sqrt a$ in each vector part. In the latter case renormalize each projected quaternion, retaining its scalar component before normalization. The change is $O(\sqrt a)$ and the results commute. Use those three matrices on the respective wrapping links, with all other links identity. This is a flat configuration. The argument uses small $a$, guaranteed here.

**A local square.** Set $F_p=(U_p-I)/\sqrt2$ in unit quaternion coordinates, so $V=|F|^2$. Use a global orthonormal invariant frame on the links and let $L(U)$ be the real matrix of derivatives of $F$. It has bounded operator norm and
$$
\|L(U)-L(U')\|_{\rm op}\le C\max_e\operatorname{dist}(U_e,U'_e).
$$
Every face row contains four smooth local blocks, every column has four faces and the local derivatives are bounded. At a fixed flat configuration $U_*$ take the partial isometry $O$ in the polar decomposition of $L(U_*)$. The vector field $Y$ with frame components $O^\top F$ satisfies $|Y|^2\le V$. The frame has zero divergence, so
$$
\operatorname{div}Y=\operatorname{tr}(O^\top L(U))
\ge e(\phi_*)-C N^3\max_e\operatorname{dist}(U_e,U_{*,e}).
$$
Indeed the trace at $U_*$ is the sum of singular values, precisely the frequency sum in [§1](weak-box.md#1-quantum-cost-along-the-flat-configurations). Completing $\|h\nabla u+Yu\|^2$ yields $P_h[u]\ge h\int (\operatorname{div}Y)|u|^2$. This avoids dividing by a frequency that may be approaching zero.

**Localization.** Cover each link by patches of diameter $\rho=a_0 R/N^5$ for a small absolute $a_0$. Use a smooth square partition of unity with summed squared derivatives $\le C/\rho^2$ on the fixed sphere, obtainable by a bounded-overlap grid in a finite atlas. Multiply the partitions. The total IMS error is $C h^2 N^3/\rho^2$, since all other squared factors sum to one for each differentiated link. No count of the total patches enters.

For each localized test either $V\ge h(e_N+1)$ throughout its support, or take a point satisfying (3) there. Undo its gauge transformation on the comparison flat configuration. The right side of (3) divided by $R/N^5$ is at most $C N^{27/4} h^{1/12}\le C\epsilon$. Thus the entire support lies within $2\rho$ per link of that flat configuration for small enough $\epsilon$. Its central distance is at least $s-C N^{3/2}\rho\ge s/2$. For any flat configuration, $d\le\sqrt N\,|\phi|$ by spreading the residual commuting twist evenly over the $N$ links of each line and placing the fundamental signs on the seams. Hence [the heat trace estimate](weak-box.md#1-quantum-cost-along-the-flat-configurations) gives $e(\phi_*)-e_N\ge c s/N^{3/2}$. The divergence loss is $C N^3\rho\le C a_0 R/N^2$. Choose $a_0$ small first. Finally the IMS error divided by $hR/N^{3/2}$ is $O_{a_0}(N^{29/2}h^{1/2})$, small under our hypothesis. This proves (2).

## 2. A normal slice with controlled metric and volume

The distance between any two central orbits is at least $2\pi\sqrt N$. In a direction where their signs differ, each of $N^2$ disjoint straight lines has holonomies differing by distance $2\pi$. Bi-invariance, the triangle inequality and Cauchy–Schwarz on the $N$ links of each line give the bound. Thus the inner regions below are disjoint.

Near identity use gauge transformations anchored to the identity at one vertex. Their infinitesimal gradient $d_0$ has range the whole orbit tangent at identity and is injective. For anchored Lie algebra fields $v$,
$$
\|v\|_2\le C N^2\|d_0v\|_2 .
$$
Each vertex can be reached in at most $3N$ steps, giving a $C\sqrt N$ bound there before summing over vertices. Parametrize the tube by anchored transformations of $\exp a$ with $a\perp\operatorname{ran}d_0$, $|a|\le 8R$, in the product Euclidean norm. A nearest point on the orbit gives these coordinates within distance $8R$, by perpendicularity of a shortest geodesic.

For injectivity, if two such representatives are related by an anchored transformation $g$, the sum of squared distances between adjacent $g_x$ is $O(R^2)$ by the link equations. Therefore $g_x=\exp v_x$ with $\max |v_x|\le C\sqrt N R$. In log coordinates the change of the links equals $d_0v$ up to an error of norm $\le C(\sqrt N R+R)\|v\|_2$ by Taylor's theorem at each link, using that the change vanishes at $v=0$. Both representatives are perpendicular to the range. Projection then gives $\|d_0v\|_2\le C N^{5/2}R\|d_0v\|_2$, forcing $v=0$. The remaining global conjugation acts on the slice without any division by its orbit volume.

Normalize tangent vectors to the anchored group using the fixed norm $\|d_0v\|_2$. In the product of these coordinates and the normal coordinates, let $T(a)$ be the differential at the identity group element, written in link frames. It is orthogonal at zero. The smooth link formula $g_x(\exp a_e)g_y^{-1}$ and the anchored bound give
$$
\|T(a)-T(0)\|\le C N^2|a|,\qquad
\|\partial_w T(a)\|\le C N^2 |w|.
$$
Thus the chart is nonsingular. The normal block of $T^\top T$ is $I+O(|a|^2)$ by geodesic coordinates and its mixed block is $O(N^2|a|)$. The inverse normal block differs from identity by at most $C N^4|a|^2$. The density relative to anchored Haar times slice Lebesgue is $J(a)=\mathrm{const}\,|\det T(a)|$. Invariance under the anchored action makes it independent of the group coordinate. The trace formula for the log derivative gives $|\nabla\log J|\le C N^5$.

After multiplication by $J^{1/2}$, compare the kinetic form by expanding $\partial u-u\partial\log J/2$ and using Young's inequality with parameter $R^3$. The error from the Euclidean form, in either direction, is bounded by
$$
C h^2\int (N^4|a|^2+R^3)|\nabla u|^2
+ C h^2 N^{10} R^{-3}\|u\|^2 . \tag{4}
$$
The last coefficient is at most $C\epsilon^2 D$. These estimates transport to all central orbits.

## 3. Uniform control of the spatial oscillators

Use the split $a=(z,y)$, $F_h$, $S_h$ and $g_h$ from [the fixed-box proof](weak-box.md#3-keeping-the-spatial-fluctuations). The low and high frequency bounds give
$$
Q_0(y)\ge c N^{-2}|y|^2,\quad e_N\le C N^3,\quad
F_h[v]-h e_N\|v\|^2\ge c N^{-4} F_h[v]\quad(v\perp g_h).
$$
The last difference also dominates $c h\|v\|^2/N$. For every fixed integer $p\ge0$,
$$
\int |y|^{2p} g_h^2\le C_p (h N^4)^p,\qquad
\int |y|^{2p} h^2|\nabla g_h|^2\le C_p hN^3(h N^4)^p . \tag{5}
$$
Diagonalize the oscillator and rescale each coordinate to a standard Gaussian. Each variance is at most $C h N$, the dimension is at most $6N^3$, and the derivative moment at $p=0$ is bounded by the oscillator energy. For the weighted derivative use Cauchy–Schwarz and the Gaussian fourth moment of the linear log derivative.

On $|a|\le 4R$ write the comparison error as a slow part and a fast form $B_z$. The slow kinetic and quartic errors are relatively bounded by $C(N^4 R^2+R^3)$ using (4) and the sinc formula. For the fast comparison cut its coefficient errors off radially at $|y|=4R,8R$, extending by zero outside. The Taylor bounds for the potential in [§3](weak-box.md#3-keeping-the-spatial-fluctuations) have absolute constants. Derivatives of order at least two of the sum of plaquette potentials are bounded multilinear forms in product Euclidean norm, by bounded overlap and Cauchy–Schwarz on two entries, using the supremum for the others. In particular the potential error is bounded by $C(|z|+|y|)|y|^2$. The kinetic error uses the scalar coefficient in (4). These facts imply
$$
\begin{aligned}
|B_z(v,v)| &\le C(N^2R+N^4R^2+R^3) F_h[v],\\
|B_z(g_h,g_h)| &\le C(hN^7 |z|^2+h^2 N^{11}+hN^3R^3),\\
|B_z(g_h,v)| &\le C\left[\sqrt h N^3 |z|+h N^5+
 (N^4R^2+R^3)\sqrt{hN^3}\right] F_h[v]^{1/2}. \tag{6}
\end{aligned}
$$
For the diagonal, the cubic and the term linear in $z$ vanish as before, and the remaining potential is bounded by $C(|z|^2|y|^2+|y|^4)$. Use (5), including $p=1$ for the kinetic error. For the mixed potential use $\||y|v\|\le C N F_h[v]^{1/2}$ and (5) for $p=1,2$.

The coefficient on the first line is $o(N^{-4})$ as $\epsilon\to0$. In the decomposition $u(z,\cdot)=a_0(z)g_h+v$, absorb the mixed term by part of $cN^{-4} F_h[v]$, retaining at least $c'h\|v\|^2/N$. The loss is at most
$$
 C(hN^{10}|z|^2+h^2 N^{14}+h N^{15} R^4)|a_0(z)|^2 .
$$
By (4) of the fixed-box proof and the matrix square bound we have $S_h\ge c h |z|/N^{3/2}$. Thus the $|z|^2$ terms cost a fraction at most $C N^{23/2}R\le C\epsilon^2$ of $S_h$. The other errors, including the scalar in (4), are $\le C\epsilon^2 D$ in units of squared norm. For example $hN^{15}R^4 /D=N^{16}h^{1/3}\le\epsilon^2$. We obtain on the inner supports
$$
 P_h\ge h e_N+(1-C\epsilon^2) S_h+
 c h(1-\Pi)/N-C\epsilon^2 D . \tag{7}
$$

## 4. Lower and upper levels, then splitting

Use one square partition cutting at $d=R,2R$ near the eight orbits with IMS error $C h^2/R^2$. The exterior has excess $c hR/N^{3/2}$ by (2). Combine the inner pieces in a fixed character sector and take the Gaussian projection $J_h$ as in [the min–max argument](weak-box.md#4-comparing-the-eigenvalues-including-the-lower-bound). Equation (7) gives
$$
P_h[u]-h e_N\|u\|^2\ge
 (1-C\epsilon^2)D K[J_hu]+
 \frac{c hR}{N^{3/2}}(\|u\|^2-\|J_hu\|^2)
 -C\epsilon^2 D\|u\|^2 .
$$
The second coefficient divided by $D$ is $c/(\sqrt N R)$. This exceeds $\mu_j$ for small enough $\epsilon$ depending on $j$. Orthogonality to the first $j$ projected singlets gives the lower level bound.

For the upper bound, take the normalized first $j+1$ slow singlets with the fast Gaussian, cutting $|y|$ and $|z|$ separately at $R,2R$. On any unit slow vector $s$ in their span the removed squared norm is $\le C_j\sqrt N h^{1/3}/R$ by the linear potential bound. The Gaussian loss is $\le C h N^4/R^2$ by (5). Both losses are $O_j(\epsilon^2)$. The extra cutoff costs are $O(h^2/R^2)$ in the oscillator and slow quadratic forms by the cutoff identity in the fixed-box proof. The diagonal estimate in (6) holds also on the cut Gaussian. The extra derivative-of-cutoff terms there are bounded by $C h^2 (N^4 R^2+R^3)/R^2$, and the radial cutoff preserves both cancellations. Subtract $h e_N$ before normalizing. This proves an error at most $C_j\epsilon^2 D$ from $D\mu_j$ in the upper bound as well. Undoing $P_h=h^2H_b/\kappa$ gives the first line of (1). For fixed $N$ the error in [WeakBox](weak-box.md) has the same power of $b$.

Now use (2) at the larger radius $s=\sqrt N/8$. The ground energy of $P_h$ is at most $he_N+C D$, so the excess there over the true ground is at least $c h/N$. In the [weighted multiplier argument](weak-box.md#5-why-the-full-gap-is-much-smaller), take radii $s,2s,3s,4s$ and multiplier
$$
 f=\eta(d)\exp\left(\alpha\,(d-2s)_+/\sqrt{Nh}\right),\qquad
 |\eta'|\le C/\sqrt N.
$$
The weighted identity gives $(c-\alpha^2)(h/N)\|f\Psi\|^2\le C h^2/N$ since the cutoff and exponential derivatives have disjoint support. The vacuum probability beyond $3s$ is at most $C h\exp(-c'/\sqrt h)$. The fourfold-radius neighborhoods of different orbits are disjoint by §2. Use their individual distance functions to multiply the vacuum by the appropriate character signs, with transition to zero between $3s$ and $4s$. The squared gradient is $O(1/N)$ and vanishes on all the inner regions. These Lipschitz multipliers are valid form tests even without smooth distance coordinates. Equation (8) of the fixed-box proof gives the second line of (1).

## 5. Signal in the growing boxes

The contraction estimate above gives the same eigenvector compactness after projection and rescaling as in [the fixed-box detector calculation](weak-box.md#6-which-disturbances-actually-survive). In particular $1-\|J_hu\|^2\le C_j\sqrt N R$ on low unit eigenvectors. The projected comparison lives on the **same nine-dimensional space** for every $N$.

On bounded $X$ the constant links still produce $\log L_i=\sqrt2 h^{1/3} X_i\cdot T$ before adding the nonconstant fields. The total distance error along a line is bounded by $C\sqrt N |y|$ by Cauchy–Schwarz and smoothness of the exponential. Under the fast Gaussian the expectation of the square of this error divided by $h^{2/3}$ is at most $C N^5 h^{1/3}=o(1)$ by (5). Thus the scaled log holonomies converge in probability on bounded $X$ after removing seam signs. Group commutator expansion then gives the seven readings in (9) of the fixed-box proof. Bounded continuous functions of the readings converge in mean square against the projected products, by first taking a compact set of slow variables, using boundedness and convergence in probability there, and controlling its complement by strong convergence of the slow eigenvectors. Consequently the centered correlations at the **rescaled** time $t=Ns'/(\kappa b^{1/3})$, for fixed $s'>0$, have limit (10) of that proof. These tests are allowed to wrap around the box and return. They are contractible but do not have bounded support in lattice units. [Local visibility](local-visibility.md) derives an obstruction for measurements on graphs without winding paths, even after equal-time normalization.

## What this does and does not settle

The estimate derives a positive scale for neutral excitation energies in a simultaneous weak-coupling and growing-site limit. A different family of states evades a common positive lower bound in electric units, even along that limit. The calculation does not take the thermodynamic limit first. If $b=B/g_0^4$ the small parameter condition is $N^{84}g_0^2/\sqrt B\ll1$. In particular a hypothetical logarithmic tuning $g_0^2\asymp 1/\log N$ at fixed physical side violates it. The error comparison in (6), the requirement of near-flat configurations and the frequency separation are the places that would have to change. Replacing the coefficient $0.2535$ by a more accurate matrix gap cannot repair that dependence.
