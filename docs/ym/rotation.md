# A single-scale test from the angular action of the stress tensor

16 December 2026 · [The mass argument](construction.md) · [Reflected rows](shear.md) · [The single row](row.md)

**Paper derivation for review.** Rotation of a stress component creates another stress component, with no derivative of its position. The local generator of that rotation is itself a shear integrated over a surrounding sphere. This gives an exact way of replacing one insertion by two. Iterating the identity gives a sufficient one-scale test for the full mass gap in terms of **two signed Wilson arrays**. The test has explicit constants and needs no estimate at a second physical spacing. It uses a more densely populated array than the single time row of (23).

The open dynamical step is to put these two numbers below the threshold at some physical spacing on the prescribed weak-coupling trajectory. The argument assumes the pure-gauge results of [*Continuum Yang–Mills Theory*, November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf), abbreviated CYM, with the same scope as in [Shear §2](shear.md#2-what-the-continuum-theory-supplies). This note does not verify that manuscript.

## 1. One test on the original Wilson measure

Let $T=T^E$ be the total Euclidean stress normalized by the local Ward identities. Write $T(u,v)=u_a v_b T_{ab}$. Use the representatives of weight at most four, with all matching terms, and choose a hypercubic-equivariant linear lift of the stress multiplet by averaging over the finite group. The two types of shear needed are
$$
 O_{ij}=T_{ij},\qquad D_{ij}=(T_{ii}-T_{jj})/2,\qquad i\ne j.
$$
Both are $T(u,v)$ for an orthonormal pair. Permutations and coordinate reflections carry each type through its whole list up to sign.

Fix a dyadic $\ell\ge2$ in reference units. Work on the common dyadic torus sequence of [Shear §1](shear.md#1-the-quantity-to-estimate), with no change of bare parameters or cylinder coefficients. Denote the replication seminorm of CYM (23.9) on side-$\ell$ cells by $z_\ell$. At fixed cutoff $N$ and period $R$, put
$$
 O=z_\ell(\ell^4 O_{41}),\qquad D=z_\ell(\ell^4 D_{41}),\qquad
 A=\sup_{u\perp v,\ |u|=|v|=1}z_\ell(\ell^4 T(u,v)).                \tag{55}
$$
All three refer to **centered** insertions, with site seams. In (55), $O$ and $D$ are numbers. Each is the $(\ell/R)^4$ power of a nonnegative normalized integral with one reflected mark at every cell center. For $D$ the signs are unchanged. For $O$ the reflection signs multiply to $+1$ on the even grid. The individual configuration integrand can have either sign. Absolute values before integration would measure a different quantity.

Define
$$
 \begin{split}
 K&=8^4\,4\pi^2/3,\qquad
 \lambda=\frac{3}{2\pi}\sqrt{13/2},\\
 b_{N,R}(\ell)&=16 K\min\left\{A,\sqrt{\lambda\,O(3O+D)}\right\},\\
 b(\ell)&=\liminf_{R\to\infty}\ \liminf_{N\to\infty} b_{N,R}(\ell).
 \end{split}                                                       \tag{56}
$$
The joint expressions are formed **before** either limit. The period limit uses the same extraction throughout. In particular taking individual lower limits of $O$ and $D$ on unrelated subsequences could give a false test. One can omit the $A$ option completely.

For every phase of this hierarchy the proposed implication is
$$
 \boxed{\quad b(\ell)<1\ \text{at any one such }\ell
                \quad\Longrightarrow\quad m>0 .\quad}              \tag{57}
$$
Here $m$ is the bottom of the positive energy spectrum in the local vacuum sector. In fact for $L_j=2\ell\,8^j$, $j\ge1$, the centered point response and the reflected row quantity of (14) satisfy
$$
 u^\alpha(L_j)\le q^\alpha(L_j)\le K^{-1}b(\ell)^{2^j}.              \tag{58}
$$
The power $2^j=(L_j/(2\ell))^{1/3}$ gives stretched exponential suppression when $b<1$. The last step to a gap uses the translation argument of [Construction](construction.md). Stretched exponential decay of a vacuum two-point function alone would allow a zero spectral edge.

## 2. A rotation produces two shears

Fix orthonormal $p,q,r$ in four dimensions. Let $\omega$ be the unit-speed generator taking $r$ to $p$, $p$ to $-r$ and killing the perpendicular plane. Up to the choice of tensor action sign, $\Sigma_\omega T(r,q)=T(p,q)$. For any exterior word $X$ strictly outside the sphere of radius $s$ about $x$, CYM (3.9), p. 20 and Theorem 4.2, give in the **unselected** continuum hierarchy
$$
 S(T(p,q)(x) X)
 =\pm s^4\int_{S^3} S\left(
       T(n,\omega n)(x+sn)\,T(r,q)(x)\,X\right)\,d\Omega(n).         \tag{59}
$$
Take a radial cutoff tending to the indicator of the ball. The sphere contributes $s^3$ from area and $s$ from the angular vector field. Smoothness at separated points permits the limit. The identity term and the entire trace of the flux drop out since $n\cdot\omega n=0$. The centered child is another shear. Divide the outer child by $|\omega n|$ when nonzero to write it as a unit shear times that factor.

The squared length of the projection of a uniform $n\in S^3$ onto the rotation plane is uniform on $[0,1]$. This follows by normalizing four independent standard Gaussians and taking the ratio of one sum of two squares to the total. Hence
$$
 \int_{S^3}|\omega n|\,d\Omega=2\pi^2\int_0^1\sqrt t\,dt
 =4\pi^2/3 .
$$
For a parent normalized with side $8s$ and children with side $s$, the dimensional cost is $(8s)^4s^4/s^8=8^4$. Thus $K$ in (56) is the cost per binary split, including the angular integral.

Start with any finite set of distinct centers of side-$L_j$ cells of one grid, with a normalized unit shear at each. At each node insert its two children by (59) with radius one eighth of its assigned side. Both children are assigned that radius as their own side. For now these are lengths only. We fit the actual cells in §3. After $j$ generations each root has $2^j$ leaves. A whole subtree of assigned side $a$ stays at distance strictly below $a/7$ from its center by summing $a/8+a/64+\cdots$. The two children are separated by their common assigned side. Thus the current shell never crosses an exterior insertion, including during successive replacements in sibling subtrees. This proves an identity of finite integrals of smooth separated moments at every fixed depth.

**Order of operations.** Expand all the desired insertions in the continuum first. Bound the resulting terminal moments by returning to the approximating Wilson laws for each fixed configuration of leaves. We do not apply a continuum rotation to the microscopic action or to a number of insertions growing with the outer period.

## 3. Fitting the tree without a cost growing with its depth

For a fixed terminal product, first work at a sufficiently large period on a sufficiently fine lattice. Use site seams on every stated dyadic side. We use two properties of the **original** Wilson expectation.

* CYM (23.10) bounds the absolute expectation of one pattern per cell by the product of the cell replication seminorms, allowing identities and arbitrary patterns in the different cells. One can undo the prescribed reflections in choosing the pattern. It also bounds the seminorm of a large-cell product by the product of the occupied subcell seminorms when each factor fits its own subcell. Indeed apply the same bound on the finer grid to the reflected copies of the large cell and take the large-cell root. The fine grid is preserved by reflection across the large seams.
* CYM (23.11) makes the seminorm of translates of a **whole** pattern logarithmically convex in each coordinate while its support fits. To see the midpoint bound, translate the entire replicated array by one lattice step. The two orientations now see shifts of opposite sign. Apply (23.10) and take the replication root. Consequently an interior translate is bounded by the maximum of the two endpoint seminorms. This also holds if one endpoint vanishes.

After applying the first rule to the root cells, take a node with side $8s$ and center at least $2s$ from all its seams. The root has this margin. We want both child centers in **different** side-$s$ subcells, each at least $s/4$ from every subcell seam. The position of a shell point is arbitrary and can be arbitrarily close to a seam before the comparison.

In one coordinate, measure distances in units of $s$ and reflect that axis if needed. The child coordinates are $c,c+\delta$ with $2\le c\le6$ and $0\le\delta\le1$. Bracket their midpoint by consecutive positions of the following kind. Use a single position if already aligned.

| Displacement | Midpoint grid | Position after the common translation |
| --- | --- | --- |
| $\delta<1/2$ | Half-integers | Both centers in one cell, at distance $1/2-\delta/2$ from the closer seam |
| $\delta\ge1/2$ | Integers | The centers straddle a seam, at distance $\delta/2$ from it |

All endpoint midpoints are between $1$ and $7$, so the centers are at least $1/2$ from the outer boundaries. The subtrees add less than $1/7$. The whole translated pattern fits throughout the interpolation. Perform this comparison in all four axes. At least one coordinate of a unit vector has magnitude at least $1/2$, so the children occupy different subcells. Both inherit the required quarter margin, including their other coordinates. Apply the first rule within the parent. Now each subtree has its **own** seminorm and can be moved independently at the next step. There is no factor counting corners because the second rule takes a maximum.

For a fixed finite collection of generic shell directions, all quarter margins here are strict. The only ties to exclude have some $|n_i|=1/2$, a surface-null set. Thus the midpoint comparisons may use lattice translates rounding outwards at the endpoints, with all margins preserved on sufficiently fine meshes. The labels have fixed microscopic radii. One can also choose approximating displacements with even components in lattice steps to align the midpoints exactly. At a terminal cell of side $2\ell$ the allowed coordinate interval $[\ell/2,3\ell/2]$ is bracketed by the two centers of side-$\ell$ cells. Apply both rules once more. A leaf normalized by $(2\ell)^4$ costs at most $16$ times its actual centered seminorm in (55).

The finite-tree estimates pass to the unselected hierarchy at each fixed configuration of generic directions by the separated convergence in [Shear §4](shear.md#4-bounding-both-rows-by-a-sixteen-point-function), including tied coordinate projections. Equivalently, strict margins permit small separated test neighborhoods before taking point values. The finite continuum integrals in (59) only involve such bounds almost everywhere. No uniform mesh threshold in the directions, tree depth or number of roots is needed.

## 4. Paying for the polarizations with two arrays

For the first option of (56), every leaf costs at most $16 A$. The $2^j-1$ internal nodes per root each cost $K$ by §2. For the second option change just the last generation of (59). The aim is to require one coordinate off-diagonal factor in every final pair, even if a diagonal difference is large.

Write $c_i=p_i q_i$ and $a_{ik}=p_iq_k+p_kq_i$ for $i<k$. Then
$$
 \sum_i c_i=0,\qquad \sum_{i<k}a_{ik}^2=1-2\sum_i c_i^2 .
$$
The second equality follows by taking the squared Frobenius norm of the symmetrized tensor. Every $O_{ik}$ is generated by a coordinate rotation acting on another coordinate off-diagonal component, using a third index. Also $T_{ii}-T_{kk}$ is, up to sign, the action of the $ik$ rotation generator on $O_{ik}$. Transfer the positive diagonal coefficients to the negative ones in equal amounts until exhausted. This represents the diagonal part as a sum of such differences with total absolute coefficient $\tfrac12\sum_i |c_i|$. Thus the total absolute cost of writing a parent shear as a sum of rotations of coordinate off-diagonal components is at most
$$
 \sum_{i<k}|a_{ik}|+\tfrac12\sum_i|c_i|
 \le\sqrt{6(1-2w^2)}+w\le\sqrt{13/2},\qquad w^2=\sum_i c_i^2 .     \tag{60}
$$

For a coordinate rotation in the $12$ plane the flux component, up to an overall sign, is
$$
 T(n,\omega n)=
 (n_1^2-n_2^2)O_{12}-2n_1n_2 D_{12}
 +\sum_{k=3,4}(n_1 n_k O_{2k}-n_2 n_k O_{1k}).
$$
The mean of $|n_i n_k|$ for distinct indices on $S^3$ is $1/(2\pi)$ by the uniform squared plane radius and uniform plane angle. The mean of $|n_1^2-n_2^2|$ is $1/\pi$. The seminorm triangle inequality gives an integrated bound of $2\pi(3O+D)$ at spacing $\ell$ for this child. The center costs $O$. Including both leaf normalizations and the last angular cost bounds the last pair by
$$
 8^4\sqrt{13/2}\,16^2 O\,2\pi(3O+D)
 =K\,16^2\lambda O(3O+D).                                         \tag{61}
$$
There are $2^{j-1}$ last pairs per root. Thus either calculation gives a bound for an arbitrary finite collection of $m_0$ occupied root cells,
$$
 \left| S\left(\prod_{\nu=1}^{m_0}
       L_j^4 T(p_\nu,q_\nu)(x_\nu)\right)\right|
 \le \left[K^{-1}b(\ell)^{2^j}\right]^{m_0}.                     \tag{62}
$$
To justify the ordering of estimates, first bound the absolute continuum terminal moment at fixed directions by the iterated lower limit of its nonnegative cutoff bounds from §3. Apply Fatou's inequality, first in the outer period and then at each fixed period in the mesh, to put the angular integrals inside those lower limits as an upper estimate. This is where the integrated cost in (61) can be used without choosing different subsequences for different directions. The two versions of the expansion each bound the same left side. A minimum of two sequences commutes with lower limits.

## 5. From a bound on separated products to a gap

In (62) use the reflected pair of time rows of [Shear §3](shear.md#3-two-rows-control-arbitrary-boundary-states), each with $2n$ marks, and keep $j,n$ fixed during the limits. The result bounds the integral of $Z_n^\alpha$ over the ground characters by the right side with $m_0=4n$. The moments $Z_n^\alpha$ are nonnegative and their $1/(4n)$ roots increase with $n$. If a character violated the root bound at any finite $n$, continuity would give a strict violation by a fixed margin on an open set. That set has positive measure by full support, and the violation would persist there for every larger $n$. Integrating the large powers contradicts (62). This proves the bound for $q^\alpha$ in (58). The transverse reflection estimate (13) gives the bound for $u^\alpha$ between **arbitrary** states.

Heat padding implies $u^\alpha(L')\le (L'/L_j)^4u^\alpha(L_j)$ for $L'\ge L_j$. For $L_j\le L'<L_{j+1}$ this costs at most $8^4$. Thus $b<1$ implies $u^\alpha(L')\to0$ for the whole tail. By (12) and the band argument of [Shear §5](shear.md#5-removing-the-unknown-regularity-constants-from-the-asymptotic-test), the hypothesis of (2) is met at some finite length. This proves (57) conditional on the specified continuum inputs. The bound gives no explicit physical mass value without further short-distance constants.

### A numerical target for the original action

The direct two-array condition can be written
$$
 \boxed{ \liminf_R\liminf_N O(3O+D)
      < \frac1{\lambda(16K)^2}. }                                 \tag{63}
$$
The right side is about $1.10\cdot10^{-12}$. In particular both seminorms less than $5\cdot10^{-7}$ along a common extraction suffice. Conversely, if even one phase is gapless, the two-array product has the stated positive lower floor at **every** admissible dyadic spacing. This deduction does not assert that every gapped phase has small full-array integrals. These are sufficient tests.

One can also upper bound each of $O,D$ separately by its frozen two-box expression (9) with the corresponding mark. The numerator and denominator comparisons in [Shear §4](shear.md#4-bounding-both-rows-by-a-sixteen-point-function) apply to the full array itself, and the diagonal-difference transfer has even reflection parity. A small isolated vacuum two-point function or an isolated crossing for the thinner single row gives no such upper bound.

**What is gained.** The angular identity supplies genuine quadratic amplification with no short-distance constants in the trigger. Its validity is shared with massless theories carrying the same tensor Ward identity. Deciding (63) requires the dynamics of the pure gauge measure.

**Checks.** [The numerical script](../../ym/experiments/rotation_check.py) tests the two bracketing endpoints in 33,410 one-coordinate placements and evaluates (59) using the free scalar derivative covariance at three masses and three shell radii. For rotation taking $e_3$ to $e_1$, central $T_{32}$ and exterior $T_{12}$ at $e_4$, the outward flux divided by the target two-point function is $-1$ to the precision displayed in [the log](../../ym/data/rotation-check.txt). Both quadrature orders agree within $3\cdot10^{-16}$ in these tests. They check geometry and normalization. They supply no evidence that (63) holds in Yang–Mills.
