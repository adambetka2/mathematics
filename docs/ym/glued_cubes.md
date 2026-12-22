# Which orientation changes survive on a full spatial lattice?

[Two faces](../quantum/vacuum_balance.md) · [Vacuum equation](response/vacuum.md) · [Energy moments](orientation_moments.md)

Paper calculations for review. We use the actual square faces of a periodic cubic spatial lattice of side $N\ge 12$, with group SU(2). The arguments concern the weak-coupling regime. The earlier Haar calculation varied about the opposite end of the coupling axis. Its saving ratios cannot be inserted into a vacuum Hessian.

## 1. What can still fluctuate when all the face traces are known?

Use the metric with radius two on each link. Write $x_p=\tau(U_p)$ for the half trace and $V=\sum_p(1-x_p)$. Consider either law below at large $s$.

* In continuous time use the ground-state law $d\rho=\psi^2dU$ of $-\Delta+s^2V$.
* In discrete time use the stationary Wilson chain at spatial and temporal coupling $s$, in temporal gauge. Work on the triple of consecutive slices $Z,X,Y$ with $X$ in the middle. Derivatives below act on $X$.

Set $\mathcal F=\sigma(x_p:p\text{ spatial})$, including **every** face in the slice. In discrete time enlarge $\mathcal F$ by both neighboring slices. For a pair of faces sharing an edge, base both holonomies at the same endpoint, orient them along the shared edge and put
$$
 z_{pq}=\tau(U_p U_q^{-1})-x_px_q=u_p\cdot u_q,\qquad
 m_{pq}=1-\tau([U_p,U_q])=2|u_p\times u_q|^2,\quad u_p=\operatorname{Im} U_p .
$$
Changing the endpoint conjugates the pair up to simultaneous inversion. For bent pairs we will instead orient both as **outward faces of their unique cube**. This changes the sign of $z$ and leaves $m$ unchanged. Use this outward convention for all bent coefficients below. Coplanar pairs keep the shared-edge convention.

For real coefficient arrays $a,d$ define
$$
 F=\sum_{p\sim q}(a_{pq}s z_{pq}+d_{pq}s^2 m_{pq}),\qquad
 A=\sum_{p\sim q}(a_{pq}^2+d_{pq}^2)
$$
over unordered distinct pairs. For each cube separately label the six outward faces $i^\sigma$, $1\le i\le3$, $\sigma=\pm1$, with the same $i$ for opposite faces. Exclude from the bent coefficients the following three-dimensional subspace by taking the Euclidean orthogonal complement:
$$
 a_{i^\sigma j^\eta}=t_i\sigma+t_j\eta,\qquad i\ne j. \tag{1}
$$
There is no exclusion for $d$, for coplanar pairs, or for the equal-coefficient sum over the twelve bent pairs of any cube. Different cubes can be weighted arbitrarily.

**Claim.** With this convention there are absolute $c,C,s_0>0$ such that at every $s\ge s_0$, independently of volume and of coefficients,
$$
 \boxed{\quad\mathbb E\operatorname{Var}(F\mid\mathcal F)\ge c A.\quad} \tag{2}
$$
There is in fact a test $W$ with
$$
 \mathbb E[W\mid\mathcal F]=0,\qquad
 \mathbb E WF\ge c A,\qquad
 \mathbb E W^2\le C A,\qquad
 |\mathbb E Wg|^2\le (C A/s)\,\mathbb E|\nabla_X g|^2 . \tag{3}
$$
In the last bound $g$ can be any smooth function. This is an absolute lower bound in coefficient norm. There is no assumption of independence between adjacent cubes. A relative bound in the full variance of every spatial sum would require an additional susceptibility estimate.

## 2. Three directions at one vertex

Write $\varepsilon=s^{-1/2}$ and use rotations of links by $\exp(\varepsilon h/2)$, with $h$ imaginary quaternion. The differential in these scaled variables is $D=\varepsilon\nabla$. Near flat links, in a common local tree gauge, the leading face vectors $n_p=\varepsilon^{-1}\operatorname{Im}U_p$ are ordinary oriented curls of the scaled link displacements divided by two. They are transported to a common frame whenever they are paired. To leading order
$$
 s(1-x_p)=|n_p|^2/2,\qquad s z_{pq}=n_p\cdot n_q,\qquad
 s^2m_{pq}=2|n_p\times n_q|^2 . \tag{4}
$$
These are Taylor limits with all fixed-order derivatives on bounded patches of the scaled coordinates. The logarithm of a link in this chart is $\varepsilon h/2$.

At a vertex $o$, orient its six spokes outwards. Pairs of nonopposite spokes label the twelve incident faces. With all other links fixed the linearized trace differentials, up to signs and a factor $1/2$, are
$$
 h\longmapsto n_{ij}\cdot(h_i-h_j).
$$
The twelve vectors can be assigned independently at a local linearized configuration. Each face has an outer edge private among these twelve faces, and their outer two-link paths are disjoint.

Here is an explicit rank check. Number the three opposite pairs $01,23,45$. Take the vectors parallel to the indicated orthonormal colors, with arbitrary nonzero lengths.

| Red | Blue | Green |
|---|---|---|
| $12,13,14,15$ | $02,03,04,25$ | $05,24,34,35$ |

Each column is a forest, so its four incidence rows are independent. The full rank is twelve. Of eighteen velocities, three are common rotations and three further velocities survive. In particular a red change of spoke 0 **alone** lies in the kernel. Any desired spoke can be relabeled as 0. Rank and a nonzero component of this motion persist on an open set. Section 5 uses an exact smooth tangent field at finite coupling, avoiding singular inversions.

## 3. What the linearized Bianchi identity actually removes

The next calculation concerns all stars together. Suppose at leading order the derivative of (4)'s sum along every trace-preserving star motion vanishes for all local link configurations of full row rank. We show that the only possibilities are (1) with all other coefficients zero.

**Remote edges.** Choose a spoke $e$ and the red test above. A link $l$ outside the twelve star faces leaves their vectors and the test motion unchanged when varied. When a face $p$ contains $e$ and a neighbor $q$ contains $l$, use the incidence signs $\partial_{pe},\partial_{ql}=\pm1$ in the chosen orientations. For the quadratic part the mixed derivative in red at both edges is
$$
 \tfrac14\sum_{p\ni e,\ q\ni l,\ p\sim q}
           \partial_{pe} a_{pq}\partial_{ql}. \tag{5}
$$
Here and below convert any pair coefficients to the orientations used in the formula. Neither link belongs to a face containing the other. The quartic and quadratic tests can be separated by homogeneous scaling of the whole linearized configuration, which keeps the kernel unchanged.

For two coplanar squares take $e,l$ the two outer opposite edges of the rectangle, spaced two lattice units apart. The only possible pair in (5) consists of the two squares. For a cube take $o$ and its antipode and any one spoke of the cube at each. The distant spoke is outside every face of the star at $o$. Only faces of this cube can contribute. Indeed the adjacent panels must contain both edges in their union, whose bounding box already spans all three directions. A bent pair fits in one unit cube, and a planar pair cannot contain those two edges. In the planar test a bent pair cannot span the distance two.

**Quadratic part.** Coplanar coefficients vanish. Put the twelve coefficients of the cube in a symmetric six-by-six matrix $K$ with zeros on the diagonal and between opposite faces. For a corner choose its three incident faces $I=(1^{\sigma_1},2^{\sigma_2},3^{\sigma_3})$, and let $J$ be the opposite triple. A spoke has opposite incidence signs on two of the three outward faces at that corner. The three spoke columns span the zero-sum subspace. Thus all nine tests are exactly
$$
 P K_{I,J} P=0,\qquad P=I_3-\mathbf1\mathbf1^t/3. \tag{6}
$$
A matrix killed by this operation is a row term plus a column term. Its zero diagonal makes it a difference $r_i-r_j$. Skew symmetry for every choice of corner implies $K_{i^\sigma j^\eta}=-K_{i^{-\sigma}j^{-\eta}}$, hence $K_{i^\sigma j^\eta}=b_{ij}\sigma+b_{ji}\eta$. The cyclic sum of the three differences is zero, giving $b_{ij}=b_{ik}$ for distinct $i,j,k$ by comparing independent signs. This gives (1).

The comparison has a small exact matrix. Let $R$ have rows $(1,-1,0),(0,1,-1),(-1,0,1)$. Stack the nine entries of $R K_{I,J}R^t$ for each of the eight sign choices into a map $M$ on the twelve unordered pair coefficients. Its Gram spectrum, with multiplicities, is
$$
 \operatorname{spec}(M^t M)=\{0^{[3]},12^{[1]},20^{[3]},24^{[5]}\}.
$$
For an algebraic check use $R^tR=3P$ and expand each four-entry pair table as $u_{ij}+b_{ij}\sigma+b_{ji}\eta+w_{ij}\sigma\eta$. The input norm squared is four times the sum of all these coefficient squares. The eight-sign sum makes the constant, single-sign and double-sign parts orthogonal. For the constant part the scaled Gram matrix on $(u_{12},u_{13},u_{23})$ has diagonal 20 and off-diagonal $-4$. For each of the three single signs the matrix on its two coefficients has diagonal 12 and off-diagonal $-12$. For each double sign the scalar is 20. This gives the listed eigenvalues. The physical mixed derivatives in (5) carry the extra factor $1/4$ before squaring.

Conversely $\sum_{p\subset\partial C} n_p=0$ at linear order for each cube $C$. Write $t_p=\sigma t_i$ on face $i^\sigma$. Opposite faces have $t_p+t_q=0$. Consequently
$$
 \sum_{p\sim q\text{ on } C}(t_p+t_q)n_p\cdot n_q
 =-\sum_{p\subset\partial C}t_p |n_p|^2 .
$$
These three directions are indistinguishable from trace readings to leading order. The result uses the linear curl only. The exact noncommutative product law has higher terms.

**Quartic part.** Fix a target pair and use the same outer or antipodal edges, choosing $e$ on $p$, $l$ on $q$ away from their shared edge. For a bent pair one can always do this by taking the two edges parallel to the common edge on the far sides of $p$ and $q$, and the antipodal endpoints. Make the face $p$ blue by relabeling the forest table and vary its length. Differentiate the red spoke derivative twice in the remote link, once in red and once in blue. The identity
$$
 \partial_{u_R}\partial_{v_R}\partial_{v_B}
    2(|u|^2|v|^2-(u\cdot v)^2)=-4u_B
$$
shows that the resulting sum is linear in the blue components of the star faces and independent of all remote face values. Varying just the length of $p$ isolates its row. Of the neighbors of $p$ containing $l$, only $q$ can contribute. In the bent case the two cube faces incident to $l$ are $q$ and the face opposite $p$. Thus every $d_{pq}$ is zero. This also explains why the commutator test has no analogue of the three missing quadratic directions.

## 4. A local lower bound for the actual law

The only inputs on the density $e^{-S}$ against product Haar, in the coordinates differentiated, are
$$
 \mathbb E(1-x_p)\le C/s,\qquad \nabla_X^2 S\le Cs\,g . \tag{7}
$$
In discrete time the Hessian is conditional on the neighbors. We record derivations to specify the uniformity.

For the ground state, a product of smooth normalized bumps of radius $s^{-1/2}$ at identity costs at most $Cs$ per link in the kinetic term and $Cs$ per face in the potential term. The lowest state is invariant by positivity and uniqueness, so no projection of this trial is necessary. Translation and axis symmetry give the first bound. Let $L=\log\psi$, and let $X$ now denote any fixed simultaneous left rotation field of unit length. Its flow is isometric with geodesic orbits. Differentiating $\Delta L+|\nabla L|^2=s^2 V-E_0$ twice gives
$$
 (\Delta+2\nabla L\cdot\nabla) X^2L
 =s^2 X^2 V-2|\nabla XL|^2.
$$
At a minimum of $X^2L$ the left side is nonnegative. The geodesic second derivative of each half trace has magnitude at most $(\sum_{e\in p}|X_e|)^2/4$, so $X^2 V\le4$. Since $|\nabla XL|^2\ge(X^2 L)^2$, we get $\nabla^2(-2L)\le 2\sqrt2 s\,g$ in every direction. For the Wilson triple use $S=sV(X)-s X\cdot(Y+Z)$ up to terms independent of $X$. The same product estimate gives (7)'s second inequality.

For clarity, the first inequality for the Wilson triple follows from a temporal gauge partition bound. On a periodic $N^3\times T$ torus, write $n=N^3$ and $Z_T(s)$ for the Haar partition function with nonnegative action. Fix a spanning tree and restrict the remaining $3nT+1$ links to balls of radius $s^{-1/2}$. Conversely fix all temporal links except a seam, and drop every term except the $3n(T-1)$ temporal faces off the seam. Integrating the open chains gives
$$
 -\tfrac32(3nT+1)\log s-CnT\le\log Z_T(s)
 \le-\tfrac32(3n(T-1))\log s+CnT .
$$
Both estimates use the three-dimensional Haar volume element, with the upper integral bounded by $Cs^{-3/2}$. Convexity compares the total mean action at $s$ to $2(\log Z_T(s/2)-\log Z_T(s))/s$. Divide by $nT$ and take $T\to\infty$ at fixed $N,s$. Positivity of the compact transfer gives the vacuum limit for the face expectation. The temporal seam averages a gauge transformation, which fixes the top state. This proves (7) for each spatial orientation by nonnegativity and translations.

Fix a patch of bounded size. Integration by parts gives $\mathbb E|\partial_i S|^2=\mathbb E\partial_i^2 S\le Cs$ in any fixed unit link direction. Thus with probability at least $1/2$, all face defects in a prescribed finite box are at most $C_0/s$ and all scores on its links have magnitude at most $C_0\sqrt s$, increasing $C_0$ by a fixed amount if necessary. A fixed internal tree gauge puts every box link within $C_1\varepsilon$ of identity on this event. Indeed each non-tree circuit is a bounded product of conjugated elementary faces in the box.

Here is a useful consequence. For any nonnegative gauge-invariant local $G$, depending on those box links, there is a uniform $c>0$ such that
$$
 \mathbb E G\ge c\int_{|y|\le1}G((\exp(\varepsilon y_e/2))_e)\,dy . \tag{8}
$$
Average translations on the box links by independent small left rotations uniform in balls of radius $C_2\varepsilon$, where $C_2$ covers the preceding tree bound plus the target chart. For every fixed translation the density at the translated good sample is at least a constant times its original density by Taylor's inequality along the product geodesic and (7). Haar change of variables therefore bounds the mean of the translated $G$ on good samples by a constant times $\mathbb E G$. At each good sample use its tree gauge as a **fixed** change of frame for the translation integral. The balls are invariant under conjugation. The translated links cover the indicated chart with a uniformly bounded below density in the scaled coordinates by the Haar Jacobian. This proves (8) without a configuration-dependent change of variables in the original measure. It is essential that the patch is fixed.

## 5. From rank to a volume-independent estimate

On the six spokes of a star form the twelve-row matrix $J$ with rows $D_o[s(1-x_p)]$. Write
$$
 G=JJ^t,\qquad P_o=\det(G)I-J^t\operatorname{adj}(G)J .
$$
Then $J P_o=0$, and $P_o$ is positive semidefinite by continuity or the singular value decomposition. At full rank it is the kernel projection multiplied by the determinant. This polynomial construction has no division by a small singular value.

Choose a nonnegative smooth cutoff $\chi_o$ in the scaled defects $s(1-x_p)$ of a fixed box containing all faces of all pairs meeting the star, equal to one on the chart in (8) and zero when any of these scaled defects exceeds a fixed constant. Set
$$
 B_o=\chi_o P_o D_o F,\qquad
 I_o=\chi_o (D_oF)^tP_o D_oF .
$$
The field is supported on the spokes even though its coefficients use the box. It annihilates all spatial traces exactly. If $A_o$ is the squared coefficient norm for pairs with a face incident to $o$, then
$$
 |B_o|^2+|D B_o|_{\rm HS}^2\le C A_o .
$$
On this support $\sqrt s\,u_p$ and all its positive-order scaled derivatives are bounded. The same holds for the scaled defects, by the tangent projection for their first derivative. Product rules give the claim.

We detail the passage from the kernel test to coercivity because rank at each finite volume by itself would be insufficient. Apply (8) to $I_o$. Its chart integral is a fixed-size positive quadratic form on local coefficients. It differs by at most $C\varepsilon A_o$ from the form obtained by (4), by Taylor expansion of the finitely many smooth products on the integration ball. If this limiting integral vanishes, its polynomial integrand vanishes identically since it vanishes on an open ball. Wherever the rows have full rank, every kernel velocity kills the leading derivative. Hence each remote test (5) at this star, and each individual quartic coefficient isolated there, vanishes. The arguments of §3 use only the local coefficients in $A_o$. On a fixed finite-dimensional space any linear functional vanishing on the null space is bounded in square by a constant times this quadratic form, by diagonalizing on the orthogonal complement.

Use a bounded list of these tests per star. The coplanar tests see each coplanar coefficient. The cube tests see the nine entries per corner in (6) in a spanning choice of row and column directions. Their common kernel on a cube is (1), so their squares dominate its complementary squared norm by a second fixed-dimensional comparison. The quartic tests see every quartic coefficient. Summing and using $\sum_o A_o\le C A$ yields
$$
 \sum_o \mathbb E I_o\ge c A-C\varepsilon A\ge c' A .
$$
Neither constant involves a smallest eigenvalue on the growing lattice.

Extend each $B_o$ by zero and put $v=\varepsilon\sum_o B_o$. Each link belongs to two stars. Thus $s|v|^2+\|\nabla v\|_{\rm HS}^2\le C A$ pointwise, using the bounded connection coefficients of the product frame. With the negative weighted divergence
$$
 W=-\operatorname{div}v+\langle\nabla_X S,v\rangle
$$
integration by parts gives $\mathbb E WF=\sum_o\mathbb E I_o$ and $\mathbb E[W\mid\mathcal F]=0$ by testing smooth functions of the traces and neighbors, then density. A second integration by parts gives
$$
 \mathbb E W^2=\mathbb E[\operatorname{tr}((\nabla v)^2)
 +\operatorname{Ric}(v,v)+\nabla_X^2 S(v,v)]\le C A.
$$
Cauchy–Schwarz on $\mathbb E Wg=\mathbb E\langle v,\nabla_X g\rangle$ proves (3), and testing $F-\mathbb E[F\mid\mathcal F]$ proves (2).

## 6. Consequences in time

In the Wilson chain any square-integrable function $r$ of the spatial traces can be added to $F$. For $f=F+r$,
$$
 2\langle f,(1-T)f\rangle=\mathbb E(f(X)-f(Y))^2\ge cA,
$$
since $r(X)$ and $f(Y)$ are included in $\mathcal F$. The normalized transfer is positive semidefinite, so the same lower bound holds at every later integer time.

For the continuous Hamiltonian let $K$ be the ground transform of $(-\Delta+s^2V-E_0)/s$. Then $\mathbb E|\nabla g|^2/s=\langle g,Kg\rangle$. Equation (3) and duality give $\langle W,K^{-1}W\rangle\le C A$ on the complement of the constants. The bound $(1-e^{-x})^{-1}\le1+1/x$ and Cauchy–Schwarz now give
$$
 \boxed{\quad\langle f,(1-e^{-tK})f\rangle\ge c\frac{t}{1+t} A,\qquad t>0.\quad}
$$
These statements also apply if $F$ is modified by smooth local cutoffs equal to one with zero derivative on the chart in (8), using the unmodified values where the fields $B_o$ are supported or choosing that support smaller.

A low-energy vector can still have a large projection on the span if its norm is much larger than its coefficient norm, or if it is prepared by positive-time evolution. No step here substitutes the energy of a raw source for a physical threshold. The next [moment calculation](orientation_moments.md) addresses the signed vacuum contribution directly for a class of spatial sums.

## 7. Recovery of the three exceptional directions at cubic order

We can go further by retaining the first noncommuting term. For each cube choose $t=(t_1,t_2,t_3)$, write $t_{i^\sigma}=\sigma t_i$, and define
$$
 L_C(t)=s^{3/2}\left[
 \sum_{p\sim q\text{ on }C}(t_p+t_q) z_{pq}
 +2\sum_{p\subset\partial C}t_p(1-x_p)\right] . \tag{9}
$$
The second term cancels the entire quadratic Taylor polynomial of the first by §3. There are no terms of lower degree. This isolates a cubic reading without altering the space of trace-preserving variations. Equations (2) and (3) and §6 continue to hold after adding $\sum_C L_C(t_C)$ to $F$ and $\sum_C|t_C|^2$ to $A$.

Here is the missing rank calculation. At a corner $o$, take the test spoke $e$ in the $y$ direction. At the antipode take **both** remote spokes $l,r$ in directions $y,z$. The latter two do not enter any face incident to $o$. As in §3, assign the forest and use red motion on $e$ alone. The coefficient of the cubic term can be isolated by homogeneous scaling, between the quadratic and quartic terms. Differentiate its red directional derivative once at $l$ in blue and once at $r$ in green.

Any contributing pair must be bent in this cube because the three links span its bounding box. The face $p$ containing $e$ cannot contain either remote link. Thus $q$ is the unique face containing both remote links, the $x$-normal face at the antipode. Of the faces at $o$ containing $e$, the one normal to $x$ is opposite $q$. Only the one normal to $z$ remains for $p$. There is no single-face contribution. For the selected pair, with outward orientations,
$$
 z_{pq}=x_p x_q-\tau(U_p U_q)
$$
where cancellation of the shared edge gives the perimeter trace. The product of traces has no such third derivative because the first derivative of a trace vanishes at identity. The perimeter uses all three marked links once. Its mixed derivative has magnitude
$$
 |\operatorname{Re}(\mathbf i\mathbf j\mathbf k)|/8=1/8
$$
up to a permutation of the colors and inversions of individual edges. This coefficient is independent of the background linearized link values. Hence the test sees $\pm(t_p+t_q)/8$. Varying the corner and the coordinate labels recovers all twelve sums. Explicitly
$$
 \sum_{i<j}\sum_{\sigma,\eta=\pm1}(\sigma t_i+\eta t_j)^2=8|t|^2 .
$$
Thus the cubic terms are controlled by a fixed finite set of remote tests with no kernel. The scalar triple product here changes sign if two of its colors are exchanged. It vanishes for commuting infinitesimal rotations.

The extension of §5 requires uniform differentiability of (9) in the scaled charts. For any fixed contractible patch, gauge its links to a tree. Every link then has distance to identity bounded by a fixed multiple of $\sum_{p\text{ in patch}}|U_p-1|$. For a gauge-invariant smooth expression vanishing to degree $j-1$ at the identity, its unscaled derivatives of orders $r<j$ in these frames are bounded by $C(\sum_p|U_p-1|)^{j-r}$ by Taylor expansion and compactness. At each sample the chosen gauge is held fixed during differentiation, an isometry, so the bounds transfer to the original frames. Multiplying by $\varepsilon^{-j}$ and differentiating in scaled variables gives bounded derivatives on every cutoff box used above. For (9) use $j=3$. The finite-dimensional comparison now separates degrees two, three and four by polynomial identity. This proves the claimed extension.

As a consequence the lower bound for $F$ with **unrestricted** bent coefficients holds with the squared norm of the component (1) discounted by $1/s$. Indeed decompose the coefficients orthogonally per cube, set $t_C$ in (9) equal to the exceptional parameters divided by $\sqrt s$ and absorb the trace correction in $\mathcal F$. This explains why treating the linearized cancellation as permanent loss would give an incorrect scale.
