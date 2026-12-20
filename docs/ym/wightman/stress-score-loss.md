# A physical score loss of order β on the Wilson torus

[Physical score and pins](stress-physical-score.md) · [Deletion bound, §2](gtg-recoupling.md#2-a-simultaneous-deletion-estimate) · [Stress target](../status.md)

**Paper result for review.** On the isotropic periodic Wilson law the Fisher information lost in going from the first to the second *observable spatial orbit* has order $\beta$ after averaging over the two input pins, uniformly in volume, for every deterministic array of link velocities. The same lower scale holds for the field-dependent direction given by the gradient of one plaquette after normalization in mean square. This removes the exponentially small comparison constant for those tests. Section 5 gives a simultaneous high-probability lower bound for all horizontal directions supported on any one fixed patch. Section 6 proves that only a vanishing fraction of horizontal eigenvalues can be small compared with the coupling. An extended stress predictor can still concentrate in that fraction.

## 1. Statement

Use the notation $X,Y,Z,W,q,q',S_1,S_2,I_1,I_2$ of the physical score calculation. Take a compact connected simple Lie group in a fixed faithful unitary representation with the metric induced by normalized real trace. Use even sides at least six and time period $2T$ with $T\ge4$ and $2T\ge\log(2+\beta)$. For all sufficiently large $\beta$ and every fixed array $b$ in left multiplication coordinates $\dot X_e=b_e X_e$,
$$
 c\beta \sum_e |b_e|^2\le \mathbb E(I_1(b)-I_2(b))
 \le \mathbb E I_1(b)\le C\beta \sum_e |b_e|^2.                 \tag{1}
$$
Constants depend only on the group and embedding. Write $\phi=1-\mathrm{ReTr}(U_p)/d$ for any spatial plaquette, and $b=\sqrt\beta\,\nabla\phi(X)$ on its four links, zero elsewhere. Then $\mathbb E|b|^2\asymp1$ and the middle two expectations in (1) are again between $c\beta$ and $C\beta$. This direction is horizontal by gauge invariance.

The proof uses the deletion estimate only through $\|\operatorname{dist}(U_p,1)\|_r\le C_r/\sqrt\beta$ for every fixed finite $r\ge1$, for temporal and spatial faces. Indeed the deletion estimate bounds $\mathbb E e^{\beta s_p/2}$ and $s$ controls squared distance by compactness, faithfulness and the metric at identity. All norms below are under the original periodic law.

## 2. Transfer two derivatives instead of dividing by the outgoing weight

Let $B$ be the four links of $p$ and write $x=X_B^q$, $y=Y_B$. Conditional on everything except $y$, the unnormalized density is $K(x,y)R(y)$ with
$$
 K=\exp[-\beta\sum_{e\in B}s(x_e^{-1}y_e)] .
$$
Here $R$ includes each touching spatial face at $Y$ once and the outgoing temporal faces on $B$, including $q'$. It does not involve $X,q$. Use product Riemannian volume, equivalent up to a constant to product Haar. Write $D_R V=R^{-1}\operatorname{div}(RV)$ and $D_R^2 A=R^{-1}\operatorname{div}\operatorname{div}(RA)$ with the order dual to the Hessian. Form
$$
 H=\phi(y)-\phi(X)-\beta^{-1}D_R\nabla\phi(y)
       +\tfrac1{2\beta}\Delta\phi(y)
       +\tfrac1{2\beta^2}D_R^2\nabla^2\phi(y).
$$
All occurrences of $\phi(y)$ use the same spatial plaquette. This is a gauge invariant function of $X$ and the observed slice and outgoing data. In particular it uses no incoming time links.

Put $l=\beta^{-1}\log K$, $v=\nabla_y l$. Twice integrating by parts gives, for every variable $J$ independent of $y$ as a function of the link coordinates,
$$
 \mathbb E[JH]=\mathbb E[J E_0],\qquad
 E_0=\phi(y)-\phi(x)+d\phi_y(v)+\tfrac12\nabla^2\phi_y(v,v)
 +\tfrac1{2\beta}\langle\nabla^2\phi_y,g+\nabla_y^2 l\rangle .       \tag{2}
$$
Gauge invariance gives $\phi(x)=\phi(X)$. Near the diagonal, with $w=\exp_y^{-1}x$, $v=w+O(|w|^3)$ since the cost in normal coordinates is even with quadratic term $|w|^2/2$. Also $\nabla_y^2 l=-g+O(|w|)$. Consequently $|E_0|\le C(d(x,y)^3+d(x,y)/\beta)$ globally by compactness. For each fixed finite $r$,
$$
 \|E_0\|_r\le C_r\beta^{-3/2},\qquad \|H\|_r\le C_r\beta^{-1}.       \tag{3}
$$
Indeed $d(x,y)$ uses the incoming face distances. The two spatial costs in $H$ have size $O_r(1/\beta)$, the gradient of the cost has size $O_r(\beta^{-1/2})$, and $\nabla\log R$ has size $O_r(\sqrt\beta)$ by the fixed number of touching faces. Its Hessian is deterministically $O(\beta)$. Expanding both weighted divergences and applying Hölder gives (3). No estimate of an inverse Boltzmann weight enters.

## 3. Pairing with the score on orbits

Fix a unit generator on one edge of $p$, let $D$ differentiate $X$ by left multiplication, let $A=D\phi(X)$ and let $U=D\log\mathrm{density}$ for the entire Wilson law. Then $\|U\|_r\le C_r\sqrt\beta$ by the six faces at that edge. Write $U_j$ for its conditional expectation given $X,W$ and the orbit of slice $j$. Thus $S_1-S_2=U_1-U_2$. Conditional on $X,W,[Y]$, the gauge invariant outgoing data in $H$ and the incoming score $U$ factor. To see this first condition on the array $Y$. The two parts of the bridge are then independent. The outgoing expectation with $X$ held as an explicit parameter is invariant under a gauge rotation of $Y$ by changing outgoing temporal links. Thus $U_1$ can be replaced by $U$ inside $\mathbb E[H U_1]$, including any multiplier depending on $X,W$.

For a smooth coefficient $a(X,W)$ integrate by parts at $X$. Since $DH=-A$,
$$
 \mathbb E[a H(S_1-S_2)]
 =\mathbb E[a A]-\mathbb E[H(Da+aU_2)]
 =\mathbb E[a A]-\mathbb E[E_0(Da+aU_2)].                  \tag{4}
$$
The second equality uses (2) since $U_2$ only uses $X,W,[Z]$. This step would fail with $U_1$ in the last expectation.

Choose $a=A$. Then $\|A\|_4=O(\beta^{-1/2})$, $DA$ is bounded, and $\|U_2\|_4=O(\sqrt\beta)$ by conditional Jensen. The last term of (4) is $O(\beta^{-3/2})$. Meanwhile $\mathbb E A^2\ge c/\beta$ since $\mathbb E DA\to1$ by plaquette concentration and the unit metric at identity, and $\mathbb E DA=-\mathbb E AU$. The same Hessian statement holds for an inversely traversed edge since the transported generator has unit norm. Therefore
$$
 c/\beta\le\mathbb E[A H(S_1-S_2)]
 \le C\beta^{-3/2}\|S_1-S_2\|_2.
$$
This proves the single direction lower bound. Conditional Jensen applied to $U$ gives the upper bound. For edges with distinct starting vertices, a gauge rotation at one source averages its generator to zero and fixes the other in left multiplication coordinates. Distinct outgoing edges can share their starting vertex. In this case the rotation acts on both generators. The quadratic form $\|x+y\|^2$ is invariant under these simultaneous rotations, positive on either nonzero coordinate alone, and zero on $(x,-x)$. Thus this symmetry argument leaves the joint lower bound in (1) open.

[ScoreLoss.shared_vertex](../../../ym/lean/ym_mass_gap/quantum_rigidity/score_loss.lean) checks the counterexample. In the same file `vertex` gives a sufficient replacement. For $N$ directions at a source, construct tests whose diagonal pairings are at least $d>0$, whose off-diagonal pairings have absolute value at most $d/(2N)$, and whose summed squared norms are at most $L$. The joint lower coefficient is then $d^2/(4L)$. Establishing these tests and the required scaling for the Wilson law remains open. Run `./verify.sh ym-score-loss`.

Finally sum (4) with $a=\sqrt\beta A$ over the four edges and an orthonormal Lie basis. The main terms have the same sign and the error is $O(\beta^{-1})$. Cauchy with $\|H\|_2$ now gives the lower bound for the field-dependent plaquette gradient. The upper bound follows from Hölder on the fixed list of products $\sqrt\beta A S_1$. This argument uses gauge invariance of the *whole* gradient and needs no averaging of adapted coefficients.

## 4. Which forms of flexibility remain?

For arbitrary smooth $b(X,W)$ the same test gives a constraint. Write $U_2$ now for the vector of all projected scores and let $J_b=\operatorname{div}_X b+b\cdot U_2$. Then
$$
 |\mathbb E\, d\phi_X(b)|\le
 C\beta^{-1}\sqrt{\mathbb E(I_1(b)-I_2(b))}
 +C\beta^{-3/2}\|J_b\|_2.
$$
Only the first term measures information lost on the physical orbit. The second can grow for highly varying or extended fields. The averaged identity (1) cannot simply be conditioned on $b$ even on one slice, since vertical fields have zero score. An adapted horizontal direction might have tiny pairing with every fixed plaquette. The stress problem requires control of collective directions and a loss in physical time. Neither follows from this one-link-time calculation.

## 5. A simultaneous bound for adapted horizontal fields on a fixed patch

In fact fix any finite set $P$ of spatial edges in the infinite cubic lattice, embedded in a sufficiently large torus. For each $\epsilon>0$ there is $c(P,\epsilon)>0$ such that with pin probability at least $1-\epsilon$, simultaneously for every $b$ supported on $P$ and perpendicular to the infinitesimal spatial gauge orbit at $X$,
$$
             I_1(b)-I_2(b)\ge c(P,\epsilon)\,\beta\,|b|^2.         \tag{5}
$$
This holds for all sufficiently large $\beta$. The pin event can depend on the patch. Velocities may be chosen after observing both pins. All sizes in this statement are in lattice links.

**Conditional pairing.** Take any fixed contractible closed walk based in a fixed box and replace $\phi$ by the Wilson cost of that walk. Use the distinct edges of the walk as $B$, including repeated edges only once. The proof of (2) and (3) still applies. In a tree gauge in that box, the distance of each link from identity is bounded by a fixed sum of plaquette distances, by filling its tree loop with faces. Thus each link has distance $O_{L^r}(\beta^{-1/2})$, and the loop cost and its gradient have the required estimates. All constants here can depend on the walk.

For a coordinate derivative $D$ on $P$, (4) and a second integration by parts on the residual give
$$
 \mathbb E[H(S_1-S_2)\mid X,W]
 =D\phi(X)+\mathbb E[D E_0+E_0(U-U_2)\mid X,W].               \tag{6}
$$
Indeed this holds against every smooth pin multiplier, which suffices by density. The residual on the right is $O_{L^2}(\beta^{-1})$. For the derivative, the smooth Taylor remainder vanishes to order three on the diagonal, so its first derivative is bounded by $C d(x,y)^2$. The Hessian correction has derivative bounded by $C/\beta$. Use (3) and Hölder on the other term. In particular there is no derivative of the chosen field in the error. For any fixed finite list of walks the vector errors restricted to $P$ are simultaneously $o_{\Pr}(\beta^{-1/2})$. Also $\beta^2\mathbb E[H^2\mid X,W]$ is bounded in probability by (3).

**An independent set of color tests.** Fix a root, and for every elementary square $p$ touching $P$ let $U_p$ now denote the walk from the root to the square, around it and back. Build $d_G=\dim G$ auxiliary based walks $V_j$ outside the patch except for their stems. Each visits its own remote elementary square along a stem and returns. Choose one edge per remote square traversed exactly once, off every stem and every local walk, with no face containing two chosen edges. This is possible by spacing the auxiliary squares along a line beyond the patch. Stems may run through $P$. Write $v_j=\log V_j$ on the event that the walks lie in a fixed normal ball.

For any tolerance choose $M$ so all these logs have norm at most $M/\sqrt\beta$ except on an event of that tolerance, by the face bounds. The matrix with columns $\sqrt\beta v_j$ has least singular value bounded away from zero in probability, in the sense that the probability of falling below $a$ can be made arbitrarily small by choosing $a>0$ small and $\beta$ large. To verify this, condition on everything except the chosen edges. Each single-edge density is bounded by $C\beta^{d_G/2}$ relative to Haar. At its maximum the log density has zero derivative and Hessian norm at most $C\beta$, so the ball of radius $\beta^{-1/2}$ gives this bound by normalization. The conditional law factors. Left and right translations or inversion preserve Haar. Thus on the bounded scaled log box the joint density is uniformly bounded relative to Lebesgue measure. The singular matrices form the zero set of a nonzero polynomial, of measure zero. Continuity from above on this bounded box proves the claim. No independence of different pins is assumed.

**Recovering the curl.** Take the tests $s(U_p V_j)-s(U_p)-s(V_j)$ by linearity in (6). In the tree gauge fix the gauge rotation at the configuration being tested and rotate velocities with it, without differentiating that choice. Denote the rotated array by $b'$. On the event all links in the fixed box are within $M'/\sqrt\beta$ of identity, the derivative of each test is
$$
     \langle (d b')_p,v_j\rangle+O_{P,M'}(\beta^{-1})|b|.
$$
Here $d$ is ordinary oriented lattice curl. Indeed the bilinear Taylor term of $s(e^u e^v)-s(e^u)-s(e^v)$ is $\langle u,v\rangle$ and the gradient of its remainder is quadratic. At identity the derivative of the first log is the signed edge sum on the square, since the stem cancels. For the second log that sum is zero since the remote square misses $P$. Smoothness gives errors $O(\beta^{-1/2})|b|$ in both log derivatives. This includes the effect of the shared stems.

Horizontality implies $|d^* b'|\le C_{P,M'}\beta^{-1/2}|b|$ for ordinary vertex divergence, since each transported incoming term differs from its untransported value by this order. On arrays supported in $P$,
$$
 |d b'|^2+|d^* b'|^2\ge c_P |b'|^2.
$$
Extend by zero on the infinite lattice. The left side equals the sum of squared forward differences of every component in every direction by expanding and commuting differences. Its kernel on finite support is zero, so compactness of the finite-dimensional unit sphere gives the estimate. On a box of side $l$ one can take a constant of order $l^{-2}$ by telescoping in one coordinate. This does not control the other constants as $l$ grows.

Combining the singular value and curl estimates, the Euclidean norm of the list of directional derivatives is at least $c\beta^{-1/2}|b|$ on a set of arbitrarily high probability. The simultaneous errors of (6) can be absorbed there after decreasing the event by arbitrarily small probability. Conditional Cauchy applied to each combined test and summed gives (5), using the bound in probability on the sum of conditional second moments. All choices of high-probability events use a finite union bound before choosing $\beta$. Although the tree-gauge calculation uses the original array, its conclusions about the tests and the horizontal subspace are gauge invariant.

**Consequence for an extended direction.** By the score triangle inequality on this event, for horizontal $b_0$ supported on $P$ and any $b_1$,
$$
 \sqrt{c\beta}\,|b_0|\le \sqrt{I_1(b_0+b_1)-I_2(b_0+b_1)}
                                  +\sqrt{I_1(b_1)-I_2(b_1)} .
$$
Thus a low-loss extended direction must pay for its local part elsewhere, or avoid a local horizontal decomposition. There is no additivity of these losses for many patches. A physical box contains a diverging number of edges. Neither a uniform bound for all patches at once nor control of their signed cross terms follows here.

## Check

Run [stress_score_loss.py](../../../ym/experiments/stress_score_loss.py). It integrates (2) directly for one quaternion with $K=e^{\beta x\cdot y}$, $R=e^{r\beta y_0}$ and $\phi(y)=1-y_0$, allowing a tilt of the incoming axis. This checks signs and factors of the two integrations by parts. It does not test the many-link conditional estimate or simulate four-dimensional Yang–Mills.

## 6. How many collective directions can evade the local estimate?

There is a volume-uniform consequence even with completely coherent errors. Let $V$ be the number of spatial sites and $d_G=\dim G$. For every $0<\eta<1$ there is $a_\eta>0$ such that at sufficiently large $\beta$ and sufficiently large spatial sides, with probability at least $1-\eta$ over the pins,
$$
 \#\{\text{eigenvalues of } I_1-I_2\text{ on the horizontal space below }a_\eta\beta\}
                   \le \eta V .                                  \tag{7}
$$
The eigenvalues are of the quadratic form relative to the product link metric. This result counts multiplicities. It does not bound the smallest eigenvalue. The proof uses two trace estimates so it does not pay for the number of distant pairs.

**Step 1. A large subspace for the local derivative map.** Tile with cubes each containing an inner cube of $l^3$ sites and a collar of constant width depending on the group. Leave any incomplete cubes unused. Include only edges internal to each inner cube in the trial velocity subspace. Take the loop tests above for the plaquettes incident to these edges. Inside each tile choose the auxiliary squares in the collar, disjoint from the incident plaquettes, with isolated chosen edges as above. The paths can all stay in the tile. There are $O_l(V)$ tests, indexed by $i$. Use the actual signed combinations of the three tests per row. Write $A$ for the matrix of derivatives on **all** spatial edges, $A_{ij}=D_j\phi_i(X)$, where $j$ includes a Lie basis index.

In tree gauge take the ordinary divergence-free arrays internal to the inner cube, then rotate back. The dimension per tile is
$$
 d_G(3(l-1)l^2-l^3+1)
$$
by connectedness. The curl and auxiliary frame argument of §5, now with ordinary divergence exactly zero, gives $|Ab|\ge s_l |b|/\sqrt\beta$ on this subspace for a good tile, with $s_l>0$ depending also on the chosen failure tolerance. No conditional score error is used here. Take $l$ large enough and the spatial sides large enough that keeping all tiles would yield dimension at least $(2d_G-\eta/8)V$. Choose the individual failure probability so small that by expectation and Markov the dimension lost on failed tiles is at most $\eta V/8$ except with probability $\eta/4$. The surviving direct sum has dimension at least $(2d_G-\eta/4)V$ and the same bound on $A$ because the walks in distinct tiles are disjoint. No independence of tile events is necessary.

**Step 2. Bound the total error in singular values.** Use conditional second moments given the pins, denoted by brackets. Put $S=S_1-S_2$ as a column of scores, $H$ and $E_0$ as columns of the combined trials and residuals. Write
$$
 B=\langle H S^\top\rangle=A+E,
 \qquad E=\langle D E_0\rangle+\langle E_0(U-U_2)^\top\rangle .
$$
Here $D E_0$ is the rectangular Jacobian. Every row of this Jacobian has bounded support depending only on the tile, so $\mathbb E\|\langle D E_0\rangle\|_{\rm HS}^2\le C_l V/\beta^2$. Multiplying its Hilbert–Schmidt norm by the square root of the column count bounds its nuclear norm. For the other matrix use the nuclear norm of an outer product, then Cauchy. By (3) and conditional projection,
$$
 \mathbb E\|E\|_*\le C_l V/\beta+
   (\mathbb E|E_0|^2\,\mathbb E|U-U_2|^2)^{1/2}
 \le C'_l V/\beta,\qquad
 \mathbb E|H|^2\le C_l V/\beta^2 .
$$
Except on pin events of total probability at most $\eta/2$, both $\|E\|_*\le C_{l,\eta}V/\beta$ and $\langle |H|^2\rangle\le C_{l,\eta}V/\beta^2$. Remove the right singular vectors of $E$ above $s_l/(2\sqrt\beta)$ by intersecting with their orthogonal complement. This costs at most $2C_{l,\eta}V/(s_l\sqrt\beta)\le\eta V/4$ dimensions at large $\beta$. We have obtained a subspace of dimension at least $(2d_G-\eta/2)V$ on which
$$
                   |Bb|\ge s_l|b|/(2\sqrt\beta).
$$

**Step 3. Count small directions.** Intersect this last subspace with the spectral subspace of $\langle SS^\top\rangle$ below $a\beta$, including all vertical directions. For any orthonormal basis $b_j$ of the intersection, the linear map $z\mapsto S\cdot z$ into conditional $L^2$ restricted to the intersection has squared operator norm at most $a\beta$. Apply its adjoint to every component of $H$. If the intersection has dimension $k$,
$$
 k\,s_l^2/(4\beta)\le\sum_j |B b_j|^2
       \le a\beta\langle|H|^2\rangle\le a C_{l,\eta} V/\beta .
$$
Choose $a>0$ so $k\le\eta V/4$. Thus the full low subspace has dimension at most $(d_G+3\eta/4)V$. The vertical subspace has dimension at least $d_G(V-1)$ because a stabilizer is determined by its value at one vertex. It lies in the kernel. Subtraction gives (7) for sufficiently large $V$.

The order of choices is important. The tile and all tolerance constants are fixed before increasing the coupling and volume. The estimate permits a bounded number of soft collective modes in every physical box, or even a diverging number of zero density. The stress predictor could have all its weight there. In particular (7) is not a trace estimate on the physical Hilbert space of the transfer operator.
