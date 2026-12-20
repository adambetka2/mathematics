# The covariant curl on a fluctuating four-dimensional field

[Finite reconstruction](shift-reconstruction.md) · [Surface volume](shift-volume.md) · [Color transport](shift-color.md) · [Fluctuating walls](shift-walls.md) · [Continuum gap test](shift-edge.md) · [Gauge tensor geometry](../rigidity/gauge-tensor-geometry.md)

We treat link variations in the adjoint of any compact connected simple matrix group. In four dimensions the square of the covariant exterior derivative on one-forms gives a square matrix **at each site**. This yields a local left inverse of the curl almost surely on the Wilson ensemble. It also gives an exponential estimate for the inverse of the full covariant Hodge Laplacian on one-forms without a mass term. This operator includes the squared differential of the actual plaquette map. The last section separates the second derivative of that map in the interacting action.

## 1. Statement

Use the periodic Wilson ensemble on $(\mathbb Z/L)^4$ with **common** inverse coupling $\beta\ge0$, $B=1+\beta$. Write $R_i(x)=\operatorname{Ad}_{U_i(x)}$ on the Lie algebra, with its bi-invariant inner product. On complexifying allow multiplication by a fixed scalar flat connection $z_i(x)$, and put $T_i v(x)=z_i(x)R_i(x)v(x+\hat i)$. Write $b_i=T_i-I$. For a $k$-form $h$, stored at the initial vertex of a positive coordinate cell, use
$$
 (d_k h)_{i_0\ldots i_k}
    =\sum_{j=0}^k(-1)^j b_{i_j} h_{i_0\ldots\widehat i_j\ldots i_k}
    \quad(i_0<\cdots<i_k).
$$
The Hodge operator on one-forms and its energy are
$$
 H_U=d_1^*d_1+d_0d_0^*,\qquad
 Q_U(h)=\|d_1h\|_2^2+\|d_0^*h\|_2^2.
$$
This is a positive operator. We do not assume $d_{k+1}d_k=0$. In fact it is **failure** of that identity that supplies the estimate.

There is an almost sure local inverse on the range
$$
 h(z-\hat i,i)=\left[F_z^{-1}(d_2 d_1 h)_{\rm in}(z)\right]_i .
 \tag{1}
$$
The blocks $F_z$ below use only a fixed neighborhood of $z$. For every fixed finite $p\ge1$ and $L\ge L_0(p)$ with $L\ge\log(2+\beta)$,
$$
 \boxed{\quad
 \left\|\sup_{\mu\ge0,\ z\ {\rm flat}}
    \|(H_U+\mu I)^{-1}(x,y)\|\right\|_{L^p}
 \le C_p B e^{-c_p\,\operatorname{dist}(x,y)/\sqrt B} .
 \quad}
 \tag{2}
$$
Inside the supremum $z$ denotes the scalar connection, distinguished from the site index in (1). We use $x,y$ for the starting sites of the four link components of the matrix element. The constants are independent of volume and coupling. The inverse in (2) exists almost surely for all those twists simultaneously. There is also a version for the actual published blocked fields below.

## 2. An exact identity at the tip of a cube

Group the four positive links **ending** at the same vertex $v$ into $h_{\rm in}(v)=(h_i(v-\hat i))_i$. Likewise use the four three-cells ending there. Direct expansion gives
$$
 (d_2 d_1 h)_{ijk}(x)
 =[T_i,T_j]h_k(x)-[T_i,T_k]h_j(x)+[T_j,T_k]h_i(x).
$$
For $x=v-\hat i-\hat j-\hat k$ the first summand has as coefficient of $h_k(v-\hat k)$ the matrix
$$
 R_i(x)R_j(x+\hat i)-R_j(x)R_i(x+\hat j)
$$
at trivial scalar phase. This gives
$$
 (d_2d_1 h)_{\rm in}(v)=F_v(U)h_{\rm in}(v).
 \tag{3}
$$
The other two entries in that row have the same formula with the corresponding signs. A flat scalar connection changes $F_v$ by left and right diagonal unitaries since the patch is contractible. A vertex gauge change also acts by orthogonal transformations on input and output blocks. Thus the singular values are gauge invariant and independent of the phases.

Let $d=\dim G$, $D=4d$ and $p_v(U)=\det F_v(U)$ in real color at trivial phase. It is an analytic function of the finitely many link variables of the unit four-cube ending at $v$. We exhibit a direction at the identity with nonzero derivative of order $D$.

Use the compact [principal three-dimensional subalgebra](https://doi.org/10.2307/2372999). We recall the needed property. Take a positive root system in the complexified simple algebra. Let $h$ be the sum of the positive coroots. Every simple root takes value two on $h$, by its reflection permuting the other positive coroots. In simple coroot coordinates write $h=\sum c_i h_i$ with $c_i>0$. Choose simple-root generators $e_i,f_i$ with $[e_i,f_j]=\delta_{ij} h_i$ and compact conjugation interchanging $e_i$ and $-f_i$. Then $e=\sum\sqrt{c_i}e_i$, $f=\sum\sqrt{c_i} f_i$ give $[e,f]=h$. The three compact elements
$$
 X_1=(e-f)/2,\qquad X_2=\mathrm i(e+f)/2,\qquad X_3=\mathrm i h/2
$$
have cyclic brackets $[X_1,X_2]=X_3$. Their common centralizer in the Lie algebra is zero: centralizing $h$ puts one in the Cartan subalgebra by regularity, and centralizing $e$ annihilates every simple root on that element.

Let $J_a$ be the real skew four-by-four matrices of left multiplication by the three imaginary quaternion units on $\mathbb H$, so $J_aJ_b=-\delta_{ab}I+\sum_c\epsilon_{abc}J_c$. Choose constant two-form $Y$ with Hodge dual the skew array $\sum_a J_a X_a$ in the four coordinate directions. On the patch choose the linear potentials $u_j(x)=\sum_{i<j}x_iY_{ij}$ in local coordinates and $U_j(x)=\exp(tu_j(x))$. At first order the commutator coefficient in (3) is $t\operatorname{ad}Y_{ij}$. Identifying three-forms with one-forms by the Hodge star, the linearization of $F_v$ is, up to an overall sign,
$$
 A=\sum_a J_a\otimes\operatorname{ad} X_a,\qquad
 A^2=-I\otimes\sum_a(\operatorname{ad} X_a)^2+A .
$$
Thus $A$ has zero kernel by skew-adjointness of the three color generators and the centralizer property. The determinant along the path has a nonzero $t^D$ coefficient. The same assertion holds at every flat patch by gauge equivalence, using suitably translated Lie directions. Since $G$ is connected, $p_v$ is not identically zero on any open set. This proves almost sure invertibility under any law with a density, and (1) follows.

For later use put $s_v=s_{\min}(F_v)$. By (3), bounded incidence and unitarity, also locally,
$$
 \sum_{v\in A_0}s_v^2|h_{\rm in}(v)|^2
      \le C\sum_{f\text{ within bounded distance of }A_0}|(d_1h)_f|^2
 \tag{4}
$$
for any set of sites $A_0$. There is no assumption on dependence of $h$ on the gauge field.

## 3. Quantitative transversality

There are constants $\alpha>0$ and $C$ such that at any $k$ specified vertices with disjoint unit patches, for $0<\delta\le1$,
$$
 \boxed{\quad
 \Pr\{s_v\le\delta/\sqrt B\ \text{at all $k$ vertices}\}
       \le (C\delta^\alpha)^k .
 \quad}
 \tag{5}
$$
We give first a weaker conditional version which also works for general noise laws. Let $m\ge D$ be a fixed integer such that near every patch configuration some derivative of $p_v$ of order $0\le j\le m$ in a single left-increment direction is bounded away from zero. Such a finite order and finitely many directions suffice. Indeed in exponential coordinates analytic uniqueness gives a nonzero homogeneous Taylor term, and one tests it on a line. Use continuity and a finite cover of the compact patch space. The lines here are in a product of Lie algebras with one entry per edge. A directional derivative along $e^{tX}U$ is tested using that same $X$ on every point of the line.

Suppose the conditional log density of a patch given its exterior has second derivatives along the chosen lines bounded below by $-C B$. This is automatic for Wilson by bounded incidence. For the event $|p_v|\le u$ in a small set of the cover, use the two-sign Haar averaging argument of [the color calculation](shift-color.md#2-a-local-estimate-uniform-in-all-exterior-data), now averaging a scalar parameter on $[-t,t]$, $t=c/\sqrt B$. Keep a smaller neighborhood with closure inside the derivative neighborhood and take $c$ small enough that any orbit segment meeting the smaller one remains in the larger one for the full averaging interval. In the changed integral the fraction of line parameters with $|p_v|\le u$ in the smaller set is at most
$$
 C\min(1,u^{1/j}/t)\qquad(j\ge1).
$$
Indeed a subset of length $l$ contains $j+1$ points separated by at least $l/(2j+2)$, so the divided difference and the derivative lower bound give $l\le C u^{1/j}$. For $j=0$ the small sublevel set is empty. Summing the finitely many estimates gives
$$
 \Pr(|p_v|\le u\mid\text{exterior})\le C\min(1,\sqrt B\,u^{1/m})
 \tag{6}
$$
with constants adjusted for $u\ge1$. Since all singular values are bounded, this gives a conditional bound $C\delta^{1/m}$ at $s_v\le\delta B^{-m/2}$.

To get the sharper scale for Wilson, use that near flat patches we can always take $j=D$ by section 2. On any patch with plaquette chords $\le K/\sqrt B$ we have $\|F_v\|\le C K/\sqrt B$ by its entries. If $K/\sqrt B$ is below a fixed small constant the patch is in the above flat neighborhoods by compactness, since a flat cube is a gauge transform of identity. On this event $s_v\le\delta/\sqrt B$ implies
$$
 |p_v|\le C\delta K^{D-1} B^{-D/2}.
$$
The conditional probability **of the intersection** is at most $C(\delta K^{D-1})^{1/D}$ by the order-$D$ estimate, uniformly in the exterior.

Choose $K=\delta^{-1/(2m)}$. When $K/\sqrt B$ exceeds the small constant, use (6) on the original event, giving $C\delta^{1/m}B^{(m-1)/(2m)}\le C'\delta^{1/(2m)}$. Otherwise split into the event just estimated and a patch with a face chord $>K/\sqrt B$. The latter has probability at most $C'e^{-c'K^2}$, and for $l$ specified disjoint such patches at most $(C'e^{-c'K^2})^l$, by [the periodic exponential moment estimate (6)](shift-walls.md#3-periodic-fields-at-the-given-couplings) applied to their union. It uses only the number of marked faces, and $\beta/B$ is bounded below in this case. For a specified split into small and large patches apply the conditional estimates to the former successively, retaining the indicators of the other patches since they use disjoint links. Then use the exponential bound on the latter. Sum over the splits. The displayed choice of $K$ proves (5), for example after decreasing $\alpha$ to $1/(2m)$.


## 4. All inverse moments at an endpoint

A single inverse $F_v^{-1}$ in (1) is not asserted to have all moments. We use both first-order equations to transfer evaluation to several alternative time slices. For every $p<\infty$ there are finite random variables $A_x$ with
$$
 |h(x)|^2\le A_x Q_U(h),\qquad \|A_x\|_{L^p}\le C_p B
 \tag{7}
$$
simultaneously for all $h$ and all flat twists. Here $h(x)$ denotes all four outgoing components.

For clarity, let time be coordinate four. Data at a time layer consist of its spatial links and the time links **entering** that layer. In the equation
$$
 (d_0^*h)(x)=\sum_i \big((T_i^*h_i)(x)-h_i(x)\big)
$$
these data determine the outgoing time link up to the displayed residual. The equations
$$
 b_4 h_i=b_i h_4-(d_1 h)_{i4}\qquad (i<4)
$$
then determine the spatial data at the next layer. All coefficients are sums or products of boundedly many unitary transports. Iterating $l$ times and including the last divergence equation gives
$$
 |h(x)|^2\le C_l\left(Q_U(h)+\sum_{v\in S_l(x)} |h_{\rm in}(v)|^2\right),
$$
where $S_l(x)$ is a finite patch in the time layer $x_4-l$, of spatial radius at most $C(l+1)$. Use (4) on that layer. For $l=3,6,\ldots,3J$ the unit patches at sites in different layers are disjoint, if $L>3J+4$. Thus one can use
$$
 A_x=C_J\left(1+\min_{l=3,6,\ldots,3J}\ \max_{v\in S_l(x)}s_v^{-2}\right).
$$
If the second term inside parentheses exceeds $uB$, $u\ge1$, some site in **each** layer has $s_v\le u^{-1/2}/\sqrt B$. By (5) and the finite union bound this has probability $\le C_J' u^{-\alpha J/2}$. Choose $J>2p/\alpha$ and integrate to obtain (7).

## 5. Exponential propagation bound

Mark a site $v$ when $s_v\ge\delta_0/\sqrt B$ with $\delta_0$ small. The bound (5) makes any specified set of $k$ unmarked sites cost at most $\varepsilon^k$, with $\varepsilon$ as small as desired. Indeed at least a fixed fraction have disjoint patches by bounded overlap. The sites index incoming link arrays. Give a nearest-neighbor bond length one if both ends are marked and zero otherwise. For two sites at lattice distance $d$, the probability that the new distance $d_*$ is less than $d/2$ is at most $C'e^{-c'd}$. A simple path of length $n\ge d$ witnessing this has at least $n/4$ distinct unmarked vertices. Sum over at most $8^n$ paths and $2^{n+1}$ choices of unmarked subset, taking $\varepsilon$ small enough.

In incoming coordinates $H_U$ connects only equal or nearest sites. In fact the diagonal orientation blocks are $\sum_i b_i^* b_i$, and for row $i$, column $j\ne i$, the mixed block is $b_i b_j^*-b_j^* b_i=[T_i,T_j^*]$. The latter takes a link ending at the same vertex as the output link. The blocks have uniformly bounded norm even at a cut. Let $u=(H_U+\mu I)^{-1}\delta_y v$ for an incoming unit source and let $w_x=\exp(\eta d_*(x,y)/\sqrt B)$ act by a common scalar on all links entering $x$. Symmetry gives
$$
 \left|\operatorname{Re}\langle w^2 u,H_Uu\rangle-Q_U(wu)\right|
 \le C'\sum_{x\sim x'}(w_x-w_{x'})^2 |u_{\rm in}(x)|\,|u_{\rm in}(x')|.
$$
This follows by pairing each off-diagonal block with its adjoint. The right side is bounded by $C'\eta^2/B$ times the squared mass of $wu$ at marked sites. By (4) it is at most $C''\eta^2\delta_0^{-2} Q_U(wu)$. Choose $\eta$ to make this at most half the energy. Use (7) for the finitely many outgoing positions giving each incoming value. As in [the scalar resolvent proof](shift-color.md#5-weighted-resolvent-and-phase-response), this gives a pointwise kernel bound by $C\sqrt{A'_x A'_y}\exp(-\eta d_*/\sqrt B)$ for the incoming matrix, where $A'_x=\sum_i A_{x-\hat i}$. Apply Hölder, (7) at exponent $2p$, and the exceptional-distance estimate. Converting back to outgoing positions changes distances by at most two. This proves (2).

The proof also gives
$$
 \left\|\sup_\theta\left|\log\frac{\det(H_{U,\theta}+\mu I)}
                                   {\det(H_{U,0}+\mu I)}\right|\right\|_{L^p}
       \le C_p L^6 B^2 e^{-c_p L/\sqrt B}.
 \tag{8}
$$
Indeed, place two scalar twists on widely separated time cuts and differentiate the log determinant in both angles as in [the scalar calculation](shift-color.md#5-weighted-resolvent-and-phase-response). No local stencil meets both cuts and the two first derivatives have $O(L^3)$ bounded entries.

## 6. Published coarse levels

For arbitrary laws with the conditional log-density bound used for (6), the whole argument works with $B^m$ replacing $B$, using the weaker conditional estimate immediately after (6) on disjoint patches. In particular at the actual coarse steps described in [the blocking calculation](shift-color.md#7-the-actual-published-blocking-kernels), $B_j\le C(1+\log D_j)$ and $L_j=P D_j$. For any fixed $a\ge0$ and $p<\infty$ we therefore obtain
$$
 \sup_N\left\|\sum_{j=0}^N D_j^a
    \sup_\theta\left|\log\frac{\det(H_{V_j,\theta}+\mu I)}
                                   {\det(H_{V_j,0}+\mu I)}\right|\right\|_{L^p}
     \le C_{a,p}e^{-c_p P}.
 \tag{9}
$$
This follows by the same norm sum as for the scalar inverse since $(1+\log D_j)^{m/2}\le C_m\sqrt{D_j}$. The constants can be very small in the exponent. The conclusion without the finest term holds for any normalized nonnegative weighting by the fine field.

## 7. Which part of the Wilson action is covered?

Set the scalar twist to one. For a face let $P=U_i(x)U_j(x+\hat i)$ and $Q=U_j(x)U_i(x+\hat j)$. Use the plaquette based at the common **tip**, $V_p=P^{-1}Q$, which has the same normalized real trace. For a left variation $\delta U_i=h_i U_i$,
$$
 \delta V_p V_p^{-1}
    =\operatorname{Ad}_{P^{-1}}(\delta Q Q^{-1}-\delta P P^{-1})
    =-\operatorname{Ad}_{P^{-1}}(d_1 h)_{ij}(x).
$$
Thus the squared differential of the actual matrix plaquette map is precisely $d_1^*d_1$. For a gauge-invariant scalar functional its left gradient $h$ satisfies $d_0^*h=0$. Consequently the positive squared-differential term on that gradient equals $Q_U(h)$.

Along the geodesic $U_e(t)=\exp(t h_e)U_e$ the **whole** Wilson Hessian, unscaled by the coupling, is
$$
 S''(0)=\|d_1 h\|_2^2+
 \sum_p\langle V_p-I,\ddot V_p\rangle_{\rm HS,norm}.
 \tag{10}
$$
The second term can have either sign and is linear in a small plaquette deviation at leading order. One cannot charge it just to the square in (4), which uses the square of a curvature matrix. The physical response also involves differentiation of the measure. Equations (1)–(9) estimate the fluctuating covariant differential and its full one-form Laplacian, including mixed orientations. They do not prove a bound for the signed Hessian in (10) or the Wilson transfer gap.


The [bracket estimate](shift-bracket.md) proves a uniform lower bound on the positive term in (10) for gradients without a tail assumption. The [adaptive estimate](shift-adaptive.md) controls $\beta Q_U(h)$ after averaging even when $h$ depends on all links. It allows derivative costs of order $\beta$ and an exponential fourth-moment budget. Its proof includes a separate exclusion of [sparse stationary zero modes](shift-threshold.md).

## 8. Formal and numerical checks

Run `./verify.sh ym-shift`. With an arbitrary finite coordinate group and a nonzero step, the following statements have Lean proofs.

* [The local algebra](../../../ym/lean/ym_mass_gap/shift/hodge.lean) proves (3), uniqueness of the four incoming variations from their curl, global injectivity given local injectivity, and the spin and Casimir identities in section 2.
* [Haar nullity](../../../ym/lean/ym_mass_gap/shift/coefficients.lean) gives an alternative to analytic continuation for the qualitative part of section 2. A continuous function on a compact connected group with a finite-rank multiplication kernel $f(ab)$ either vanishes identically or has Haar-null zero set. Indeed, if the zero set has positive measure, take a closed positive-measure subset $A$ maximizing the dimension of the space of linear combinations of translates vanishing on it. For $g$ sufficiently close to $1$, $A\cap g^{-1}A$ still has positive measure by compactness, outer regularity and translation invariance. Its vanishing space therefore agrees with that of $A$. If $f(a\,\cdot)$ vanishes on $A$, then $f(ag\,\cdot)$ vanishes on this intersection and hence on $A$. Such $a$ form a nonempty open and closed set. Connectedness gives every $a$.
* [The representation calculation](../../../ym/lean/ym_mass_gap/shift/generic.lean) applies this argument to the determinant by expanding in a basis. Each link acts by a continuous finite-dimensional representation of the joint group of configurations. It suffices to find one good configuration for each vertex separately.
* [The explicit witness and `Curl.almost_sure`](../../../ym/lean/ym_mass_gap/shift/witness.lean) use only tangency to three generators at the identity, the bracket equations, skewness and trivial common kernel. Set $\theta_i(x)=1_{x_i=v_i}$ for the tip $v$. The four link velocities in order are
  $$
  0,\qquad \theta_0 P+\theta_3 Q,\qquad \theta_0 Q+\theta_1 R,
       \qquad \theta_0 R+\theta_2 P .
  $$
  Their block derivative in the signed row convention $(123,-023,013,-012)$ is $-A$. Products of two group curves suffice. The determinant argument gives injectivity almost surely under **any** joint law absolutely continuous with respect to the finite left invariant outer regular measure. The existence of the principal triple for each compact simple algebra and the quantitative estimates (2), (4)–(9) are supplied on paper.

The [numerical check](../../../ym/experiments/shifted_hodge.py) compares literal quaternion plaquette derivatives, two successive differences, and the incoming-block formula on random links. It tests recovery by matrix inversion, compares the full signed matrix to the derivative along the Lean witness, and checks its spectrum for $\mathrm{SU}(2)$ through $\mathrm{SU}(6)$. A separate calculation on a $3^4$ torus compares the mixed two-cut trace with the second difference for one cut. See [the recorded output](../../../ym/data/shifted-hodge.txt). These finite checks test identities and signs only.

