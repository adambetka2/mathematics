# Integrating spatial interiors on the weak-coupling trajectory

16 December 2026 · [The single row](row.md) · [Conditional strands](../quantum/slab_interior.md) · [Wilson reflection estimates](../quantum/transport.md)

**Paper derivation for review.** On the actual four-dimensional Wilson measure with logarithmically growing inverse coupling, the interiors of growing spatial boxes can be eliminated from the shear experiment. The remaining links lie on the walls of the boxes. Their fraction tends to zero. The effective action constructed below has a time range tending to zero in physical units. It preserves the normalization and the signed coefficients in (23) in the prescribed order of limits.

This controls how much information can traverse an interior **with the walls fixed**. The resulting interactions between walls may still transmit a signal over arbitrary distances. The argument does not prove a mass gap or independence of the walls.

The [four-dimensional box estimate](wilson_filling.md) treats a tiling with time walls as well. It bounds the change in the signed stiffness after the interior links are integrated out, including a separate estimate for rough cells between arbitrary exterior amplitudes.

## 1. Statement

Use a compact matrix group with the faithful unitary representation of the Wilson law in [CYM, §3.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf). Write

$$
 r(U)=\|I-U\|_{\mathrm{HS}}/\sqrt{d_{\rm rep}},\qquad
 s(U)=r(U)^2/2=1-\operatorname{Re}\mathrm{tr}(U)/d_{\rm rep}.
$$

Thus $r(UV)\le r(U)+r(V)$ and $r$ is invariant under conjugation and inversion. Use probability Haar on each positive link and weight $\exp(-\beta\sum_p s(U_p))$. At a fixed admitted physical period $R$, put $a=a_N$, $n=R/a$ even and $\sigma=\log(1/a)$. We only need
$$
 c\sigma\le\beta\le C\sigma
$$
for large $\sigma$ with positive constants. This follows for the pure gauge trajectory from CYM Definition 4.1. No change of representation or action is made.

Use the following lengths in lattice steps and curvature tolerance,
$$
 b=\lceil\sigma^{1/50}\rceil,\qquad
 m=\lceil\sigma^{1/2}\rceil,\qquad
 h=\lceil\exp(\sigma^{3/4})\rceil,\qquad
 \delta=\sigma^{-2/5}.                                           \tag{41}
$$

In each spatial direction divide the circle into integer intervals of lengths between $b$ and $2b$, by pooling any small remainder with its neighbor. Keep the links **tangent** to every resulting separating plane, including temporal links on those planes. Call them $Y$. All other links belong to one spatial box each. The fraction kept is $O(1/b)$. For a regular tiling of side $b$ the fraction is exactly $(9b^2-6b+1)/(4b^3)$, since each spatial box owns $3b(b-1)^2$ spatial and $(b-1)^3$ temporal links per slice off the walls.

Let $\nu$ be the exact marginal on $Y$. We construct a positive wall law $\widehat\nu$ and a wall observable $\widehat F_i$ for each of the matched marks $F_i$ in (23). For each fixed $R,L$ and every fixed $p>0$,

$$
 \|\widehat\nu-\nu\|_{\rm TV}=o(a^p),\qquad
 \max_{I\subseteq\{0,\ldots,M-1\}}
 \left|\omega\left(\prod_{i\in I}F_i\right)
       -\widehat\nu\left(\prod_{i\in I}\widehat F_i\right)\right|=o(a^p),
 \qquad M=R/L .                                                 \tag{42}
$$

The new action is a sum of functions of the walls of one box over $O(h)$ adjacent times, plus the original wall plaquettes. Each new mark uses the walls of the boxes it touches over its time support enlarged by $h$ steps on each side. Both $a b$ and $a h$ tend to zero. The limit in (42) is at fixed period. It allows $R$ to grow **after** the mesh limit, without any exchange of these limits.

## 2. A spatial box is a conditional chain

Each plaquette is either entirely on the walls or uses interior links of only one box. Given $Y$, boxes are independent. In one box, let $X_j$ be the spatial links off the walls at time $j$. For steps from $j$ to $j+1$ integrate the interior temporal links and keep $X_j,X_{j+1}$ as arguments. Include all temporal plaquettes of the box and half of each non-wall spatial action at those two times. Write the resulting strictly positive kernel as $K_j$. Wall plaquettes are counted only in the common exterior weight. All kernels act with product probability Haar. The box contributes exactly

$$
 Z_B(Y)=\operatorname{Tr}\prod_{j=0}^{n-1} K_j,\qquad
 d\nu\ \propto\ e^{-\beta\sum_{p\ \mathrm{on\ walls}} s(U_p)}
                   \prod_B Z_B(Y)\,dY.                           \tag{43}
$$

The kernels need not commute. For a positive kernel write
$$
 \mathcal D(K)=\sup_{x,x',y,y'}\log
       \frac{K(x,y)K(x',y')}{K(x,y')K(x',y)} .
$$

Positive independent row and column factors leave this diameter unchanged. A useful elementary contraction is
$$
 \mathcal D(AB)\le\mathcal D(A)\tanh(\mathcal D(B)/4).
                                                                    \tag{44}
$$
Indeed, for positive densities $u,v$ interpolate by $v\exp(t\log(u/v))$. The derivative of the log of its image at $y$ under right multiplication by $B$ averages $\log(u/v)$ against that interpolant weighted by $B(\cdot,y)$ and normalized. At different $y$ the two probability laws have likelihood ratio of max/min at most $e^{\mathcal D(B)}$. Their total variation distance is at most $\tanh(\mathcal D(B)/4)$. For a likelihood ratio in $[l,H]$ of mean one, convexity bounds it by $(1-l)(H-1)/(H-l)$, maximized at $l=1/\sqrt{H/l}$ for fixed ratio $H/l$. Integrate the derivative difference and apply to two rows of $A$. The transpose gives the analogous left estimate. Every additional positive factor is nonexpanding.

## 3. Exchange two histories on a nearly flat slice

Call an interval of $m$ steps good for this box if every plaquette on its spatial boundary over that interval, including the boundary spatial faces at both ends, satisfies $r(U_p)\le\delta$. This is a condition on $Y$ alone. The following estimate is uniform over the interior endpoint fields $x,y$,
$$
 \boxed{ \mathcal D(K_j\cdots K_{j+m-1})
 \le C\big(\beta b^{10}/m + b^3m\log\beta\big)
 \le C'\sigma^{7/10}\qquad\text{on a good interval}.}           \tag{45}
$$

**Align the walls.** The spatial boundary of a box is a quadrangulated sphere. At each time use the same spanning tree of its one-skeleton and gauge the tree links to identity. A nontree edge closes a simple cycle on the sphere and therefore bounds a disk of at most $Cb^2$ faces. Its holonomy is a product of conjugates of the face holonomies or their inverses. This follows by cutting the disk along a tree and successively cancelling shared edges. Thus every spatial wall link has distance at most $Cb^2\delta$ from identity in this gauge. Choose the root frames at successive times to make the root temporal links identity. The temporal links at neighboring sites on a tree edge then differ by at most $\delta$ by the wall temporal plaquette test. A tree path has length at most $Cb^2$. This gives the same $Cb^2\delta$ bound on all temporal wall links, independent of $m$. The interval is open, so a temporal winding poses no obstruction. The boundary gauge change is just a relabeling of endpoint fields and a Haar change of variables in the interior.

**A common inexpensive slice.** Remove the two endpoint spatial half-weights from the interval kernel. Let $E(x,y)$ be the minimum of the remaining sum of face costs without $\beta$. A minimum exists by compactness. Use identity for all interior temporal links and all intermediate spatial links in the aligned gauge. The two steps meeting the arbitrary pins cost at most $Cb^3$, and the other faces cost at most $C b^3m (b^2\delta)^2$ in total. Thus $E(x,y)\le C b^3$, since $mb^4\delta^2=O(1)$.

Take minimizers from $x$ to $y$ and from $x'$ to $y'$. Summing their spatial costs at the interior slices and the costs of the following temporal steps, there is a common slice $l$ with combined cost at most $Cb^3/m$. In particular every spatial plaquette there has
$$
 r(U_p)\le\epsilon=C b^{3/2}m^{-1/2},
$$
including the boundary faces by (41). The sum of the two outgoing temporal costs is also at most $Cb^3/m$.

**Preserve the boundary when aligning the two slices.** On either spatial field at $l$ gauge a coordinate-ordered tree to identity from one corner. Each positive edge in this gauge closes a loop filled by at most $Cb$ faces. To see it, commute the extra step back along the later coordinate runs of the tree path. Every transformed edge is therefore within $Cb\epsilon$ of identity. On the boundary the original edges were within $Cb^2\delta$ of identity. The gauge matrices at neighboring boundary vertices consequently differ by at most $C(b\epsilon+b^2\delta)$. The corner gauge matrix is identity and every boundary vertex is reachable on the boundary within $Cb$ steps. Reset the boundary gauge matrices to identity, retaining all interior ones. The transformed edges after this reset satisfy
$$
 r(U_e)\le C(b^2\epsilon+b^3\delta).
$$
Apply the resulting gauge transforms at time $l$, including their action on adjacent temporal links. They preserve all wall data, endpoint fields and face costs. This step avoids an implicit assumption that a separate gauge may be chosen on each wall of the two histories.

**Swap the tails.** Keep the two incoming histories up to and including their own spatial slices at $l$. Exchange everything after them, starting with the outgoing temporal links. Only the outgoing temporal plaquettes at $l$ can change their costs. In each such face a single spatial edge has been replaced by one within $C(b^2\epsilon+b^3\delta)$ of it. By the triangle inequality and $s=r^2/2$, the new combined outgoing cost is at most
$$
 C\left[b^3/m+b^3(b^2\epsilon+b^3\delta)^2\right]
 \le C' b^{10}/m .
$$
Here $m\delta^2\le C b$. The constructed histories have exchanged endpoints. Interchanging the roles of the endpoint pairs proves
$$
 |E(x,y)+E(x',y')-E(x,y')-E(x',y)|\le C b^{10}/m .                \tag{46}
$$
This is where readjustment of the field enters. No assumption of a unique classical minimizer or a fixed gauge in the surrounding boxes is used.

**Return to the integral.** The endpoint-stripped kernel is at most $e^{-\beta E}$. Restrict each integrated link to a chord ball of radius $\beta^{-1}$ about the chosen minimizer. Each face cost changes by at most $C/\beta$. A Haar ball has measure at least $c\beta^{-\dim G}$ by a local group chart. The number of integrated links and faces is $O(b^3m)$. Thus the kernel is at least $\exp(-\beta E-C b^3m\log\beta)$. Applying the four bounds to the cross ratio and using (46) proves (45). In (41) the two powers are $1+10/50-1/2=7/10$ and $3/50+1/2=14/25$ before the logarithm.

## 4. Exceptional walls are rare in the original measure

Here is the finite-period estimate used to count defects. For any set $J$ of distinct plaquettes of one orientation on the even torus,
$$
 \mathbb E_\omega\exp\left(\frac\beta2\sum_{p\in J}s(U_p)\right)
       \le \exp\big(C(1+\log\beta)|J|\big).                     \tag{47}
$$

Apply the [plaquette chessboard argument](../quantum/plaquettes.md) at the cutoff. The mark is invariant under reversal. Use site seams between neighboring centers along the axes of the plaquette and link seams in the other two directions. At site seams the shared tangential links are conditioned on. No marked plaquette crosses a link seam. Reflection Cauchy–Schwarz in each axis disseminates a mark to every translated position, as in CYM §23.2. The resulting factor per mark is the $1/n^4$ power of the partition ratio for reducing that orientation's coupling to $\beta/2$. Its numerator is at most one. For the denominator restrict every link to distance $\beta^{-1/2}$ from identity. Haar volume and the resulting face costs give a lower bound $\exp(-C n^4(1+\log\beta))$. This proves (47) without any assumption of independent plaquette defects.

In each interval of $h$ steps choose $q=\lfloor h/(m+1)\rfloor$ runs of $m$ steps, leaving one step between them so their tested plaquettes are distinct. Call the interval acceptable if at least half the runs are good. If it fails there are at least $q/2$ distinct defective faces, one from each failed run. At least $q/12$ of them have one orientation. For any specified such list the exponential Markov bound from (47) costs at most
$$
 \exp\big[-c q\beta\delta^2+C q(1+\log\beta)\big].
$$
The choices of runs and tested faces cost at most $\exp(Cq\log(bm))$, since each run tests $O(b^2m)$ faces. Here $\beta\delta^2\gtrsim\sigma^{1/5}$. A union bound over all translates of the interval and all boxes gives
$$
 \nu(\text{some unacceptable interval})
 \le C n^4 \exp(-c q\sigma^{1/5})=o(a^p)\quad\text{for every fixed }p .
                                                                    \tag{48}
$$

On acceptable intervals the product of the $h$ kernels has diameter at most
$$
 \varepsilon_a=C\sigma^{7/10}
       \tanh(C\sigma^{7/10}/4)^{\lfloor q/2\rfloor-1}
       =o(a^p)\quad\text{for every fixed }p.                       \tag{49}
$$
Start with one good run and apply (44) to the rest, with no loss from intervening factors. For the last limit $q\exp(-C\sigma^{7/10})$ dominates any power of $\sigma$. An interval containing a replacement of any one entire step kernel by the constant kernel has diameter zero, since that kernel has rank one.

## 5. A local wall action with a controlled normalizer

The exceptional probability (48) is under the exact law. It cannot be used directly for a modified action. The following construction gives a one-sided comparison even at every exceptional wall field.

Let $J(x,y)=1$ on the space of interior spatial slices with probability Haar as base measure. Begin with all step kernels equal to $J$ and insert the true $K_i$ one at a time in a fixed order. The initial trace is one. At the change of step $i$ let $A_i$ be the product of the preceding $h$ steps in time and $B_i$ the product of the following $h$ steps, each as it stands at that change. For large $n$ these neighborhoods are disjoint. Define
$$
 d_i(Y)=\inf_{x,y}
   \frac{(A_i K_i B_i)(x,y)}{(A_i J B_i)(x,y)},\qquad
 \underline Z_B(Y)=\prod_i d_i(Y).
$$
All entries are strictly positive. Each $d_i$ depends only on the walls of the box over $2h+1$ steps. It is gauge invariant by change of variables, since the free pins run over all configurations and $J$ is invariant. The actual ratio of successive traces is an average of the displayed ratio with positive weights from the discarded part of the time circle and the denominator. It is at least $d_i$. Its maximum divided by its minimum is at most $\exp(\mathcal D(A_i)+\mathcal D(B_i))$. Indeed, varying the left pin changes both numerator and denominator by averages of the same row ratio of $A_i$. Dividing these changes costs at most the max/min of that row ratio, and the same argument works on the right.

It follows that, for every wall field and then on the acceptable set respectively,
$$
 0<\underline Z_B\le Z_B,\qquad
 e^{-2n\varepsilon_a} Z_B\le\underline Z_B\le Z_B .
$$
Each collar in this comparison either contains a reset $J$ or is the full product used in (49). A cyclic average of the log lower weights over all start times, and an average over the two traversal orders, may be used to retain the time symmetries. Each summand still has a center and the same local range. The inequalities are unchanged.

Use $\underline Z_B$ instead of $Z_B$ in (43), with the original wall plaquettes unchanged. If $\mathcal Z,\widehat{\mathcal Z}$ are the two integrals of these unnormalized densities, then
$$
 0\le 1-\widehat{\mathcal Z}/\mathcal Z
 \le \nu(\text{some unacceptable interval})+2n^4\varepsilon_a.
                                                                    \tag{50}
$$
The approximate density is positive and pointwise dominated by the exact one before normalization. The normalized total variation distance is at most the lost mass fraction, by writing the original probability as a mixture of the smaller normalized measure and the discarded remainder. This proves the first assertion of (42). There is no estimate on a ratio of two independently tuned partition functions.

## 6. The same replacement for the stress

Use the literal microscopic mark of (23). Its stencil is fixed in lattice steps and
$$
 \|F_i\|_\infty\le C L^4 a^{-4-o(1)}
$$
by CYM Lemma 22.2, (22.3)–(22.4) and the accumulated coefficient bound on p. 248. The finitely many inverse threshold factors are subpowers of $1/a$. In fact any fixed polynomial bound suffices here.

For each mark take a short time segment containing its entire stencil strictly inside, including any temporal links it observes. Enlarge it by $h$ steps at each end. In each touched box integrate the enlarged segment with free Haar endpoints and the exact fixed walls. Include half spatial actions at the segment endpoints. Normalize these finite integrals and let $\widehat F_i$ be the joint conditional mean of the mark in the resulting product across the touched boxes, leaving its wall links as they are. It is a real gauge-invariant local function of $Y$ with sup norm at most $\|F_i\|_\infty$. The use of both collars preserves odd time parity when the segment is symmetric.

Given the exact walls and the exterior pins, the density on the central segment has two additional positive factors from the left and right collars. Changing a pin to free integration changes the unnormalized density by a function whose max/min is at most $e^{\varepsilon_a}$ on an acceptable collar, by the definition of diameter. After normalizing, the total variation change for both ends is at most $e^{2\varepsilon_a}-1$. The number of boxes touched by a fixed stencil is bounded. Distinct marked segments have disjoint collars for sufficiently fine meshes. Condition first on the entire exterior of those segments. Their interiors are independent under the original nearest-neighbor Wilson action with the walls fixed. A telescoping bound on these **conditional** products now gives
$$
 \left|\omega\left(\prod_{i\in I}F_i\right)
          -\nu\left(\prod_{i\in I}\widehat F_i\right)\right|
 \le\big(C|I|\varepsilon_a+2\nu(\text{some unacceptable interval})\big)
           \prod_{i\in I}\|F_i\|_\infty .
$$
For the second replacement use (50) and the sup bounds on the new marks. At fixed $R,L$ there are only $M$ slots. The errors in (48)–(50) absorb every fixed power of $1/a$ including the one from all $M$ factors, proving (42). Taking the absolute value of a mark in the integrals defining $\widehat F_i$ would invalidate this comparison.

Consequently, coefficient by coefficient and at each fixed real $z$,
$$
 \lim_{N\to\infty}
 \widehat\nu\left(\prod_{i=0}^{M-1}(1+i_{\mathbb C}z\widehat F_i)\right)
 =\lim_{N\to\infty}P(z).                                           \tag{51}
$$
The same holds for the full marked coefficient. The norm, positivity and crossing statements of [Row §§1–3](row.md) are inherited by the **limit** from the original Wilson law, including the convention of an infinite crossing if the limiting norm vanishes. The local lower approximation need not be reflection positive on its own. Taking roots or log derivatives before controlling normalization and the mesh limit could change the result.

**Finite integration check.** [The script](../../ym/experiments/wall_check.py) enumerates a $2\times2\times2$ spatial cell with $\mathbb Z_2$ links, 20 time slices and one fixed wall sample. The six remaining spatial links give 64 states per slice. The single interior temporal link is summed exactly at each step. [The output](../../ym/data/wall-check.txt) compares every replacement ratio with the pinned lower and upper bounds, and a central plaquette mean with every pair of exterior pins. From one step to eight steps of padding, the log cost of the lower estimate falls from about $5.84$ to $0.000586$ on this sample. The finite group checks the integration and normalization identities only. It has no assumed CYM trajectory.

**What remains.** The spatial density of retained links is small in lattice units. Their physical spacing also tends to zero, so a smooth large-scale fluctuation can still have representatives on them. The estimates on conditional histories do not bound correlations of the wall observables under the induced wall law. A proof still needs the suppression of the single row under this interacting law, in precisely the order of limits of (25). The bounded approximation of [Row §4](row.md#4-a-bounded-replacement-with-no-loss-growing-with-the-length-of-the-row) and (51) are separate estimates for the same Wilson row. The former has an error uniform in the number of layers. The latter uses the fixed-period mesh limit and an exact spatial decomposition of the original microscopic action.

## 7. A surviving response can be read on every translated grid

There is a stronger obstruction to proving smallness by changing the walls. We can replace a bounded shear by **one and the same local-in-time measurement** that nearly belongs to every wall space at once. The replacement has a controlled error in the whole signed row. The argument uses conditional expectation and a polynomial in two projections, related to the [local resampling question](../quantum/local_sweep.md). Here the estimates are made directly on the periodic Wilson law.

Take a real gauge-invariant time-odd mark $F$ at the center of the slab, supported in $|t|<L/16$ in centered coordinates, with $\|F\|_\infty\le B$ uniformly in the mesh. In particular use the **pulled-back** matched mark $L^4 B_{k,N,R}$ from (32), with $k$ fixed sufficiently large at each $L$. Increasing $k$ if necessary gives the support condition. Let $t(F)$ denote the ratio in (23) for this mark. For any spatial translate $v$ of the tiling let $\Pi_v$ be conditional expectation on the full walls $Y_v$ in the original Wilson measure. Norms below are in $L^2(\omega)$ unless specified otherwise.

Set $d=\lfloor L/(100ah)\rfloor$, which tends to infinity. For every $C>0$ there is a real gauge-invariant time-odd $W$ supported in $|t|<L/4$, with $\|W\|_\infty\le C$, such that
$$
 \boxed{\begin{aligned}
 |t(W)-t(F)| &\le B^2/(4C),\\
 \sup_v\|(I-\Pi_v)W\|_2^2
 &\le (2+o(1))\frac{B^2}{(2d-1)^2}+o(a^p).
 \end{aligned}}                                                 \tag{52}
$$
The second bound holds for every fixed $p>0$ at fixed $R,L,k$ and allows $C$ to grow at most polynomially in $1/a$. The first bound is uniform in $M$. The same error multiplied by $|z|$ applies to the source root $f(z)$ in (23). Different translates can use different readouts $\Pi_v W$. No intersection of their exact sigma algebras is asserted. Spatial support can cover the entire slice.

### Two time grids and an exact conditional mean

Choose two alternating sets $A,D$ of times around the time circle, with distances between successive pins in their union between $h$ and $2h$ steps. Use reflection-symmetric placement around the time center. For example divide the half-circle from the center to the antipode into equal integer lengths up to rounding within these bounds, reflect to the other half and color alternating vertices. Both colors are preserved under reflection. We use lattice slice centers as in (23). If the reflection center is halfway between slices, choose symmetric odd-length gaps across the center and antipode, divide the remaining half into lengths in the same range, and reflection interchanges colors.

Let $E_A,E_D$ be conditional expectations given all **spatial links** on the respective sets of slices. No spatial walls enter these projections. Put $Q=(E_A+E_D)/2$. The field between successive pins of one color is conditionally independent of the other intervals given the pins, by the nearest-neighbor Wilson action. Thus $Q$ enlarges a time interval of dependence by at most $4h+2$ steps at each end. It preserves gauge invariance and commutes with the reflection. The operator satisfies $0\le Q\le I$.

Let $T_j$ here denote the Chebyshev polynomial $T_j(\cos u)=\cos(ju)$. Use
$$
 p_d(x)=\frac{1+2\sum_{j=1}^{d-1}T_j(2x-1)}{2d-1},\qquad
 p_d(\cos^2 u)=\frac{\sin((2d-1)u)}{(2d-1)\sin u}.
$$
Summing the cosines gives $p_d(1)=1$, $|p_d|\le1$ and $(1-x)p_d(x)^2\le(2d-1)^{-2}$ on $[0,1]$. Define
$$
 H=p_d(Q)F,\qquad W=\max(-C,\min(C,H)).
$$
The propagation bound gives the claimed support even before clipping. Translate this same construction to each layer. The choice of pin sets away from the support reached by the polynomial has no effect.

Write $\mathcal E$ for the two spatial endpoint configurations of this layer. In the conditional probability space with these endpoints fixed, replace each projection by conditioning on its pins **and** the endpoints. All powers through degree $d-1$ acting on $F$ agree with the original ones. At each step the nearest pins on either side of the current support are strictly inside the slab and screen it from the additional data. This can also be seen by factoring the Wilson integral on the intervals between pins. The conditional operator remains a positive self-adjoint contraction and fixes constants. The polynomial bound in this conditional space gives
$$
 \mathbb E[H\mid\mathcal E]=\mathbb E[F\mid\mathcal E],\qquad
 \mathbb E[H^2\mid\mathcal E]\le\mathbb E[F^2\mid\mathcal E]\le B^2.
                                                                    \tag{53}
$$
In particular the uncut mark has exactly the same insertion kernel. Since $(|x|-C)_+\le x^2/(4C)$, the difference between the kernels for $W$ and $F$ in absolute value is dominated pointwise by $B^2/(4C)$ times the positive empty kernel. This remains true with the imaginary time-reflection factor. Take the trace of the even power of the Hermitian difference, bound its cyclic integrand in absolute value and take the $M$-th root. The resulting Schatten bound and the reverse triangle inequality give the first part of (52). The same proof applies to the source root. There is no sum of errors over $M$ layers.

### How close the same mark is to all walls

Clipping is 1-Lipschitz. Conditional variance is half the mean squared difference of two conditionally independent copies. Hence clipping can only reduce each projection loss. The spectral inequality for $p_d$ gives
$$
 \|(I-E_A)W\|_2^2+\|(I-E_D)W\|_2^2
 \le 2\langle H,(I-Q)H\rangle\le\frac{2B^2}{(2d-1)^2}.            \tag{54}
$$

Now add $Y_v$ to the conditioning data in both projections, decreasing each loss. On a fixed acceptable wall field, the joint density of the remaining spatial pins of the two colors is proportional to a product of inter-pin kernels, one per interval and box. Each joins different colors. Its diameter is at most $\varepsilon_a$ by (49) since the interval starts with $h$ steps. The log cross ratio of the joint density as a function of the two pin families is therefore at most $\lambda=n^4\varepsilon_a$. For any positive joint density $q(x,y)$ with this bound, integrate
$$
 e^{-\lambda}q(x,y')q(x',y)\le q(x,y)q(x',y')
 \le e^\lambda q(x,y')q(x',y)
$$
over $x',y'$. The joint law divided by the product of its marginals lies between $e^{-\lambda}$ and $e^\lambda$. Thus the conditional inner product of centered functions of the two colors is bounded by $\rho=e^\lambda-1$ times their norms, by subtracting the product law and using Cauchy–Schwarz.

On this conditional centered space write $P_A,P_D$ for projection onto functions of the respective pins. The sum of the two projections has norm at most $1+\rho$. Indeed the addition map from the direct sum of the two ranges has squared norm at most $1+\rho$ by the inner product estimate. Its product with its adjoint is $P_A+P_D$. Consequently for $w=W-\Pi_v W$,
$$
 (1-\rho)\|w\|_{2\mid Y_v}^2\le
 \|(I-P_A)w\|_{2\mid Y_v}^2+\|(I-P_D)w\|_{2\mid Y_v}^2 .
$$
Integrate over the acceptable set. On the complement bound conditional variance by $C^2$. Equations (48), (49) and (54) give (52). The estimates are uniform for every translate separately, so taking the supremum of the numerical errors costs nothing. We never multiply a rare-event estimate by the coefficients of a high-degree polynomial.

### What the obstruction means

For each fixed $L,k$ one can take $C=B\log(1/a)$ for $B>0$. The signed row norm then has the same mesh limit for $W$ and $F$. For a uniformly bounded version, suppose the original row norm has positive mesh limit $t_0$ at some fixed $R,L$. Choose $k$ so that (32) costs less than $t_0/4$ and then choose a fixed $C$ so that clipping costs less than $t_0/4$. For sufficiently fine meshes $t(W)\ge t_0/3$. The cyclic moment and Cauchy–Schwarz give
$$
 (t_0/3)^M\le \left|\omega\left(\prod_i W_i\right)\right|
 \le C^{M-1}\|W\|_2 .
$$
Thus the odd normalized observable $W/\|W\|_2$ is within $O(ah/L)$ in $L^2$ of the functions of **every** translated wall set. The implied constant can depend strongly on $M$. The same statement holds on any mesh subsequence with a strictly positive lower bound. This rules out a mesh-independent angle separating these spaces on the entire centered odd sector whenever even one such response survives. A nonzero response at a fixed separation is compatible with a massive theory.

For the original infrared question take $k(L)$ as in (35), $C=B\log(1/a)$ and return first to the mesh limit. The quantity in (25) can now be estimated with the same error $\eta_{k(L),L}$ by using $W$ at each layer. With fixed $L,R$ even replacing each $W_i$ by its own wall conditional expectation changes the row by $o(1)$, by (52) times at most $M C^{M-1}$. This last estimate need not be uniform in $R$. The missing bound concerns the strength of the correlations between the almost commonly readable observables as $L$ grows. The near agreement of different grids alone cannot yield it.

**Finite checks of the projections.** The last two tests of [the script](../../ym/experiments/wall_check.py) and [its log](../../ym/data/wall-check.txt) compare the maximal correlation of two alternating pin slices of the finite gauge cell with the density and diameter bounds, then enumerate all $2^{17}$ configurations of a binary spin chain. For the latter the uncut means in (53) agree to within $5\cdot 10^{-16}$ for all four endpoint assignments and all six tested values of $d$. The conditional second moment, clipping and loss bounds are checked separately. These are checks of the algebra in finite systems only.
