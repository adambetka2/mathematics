# The cost of moving a Wilson boundary

[Slice currents](currents.md) · [Odd probes](odd.md) · [Plaquette estimates](plaquettes.md) · [Conditional links](heat-bath.md)

**Paper calculation.** At weak coupling, integrating an interior layer saves a fixed fraction of the ordinary price of a class of physical probes, uniformly in the size and coefficients of a spatial plaquette sum. The estimate extends to polynomial fields, including some with growing support. A local block estimate also gives a physical contraction for bounded-degree readings on fixed graphs whose loops have bounded fillings. There is an explicit minimization over arbitrarily many layers using only three local scalar readings. Its large-depth remainder matters. The remainder vanishes for gauge rotations, where the full conditional information even decays exponentially on a time scale of order $\beta$. Those rotations have zero response on physical observables.

## 1. Boundary information and the observable price

Use the [Wilson kernel](currents.md#the-wilson-test-without-a-vacuum-wavefunction) in temporal gauge on a finite three-dimensional torus, with infinite time. Write $t=\beta_t>0$, $P$ for the **unprojected** ground-state transition and $\nu$ for its stationary law. Use unit quaternions, half trace and the round metric. Each time a formula involves different slices, use temporal transport to put them in the same frame. For a smooth spatial tangent field $v$ and a depth $r\ge1$ put

$$
 S_r(x,y)=d_x\log P^r(x,y)[v(x)],\qquad
 I_r(x;v)=\mathbb E[S_r^2\mid X_0=x],\qquad
 J_r=\int I_r(x;v)\,d\nu(x),
$$

where $P^r(x,y)$ denotes the transition density and $y=X_r$ in expectations. Then

$$
 S_1(x,Y)=t\,v(x)\cdot(Y-\mathbb E[Y\mid x]),\qquad
 S_r(X_0,X_r)=\mathbb E[S_1(X_0,X_1)\mid X_0,X_r].
$$

The first identity follows by normalization and the second by differentiating the path integral. The conditional information decreases with depth by the Markov property. In particular $J_1-J_r$ is the squared norm available for removal by interior integration.

Use the even divergence $Z$ and odd probe $W$ of [Currents](currents.md) for $v$. Set

$$
 A=\mathbb E Z^2,\quad J=\tfrac12\mathbb E W^2,\quad H=A-2J,\quad
 L=t\,\mathbb E\,v(X_0)\cdot v(X_1).
$$

In the chain, writing $h=\delta_\nu v$ for the negative weighted divergence and $S_\pm=S_1(X_0,X_{\pm1})$, one has
$Z=h-S_+-S_-$, $W=S_+-S_-$, $J=J_1$, $H=\|h\|^2$.
The conditional mean of $W$ given $(X_{-r},X_0,X_r)$ has squared norm $2J_r$. For an equivariant field all four displayed readings are gauge invariant and local if the field is local. In a reflection-positive Wilson limit without a slice Markov representation, use $j=[Z-W]$ and $H=\|j\|^2$ as in [Odd](odd.md). The ordinary probe calculation below still applies there. We use $J_r$ only where the chain has been specified.

## 1a. Infinite-volume pressure bounds from reflections

The local estimates need no periodic approximation of the state. Let $\mu$ be a translation-invariant isotropic Wilson Gibbs state on $\mathbb Z^4$ satisfying the usual finite-set conditional laws (DLR). Assume reflection positivity at all coordinate site and link cuts, including the boundary labels allowed at site cuts. Extra diagonal reflections of the state are unnecessary here. Write $p$ for the thermodynamic pressure with six couplings, and $p_{\rm iso}(b)=p(b\mathbf1)$. For every orientation $d$ and finitely supported array $u_x\le\beta$,

$$
 \boxed{
 \log\mathbb E_\mu\exp\!\left(\sum_x u_x F_d(x)\right)
 \le\sum_x[p(\beta\mathbf1-u_x e_d)-p(\beta\mathbf1)]
 \le \frac16\sum_x[p_{\rm iso}(\beta-u_x)-p_{\rm iso}(\beta)] .} \tag{P}
$$

**Copying on an infinite line.** Enclose the marks in a finite rectangle of plaquette centers. In one coordinate write its consecutive layers, zeros included, as a finite word $w$ of transverse coefficient arrays. Let $J(w)$ be the log expectation of the marked exponential, and for a layer $a$ put
$b(a)=\sup_{n\ge1} J(a^n)/n$, finite since $0\le F_d\le2$. At a cut between layers use a site plane in either direction of the face and a link plane in either transverse direction. No marked face crosses the cut. For a concatenation $uv$ reflection Cauchy–Schwarz gives

$$
 2J(uv)\le J(u\,u^{\rm rev})+J(v^{\rm rev}v).
$$

The reflected layer array is unchanged since half trace is invariant under reversal. Translation invariance removes the location of each word. The same inequality holds after replacing $J(w)$ by its excess $E(w)=J(w)-\sum_{a\ {\rm in}\ w}b(a)$, counting repetitions.

We prove $E(w)\le0$ by induction on the number of constant runs. One run is immediate. For $2k$ runs split between runs $k$ and $k+1$. Each child has $2k-1$ runs, so induction applies. For $2k+1$ runs with $k\ge1$, make the same split. The first child has $2k-1$ runs. The other is a palindrome of $2k+1$ runs. Repeating the split on the latter keeps doubling the length of its central run while the two exterior strings stay fixed. Its excess is bounded above independently of this length. Indeed removing the exterior changes $J$ by at most twice the sum of absolute coefficients removed, the removed $b$ terms are fixed, and the central run alone has nonpositive excess. After $n$ splits this bound enters with factor $2^{-n}$. This proves the claim.

Apply the line inequality successively in the four axes, each time to all arrays produced by repeating a single layer. Suprema of sums are bounded by sums of suprema. Previously repeated dimensions simply multiply each original mark's count and cancel the per-layer denominators. Thus each coefficient $u$ contributes at most

$$
 \sup_{\Lambda}\frac{1}{|\Lambda|}
 \log\mathbb E_\mu\exp\!\left(u\sum_{x\in\Lambda} F_d(x)\right)
$$

over all finite rectangular arrays of centers. For a homogeneous rectangle this normalized expression cannot decrease on doubling any side, by reflecting at its exterior facet against the empty half. Hence it suffices to take all sides to infinity. Condition on the links outside a box of vertices containing the rectangle and its faces, with a one-site margin. By DLR the conditional exponential moment is a ratio of two partition functions. Dropping interactions with the exterior and filling the missing boundary marks costs at most $C(\beta+|u|)$ times the boundary size in the logarithm, uniformly in the exterior, since $F_d\le2$. The [rectangular pressure limit](polarization.md#1-why-the-shape-may-change) gives the first inequality in (P). The second is [diagonal polarization of homogeneous pressure](polarization.md). In particular no reflected finite-volume approximation of $\mu$ is required.

**Consequences.** One mark at $u=\beta/2$ and [the tree pressure estimate](plaquettes.md#3-selecting-the-couplings) give
$\mathbb E_\mu e^{\beta F_p/2}\le C$ uniformly for every face and $\beta\ge2$.
At each point with a second-order expansion of $p_{\rm iso}$, add (P) for $u_x=s c_x$ and $u_x=-s c_x$ and divide by $s^2$. Sending $s\to0$ gives variance at most $(p_{\rm iso}''(\beta)/6)\sum_x c_x^2$ for a single orientation. Cauchy–Schwarz over the six orientations proves [Plaquettes, equation (3)](plaquettes.md#1-upper-bound-for-the-full-spacetime-covariance) for this same state,

$$
 \operatorname{Var}_\mu\!\left(\sum_{x,d}c_{xd} F_d(x)\right)
 \le p_{\rm iso}''(\beta)\sum_{x,d}c_{xd}^2 .
$$

The one-link conditional and integration-by-parts lower estimates there hold by DLR. Thus the same pressure selection and integrated bound in [Plaquettes](plaquettes.md) apply simultaneously to all these states. None of these conclusions requires knowing which such state is selected at another coupling.

**Transfer of the Gaussian comparison.** The state in §1a also admits the thermodynamic-limit uses of [the Wilson comparison](../ym/recovery/comparison.md) and [the bounded local covariance estimate](../ym/recovery/local.md). The following boundary argument explains the change of law. Fix $\beta$ and sample the internal links of an $n^4$ vertex cube from $\mu$, with $n$ even. Supply independent Haar wrapping links to make a torus, obtaining a law $\lambda_n$. Relative to the periodic Wilson law $\nu_{\beta,n}$ its density is at most $\exp(C\beta n^3)$ by DLR. Indeed both laws differ from the free internal law times Haar by at most such factors from the boundary faces and normalizers. This upper ratio persists after any common tree-gauge map.

Let $\lambda_n',\nu_{\beta,n}'$ denote the images in the coordinates of [Comparison §3](../ym/recovery/comparison.md#3-comparing-normalization-constants), with Gaussian-times-Haar reference $\gamma$. In its equation (7) use

$$
 H(\lambda_n'\mid\gamma)
 \le C\beta n^3+
 \mathbb E_{\lambda_n'}\log\frac{d\nu_{\beta,n}'}{d\gamma}.
$$

Choose the artificial torus seam on tile boundaries. The Taylor estimates on all tile-interior faces use the just-proved uniform moment bound. The lower bound (9) there concerns the unchanged periodic normalizer. Hence (10) holds with additive error $C\beta/n$ per site. The same order covers the mean square contribution of artificial seam faces in the final coupling, using $|\sqrt\beta(U_p-1)|^2\le4\beta$. For fixed supports and displacements discard translations for which the entire configuration of marked supports straddles the artificial seam. This loses an $o(1)$ fraction as $n\to\infty$ at fixed $\beta$. All remaining gauge-invariant tests have exactly the required translation-invariant law. In [Local §3](../ym/recovery/local.md#3-spread-the-entropy-cost-over-translations) the same restriction leaves at least $n^4/3$ eligible translations for large $n$. Sending $n\to\infty$ before changing $\beta$ removes the extra errors in both arguments. This passage uses no equality of infinite-volume Gibbs states.

## 2. A strict saving on physical fields

Now take isotropic coupling $\beta\ge2$. For the chain use the fixed-size infinite-time limit with spatial periods even and at least four. For ordinary local readings and physical OS bounds in §§2–3 one can instead use any state of §1a, including local limits of the periodic boxes of [Plaquettes](plaquettes.md). Let

$$
 f=\sum_{p\ \mathrm{spatial}}c_p F_p,\qquad
 v=\nabla f,\qquad D=\sum_p c_p^2,\qquad F_p=1-\operatorname{Re}U_p .
$$

There are absolute $\eta>0$ and $\beta_0<\infty$ such that at every $\beta\ge\beta_0$ and $r\ge2$,

$$
 \boxed{J_r\le(1-\eta)J_1.} \tag{1}
$$

There is a **local** version with no endpoint conditioning. An odd probe $W'$ on $[-2,2]$ has ordinary price $\mathbb E(W')^2\le(1-\eta)\mathbb E W^2$ and the same pairing as $W$ against every word supported from time two onward. It uses only one additional plaquette collar. This version passes to the local limits above. The factor is uniform for all finite sums, including combinations with cancellations and all three spatial orientations.

**Local elimination.** Color the spatial links by direction and parity of the sum of the two transverse coordinates. No plaquette meets two distinct links of one color. For each of the six colors, integrate those links in the support of $v$ on slices $1,-1$, holding the rest of the path fixed. Here the support means the edges on which the field can be nonzero. The two sets are reflection partners. Their conditional law is a product because no face meets two active links. Let $W'$ be the average of the six conditional expectations. It is odd. The integrations preserve all outside pairings. In particular the conditioning on $(X_{-r},X_0,X_r)$ of §1 is unchanged. Averaging ensures that the same linear operation works on the whole trial space, taking a common support for a finite collection.

Consider one of the positive-time links $Y_e$, with $x=X_0$ fixed. Its conditional density has the form $\exp(su\cdot Y_e)$ up to normalization, where $0\le s\le6\beta$ and $|u|=1$. At $s=0$ take any $u$. Put $m=\mathbb E[(u\cdot Y_e)^2\mid\mathrm{outside}]$. Each transverse variance is $(1-m)/3\ge1/(6\beta+4)$ by [the single-link identity](plaquettes.md#2-a-lower-bound-that-survives-cancellations). Since $v_e\perp x_e$,

$$
 \operatorname{Var}(v_e\cdot Y_e\mid\mathrm{outside})
 \ge\frac{|v_e|^2(x_e\cdot u)^2}{6\beta+4}.
$$

With $q=(x_e\cdot u)^2$, the conditional second moment of $x_e\cdot Y_e$ is $mq+(1-m)(1-q)/3\le q+(1-q)/3$. Consequently $1-q\le3\mathbb E[1-x_e\cdot Y_e\mid\mathrm{outside}]$. The two time directions have the same averaged cost. Orthogonality of conditional expectation, followed by convexity for the color average, yields for **any** such field

$$
 J-\tfrac12\mathbb E(W')^2\ \ge\
 \frac{\beta^2}{6(6\beta+4)}
 \mathbb E\sum_e |v_e(X_0)|^2(1-3F_e^{\rm time}),
 \qquad F_e^{\rm time}=1-X_{0,e}\cdot X_{1,e}. \tag{2}
$$

This is useful whenever the field puts little weight on large temporal defects. For arbitrary fields the right side can be negative.

**Uniform estimates.** We need $\mathbb E F_p^2\le C/\beta^2$ for individual faces in any orientation. In infinite volume use §1a. Here is a version that also covers the fixed even spatial torus with infinite time. On a periodic box of volume $V$ and even time period $N\ge6$, disseminate the single insertion $e^{\beta F_p/2}$ by the coordinate cuts of [Plaquettes §1](plaquettes.md). A maximal run of identical labels can be doubled while shorter than half the period, and once it covers half, reflecting that half finishes. This needs only even periods. Decreasing the other five couplings as well gives

$$
 \log\mathbb E e^{\beta F_p/2}\le p_V(\beta/2)-p_V(\beta).
$$

Here $p_V$ is isotropic log partition function per site. The tree bounds of [Plaquettes §3](plaquettes.md#3-selecting-the-couplings) give
$-\tfrac{3(3V+1)}{2V}\log\beta-C\le p_V(\beta)\le-\tfrac{3(3V-3)}{2V}\log\beta+C$.
Take $N\to\infty$ at fixed spatial size and coupling. Gauge-invariant finite-slab expectations converge to the ground-state values. Indeed integration of the temporal links inserts the commuting gauge projection in the periodic transfer trace. Fixing temporal gauge on the marked open slab moves this projection to the unmarked seam. The compact strictly positive kernel has a simple top eigenfunction, gauge invariant by uniqueness. Its powers normalized by the top eigenvalue converge to that projection onto the ground state in trace norm after retaining two Hilbert–Schmidt factors. The marked kernel is bounded at fixed size and coupling. This also applies to the transported link contractions used here. The resulting exponential moment bound is absolute, giving the desired second moment.

Writing $Q=\mathbb E|v|^2$, the lower estimate of [Plaquettes §2](plaquettes.md#2-a-lower-bound-that-survives-cancellations) and the elementary bound
$|v_e|^2\le8\sum_{p\ni e}c_p^2 F_p$
give

$$
 \frac{2D}{6\beta+4}\le Q\le CD/\beta,\qquad
 \mathbb E\sum_e |v_e|^2 F_e^{\rm time}\le CD/\beta^2 .
$$

For the elementary bound use $|\nabla_e F_p|^2=1-(\operatorname{Re}U_p)^2\le 2F_p$ and at most four faces through $e$. The mixed estimate uses Cauchy–Schwarz only on individual faces. Finally
$2J\le A\le192D+(2+18\beta)Q\le C'D$ by the same divergence estimate. Thus (2) saves at least $cD$ for all sufficiently large $\beta$. This proves both versions of (1). For a nonzero test it also gives $cD\le J\le C'D$.

## 2a. Polynomial fields, including growing supports

The same six conditional expectations work well beyond bare plaquette gradients. In the setting of §2 assume each ambient component of the smooth equivariant tangent field $v_e$ is a polynomial in at most $m\ge1$ spatial links, of degree at most $d$ **in each link**. Different edges may use different inputs at arbitrary distances. There is no bound on the number of output edges. With constants depending only on $d$, there is a saving as in (1), including its local version, with

$$
 \eta=\frac{c_d}{1+m}\quad\text{if}\quad
 m\log(2\beta)\le c'_d\beta .
$$

For **total** degree at most $d$ in all inputs together, the stronger conclusion is

$$
 \boxed{\eta=c_d\quad\text{if}\quad \log(2m\beta)\le c'_d\beta.}
$$

Constants may decrease between statements. For example, the gradient of a simple spatial Wilson loop of length $m$ has degree at most two in each link, by the tangent projection. The total-degree assertion includes sums of many low-degree terms even if they all meet the same output edge.

**Conditional polynomial estimate.** For a real polynomial $p$ of degree at most $d$ on a single $S^3$ with law $d\mu_s\propto e^{su\cdot q}dq$, $s\ge0$, there are bounds

$$
 \|\nabla p\|_{L^2(\mu_s)}^2\le C_d(1+s)\|p\|_{L^2(\mu_s)}^2,
 \qquad
 \|p\|_\infty^2\le C_d(1+s)^{2d}\|p\|_{L^2(\mu_s)}^2 .
$$

Rotate to $u=(1,0,0,0)$ and put $R=1+s$, $z=\sqrt R(q_1,q_2,q_3)$, $w=R(1-q_0)$. A basis on the sphere consists of monomials in $(z,w)$ of degree at most $d$ with $z_3$ exponent at most one. Reduce higher powers by
$z_3^2=2w-w^2/R-z_1^2-z_2^2$.
Independence follows by taking both signs of $z_3$ over an open set in $(z_1,z_2,w)$. The Gram matrix has a positive limit as $s\to\infty$. Indeed the radial density of $w$ is proportional to
$e^{-sw/R}\sqrt{2w-w^2/R}$ on $[0,2R]$, and $z$ has uniform direction on the two-sphere. All moments converge by exponential domination for $s\ge1$. The limiting law on $|z|^2=2w$ still sees both signs over an open set, so the limiting Gram is positive definite. Continuity for bounded $s$ gives a uniform lower eigenvalue. Now $|\nabla z_i|\le\sqrt R$ and $|\nabla w|=\sqrt R\,|z|$. Uniform moment bounds control the gradient norm of every basis element. The sup norm follows from $|z|\le\sqrt R$, $w\le2R$. This proves both estimates.

**Applying the bounds.** All one-link conditionals in the path have $s\le6\beta$. Let $p$ be any one component as above and take expectations in the original path law. Summing the conditional gradient bound gives $\mathbb E|\nabla p|^2\le C_d m\beta\,\mathbb E p^2$. The sup bound allows one to fix any $k$ inputs at arbitrary values, increasing the $L^2$ norm by a factor at most $(C_d\beta^d)^k$. To iterate, leave the law unchanged and at each step apply the conditional inequality to the polynomial with the earlier substitutions already made. Thus $\log(\|p\|_\infty^2/\mathbb E p^2)\le C_d m\log(2\beta)$ for nonzero components.

For total degree $d$ both bounds improve. Condition on the complement of one color on the slice. The remaining links have product law. Expand $p$ into orthogonal tensor components obtained by centering or averaging each of these inputs. At most $d$ centered inputs can occur per term. For a fixed derivative link the differentiated components containing that link remain mutually orthogonal by the other inputs. Apply the one-link gradient estimate and sum first over links in the color, then over the six colors. This gives
$\mathbb E|\nabla p|^2\le C_d\beta\,\mathbb E p^2$.
For the sup estimate, replace an arbitrary input array $x$ by a target array $y$ using

$$
 p(y)=\sum_{|S|\le d}\ \sum_{J\subseteq S}(-1)^{|S\setminus J|}
                p(y_J,x_{J^c}).
$$

This is the expansion of each substitution as identity plus its difference from identity. A difference on more than $d$ distinct links annihilates every monomial. Use the preceding bound for fixing at most $d$ inputs and the triangle inequality in $L^2(x)$ over at most $C_d m^d$ terms. Hence $\log(\|p\|_\infty^2/\mathbb E p^2)\le C_d\log(2m\beta)$.

Finally let $R_p=p^2/\mathbb E p^2$. Jensen applied under the law weighted by $R_p$ gives

$$
 \tfrac\beta2\mathbb E R_p F_e^{\rm time}
 \le\log\mathbb E e^{\beta F_e^{\rm time}/2}+\mathbb E R_p\log R_p
 \le C+\log\|R_p\|_\infty.
$$

Under the respective size conditions choose $c'_d$ so the weighted defect is at most $1/6$ for every nonzero component. Summing (2) then saves at least $c\beta\mathbb E|v|^2$. The ambient derivative bounds dominate the intrinsic ones by tangent projection. By [Currents, equation (7)](currents.md), $2J\le A\le C_d(1+m)\beta\mathbb E|v|^2$, with $1+m$ removable for bounded total degree. This gives the two asserted relative savings. The proof does not assume a Poincaré inequality on the full slice law.

## 2b. A local block test on physical readings

Take a spatial graph of at most $M$ edges. Choose a spanning forest. Assume the fundamental loop of each remaining edge, called a chord, has a filling of at most $B$ elementary faces. Concretely, the loop word must be a product of at most $B$ conjugated face words or their inverses after free cancellation. Components may be far apart. We allow all coefficients and positions to vary. Gauge-fix the forest to the identity by transport from a root in each component. A gauge-invariant slice reading $f$ on this graph is then a function of its $k$ chord holonomies $q=(q_i)_{i=1}^k$. For $k=0$ it is constant. Denote the one-slice law of $q$ by $\mu$. For fixed $R>0$ define

$$
 K_R=\{q:\ \max_i\sqrt\beta\,|1-q_i|\le R\}.
$$

At all sufficiently large $\beta$ the physical transfer $T$ satisfies, for every square-integrable reading on this graph,

$$
 \boxed{\langle f,(I-T)f\rangle\ge
 c_{M,B,R}\inf_{a\in\mathbb R}\int_{K_R}|f-a|^2\,d\mu .} \tag{2a}
$$

Here and below constants are independent of the ambient volume. In particular a sequence of centered variance-one readings on such graphs with one-step loss tending to zero must have $\int_{K_R}|f|^2\,d\mu\to0$ for every fixed $R$. For polynomials of bounded degree this is impossible. In fact for degree at most $d$ per edge we also have the **local differential estimate**

$$
 \boxed{\operatorname{Var} f\le C_{M,B,d}\,\beta^{-1}\mathbb E|\nabla f|^2.} \tag{2b}
$$

Thus every such polynomial, including combinations with cancellations, admits a local infinitesimal correction of bounded relative cost and strictly positive uniform gain.

**Core comparison.** Every chord holonomy obeys
$|1-q_i|\le\sum_{p\ \mathrm{in\ filling}} |1-U_p|$
by the product triangle inequality and conjugation invariance. The exponential moment in §2 bounds every fixed moment of $\sqrt\beta\,|1-q_i|$ uniformly. The one-layer joint density relative to product Haar is at most $(C\beta^{3/2})^k$. Indeed the normalizer of the one-link conditional is at least $c e^s(1+s)^{-3/2}$ by integrating in an angular ball of radius $(1+s)^{-1/2}$ about the maximizing point. Thus each one-link density is bounded by $C\beta^{3/2}$. Condition on the forest and all other links except chords. Each chord is changed by a fixed Haar-preserving multiplication. The joint bound follows by exposing chords successively, since each partial conditional density is a mixture of the full one-link conditionals.

Freeze the complement of the chords at times zero and one together. With probability at least $1/2$ over this exterior there exists a filling of the two sets of chords with all chord distances from identity and all face distances $|1-U_p|$ on touching faces at most $R_0/\sqrt\beta$, for a fixed sufficiently large $R_0=R_0(M,B)$. Indeed the sampled configuration itself meets these bounds with probability at least $1/2$ by the moment estimates and a union bound. On this exterior, replacing both sets of chords by any pair in $K_R^2$ changes each link by at most $(R+R_0)/\sqrt\beta$. The forest is unchanged. Thus every touching face still has distance at most $(R_0+4(R+R_0))/\sqrt\beta$. The total action on all touching faces is bounded by a constant depending only on $M,B,R$, since $F_p=|1-U_p|^2/2$.

The conditional normalizer using just these faces is at most $(C\beta^{-3/2})^{2k}$. Retain only the temporal face from each active time-zero link to time minus one and from each active time-one link to time two. Each retained weight integrates separately to at most $C\beta^{-3/2}$. Consequently the unconditional joint law of the two sets of chords dominates $c_{M,B,R}\,\mu\otimes\mu$ restricted to $K_R^2$. The set $K_R$ has uniformly positive probability, either by the moments for large $R$ or by integrating this same density lower bound against Haar on the two small balls for fixed $R>0$. Apply the comparison to $\tfrac12|f(q)-f(q')|^2$. The product integral equals $\mu(K_R)$ times the infimum in (2a), proving the estimate. The argument works directly with the local conditional laws in the chain or the periodic local limits.

For the assertion about vanishing loss, the core variance tends to zero by (2a). For a larger fixed radius $S\ge R$, the absolute core mean on $K_S$ is at most $\mu(K_S^c)^{1/2}/\mu(K_S)$ by centering and the unit norm. Apply (2a) at $S$ and then take $S$ large, using the uniform tails. This forces the claimed vanishing on $K_R$.

**Proof of (2b).** At fixed forest links the chord derivatives of $f$ in the original coordinates and in $q$ are isometric. The restricted polynomial $p(q)$ obtained by setting forest links to identity still has degree at most $d$ per chord. Use the tensor product of the bases of §2a with scale $\beta$ in place of $1+s$, so $z_i=\sqrt\beta\,\operatorname{Im}q_i$ and $w_i=\beta(1-\operatorname{Re}q_i)$. Modulo the constant monomial, normalize its vector of coefficients to have Euclidean length one. Its variance is bounded above uniformly by the moment estimates.

We claim that $\beta^{-1}\mathbb E|\nabla_q p|^2$ is bounded below by a positive constant under this normalization for sufficiently large $\beta$. Otherwise pass to a sequence with $\beta\to\infty$ and this quantity tending to zero, fixing $k$ by a subsequence. Pass to limits of the coefficients and to a weak limit of the scaled variables by tightness. All polynomial moments converge by the higher moment bounds. In the limit $w_i=|z_i|^2/2$. The joint law of the $z_i$ is absolutely continuous. Indeed on $\operatorname{Re}q_i\ge1/2$ for all chords the chart Jacobian for Haar in $z$ is at most $(C\beta^{-3/2})^k$, which cancels the density bound above. The complementary probability tends to zero.

For a single chord the scaled gradient square is

$$
 \beta^{-1}|\nabla_{q_i}p|^2=
 |\partial_{z_i}p|^2-\beta^{-1}(z_i\cdot\partial_{z_i}p)^2
 +2(\operatorname{Re}q_i)(z_i\cdot\partial_{z_i}p)\partial_{w_i}p
 +|z_i|^2(\partial_{w_i}p)^2.
$$

This follows by projecting ambient derivatives to the tangent plane. The limiting sum is the squared Euclidean gradient of the limiting polynomial restricted to $w_i=|z_i|^2/2$. That polynomial is nonconstant by independence of the limiting tensor basis. Its gradient cannot vanish on a set of positive Lebesgue measure, by the zero-set property of a nonzero polynomial, obtained by induction in the variables. The limiting integral is therefore positive, a contradiction. This proves (2b) using just the chord directions.

**Physical gain.** For $v=\nabla f$ put $Q=\mathbb E|\nabla f|^2$. Each ambient component is still of bounded degree per link after tangent projection. Section 2a gives $A\le C_{M,d}\beta Q$. If $\operatorname{Var} f>0$, then

$$
 \frac{|\langle j,f\rangle|^2}{A}=\frac{Q^2}{A}
 \ge c_{M,B,d}\operatorname{Var} f.
$$

Apply [the divergence bound](odd.md) to centered $f$. It follows that $\|Tf\|^2\le(1-c_{M,B,d})\|f\|^2$. The response $(Q/A)j$ reduces squared error by at least $Q^2/A$ at squared current cost at most $Q^2/A$, with the same one-face collar as in [Plaquettes §3a](plaquettes.md#3a-a-local-infinitesimal-correction-at-every-weak-coupling). Neither the graph bound nor the degree bound here is uniform under physical rescaling.

## 3. Transport across many layers

A different trial can use all $r-1$ interior layers without evaluating a conditional distribution. Let $\alpha_0=1$, $\alpha_r=0$ and

$$
 W^\alpha=W_0-\sum_{k=1}^{r-1}\alpha_k(Z_k-Z_{-k}).
$$

Every added term pairs to zero with every word starting at $r$, by integration by parts on the moved slice. The ordinary price is exactly

$$
 Q_r(\alpha)=\tfrac12\mathbb E(W^\alpha)^2
 =J+A\sum_{k=1}^{r-1}\alpha_k^2-2L\sum_{k=0}^{r-1}\alpha_k\alpha_{k+1}. \tag{3}
$$

Indeed $Z_k$ pairs to zero with $Z_\ell$ for $|k-\ell|>1$. Differentiating the temporal interaction once gives $\mathbb E Z_k Z_{k+1}=-L$ and $\mathbb E W_0 Z_1=L$, with the opposite sign at $-1$. The argument uses real scalar fields on the path obtained by contracting tangent vectors in the temporal frame. One can first work on periodic time intervals longer than twice the slab plus a collar.

In the chain, endpoint conditioning gives $J_r\le Q_r(\alpha)$. In the OS formulation, for every physical $g$,

$$
 |\langle T^r j,g\rangle|^2\le
 Q_r(\alpha)(\|g\|^2-\|T^r g\|^2). \tag{4}
$$

Indeed the response to $F_r$ equals $\mathbb E W_0 F_r=\mathbb E W^\alpha F_r$. Apply [the odd-probe inequality](odd.md). Neither endpoint conditioning nor a vacuum wavefunction is needed in (4).

The same calculus works for arbitrary preselected interior fields $v_k$. Replace $\alpha_k Z_k$ by $Z_k(v_k)$ with the reflected copy on the negative side. The quadratic cost becomes
$J(v_0)+\sum_{k=1}^{r-1} A(v_k)-2t\sum_{k=0}^{r-2}\mathbb E\,v_k(X_0)\cdot v_{k+1}(X_1)$
with $v_0=v$. Thus a finite basis gives a block tridiagonal minimization with only adjacent-layer entries.

**Scalar optimum.** We have $A\ge2|L|$ by the variance of long sums of $Z_k$ with constant or alternating signs. Also $L\ge0$ in the chain by positivity of the transfer applied componentwise. The positive sign in periodic local limits follows from the midpoint argument below. If $L<0$ in a more general state, first alternate the signs of $\alpha_k$ so that the following minimization uses $|L|$ in place of $L$, including in (5). For $L>0$, $A>2L$, define $\gamma>0$ by $\cosh\gamma=A/(2L)$. The minimizer and value are

$$
 \alpha_k=\frac{\sinh((r-k)\gamma)}{\sinh(r\gamma)},\qquad
 Q_r^*=J-L\alpha_1
 =\frac{\sqrt{A^2-4L^2}\coth(r\gamma)-H}{2}.
$$

These follow by solving $A\alpha_k=L(\alpha_{k-1}+\alpha_{k+1})$ and summing against $\alpha_k$. For $L=0$ the optimal cost is $J$. At $A=2L>0$ use $\alpha_k=1-k/r$, giving $L/r-H/2$. Positivity for every $r$ forces $H=0$ in this case. In all cases,

$$
 \boxed{0\le Q_\infty^*=\tfrac12(\sqrt{A^2-4L^2}-H),\qquad
 Q_r^*\le Q_\infty^*+L/r .} \tag{5}
$$

For positive $\gamma$ the excess is $L e^{-\gamma}/\sum_{k=0}^{r-1}e^{2k\gamma}$. In particular $L^2\le J(J+H)$. Equality is exactly the vanishing of the scalar remainder. For a variance-one Gaussian chain with correlation $\rho\in(0,1)$ and the constant unit displacement, the corresponding nearest-neighbor interaction gives $L=\rho/(1-\rho^2)$, $H=1$, $J=\rho^2/(1-\rho^2)$. Formula (3) then gives the exact $r$-step Fisher information $\rho^{2r}/(1-\rho^{2r})$. One cannot infer equality for Wilson fields.

## 4. A lower bound on the adjacent-layer entry

Here we use the chain or a local limit of even periodic tori, or assume the midpoint positivity (7) separately. We do not infer (7) from reflection positivity for gauge-invariant half-space labels alone. In this setting the scalar trial also gives a uniform saving. For the physical plaquette gradients and sufficiently large $\beta$,

$$
 L\ge cD,\qquad Q_2^*=J-L^2/A\le(1-\eta')J \tag{6}
$$

for an absolute $\eta'>0$ and $D>0$. This version needs just the ratio $L/A$ as the coefficient of $Z_1-Z_{-1}$. The proof uses a midpoint in the ambient quaternion coordinates.

Write $X=X_0$, $Y=X_1$, $m=(X+Y)/2$. Introduce independent Gaussian noise $\xi$ on the ambient link coordinates, of covariance $(4\beta)^{-1}I$, and set $M=m+\xi$. Reflection at this midpoint gives, for any square-integrable equivariant vector test $w$ in the ambient space,

$$
 \mathbb E\,v(X)\cdot v(Y)\ge0,\qquad
 |\mathbb E\,v(X)\cdot w(M)|^2
 \le \mathbb E\,v(X)\cdot v(Y)\ \mathbb E|w(M)|^2 . \tag{7}
$$

Indeed $e^{\beta X\cdot Y}$ is a constant times the integral of
$e^{-\beta|X-M|^2}e^{-\beta|Y-M|^2}\,dM$ since the norms of the endpoints are fixed. In the chain the two endpoints are conditionally independent and identically distributed given $M$. For a periodic torus fix the temporal links across this seam to the identity by a change of variables, transporting $Y$ accordingly. The gauge invariance of the contractions allows this change. At the opposite seam, integrate its temporal links, giving the positive gauge-averaged kernel of [Plaquettes §1](plaquettes.md). For fixed $M$, the remaining pairing of left and right half-box functions is positive semidefinite by that kernel. Apply it componentwise to $v(X)-s w(M)$ and its reflection for real $s$, then integrate $M$. Nonnegativity of the resulting quadratic proves (7). Local limits follow after Gaussian integration since the tests used below are bounded and continuous.

Extend $v$ smoothly to an equivariant $w$ on the ambient space with bounded derivatives term by term. For example write each plaquette contribution at edge $e$ as the tangent projection $(I-x_e x_e^\top)$ of the signed three-link product. Use this same polynomial on the ambient variables multiplied by smooth radial cutoffs equal to one on the unit balls and zero outside radius two. Each unit-coefficient term involves four inputs, has uniformly bounded first and second derivatives and contributes on four edges. Set $U=(v(X)+v(Y))/2$. Then

$$
 \mathbb E|U-w(m)|^2\le CD/\beta^2,\quad
 \mathbb E|\mathbb E_\xi w(M)-w(m)|^2\le CD/\beta^2,\quad
 \mathbb E|w(M)-w(m)|^2\le CD/\beta .
$$

For the first inequality Taylor expand symmetrically at $m$. The squared error of a unit-coefficient term is bounded by a constant times the sum of $|X_e-Y_e|^4=4(F_e^{\rm time})^2$ on the face. For the second use zero noise mean and the bounded Hessian in sixteen real coordinates per face. For the last use the bounded first derivative. In each squared sum at most four contributions meet an output edge.

Reflection gives $\mathbb E\,v(X)\cdot w(M)=\mathbb E\,U\cdot w(M)$. By (7), $\mathbb E|U|^2\ge Q/2$, and the upper bound is $Q$. The estimates above yield

$$
 \mathbb E\,v(X)\cdot w(M)\ge Q/2-C\sqrt{QD}/\beta,\qquad
 \mathbb E|w(M)|^2\le CD/\beta .
$$

Use $Q\ge cD/\beta$ and (7) to get $L\ge c'D$. Equation (6) follows from $A\le CD$. This argument also applies to a field family with the same midpoint approximation bounds and two-sided control of $Q$.

## 5. A sector where the cost decays to zero

Return to the finite spatial torus and any spatial Wilson couplings. Let $\omega_z$ be fixed imaginary quaternions on the vertices, and let $v$ generate the simultaneous gauge rotation $g_z(s)=e^{s\omega_z}$,

$$
 v_e(x)=\omega_{o(e)}x_e-x_e\omega_{d(e)},\qquad
 C_\omega=\sum_e (|\omega_{o(e)}|+|\omega_{d(e)}|)^2 .
$$

The slice law is invariant, so $h=0$. Also $S_1(X_1,X_0)=-S_1(X_0,X_1)$ by simultaneous invariance of the temporal interaction, since all slice factors are invariant separately. Thus $Z_k$ is the difference of two consecutive one-step scores, which are orthogonal increments. In particular $L=J$ and $Q_\infty^*=0$. Even **pointwise** in the starting configuration,

$$
 I_r(x;v)\le t C_\omega/r. \tag{8}
$$

To see this, differentiate along the rotated initial condition in the integral for $P^r(x,y)$. Change each intermediate integration variable by the rotation with parameter $(1-k/r)s$ on layer $k$. Equivariance leaves the derivative of each transition logarithm equal to $S_1(X_k,X_{k+1})/r$. The sum before endpoint conditioning has orthogonal increments conditional on $X_0$ because each step has conditional mean zero. The one-step second moment is minus the expected second logarithmic derivative, by normalization. Only $t\,x\cdot Y$ changes under the initial rotation and the acceleration on each edge has norm at most $(|\omega_{o(e)}|+|\omega_{d(e)}|)^2$. This proves (8).

There are two stronger consequences for a **single** vertex $z$. Its gauge group acts freely because one incident link fixes the group parameter. The induced Haar coordinate is a unit $S^3$. For unit $\omega_z$, $C_\omega=6$.

* Let $\Pi_z$ average this group action and let $\Pi$ average the full spatial gauge group. For every $f$ with $\Pi_z f=0$, apply the round $S^3$ Poincaré inequality on each orbit to $Pf$. The constant is $1/3$, from the first positive spherical harmonic eigenvalue. The three angular derivatives satisfy the conditional score bound by Cauchy–Schwarz. This gives
  $$
  \|Pf\|^2\le 2t(\|f\|^2-\|Pf\|^2).
  $$
  Indeed the squared derivative in every unit angular direction is bounded by $6t\,\operatorname{Var}_{P(x,\cdot)} f$. Take the supremum over directions pointwise to bound the squared angular gradient and use $\Pi_z Pf=0$. The $\Pi_z$ commute with each other and with $P$. Decomposing into their joint ranges and kernels therefore gives
  $$
   \|P^r(I-\Pi)\|^2\le(2t/(1+2t))^r .
  $$
* Put $n=\lceil12t\rceil$. For the unit single-vertex generator one also has
  $$
   I_r(x;v)\le\frac{6t}{n}\left(\frac34\right)^{\lfloor(r-n)/(2n)\rfloor}
   \qquad(r\ge n).
  $$
  For a proof, decompose the endpoint into its orbit and a group parameter $g$, choosing a representative by fixing an incident link. The orbit law given $x$ is unchanged by rotating $x$. Equivariance identifies the input angular scores with the negative output angular scores in this parameter. We need the $6t/n$ bound **conditional on the endpoint orbit** to minorize the angular density. In fact condition on the entire sequence of orbits starting at the fixed initial slice. The group increments $g_j^{-1}g_{j+1}$ are then independent. In the product of path densities all factors except the touching temporal bonds are independent of these variables. Each increment has a density proportional to $\exp(a_j\cdot g)$ with $|a_j|\le6t$, since each of the six touching bonds contributes one linear functional of norm $t$. Orbit disintegration uses Haar at each layer by invariance. The normalizers of these densities depend only on the orbits. The same interpolation proof as (8) applies conditionally, with each step contributing at most $6t$ per unit generator.

  For any such sequence of $n$ increments let $p$ be their product density relative to Haar. The sum of its three angular informations is at most $18t/n$. Haar Poincaré applied to $\sqrt p$ gives
  $\|\sqrt p-1\|_2^2\le2\operatorname{Var}\sqrt p\le3t/n\le1/4$.
  Thus for any two consecutive $n$-step densities $p,q$, the functions $\sqrt{p(u)}$ and $\sqrt{q(u^{-1}g)}$ are at distance at most one in Haar $L^2$, hence have inner product at least $1/2$. Cauchy–Schwarz gives $(p*q)(g)\ge1/4$ for every $g$. Each subsequent block of $2n$ increments therefore mixes in Haar with probability $1/4$. The input information decreases by at least that fraction by conditioning on the mixture choice, since the Haar branch has zero score. Further increments cannot increase it. Finally average over orbit paths, whose laws are independent of the initial group parameter.

For a physical slice observable $f$, $df(v)=0$ along these rotations. The last bounds isolate exactly the part of the unprojected motion for which symmetry supplies long-time control.

## 6. What remains for a surviving source

Equations (3) and (4) yield a finite local test at a depth $r$ approaching a fixed physical time. If $F$ is a centered future word with class $g\ne0$, its overlap fraction for this trial is

$$
 \frac{|\mathbb E W_0 F_r|^2}{Q_r^*\,\|g\|^2}
 \le 1-\frac{\|T^r g\|^2}{\|g\|^2}
 \qquad(Q_r^*>0).
$$

The numerator is unchanged by every interior correction above. A uniform positive lower bound on the fraction, with fields chosen for all surviving combinations, would be sufficient by [Odd](odd.md). A vanishing numerator cannot be repaired by lowering the price alone. The gains (1) and (6) hold at weak coupling on a fixed family of physical deformations. They give no repeated factor on successive blocks because the conditioned score need no longer be linear in the adjacent links. The estimates leave the surviving-state overlap and the four-dimensional continuum problem open.
