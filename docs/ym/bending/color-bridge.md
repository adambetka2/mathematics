# The same balanced deformation on two coupling trajectories

16 December 2026 · [Joint color obstruction](color-cost.md) · [Local comparison](patch-cost.md) · [Fast tuning](fast-tuning.md) · [Conditional path estimate](thin-loops.md)

**Paper result for continuous time.** Take two extended color disturbances and make a gauge singlet by comparing them through a path. Apply alternating half-period translations to impose all three balance conditions. On a logarithmically tuned sequence the cost of making this change along a bare line diverges, and its low-energy spectral weight vanishes even after normalizing the equal-time state. On the fast trajectory of [Fast tuning](fast-tuning.md) there are examples of this very form with vanishing cost. The difference is the accumulated random change of color along the line. This mechanism is specific to nontrivial adjoint transport. Most gauge singlets need not use one unshared line in this way.

## 1. An energy and spectral bound independent of how each end is dressed

Use the convention of [Color cost](color-cost.md). For $1\le j\le J$ let $P_j$ be an ordered product of links with at least $m$ selected crossings per product. Each selected link is used once and only by its own product. No two selected links share a face. Between them there can be arbitrary SU(2) factors depending on all unselected links. At the two ends allow arbitrary measurable color vectors $X_j,Y_j$ built from the unselected links, transforming at their endpoints. Include all signs and coefficients in these vectors. Put
$$
 B_j=X_j\cdot\operatorname{Ad}_{P_j}Y_j,\quad
 W=\sum_j B_j,\quad D=\mathbb E_\rho\sum_j |X_j|^2|Y_j|^2.
$$
Assume $0<D<\infty$ and a form-domain $W$ for the energy assertion. Further require the desired center symmetry of the end data for a neutral use. The bridge itself is center blind.

Fix an electric duration $u>0$ on either side of the measurement. Define
$$
 A=\sqrt{2b}\coth(\sqrt{2b}\,u),\qquad
 \alpha=(1+2/A)^{-m/2},\qquad \zeta=(1+6/A)^{-m/2}
$$
with $A=1/u$ at $b=0$. Write $d_\pm=(1\pm2\zeta)/3\pm(J-1)\alpha^2$, using the same sign twice. Then
$$
 \boxed{\quad d_-D\le\|W\|^2\le d_+ D,\qquad
 \mathcal Q(W)\ \ge\ \kappa m\,\tfrac23(1-\zeta)D .\quad}        \tag{1}
$$
Also, for the normalized centered vector $\widehat W=(W-\mathbb E_\rho W)/\sqrt{\operatorname{Var}_\rho W}$, assuming $d_->J\alpha^2$,
$$
 \left\|\mathbf1_{[0,E]}(\kappa A_\rho)\widehat W\right\|
 \le e^{Eu/\kappa}\frac{\sqrt J\,\alpha}{\sqrt{d_--J\alpha^2}},
 \qquad A_\rho=\Psi^{-1}(H-E_0)\Psi/\kappa .                     \tag{2}
$$
The constants only see spins one and two. No truncation of the unselected links or of the interacting vacuum is made.

**Proof.** In the stationary ground-state path on $[-u,u]$ in electric time condition on the complete endpoints and the unselected link histories. The Feynman–Kac density factors over the selected Brownian bridges because no face touches two selected links. The midpoint laws have $\nabla^2\log p\ge-A$ by the scalar parabolic comparison in [Thin loops, §2](thin-loops.md#2-condition-on-the-two-ends-of-a-slab). For clarity, each half kernel satisfies $\partial_t q=\Delta q+b\,w(t,U)q$ with $w$ a linear quaternion functional of norm at most four. The minimum of a unit invariant second derivative of $\log q$ is governed from below by $y'=2y^2-b$ with initial lower barrier $-\infty$. Adding the two bounds at $u$ gives $-A$.

Haar integration by parts bounds the covariance matrix of the three one-link log derivatives by $AI$. Applying it again to a unit vector in a representation of Casimir $c$ bounds the squared mean vector by $A/(A+c)$, as in [Thin loops, §3](thin-loops.md#3-random-rotations-along-a-path). Conditional independence multiplies the bounds on the selected links, also for inverse links. On ordinary colors $c=2$. On symmetric traceless $3\times3$ tensors $c=6$, since this is spin two. Each direction-square tensor splits into a trace and a traceless part,
$$
 xx^\top=|x|^2 I/3+S_x,\qquad \|S_x\|_{\rm HS}^2=2|x|^4/3 .
$$
Thus conditional on the specified exterior, writing $H_j=|X_j||Y_j|$,
$$
 |\mathbb E B_j|\le\alpha H_j,\qquad
 |\mathbb E B_j^2-H_j^2/3|\le\tfrac23\zeta H_j^2 .
$$
The products are conditionally independent. The cross terms in $\mathbb E W^2$ therefore cost at most $(J-1)\alpha^2\sum H_j^2$ by Cauchy–Schwarz. This proves the norm comparison.

An infinitesimal left rotation on any selected link acts in color as a cross product in a rotated orthonormal frame. Consequently
$$
 \sum_{a=1}^3 |D_{e,a} W|^2=|X_j|^2 |Y_j|^2-B_j^2
$$
on that link. Sum, discard the unselected derivative costs and use the upper bound for the individual second moments. This gives (1). For (2) the conditional mean of $W$ has squared norm at most $J\alpha^2D$. Projecting to just the earlier time endpoint and centering cannot increase it, while $\operatorname{Var} W\ge(d_--J\alpha^2)D$. Apply the spectral theorem. In an abelian theory the adjoint transporter is identity and the derivative on the selected links vanishes.

## 2. A concrete bounded sign-changing shape

Use two small cubes of side $r$ in a larger cube of side $3r$. Their roots are $0$ and $2r\hat1$. Use the coordinate tree with axis 1 first. Its path to the second cube is the straight line along axis 1, followed by that cube's own coordinate tree. In each small cube use the color observation $X_r$ of [Fast tuning, §1](fast-tuning.md#1-a-low-cost-gauge-singlet-in-one-cube). Denote the two observations by $X,Y$. Choose their currents so that their cross covariance in the flat Gaussian comparison is zero. This deterministic choice is possible as follows.

Fix the first current. In the second cube use two smooth currents with disjoint supports constructed as in that proof. Normalize them in ordinary link norm. A unit real linear combination kills the single cross covariance with the first current before normalization by the positive standard deviations. Color symmetry gives the same scalar condition for every color. The combination retains $\|J_0v\|\le C/r$ and the coefficient bound. Both sets of chord entries occur in the larger tree. Computing the second cube's chords from the first root conjugates them by the straight connecting path $P$. The flat linear effect of this conjugation is zero at identity, so (2) of the fast-tuning note also computes their variances in the larger tree.

Set
$$
 w(x)=\frac{x}{\sqrt{\delta^2+|x|^2}},\qquad
 F=w(X)\cdot\operatorname{Ad}_{P} w(Y).
$$
To keep the normalized state bounded on **both** trajectories, use the following common rule. Start at $\delta=1/2$ and halve until $\mathbb E_\rho |w(X)|^2|w(Y)|^2\ge 1/2$. This finite cutoff choice exists. Each nonzero current gives an analytic vector with nonzero derivative at identity, hence its zero set has measure zero. Dominated convergence gives the required expectation tending to one as $\delta\downarrow0$. Fix this scalar before differentiating in the link variables. On the fast trajectory no halving is needed for all sufficiently large $n$.

Translate this entire reading into the eight half-period positions and use the alternating sum $W$ and normalized $u_r=W/\|W\|$ from [Fast tuning, §2](fast-tuning.md#2-impose-all-three-translation-constraints-exactly). It is gauge invariant, neutral and exactly negated by a half-period translation on *each* axis. Select the $r$ links of the connector from $r\hat1$ up to $2r\hat1$. None belongs to either cube, and distinct consecutive collinear links share no elementary face. The initial segment from $0$ to $r\hat1$ can be absorbed into the first endpoint. Take $N$ even and sufficiently large to separate all eight copies.

## 3. What differs as the cutoff is removed?

**Logarithmic regime.** Take $b=B/g_0^4$, $\kappa=g_0^2/(2a)$ with $B>0$ fixed and $g_0^{-2}$ of order $\log(1/a)$. Let $r$ be at least a fixed positive physical distance in lattice units, so $r\ge R/a$. Take $u=1/\sqrt b$ in (1). Both $\alpha,\zeta$ go to zero since $r/\sqrt b\to\infty$. In fact the conclusions hold for every $r\gg\sqrt b$ at fixed $J$. Then
$$
 \boxed{\quad \mathcal Q(u_r)\ge(2-o(1))\kappa r,\qquad
             \|\mathbf1_{[0,E]}(\kappa A_\rho) u_r\|\to0
                       \quad\text{for every fixed }E .\quad}      \tag{3}
$$
At fixed physical separation the energy cost grows at least on the scale $g_0^2 R/a^2$. In (1) the common rule guarantees $D\ge4$ with $J=8$. Thus $\liminf\|W\|^2\ge4/3$, giving $\|u_r\|_\infty\le8$ eventually as well as exact balance and unit norm. Even with the original fixed regularization, (3) holds whenever $D>0$, however small.

**Fast regime.** Take $s_n=n^{-120},a_n=1/n,N_n=200n^{27}$, $\kappa_n=s_n^2/(2a_n)$ as before, and $r_n=\lfloor n^2/3\rfloor$ so the larger cube is still within the comparison. In the frame of the first root the two vectors converge jointly to independent standard three-dimensional normals by [Patch cost](patch-cost.md) and the covariance choice. Rotation of the second vector leaves its length unchanged. This also holds jointly for the eight copies by the finite-range comparison of [Fast tuning](fast-tuning.md). For a standard normal vector $Z$ and the initial choice $\delta=1/2$,
$\mathbb E|w(Z)|^2\ge1-\mathbb E|Z|^{-2}/4=3/4$.
Rotational symmetry and independence give
$$
 \mathbb E F\to0,\quad
 \mathbb E F^2\to\tfrac13(\mathbb E|w(Z)|^2)^2\ge3/16,\quad
 \liminf\|W\|^2\ge3/2 .
$$
Hence $\|u_r\|_\infty\le8$ eventually. Endpoint derivatives contribute at most $C\kappa\sqrt b/r$ by the derivative estimate of the fast-tuning note and boundedness of $w,Dw$. Derivatives of the whole connector cost at most $C\kappa r$, since each link appears only once in it. Use the triangle inequality also on links shared with the first cube. Thus
$$
 \boxed{\quad\mathcal Q(u_r)\le C\kappa(\sqrt b/r+r)\to0.\quad}    \tag{4}
$$
Here $r/\sqrt b$ tends to zero, the opposite ordering from (3).

**Limitation.** A dynamical state can spread its parallel transport over a broad region or form a singlet without an identifiable unshared line. Neither (1) nor (3) bounds such a state. Also an arbitrarily small low-energy component could be enhanced by long time propagation followed by normalization. The general cost in [the balanced test](balanced-signs.md) remains open. This comparison separates a genuine non-Abelian energy mechanism from the further assertion that every possible local packet must pay it.
