# A bound on the signed vacuum term for spatial sums

[Full lattice and trace constraints](glued-cubes.md) · [Vacuum balance](response/vacuum.md) · [Growing packets](locality/packets.md)

Paper derivation for review. The Hamiltonian is the continuous-time spatial SU(2) Wilson Hamiltonian on an even periodic three-torus of side $N\ge12$. We work at finite cutoff throughout. The time variable here is **not** physical time.

## 1. Statement

Keep the notation and orientations of [the star calculation](glued-cubes.md). Let
$$
 H=(-\Delta+s^2 V-E_0)/s,\qquad H\psi=0,\qquad d\rho=\psi^2dU,
 \qquad \varepsilon=s^{-1/2}.
$$
Write $K=\psi^{-1}H\psi$ for the ground transform. Use the rescaled product metric $s\,g$, with orthonormal derivations $D_i=\varepsilon X_i$ and gradient, Hessian and Laplacian denoted by $D,D^2,\Delta_s$. Thus $H=-\Delta_s+U-E_0/s$ with $U=sV$. Let
$$
 f=\sum_p b_p s(1-x_p)+\sum_{p\sim q}a_{pq}s z_{pq},\qquad
 A=\sum_p b_p^2+\sum_{p\sim q}a_{pq}^2 .
$$
Remove the three exceptional coefficient directions (1) per cube from $a$. The $b_p$ are unrestricted. This includes arbitrary spatial sums of the symmetric bent-pair source and arbitrary planar pairs. Coefficients, signs and support can vary with the cutoff. The following moment argument is for the quadratic sources, with no quartic commutator source.

Use $M_j=\langle f\psi,H^j f\psi\rangle$ for $j>0$. Centering does not change these moments. At sufficiently large $s$ the estimates are
$$
 \boxed{\qquad M_1\le C A,\quad M_3\ge c A,\quad M_5\le C A.\qquad} \tag{1}
$$
In particular there are absolute $0<l<L<\infty$ with
$$
 \boxed{\quad\|\mathbf1_{[l,L]}(H)f\psi\|^2\ge c_0 A.\quad} \tag{2}
$$
Indeed the portions of $M_3$ below $l$ and above $L$ are bounded by $l^2 M_1$ and $L^{-2}M_5$. Choose the endpoints so together these cost at most half the lower bound. On the remaining interval divide by $L^3$.

Set $f_t=e^{-tK/2}f$, $Q_t=\langle|D f_t|^2\rangle_\rho$ and $G_t=\langle\|D^2 f_t\|_{\rm HS}^2\rangle_\rho$. For $A>0$ the signed conclusion is
$$
 \boxed{\quad
 \frac{2\langle D^2\log\psi(D f_t,D f_t)\rangle_\rho}{Q_t}
 \le \frac{G_t}{Q_t}+\frac1{2s}-c_1 e^{-Lt},
 \qquad t\ge0.\quad} \tag{3}
$$
This follows by the integrated Bochner identity since $\|K f_t\|^2\ge l^2 c_0 e^{-Lt} A$ while $Q_t\le M_1$. The Ricci constant in the rescaled metric is $1/(2s)$. The gain is uniform for bounded rescaled times, including coherent spatial sums over arbitrarily many overlapping cubes. It decays at large rescaled time. The distinction matters for the physical question in §6.

## 2. Local moments without a volume loss

We give details of the required vacuum tails. The bump trial and the second derivative estimate in [§4 of the star calculation](glued-cubes.md#4-a-local-lower-bound-for-the-actual-law) give $E_0/s\le C n$ for $n=N^3$ and $D^2\log\psi\ge-Cg_s$, $g_s=s g$. The plaquette product rule gives $|DU|^2\le C U$, by bounded incidence and $1-x_p^2\le2(1-x_p)$.

Test the ground-state equation with $e^{2\alpha U}\psi$ and complete the square. For small fixed $\alpha>0$,
$$
 0=\|D(e^{\alpha U}\psi)\|^2+
 \langle (U-E_0/s-\alpha^2 |DU|^2)e^{2\alpha U}\rangle_\rho .
$$
Thus the mean of $U$ tilted by $e^{2\alpha U}$ is at most $C n$ throughout a fixed interval from zero. Integrating gives $\log\langle e^{2\alpha U}\rangle_\rho\le C n$.

The spatial reflection inequality gives the local strengthening
$$
 \langle e^{2\alpha s(1-x_p)}\rangle_\rho
 \le\langle e^{2\alpha s\sum_{q\parallel p}(1-x_q)}\rangle_\rho^{1/n}
 \le C . \tag{4}
$$
Here parallel includes all translates of that single orientation. We record why the equal-time comparison applies. At fixed finite size and fixed $s$, approximate the vacuum by propagation from the constant function on the two halves of an open Euclidean slab. For the unscaled Hamiltonian use symmetric steps $e^{-\delta s^2V/2}e^{\delta\Delta}e^{-\delta s^2V/2}$. Projection onto the gauge invariants commutes with every factor and can be inserted at every step. The Haar variables of those projections serve as temporal links, giving central heat-kernel weights for temporal plaquettes. The spatial factors have nonnegative couplings including the endpoint halves. The product converges at fixed slab time by bounded perturbation of the heat semigroup. Taking the slab time to infinity then gives $\rho$ by positivity and the isolated ground state at fixed volume.

For each spatial direction cut halfway between successive layers of centers of the marked orientation. These are site cuts along directions in the plaquette and link cuts in the remaining direction. At site cuts condition on tangential links in the two cutting planes and apply Cauchy–Schwarz. At a link cut each crossing plaquette is a kernel between a boundary link and its reflected partner up to gauge transformations by the crossing links. The electric heat kernel is positive semidefinite by its semigroup square. The spatial dot exponential is positive semidefinite by its tensor series. Their product commutes with simultaneous boundary gauge transformations, and averaging a boundary argument by the crossing variables is the commuting orthogonal projection. Both seams therefore give positive kernels. All marks lie wholly on one side or the other.

For completeness, in a single direction normalize each possible layer label by the $N$th root of the expectation with all layers carrying that label. Take a maximizing array of normalized labels. Reflection Cauchy–Schwarz makes either reflected double of a maximizing half another maximizer. Starting with a constant run, double its length by taking a half starting at its boundary until a whole half is constant. The next reflection gives a constant maximizer of value one. Apply this inequality in the three directions to the labels with and without the mark. This proves (4) before either limit and hence also in the vacuum. No uniform convergence of the slab approximation is used.

For $g_i=D_i\log\psi$ and any $k\ge1$, integration by parts and the lower Hessian bound give
$$
 2\langle g_i^{2k}\rangle_\rho
 =-(2k-1)\langle g_i^{2k-2}D_i g_i\rangle_\rho
 \le C(2k-1)\langle g_i^{2k-2}\rangle_\rho .
$$
In addition
$$
 K g_i=-D_i U,\qquad \langle |D g_i|^2\rangle_\rho
 =\tfrac12\langle D_i^2 U\rangle_\rho\le C. \tag{5}
$$
The first identity uses the Killing property of $D_i$ in the log ground equation. These bounds imply $\|D_iD_j\psi\|_{L^2(dU)}\le C$ for each ordered pair. All fixed moments of $D_i U$ are bounded by (4) and bounded incidence. Each iterated derivative of $U$ of order $k\ge2$ in fixed frame directions is bounded pointwise by $C_k\varepsilon^{k-2}$, since each summand is a half trace.

## 3. The Hessian of a source detects its coefficients

Write $v=Df$, $B=D^2 f$ as a symmetric endomorphism, and $g=D\log\psi$. At a link $e$ let $r_e$ be the sum of absolute coefficients of terms using that link. Then $\sum_e r_e^2\le C A$. Each component of $v_e$ has $L^p(\rho)$ norm at most $C_p r_e$ for every fixed finite $p$, by (4) and the factors $u_p$ in $z_{pq}$. This proves $M_1\le C A$. Each row of $B$ has bounded spatial support and size at most $C r_e$. The next covariant derivative has size at most $C\varepsilon r_e$ per nonzero entry with the same bounded incidence. Indeed the structure constants of the scaled frame are $O(\varepsilon)$ and the unscaled functions are smooth polynomials on fixed patches.

There is also a lower bound
$$
 \langle \|B\|_{\rm HS}^2\rangle_\rho\ge c A. \tag{6}
$$
To see it, apply the chart comparison (8) of [the star calculation](glued-cubes.md) to the row norms on each star. In the limit the Hessian is the constant Hessian of the quadratic expression in the linear curls. If a local star row block vanishes, (5) of that calculation vanishes for its remote tests. The finite-dimensional comparison there bounds the squared bent and coplanar coefficient norm by a constant times the sum of limiting squared row norms. The diagonal face terms do not contribute to any remote test. For a face coefficient $b_p$, choose two opposite edges in that face. The corresponding Hessian block of the trace sum is $\pm b_p I_3/4$ at linear order, since no other face uses both edges. The adjacent-pair contributions to these blocks cost at most $C\sum a_{pq}^2$ in squared norm by bounded overlap. This controls the remaining coefficients. As before the chart errors in summed squared norms are at most $C\varepsilon A$.

The log derivative cannot be small in all the directions just identified. In the scaled metric integrate the divergence of $Bv$ against $\rho$:
$$
 2\langle Bg,v\rangle_\rho
 =-\langle\|B\|_{\rm HS}^2\rangle_\rho
 -\langle\operatorname{div} B,v\rangle_\rho .
$$
The last term costs at most $C\varepsilon A$ by the third derivative bound. Cauchy–Schwarz and (6) imply
$$
 \boxed{\quad \langle|Bg|^2\rangle_\rho\ge c A .\quad} \tag{7}
$$
This lower bound uses the vacuum score, but avoids any ansatz for the wavefunction.

## 4. Third moment from a second variation of the vacuum

Push the vacuum probability forward by $\Phi_r(x)=\exp_x(r v(x))$ in the scaled metric, using the Riemannian exponential. Let $\psi_r$ be the positive square root of the new density. The maps are diffeomorphisms for sufficiently small $r$ at each fixed cutoff. Differentiating gives
$$
 \dot\psi_0=-(v\cdot D+\tfrac12\operatorname{div} v)\psi
 =\tfrac12 H(f\psi).
$$
Consequently the coefficient of $r^2$ in $\langle\psi_r,H\psi_r\rangle$ is exactly $M_3/4$. The variation uses the acceleration of a geodesic, avoiding a derivative of the force along the acceleration of a general flow.

In parallel frames the Jacobi equation gives
$$
 d\Phi_r=I+r B-r^2 R_v/2+O(r^3),\quad
 \log J_r=r d-r^2 k/2+O(r^3),
$$
where $R_v w=R(w,v)v$, $d=\operatorname{div}v$, $k=\operatorname{tr}(B^2)+\operatorname{Ric}(v,v)$ and $J_r$ is the volume Jacobian. Our sign gives $R_v\ge0$ on products of round spheres. The kinetic energy of the new square root is
$$
 \left\langle\left|(d\Phi_r)^{-t}(g-\tfrac12 D\log J_r)\right|^2\right\rangle_\rho .
$$
Expanding the inverse and the potential along geodesics gives the exact identity
$$
 \frac{M_3}{4}=\left\langle
 3|Bg|^2+\langle g,R_vg\rangle
 +2\langle Bg,Dd\rangle+\tfrac12\langle g,Dk\rangle
 +\tfrac14|Dd|^2+\tfrac12 D^2 U(v,v)\right\rangle_\rho . \tag{8}
$$
In this formula outer angle brackets mean vacuum expectation and inner ones mean metric contractions. No uniform remainder in $r$ is required.

The $Dd$ cross term costs $O(\varepsilon A)$ by the third derivative bound, the score moments and bounded incidence. For $Dk$, each derivative of $\operatorname{tr} B^2$ is a sum of products of one second and one third derivative. Summing its contraction with the score costs $C\varepsilon A$ by the same local bounds. The Ricci derivative term costs $C\varepsilon^2 A$ since $\operatorname{Ric}=\varepsilon^2 g_s/2$.

For a face, $1-x_p=|U_p-1|^2/2$. Its Hessian is a positive squared derivative plus a remainder bounded below, after scaling, by
$$
 -C|U_p-1|\sum_{e\in p}|v_e|^2 .
$$
The second derivative of the quaternion product contributes $O(\varepsilon^2)$ and the coefficient $s$ cancels it. The expected sum of the negative bounds is at most $C\varepsilon A$ by (4) and the fourth moments of $v_e$. Thus (7) and (8) prove $M_3\ge c A$. Every error estimate is local even for sources with no bound on their total spatial extent.

## 5. Fifth moment from locality of odd moments

Let $P=[H,[H,f]]$ with $f$ acting by multiplication. It is formally self-adjoint and $P\psi=H^2(f\psi)$. Hence
$$
 M_5=\tfrac12\langle\psi,[P,[H,P]]\psi\rangle . \tag{9}
$$
Work on smooth functions at each finite cutoff. The apparent global constant in $H$ drops out. Write $f=\sum_i c_i f_i$ with one scaled face or pair per $i$. The corresponding $P_i$ uses a bounded neighborhood of that term, as does $[H,P_i]$. Therefore only boundedly many $j$ per $i$ contribute to $[P_j,[H,P_i]]$. We give the derivative count to ensure the surviving terms cost $O(1)$ as $s$ grows.

In ordered scaled frame derivatives write $P_i=L_i+q_i$ with $L_i=[-\Delta_s,[-\Delta_s,f_i]]$ and $q_i=2 D f_i\cdot DU$ a multiplier. Since each frame field commutes with the Laplacian, $L_i$ has order at most two with bounded coefficients and bounded derivatives of each fixed order. Only derivatives of $f_i$ of order at least two occur in it. The first derivatives of $q_i$ have bounded moments of every fixed order. All derivatives of $q_i$ of order at least two are pointwise bounded. For instance when two derivatives both fall on $DU$, its resulting $O(\varepsilon)$ factor pays for the worst-case $O(1/\varepsilon)$ of $Df_i$. The same bounds hold for $U$ on the local terms where its derivatives occur.

More explicitly, $[H,P_i]$ has an order-three part with bounded coefficients and derivatives from $[-\Delta_s,L_i]$. The rest has order at most one with coefficients of bounded moments and the same property for their derivatives, from $[U,L_i]$ and $[-\Delta_s,q_i]$. In a commutator of orders $r,k$ the top symbols cancel, leaving order at most $r+k-1$. Reordering the frame introduces only bounded structure constants. Commuting again with $L_j$ or $q_j$ thus leaves

* orders four and three with bounded coefficients and derivatives,
* orders two, one and zero with coefficients and fixed-order derivatives bounded in every fixed $L^p(\rho)$.

The multiplier $q_j$ itself always appears differentiated. In the first line integrate by parts at most twice so neither side of the pairing contains more than two derivatives of $\psi$. Use (5) and the score moments. In the second line leave derivatives on one side and pair a coefficient times $\psi$ with at most two derivatives of $\psi$. The $L^2(\rho)$ coefficient bound suffices. This proves an absolute bound per nonzero pair in (9). Summing $2|c_i c_j|\le c_i^2+c_j^2$ gives $M_5\le C A$.

## 6. Which time scale remains?

For $H_{\rm phys}=\kappa(-\Delta+s^2V-E_0)=\kappa s H$, the time in (3) is $t=\kappa s\,T_{\rm phys}$. In the original radius-two metric, writing $\nabla$ for its gradient and $Q^0_t=\langle|\nabla f_t|^2\rangle_\rho$, (3) becomes
$$
 \frac{2\langle\nabla^2\log\psi(\nabla f_t,\nabla f_t)\rangle_\rho}{Q^0_t}
 \le \frac12+\frac{\langle\|\nabla^2 f_t\|_{\rm HS}^2\rangle_\rho}{Q^0_t}
 - c_1 s\exp(-L\kappa s T_{\rm phys}) .
$$
The certified physical ratio is at least $c_1\kappa s\exp(-L\kappa s T_{\rm phys})$. When $\kappa s\to\infty$ it vanishes at every fixed positive physical time. The reason is explicit in (2). The identified spectral weight sits at energies of order $\kappa s$. A second band of arbitrarily small energy can coexist with (1). Neither the fifth-moment estimate nor the volume uniformity removes that possibility.

One useful restriction on future attempts follows. For normalized $g$ in $\mathbf1_{[0,l/2]}(H)$ and a centered source $f$, (2) gives $\|g-f\psi\|^2\ge c_0 A$. Thus successful direct approximation of a low state by these sums forces the coefficient norm to vanish. A useful next test should allow scale-dependent spatial smoothing or a genuinely evolved source and estimate the residual after normalization at positive physical time. No continuum construction or nonzero physical lower edge is claimed.

## 7. A third-moment identity for arbitrary smooth probes

There is a second way to compute $M_3$ which allows higher-order sources. In this section use the **ordered frame** arrays, keeping all bracket terms. With the frame scaled as in §1 set
$$
 v_i=D_i f,\quad A_{ij}=D_j g_i,\quad S=(A+A^t)/2,\quad J=(A-A^t)/2,
 \quad B_{ij}=D_j v_i .
$$
Here $A$ denotes a matrix only in this section. Denote the list of ordered third derivatives by $D_{\rm ord}^3 f$. All norms and pairings of fields below include vacuum averaging. The exact identities are
$$
 D K f=K v-2A v,\qquad
 K A_{ij}=-D_jD_i U+2(AA^t)_{ij}. \tag{10}
$$
In the first formula differentiate the scalar pairing $D\log\psi\cdot D f$ by the Killing field $D_i$. Its Lie derivative differentiates the two functions while preserving the metric. Apply the same commutation to $g_i$ using (5) for the second formula.

For a vector $b$, write $S[b,b]=\langle b,S b\rangle$ including expectation. Then
$$
 \boxed{\begin{aligned}
 M_3={}&\|D_{\rm ord}^3 f\|^2
       -4\sum_j S[D_jv,D_jv]-2\sum_i S[D v_i,D v_i]\\
 &+2\langle v,(D^2 U)v\rangle+\mathcal E,\\
 \mathcal E={}&4(\|Av\|^2-\|A^t v\|^2)-4\langle Kv,Jv\rangle.
 \end{aligned}} \tag{11}
$$
To verify, expand $\|Kv-2Av\|^2$. The symmetric cross term uses
$$
 \langle Kv,Sv\rangle=\sum_j S[D_jv,D_jv]+\tfrac12\langle v,(KS)v\rangle .
$$
By (10) the last matrix contraction involves the potential Hessian and $2\|A^t v\|^2$. For the term $\|Kv\|^2$ apply the first identity (10) separately to each component $v_i$ and integrate by parts. This gives
$$
 \|Kv\|^2=\|D_{\rm ord}^3 f\|^2-2\sum_i S[D v_i,D v_i].
$$
The vectors $D v_i$ are **rows** of $B$ and $D_j v$ are **columns**. The frame commutator satisfies
$$
 B_{ij}-B_{ji}=[D_j,D_i]f,\qquad 2J_{ij}=[D_j,D_i]\log\psi . \tag{12}
$$
This is why (11) keeps the sums separate even on products of round spheres.

## 8. Extension to the full orientation, cubic and commutator families

For this extension use the paper estimate (1) in [the polar calculation](locality/polar.md) for the continuous-time Wilson vacuum. The quadratic proof in §§1–5 does not use it. Add to $f$ any spatial sums of the cubic readings (9) in [the star calculation](glued-cubes.md) and of $s^2m_{pq}$. Let $A_2,A_3,A_4$ be the squared coefficient norms in the respective degrees, including trace terms in $A_2$, with the same quadratic complement as in §1. Write $A_*=A_2+A_3+A_4$. For sufficiently large $N$ and $s$ independently, (1)–(3) hold with $A_*$ in place of the squared norm there.

**Local weights.** On a fixed patch write $w=1+\sum_p s(1-x_p)$. The last Taylor bound in [§7](glued-cubes.md#7-recovery-of-the-three-exceptional-directions-at-cubic-order) gives pointwise bounds $C w^b$ for each fixed number of scaled derivatives of an individual unit-coefficient term, with $b$ fixed. These weights have all moments bounded by (4). In particular $M_1\le C A_*$ and every row of the ordered array $B$ has all fixed moments bounded in norm by $C_p r_e$, with $r_e$ defined as in §3 for the enlarged collection.

The fifth-moment argument still works with these weights. To check the only additional integrability requirement, multiply $K g_i=-D_i U$ by $w^{2b}g_i$ for integer $b\ge1$ and integrate by parts. Cauchy–Schwarz absorbs half the differentiated-score term and gives
$$
 \tfrac12\langle w^{2b}|Dg_i|^2\rangle_\rho
 \le \langle w^{2b}|g_iD_i U|\rangle_\rho
 +2\langle |D w^b|^2 g_i^2\rangle_\rho\le C_b .
$$
Here $|Dw|\le C\sqrt w$. Thus even a polynomially weighted second derivative of $\psi$ has bounded $L^2(dU)$ norm on the indicated patch. In (9) all coefficients and their necessary derivatives are bounded by some such weight, since undifferentiated $U$ drops out. After integration by parts use the weighted bound on one factor and the unweighted bound on the other. The bounded number of interacting supports gives $M_5\le C A_*$.

**Signed comparison.** Let $P$ denote the positive matrix $B_U$ of [the polar calculation](locality/polar.md), with $h=1/s$. The estimate there, translation covariance of the sum over all window positions, and the finite number of link directions give
$$
 \sup_i\big\langle\sum_j|S_{ij}+P_{ij}|^2\big\rangle_\rho^{1/2}
 \le C( s^{-1/2}+N^{-2})^{1/4}=:\eta .
$$
Indeed $D_jg_i=h X_j X_i\log\psi$ in the unscaled notation. Symmetrization is harmless since $P$ is symmetric and the bound on the summed Hilbert–Schmidt norm applies before using translation covariance. This controls each fixed entry in $L^2$, even though it need not control a pointwise operator norm. In each of the **two** sums in (11), every vector is supported on only boundedly many links. By Cauchy–Schwarz, the fourth-moment estimates above, and bounded overlap, replacement of $S$ by $-P$ in both sums costs at most $C\eta A_*$. The resulting terms are nonnegative.

The matrix $J$ is a same-link bracket times the score, with $|J_e|\le C\varepsilon |g_e|$. Hence $\|Jv\|\le C\varepsilon\sqrt{A_*}$. Also $\|Kv\|+\|D K f\|\le C\sqrt{A_*}$, the first by locality and the score moments and the second from $M_3\le\sqrt{M_1 M_5}$. Equation (10) gives the same bound on $\|Av\|$ and $\|A^tv\|$. Thus $|\mathcal E|\le C\varepsilon A_*$. The negative potential term is bounded exactly as in §4. We conclude
$$
 M_3\ge \|D_{\rm ord}^3 f\|^2-C(\varepsilon+\eta)A_* . \tag{13}
$$

**Recovering the higher degrees.** The chart argument of [§5](glued-cubes.md#5-from-rank-to-a-volume-independent-estimate) applied to third derivative rows gives
$$
 \|D_{\rm ord}^3 f\|^2\ge c(A_3+A_4)-C\varepsilon A_* .
$$
In detail, in the limiting chart the cubic part contributes a constant tensor, the quartic part a linear tensor and the quadratic part zero. If all the third derivative rows starting on the given star vanish on the ball, the cubic remote test and the quartic test there vanish identically, since they are among these third derivatives. The fixed-dimensional comparison then applies just as for (6). The ordered frame converges to ordinary coordinate derivatives on the scaled chart with $O(\varepsilon)$ errors in all the fixed derivative orders in use.

If $A_3+A_4\ge\gamma A_*$ for a fixed small $\gamma>0$, (13) gives the required lower bound at large $s,N$. Otherwise use the reverse triangle inequality on $\|H^{3/2}f\psi\|$. The quadratic contribution is at least $c\sqrt{A_2}$ by §4, and the other contribution is at most $C\sqrt{A_3+A_4}$ by interpolation between moments one and five on that part alone. Choose $\gamma$ small first. This proves the claimed extension. The same restriction on physical time in §6 applies to every degree.

## 9. A restriction on actual bounded-energy states

Write $\mathcal U$ for the whole real span of all elementary traces, adjacent-pair orientations and commutators, modulo constants. It includes all coefficients without any exclusion. To see this, replace the exceptional part of the quadratic array in (1) of [the star calculation](glued-cubes.md) by (9) there and adjust the trace coefficients. This is a linear change of basis at fixed $s$. Use the resulting coefficient norm $A_*$ of §8. The constants for this section depend on the input from [the polar calculation](locality/polar.md).

For $0\le t\le T$ with $T$ fixed in the rescaled units, write $\mathcal U_t=e^{-tK/2}\mathcal U$. Let $P_{<l}$ be the spectral projection for $K$ below the left endpoint in (2). For $u=e^{-tK/2}f$ in this span we have
$$
 \|(1-P_{<l})K^{1/2}u\|^2
 \ge l c_0 e^{-LT}A_*\ge \theta_T\|K^{1/2}u\|^2,\qquad
 \theta_T=l c_0 e^{-LT}/C>0 .
$$
For any $g$ in $P_{<l}$ it follows by Cauchy–Schwarz on the low-energy part that
$$
 |\langle Dg,Du\rangle_\rho|^2
 \le (1-\theta_T)\|Dg\|^2\|Du\|^2 .
$$
Minimizing gives a uniform restriction on the geometry of the **actual excitation**:
$$
 \boxed{\quad\inf_{u\in\mathcal U_t}
 \frac{\|Dg-Du\|^2}{\|Dg\|^2}\ge\theta_T,\qquad \|Dg\|>0 .\quad}
$$
This avoids a susceptibility bound and is insensitive to the number of terms in $u$. In particular, if $\kappa s\to\infty$, every bounded physical energy interval eventually lies below $l$ in the scaled units. No state in that interval with nonzero gradient can have its entire gradient approximated to vanishing relative error by these spatial sums at bounded rescaled preparation time. The infimum is taken separately at each common time. It does not cover arbitrary cancellations between preparations at different times.

For a proposed physical-time estimate the important change of measure is
$$
 d\nu_{f,t}(E)=\frac{E e^{-tE}d\mu_f(E)}{\int E e^{-tE}d\mu_f(E)},
 \qquad \mu_f(B)=\|\mathbf1_B(K)f\|^2.
$$
The bound above controls a positive fraction of $\nu_{f,t}$ in a fixed rescaled band. For a finite physical threshold, information below every such fixed band is essential. For example $d\mu=\delta_1+\delta_\epsilon$ has all three bounds (1) uniformly in $0<\epsilon<1$, yet its lower edge tends to zero. At $t=2\log(1/\epsilon)$ even the energy-weighted fraction at 1 tends to zero. This explicit control shows why stronger moment bounds at the same time origin can leave the infrared question unchanged.
