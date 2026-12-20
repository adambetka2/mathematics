# A bounded inverse test for physical Wilson information

20 December 2026 · [Exact inverse](stress-physical-score.md) · [Local score tests](stress-score-loss.md) · [Angular cutoff](stress-angular.md) · [Stress target](../status.md)

Use fundamental $SU(2)$, unit quaternions, the Wilson weight $e^{-\beta(1-\mathrm{Re}\,U_p)}$, the two pins $X,W$ and the next two spatial orbits $[Y],[Z]$ of the [physical-score calculation](stress-physical-score.md). Take even periodic sides, space sufficiently large for the fixed frames below, time $2T\ge\max(8,\log(2+\beta))$, and $\beta$ sufficiently large. Write $n$ for the number of spatial links on one slice and $S=S_1-S_2$ for the column of conditional scores. The matrix
$$
     I=\mathbb E[SS^\top\mid X,W]
$$
has quadratic form $I_1(b)-I_2(b)$. It vanishes on the tangent space to the gauge orbit. All eigenvalues and traces of $I$ below refer to the **horizontal** space, its orthogonal complement. Constants do not depend on the volume.

**Paper result.** For every fixed positive integer $p$, there exist $c,C>0$ depending on $p$ such that
$$
 \boxed{\qquad \mathbb E\,\operatorname{Tr}_{\rm hor}
             (I+e^{-c\beta}\mathbf1)^{-p}\le C n .\qquad}               \tag{1}
$$
In particular the expected number of horizontal eigenvalues below $t$ is at most $C n(t+e^{-c\beta})^p$. There is also a subspace of expected codimension at most $C n e^{-c\beta}$ on which the compression has expected inverse $p$-moment at most $Cn$. The same subspace may depend on the two pins.

The earlier local calculation gives order $\beta$ for specified directions and for all but a small fixed fraction at a tolerance-dependent constant. Here the reference scale is **one** and the bound extends to exponentially small thresholds. The mechanism is a bounded test on a fixed patch, followed by reconstruction using noncommuting loop frames. The loss is on the physical orbit, after relative gauge averaging. No lower bound on an individual eigenvalue uniform in volume is asserted.

## 1. An exact identity for a capped weight

Fix a patch $B$ of spatial links and a real gauge-invariant polynomial $\phi$ on that patch. Only fixed contractible walks and products of their traces will be needed. Condition on everything except $y=Y_B$. As in [the inverse calculation](stress-physical-score.md#2-a-local-inverse-with-zero-conditional-mean), the density is proportional to
$$
   K(x,y) R(y),\qquad
   K=\exp[-\beta\sum_{e\in B}(1-x_e\cdot y_e)],\qquad R=e^{-\beta V}.
$$
Here $x=X_B^q$ uses the incoming temporal links. The nonnegative $V$ is the sum of touching spatial and outgoing temporal costs without their coupling. It is independent of $X,q$ and has bounded derivatives of each fixed order. In each link $|\nabla V|\le C\sqrt V$ by the quaternion formula.

Let $h(v)=v$ for $0\le v\le\delta$, $0\le h'\le1$ and $h$ constant for $v\ge 2\delta$, with a smooth transition. Fix $\delta>0$ sufficiently small depending only on the patch. Put
$$
    R_*=e^{-\beta h(V)},\quad
    H=\frac{\mathcal T_\phi R_*}{R_*}-\phi(X),
    \qquad K\mathcal T_\phi f=\phi K f .                        \tag{2}
$$
The last equation is an operator identity with $K$ acting by integration in $y$. Section 2 constructs the operator. Since $\phi(X)=\phi(x)$,
$$
            \int K R_* H\,dy=0 .
$$
The ratio in (2) is independent of the incoming links and of $X$. It is a gauge-invariant observation of the outgoing data, since $K$ is bi-invariant link by link, $\phi$ invariant and the convolution injective. Thus $H$ only depends explicitly on $X$ through $-\phi(X)$. Write $r_B=\mathbb E[H\mid\text{outside }Y_B]$. We will prove
$$
 \|H\|_a\le C_a/\beta\quad(1\le a<\infty),\qquad
 \|H\|_\infty\le C,\qquad
 \|r_B\|_a\le C_a e^{-c_a\beta}\quad(1\le a<\infty).             \tag{3}
$$
The first bound uses that the first differential of each test vanishes at flat fields. The other two do not need this.

## 2. Inverting coordinate multiplication on a sphere

On a single sphere $S^3$, let $\Lambda$ be the outward normal derivative of the solution of $(\beta^2-\Delta)u=0$ in the unit ball with prescribed boundary values. Use the ordinary Euclidean Laplacian. This Dirichlet operator is self-adjoint by integration by parts. The plane wave $e^{\beta x\cdot y}$ with $|x|=1$ solves this equation in $y$. Decomposing its Cartesian derivative at the boundary into its radial and tangential parts gives, for $D_j=\nabla y_j\cdot\nabla$,
$$
   \mathcal T_j f
       =\beta^{-1}\{\Lambda(y_j f)-D_j f+3y_j f\},\qquad
       K\mathcal T_j f=x_j Kf .                                 \tag{4}
$$
Here $\Delta_{S^3}y_j=-3y_j$. Use the corresponding operator on each link and compose and add according to $\phi$. All formulas act on smooth functions. The convolution multipliers are positive in every harmonic degree, so order of multiplication and the choice of ambient representative give the same answer.

We give the estimates for this inverse, since using its unweighted norm would reintroduce an exponential cost. Use either weight $w=R_*$ or $w=(1+\beta V)R_*$. Write $f=O_s(w)$ when each word of $j$ rotations on the patch divided by $\beta^j$ applied to $f$ is bounded by $C_s w$ for $0\le j\le s$. Use a fixed basis of rotations on each sphere. Constants can depend on fixed derivative orders. Products of weights and smooth multipliers use the product rule.

**Comparison in one ball.** In one variable $\log w$ has gradient bounded by $C\sqrt\delta\,\beta+C\sqrt\beta$ and Hessian bounded by $C_\delta\beta$. This follows from $|\nabla V|^2\le C V$ and the cutoff. Extend the logarithm into the ball by subtracting its value at a fixed point of the sphere, multiplying the remaining angular function by a radial cutoff equal to one for $r\ge 3/4$ and zero for $r\le1/2$, and restoring the constant. The oscillation is bounded by the diameter times the gradient bound. Thus for small enough fixed $\delta$ and large $\beta$, the extension $W$ of $w$ has
$$
 |\nabla\log W|\le\beta/8,\qquad (\beta^2-\Delta)W\ge\beta^2 W/2 .
$$
All comparisons are uniform in the other variables. For $b=1-e^{-\beta(1-r^2)}$, $bW$ vanishes on the boundary and
$$
 (\beta^2-\Delta)(bW)\ge c\beta^2 W .
$$
Indeed writing $e=1-b$, the extra terms divided by $W$ are at least $e(8\beta+4\beta^2r^2-\beta^2r/2)$, positive of order $\beta^2$ near the boundary and absorbed by $b\beta^2/2$ for $r\le 1/2$.

For boundary data $f$ extend by $u_0=\chi(r)e^{\beta(r-1)}f(y/r)$ with the same type of cutoff. If $|f|\le w$ and $|\Delta_{S^3}f|\le C\beta^2 w$, its residual is bounded by $C'\beta^2 W$ using the polar Laplacian. The exponential absorbs the possible growth of $w/W$ along a radius. Comparing the zero-boundary difference from the exact solution with $\pm C'' bW$ by the maximum principle bounds its boundary derivative by $C'''\beta w$. Rotations commute with $\Lambda$, including rotations of all spectator links. Hence
$$
   f=O_{s+2}(w)\quad\Longrightarrow\quad
      \Lambda f=O_s(\beta w),\qquad \mathcal T_j f=O_s(w).         \tag{5}
$$
Here $O_s(\beta w)$ means the same derivative estimate with envelope $\beta w$.

**First-order approximation.** For $f=a R_*$ with $a$ uniformly smooth of all the fixed orders used, the residual of $u_0$ is bounded by $C\beta W$ for the second weight. Indeed the $\beta^2$ radial terms cancel and $\Delta_{S^3} f=O(\beta(1+\beta V)R_*)$. This last bound also holds after any fixed number of scaled rotations. Expand the two derivatives of the exponential. The leading product contains $\beta^2|\nabla h(V)|^2\le C\beta^2 V$. A scaled derivative hitting one of those factors trades one $\beta$ for a bounded derivative. The remaining factors from scaled rotations on the exponential are uniformly smooth coefficients. The same comparison now gives
$$
 \mathcal T_j(aR_*)=
  (y_j+D_j h(V))aR_*+O_s\big((1+\beta V)R_*/\beta\big).
$$
The coefficients $D_j h(V)$ are ordinary smooth functions with bounds independent of $\beta$. Apply (5) to each error in a fixed polynomial and the last identity to each leading term, starting at sufficiently high fixed order. Thus
$$
   \frac{\mathcal T_\phi R_*}{R_*}
        =\phi(y+\nabla h(V))+O(\beta^{-1}+V).                      \tag{6}
$$
The displayed polynomial is evaluated in ambient coordinates, with the tangential gradient inserted link by link. This proof includes repeated uses of a single link.

## 3. Exponentially accurate centering

For the frame tests $\phi$, all terms in (6) are bounded uniformly. Also, by the [simultaneous deletion estimate](gtg-recoupling.md#2-a-simultaneous-deletion-estimate) each fixed plaquette distance from identity is $O_a(\beta^{-1/2})$ in every fixed finite $L^a$, and the probability of exceeding a fixed positive distance is exponentially small. The deletion proof applies with the even sides and time-length hypothesis here. The layer $x^{-1}y$ consists of temporal plaquettes up to conjugation, and $V$ is a fixed sum of face costs. Thus $|x-y|$ and $|\nabla h(V)|$ are $O_a(\beta^{-1/2})$. The frame entries are dot products of imaginary parts of two transported plaquettes. Each imaginary part is $O_a(\beta^{-1/2})$ at $y$, and all derivatives of the finite walks are bounded. Hence the tangential derivative of $\phi$ at $y$ is also $O_a(\beta^{-1/2})$. Taylor expansion about $y$ in (6) and in $\phi(x)$ proves the first bound of (3). For $x-y$ the normal part is quadratic in the chord. The same proof applies to fixed sums and products of traces of contractible walks with first differential zero at flat fields, using tree gauge in a fixed box.

To prove the last bound of (3) let $M=\int K R\,dy$ for the exterior data in the patch. Since $R=R_*$ where $V\le\delta$, both weights are at most $e^{-\delta\beta}$ elsewhere, and $K\le1$, equation (2) gives
$$
          |r_B|\le C\min(1,e^{-\delta\beta}/M).
$$
If the actual sum of the incoming action on the patch and $V$ is at most $\delta/4$ before multiplying by $\beta$, then some point of the $y$ integral has this property. By a uniform Lipschitz bound in fixed dimension a ball of fixed positive Haar mass has total action at most $\delta/2$. Consequently $M\ge c e^{-\delta\beta/2}$. Failure of the stated event requires one of a fixed number of original faces to have action cost at least a fixed positive constant. Its probability is exponentially small by deletion. This proves (3). The argument avoids an inverse moment of $M$ on the unfavorable configurations.

## 4. Reconstructing the response and keeping track of rank

Use the [transported frames](stress-physical-score.md#3-detecting-all-horizontal-directions-for-fundamental-su2), with $m>8p+10$ fixed. The matrix $A$ maps a link velocity $b$ to all the differentials of $C_e=A_i^\top R_e A_j$, where $A_i$ has $m$ imaginary columns, $R_e=\operatorname{Ad} X_e$, and $e=ij$. The trials $H$ and residuals $r$ are now columns with these entries as index set. Use $\langle\cdot\rangle$ for conditioning on the pins. Write $U$ for the full input derivative of the log Wilson density and $U_1=\mathbb E[U\mid X,W,[Y]]$, $U_2=\mathbb E[U\mid X,W,[Z]]$. Thus $S=U_1-U_2$ and $|U_1|\le C\beta\sqrt n$.

The following identity is exact:
$$
            \langle (H-r)S^\top\rangle=A+\langle D_Xr+r(U-U_1)^\top\rangle .       \tag{7}
$$
In detail, $\langle (H-r)U_2^\top\rangle=0$ by conditioning off each patch. For $H$ the score pairing $\langle H U_1^\top\rangle$ equals $\langle H U^\top\rangle$ by bridge factorization and gauge invariance of the outgoing trial given the first slice. At fixed pins one must keep the derivative of the residual conditional mean. To retain that term, put $\mu=\langle H\rangle=\langle r\rangle$ and $u=\langle U\rangle$. Differentiation gives
$$
     \langle H U^\top\rangle=A+D_X\mu+\mu u^\top .
$$
Differentiating $\mu=\langle r\rangle$ in the same full path integral gives $D_X\mu+\mu u^\top=\langle D_Xr+r U^\top\rangle$, proving (7). No derivative of a velocity depending on the pins is required.

Each row $D_Xr_B$ is supported on its fixed patch. In the conditional integral for $r_B$ differentiate $\int K (R-R_*)H/M$. Each derivative of $K$ costs $C\beta K$, differentiation of $H$ costs a bounded derivative of $\phi$, and $|D\log M|\le C\beta$. The ordinary integral using $R$ gives a global bound $C\beta$. Section 3 therefore gives $\|D_X r_B\|_a\le C_a e^{-c_a\beta}$ for any fixed finite $a$, after decreasing the exponent.

Let $P$ be horizontal orthogonal projection. For a test column $u$ arranged as matrices $u_e$, define the edge-local map $J$ by
$$
   \operatorname{ad}(Ju)_e=\operatorname{skew}\big((A_i^+)^\top u_e A_j^+ R_e^\top\big).
$$
Here $A_i^+$ is the Moore–Penrose inverse and $s_i$ the least singular value of the frame. The [skew identity](stress-physical-score.md#3-detecting-all-horizontal-directions-for-fundamental-su2) gives $PJA=P$, and $|J_e|\le C/(s_i s_j)$. Use the [small-ball estimate](stress-physical-score.md#4-how-often-do-the-frames-nearly-fail), $\mathbb E s_i^{-a}\le C_a\beta^{a/2}$ when $a<m-2$. In particular frame rank failure is a null event.

Define the vector $Z_*=PJ(H-r)$ and the rectangular pairing compressed to horizontal space by
$$
  \langle Z_* S^\top\rangle=P+E,\qquad
  E=PJ\langle D_Xr+r(U-U_1)^\top\rangle P .
$$
The final $P$ is legitimate since the physical score is horizontal. The error obeys
$$
                  \mathbb E\|E\|_*\le C n e^{-c_0\beta}              \tag{8}
$$
in nuclear norm. Indeed $\mathbb E|Jr|^2+\mathbb E\|J D_Xr\|_{\rm HS}^2\le C n e^{-c_1\beta}$ by the componentwise bounds, Hölder, and the bounded number of columns per row of $D_Xr$. Pay $\sqrt{3n}$ to pass from Hilbert–Schmidt to nuclear norm in the first term. In the second term bound the nuclear norm of each outer product by $|J r|\,|U-U_1|$ and use $|U-U_1|\le C\beta\sqrt n$. The powers of $\beta$ are absorbed by reducing $c_0$.

The conditional covariance $G=\langle Z_* Z_*^\top\rangle$ satisfies
$$
                         \mathbb E\operatorname{Tr}G^p\le C_p n.    \tag{9}
$$
To verify this before applying $P$, color the patches so two in the same color have disjoint middle links and no touching spatial face in common. Each entry of $H-r$ is centered given the complement of its own middle links, and another entry of that color is measurable on this complement. The conditional covariance is therefore bounded above as a form by a constant times the diagonal of its second moments by Cauchy over the fixed colors. The map $J$ acts separately on the fixed number of entries for each edge. Hence before projection the resulting covariance is bounded by the diagonal with each of the three coordinates on $e$ assigned
$$
       C(s_i s_j)^{-2}\sum_{a\text{ on }e}\langle |H_a-r_a|^2\rangle.
$$
Its $p$th moment on each edge is bounded by Hölder, (3), conditional Jensen and the inverse moments through order $8p$. Indeed the first factor has $L^{2p}$ norm $O(\beta^2)$ and the second $O(\beta^{-2})$. Compression by $P$ cannot increase the ordered eigenvalues. This proves (9).

## 5. The inverse moments

Let $Q$ denote the horizontal right singular subspace of $E$ at singular values at most $1/2$, using the same letter for its orthogonal projection. Its expected missing dimension is at most $2\mathbb E\|E\|_*$. The map $B=Q(P+E)Q$ restricted to $Q$ has inverse of norm at most two. The random column $B^{-1}Q Z_*$ pairs with $QS$ by the identity operator on $Q$. Projecting this column linearly onto the span of $QS$ gives the covariance comparison
$$
         (Q I Q|_Q)^{-1}\ \preceq\ B^{-1} QGQ (B^{-1})^\top .
$$
Indeed the pairing proves invertibility first, and the covariance of the residual after linear projection is positive. Thus the expected trace of the inverse $p$th power on $Q$ is at most $4^p C_p n$. By eigenvalue interlacing the full horizontal space contributes at most that much plus $e^{cp\beta}$ times the expected missing dimension to the regularized trace. Choose $0<c<c_0/p$ in (8). This proves (1).

## 6. Simultaneous control on growing supports

The proof of (1) works with $n$ replaced by $l$ on the space of horizontal directions supported on **any prescribed** set of $l$ spatial links. Use the orthogonal projection onto that space in place of $P$. Only the $l$ output edges of $J$ are needed. Their frames may leave the support, since (5) of the physical-score calculation is an exact identity on the whole slice. Only the $l$ input edges of $U-U_1$ enter the nuclear norm estimate, now costing $C\beta\sqrt l$. All overlap bounds are unchanged even for disconnected sets. Consequently except with probability at most $C l(t+e^{-c\beta})^p$, every such direction simultaneously satisfies
$$
                 I_1(b)-I_2(b)\ge t |b|^2.                       \tag{10}
$$
In particular on prescribed supports of size at most $\beta^q$, for every fixed $q,\epsilon>0$ the lower bound $\beta^{-\epsilon}|b|^2$ holds with probability tending to one. Choose $p>q/\epsilon$ first. At size $l\le e^{cp\beta/4}$ the lower bound $e^{-c\beta/2}|b|^2$ holds with probability tending to one. This statement does not permit choosing the support after observing the field.

## 7. A quantitative alternative for the actual stress prediction

Take the real predictor $F=\mathbb E[M\mid X,W]$ of a bounded stress mark away from the pins. Write $b=\nabla_X F$, $N=\mathbb E|b|^2>0$ and use
$$
     L=(1+\beta)\left(1+\beta+\log_+\frac{(1+\beta)\sqrt n\|M\|_\infty}{\sqrt N}\right)
$$
from [the angular estimate](stress-angular.md#5-a-lower-bound-in-the-direction-of-the-stress-prediction). For any fixed $0<\eta<1/2$ there is an explicit pin-dependent orthogonal projection $D$ such that
$$
 \boxed{\begin{aligned}
   \mathbb E\operatorname{rank}D&\le C_\eta n e^{-c_0\beta},\\
   \mathbb E[I_1(b)-I_2(b)]&\ge c_\eta L^{-4}
       \left((1-\eta)N-\mathbb E|Db|^2\right)_+ .
 \end{aligned}}                                                 \tag{11}
$$
This avoids the global exponential prefactor of the earlier estimate on the complement of a specified small subspace. The projection uses the trial matrices and the scalar $L$. It does not use a choice of basis aligned with the individual realized gradient.

Indeed the conditional diagonal bound of §4, the uniform bound on $H-r$, horizontality of $b$ and the weighted polynomial estimate of the angular note give
$$
 \mathbb E[b^\top G b]\le C\mathbb E\sum_{e=ij}
               |b_e|^2/(s_i^2s_j^2)\le C' L^4 N .
$$
Let $P_g$ be the horizontal spectral projection of $G$ at eigenvalues at most $K=2C'L^4/\eta$. Then $\mathbb E|(P-P_g)b|^2\le\eta N/2$. Let $D$ project onto the **left** singular vectors of $P_g E$ above $\eta/4$. It is a subprojection of $P_g$ and its expected rank obeys (11) by (8). For $a=(P_g-D)b$, conditional Cauchy applied to $a^\top Z_*$ and $S^\top b$ gives
$$
 K |a|^2 b^\top I b\ge |a^\top(P+E)b|^2,
 \qquad |a^\top E b|\le (\eta/4)|a|\,|b|.
$$
It follows that $K b^\top I b\ge |a|^2-(\eta/2)|b|^2$, also when $a=0$. Take expectations and use orthogonality to obtain (11). The same proof applies to each real component of a complex predictor.

At fixed physical period the native mark has $\|M\|_\infty\le D_N^{4+o(1)}$, $n=O(D_N^3)$ and $\beta\sim\sigma\log D_N$ on the published run. If $N$ is at least an inverse power of $D_N$ then $L=O(\log^2 D_N)$. In all cases the expected exceptional fraction in (11) is $O_\eta(D_N^{-c_0\sigma+o(1)})$. The number of exceptional directions can still grow, and even one direction can carry an entire gradient. Neither a lower bound on $N$ relative to $\|F\|^2$ nor exclusion of concentration in $D$ has been proved. A lower bound on this Fisher loss also does not by itself imply a lower bound on the [filtered time-odd response](stress-filtered-odd.md#2-sum-local-responses-without-a-distant-boundary-hypothesis) or on the invariant-mass term.

## 8. Lean verification and remaining estimate

[StressCapped](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_capped.lean) checks the scalar pairing inequality including zero retained length, the weighted finite version of (11) given the projection and error bounds, and the eigenvalue count given a regularized inverse moment. Run `./verify.sh ym-stress-estimates`. The construction of the capped test, its analytic estimates, the matrix bounds and the application to Wilson conditional measures are paper calculations.

The remaining mass-gap estimate concerns the normalized stress signal after one **physical** time unit. Even a small rank fraction in (11) allows $b$ to lie entirely in that fraction. Moreover, a lower bound on Fisher loss alone cannot supply the needed normalization, as the [Gaussian control](stress-filtered-odd.md#4-a-gapless-control-for-interpreting-the-fisher-estimate) illustrates.
