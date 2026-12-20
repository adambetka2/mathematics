# Prescribing the vacuum and reflecting two disturbances

[Vacuum interactions](interactions.md) · [Propagation along a row](vacuum-strip.md) · [Fourier estimate](anomaly-bound.md) · [Lean comparison](../../quantum/lean/gromov/quantum/interactions/mirror.lean)

**Paper derivation for review.** On an even periodic spatial cube of side $N\ge6$ take one $SU(2)$ variable on each link, normalized product Haar, and the continuous-time Hamiltonian in electric units
$$
 L(\mathbf b)=T-\sum_{p=1}^M b_p P_p,\qquad
 T=-\sum_e\Delta_e,\qquad P_p=\tfrac12\operatorname{Tr}U_p,\qquad M=3N^3 .
$$
Each unoriented spatial face appears once. The $b_p$ here are independent real controls. Define $e=\min\operatorname{spec} L$, $r=-\nabla e$ and $\chi=Dr$. The background is the source vector itself. A prescribed reading means an expectation in the new ground state.

## 1. Which sets of means can be realized?

Let $K$ be the convex hull of all arrays $P(U)$ over link configurations. At each finite volume,
$$
 \boxed{r:\mathbb R^M\longrightarrow\operatorname{int}K
        \text{ is a real analytic diffeomorphism.}}
$$
The positive normalized ground state is simple by positivity improvement of the heat kernel on the connected compact product with bounded real potential. Gauge symmetry then makes it physical. Bounded analytic perturbations give local analyticity everywhere. For nonzero $a$, $\sum a_p P_p$ cannot be constant. The individual functions are centered, mutually orthogonal under Haar by link signs, and have squared norm $1/4$. The vacuum has full support. Thus the centered source times the vacuum is nonzero and the reduced inverse formula in [§2](interactions.md#2-interactions-measure-the-mixed-response) gives $\chi[a]>0$. This proves local inversion and strict monotonicity. Full support also places $r$ in the interior, since no nonconstant linear functional can attain its maximum in this average.

For surjectivity fix $y$ in the interior. There is an $\eta>0$ such that for every unit $a$ some configuration has $a\cdot(P-y)>2\eta$. Choose a smooth normalized test function supported where the inequality holds with $\eta$ to spare. The same test works with margin $\eta$ for a neighborhood of $a$. A finite cover bounds the electric energies of these tests by some $C$. The unrestricted ground energy equals the physical one, so
$$
 e(ta)+ta\cdot y\le C-t\eta \qquad(t\ge0).
$$
The strictly concave function $e(\mathbf b)+\mathbf b\cdot y$ attains a unique maximum. Its derivative gives $r(\mathbf b)=y$. This also works for a subset of controls with the others held fixed, using the corresponding projected convex body and absorbing any fixed potential in $C$.

**An explicit interior.** Color faces by their three plane orientations and the parity of the sum of in-plane base coordinates. Among faces of one color no two share a link. Given $\|y\|_\infty<1/6$, prescribe $6y_p$ on one color using independent tilt factors $\exp(t_p P_p)$ relative to Haar. The one-variable mean is continuous, strictly increasing and tends to $\pm1$ at the two ends. An unselected face has mean zero. Each selected square meets it in at most one edge, and the marginal on any single edge of a tilted square is Haar. Mix the six probability laws equally. This gives $y$ in $K$ for a full open cube of targets. The mixture only certifies feasibility. The theorem supplies a single pure vacuum realizing the same array.

**Energy at fixed readings.** Let $G(y)$ be the infimum of $\langle T\rangle$ over normalized states with readings $y$. The vacuum at the maximizing source saturates the variational bound
$$
 G(y)=\sup_{\mathbf b}\{e(\mathbf b)+\mathbf b\cdot y\},
 \qquad \nabla G(y)=\mathbf b,\qquad \nabla^2 G(y)=\chi(\mathbf b)^{-1}.
$$
The cost above a background $\mathbf b_0$ is $G(y)-G(y_0)-\mathbf b_0\cdot(y-y_0)$ for $y_0=r(\mathbf b_0)$. Thus the infinitesimal formula in the main note is the Hessian of an exact finite prescription.

## 2. A bound on the required sources independent of volume

The preceding compactness argument has no control of the size of the inverse. The local result below gives one at fixed spacing. Use the maximum norm on coefficients and its induced absolute row-sum norm on matrices. For $\rho=1/64$,
$$
 \sup_{\|\mathbf b\|_\infty\le\rho}
     \|\chi(\mathbf b)-I/6\|_\infty < 1/12 .
 \tag{1}
$$
In particular every target $\|y\|_\infty\le1/768$ has a solution in the source cube of radius $1/64$, and for two sources in the cube
$$
 \|\mathbf b-\mathbf b'\|_\infty
 \le 12\|r(\mathbf b)-r(\mathbf b')\|_\infty .
$$
Indeed $\mathbf b\mapsto\mathbf b-6r(\mathbf b)+6y$ contracts there by at most $1/2$ and maps the closed cube to itself. [Lean](../../quantum/lean/gromov/quantum/interactions.lean) checks this deduction using the same fixed-point lemma as the [classical localized corrections](../../constraints/lean/gromov/physics/einstein/sharp_cost/nonlinear.lean).

### Keeping individual sources through the Fourier argument

The [earlier estimate](anomaly-bound.md#1-gauge-invariance-gives-a-local-estimate) uses the nuclear Fourier norm $\|\cdot\|_{\mathcal F}$ and its first moment $N_e$ in twice the spin on link $e$. Its needed ingredients are
$$
 \|\Gamma(f,h)\|_{\mathcal F}
   \le\tfrac38\sum_e N_e(f)N_e(h),\qquad
 \sum_e N_e(T^{-1}\Pi f)\le\tfrac43\|f\|_{\mathcal F},\qquad
 \|P_p\|_{\mathcal F}=2 ,
$$
where $\Gamma$ is the gradient pairing and $\Pi$ deletes the Haar constant. These estimates apply to invariant coefficients without spatial symmetry. We need symmetry only **after summing the norms of all coefficients at a fixed degree**.

Expand the Haar-centered logarithm of the vacuum as $\sum_{\alpha\ne0} u_\alpha\mathbf b^\alpha$ by the recursion
$$
 u=T^{-1}\sum b_pP_p+T^{-1}\Pi\Gamma(u,u),\qquad
 e=-\int\Gamma(u,u)\,dU .
$$
Set $A_k=\sum_{|\alpha|=k}N_e(u_\alpha)$. This sum is independent of the chosen link. Lattice symmetries permute the controls and links, preserving the coefficient norms in the even-to-odd orientation. The same argument applies to faces. No symmetry of the numerical $b_p$ is required.

Four faces touch a link and $TP_p=3P_p$, so $A_1=8/3$. For $k>1$ average over the $M$ links and use the triangle inequality **before** summing over multi-indices. All pairs of indices of degrees $i,j$ occur once in the convolution. The two estimates give
$$
 A_k\le\tfrac12\sum_{i+j=k}A_i A_j,\qquad
 \frac1M\sum_{|\alpha|=k}|e_\alpha|
       \le\tfrac38\sum_{i+j=k}A_i A_j .
$$
Thus the absolute series per link and per face are majorized coefficientwise by
$$
 U(s)=1-\sqrt{1-16s/3}=\tfrac83s+\tfrac12U(s)^2,\qquad
 B(s)=\tfrac38 U(s)^2=\tfrac34 U(s)-2s .
$$
They converge for $s<3/16$. At each fixed volume, summing over the links controls first derivatives and the centered Fourier norm. The equation controls $Tu$ in Fourier norm, hence second derivatives as in [the regularity argument](anomaly-bound.md#2-construct-the-logarithm-of-the-vacuum). Exponentiation gives the positive ground state for real coefficients. This proves convergence of the actual energy expansion and permits interior differentiation. The same drift estimate there bounds the gap below by $3(1-U(s))$ when $\|\mathbf b\|_\infty\le s$. We do not need that gap bound to differentiate the series.

### Two marked insertions

For an output face $p$, the sum of absolute degree-$k$ coefficients of the energy differentiated first at $p$ and then over every input face is bounded by
$$
 \sum_{|\alpha|=k}|e_\alpha|\alpha_p(k-1)
   =\frac{k(k-1)}M\sum_{|\alpha|=k}|e_\alpha| .
$$
The equality uses face transitivity, including multiplicities. This is how the volume factor cancels. Multiplying links by the [periodic center signs](anomaly-bound.md#3-control-every-physical-direction) sends every $P_p$ to $-P_p$. Hence only even degrees survive. The quadratic energy is exactly $-\sum b_p^2/12$. Remove this term before bounding the tail. With $x=16s/3$ the remaining absolute row sum is at most
$$
 D(s)=\tfrac12[B''(s)+B''(-s)]-B''(0)
     =\tfrac83[(1-x)^{-3/2}+(1+x)^{-3/2}-2].
$$
At $\rho=1/64$, $x=1/12$, the two powers are below $1.140$ and $0.888$. This [rational comparison](../../quantum/lean/gromov/quantum/interactions/strip.lean) proves (1).

### Locality of an exact correction

Join faces sharing a link, with graph distance $\ell(p,q)$. Each nonzero energy monomial is connected in this graph. Otherwise setting all other controls to zero splits the Hamiltonian into independent link systems with additive energies. Also each link occurs an even number of times, by flipping that link alone and transforming its incident controls accordingly.

At degree $k\ge4$ any two marked faces of such a monomial have distance at most $k-2$. If a face repeats there are at most $k-1$ distinct faces. Otherwise every face needs four different neighbors by parity and the support cannot be a path visiting all $k$ vertices as a shortest path would. In the weighted row norm
$$
 \|A\|_w=\max_p\sum_q |A_{pq}|w^{\ell(p,q)},\qquad
 w=\rho/s,\quad 0<s\le\rho,
$$
we therefore have $\|\chi-I/6\|_w\le D(\rho)<1/12$ on the cube of radius $s$. This norm is submultiplicative by the triangle inequality. The Neumann series gives $\|\chi^{-1}\|_w\le12$. The same bounds hold for the average Jacobian along a straight segment in the source cube. If two sets of means differ only on a set $B$, then
$$
 |b_p-b'_p|\le12(s/\rho)^{\ell(p,B)}\|r-r'\|_\infty .
$$
For targets of size at most $s/12$ the preceding contraction produces both endpoints in this cube. The tails decay exponentially for $s<\rho$. The exact inverse generally uses sources outside $B$.

For later use the Neumann expansion also bounds **absolute Taylor coefficients** along a uniform background. Writing $6\chi=I+R$, the sum of the coefficient row norms with degree weights $\rho^k$ is below $1/2$ for $R$ by the same coefficient argument and translation and rotation symmetry of each absolute row. The total for $(I+R)^{-1}-I$ is below one. For a pinned set $B$ and its complement $A$, $6S-I=R_{AA}-R_{AB}(I+R_{BB})^{-1}R_{BA}$ has total below one as well. If the first term in an entry of $6S$ is of degree $2d>0$, its remainder is bounded by $(|b|/\rho)^{2d+2}$ for $|b|\le\rho$. This bound is uniform in $N$ but can be much larger than the term one wants to resolve.

## 3. What reflection implies beyond the expansion

Use the same finite Hamiltonian with a uniform background $b\ge0$. Compare two $xy$ faces at distance $d$ along $x$, $1\le d<N/2$. Let $e(s,t)$ be the ground energy with extra strengths $s,t$ on those faces. Then
$$
 e(s,s)+e(t,t)\le 2 e(s,t),\qquad
 e(s,s)-2e(s,0)+e(0,0)\le0,\qquad \chi_{0d}\ge0 .
 \tag{2}
$$
The first inequality holds for real $s,t$, since the changes are internal to the respective halves. The second takes $t=0$. Expanding it at $s=0$ gives the last sign. This is a version of the [reflection argument for mirror probes](https://arxiv.org/abs/quant-ph/0611082). Here it compares energy shifts at fixed separation.

**Reflection with continuous Hamiltonian time.** Use the positive vacuum-boundary amplitude $\langle1,\exp[-T_0 L(\mathbf b)]1\rangle$ with open ends in time. Its negative log divided by $T_0$ converges to $e(\mathbf b)$ as $T_0\to\infty$ since the overlap with the ground state is positive. Time-slice the amplitude first at fixed $T_0$. Each spatial link has the heat transition of duration $h$ and the potential supplies positive factors $\exp(h b_p P_p)$ at the slices. The bounded potential ensures convergence by the product formula.

For a mirror through sites, condition on tangential links on both fixed planes at every time. Their entire time histories are shared. The two interiors are independent before the weights are combined. Split all on-plane factors equally. The amplitude is an inner product of the two half amplitudes. This works at arbitrary real spatial coefficients with mirror-related copies.

For a mirror through links we detail the needed positivity. Insert independent Haar temporal links to undo temporal gauge. For given temporal links a succession of gauge changes from the initial slice sets them to the identity, preserving spatial Haar, the endpoints and all readings. The transition factors are then heat kernels on time-space plaquettes. At a spatial link cut one can instead fix the crossing spatial links on both mirrors to the identity. At each slice these links form a matching. For fixed values a gauge change on their endpoints preserves Haar on every remaining variable and the gauge-invariant weights. Each crossing spatial plaquette now contributes $\exp(hb\,P(UV^{-1}))$, a positive kernel by the power series of the quaternion dot product. Each crossing temporal plaquette contributes the group heat kernel at $UV^{-1}$, positive semidefinite by the half-time convolution. Products stay positive. All changed faces lie wholly inside one half. This is the heat-kernel variant of [lattice reflection positivity](https://doi.org/10.1016/0003-4916(78)90039-8).

Cauchy–Schwarz bounds the square of the mixed amplitude by the product of the two reflected amplitudes. First take the time mesh to zero and then the negative log per unit time as $T_0\to\infty$. This proves (2). For $d$ odd the bisector goes through sites, and for $d$ even through links.

## 4. Reflection with all other readings held fixed

For $d$ odd, (2) also holds for the partially constrained energy
$$
 e_*(s,t)=\max_{\lambda_B}\{e(s,t,\lambda_B)+\lambda_B\cdot r_B^0\}
$$
where $\lambda_B$ are **additional** fields on the remaining plaquettes and $r_B^0$ are their original uniform-background means. The extra linear term removes the work of the compensating sources. Section 1 gives attainment for every $s,t$. Differentiation gives $-\nabla^2 e_*=S$ in the two free variables.

At either diagonal experiment $(s,s)$ or $(t,t)$ the optimum can be taken mirror symmetric by concavity and symmetry of the target. Splice their two halves, taking the arithmetic mean of the on-plane sources. Splitting the on-plane weight in half gives exactly the two diagonal copies under reflection. The compensating linear work averages exactly. The mixed optimum is at least this trial value. This proves the claim, including $S_{0d}\ge0$. [Lean checks the maximization step](../../quantum/lean/gromov/quantum/interactions/mirror.lean).

**A decomposition of the sign.** Let $J$ reflect the full source array through sites. For any $w$ supported on the closed positive half one has $\langle w,\chi Jw\rangle\ge0$ by the same comparison with arbitrary reflected source patterns and expansion to second order. On-plane coefficients are shared additively. Take $f$ supported in the open positive half and $z=\chi^{-1}f$. Fold $z$ onto the closed positive half by adding the reflected opposite half and retaining the mirror values once. The result satisfies $w+Jw=z+Jz$ and $\langle w,Jf\rangle=0$. Since $\chi J=J\chi$,
$$
 \boxed{-\langle Jz,f\rangle
   =\langle w,\chi Jw\rangle+\langle w-z,\chi(w-z)\rangle\ge0.}
$$
This is [`inverse_mirror`](../../quantum/lean/gromov/quantum/interactions/mirror.lean). Taking $f$ a single coordinate gives the sign of the inverse mixed entry. Inverting its two-by-two principal block gives the opposite sign for $S_{0d}$.

A link mirror has fixed **crossing** plaquettes. Changing their strengths changes the positive kernel itself. The splicing proof does not cover that case. The [small-$b$ result](vacuum-strip.md) for all separations uses an independent argument.
