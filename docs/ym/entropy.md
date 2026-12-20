# How much can the vacuum undo by changing the color direction?

[Lean entry point](../../ym/lean/ym_mass_gap/entropy.lean) · [Unfolded statements](../../ym/lean/ym_mass_gap/entropy/statement_audit.lean) · [Vacuum](vacuum.md) · [Boxes](boxes.md)

**Result.** In the four-dimensional periodic SU(2) Wilson ensemble, a color deformation cannot simultaneously commute with a plaquette and be predictable from the other links at arbitrarily small cost relative to its norm. This holds at every site, at every nonnegative coupling and in every box with sides at least two. The deformation may depend on the entire field. There is also a separate two-sided energy estimate at weak coupling.

The price is local. It is present even in the equilibrium ensemble. Subtracting the vacuum contribution and propagating a gauge-invariant excitation are the central unresolved steps. Sections 1–4, the finite form in §7 and the boost obstruction in §8 give the Lean results. Section 5 is a paper calculation about the ground-state chain, with a way to test the missing signed response without estimating a vacuum wavefunction.

## 1. Adaptation versus noncommutation

Use unit quaternions, normalized trace $\tau(g)=\operatorname{Re}g$, and density proportional to $\exp(b\sum_p\tau(U_p))$ against product Haar. Fix the plaquette $P=U_{01}(x)$ and its first link $e=(x,0)$. Write $p=\operatorname{Im}P$, and set

$$
D_b=1+3(1+6b)(2+4\mathrm e).
$$

For any continuous three-component color field $v(U)$ and any continuous prediction $a(U)$ independent of the value of the selected link, [prediction](../../ym/lean/ym_mass_gap/entropy/prediction.lean) proves

$$
\boxed{
\mathbb E|v|^2\le
2D_b\,\mathbb E|p\times v|^2+
(2D_b+2)\,\mathbb E|v-a|^2.}
\tag{1}
$$

The representation in Lean uses quaternion coordinates with the zeroth component ignored. The vector is unnormalized. For a covariant field the terms in (1) are invariant if the predictor transforms in the same frame. The right side vanishes for a perfectly predictable deformation that commutes with the plaquette, so such a field must vanish in mean square. Choosing $v=p$ kills the first term exactly and forces an error even for the best exterior predictor. Here prediction means erasing a link, which differs from prediction using two Euclidean times.

**Derivation.** At fixed other links the varying part of the exponent is $b\langle U_e,h\rangle$ with $|h|\le6$. Rotate by $\cos t\pm i_j\sin t$ with $\cos t=1-(1+6b)^{-1}$. One sign has action loss at most $6b(1-\cos t)\le1$. Also $(1+6b)\sin^2t\ge1$. For a square $F$ of a linear form in $U_e$, or a sum of such squares,

$$
\sin^2t\,F(i_jU_e)\le 2 F(U_e)+2 F((\cos t\pm i_j\sin t)U_e).
$$

To avoid changing variables by a field-dependent sign, bound the selected weighted term by the sum of **both** rotated weighted terms, paying $\mathrm e$. Each fixed rotation preserves Haar. Summing over the three imaginary units gives [average](../../ym/lean/ym_mass_gap/entropy/rotation.lean),

$$
\mathbb E\left[F(U_e)+\sum_{j=1}^3 F(i_jU_e)\right]\le D_b\mathbb E F(U_e).
$$

For $F=|p\times a|^2$ the bracket on the left equals $2|a|^2$ by quaternion orthogonality. Finally use $|v|^2\le2|a|^2+2|v-a|^2$ and $|p\times a|^2\le2|p\times v|^2+2|v-a|^2$. No independence between adjacent plaquettes was imposed.

## 2. A local gauge-invariant consequence

Take $Q=U_{23}(x)$ in the complementary plane. The exact commutator defect is
$$
M=1-\tau(PQP^{-1}Q^{-1})=2|\operatorname{Im}P\times\operatorname{Im}Q|^2.
$$
For any continuous $W\ge0$ independent of links $(x,0)$ and $(x,2)$, [exterior_floor](../../ym/lean/ym_mass_gap/entropy/commutator.lean) gives
$$
\boxed{D_b^2\,\mathbb E[WM]\ge12\,\mathbb E W.} \tag{2}
$$
The first rotation sum gives $2|\operatorname{Im}Q|^2$. The second gives 3. This works even if $W$ selects an atypical exterior geometry. Setting $W=1$ gives the unconditional floor. For commuting holonomies $M$ is identically zero. This is a genuine distinction from an abelian model.

The implication for the cutoff is limited. For $b\ge1$, $D_b\le bD_1$, so $b^2\mathbb E M\ge12/D_1^2$. This need not measure an infrared effect. For instance, for independent isotropic Gaussian three-vectors $X,Y$ of component variance $\sigma^2$, put $P=\exp(X/\sqrt b)$ and $Q=\exp(Y/\sqrt b)$ using imaginary quaternions. Then $b^2\mathbb E M\to 2\mathbb E|X\times Y|^2=12\sigma^4$. Domination follows from $|\sin u|\le |u|$. This example has no propagation dynamics. It rejects a deduction of a spectral scale from (2) alone.

## 3. What the charged transport estimate sees

For quaternion values $u,v$ at the ends of a link $g$, define
$$
J(g,u,v)=1-\tau(gvg^{-1}u^{-1})=\tfrac12|u-gvg^{-1}|^2.
$$
The [transport proof](../../ym/lean/ym_mass_gap/entropy/transport.lean) bounds $2 |p\times\operatorname{Im}u|^2$ by four times the sum of $J$ around the plaquette. Thus (1) gives a bound using four edge costs and one prediction error, even when the four vertex values are functions of all the links.

There is a stronger direct test on one link when both endpoint fields ignore that link. The [adjoint step](../../ym/lean/ym_mass_gap/entropy/adjoint.lean) gives
$$
D_b\,\mathbb E J(U_e,u,v)\ge 4\,\mathbb E[1-\tau(u)\tau(v)].
$$
For imaginary unit fields this bounds the magnitude of the transported dot product in expectation by $1-4/D_b$, using both $v$ and $-v$. This is color transport. The scalar in the tensor product of two adjoint representations is fixed by every simultaneous rotation, since $(R u)\cdot(R v)=u\cdot v$. Squaring a color contraction to obtain a singlet gap would therefore be invalid. The earlier [ground-state calculation](../quantum/zero-response.md) gives a sharper contraction in its own setting.

## 4. Thermal route and the size of the bulk cancellation

Now let $A$ satisfy [Sized](../../ym/lean/ym_mass_gap/torus/weak.lean), including the Haar small-ball exponent $d$, the plaquette energy bounds and the absence of a link potential. Write $V=(2n)^4$, $S$ for the total unscaled nonnegative action, $Z_n(b)=\int e^{-b S}$ and $P_n=81\log Z_n-\log Z_{3n}$. Here $n\ge3$ counts half lengths.

The improved [gauge orbit count](../../ym/lean/ym_mass_gap/torus/flat.lean) costs $\nu(Q)^{V-1}$ for the transformations preserving the seed constraints, where $Q$ is the small link neighborhood. Integrate a highest remaining vertex first. A lower neighbor already determines a translate of $Q^{-1}$ for its gauge transformation. There is no factor growing with the length of the path back to the root. Four seam anchors range at radius $b^{-1/4}$, and the remaining $4V-4$ links at radius $b^{-1/2}$. The net power is
$$
-d-(4V-4)d/2+(V-1)d/2=-(3V-1)d/2.
$$

[Entropy](../../ym/lean/ym_mass_gap/torus/entropy.lean) yields a constant $C$ independent of box and coupling, for $b\ge r_0^{-4}$,
$$
\frac d2\log b-CV\le \log Z_n+\frac{3d}2 V\log b
\le CV+P_n/54.
$$
The factor 54 comes from the first of four axis stretches. Cutting a temporal seam instead bounds the middle expression by $(C+3d/2)V$ when $\log b\le 2n$, regardless of $P_n$.

Comparing $b$ with $b/2$ and $Rb$ for a fixed sufficiently large $R$ gives, for some $B,c,C'>0$, whenever $b\ge B$ and $\log b\le n$,
$$
 c V\le b\mathbb E_b S\le C' V,\qquad
 \Pr_b(bS\le c V),\ \Pr_b(bS\ge C' V)\le e^{-V}.
$$
Constants can be weakened to use the same pair in both statements. The expectation bound follows by the tangent inequality for $\log Z$. The tail bounds follow by changing the coupling in the integrals over those events. The continuity, conditioning and group assumptions are all in the finite integrals. There is no assumed pressure bound here.

For the faithful Wilson action the [SU(2) corollaries](../../ym/lean/ym_mass_gap/entropy.lean) give, with $L=2n$, mean plaquette $m_L$ and mean squared transverse staple force $\Delta_L$ in the [link identity](../../ym/lean/ym_mass_gap/master_assembly/su2_schwinger_dyson.lean),
$$
 c_1\le b(1-m_L)\le C_1,\qquad
 R_L:=b(18-b\Delta_L)=18b(1-m_L).
$$
Hence $\Delta_L=18/b+O(b^{-2})$ uniformly in this range. The common leading force cancels exactly. The thermal response is
$$
 P_n'(b)=\frac{27 L^4}{b}(R_{3L}-R_L).
$$
Only a bounded residual has been proved. A sufficient signed comparison in the [pressure corridor](../../ym/lean/ym_mass_gap/strip_response/energy.lean) would require an upper bound of order $b\log L/L^4$ on this difference, with constants uniform over the required coupling interval. Bulk stability alone loses essentially the whole volume. The two tails exclude domination by extreme *total* action in the stated weak-coupling range. They do not prove cancellation inside the remaining window.

## 5. A signed test on four consecutive slices

**Paper calculation.** To see where the scalar can recover the lost color response, take the finite spatial box and the infinite-time ground-state chain in temporal gauge as in [electric response](../quantum/zero-response.md). The following argument uses its transfer description, independently of any continuum construction. Let $V_s$ be the spatial action, $B(x,y)=t\sum_e x_e\cdot y_e$, $a=e^{-V_s/2}\psi$ for the positive top wavefunction $\psi$, and $u=D\log a$. The two-slice density is proportional to $a(x)e^{B(x,y)}a(y)$. Write $P$ for the Markov transition in this section only. The left derivatives use the same frame on both slices.

For smooth invariant real $f$, put $g=Pf$, $r=f(Y)-g(X)$, $S_X=u(X)+D_XB(X,Y)$. The simultaneous left rotation of a pair of links leaves $B$ invariant. Changing the output variable in the conditional expectation gives
$$
 Dg=P Df+\mathbb E[r\,u(Y)\mid X].
$$
Take the inner product with $Dg$. Since $D_X(r^2)=-2rDg$, integration by parts on the compact group gives
$$
 \boxed{\|Dg\|^2=\langle Dg,P Df\rangle+
 \tfrac12\mathbb E[r^2\,S_X\cdot u(Y)].} \tag{3}
$$
The sign follows from differentiating the **joint** density at $X$. Replacing $S_X$ by a score of the conditional transition alone drops the derivative of the marginal.

The vacuum factors in the product have local representatives. For consecutive slices $Z,X,Y,W$, set
$$
 A_X=-D V_s(X)+D_X B(X,Z)+D_X B(X,Y),\qquad
 A_Y^+=-D V_s(Y)+D_Y B(Y,W).
$$
Differentiating $\int e^{B(x,y)}a(y)dy=\lambda_0 e^{V_s(x)}a(x)$ gives $\mathbb E[A_X\mid X,Y]=S_X$ and $\mathbb E[A_Y^+\mid X,Y]=u(Y)$. Past and future are independent given the middle pair. Thus the last term of (3) is exactly $\mathbb E[r^2 A_X\cdot A_Y^+]/2$. The conditional predictor $g$ still belongs to the ground-state transition. For a transfer eigenfunction $g=\lambda f$ it is enough to use $r=f(Y)-\lambda f(X)$.

**A falsifiable target.** For a nonconstant eigenfunction the fraction
$$
 \frac{\mathbb E[r^2 A_X\cdot A_Y^+]}{2\lambda\|Df\|^2}
 =\lambda-\frac{\langle Df,P Df\rangle}{\|Df\|^2}
 \ge \lambda-\frac{6t}{6t+4}
$$
uses the charged estimate of the earlier paper calculation, with $\lambda>0$. Thus a mode with $1-\lambda=o(1/t)$ has to replenish essentially the whole minimal color loss or more. At spacing $a_{\rm lat}$ a finite physical mass also gives $1-\lambda=O(a_{\rm lat})$. An estimate that permanently removes a fixed fraction of the $1/t$ cost when $a_{\rm lat}t\to0$ would force all those masses to infinity. That test would reject a nontrivial continuum limit.

A more useful calculation is to resolve the product in (3) by link and by relative time, keeping the sign, before summing it. The subtraction is exact because $\mathbb E[S_X\mid Y]=0$. In particular the $f(Y)^2$ term of $r^2$ contributes zero separately on each link. The terms involving $g(X)$ remain. Merely requiring a positive remainder after this cancellation would rephrase the spectral question. I have no first-principles estimate of the surviving part at order $a_{\rm lat}$.

## 6. A sign check and a slow scalar control

The [one-face experiment](../../ym/experiments/innovation.py) uses the SU(2) character quadrature of [zero response](../../quantum/experiments/zero_response.py). The scalar kernel and its derivative are evaluated separately. For the derivative part of the joint score use $D_X B=-D_Y B$ on each temporal bond. Integrating out the face orientation gives the negative derivative of the scalar kernel at its output, contracted with the radial vacuum score there. The other term uses the adjoint kernel. This checks (3) after conditioning on $X,Y$. It does not simulate the full four-dimensional field.

At $t=10$, $s=4$, for the first nonconstant scalar eigenfunction, the two terms in (3) divided by $\|Dg\|^2$ are as follows. Here $z$ is the spatial face half-trace.

| Spatial potential | Transfer ratio | Transport | Signed response |
|---|---:|---:|---:|
| $s(1-z)$ | 0.109295 | 2.442968 | −1.442968 |
| $s(1-z^2)$ | 0.938828 | 0.201179 | +0.798821 |

The [eight runs](../../ym/data/innovation.txt) use two resolutions. The largest relative identity error at the higher resolution was below $2\cdot10^{-12}$. Omitting the marginal score at $(10,4)$ gave relative errors of about 23.7 and 2.59 respectively. The sign of the response can change at fixed temporal kernel. No estimate of the sign for a four-dimensional Wilson singlet follows from this test.

**Why the second well matters.** Here is a discrete-time counterpart of the [continuous-time control](rotor/control.md). Take $s=t$, let $x,y$ denote the four links at two times, and let $z(x)$ be the real part of their ordered face holonomy. Up to an irrelevant scalar the symmetric transfer kernel on Haar probability is
$$
 K_t(x,y)=\exp\left[-t\left(D(x,y)+1-\frac{z(x)^2+z(y)^2}{2}\right)\right],
 \qquad D=\tfrac12\sum_{j=1}^4 |x_j-y_j|^2 .
$$
Changing the sign of a chosen link on both slices leaves the kernel unchanged and swaps the two signs of $z$. The unique positive normalized top eigenfunction $\psi$ is even by this symmetry and invariant under simultaneous spatial gauge transformations. The function $h=\psi\operatorname{sgn}z$ is gauge invariant, normalized and orthogonal to $\psi$ since the zero set is Haar null.

On pairs with opposite signs, $z(x)^2+z(y)^2\le |z(x)-z(y)|^2\le8D$. The second inequality follows by telescoping the four unit factors. Hence the exponent cost is at least $1-3(z(x)^2+z(y)^2)/8\ge1/4$. The loss in the Rayleigh quotient of $h$ relative to $\lambda_0$ is at most $2e^{-t/4}(\int\psi)^2\le2e^{-t/4}$. For a lower bound on $\lambda_0$, take the normalized indicator of the set where every link is within chord $1/16$ of the identity. Its Haar mass $m$ is positive. For two configurations in this set $D\le8/256$ and $1-z^2\le16/256$ on each, so $\lambda_0\ge m e^{-3t/32}$. Thus the largest nonvacuum scalar transfer ratio satisfies
$$
 \lambda_{\rm scalar}/\lambda_0\ge 1-2m^{-1}e^{-5t/32}.
$$
This variational argument is on paper. It isolates a slow gauge-invariant mode even though the same six-staple upper bound on the temporal link force still applies. The modified spatial potential is essential to this example.

## 7. A bound on the whole low-energy band

Use two **spatial** faces $P=U_{01}(x)$ and $Q=U_{21}(x)$ on slice $X$. Their last edge is shared. Write $M_s=1-\tau(PQP^{-1}Q^{-1})$. The distinct first links still suffice in the rotation argument. For every real continuous amplitude $F$ of the entire configuration, and any continuous $H$ blind to the two first links, [spatial_form](../../ym/lean/ym_mass_gap/entropy/singlet.lean) proves in Lean
$$
 6\mathbb E H^2\le D_b^2\mathbb E[M_s F^2+2(H-F)^2].
$$
Apply (2) with the spatial pair and weight $H^2$, then use $M_s\le2$. There is no assumption about the spectrum or about how well $H$ predicts $F$.

**Paper consequence for the physical transfer.** At fixed spatial volume set $F=f(X)$, $H=f(X_{-1})$ for a continuous gauge-invariant slice function. Take the time period to infinity. The simple positive top eigenfunction gives the stationary two-slice law by the transfer expansion, first for bounded insertions. Continuous invariant functions are dense by Haar approximation and gauge averaging. Since $0\le M_s\le2$ and the transfer is contractive, the inequality extends by continuity. In the ground-state representation with normalized transfer $T$,
$$
 \boxed{\langle f,M_s f\rangle+4\langle f,(I-T)f\rangle
       \ge 6 D_b^{-2}\|f\|^2.}
$$
In particular on the whole band $T\ge1-\epsilon$, the compression of $M_s$ is bounded below by $(6D_b^{-2}-4\epsilon)I$. For $\epsilon=o(b^{-2})$ this excludes any soft state supported on locally commuting plaquettes. This statement includes the vacuum.

**Matching scale for the upper bound, on paper.** Assume the coordinate [chessboard estimate](../quantum/plaquettes.md) for a marked spatial face on dyadic boxes of spatial side $2n$ and time side $2m\ge 2n$. Put $B_p=1-\tau(P)$. Mark the same spatial face at every time by $\exp(bB_p/2)$. Disseminating to all spatial positions of this orientation and then halving all other couplings bounds the ratio of marked to ordinary traces by
$$
 [Z(b/2)/Z(b)]^{1/(2n)^3}\le \exp(2m K)
$$
for $b$ sufficiently large and $\log b\le n$. The last step uses the rectangular lower and cut bounds in [flat_bounds](../../ym/lean/ym_mass_gap/torus/weak.lean) at $b$ and $b/2$. The lost temporal slice costs $O(\log b/m)$ per site. This part uses no small pressure assumption. Taking the $2m$-th root and the infinite-time limit gives
$\|T^{1/2}\exp(b B_p/2)T^{1/2}\|\le e^K$.
Indeed the marked transfer is the symmetric multiplication sandwich, whose norm equals that of the displayed operator by the $A^*A,AA^*$ identity. On the band $T\ge1-\epsilon>0$, applying this bound to $T^{-1/2}f$ yields
$\langle f,\exp(b B_p/2)f\rangle\le e^K\|f\|^2/(1-\epsilon)$.
The same applies to $Q$. Since $M_s\le 8 B_p B_q\le4(B_p^2+B_q^2)$, its band compression is at most $64 e^K/[b^2(1-\epsilon)]$ times the identity. The chessboard and infinite-time steps are outside the Lean audit.

**What this changes.** Both sides now point to the scale $b^{-2}$ for this local observable even on arbitrary superpositions in the low band. This constrains the geometry of a possible soft mode. It leaves the difference between its response and the vacuum response unsigned. The inequality cannot simply be vacuum-subtracted on both sides. A difference of lower bounds gives no lower bound for a difference. The next comparison must retain the sign of the connected response as in (3), or the sign of the two-volume residual in §4.

## 8. What survives refinement at the local normalization?

**Subsequence argument on paper.** Take dyadic four-cubes of side $2n_j$, mesh $a_j\downarrow0$, $n_j a_j\to\infty$, $b_j\to\infty$, $\log b_j\le n_j$. No relation between $b_j$ and a physical mass is used. At each vertex average the nonnegative $M$ of §2 over all signed permutations of the coordinate axes based there. Denote the result by $\bar M$. This choice commutes with coordinate reflections. For a test function $h$ on $\mathbb R^4$ consider the random positive measure
$$
 X_j(h)=a_j^4\sum_x h(a_j x)\, b_j^2\bar M(x).
$$
Take the box centered at zero. The following construction uses the coordinate chessboard argument of §7 for one marked face on the periodic Wilson cubes. This reflection step is a paper input. For each face it gives
$$
 \mathbb E e^{b B_p/2}\le [Z(b/2)/Z(b)]^{1/(2n)^4}\le e^K.
$$
The last inequality is the upper tilt in Lean. Consequently $bB_p$ has uniformly bounded moments of each fixed order. The bound $M\le4(B_p^2+B_q^2)$ and (2) give
$$
 0<c\le\mathbb E b^2\bar M,\qquad
 \sup_j\mathbb E (b_j^2\bar M)^k<\infty \quad (k=1,2,\ldots).
$$
There is no independence hypothesis. The same norm bounds for $X_j(h)$ follow by the triangle inequality times $a_j^4\sum|h(a_j x)|$. In particular the laws are tight on positive locally finite measures with the vague topology. Indeed choose mass bounds on increasing open balls with summable failure probabilities by Markov's inequality. On their intersection local masses are bounded, so diagonal weak compactness on compactly supported tests applies. Pass to a subsequence. Uniform higher moments give convergence of all joint moments on continuous compactly supported tests. In the limit
$$
 \mathbb E X(h)=m\int h,\quad m\ge c,\qquad
 \|X(h)\|_{L^k}\le C_k\|h\|_{L^1}.
$$
Approximating translations by lattice shifts gives stationarity, using the same norm bound on the test differences. The signed permutations remain symmetries. Reflection positivity passes for polynomials in tests supported strictly at positive time. At each fixed positive separation, eventually all constituent plaquettes lie on the appropriate side of the reflection plane. The proof uses the periodic site reflection and positivity of the finite Haar integral.

This only gives a continuum random measure, possibly a deterministic multiple of volume. No rotational restoration, clustering, nonconstant centered limit or Yang–Mills identification is implicit. There is a specific obstruction to upgrading it to a scalar field.

**Bounded covariance obstruction.** Assume additionally full Euclidean rotation invariance of the limiting two-point function. Its centered covariance has a bounded density $C(|x-y|)$, since the finite moment bound gives a bounded bilinear form on $L^1\times L^1$ and stationarity removes the center variable. For real smooth compactly supported spatial $f$, let $H(r)$ be the spherical average of $\int f(x)f(x+r\omega)\,dx$. It is a smooth compactly supported even function. Define
$$
 K_f(t)=4\pi\int_0^\infty r^2 H(r) C(\sqrt{r^2+t^2})\,dr
 =4\pi\int_t^\infty u\sqrt{u^2-t^2}\,H(\sqrt{u^2-t^2}) C(u)\,du.
$$
The second formula gives continuity including $t=0$ by dominated convergence. Moreover $K_f(t)-K_f(0)=O(t^2)$. The missing interval costs $O(t^3)$. For $u\ge t$ use $u(u-\sqrt{u^2-t^2})\le t^2$ and the Lipschitz bound on $H$ over a common compact range for $0\le t\le1$.

Reflection positivity applied to the difference of two narrow time smearings centered at $s/2$ and $t/2$ gives $K_f(s)+K_f(t)\ge2K_f((s+t)/2)$. Hence $K_f$ is convex. It is bounded, so it is nonincreasing on the positive half-line. Its initial right derivative vanishes, forcing it to be constant. Polarizing in $f$ shows that the covariance is time independent as a distribution. Rotation invariance then makes it independent of every coordinate. With clustering the centered covariance is zero. Without clustering at most a spatially and temporally constant random amplitude remains.

The estimate even rules out $C(u)=o(u^{-2})$ near zero for a nonconstant radial covariance represented by a locally integrable function, bounded away from the origin and without contact terms. In that case the missing integral is $o(t)$ and the remaining difference is bounded by a constant times $t^2\int_t^R |C(u)|du=o(t)$. The same convexity argument applies.

**Independent Lean obstruction.** [point_vacuum](../../ym/lean/ym_mass_gap/entropy/point.lean) works in the repository's continuum target. If a Hilbert vector is fixed by the two boosts with off-diagonal entries $\pm3/4$, it lies on the vacuum line. Each boost halves a different null displacement. Conjugate repeatedly, apply strong continuity, then add the two null displacements to obtain all time translations. The sector's zero-atom identity finishes the proof. This is a separate finite-norm statement. A point value of a distribution need not create such a vector.

**Consequence for the attack.** Keeping the local commutator of order one is too weak a normalization for a nontrivial Euclidean scalar continuum field. To extract information on physical excitations, center first, measure correlations of separated smeared insertions and determine the additional divergent field normalization. A comparison of ratios at separated times cancels a common field normalization, but proving that the ratios describe a nonzero continuum field still requires independent control of their scale. This obstruction also explains why placing a local lower bound directly into a proposed mass formula misses the central subtraction.

## Scope and checks

Run `./verify.sh ym-entropy` and `uv run python ym/experiments/innovation.py` at the repository root. This checks the unfolded tests and replays the selected theorem roots. The thermal results use the normalized plaquette action, while the link rotations use the equivalent positive half-trace weight. The lattice estimates before §5 concern finite volumes. The [continuum target](continuum-target.md) still requires nontrivial fields, the continuum symmetries and short-distance identification, and a positive physical spectral threshold.

The single-link conditional law is familiar from [SU(2) heat-bath methods](https://theory.gsi.de/~ebratkov/Conferences/STRONG2021/talks/Jana_Guenther.pdf#page=41). Weak-coupling free energy and periodic ultraviolet stability have established precedents in [Chatterjee](https://arxiv.org/abs/1602.01222) and [Faria da Veiga and O'Carroll](https://arxiv.org/abs/2005.00899). The exact local inequalities and the four-slice diagnostic are derived here. Their novelty has not been established. For the full problem see [Jaffe and Witten](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf).
