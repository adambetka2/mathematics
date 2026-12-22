# Electric response at zero spatial momentum

[Boundary transport](transport.md) · [Odd probes](odd.md) · [Prediction](../ym/response/quantum.md) · [Gauss cost](../ym/bending/gauss_cost.md) · [Momentum estimate](cone.md)

**Paper calculation.** At zero momentum a spatial difference vanishes. A spatial sum of link variations can still respond. We bound the entire sum of squared electric responses of a normalized state after propagation, in two different classes of tests. One allows arbitrary spatial dependence but limited angular degree. The other allows arbitrary angular dependence on the previous time slice. Neither bound pays a factor for the number of links. For the Wilson ground-state chain there is also a cancellation between electric response and an integrated magnetic force, with a quantitative time cutoff. These estimates restrict the possible low-energy states. They do not prove a lower spectral gap.

## 1. The setting and the normalization

Take the $SU(2)$ Wilson kernel of [Currents](currents.md) on a periodic spatial box of even sides at least four, in infinite time. Use unit quaternions and the unit round metric. Write $t>0$ for the temporal coupling and $0\le\beta_p\le s$ for the spatial couplings, constant by orientation. There are $N$ positive spatial links. With $V=\sum_p\beta_p(1-\operatorname{Re}U_p)$ on the slice and $\psi$ the positive normalized top eigenfunction, put
$$
 a_0(x)=e^{-V(x)/2}\psi(x),\qquad
 \nu(dx)=\psi(x)^2dx,\qquad
 P(x,dy)=\frac{e^{t\,x\cdot y}a_0(y)}{Z(x)}\,dy .
$$
Here $dx$ denotes product Haar, $x\cdot y=\sum_e x_e\cdot y_e$, and $Z(x)$ normalizes $P$. The **unprojected** temporal-gauge transfer $P$ is positive, reversible and Markov. It acts componentwise on vector functions. Write $T$ for the physical restriction. Time-separated color vectors are in the same temporal frame. In an unfixed gauge the formulas include the temporal transports.

Let $D_e f$ be the three derivatives for $x_e\mapsto e^{u b}x_e$ in an orthonormal basis of imaginary quaternions $b$. Write $D f=(D_e f)_e$, with squared norm $\sum_e\mathbb E_\nu |D_e f|^2$. If $f$ is invariant under gauge transformations $g$, then
$$
 D_e f(gx)=\operatorname{Ad}_{g_{o(e)}}D_e f(x)
$$
where $o(e)$ is the origin of $e$. The derivative annihilates all infinitesimal gauge transformations. Equivalently, at each vertex its outgoing contributions minus its incoming contributions, transported to that vertex, sum to zero. This follows by varying that vertex alone. The three components at a single edge transform nontrivially although $f$ is a singlet. For translation-invariant $f$ these vector functions are translates within each edge direction. Their **squared** norms add. A sum of untransported color vectors at different vertices would have no such gauge-invariant meaning.

For a normalized physical state $g$ put $\Delta(g)=1-\|Tg\|^2$. We use the notation $\Delta(f)=\|f\|^2-\|Tf\|^2$ without normalization as well. If $g=T^m x/\|T^m x\|$, $m\ge1$, and $r=\|T^m x\|/\|x\|>0$, then
$$
 \Delta(g)\le 1-r^{2/m}\le\frac{2\log(1/r)}{m}. \tag{1}
$$
Indeed $s_j=\|T^j x\|^2$ satisfies $s_j^2\le s_{j-1}s_{j+1}$ by symmetry and Cauchy–Schwarz. The last ratio $s_{m+1}/s_m$ is at least the geometric mean of the preceding $m$ ratios. One can start this comparison after any earlier preparation time, using its physical norm. In particular no ordinary path norm of the initial insertion is required.

## 2. A spatially integrated bound with one layer of prediction

For a smooth physical slice function $f$ define the two-sided linear prediction error
$$
 Q(f)=\left\langle f,\frac{1-P^2}{1+P^2}f\right\rangle,\qquad
 \tfrac12\Delta(f)\le Q(f)\le\Delta(f).
$$
This is the minimum squared error in predicting $f(X_0)$ by $u(X_{-1})+u(X_1)$. Expand the square and solve $(1+P^2)u=Pf$. By reflection there is no gain in unequal predictors. The formula agrees with the [two-time quantum prediction calculation](../ym/response/quantum.md).

At every coupling we have
$$
 \boxed{\quad \|P D f\|^2\le (16s+2t) Q(f).\quad} \tag{2}
$$
Here the order of the operators matters. One takes an electric derivative and **then** propagates the colored result for a single step. For a normalized $g$ of (1) at isotropic coupling $\beta$, the right side is at most $36\beta\log(1/r)/m$. Every charged transfer band $[\sigma,1]$ with $\sigma>0$ therefore obeys
$$
 \|\mathbf1_{[\sigma,1]}(P)Dg\|^2
 \le 36\beta\,\sigma^{-2}\log(1/r)/m.
$$
This estimate is compatible with a large electric gradient in bands near transfer eigenvalue zero.

**Proof.** Write $z=X_{-1}, x=X_0, y=X_1$. The conditional action at $x$ is $S=V(x)-t\,x\cdot(y+z)$. For any vector of angular coefficients $b=b(z,y)$ independent of the middle links, denote the directional derivative by $D_b$. It is a divergence-free Killing field at fixed neighbors. Conditional integration by parts gives
$$
 \mathbb E[D_b S\mid z,y]=0,\qquad
 \mathbb E[(D_b S)^2\mid z,y]=\mathbb E[D_b^2 S\mid z,y]\le (16s+2t)|b|^2 .
$$
A spatial face costs at most $s(\sum_{e\in p}|b_e|)^2$ by differentiating its four unit factors. Each edge occurs in four spatial faces. The acceleration of $e^{u b_e}x_e$ has norm $|b_e|^2$. This gives the two constants. Consequently
$$
 |\mathbb E\,b\cdot D f(x)|^2
 =|\mathbb E(D_b S)[f(x)-u(z)-u(y)]|^2
 \le (16s+2t)\mathbb E|b|^2\,Q(f)
$$
with the minimizing $u$. This proves even the bound for $\mathbb E[D f(X_0)\mid X_{-1},X_1]$. Taking just $b(z)$ proves (2). All conditional calculations can first use bounded fields and pass by truncation.

**Revealing the middle links.** Fix any ordering of the links. In fact
$$
 \sum_e\mathbb E\left|
   \mathbb E[D_e f(X_0)\mid X_{-1},X_1,X_{0,<e}]
 \right|^2\le (16s+2t)Q(f). \tag{2a}
$$
Each coefficient $b_e$ can use the two neighboring slices and every earlier link in the middle slice. To see this, write $J_e=b_e\cdot D_e S$. At fixed $z,y$ integrate $J_e^2$ by parts at $e$. For $e<d$ integrate $J_e J_d$ by parts at $d$. Neither coefficient depends on link $d$. The result is the corresponding mixed second derivative of $S$ with coefficients frozen. The two link derivatives commute. Thus the sum of all the terms again costs at most $(16s+2t)\mathbb E|b|^2$. The pairing with the prediction residual uses integration by parts at $e$ separately for each summand. Taking $b_e$ equal to the displayed conditional mean proves (2a). This argument requires no derivatives of a coefficient with respect to the earlier links. It still leaves open responses that require access to the link being differentiated.

**An odd realization.** For an equivariant $b=b(z)$ let
$$
 A_b(z,x)=\mathbb E[D_b S\mid z,x]=-D_{x,b(z)}\log P(z,x).
$$
The second equality follows by differentiating the marginal density of $x$ given $z$. The variable has mean zero given $z$. Thus $W_b=A_b(X_0,X_1)-A_b(X_0,X_{-1})$ is odd, with $\mathbb E W_b^2\le2(16s+2t)\|b\|^2$. Also
$\mathbb E[(W_b)_{-1}f(X_0)]=\langle b,P D f\rangle$
by independence of the two neighboring slices given the middle one. The choice $b=P D f$ is equivariant, and for a zero-momentum state the resulting scalar is translation invariant. The odd probe may be spatially nonlocal. The local three-slice calculation proved (2) without evaluating this conditional expectation.

## 3. Bounded angular degree, without prediction

There is a second estimate using the same slice. Write $v_e(x)=b_e(x)x_e$ in the angular frame. Let $Z_v,W_v$ be the [even divergence and odd probe](currents.md#the-wilson-test-without-a-vacuum-wavefunction) for this field. The divergence bound and the unit sphere connection give
$$
 A_v=\mathbb E Z_v^2
 \le 2\|Db\|^2+(6+16s+2t)\|b\|^2 .
$$
Indeed each angular frame rotates covariantly by half the Lie bracket in its own link. Summing its squared contribution over the three basis directions gives $2|b_e|^2$. Apply $|u+v|^2\le2|u|^2+2|v|^2$ and add the Ricci and action bounds of [Currents, equation (7)](currents.md). Integration by parts with $Z_v$, subtracting the same two predictors, yields
$$
 |\langle b,D f\rangle|^2
 \le [2\|Db\|^2+(6+16s+2t)\|b\|^2]\, Q(f). \tag{3}
$$

Let $\Pi_d$ be orthogonal projection in the vector $L^2(\nu)$ onto fields with components of **total** quaternion polynomial degree at most $d$. For every fixed $d$,
$$
 \boxed{\quad\|\Pi_d D f\|^2\le C_d(1+s+t)\, Q(f).\quad} \tag{4}
$$
The number of input or output links is unrestricted. In fact condition on the complement of a single color of spatial links at time zero, using six colors as in [Transport §2](transport.md#2-a-strict-saving-on-physical-fields). The conditional law is a product of one-link laws with field lengths at most $4s+2t$. The [conditional polynomial estimate of §2a](transport.md#2a-polynomial-fields-including-growing-supports) gives the uniform bound $C_d(1+s+t)$ on the derivative norm squared divided by the norm squared in one link. In the conditional orthogonal expansion by subsets of centered inputs, only subsets of size at most $d$ occur. For each derivative link, components containing it remain orthogonal after differentiation by the other centered inputs. Thus the sum of derivative norms squared over the color costs at most $d$ times the one-link constant. Sum over the six colors and all output components to get (4) from (3). No plaquette-tail estimate is used in this step.

**Extension to future words.** In any Wilson Gibbs state with the reflection hypotheses of [Odd](odd.md), use local equivariant fields of the indicated total degree. For a class $g=[G]$ of an arbitrary future word the response of $j_v=[Z_v-W_v]$ satisfies
$$
 \sup_{b\ne0}\frac{|\langle j_v,g\rangle|^2}{\|b\|^2}
 \le C_d(1+s+t)\Delta(g). \tag{5}
$$
The proof uses the same conditional estimate for $A_v$, then the [OS divergence inequality](odd.md#prescribing-a-response-without-a-conditional-wavefunction). For words strictly to the future the numerator uses just $\mathbb E W_vG$. For a slice function the pairing agrees with $\langle b,D f\rangle$. This extends the bound even in the absence of a slice realization of the infinite-volume OS space.

In particular, at spacings $a\to0$, $am\to\tau>0$, $a(1+s+t)\to0$ and $r$ bounded below in (1), the left side of (5) tends to zero **uniformly** over these fields. This rules out a fixed positive response at bounded angular degree and bounded field norm even for spatial sums with arbitrarily many terms. It does not bound response divided by a possibly much smaller optimized odd variance.

## 4. Which force can maintain the electric response?

Return to the finite spatial torus and its ground-state chain. Define
$$
 F=D V,\qquad u=D\log a_0,\qquad q=\frac{6t}{6t+4}.
$$
Each edge component of $F$ has norm at most $4s$. The two fields transform by the adjoint representation at the origin of each edge, as does $D f$. Write $\mathcal C$ for this space of equivariant arrays.

**Uniform damping of a color vector.** For $B\in\mathcal C$,
$$
 |(P B_e)(x)|\le q (P |B_e|)(x),\qquad \|P B\|\le q\|B\|. \tag{6}
$$
To prove it, integrate the endpoint of the transition over its gauge orbit at the origin of $e$. Haar disintegration follows by fixing one incident link to identity. The factor $a_0$ is invariant. The only varying weights are the six touching temporal bonds. Each is the exponential of a linear functional of the unit quaternion $g$ of norm $t$. Thus the conditional group density is proportional to $e^{h w\cdot g}$, $0\le h\le6t$, $|w|=1$. Put $g=w z$ with real part $z_0$ of $z$. By rotation symmetry of the imaginary coordinates, the mean of $\operatorname{Ad}_z$ is scalar, with scalar $(4\mathbb E z_0^2-1)/3$ by the quaternion rotation formula. It is nonnegative since tilting the symmetric real-coordinate law by $\cosh(h z_0)$ increases the second moment. Integration by parts with $z_0\nabla z_0$ gives
$$
 4\mathbb E z_0^2-1=h\,\mathbb E[z_0(1-z_0^2)]\le h(1-\mathbb E z_0^2).
$$
The scalar is at most $h/(h+4)\le q$. This proves the pointwise estimate, then Jensen and stationarity prove the norm estimate. The transfer preserves $\mathcal C$ by simultaneous equivariance.

**The vacuum derivative has a convergent expansion.** In the eigenfunction equation $Z=\lambda_0 e^V a_0$ for the top transfer eigenvalue $\lambda_0$, take a left angular derivative. The dot kernel is invariant under the same left multiplication on the chosen input and output link. Changing the output variable moves the derivative entirely onto $a_0$. Thus $D\log Z=Pu$ and
$$
 (I-P)u=-F,\qquad u=-\sum_{j\ge0}P^j F,\qquad
 \sup_x |(P^j F_e)(x)|\le4s q^j . \tag{7}
$$
The identities use the inverse only on $\mathcal C$. They do not assume any contraction on the physical centered space. The same differentiation of $P f$ gives
$$
 D P f=P D f+P(fu)-(Pf)(Pu).
$$
For an eigenfunction $P f=\lambda f$ with $\lambda>q$ one consequently has the exact formula
$$
 D f=-(I-P/\lambda)^{-1}(fF)+f(I-P)^{-1} F .
$$
Both inverses are charged. The second term subtracts the vacuum contribution. The signs follow also by inserting $f=1$.

**Testing the actual vacuum direction.** On $\mathcal C$ let
$$
 R=(I+P)(I-P)^{-1},\qquad
 \mathcal B_d=R\{b\in\mathcal C:\ \deg b\le d\}.
$$
The degree is the total degree of §3. These new trial fields can have arbitrary angular complexity and spatial range. In fact (7) gives
$$
 D\log\psi=-\tfrac12 R F\in\mathcal B_4 .
$$
The same is true of every fixed scalar reweighting by link, since these diagonal operations commute with $P$. There is a uniform bound on the **whole subspace**,
$$
 \boxed{\quad \|\operatorname{proj}_{\mathcal B_d}D f\|^2
 \le C'_d(1+s+t)\, Q(f).\quad}
$$
Indeed for $B=Rb$ put $w=(I-P)^{-1}b$. Then $B=b+2Pw$ and positivity implies $\|b\|,\|w\|\le\|B\|$. Test the two terms against $D f$ using (4) and (2) respectively. This proof loses no factor of $(1-q)^{-1}$ even as $q\to1$. The same argument for $B=(I-P)^{-1}b=b+PB$ controls the subspace containing $D\log a_0$.

In particular (1) suppresses the response to the logarithmic vacuum derivative divided by its field norm. This differs from a bound on the log-vacuum **Hessian** contracted with two derivatives of $f$, the signed term in [Gauss cost](../ym/bending/gauss_cost.md#3-what-the-interacting-vacuum-can-cancel). No sign estimate for that term is claimed.

**A quantitative force comparison for any normalized propagate.** For $j\ge0$ use the connected force at time $j+1$,
$$
 G_j(f)(x)=
 \mathbb E\big[(f(X_1)-P f(x))F(X_{j+1})\mid X_0=x\big].
$$
The measured force at the distant end is a sum of the four adjacent magnetic plaquette derivatives for each edge. Temporal transport is essential. For every integer $k\ge0$,
$$
 \boxed{\quad
 \left\|D P f+\sum_{j<k}G_j(f)\right\|
 \le\sqrt{(16s+2t)Q(f)}
   +\frac{4s\sqrt N\,q^k}{1-q}\sqrt{\Delta(f)} .
 \quad} \tag{8}
$$
Indeed $G_j(f)$ is the conditional covariance of $f(X_1)$ and $(P^j F)(X_1)$. By (7) and conditional Cauchy–Schwarz its norm is at most $4s\sqrt N q^j\sqrt{\Delta(f)}$. Summing the tail leaves $P D f$ by the differentiated formula, which is bounded by (2).

For $k\ge1$ a sharper second term in (8) is $t\sqrt N q^{k-1}\sqrt{\Delta(f)}$. Sum the remaining fields before applying Cauchy–Schwarz. By (7) their sum is $-P^k u$. Direct differentiation of the kernel gives $Pu=D\log Z$, of norm at most $t$ per link since it is an average of temporal bond derivatives. Apply (6) another $k-1$ times. One can take $k=1+\lceil (1-q)^{-1}\log_+(t\sqrt N)\rceil$ independently of the spatial coupling.

The first term in (8) comes from an observable whose price is uniform in volume. For the second, with $\log_+ u=\max(0,\log u)$, take
$$
 k=\left\lceil(1-q)^{-1}\log_+\!\left(\frac{4s\sqrt N}{1-q}\right)\right\rceil
$$
when $s>0$ and $k=0$ otherwise. Then the tail coefficient is at most one. For isotropic $\beta\ge1$ this uses $O(\beta\log(2N\beta))$ layers. In particular, if $a\beta\log(2N\beta)\to0$ and the assumptions following (5) hold, then $ak\to0$ and for the unit propagated $g$,
$$
 \left\|D P g+\sum_{j<k}G_j(g)\right\|\longrightarrow0 .
$$
Thus any electric norm $\|D P g\|$ bounded away from zero in this regime requires a matching, opposite connected magnetic response within a vanishing physical time. This conclusion is in the spatially summed squared norm, with no division by the volume. It is also possible that both norms go to zero.

There is a direct local path interpretation of the cancellation. Put $B_e(x,y)=D_{x,e}(x_e\cdot y_e)$. Differentiation of the transition at its input gives
$D P f=\mathbb E[(f(X_1)-P f(x))t B(x,X_1)\mid X_0=x]$.
In (8) both electric and magnetic insertions therefore refer to variations of the Wilson action. The conditional centering and the prepared state can still be nonlocal. A lower bound on either term remains open.

## 5. Electric flux is a different sector

There is a finite-volume bound on the physical states with nontrivial center flux. Let $L_i$ be the spatial periods and $A_i=\prod_{j\ne i} L_j$. For each direction $i$ and each fixed initial coordinate $x_i=\ell$, multiply every forward $i$-link starting in that plane by $-1$. Such a sheet flip preserves every spatial plaquette. Two parallel sheet flips together are a vertex gauge transformation, using the center on the sites between them. Thus a physical flux character takes the same sign on all $L_i$ translates of a sheet. Denote the set of its odd directions by $J$.

For a vector in this sector,
$$
 \boxed{\quad \|T^m f\|\le
 \left[\prod_{i\in J}\tanh(t A_i)^{L_i}\right]^m\|f\|.\quad} \tag{9}
$$
This includes zero-momentum states. To see it, consider the group of all independent sheet flips on the unprojected slice. The sheets have disjoint link sets, and $a_0$ is invariant under each flip by symmetry and uniqueness of the positive top eigenfunction. Conditional on the endpoint orbit and the starting slice, the signs of a representative $y$ are independent. The mean sign on a sheet $S$ is $\tanh(t\sum_{e\in S}x_e\cdot y_e)$, of absolute value at most $\tanh(t A_i)$. A character contributes the product over exactly its odd sheets. Hence $|P f|\le(\prod_{i\in J}\tanh(t A_i)^{L_i})P|f|$ pointwise. Use Jensen, stationarity and commutation of $P$ with these flips.

The rate in (9) can be exponentially small in transverse area at weak coupling. A contractible Wilson loop has even intersection with each sheet and excites only $J=\varnothing$, where the bound is one. This distinguishes physical winding flux from the single-site charged components in (6).

## 6. The open case

Consider normalized zero-momentum states whose norm hardly decreases on a fixed physical block. Taking that block as the preparation in (1) changes these states by a vanishing norm when the block ratio tends to one, by positivity of the transfer. Equations (2)–(5) constrain their derivatives and responses after this preparation. Equations (6)–(8) locate the force contribution needed if the total derivative remains appreciable. They do not prevent the derivative from concentrating at increasingly high angular degree and small charged transfer eigenvalue, or from becoming small everywhere. The center-neutral sector remains open. Neither a uniform positive physical gap nor a continuum construction follows.

## Numerical check on a single spatial square

Run [zero_response.py](../../quantum/experiments/zero_response.py) with NumPy. The graph has four independent spatial links and one spatial face. At fixed starting links the bare temporal kernel multiplies each link by an independent central increment. Moving the increments past the fixed links only conjugates them. Thus the product holonomy receives the fourth convolution power. For a character $\chi_n(\theta)=\sin((n+1)\theta)/\sin\theta$ the multiplier is $(\mathbb E\chi_n/(n+1))^4$ with the one-link weight proportional to $e^{t\cos\theta}$. Indeed the average representation matrix commutes with the irreducible representation, so is scalar with this one-link normalized trace. The left angular gradient commutes with central convolution. Its three components on the first link are the unit imaginary axis times $\partial_\theta\chi_n$. The squared radial derivative norm in Haar is $n(n+2)$ by the radial Laplacian.

The script uses these two expansions to compute the scalar and adjoint transfers separately. It checks (2) with the one-face Hessian constant $4s+2t$, (6) with two touching temporal bonds per vertex, the vacuum derivative in (7), and the differentiated force equation on five successive normalizations. This finite numerical check does not address the thermodynamic limit.
