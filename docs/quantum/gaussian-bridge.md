# A Wilson transfer estimate without an angular cutoff

[Framework](../../quantum/readme.md) · [One-slice derivatives](zero-response.md) · [Local stars](star-response.md) · [Currents](currents.md) · [Lean proof](../../quantum/lean/gromov/quantum/gaussian_bridge.lean) · [Checks](../../quantum/experiments/gaussian_bridge.py)

**Result.** For the four-dimensional Wilson transfer, a state $f$ that loses little norm in one step admits a smooth representative $g$ on two neighboring slices. Its entire squared spatial gradient costs at most $\beta_t/2$ times the squared norm loss. Its conditional mean on the first slice is **exactly** the propagated state. The estimate includes collective variations, all angular degrees and zero spatial momentum.

The same construction over $n$ bonds lifts a signal of size $n\|T^n f\|$ with gradient cost bounded by the loss over the **one** interval. This gives a sufficient bound at the scale of stochastic quantization, $\beta_t K_a=O(a^{-2})$, for a positive physical mass. Only sums of adjacent-slice tests are needed in the static inequality defining $K_a$. Establishing that inequality on the weak-coupling trajectory remains open.

The lift controls the gradient of a representative on a pair. It does not bound the gradient of its conditional mean on a single slice. The conditional kernel depends on the retained field, and differentiating it is precisely the difficulty in the [one-slice calculation](star-response.md).

## 1. The exact intermediate variable

Use $SU(2)$ unit quaternions and the unit round metric, a finite periodic spatial lattice with $N$ positive links, infinite time and temporal coefficient $\beta=\beta_t>0$. Work in temporal gauge. The spatial coupling can be arbitrary. In the [ground-state chain](zero-response.md#1-the-setting-and-the-normalization) the two-slice probability law is
$$
 \mu(dx,dy)=c\,e^{\beta x\cdot y}\alpha(dx)\alpha(dy),\qquad
 \alpha(dx)=e^{-V(x)/2}\psi(x)\,dx .
$$
Here $dx$ is product Haar and $\psi$ the positive normalized vacuum. The common marginal is $\nu=\psi^2 dx$. Write $T$ for the reversible transfer $Tf(x)=\mathbb E[f(Y)\mid X=x]$ and $\Delta(f)=\|f\|_\nu^2-\|Tf\|_\nu^2$. The full temporal-gauge operator preserves the physical subspace. Unless specified, the tests are real.

Embed the two slices in $\mathbb R^{4N}$. Let $k_s$ be the Euclidean heat kernel of covariance $(s/\beta)I$. Since $|x|^2=|y|^2=N$, the weight $e^{\beta x\cdot y}$ is a constant times $k_1(x-y)$. For $0<s<1$, insert the auxiliary point
$$
 Z_s=(1-s)X+sY+\sqrt{s(1-s)/\beta}\,\xi,\qquad \xi\sim \mathcal N(0,I)
$$
with independent noise. The joint density relative to $\alpha(dx)\,dz\,\alpha(dy)$ is proportional to $k_s(z-x)k_{1-s}(z-y)$. In particular $X,Y$ are independent given $Z_s$. This is an exact Gaussian bridge in the **ambient** space, with the original endpoints on the group. It leaves the Wilson action unchanged. For general background on Schrödinger bridges see [Stromme](https://proceedings.mlr.press/v206/stromme23a.html).

Define $F_s(z)=\mathbb E[f(Y)\mid Z_s=z]$ and $v_s=\mathbb E[F_s(Z_s)^2]$. Then
$$
 v_0=\|Tf\|^2,\qquad v_1=\|f\|^2,\qquad
 \boxed{\quad\beta v_s'=\mathbb E|\nabla F_s(Z_s)|^2.\quad} \tag{1}
$$
In particular the total integral of the right side is exactly $\beta\Delta(f)$.

**Proof.** Put $a_s=k_s*\alpha$, $b_s=k_{1-s}*\alpha$, $d_s=k_{1-s}*(f\alpha)$. The density of $Z_s$ is $c' a_s b_s$, with $c'$ independent of $s$, and $F_s=d_s/b_s$. With $L=\Delta_{\mathbb R^{4N}}/(2\beta)$ we have $\partial_s a_s=L a_s$ and $\partial_s b_s=-L b_s$, $\partial_s d_s=-L d_s$. Thus
$$
 \partial_s(b_s F_s^2)=-L(b_s F_s^2)+\beta^{-1}b_s|\nabla F_s|^2 .
$$
Integrate against $a_s$. The two Laplacians cancel by parts. For continuous $f$ the quotient and every fixed order of its spatial derivatives are bounded on interior time intervals since they are normalized tilted integrals over a compact set. The Gaussian tails control differentiation and integration by parts. At zero, $F_s(Z_s)\to Tf(X)$ by the continuous convolution formula. At one, $Z_s\to Y$, and a bounded continuous extension of $f$ to the ambient space predicts $f(Y)$ with vanishing squared error. The conditional expectation does at least as well. Approximation in $L^2(\nu)$ gives continuity of $v$ for any $f\in L^2$, uniformly in the parameter by conditional contraction. On any compact interior interval all the numerator kernels and their derivatives have Gaussian bounds with at most a polynomial times $e^{C|z|}$ loss in the ratio, since the support is compact and $f\in L^1(\alpha)$. Thus the derivative formula also holds in the interior for these inputs.

The construction applies unchanged to group-valued links embedded by a faithful unitary representation with inner product $\operatorname{Re}\operatorname{Tr}(U^*V)/d$ and the induced metric. It uses constant length and the dot-product temporal action. If $f$ is invariant under gauge transformations then $F_s$ is invariant under simultaneous orthogonal transformation of its argument by the spatial vertex gauges. This follows by the same change on both endpoints.

## 2. Bring the gradient back to the original Wilson links

Let $Jg(x)=\mathbb E[g(X,Y)\mid X=x]$ and $Rg(y)=\mathbb E[g(X,Y)\mid Y=y]$. Define the smooth two-slice function
$$
 g_s(x,y)=\mathbb E_\xi F_s((1-s)x+sy+\sqrt{s(1-s)/\beta}\,\xi).
$$
Independence conditional on $Z_s$ gives $Jg_s=Tf$. Also $\langle f,Rg_s\rangle=v_s$. Writing $u_s(x,y)=\mathbb E_\xi\nabla F_s(Z_s)$ for the gradient averaged at these endpoints yields
$$
 \nabla_x g_s=(1-s)\Pi_x u_s,\qquad
 \nabla_y g_s=s\Pi_y u_s,\qquad
 \|u_s\|_\mu^2\le\beta v'_s ,
$$
where $\Pi$ projects to the tangent bundle of the product of spheres. The norms sum **all** components on **all** links.

By reversibility $\mathbb E[f(X)\mid Z_s]=F_{1-s}(Z_s)$ and $Z_s$ has the same law as $Z_{1-s}$. Therefore
$$
 v_s+v_{1-s}\ge 2\mathbb E[F_s(Z_s)F_{1-s}(Z_s)]=2\langle f,Tf\rangle .
$$
Apply the mean value theorem to $s\mapsto v_s-v_{1-s}$ on $[0,1]$. At some interior $s$, $v'_s+v'_{1-s}=2\Delta(f)$. Put $g=(g_s+g_{1-s})/2$ and $\mathcal E(g)=\|\nabla_x g\|_\mu^2+\|\nabla_y g\|_\mu^2$. Then
$$
 \boxed{\quad Jg=Tf,\qquad \langle f,Rg\rangle\ge\langle f,Tf\rangle,\qquad
 2\mathcal E(g)\le\beta\Delta(f).\quad} \tag{2}
$$
Indeed the two gradients before tangential projection are half the two outputs of the matrix with rows $(1-s,s)$ and $(s,1-s)$ acting on $(u_s,u_{1-s})$. The matrix is a contraction. This is [`EdgeSpace.lift`](../../quantum/lean/gromov/quantum/gaussian_bridge.lean), using `Path` for the analytic inputs. The choice of $s$ may depend on $f$. Alternatively the integral average $\int_0^1g_s\,ds$ is a linear lift in the Sobolev space, by the same paired inequality and Jensen. For smooth trial spaces the single pair of times suffices.

There is also a norm comparison. Conditional contraction gives $\|Tf\|\le\|g\|_\mu\le\|f\|$. In fact $\|g_s\|^2\le v_s\le\|f\|^2$, so
$$
 \|g-Tf(X)\|_\mu^2=\|g\|_\mu^2-\|Tf\|^2\le\Delta(f).
$$
For a unit state prepared by $m$ steps at norm ratio $r>0$, [log convexity](zero-response.md#1-the-setting-and-the-normalization) gives $\Delta(f)\le2\log(1/r)/m$. Thus if $am$ stays bounded below, $r$ stays positive uniformly and $a\beta\to0$, a norm-one signal survives in the pair while **its full gradient tends to zero**. No growth bound on spatial volume enters. This identifies a necessary static phenomenon for surviving states, at the exact order of the one-step loss.

## 3. One physical block, no temporal multiplicity assumption

Fix $n\ge1$. On bond $(X_i,X_{i+1})$, use (2) with input $T^{n-1-i}f$. Denote the resulting function by $g_i$ and put $Y=\sum_{i=0}^{n-1}g_i(X_i,X_{i+1})$. The Markov property gives
$$
 \mathbb E[Y\mid X_0]=n T^n f,\qquad
 2\sum_i\mathcal E(g_i)\le\beta(\|f\|^2-\|T^n f\|^2). \tag{3}
$$
Each term has the same conditional mean. The gradient costs telescope. Take centered $f$. Then every $g_i$ is centered. If $f$ is gauge invariant or neutral under center sheets, the construction preserves the corresponding symmetry of the two-slice tests. The auxiliary Gaussian law is invariant under these simultaneous rotations or sign flips.

A sufficient **static** estimate on this slab is
$$
 \operatorname{Var}\left(\sum_i g_i(X_i,X_{i+1})\right)
 \le 2A_n \sum_i \mathcal E(g_i) . \tag{4}
$$
It suffices to control just the variance of the conditional mean given $X_0$, the hypothesis `EdgeSpace.Slab`. For (4), a Poincaré bound with constant $K_n$ against the sum of squared spatial-link gradients of the whole function in temporal gauge gives $A_n=K_n$, since each link belongs to at most two bonds. No products of more than two neighboring time layers need be tested in the summands. One must still cover arbitrary spatial dependence in the relevant sector.

**Without fixing the gauge.** Use the gauge-invariant version of each $g_i$, parallel transporting the second slice back by the intervening temporal links. The squared derivative in one temporal link is at most six times the sum of the squared second-endpoint derivatives on its six incident spatial links. Count each spatial link at both endpoints. Simultaneous gauge invariance gives the same estimate using the first slice. Thus the temporal contribution per bond is at most $12\min(\|\nabla_x g_i\|^2,\|\nabla_y g_i\|^2)\le6\mathcal E(g_i)$. A bound $K_n$ against the full sum of squared link gradients gives (4) with $A_n=4K_n$. These are upper estimates. They concern the actual open segment of the stationary chain, with its endpoint law included.

By (3), (4) gives
$$
 n^2\|T^n f\|^2\le A_n\beta(\|f\|^2-\|T^n f\|^2).
$$
Consequently if $A_n\beta\le C n^2$, then $\|T^n f\|^2\le C\|f\|^2/(1+C)$. Only a finite common $C>0$ is needed. A physical block with $an\to\tau>0$ gives rate at least $\log(1+1/C)/(2\tau)$ on a supplied continuum OS system if its centered vectors are approximated on a dense domain with the required physical norms and propagated norms. This uses the [one-block argument](../../quantum/lean/gromov/quantum/transfer.lean). A prescribed periodic continuum sequence needs a separate comparison or the two-front variant below. A finite cylinder and a symmetric periodic torus are distinct ensembles.

## 4. A single time-independent test and the square-root rate

At fixed finite spatial size use the stationary infinite chain. In place of (4), assume for every centered smooth edge reading $g$ in the relevant sector that
$$
 \limsup_{n\to\infty}\frac1n
 \operatorname{Var}\sum_{i=0}^{n-1}g(X_i,X_{i+1})\le 2 A\,\mathcal E(g).
 \tag{5}
$$
The same upper bound for **all** such time lengths implies (5). This is a static susceptibility bound at zero temporal frequency. A uniform full spacetime Poincaré estimate on the required tests supplies $A=4K$ as above. If the bound is only asymptotic one may use any $A'>A$ and pass down to $A$ for nonzero energy. A zero-energy smooth test is constant by full support and connectedness.

Let $U_i=f(X_{i+1})-Tf(X_i)$ for centered $f$. These are orthogonal innovations, each of squared norm $\Delta(f)$. Write $u_j=\langle f,T^j Jg\rangle$. Direct conditioning gives
$$
 \mathbb E\left[g(X_j,X_{j+1})\sum_{i=0}^{n-1} U_i\right]
 =\langle f,Rg\rangle-u_1+\sum_{k=0}^{j-1}(u_k-u_{k+2})
 =\langle f,Rg+Jg\rangle-u_j-u_{j+1}.
$$
The future terms vanish, the simultaneous term is the first difference displayed, and for $i<j$ reversibility gives $u_{j-i-1}-u_{j-i+1}$. On this finite spatial lattice the strictly positive continuous kernel on a compact space is mixing for each fixed coupling. Its speed need not be uniform. Thus $u_j\to0$. Cauchy–Schwarz on the two normalized time sums gives
$$
 |\langle f,Rg+Jg\rangle|^2\le2A\,\mathcal E(g)\,\Delta(f).
$$
Use (2) for this same $f$. For every unit centered $f$ in the tested sector, $q=\langle f,Tf\rangle\ge0$ satisfies
$$
 \boxed{\quad 2q\le\sqrt{A\beta}\,\Delta(f)
 \le\sqrt{A\beta}\,(1-q^2).\quad} \tag{6}
$$
The positive transfer norm has the same bound. For a nonzero eigenratio $q=e^{-aE}$ it gives $\sinh(aE)\ge1/\sqrt{A\beta}$ if $A>0$. In particular $a^2 A\beta\le C<\infty$ with $C>0$ gives an asymptotic physical lower rate $1/\sqrt C$. The [formalization](../../quantum/lean/gromov/quantum/gaussian_bridge.lean) checks the finite innovation identity, the limiting Cauchy–Schwarz step, (6), and $1-q\ge 1/(1+\sqrt{A\beta})$.

The order in (6) is sharp for scalar Gaussian transfer. For stationary unit variance and correlation $0<q<1$, the pair density is of the same form with $\beta=q/(1-q^2)$ and Gaussian endpoint weights. The full time-chain gradient Poincaré constant is $K=(1+q)/(1-q)$ by the maximum of the covariance Fourier series. The repeated test $g(x,y)=(x+y)/2$ forces $A\ge K$, and the overlap bound gives $A\le K$ as an admissible choice. Then $\sqrt{A\beta}=\sqrt q/(1-q)$, differing from the necessary $2q/(1-q^2)$ by a ratio tending to one.

### Sharp bound using time reversal

In fact (5) need only hold for **time-symmetric** readings. Write $h_s(x,y)=(g_s(x,y)+g_s(y,x))/2$. Now apply the matrix contraction from Section 2 to $u_s(x,y)$ and $u_s(y,x)$ at the **same** time. The input norms are equal by reversal. Thus
$$
 2\mathcal E(h_s)\le\beta v_s',\qquad
 \langle f,(J+R)h_s\rangle=q+v_s
$$
for centered unit $f$. Take $q>0$ and put $r=v_0=\|Tf\|^2$. Apply the innovation inequality at each interior time separately to obtain
$$
 (q+v_s)^2\le A\beta (1-r) v_s'.
$$
The mean value theorem applied to $-1/(q+v_s)$ gives
$$
 q(1+q)^2\le(q+r)(q+1)\le A\beta (1-r)^2\le A\beta(1-q^2)^2.
$$
Here $q^2\le r\le1$. Consequently, including $q=0$,
$$
 \boxed{\quad q\le A\beta(1-q)^2,\qquad
 2\sinh(aE/2)\ge 1/\sqrt{A\beta}\quad(q=e^{-aE}>0).\quad} \tag{7}
$$
This time the scalar Gaussian model attains equality at **every** $q$. In the Gaussian calculation one absorbs the extra squared norms from the heat kernel into the endpoint weights. All bridge identities there also follow by elementary Gaussian regression. The optimum applies to this class of transfers, without claiming equality for compact groups.

For an invariant sector it suffices to test the $h_s$ from the desired input states. The proof does not require the test space to contain every observable on a four-dimensional box. For a uniform bound on the centered transfer norm one still needs the indicated tests for every centered state in the sector, or a dense subset. In particular a finite list of fixed local polynomials would not suffice.

## 5. A static correction for one source

A different use of the lift requires no bound on a whole sector. For a centered $h$ suppose that for smooth two-slice readings one has
$$
 |\langle h,Jg\rangle|^2\le 2A_h\,\mathcal E(g).
$$
Apply (2) to an arbitrary input $f$. It follows that
$|\langle Th,f\rangle|^2\le\beta A_h\Delta(f)$. Pull back one step using
$$
 \langle h,f\rangle=\langle h,(I-T^2)f\rangle+\langle Th,Tf\rangle,\qquad
 \|(I-T^2)f\|^2+\Delta(Tf)=\Delta(f).
$$
Cauchy–Schwarz gives the [current bound](currents.md)
$$
 \boxed{\ |\langle h,f\rangle|^2\le(\|h\|^2+\beta A_h)\Delta(f).\ } \tag{8}
$$
The same argument works on a closed invariant sector with the corresponding lifts. Constants do not matter. This is `static_current` in Lean.

**A trial on the Wilson links.** Take a tangent field $b=(b_x,b_y)$ on the pair. If its negative weighted divergence $\delta_\mu b$ equals $h(X)$, then $2A_h=\|b\|_\mu^2$ works by parts. There is also a more precise estimate. For every $s$,
$$
 |\langle Th,f\rangle|^2\le\beta v_s'\,
 \mathbb E_\mu |(1-s)b_x+s b_y|^2 .
$$
Integrating the unsquared expression in absolute value and using Cauchy–Schwarz in $s$ allows
$$
 A_h=\tfrac13\big(\|b_x\|^2+\|b_y\|^2+\langle b_x,b_y\rangle\big)
 \le\tfrac12\|b\|^2.
$$
These are ordinary tangent norms in the common ambient frame. No inverse information matrix occurs.

A trial need not solve an exact equation. Suppose a centered variable $D$ represents the derivative functional, so $\mathbb E[Dg]=\mathbb E[b\cdot\nabla g]$ on two-slice readings. One can take $D$ to be the negative weighted divergence in the middle two slices of **four** successive Wilson slices, differentiating the three intervening bonds and the two spatial actions. By conditional independence the exterior factors have no derivatives there. This permits evaluating local trials without the vacuum wavefunction. For a proposed centered response $h$,
$$
 |\langle Th,f\rangle|
 \le \sqrt{\beta A_h}\sqrt{\Delta(f)}
     +|\mathbb E[(h(X)-D)g]|,
$$
where $g$ can be the integral average and $A_h$ the preceding trial cost. If $h=\mathbb E[D\mid X]$, subtract $Tf(X)$ from $g$ in the last term. The norm comparison in Section 2 then permits replacing $\beta A_h$ in (8) by $(\sqrt{\beta A_h}+\|D-h(X)\|)^2$. Extra exterior noise can be removed by projecting $D$ onto the pair. A conditional projection can depend on arbitrarily distant spatial links.

For a surviving centered source $f_a$, the target is to realize $\|f_a-h_a\|\le\varepsilon\|f_a\|$, $\varepsilon<1$, and bound $2a$ times the squared price in (8) by $C\|f_a\|^2$ uniformly. The [physical limit theorem](currents.md#from-three-local-readings-to-a-mass-bound) gives rate $(1-\varepsilon)^2/C$ given its norm and correlation comparisons on a dense domain. An abstract dual estimate gives a price. It does not automatically make the minimizing current spatially local.

## 6. Direct decay on a periodic time circle

This version uses the **given finite Wilson torus**, with no ground-state limit. The price is a static estimate on functions of two separated pairs of neighboring slices. Work first with a centered gauge-invariant observable $F$ supported in a time interval $I_0$. Grow this interval by one step at each end, through $I_m$. Require all boundary slices to be distinct and leave a nonempty complementary arc. Let $\mathcal F_j$ be the field outside $I_j$, including both spatial boundary slices, with all temporal links of the complementary arc. It excludes the bonds leading from the endpoints into $I_j$. Put
$$
 H_j=\mathbb E[F\mid\mathcal F_j],\qquad M_j=\|H_j\|^2,\qquad d_j=M_j-M_{j+1}\ge0 .
$$
All norms in this section are ordinary Gibbs norms. The nearest-slice factorization makes $H_j$ a function of the two boundary spatial configurations $X_j$ alone. It is invariant under the two independent groups of boundary gauges. Conditional expectations onto the decreasing exterior fields form a reverse martingale.

**One step.** For $j<m$ take $x=X_{j+1}$, the two outer slices, and $y=X_j$, the two inner ones transported independently into their adjacent outer frames. Their law is
$$
 c_j'\exp(\beta x\cdot y)\,\alpha_j(dx)\,\gamma_j(dy).
$$
Indeed, remove the two intervening temporal bonds. The interior and exterior integrals give the two endpoint weights, each invariant under independent endpoint gauge transformations. The temporal links on the removed bonds can be absorbed into the inner endpoints by Haar changes of variables. Within either weight the two boundaries can be arbitrarily correlated. Gauge invariance of $H_j$ makes it the same function of the transported endpoints. In particular its regression onto $x$ is $H_{j+1}$.

Section 1 and the energy estimate of Section 2 work with different left and right weights. Use $\alpha_j$ for $a_s$ and $\gamma_j$ for $b_s,d_s$, with input $H_j$. Reversibility was used for the mixed pairing only. Here monotonicity gives $v_s\ge v_0=M_{j+1}$ at **every** time. The resulting centered $g_j$ lives on the two newly added bonds, returned to the original coordinates by parallel transport, and obeys
$$
 \mathbb E[g_j\mid\mathcal F_{j+1}]=H_{j+1},\qquad
 \mathbb E[H_j g_j]\ge M_{j+1},\qquad 2\mathcal E_j(g_j)\le\beta d_j .
$$
The first identity uses the same interior factorization with the whole exterior held fixed. The energy counts the spatial endpoint derivatives on both bonds. For $i<j$, $g_j$ is $\mathcal F_j$-measurable, so conditioning $g_i$ onto $\mathcal F_j$ gives
$$
 \mathbb E[g_i g_j]=\mathbb E[H_j g_j]\ge M_{j+1}.
$$
The diagonal bound $\mathbb E[g_j^2]\ge M_{j+1}$ follows by conditioning onto $\mathcal F_{j+1}$.

**The static input.** For real coefficients $c_j$ require
$$
 \operatorname{Var}\sum_{j<m} c_j g_j
 \le 2A \sum_{j<m} c_j^2\,\mathcal E_j(g_j). \tag{9}
$$
A full spacetime gradient Poincaré inequality with constant $K$ on these sums suffices with $A=4K$, by the counting in Section 3 on each advancing side. Spatial slices occur at most twice and temporal bonds once. The $g_j$ need not be sums of separate left and right functions. They can couple the two moving boundaries.

Take $c_j\ge0$, $S_j=\sum_{i<j}c_i$, $B=\beta A>0$. The variance lower bound from the pairings, summation by parts, and (9) give
$$
 S_m^2 M_m+\sum_{j<m} S_j^2 d_j
 =\sum_{j<m}(S_{j+1}^2-S_j^2)M_{j+1}
 \le B\sum_{j<m} c_j^2 d_j .
$$
Set $r=1+B^{-1/2}$ and $S_j=(r^j-r^{-j})/2$. Then $c_j=(r-1)(r^j+r^{-j-1})/2$ and $B c_j^2\le 1+S_j^2$. Cancel the common sum to get
$$
 (1+S_m^2)M_m\le M_0,\qquad
 \boxed{\quad\|H_m\|\le \frac{2}{r^m+r^{-m}}\|H_0\|\le 2r^{-m}\|H_0\|.\quad} \tag{10}
$$
Only this one choice of weights is needed. With (9) available at just one fixed block width $k$ one may instead take $c_j=1$ over each such block. Conditioning the sum at the outer boundary gives $k^2 M_{j+k}\le B(M_j-M_{j+k})$. Repeat if the same bound holds at the new starting boundaries. No assumption on longer sums is needed for this weaker exponential rate.

**Physical implication.** For a centered exterior observable $G$ measurable in $\mathcal F_m$, $|\mathbb E[FG]|\le\|H_m\|\|G\|$. One may first regress $G$ on the two boundaries of its own disjoint interval, since $F$ lies outside that interval. Both initial intervals can include a fixed positive physical collar. If $a^2 B\le C$ uniformly and $am\to t$, then $\limsup r^{-m}\le e^{-t/\sqrt C}$. Assume the physical time circumference diverges and the separated connected moments converge to the corresponding matrix elements of a supplied OS system. If the two initial regression norms are bounded independently of cutoff and separation for each fixed source, this gives exponential decay at that common rate with a source-dependent prefactor. For reflected translates, a spectral measure with any positive weight below the rate would contradict the estimate at large $t$. A dense family of such centered vectors therefore gives a gap of at least $1/\sqrt C$.

Uniform ordinary contact norms suffice for this last hypothesis. A bound on regressed norms can be weaker. Convergence of separated two-point readings by itself does not bound either ordinary norm. There is no assertion here that an arbitrary sequence of renormalized composite fields has this property.

**One half-period collar.** With even time period, take $I_0$ of half the period and place $F$ a positive physical distance from either boundary. Write $D(x,y)$ for the marked kernel on that interval and $A(x,y)$ for its unmarked kernel, splitting spatial endpoint weights equally. The unmarked complementary kernel is $A(y,x)=A(x,y)$ by reversal. Thus $H_0=D/A$ and $M_0=Z^{-1}\int |D(x,y)|^2\,dx\,dy$, precisely a separated reflected moment. This removes a possible contact divergence at one end. Two disjoint half-period intervals leave no room for the growth in (10).

## Verification and next estimate

The [local resampling bound](local-sweep.md) uses the lift without assuming a global Poincaré inequality. Its remaining test is a uniform fractional change of physically normalized sources under local Wilson updates.

Run `./verify.sh gaussian-bridge` and `uv run python -B quantum/experiments/gaussian_bridge.py` from `math`. See the [statements](../../quantum/lean/gromov/quantum/gaussian_bridge/statement_audit.lean) for the exact inputs.

Lean checks the sampling, gradient contraction, stacking, current pullback, innovation algebra, reciprocal bound and weighted propagation from the indicated Hilbert or scalar hypotheses. The analytic bridge identity, Wilson conditional laws, derivative counts, physical identification and heat-bath estimates are paper arguments. The numerical checks use deterministic quadrature on a free unprojected $SU(2)$ link and an exactly soluble scalar Gaussian chain. They do not measure four-dimensional weak-coupling mixing.
