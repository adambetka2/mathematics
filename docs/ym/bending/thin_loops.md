# Can many paths carry one cheap change of the field?

16 December 2026 · [Falsification attempt](escape.md) · [Vacuum equation](gauss_cost.md) · [Discrete time](../../quantum/wilson_slabs.md) · [Small periodic boxes](weak_box.md)

**Paper estimates for review.** On an SU(2) cubic spatial lattice we test a pair of winding changes with canceling electric flux, a pair of colored disturbances coupled by a transporter, and the complete algebra of bare links on a coarser grid. We estimate the fraction of a normalized state that can occupy a low-energy interval. This is stronger than showing that its mean energy diverges. A small tail at very high energies could have accounted for a large mean.

The point of departure is the familiar [perimeter upper bound on Wilson loop expectations](https://doi.org/10.1016/0370-2693(82)90815-2). We use conditional independence and keep the whole conditional distribution, including its dependence on the two time boundaries. No assumption of confinement or nonzero vacuum gap enters.

## 1. Statement

Use $N^3$ periodic spatial sites, $N\ge5$, all links, product Haar measure, unit quaternion coordinates on SU(2), and unit Lie generators $-i\sigma_a/2$. In continuous time use
$$
 H/\kappa=-\Delta-bW,\qquad
 W=\sum_p\operatorname{Tr}(U_p)/2,\qquad b\ge0,\quad\kappa>0.
$$
Write $\Psi>0$ for the normalized vacuum and $d\rho=\Psi^2dU$. We also treat the Wilson transfer matrix with nonnegative spatial coefficient $\beta_s$ and positive temporal coefficient $\beta_t$ multiplying half traces. There $\Psi$ is the Perron vector and $e^{-t(H-E_0)}$ for one time step $t$ means the transfer divided by its Perron eigenvalue. We can compute with the unprojected temporal-gauge kernel since it preserves the physical subspace and has the same positive vacuum.

Consider $J$ ordered path products. On each choose at least $M$ links crossed once, used by no other product. No two chosen links, including within a product, may share an elementary spatial face. All remaining path factors are SU(2)-valued functions of the unchosen links. For a nonconstant gauge-invariant function $F$ of the products, set
$$
 \widehat F=(F-\mathbb E_\rho F)/\sqrt{\operatorname{Var}_\rho F},
 \qquad P_E=\mathbf1_{[0,E]}(H-E_0).
$$
Allow any square-integrable function, depending on the cutoff. Define $s=\kappa t$ and choose an auxiliary future duration $S>0$ in electric units for the continuous case. Put
$$
 A=
 \begin{cases}
 \sqrt{b/2}\,[\coth(\sqrt{2b}\,s)+\coth(\sqrt{2b}\,S)] & \text{continuous},\\
 (4\beta_s+2\beta_t)/4 & \text{one Wilson step}.
 \end{cases}
$$
At $b=0$ use $(s^{-1}+S^{-1})/2$. Define
$$
 c_n=n(n+2)/4,\qquad
 \epsilon_A(M)=\sum_{n\ge1}(n+1)^2(1+c_n/A)^{-M/2},\qquad
 \delta=(1+\epsilon_A(M))^J-1.
$$
When $\delta<1$ we have
$$
 \boxed{\quad\|P_E\widehat F\Psi\|\le e^{tE}\frac{\delta}{\sqrt{1-\delta}}.\quad} \tag{1}
$$
In particular this is uniform over all centered, normalized functions of those products. Sections 5 and 6 extend the estimate to bundles and arbitrary coherent sums of directed fundamental paths.

Here are geometries satisfying the hypothesis.

* On one link-simple Wilson loop of length $L$, a greedy choice gives $M\ge L/13$. A link shares its four faces with at most twelve other links.
* For **all $N^2$ straight windings in one direction**, color the transverse torus with at most five colors by the maximum degree bound. Divide the longitudinal coordinate into five disjoint intervals and use the color's interval on each line. This gives $M=\lfloor N/5\rfloor$. The test includes any nonlinear sign, pair, or function of the whole array.
* For **every edge of a coarse cubic grid**, take spacing $m\ge3$ dividing $N$, $J=3(N/m)^3$, and the $M=m-2$ interior links on each straight edge. Parallel distinct strands are separated by at least $m$ or collinear. Perpendicular edges can share a face only next to a coarse vertex. Every repeated word, commutator and nonlinear combination formed from these coarse products is allowed. At $m=N$ this includes the three based windings used in [the small-box calculation](weak_box.md).

For $D=\lceil\max(1,A)\rceil$ and $r=\lfloor M/D\rfloor\ge4$, Bernoulli's inequality gives
$$
 \epsilon_A(M)\le \sum_{n\ge1}(n+1)^2(1+c_n)^{-2}
 (1+c_1)^{-(r-4)/2}\le 16(\pi^2/6-1)(7/4)^{-(r-4)/2}.
$$
Thus $\delta\to0$ when $M/[(1+A)\log(J+1)]\to\infty$. Throughout this note $x\gg y$ means $x/y\to\infty$.

For example, consider the conditional scaling $a\downarrow0$, $b=O(\log^2(1/a))$, $\kappa^{-1}=O(a\log(1/a))$, with $t=a$ and $S=1$, or Wilson coefficients $O(\log(1/a))$ with time step $a$. Lengths are measured relative to a fixed physical unit. Then $A=O(\log(1/a))$. With polynomially many products, $M\gg\log^2(1/a)$ suffices. All bounded-energy overlap vanishes, even if $ma\to0$ on a refining coarse grid. This implication assumes the displayed scalings and proves no coupling flow.

## 2. Condition on the two ends of a slab

In continuous time take the stationary ground-state process on $[-s,S]$ in electric units. Fix both endpoints and the full histories of the unchosen links. The two exterior factors $\Psi(U_-)\Psi(U_+)$ in the ground-state path integral are then fixed. Feynman–Kac leaves independent selected Brownian bridges with weights from $bW$, since no face contains two selected links. Each selected midpoint has density $p\propto q_-q_+$ relative to Haar. The two positive kernels propagate from the endpoints, reversing time on the future half. Each solves
$$
 \partial_r q=\Delta q+b\,w(r,U)q,\qquad w(r,U)=v(r)\cdot U,\quad |v(r)|\le4 .
$$
Each of the four face terms is linear in the quaternion entries, also for an inverse orientation.

For any invariant unit Killing field $D$ write $u=D^2\log q$. Isometric flows commute with the Laplacian and preserve inner products of gradients. Differentiating twice gives
$$
 (\partial_r-\Delta-2\nabla\log q\cdot\nabla)u
 = bD^2 w+2|\nabla D\log q|^2\ge-b+2u^2 .
$$
Here $D^2w=-w/4$, and the $D$ component of $\nabla D\log q$ is $u$. Comparison with $-\sqrt{b/2}\coth(\sqrt{2b}\,r)$ gives a lower bound for $u$. For point initial data first use smooth strictly positive approximate identities. The comparison function diverges to $-\infty$ at zero, and parabolic smoothing gives convergence with the required spatial derivatives at positive times. Continuous exterior paths can also be approximated uniformly by smooth ones. Adding the two estimates yields
$$
 D^2\log p\ge-A. \tag{2}
$$

In discrete time use the two-step density proportional to $K(U_-,U)K(U,U_+)$ from [Wilson slabs](../../quantum/wilson_slabs.md). Condition also on unchosen links at the middle. Each chosen link independently has density proportional to $\exp(v\cdot U)$ with $|v|\le4\beta_s+2\beta_t$. Thus (2) holds with the stated discrete $A$.

## 3. Random rotations along a path

Let $D_a$ be the invariant orthonormal frame acting by left multiplication, and $L_a=D_a\log p$. The covariance matrix of the three scores obeys $\mathbb E_p LL^T\preceq A I$ by (2) and integration by parts in every direction. For the unitary spin-$n/2$ representation $\pi_n$, let $Y=\pi_n(U)v$ for a unit vector $v$ and $y=\mathbb E_p Y$. Then
$$
 d\pi_n(T_a)y=-\mathbb E_p[(Y-y)L_a],\qquad
 c_n|y|^2\le A\,\mathbb E_p|Y-y|^2=A(1-|y|^2).
$$
The inequality uses the norm of the score map $\alpha\mapsto\sum\alpha_a L_a$ on each component of $Y-y$. Hence
$$
 \|\mathbb E_p\pi_n(U)\|_{\rm op}\le(1+c_n/A)^{-1/2}. \tag{3}
$$
Inversion takes the adjoint, leaving this norm unchanged. Independence multiplies the bounds on each path, since interleaved fixed matrices are unitary. By Fourier inversion on SU(2) the density of each product differs from Haar by at most $\epsilon_A(M)$ in sup norm. Each frequency contributes at most the dimension squared times its operator norm. The series converges for $M>3$. Conditional independence of the $J$ products then bounds their joint density between $1-\delta$ and $1+\delta$ relative to product Haar.

## 4. Why a rare event or a tiny denominator does not evade (1)

Subtract the product Haar mean to obtain $F_0$. Given all the conditioning data $\mathcal C$ of §2,
$$
 |\mathbb E[F_0\mid\mathcal C]|\le\delta\|F_0\|_{\rm Haar},
 \qquad
 \operatorname{Var}_\rho F\ge(1-\delta)\|F_0\|_{\rm Haar}^2 .
$$
For the second inequality minimize over constants after comparing densities. The conditional expectation given just the past endpoint is an orthogonal contraction of this conditional expectation. Its centered norm is at most $\delta\|F_0\|_{\rm Haar}$. By the ground-state transform this is precisely a bound on $\|e^{-t(H-E_0)}(F-\mathbb E_\rho F)\Psi\|$. On $P_E$ the semigroup is bounded below by $e^{-tE}$. This proves (1).

In the notation of [the binary test](escape.md), every such event $B$ of probability $0<p\le1/2$ therefore satisfies
$$
 \Pr[X_{2t}\notin B\mid X_0\in B]
 \ \ge\ (1-p)\left(1-\frac{\delta^2}{1-\delta}\right).
$$
A later time only improves this. The lower bound remains useful for $p$ arbitrarily small.

If $F$ also depends on the fixed exterior, require that its Haar integral over the products vanish **at each exterior**, or be the same constant. Then the same variance comparison works after integrating the varying conditional Haar norms. For instance $X\cdot\operatorname{Ad}(U_{\rm path})Y$ has zero Haar mean in its transporter, with $X,Y$ any endpoint color vectors computed without touching the chosen links. This treats a color singlet formed from two separated perturbations. An arbitrary exterior-only term could carry a separate low-energy signal.

### A sharper energy scale in continuous time

Suppose the nonconstant Haar components of $F$ have $\sum_i c_{n_i}\ge\lambda_*>0$ for the product variables. For $2\le q<M$ an integer, the numerator $\delta$ in (1) can be replaced by
$$
 (1+\epsilon_A(2q))^{J/2}
 (1+\lambda_*/A)^{-(M-q)/2}. \tag{4}
$$
Indeed use Cauchy–Schwarz against the conditional density projected onto those components. In its squared Fourier norm reserve $q$ factors to sum the dimensions on each product, using (3). The remaining $M-q$ factors use $\prod_i(1+c_{n_i}/A)\ge1+\lambda_*/A$. On the bare coarse grid with $N/m\ge5$, $\lambda_*=3$ works for gauge-invariant functions. A nonconstant spin network has no degree-one occupied vertex by gauge invariance, hence contains a cycle with at least four occupied edges, each costing at least $3/4$.

If $M\gg(1+\sqrt b)\log(J+1)$, choose $S=1$, $s(1+\sqrt b)\to0$ and $Ms\gg\log(J+1)$. Choose $q=o(M)$ with $qs\gg\log(J+1)$. Then $A\sim1/(2s)$, $\delta\to0$ and (4) is at most $\exp[-(\lambda_*+o(1))Ms]$ for fixed $\lambda_*$. Consequently the normalized projection below $(1-\eta)\kappa M\lambda_*$ vanishes for every fixed $0<\eta<1$. This concerns the location of spectral weight for these sources. The true ground-state gap may be much smaller.

## 5. Let the line choose from a bundle of paths

Use $M$ parallel cross sections of an axial tube. In a layer choose up to $w$ longitudinal links crossing the cut. Allow interactions between selected links in the same layer. Require that **distinct selected layers share no face**, also across tubes. This holds for the successive parallel cuts of one tube. In a network one can leave buffers at junctions. Condition on unselected histories and both time boundaries as before.

There is still independence between layers. Within a layer use an invariant unit vector field $D$ with link velocities $a_e$ and $\sum |a_e|^2=1$. The second derivative of a half trace along its product geodesic is bounded by $(\sum_{e\in p}|a_e|)^2/4\le\sum_{e\in p}|a_e|^2$ by differentiating each matrix factor. Thus $|D^2W|\le4$, since each link belongs to four spatial faces. The proof of (2) gives the layer bound
$$
 A'=\sqrt{2b}\,[\coth(\sqrt{8b}\,s)+\coth(\sqrt{8b}\,S)]
$$
in continuous time, with the same zero-coupling limit. In one Wilson step take $A'=4\beta_s+\beta_t/2$.

Write the selected midpoint links in aligned frames $V_a=L_a U_a R_a$, using exterior transporters. Condition also on all relative rotations $V_1^{-1}V_a$ in that layer. The remaining variable $G=V_1$ has Haar reference measure by invariance. A unit-speed left rotation of $G$ rotates each $V_a$ with the same unit speed, a product geodesic of squared speed at most $w$. Thus its conditional density satisfies (2) with
$$
 B=wA'.
$$
Conditional independence across layers persists. Use each layer output just once, in one product. It may depend on that layer's crossings and conditioned exterior data. Any such rule that transforms by a common left rotation has the form $G$ times a fixed conditional element. This includes a projected weighted sum of aligned links when defined almost everywhere. Consequently (1) holds with $A$ replaced by $B$ for products of such outputs. In particular a width growing with refinement is allowed if $M\gg w(1+A')\log(J+1)$. Additional dependence of the final reading on exterior variables still requires the fiberwise centering in §4.

## 6. Let every term choose a different route

Consider a sum of traces in the fundamental representation. In each term require at least one of the $J$ tubes where the path uses **one crossing per layer**, with no other dependence on those selected links. Allow different tubes and choices of crossing in each term. Exterior connectors and coefficients may depend on all unselected links. No bound on the number of terms is imposed. After the conditioning of §5, in each of the required layers the dependence on $G$ is linear in its four real quaternion coordinates, since the fundamental matrix and its inverse are linear there.

For any density satisfying (2) with constant $B$, let $P$ be the orthogonal projection in its actual $L^2(p)$ onto those four coordinate functions. We claim
$$
 \|P1\|_p^2\le 1-\frac{c^2}{(1+B)^2},\qquad
 c=\frac{1}{\pi^2(1+\sqrt2 e+2\sqrt2 e^{1/4})}.
$$
For $f(G)=1-v\cdot G$ take a fixed unit generator $D$, $u=(1+B)^{-1/2}$ and $\xi(G)$ the sign of $D\log p(G)$, choosing $+1$ at zero. Set $G_k=\exp(k\xi uD)G$. The Hessian bound gives $p(G_k)\ge e^{-k^2/2}p(G)$ along the chosen direction. Splitting into the two signs and using Haar invariance gives $\|f(G_k)\|_p\le\sqrt2 e^{k^2/4}\|f\|_p$. On that great circle,
$$
 f(G)+f(G_2)-2\cos(u/2)f(G_1)=2(1-\cos(u/2))\ge u^2/\pi^2 .
$$
Taking norms and minimizing over $v$ gives the claim.

The conditional Hilbert space factors over layers. For each tube take the product of its $M$ coordinate projections, acting by identity elsewhere. These tube projections commute. Every allowed term, hence the whole sum, belongs to the sum of their ranges. The projection of 1 onto that sum has squared norm at most the sum of the individual squared projection norms, at most
$$
 \theta^2=J\exp[-c^2 M/(1+B)^2] .
$$
This bounds $|\mathbb E[F\mid\mathcal C]|$ by $\theta\|F\|_{L^2(\cdot\mid\mathcal C)}$ for the enlarged conditioning data. After integrating and centering, (1) becomes
$$
 \|P_E\widehat F\Psi\|\le e^{tE}\theta/\sqrt{1-\theta^2}\quad(\theta<1).
$$
For continuous $s=S=(1+\sqrt b)^{-1}$ the suppression holds if $M\gg w^2(1+b)\log(J+1)$ and $tE$ stays bounded. The constants are conservative. The rate covers interference among exponentially many directed paths of bounded transverse width at the logarithmic tuning of §1. It need not cover a path that crosses and recrosses every layer, since a pair of fundamental factors can contain a constant.

## 7. What can still escape?

All these estimates concern the normalized disturbance **at its raw time slice**. Multiplying it by a large scalar cannot fix its spectral fraction. Preparing it by positive Euclidean evolution and *then* normalizing is different. If the bound on its original projection below $2E$ is $\alpha$ and a contraction $C(H)$ prepares, after normalization, a state of mean excitation energy at most $E>0$, then
$$
 \|C(H)\widehat F\Psi\|\le\sqrt2\,\alpha.
$$
Indeed at least half the new squared norm must lie below $2E$. The small denominator is a genuine possibility. A thick smooth field, a general superposition of recrossings, or a suitably renormalized spacetime insertion may evade the argument. In the [opposite small-box regime](growing_box.md) $M/(1+\sqrt b)$ is small and (1) gives no information. None of these bounds assert that the spectrum itself is empty below $E$.
