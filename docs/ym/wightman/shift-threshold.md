# Zero energy on the lattice with curvature decaying at infinity

[Adaptive variations](shift-adaptive.md) · [The one-form operator](shift-hodge.md)

This note proves the deterministic part of the estimate for variations depending on the entire Wilson field. The key issue is that an unconstrained discrete harmonic function can vanish on most sites, even off one hyperplane. We need a statement with a growth hypothesis, for an actual connection at infinity.

## 1. Statement

On $\mathbb Z^4$ let $T_a f(x)=U_a(x) f(x+a)$ for the eight signed coordinate steps $a$, with unitary matrices of fixed finite size and $T_{-a}=T_a^*$. Put
$$
 P=8I-\sum_a T_a.
$$
Assume the elementary square holonomies differ from identity by $O(\langle x\rangle^{-2})$ in operator norm. Suppose
$$
       Pu(x)=\sum_{|b|\le m} V_b(x)u(x+b),\qquad
       \|V_b(x)\|\le C\langle x\rangle^{-2}.
       \tag{1}
$$
The finite matrices $V_b$ need not be Hermitian. Their only role is at infinity.

**Theorem.** Assume (3) below for every nonzero solution under consideration. A solution with $|u(x)|\le C'e^{-\eta|x|}$ for some $\eta>0$ is zero. Consequently a polynomially bounded solution with
$$
   \#\{x\in y+[-R,R]^4:u(x)\ne0\}\le C_0(1+R)^3
   \quad(y\in\mathbb Z^4,\ R\ge1)
   \tag{2}
$$
is zero. The extra assumption controls continuation from a half-space and holds for the Hodge operator used here.

More precisely, assume that any nonzero solution satisfies
$$
       \sum_x e^{2s x_1}|u(x)|^2=\infty
       \quad\text{for some }s>0.                       \tag{3}
$$
For the incoming coordinates of [the one-form operator](shift-hodge.md#5-exponential-propagation-bound), $V$ is on site. For (1) with on-site $V$, equations on slice $t$ recover slice $t-1$ from slices $t,t+1$ by a bounded operator on transverse $\ell^2$, uniformly in $t$. This follows by isolating the single unitary backward term. For an exponentially decaying nonzero solution, the norm of two consecutive slices to the right of any fixed nonzero pair is thus bounded below by $c C^{-t}$. This proves (3). For arbitrary longer stencils, (3) is a real requirement since a finite perturbation could disconnect a site.

The proof below works at lattice spacing one. It uses a positive commutator as in [discrete Carleman estimates](https://arxiv.org/abs/2003.00491). We give the symbol and localization estimates in full because the exponential rate here can be large in lattice units and the transport need not admit a global small gauge.

## 2. A permissible exponential direction

Suppose $u$ is nonzero and decays exponentially. Let $\mathcal C$ be the interior of
$$
       \{\xi\in\mathbb R^4 : \|e^{\xi\cdot x}u\|_2<\infty\}.
$$
By Hölder this is convex. It contains a ball about zero. By (3) its positive first-axis intercept $b$ is finite and positive.

There exists a boundary point $\xi_*$ arbitrarily near $b e_1$ with
$$
       \sum_{j=1}^4 \epsilon_j\cosh(\xi_{*,j})\ne4
       \qquad(\epsilon_j=\pm1).
       \tag{4}
$$
Indeed, the upper boundary in the first coordinate is the graph of a finite concave function of the other three coordinates near zero. The finiteness follows also from a supporting hyperplane at $b e_1$ with strictly positive first normal component, since zero is interior. The graph is continuous there. Any exceptional surface through $b e_1$ has $\epsilon_1=1$ and at least one negative $\epsilon_j$ for $j>1$. Its graph
$$
   \xi_1=\operatorname{arcosh}\big(4-\sum_{j>1}\epsilon_j\cosh(\xi_j)\big)
$$
is strictly convex in that coordinate on a small neighborhood. It cannot coincide with the concave graph on an open set. The finite union of these closed coincidence sets has empty interior. The other surfaces are separated after shrinking the neighborhood.

Fix a compact neighborhood $K$ of this $\xi_*$ avoiding all the exceptional surfaces and zero. We will take the gradients of weights inside $K$.

## 3. The estimate for a curved weight

Use the weight
$$
 w(x)=\zeta\cdot x+\varphi(r),\qquad r=|x|,\quad \omega=x/r,
$$
where for $r$ large
$$
  \nabla w\in K,\quad d/2\le\varphi'\le 2d,\qquad
  |r\varphi''|\le \epsilon d,\qquad |r^2\varphi'''|\le C d.
  \tag{5}
$$
Here $d>0$ is fixed, $\epsilon$ sufficiently small depending on $K$. The constants may depend on $d$. We prove, uniformly over these profiles, for functions $v$ supported outside a fixed sufficiently large ball,
$$
 c\sum_x r^{-1}|v(x)|^2 \le \|e^w P e^{-w}v\|_2^2 .
 \tag{6}
$$
Start with finite support. The conjugated formula with bounded increments extends the result to $\ell^2$ by density.

Write $q_a(x)=w(x+a)-w(x)$. The symmetric and skew-adjoint parts are
$$
 S=8I-\sum_a\cosh(q_a)T_a,\qquad J=\sum_a\sinh(q_a)T_a .
$$
The squared norm on the right of (6) is $\|Sv\|^2+\|Jv\|^2+\langle v,[S,J]v\rangle$. Put $\xi=\nabla w(x)$ and $H=\nabla^2 w(x)$. Exchanging the transports in the second product of the commutator costs $O(r^{-2})$ per entry by the holonomy hypothesis. The coefficient of $T_aT_b$ remaining in the commutator is
$$
\begin{aligned}
 &-\cosh(q_a(x))\sinh(q_b(x+a))
       +\sinh(q_b(x))\cosh(q_a(x+b))\\
 &\hspace{12mm}= -\cosh((a-b)\cdot\xi)\ a^T H b+O(r^{-2}).
\end{aligned}
$$
This uses the mixed increment $a^T H b+O(r^{-2})$ and $q_a(x)=a\cdot\xi+O(r^{-1})$. All errors here and below are finite stencils. Errors of size $O(r^{-2})$ have form bound $C\sum r^{-2}|v|^2$ by the arithmetic-geometric mean inequality.

Freeze the coefficients at $x$ and replace transports by shifts. Let $k\in[-\pi,\pi]^4$ be the frequency. The combined symbol of $S+J$ at leading order, and the leading symbol of the commutator, are
$$
\begin{aligned}
 p(\xi,k)&=8-2\sum_j\cosh\xi_j \cos k_j+2\mathrm i\sum_j\sinh\xi_j\sin k_j,\\
 c(\xi,k,H)&=u^T H u+v_0^T H v_0,\\
 u_j&=2\cosh\xi_j\sin k_j,\qquad v_{0,j}=2\sinh\xi_j\cos k_j .
\end{aligned}
$$
For the latter formula sum the products of the signed steps using $\cosh(A-B)=\cosh A\cosh B-\sinh A\sinh B$.

On $p=0$, the real vectors $u,v_0$ are linearly independent. If $v_0=0$ the real sum cannot reach four since at least one $\xi_j$ is nonzero. If $u=\lambda v_0$ with $\lambda\ne0$, the imaginary equation gives $\sum_j(\cosh\xi_j-1/\cosh\xi_j)\cos k_j=0$. Hence $\sum_j\cos k_j/\cosh\xi_j=4$, again impossible. If $u=0$ we have excluded the frequency by (4).

Consequently $|\Pi_{\omega^\perp}u|^2+|\Pi_{\omega^\perp}v_0|^2$ has a uniform positive lower bound on $p=0$ for $\xi\in K$ and all unit $\omega$. Use
$$
 rH=\varphi'(I-\omega\omega^T)+r\varphi''\omega\omega^T .
$$
Taking $\epsilon$ small and then $C_1$ large, compactness gives
$$
        r\,c(\xi,k,H)+C_1|p(\xi,k)|^2\ge c_1>0
        \tag{7}
$$
for all frequencies. If the characteristic set is empty the second term alone dominates after increasing its coefficient.

Here are details on passing from (7) to the variable-coefficient estimate. Consider the form
$$
  \langle v,[S,J]v\rangle+C_1\sum r^{-1}(|Sv|^2+|Jv|^2).
$$
It has range two, with coefficients $O(r^{-1})$. Localize by all translates of the indicator of an $M^4$ box divided by $M^2$. The sum of squares is one. On two sites of distance at most two, the sum of products is $1+O(1/M)$ by counting overlaps. The total form error is at most $(C_2/M)\sum r^{-1}|v|^2$. On each box enlarged by two sites, path products along an ordered coordinate tree change frames to make every transport $I+O_M(r^{-2})$. Comparing two such paths requires only a bounded number depending on $M$ of square moves and cancellations. For the commutator do this **after** the cancellation yielding the displayed Hessian formula. All leading coefficients can be frozen at the box center, with error $O_M(r^{-2})$, by (5) and the extra $r^{-1}$ in the second term. Plancherel and (7) now give the local lower bound $c_1/r$ times the squared norm up to these errors. Take $M$ sufficiently large, then the support radius sufficiently large. This proves (6), since $C_1/r\le1$ on the support of the two first differences. A right side in (1) is absorbed in (6) by increasing the radius once more, since its conjugated coefficients are $O(r^{-2})$.

## 4. Crossing the boundary

Take $\zeta$ on the open segment from zero to $\xi_*$ and close enough to $\xi_*$ that, for $d=\operatorname{dist}(\zeta,\mathcal C^c)$, the closed ball of radius $2d$ about $\zeta$ lies in $K$. Choose $\varphi_R(r)=2dr$ up to $R$, with derivative decreasing from $2d$ to $d/2$ over a sufficiently long fixed interval of $\log(r/R)$, then constant derivative $d/2$. A smooth profile gives (5) with bounds independent of $R$.

For each fixed $R$, $e^{w_R}u\in\ell^2$ because $\zeta+(d/2)\overline B$ is strictly inside $\mathcal C$. For example, choose finitely many unit vectors whose scalar products with every unit direction have maximum above $2/3$, and use the tilts with radius $3d/4$. Apply (6), including the absorbed potential, to $e^{w_R}\chi u$, where $\chi$ vanishes on the fixed large ball and equals one outside the next shell. By (1) the right side is bounded by the fixed commutator on that shell independently of $R$. Fatou yields
$$
   \sum_{|x|\ \text{large}} |x|^{-1}
   e^{2\zeta\cdot x+4d|x|}|u(x)|^2<\infty .
$$
This puts the entire ball of radius $3d/2$ about $\zeta$ inside $\mathcal C$, a contradiction.

## 5. From sparsity to exponential decay

If a nonzero polynomially bounded solution does not decay at any positive exponential rate, choose $\epsilon_n\downarrow0$ and $z_n$ escaping to infinity with $|u(z_n)|\ge e^{-\epsilon_n|z_n|/2}$ and $\epsilon_n|z_n|\to\infty$. Let $x_n$ maximize
$$
       |u(x)|e^{-\epsilon_n |x-z_n|}.
$$
Such a maximum exists by polynomial growth. The points $x_n$ escape to infinity by comparison with $z_n$. The translated solutions normalized by $|u(x_n)|$ are bounded by $e^{\epsilon_n |y|}$ at offset $y$. Pass to a diagonal subsequence on finite sets for the solutions and the transports. The limiting connection is flat by the curvature bound and can be trivialized by path products. Equation (1) becomes the ordinary harmonic equation. Its solution is bounded, nonzero at zero, and still satisfies (2) since every nonzero value in a finite box persists along the sequence.

A bounded harmonic function on $\mathbb Z^4$ is constant. For a direct proof use the lazy walk kernel $(I+\sum_a T_a/8)/2$ with trivial transport. The total variation distance of its $n$-step law and a translate by one basis vector tends to zero. Indeed at each step choose an axis uniformly and take probabilities $(1/4,1/2,1/4)$ in that axis. Conditional on the counts in the axes the coordinate law after $k$ choices is a centered binomial of size $2k$, whose distance from its translate is its maximum atom $O((k+1)^{-1/2})$. Each count tends to infinity in probability. Applying the averaging identity at adjacent sites proves constancy component by component. A nonzero constant cannot satisfy (2). The solution would therefore have to decay exponentially, ruled out in section 4.

