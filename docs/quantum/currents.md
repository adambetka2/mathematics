# Can a vacuum deformation be both free and rigid?

[Time blocks](blocks.md) · [Lean proof](../../quantum/lean/Gromov/Quantum/Currents.lean) · [Wilson applications](plaquettes.md) · [Controls](../../quantum/experiments/currents.py)

A change of variables on a spatial slice has two quite different effects. It can leave **every observation on the next slice** unchanged, yet prescribe a response against a present excitation. The first property gives room to move. The second costs a measurable amount. Both hold for the same infinitesimal deformation.

The principal open question here is whether the following budget holds for a dense set of **surviving** four-dimensional Yang–Mills states at weak coupling. The theorem below gives a rate for a supplied continuum system. It does not construct that system. The Wilson differential calculations are on paper. The Hilbert space implications, the finite-time estimate and the physical limit are proved in Lean.

## From three local readings to a mass bound

Work first at a cutoff. Let $X_j$ be a stationary reversible Markov chain with transfer $T$, ground law $\nu$ and physical step $a$. We use real $L^2$. The same proof works in a closed invariant sector. Write $L g=g(X_0)$ and $R g=g(X_1)$. Choose a centered source $f$. An edge current is a variable $Y$ satisfying

$$
\langle Y,Lg\rangle=\langle h,g\rangle,\qquad
\langle Y,Rg\rangle=0
$$

for every slice test $g$. Here $h$ is the achieved response. We want
$$
\|f-h\|\le\varepsilon\|f\|,\qquad 2a\|Y\|^2\le C\|f\|^2. \tag{1}
$$

The choice of $Y$ can be nonlinear in $f$. All changes orthogonal to the two observed slices preserve the prescription. The minimum-norm solution when feasible is unique, by projection onto the closed span of those slices. It need not be local. For the Wilson test below we constrain the trial fields themselves to be local.

**An observable test.** Suppose $Y=Lh+v$ where $v$ depends on $(X_0,X_1)$ and has conditional mean zero given $X_0$. Let $u$ be its time reflection. The past and future are independent given $X_0$. Consequently $u,v$ are orthogonal with equal norms, both orthogonal to $L$. Set

$$
Z=Lh+u+v,\quad W=u-v,\quad A=\mathbb E Z^2,\quad B=\mathbb E W^2,\quad D=\mathbb E[Zf(X_0)] .
$$

Then $\|h\|^2=A-B$ and $2\|Y\|^2=2A-B$. In particular (1) is exactly

$$
\boxed{2D\ \ge\ A-B+(1-\varepsilon^2)\|f\|^2,\qquad
       a(2A-B)\ \le\ C\|f\|^2.} \tag{2}
$$

Only the difference of two neighboring fluctuations is measured. Their common conditional mean drops out. [`Edge.three_slice`](../../quantum/lean/Gromov/Quantum/Currents.lean) proves sufficiency under just the inner-product identities. Positivity gives $0\le B\le A$. Large cancellation in $A-B$ is expected when a low-energy mode survives. Independently bounding the summands by their absolute sizes can lose the entire signal.

**Propagation.** Subtract $R(Tg)$ from $Lg$. Squared norm drops to $\|g\|^2-\|Tg\|^2$ while the pairing is unchanged. Hence
$$
|\langle h,g\rangle|^2\le \|Y\|^2(\|g\|^2-\|Tg\|^2).
$$
For $g=T^nf$, the successive norm losses decrease because the second difference at $j$ is $\|T^j f-T^{j+2}f\|^2$. Thus
$$
 n(\|g\|^2-\|Tg\|^2)\le\|f\|^2-\|g\|^2
 \le 2(\|f\|^2-\langle f,g\rangle).
$$
Writing $r_n=\langle f,T^nf\rangle/\|f\|^2$ for a nonzero source gives
$$
 an\,(r_n-\varepsilon)_+^2\le C(1-r_n). \tag{3}
$$
This argument never differentiates a limiting correlation at time zero.

**Physical limit.** Let $S$ be a continuous OS system. For every time $\tau>0$ and centered generating label $x$, take cutoff representatives $f_i$ with $a_i n_i\to\tau$, norm tending to $\|x\|$ and correlation at $n_i$ tending to $\langle x,T_\tau x\rangle$. Suppose (1) holds along some subsequence with $C_i\to C>0$ and $\varepsilon_i\to\varepsilon<1$ common to the labels and times. The good subsequences themselves can vary. Then [`continuous_of_currents`](../../quantum/lean/Gromov/Quantum/Currents.lean) gives

$$
\boxed{\langle x,T_t x\rangle\le e^{-m t}\|x\|^2,\qquad
 m=(1-\varepsilon)^2/C,\qquad t\ge0,\quad x\perp\Omega.} \tag{4}
$$

Indeed for $0<m'<m$ choose one small $\tau>0$ with $q=e^{-m'\tau}>\varepsilon$ and $C(1-q)<\tau(q-\varepsilon)^2$. Inequality (3) implies $r_\tau\le q$ on a dense set and then everywhere. The [one-block theorem](../../quantum/lean/Gromov/Quantum/Transfer.lean) supplies the same rate at all times. Take $m'\uparrow m$. Lean also proves the version at a single time with the displayed strict inequalities. No uniform inverse on the full cutoff space is needed.

**Sharp control.** Take a stationary scalar Gaussian chain of variance one and correlation $\rho=e^{-ma}$ per step. With $f=X_0$, take
$Y=(1-\varepsilon)(X_0-\rho X_1)/(1-\rho^2)$.
Here $h=(1-\varepsilon)f$, $A=(1-\varepsilon)^2(1+\rho^2)/(1-\rho^2)$ and $B=2(1-\varepsilon)^2\rho^2/(1-\rho^2)$. The limiting price is $(1-\varepsilon)^2/m$. For the full centered Gaussian space, the normalized Hermite modes $f_j$ have ratios $\rho^j$ by conditioning their exponential generating function. Use the same formula with $f_j$ and $\rho^j$ and extend linearly. The currents for distinct modes are orthogonal. The first mode therefore fixes the exact constant for all sources.

## The Wilson test without a vacuum wavefunction

Take a finite spatial torus with sides at least three. Use unit quaternions on spatial edges, product Haar probability and half trace. In temporal gauge write
$$
K(x,y)=\exp\left[-(V(x)+V(y))/2+\beta_t\sum_e x_e\cdot y_e\right],
\quad V(x)=\sum_{p\ \mathrm{spatial}}\beta_p(1-\operatorname{Re}x_p).
$$
Here $x_p$ is the oriented product around $p$. As in [the bridge calculation](wilson_slabs.md), the normalized ground-state chain has stationary density $\psi^2$ for the positive normalized top eigenfunction $\psi$ of $K$. The transition is $K(x,y)\psi(y)/(\lambda_0\psi(x))$. Gauge-invariant observables have the physical transfer correlations. We take infinite time at fixed spatial size and coupling here. Periodic traces require the gauge projection and a separate limit argument.

Let $b(x)$ be a smooth tangent vector field, with finite prescribed spatial support and dependencies. For invariant readings one can average over the time-independent gauge group. Write $x=X_0$, $y=X_1$, $z=X_{-1}$. On three consecutive slices compute the following **local variables** in the temporal frame at zero.

$$
\begin{aligned}
 Z&=-\operatorname{div} b(x)+dV_x(b)-\beta_t\sum_e b_e(x)\cdot(y_e+z_e),\\
 W&=\beta_t\sum_e b_e(x)\cdot(y_e-z_e).
\end{aligned} \tag{5}
$$

On an ungauged open slab parallel transport the neighboring spatial links to this frame using their temporal links. The temporal projections onto the tangent planes disappear against $b_e$. A one-plaquette collar of the moved links suffices in addition to the dependencies of $b$. With $f$ local, all terms of (2) are finite-slab expectations.

To verify (5), the joint density of the triple is proportional to $\psi(z)K(z,x)K(x,y)\psi(y)$. The negative weighted divergence in $x$ is exactly $Z$. Haar integration by parts gives
$$
\mathbb E[Zg(x)]=\mathbb E_\nu\, dg_x(b),\qquad \mathbb E[Zg(y)]=0 .
$$
Set $h=\mathbb E[Z\mid x]$, $v=-\beta_t\sum b_e(x)\cdot(y_e-\mathbb E[y_e\mid x])$ and take $u$ to be its reflection. This gives the decomposition above. In particular $Y=\mathbb E[Z\mid x,y]=h(x)+v$ annihilates the next slice. Neither $Y$ nor $h$ has to be evaluated for (2). The three-slice divergence $Z$ itself pairs to zero with any future-only insertion. Treating $Z$ as a surviving physical state would be an error.

**A prior cost bound.** Write $S_x=V(x)-\beta_t\sum_e x_e\cdot(y_e+z_e)$. Another integration by parts yields
$$
 A=\mathbb E\big[\operatorname{tr}((\nabla b)^2)+2|b|^2+
             \operatorname{Hess}_x S_x(b,b)\big]. \tag{6}
$$
Indeed, expand $\mathbb E\,b^i\nabla_i(-\nabla_j b^j+b^j\nabla_j S_x)$ at fixed neighbors. Commute the two covariant derivatives in the divergence, giving the Ricci contraction. Integrating the $j$ derivative off $\nabla_i b^j$ cancels the first derivative of $S_x$. Each unit three-sphere has Ricci tensor $2g$. The trace term is bounded above by the squared Hilbert–Schmidt norm even when $b$ is not a gradient.

For a spatial face the second derivative along a product geodesic is bounded by $(\sum_{e\in p}|b_e|)^2$, by the quaternion product rule and unit norms. Each spatial edge belongs to four spatial faces. The temporal contribution is bounded by $2\beta_t |b|^2$. Consequently for spatial coefficients at most $\beta_s$,
$$
  A\le \mathbb E_\nu\!\left[\|\nabla b\|_{\rm HS}^2+
       (2+16\beta_s+2\beta_t)|b|^2\right]. \tag{7}
$$
One may retain the signed spatial Hessian in (6). The estimate is independent of the number of links. It controls the cost of a **given** deformation. The remaining problem is to match the responses on the physical states with those costs.

## The cheapest infinitesimal deformation of a given slice response

There is a useful exact reduction for the finite spatial torus. It identifies which invisible changes of the field can lower its one-edge cost. Keep the **unprojected** temporal-gauge kernel at $\beta_t>0$ and use gauge-invariant states. Write $P(x,dy)$ for its ground-state transition and set, on the tangent space at $x$,
$$
 I_x(b,b)=\beta_t^2\operatorname{Var}_{P(x,\cdot)}
             \left(\sum_e b_e\cdot y_e\right).
$$
This is the Fisher information of the transition in the input variable. Indeed the derivative of the logarithm of its density is $\beta_t\sum b_e\cdot(y_e-\mathbb E[y_e\mid x])$ by normalization. The quadratic form is smooth positive definite at each finite cutoff by full support. No uniform ellipticity in the cutoff is implied.

Let $\delta_\nu$ denote the adjoint of the slice gradient. For fixed $h=\delta_\nu b$, the only variable part of the one-edge price is
$$
 \|Y\|^2=\|h\|^2+\int I_x(b,b)\,d\nu .
$$
For smooth centered $h$, solve $\delta_\nu I^{-1}\nabla u=h$ on the complement of the constants and put $b_* = I^{-1}\nabla u$. Existence at each finite size follows by the elliptic energy method on the compact connected product of spheres. The coefficients and density are smooth and strictly positive there. Gauge averaging gives an equivariant solution for invariant $h$. Every other solution is $b_*+z$ with $\delta_\nu z=0$. The cross term is $\int du(z)\,d\nu=0$. Thus the price rises by exactly $\int I_x(z,z)d\nu$. This separates the freedom of prescription from its minimum cost. The optimizer may depend on the entire slice.

The remaining static estimate for this approach is a weighted Poincaré inequality on invariant slice functions,
$$
 \operatorname{Var}_\nu g\le K_a\int I_x^{-1}(dg,dg)\,d\nu .
$$
For $g=Tf$, differentiation under the transition integral and Cauchy–Schwarz give
$I_x^{-1}(dTf,dTf)\le \operatorname{Var}_{P(x,\cdot)} f$.
The right side integrates to $\|f\|^2-\|Tf\|^2$. Therefore the squared contraction factor on the centered sector is at most $K_a/(1+K_a)$. A bound $\limsup aK_a\le K_*<\infty$ would give rate at least $1/(2K_*)$ for $K_*>0$ with the requisite convergence. The Gaussian chain above saturates both steps with $K_a=\rho^2/(1-\rho^2)$. This reduction identifies a static target. It gives neither its uniform Wilson estimate nor a uniform localization radius for $b_*$.

## A finite optimization and a falsification test

For trial fields $b_j$ form the Gram matrices $G_Z,G_W$ of the two variables in (5), the centered source Gram $F$ and $D_{ji}=\mathbb E[Z_j f_i]$. A common linear choice of coefficients $L$ is certified by
$$
\begin{aligned}
 L^\top(G_Z-G_W)L-L^\top D-D^\top L+(1-\varepsilon^2)F&\preceq0,\\
 a L^\top(2G_Z-G_W)L&\preceq CF.
\end{aligned}
$$
A linear choice is sufficient. Theorem (4) only needs separate solutions for each source and linear combination. Work on the actual source quotient, and bound errors in the difference of the two Grams before drawing conclusions. Even with unlimited price, response error on a coefficient vector $c$ is bounded below in square by
$c^\top[F-D^\top(G_Z-G_W)^\dagger D]c$
using the orthogonal projection onto the trial responses. A large residual rejects this field family. A small residual alone says nothing about price.

For a future word $F$ supported strictly past time zero, the pairing becomes especially simple. It is $D=\mathbb E[WF]$ with the **odd** variable in (5), even though $\mathbb E[ZF]=0$. The source Gram is the physical reflection Gram. [The odd observable argument](odd.md) proves this and the same price bound for the full OS space without a Markov assumption or conditional simulation. This is the test to use after propagation to positive physical time.
