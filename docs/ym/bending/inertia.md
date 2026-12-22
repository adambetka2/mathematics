# The current that moves the vacuum is also its inertia

16 December 2026 · [Competition](competition.md) · [Edge currents](../../quantum/currents.md) · [Rotating a disturbance](../../quantum/vacuum_jet.md) · [Lattice test](crossover.md)

The question is whether the same infinitesimal deformation can represent both the ability to move and the cost of resisting motion. One can connect the minimum current in the parallel quantum work to the real-time oscillator equation. The connection is exact for a Hamiltonian vacuum of the type below. The resulting frequency test concerns all physical directions, including collective ones.

## 1. Start with a real deformation of the vacuum

Use the finite SU(2) lattice of [Vacuum geometry](vacuum_geometry.md), positive normalized ground state $\Psi$, probability $d\rho=\Psi^2dU$, and units $\hbar=1$. The physical energy in vacuum coordinates is
$$
A=\Psi^{-1}(H-E_0)\Psi=-\kappa\operatorname{div}_\rho\nabla .
$$
We now include $\kappa$ in $A$. Work in the gauge-invariant subspace orthogonal to constants. For a real centered physical function $f$ define two quadratic forms,
$$
K(f)=\kappa\int|\nabla f|^2d\rho,\qquad
I(f)=\inf_{-\operatorname{div}_\rho j=f}\frac1\kappa\int|j|^2d\rho .
$$

The first is the energy of the disturbance $f\Psi$. The second is the least squared current needed to change the distribution at the prescribed rate. The constraint map is $L j=-\operatorname{div}_\rho j$. Its minimum-norm right inverse is $R f=\kappa\nabla A^{-1}f$. Every other current differs by a divergence-free field orthogonal to this one, by integration by parts. Gauge averaging is allowed for gauge-invariant data. Thus

$$
\boxed{K(f)=\langle f,Af\rangle_\rho,\qquad I(f)=\langle f,A^{-1}f\rangle_\rho .} \tag{1}
$$

These inverse expressions are initially at a finite lattice. More generally the quadratic form for $I$ may be infinite and the infimum is understood in the closed energy space.

## 2. Why the current cost is an inertia

Remove the vacuum phase and write a small wavefunction perturbation as
$\Psi[1+\epsilon(u+i v)]+O(\epsilon^2)$
with $u,v$ real and centered. Then the probability changes by $2\epsilon u\,d\rho$. Linearized Schrödinger evolution gives

$$
\dot u=Av,\quad\dot v=-Au,\qquad \ddot u=-A^2u .
$$

The probability current at first order is $2\epsilon\kappa\nabla v$ relative to $\rho$. Solving the continuity equation at minimum cost gives $v=A^{-1}\dot u$. The quadratic conserved energy divided by $\epsilon^2$ is

$$
\boxed{\displaystyle \langle\dot u,A^{-1}\dot u\rangle_\rho+\langle u,Au\rangle_\rho.} \tag{2}
$$

The first term measures motion of probability, the second the restoring cost of changing its shape. This is the linearized form of the [Madelung description](https://arxiv.org/abs/1807.07172) and its [optimal transport interpretation](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/65BBB0B8D419ED1483AC6692989802F6/S0008439500021883a.pdf).

Constrain the shape to $u=q(t)f$. The quadratic action gives $I(f)\ddot q+K(f)q=0$. This is an exact mode when $f$ is an eigenfunction and a variational frequency otherwise. Minimizing over nonzero centered gauge-invariant shapes in both form domains gives

$$
\boxed{\displaystyle \omega_f^2=K(f)/I(f),\qquad \inf_f\omega_f=\Delta_{\rm phys}.} \tag{3}
$$

Indeed $K/I$ averages $E^2$ against the probability proportional to $E^{-1}d\rho_f(E)$, where $\rho_f$ is the energy spectral measure of $f$. Arbitrarily narrow packets near the lower edge give equality of the infima. For a single mode the two terms in (2) exchange energy periodically. At the turning points one of them is zero. At other moments they are equal. The frequency is the same throughout. A mass gap in the spectrum is a property of the whole cycle and of the softest possible shape.

## 3. Recover the inertia from the two-slice experiment

For the reversible ground-state process over time $h/2$, write $L_0 f=f(X_0)$ and $L_1 f=f(X_{h/2})$. These are isometries with cross operator $T=e^{-hA/2}$. Among currents $Y$ with $L_0^*Y=f$ and $L_1^*Y=0$, the minimum-norm solution is
$$
Y=(L_0-L_1T)(1-T^2)^{-1}f .
$$
This follows by applying both adjoints and observing that any other solution differs by a vector orthogonal to the span of both slices. At a cutoff the inverse exists on the centered space. In general take the spectral form limit, possibly infinite. Then
$$
I_h(f)=h\min\|Y\|^2
=\left\langle f,\frac{h}{1-e^{-hA}}f\right\rangle,\qquad
I(f)\le I_h(f)\le I(f)+h\|f\|^2. \tag{4}
$$
The error estimate is the scalar inequality $1/x\le1/(1-e^{-x})\le1+1/x$. It is independent of the upper end of the spectrum. This identifies the unrestricted [edge-current price](../../quantum/currents.md) with (2) in the short-step limit. It does not show that a spatially localized trial current achieves the optimum.

## 4. A quantitative answer to “does it happen all the time?”

Use a fixed nonzero centered source $f$. Write
$C(t)=\langle f,e^{-tA}f\rangle$,
$f_t=e^{-tA/2}f/\sqrt{C(t)}$ and $\Gamma$ for its spectral threshold. Here $t$ is Euclidean preparation time. For $t>0$ the restoring cost and the current cost of the same normalized state obey

$$
K_t=-C'(t)/C(t),\qquad
I_t=\int_t^\infty C(s)\,ds/C(t),\qquad
K_t'=-\operatorname{Var}_{f_t}A,\quad I_t'=K_t I_t-1 . \tag{5}
$$

Assume the tail integral finite for the differentiated identity. Both $K_t$ and $1/I_t$ converge to $\Gamma$. For the latter, use $I_t=\int_0^\infty C(t+s)/C(t)\,ds$. The integrand increases pointwise to $e^{-s\Gamma}$ by spectral tilting and log-convexity. This argument includes a zero edge.

There are two natural angles. Let $\alpha_t$ be the angle between $f_t$ and $Af_t$. Let $\beta_t$ be the angle between $A^{1/2}f_t$ and $A^{-1/2}f_t$. Their cosines are respectively $K_t/\|Af_t\|$ and $1/\sqrt{K_t I_t}$. In the vacuum representation the second is also the angle between the two gradients $\nabla f_t$ and $\nabla A^{-1}f_t$. Thus

$$
\boxed{\displaystyle
\frac1\Gamma=
\frac1{K_T}+\int_T^\infty\tan^2\alpha_t\,dt
= I_T+\int_T^\infty\tan^2\beta_t\,dt.} \tag{6}
$$

If $I_T$ is infinite the first expression still applies and the edge is zero. The first integrand is $1/(4c_t^2)$, with $c_t=K_t/(2\sqrt{\operatorname{Var}_{f_t}A})$ the least angular cost for a unit fractional change of mean energy at fixed norm. This is the energy-form version of the [bounded transfer rotation test](../../quantum/vacuum_jet.md).

A common positive threshold allows a continuing mismatch. It requires the accumulated squared tangent of either angle to be finite, including the initial cost. The criterion is exact and still needs an independent estimate from the dynamics. For a total stress source, the further [charge hypotheses](prior_art.md) would bound the full sector gap below by half the detector threshold.

### A finite-step identity

No inverse or derivative is needed for the first test. Sample $C_n=C(T+nh)$ and put $r_n=C_{n+1}/C_n$. For positive $C_n$ with $r_n<1$, the normalized vector at step $n$ has mean loss $1-r_n$ and loss variance $r_n(r_{n+1}-r_n)$ for $1-e^{-hA}$. Let $c_{n,h}$ be the least angular cost for a unit fractional change of that loss, infinite at zero variance. Direct subtraction gives

$$
\frac{h}{1-r_{n+1}}-\frac{h}{1-r_n}
=\frac{h}{4 c_{n,h}^2}\,
\frac{1-r_n}{r_n(1-r_{n+1})}.
$$

The increments are nonnegative, and the sum including the initial value is $h/(1-e^{-h\Gamma})$. This is an exact relation between the angular measurement on three successive times and the energy that survives indefinitely. A finite list of increments cannot control the infinite tail without another estimate.

## 5. Try to falsify the interpretation

* **One energy.** $C=e^{-Mt}$ gives $K=M$, $I=1/M$ and both angles vanish.
* **Massless Maxwell stress at a point.** $C\propto t^{-8}$ gives $K=8/t$ and $I=t/7$. Both angles are constant and their integrals diverge.
* **Asymptotic agreement can still fail.** Take $C(t)=e^{-2\sqrt{a t}}$, $a>0$. This is the Laplace transform of $\sqrt{a/\pi}\,E^{-3/2}e^{-a/E}dE$. Then $K_t=\sqrt{a/t}$, $I_t=\sqrt{t/a}+1/(2a)$ and both squared tangents equal $1/(2\sqrt{at})$. They tend to zero and their integrals still diverge. Every late observation sees almost perfect agreement, while the spectral edge is zero.
* **Massive continuum.** For $C=e^{-Mt}t^{-p}$ with $M,p>0$, $\tan^2\alpha_t=p/(Mt+p)^2$ is integrable. The edge is $M$ even though the state continues changing direction.

The last two are spectral controls. The critical distinction is the rate of approach to agreement. Settling into an almost unchanged direction can coexist with ever cheaper motion.
