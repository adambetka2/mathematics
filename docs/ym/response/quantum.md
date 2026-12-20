# Prediction in a physical Hilbert space

[Overview](../response.md) · [Vacuum equation](vacuum.md) · [Earlier infinitesimal rotations](../../quantum/vacuum-jet.md)

## Data and definition

Take a physical Hilbert space after removing gauge redundancies and null vectors, a nonnegative self-adjoint Hamiltonian $H$, and a unique normalized vacuum $\Omega$ with $H\Omega=0$. Units are $\hbar=c=1$. Assume a nonempty excited space. Use the real part of the complex inner product throughout. A tangent $x\perp\Omega$ is horizontal in the complex projective space, so the phase direction has also been removed. The Lean results use a real physical space, or the realification with vacuum phase removed.

Set $T=e^{-hH}$ for $h>0$. Give three copies of the space the Gram operator

$$
\begin{pmatrix}I&T&T^2\\T&I&T\\T^2&T&I\end{pmatrix}.
$$

It is positive. For example take a middle copy $(x,0,0)$ and outer copies $(Tu,(I-T^2)^{1/2}u,0)$ and $(Tv,0,(I-T^2)^{1/2}v)$. This is a geometric representation of Euclidean correlations. It assigns no joint outcomes to incompatible quantum measurements.

The optimal predictor of the middle from the two outer copies may be taken symmetric. The antisymmetric part is orthogonal to the middle and to every symmetric predictor. Define **quantum flexibility at separation $h$** by

$$
q_h(x)=\inf_u L_h(x,u),\qquad
L_h(x,u)=\|x\|^2-4\operatorname{Re}\langle Tx,u\rangle+2\|u\|^2+2\|Tu\|^2 .
$$

The normal equation $(I+T^2)u_*=Tx$ is invertible even with no gap. In fact $\|(I-T^2)/2\|\le1/2$. The [exact residual](../../../ym/lean/ym_mass_gap/response/prediction.lean) is

$$
L_h(x,v)=q_h(x)+2\|v-u_*\|^2+2\|T(v-u_*)\|^2 .
$$

Consequently $q_h(x)=\langle x,Q_hx\rangle$ where

$$
(I+T^2)Q_h=I-T^2,\qquad
Q_h=(I-e^{-2hH})(I+e^{-2hH})^{-1}=\tanh(hH).
$$

Lean proves the bounded operator equation and optimum. The last equality is spectral calculus. The same calculus gives $Q_{2h}=2Q_h(I+Q_h^2)^{-1}$. This identity describes propagation at two separations in the same theory.

## Two infinitesimals

For a unit vector $x$ in the form domain, put $\Psi_s=\Omega\cos s+x\sin s$. The quadratic form energy of $\Psi_s$ is $\sin^2s\,\|H^{1/2}x\|^2$. If $c(h)=\langle x,T x\rangle$, then

$$
1-c(h)\le q_h(x)\le 3/2-2c(h)+c(2h)/2 .
$$

For the first inequality subtract $1-c(h)$ from the loss. What remains is $\langle x-2u,T(x-2u)\rangle+2\|(I-T)u\|^2$. The second uses $u=x/2$. Both bounds have the same right slope at zero. [Lean checks the squeeze](../../../ym/lean/ym_mass_gap/response/dynamics.lean). Thus

$$
\boxed{\displaystyle
\lim_{h\downarrow0}\frac{q_h(x)}h
=\|H^{1/2}x\|^2
=\left.\tfrac12\partial_s^2\|H^{1/2}\Psi_s\|^2\right|_{s=0}.}
$$

The left side changes time separation. The right side changes the state. Both see precisely the energy of this direction. The simplest meaning of rigidity is a common positive floor across all centered unit directions.

In the earlier [classical bridge representation](../feedback/infinitesimal.md), with a complete one-slice realization, let $P$ condition on the two endpoints and let $Y$ represent $x$ in the middle. If $L_*,R_*$ represent $u_*$ on the two ends,

$$
q_h(x)-F_h(x)=\|PY-L_*-R_*\|^2\ge0 .
$$

The conditional predictor may use nonlinear joint information about the two ends. Equality at finite time is an extra property. In the compact Hamiltonian setting the leading rates coincide. We do not extrapolate the nonlinear conditional predictor to a general quantum theory.

## Exact checks and their limit

For $0<r<1$, put $\phi(r)=(1-r^2)/(1+r^2)$. There is an elementary certificate

$$
\begin{aligned}
r^2\big[(1+r^2)L_h(x,u)-(1-r^2)\|x\|^2\big]
={}&2\|r^2x-(1+r^2)Tu\|^2\\
&+2(1+r^2)(r^2\|u\|^2-\|Tu\|^2).
\end{aligned}
$$

The first square can be made zero. Hence the lower bound $q_h(x)\ge\phi(r)\|x\|^2$ on the centered space is equivalent to $\|T|_{\Omega^\perp}\|\le r$. Setting $r=e^{-hm}$ gives the [exact equivalence to a gap at least $m$](../../../ym/lean/ym_mass_gap/response/floor.lean#L74) in the repository's continuous Osterwalder–Schrader systems. With a strongly continuous physical semigroup, this is the usual Hamiltonian spectral bound. For the [two-dimensional cylinder](../../../ym/lean/ym_mass_gap/response/floor.lean#L79) this recovers the sharp bound $m\le3g^2L/8$. The four-dimensional application only uses the [fixed-spacing strong-coupling theorem](../feedback/lattice.md).

For one centered detector define $D(t)=\int e^{-tE}d\rho(E)$ and let $\Gamma$ be its lower support edge. At a positive smearing time normalize the propagated vector $x_t=e^{-tH/2}v/\sqrt{D(t)}$. A distributional initial source is allowed when all stated positive-time vectors exist. At any fixed $h>0$,

$$
\lim_{t\to\infty}q_h(x_t)=\tanh(h\Gamma).
$$

Indeed the squared residual of $T^2x_t-e^{-2h\Gamma}x_t$ tends to zero by the two shifted ratios at $2h$ and $4h$. The [operator estimate](../../../ym/lean/ym_mass_gap/response/limit.lean) then gives the claim, even at a continuous edge. Assuming a uniform floor on $q_h$ would restate the desired gap. The next step is to understand what the actual vacuum contributes.
