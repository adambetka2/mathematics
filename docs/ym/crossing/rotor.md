# Can an exact zero have arbitrarily small mean energy?

[Overview](../crossing.md) · [Calculation](../../../ym/experiments/crossing/rotor.py) · [Output](../../../ym/data/crossing/rotor.txt) · [Lean estimates](../../../ym/lean/ym_mass_gap/crossing/rotor.lean)

Yes, across a family of strictly positive analytic vacua, even when the full relative residual of the vacuum Hessian tends to zero. This falsifies a proposed general mechanism. The potential is deliberately chosen by specifying the vacuum. No identification with a Wilson action is made.

## An analytic compact family

Use one $SU(2)$ link with the radius-two metric. Write $u$ for the scalar part of the unit quaternion and $z=2u^2-1$. Functions of $z$ are invariant under conjugation and under multiplication by the nontrivial center element. On these functions,

$$
|\nabla z|^2=1-z^2,\quad \Delta z=-1-2z,\quad
dw(z)=\frac{1}{\pi}\sqrt{\frac{1-z}{1+z}}\,dz,\quad -1<z<1.
$$

These follow from $|\nabla u|^2=(1-u^2)/4$, $\Delta u=-3u/4$ and the scalar Haar density $2\sqrt{1-u^2}/\pi$. For $b\ge2$ choose

$$
\psi_b=Z_b^{-1/2} e^{b z^4},\qquad
H_b=-\Delta+\frac{\Delta\psi_b}{\psi_b},\qquad
\frac{\Delta\psi_b}{\psi_b}=b(12z^2-4z^3-20z^4)+16b^2z^6(1-z^2).
$$

The form identity $\langle f\psi_b,H_b f\psi_b\rangle=\int|\nabla f|^2\psi_b^2 dx$ proves ground energy zero and uniqueness. At each fixed $b$ compactness gives a positive first excited energy. Uniformity as $b$ increases is the question.

Since $\nabla^2 z\,\nabla z=-z\nabla z$, the radial eigenvalue of $T_b=-2\nabla^2\log\psi_b$ is

$$
\tau_b(z)=8b z^2(4z^2-3).
$$

It vanishes only on a set of zero Haar measure. An exact radial solution of $T_b\nabla f=0$ is constant. Even the weaker equation $B(f,h)=0$ for every radial $h$ forces a smooth radial $f$ to be constant by taking $h'=\tau_b f'$.

## Construct the soft cancellation

Take a smooth nondecreasing step $S$, zero for arguments at most $-1$, one for arguments at least $1$, with derivative positive in between. Take

$$
p(z)=S(b^2z),\qquad g(z)=S(32z-30).
$$

Use the [forms](global.md) with $d\rho=\psi_b^2dx$. On the derivative support of $p$ we have $-24/b^3\le\tau_b\le0$. On that of $g$ we have $29/32\le z\le31/32$ and $b\le\tau_b\le8b$. Both derivatives are nonzero on sets of positive measure and their supports are disjoint. Thus $B(p)<0<B(g)$. Set

$$
\alpha=\sqrt{-B(p)/B(g)},\qquad f=p+\alpha g-\mathbb E_\rho[p+\alpha g].
$$

Then **$B(f)=0$ exactly** and $J(f)\le(1+24/b^4)J(p)$. Weight by $|\nabla f|^2d\rho/J(f)$. Under this probability measure $\tau_b$ has mean zero and support in $[-24/b^3,8b]$. Integrating $(\tau_b+24/b^3)(8b-\tau_b)\ge0$ proves

$$
\frac{\|T_b\nabla f\|_\rho^2}{\|\nabla f\|_\rho^2}\le\frac{192}{b^2}.
$$

The normalized state has small energy as well. In unnormalized measure $e^{2b z^4}dw$, the support of $p'$ has width $2/b^2$, bounded Haar density and exponential factor at most $e^{2/b^7}$. Its gradient has size at most $b^2\|S'\|_\infty$. Hence the unnormalized energy is at most $C b^2$. The regions $z\le-3/4$ and $z\ge3/4$ each have unnormalized measure at least $c e^{81b/128}$ with $c>0$ independent of $b$. On the first $p+\alpha g=0$ and on the second it is at least one. After subtracting any constant the squared integral is at least $c e^{81b/128}/2$. The common normalization cancels, giving

$$
\boxed{\displaystyle
\frac{\langle f\psi_b,H_b f\psi_b\rangle}{\|f\psi_b\|^2}
\le C' b^2 e^{-81b/128}\longrightarrow0.}
$$

This construction is center-even. The softness does not rely on switching the sign of a center-odd observable. The sharp transition occurs in a region of very low vacuum weight. It costs little mean energy while contributing large higher energy moments relative to that mean.

## Independent numerical checks

Run `uv run python ym/experiments/crossing/rotor.py` from `math` with NumPy and SciPy. The script integrates in $\theta=\arccos z$, splitting the quadrature at every step boundary. It checks the unfiltered second moment via both the generator and the Hessian decomposition, compares 256 and 384 nodes per interval and tests the residual bound. The residual column is $\|T_b\nabla f\|_\rho/\|\nabla f\|_\rho$.

| $b$ | Mean energy | Residual | Second moment divided by first |
| ---: | ---: | ---: | ---: |
| 4 | 0.783 | 0.806 | 787 |
| 8 | 0.00359 | 0.412 | 12,604 |
| 16 | $4.82\times10^{-9}$ | 0.214 | 201,692 |
| 32 | $7.08\times10^{-22}$ | 0.112 | 3,227,110 |

For a **different reading** at fixed $b=4$, the script diagonalizes the Hamiltonian in the orthonormal basis $\sin((j+1/2)\theta)/\sin(\theta/2)$. It compares truncations of 72 and 100 modes and verifies the kinetic matrix by differentiating relative to the analytic ground state. It then mixes the lowest excited mode with a positive direction from the next fourteen to produce an initial cancellation. Filtering by $e^{-tH_b/2}$ gives

| $t$ | Mean energy | Second moment divided by first | Vacuum term divided by first |
| ---: | ---: | ---: | ---: |
| 0 | 0.077108 | 55.370 | 0 |
| 0.001 | 0.073240 | 47.849 | −0.995 |
| 0.01 | 0.058198 | 11.299 | −6.474 |
| 0.1 | 0.054094 | 0.055315 | −8.711 |
| 1 | 0.054093 | 0.054093 | −8.701 |

The bare cancellation disappears in the sampled evolution. The [general theorem](wilson.md) guarantees eventual negativity for an excited edge below $1/2$ in these rotor units. The numbers are checks of that mechanism. The analytic bound above is independent of the truncation.
