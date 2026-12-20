# Can an arbitrarily light disturbance hide from the energy density?

16 December 2026 · [Full-field question](escape.md) · [Stress spectrum](quantum-rigidity.md) · [Charge and analytic completion](prior-art.md) · [Checks](../../../ym/experiments/bending/soft_stress.py)

**Conditional paper calculation.** At one positive Euclidean time, use spatial momenta in any fixed nonzero window. There is a decreasing sequence of upper bounds on the squared invariant mass threshold seen by the energy density. Its limit is exactly that threshold squared. This allows a search for arbitrarily cheap physical packets even when the fraction of light states is extremely small. The bounds are computable from a continuum two-point function. Their large-order behavior has yet to be bounded from Yang–Mills dynamics.

## 1. The competing freedoms

Use the positive relativistic stress representation in [§4 of Quantum rigidity](quantum-rigidity.md), with the vacuum expectation removed. Write $z=|\mathbf p|^2>0$, $E=\sqrt{z+\mu^2}$ and $d\nu=d\nu_0+d\nu_2$ for the scalar and spin-two measures with the normalization there, including any allowed null contribution. At fixed $\tau>0$, divide the spatial Fourier transform of the connected energy-density correlation by its conservation factor,
$$
 \Phi(z)=\frac{2\widehat C_{00,00}(\tau,\mathbf p)}{z^2}
       =\int\frac{e^{-\tau E}}{E}d\nu(\mu),\qquad
 \Gamma=\inf\operatorname{supp}\nu .
$$
Use a nonzero, locally finite measure with tempered growth. This division is at strictly nonzero momentum. No contact terms at zero time enter. The threshold at a spatial point is also $\Gamma$, because the momentum integral includes arbitrarily small nonzero momenta with positive weight.

Reducing total momentum suppresses the kinetic energy of the whole excitation. It allows opposite internal momenta to remain large. For example $d\nu=\mu\,d\mu$ is a gapless model. At momentum magnitude $k$, the mean energy in the state prepared by $e^{-\tau H/2}T_{00}$ is
$$
 \frac{\int_k^\infty E e^{-\tau E}dE}{\int_k^\infty e^{-\tau E}dE}=k+1/\tau .
$$
Taking $k\downarrow0$ alone gives a positive answer. Acting additionally by $H^{-1}$, bounded on any annulus away from zero momentum by the forward cone, the mean becomes
$$
 \frac{\int_k^\infty E^{-1}e^{-\tau E}dE}{\int_k^\infty E^{-2}e^{-\tau E}dE}
 \sim k\log(1/\tau k)\longrightarrow0 .
$$
Sharp momenta stand for limits of narrow packets. This is a genuine distinction between spreading a deformation and permitting the other degrees of freedom to readjust.

More generally a fixed $H^{-j}$ filter can reach zero by this method exactly when $\int_{[0,1]}\mu^{-2j-1}d\nu=\infty$. Its denominator is $\int E^{-2j-1}e^{-\tau E}d\nu$. If this remains finite the limiting energy is strictly positive by dominated convergence. If it diverges, split the energy numerator at any fixed small positive energy. Below that value its contribution to the quotient is at most that value. Above it the numerator stays bounded. The measure $\mu e^{-\alpha/\mu}d\mu$ with $\alpha>0$ evades every fixed order despite zero threshold.

## 2. A converging test with no ansatz for the light tail

Define $M_n(z)=(-\partial_z)^n\Phi(z)$ for $n\ge0$. At the same $z,\tau$ form
$$
 \boxed{U_n=\frac{(n+\tfrac12)M_n+\tfrac{\tau^2}{4}M_{n-1}}{M_{n+1}}-z,\qquad
 U_n\ \downarrow\ \Gamma^2,\quad n\ge1.} \tag{1}
$$
In particular a single mass gives exactly its square at every order, even though its energy distribution at a spatial point is continuous.

**Proof.** The Gaussian integral for $e^{-\tau E}/E$ gives
$$
 M_n=\int s^n\,d\lambda,\qquad
 d\lambda=\frac{1}{\sqrt\pi}s^{-1/2}
 e^{-(z+\mu^2)s-\tau^2/(4s)}\,ds\,d\nu(\mu).
$$
All needed polynomial moments in $s,s^{-1},\mu$ converge for the stated $z,\tau$. Integrating the derivative of $s^{n+1/2}e^{-(z+\mu^2)s-\tau^2/(4s)}$ shows
$$
 U_n=\frac{\int\mu^2 s^{n+1}d\lambda}{\int s^{n+1}d\lambda}.
$$
Thus the subtraction removes the known momentum contribution exactly. Write $L(s)=\int e^{-s\mu^2}d\nu$ and $a(s)=-L'(s)/L(s)$. Given $s$, the average of $\mu^2$ is $a(s)$ and
$$
 a'(s)=-\operatorname{Var}_{s}(\mu^2)\le0,\qquad a(s)\to\Gamma^2.
$$
The limit follows by comparing positive weight near the lower edge with the exponentially suppressed tail above any strictly larger threshold. Write $\langle\cdot\rangle_n$ for expectation under $s^{n+1}d\lambda/M_{n+1}$. The exact decrease is
$$
 U_n-U_{n+1}=
 \frac{-\operatorname{Cov}_n(s,a(s))}{\langle s\rangle_n}
 =\frac{\langle(s-s')(a(s')-a(s))\rangle_n}{2\langle s\rangle_n}\ge0, \tag{2}
$$
where $s'$ is an independent copy. The covariance measures the adjustment available when the same deformation explores different invariant masses. For any fixed $R>0$, even the contribution of $(1+\mu^2)\mathbf1_{s\le R}$ vanishes under the tilt by comparison with the denominator on $[2R,3R]$. The remaining average approaches the limit of $a(s)$. This proves (1).

In the notation of [the total-charge argument](prior-art.md), the physical gap $m$ satisfies $m\le\Gamma$. If the same stress density generates total time translations on a dense local word domain, with the locality, spectrum, smearing and analytic completion hypotheses there, $\Gamma\le2m$ as well. Then
$$
 \boxed{\quad \tfrac14\inf_n U_n\le m^2\le\inf_n U_n.\quad} \tag{3}
$$
A positive lower bound on *all* $U_n$ would exclude a hidden gapless sector under these extra hypotheses. One small $U_n$ is already an upper bound on $m^2$ without the charge argument. Uniform positivity is the missing dynamical step.

## 3. Use only samples in a fixed momentum window

Fix $z>0$ and $W>0$ in squared-momentum units. For $n\ge2$ set $h=W/n$ and take $n+1$ readings between $z$ and $z+W$. Use positive-sign conventions for differences of a decreasing function,
$$
 D_j(x)=\sum_{i=0}^j(-1)^i\binom ji\Phi(x+ih).
$$
All differences on the right below use the same $h$ within a row. A second sequence is
$$
 \boxed{\quad R_n=
 \frac{nhD_{n-1}(z+h)+(\tau^2/4)h^2D_{n-2}(z)}{D_n(z)}-z
 \ \ge\Gamma^2,\qquad R_n\longrightarrow\Gamma^2.\quad} \tag{4}
$$
It is nonincreasing once $h\tau^2\le1$. This formulation uses no derivatives or long-time data. It requires increasingly precise readings.

**Proof.** Set $q=1-e^{-hs}$. Then $D_n(z)=\int q^n d\lambda>0$. Use expectation $[\cdot]_n$ with respect to the normalized weight $q^n d\lambda$. Integration by parts in $s$ gives
$$
 [\mu^2]_n=
 nh\frac{D_{n-1}(z+h)}{D_n(z)}-z
 -\tfrac12[1/s]_n+\tfrac{\tau^2}{4}[1/s^2]_n .
$$
Consequently $R_n=[a(s)+e_h(s)]_n$ with
$$
 e_h(s)=\frac{1}{2s}+\frac{\tau^2}{4}\left(\frac{h^2}{q^2}-\frac1{s^2}\right)\ge0 .
$$
Use $1/s\le h/q\le1/s+h$. The weight on $s\le R$, even including $1/s^2$ or $\mu^2$, vanishes by comparison to $[2R,3R]$ since $(q(R)/q(2R))^n$ decays geometrically. At large $s$ the error is bounded by $1/(2s)+(\tau^2/4)(2h/s+h^2)$. This proves the limit.

As $n$ increases, $\partial_s\log q^n=W/(e^{Ws/n}-1)$ increases. The new density divided by the old one is therefore increasing in $s$ and lowers the expectation of any decreasing function. Also $e_h$ increases with $h$ and, for $x=hs$,
$$
 2s^3\partial_s e_h=-s+\tau^2[1-(x/q)^3 e^{-x}]\le-s+\tau^2 x .
$$
Here $x/q\ge1$ and $e^{-x}\ge1-x$. Thus the integrand decreases with $s$ once $h\tau^2\le1$, and decreases pointwise as $n$ grows. These two observations give monotonicity.

## 4. Construct the actual soft states if the test goes to zero

On the positive spectral cone put $u=H^2-|\mathbf P|^2$. Let
$$
 g_n(u)=\frac1{\sqrt\pi}\int_0^\infty
 q^n s^{-1/2} e^{-(z+u)s-\tau^2/(4s)}ds .
$$
Take a spatially smeared, centered $T_{00}$ packet with momentum support $\delta/2\le|\mathbf p|\le\delta\le\sqrt z$, cooled by $e^{-\tau H/2}$. Apply the joint spectral multiplier
$$
 \left(\frac{g_n(u)}{e^{-\tau H}/H}\right)^{1/2}.
$$
It is a contraction on that annulus since $q^n\le1$ and $z\ge|\mathbf p|^2$. It stays in the physical Hilbert space. For smearing amplitude $f(\mathbf p)$, the resulting squared norm measure is proportional to
$$
 |f(\mathbf p)|^2|\mathbf p|^4\,d^3p\ g_n(\mu^2)d\nu(\mu).
$$
After normalization the two factors are independent. The state has $\langle H^2\rangle\le\delta^2+R_n$, so $\langle H\rangle\le\sqrt{\delta^2+R_n}$. If $R_n\to0$, taking $\delta\to0$ gives actual nonvacuum states of arbitrarily small energy. No isolated particle or Ward identity is needed in this direction. The multiplier can be nonlocal and the norm before normalization can be tiny.

## 5. Try to fool the test

Set $\tau=z=W=1$ and compare the measures $\delta_1$ and $\delta_1+10^{-18}\mu\,d\mu$ in fixed units. Their $\Phi$ functions differ by $10^{-18}e^{-\sqrt z}$. The first threshold squared is 1 and the second is 0. [The numerical check](../../../ym/experiments/bending/soft_stress.py) evaluates the derivatives by the shell recurrence in §2 and the differences from the raw values, repeating at 440 and 520 decimal digits.

| Order $n$ | $U_n$ for one mass | $U_n$ with light tail | $R_n$ for one mass | $R_n$ with light tail |
|---:|---:|---:|---:|---:|
| 8 | 1 | 1.00000000 | 1.17414721 | 1.17414721 |
| 32 | 1 | 1.00000000 | 1.03983516 | 1.03983516 |
| 64 | 1 | 0.71578209 | 1.01959377 | 1.01958857 |
| 96 | 1 | 0.01047091 | 1.01299024 | 0.03782627 |
| 256 | 1 | 0.00391388 | 1.00483740 | 0.00851107 |

These are constructed spectral measures. Neither is asserted to be Yang–Mills. The two computations agree between precisions to more than 35 decimal places on the tested orders. The displayed equality at early orders is rounding. The alternating sums can lose many digits and no finite plateau establishes a positive limit.

There is also an exact obstruction with finite samples. For $r$ distinct positive $z_i$, choose $r$ distinct positive squared masses $u_j$. The matrix $K_{ij}=e^{-\tau\sqrt{z_i+u_j}}/\sqrt{z_i+u_j}$ is invertible. Expand its determinant using the Schwinger integral and symmetrize in the $r$ integration variables. On ordered $s_j$ the two determinants of $e^{-z_i s_j}$ and $e^{-u_i s_j}$ have the same strict sign for increasing $z_i,u_i$. Indeed any nonzero combination of $r$ distinct real exponentials has at most $r-1$ distinct zeros by dividing by one exponential, differentiating and using Rolle's theorem inductively. The sign is constant by continuity. The integrated determinant is therefore positive. Starting with strictly positive atom weights on those masses, add a sufficiently small null atom and solve the invertible linear system to compensate its effect on all $r$ readings. All original weights stay positive. Thus even exact finite data can agree between a gapped and a gapless positive measure.

The required estimate must use something specific to the dynamics. The kinematics explains how a collective escape would register, including one invisible to every fixed degree of filtering.
