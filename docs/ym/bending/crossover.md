# When do the hidden adjustments overtake the direct response?

16 December 2026 · [Competition](competition.md) · [Inertia](inertia.md) · [Uniform low band](uniform-band.md) · [Parallel coefficient bounds](../../quantum/anomaly-bound.md)

**Paper calculation.** At weak magnetic coefficient $b$ in the strong bare coupling regime, a collective SU(2) plaquette excitation initially has a larger mean energy than its purely electric counterpart. At longer Euclidean preparation times the sign reverses. For the uniform superposition the first equality of mean energies occurs at

$$
\boxed{\displaystyle \kappa t_{\rm cross}=0.3260922\ldots+O(|b|).}
$$

This is a property of a specified measurement and preparation, at fixed spatial spacing. It is not a time of particle creation, a phase transition or a universal Yang–Mills constant. The gap was positive even before the magnetic perturbation.

## 1. A direct cost and the response it makes possible

Use the [previous Hamiltonian](hamiltonian.md) with $A=\Psi_b^{-1}(H-E_0)\Psi_b/\kappa$ in the centered physical space. From now on energies and preparation times are dimensionless, $s=\kappa t$. For a unit real source $f$, define
$$
C(s)=\langle f,e^{-s A}f\rangle,\qquad K(s)=-C'(s)/C(s),\qquad
I(s)=\int_s^\infty C(u)\,du/C(s),\qquad \omega(s)=\sqrt{K(s)/I(s)}.
$$

These are the two quadratic forms and the constrained frequency in [the inertia calculation](inertia.md), evaluated on the same normalized state $e^{-s A/2}f/\sqrt{C(s)}$. All three energy estimates $K,1/I,\omega$ decrease to the source threshold. For a nontrivial spectral mixture they decrease strictly.

To see the competition directly, put $P=I_{\rm op}-|f\rangle\langle f|$, $g=PAf$, and let $B$ be the restriction of the energy form to the perpendicular subspace, with its associated self-adjoint operator. Splitting $e^{-sA}f=C(s)f+z(s)$ gives
$$
z'=-Bz-gC,\qquad C'=-K(0)C-\langle g,z\rangle,\qquad z(0)=0.
$$
This is the time-dependent version of eliminating the complementary space by a [Schur complement](https://arxiv.org/abs/2105.02058). Integrating the first equation gives

$$
\boxed{\displaystyle K(s)=K(0)-
\underbrace{\int_0^s
\langle g,e^{-uB}g\rangle\,\frac{C(s-u)}{C(s)}\,du}_{F(s)}.} \tag{1}
$$

The entire adjustment comes from directions initially orthogonal to the reading. The kernel is nonnegative, and $F'(s)=\operatorname{Var}_{f_s}A\ge0$. Competition is continuous. The point where the direct *increment* loses is $F(s)=K(0)-3$, whereas the absolute energy remaining is $K(0)-F(s)$. They are different questions.

## 2. Which directions enter at second order?

Take $f$ to be the centered, normalized version of $\sum_p c_p\phi_p$, $\phi_p=2P_p$, where $\sum_p c_p^2=1$ and $N\ge5$. Let $\mathrm{Adj}$ join two different elementary faces sharing a link. The dependence on the initial pattern is through

$$
v=\langle c,(12I_{\rm op}+\mathrm{Adj})c\rangle
=\sum_{\{p,q\}:p\sim q}(c_p+c_q)^2,\qquad
d(v)=\frac7{60}-\frac v{84},\qquad 0\le v\le24.
$$

The uniform vector has $v=24$, one face has $v=12$, and the constant combination with coefficients $+1,-1,0$ on the three face orientations, normalized over the torus, has $v=12$ as well. A pattern with $v=8$ on an even torus is the alternating sign on parallel faces in one plane orientation, flipping sign on moving one step along either in-plane axis. The other orientations have zero amplitude. Its four parallel neighbors give adjacency expectation $-4$. In fact $v\ge8$, since the unsigned edge-to-face incidence matrix $J$ has $J^*J=4I_{\rm op}+\mathrm{Adj}$.

In the first-order correction to a raw plaquette, the scalar spin-one character has coefficient $-1/15$ and energy 8. This follows by applying $(6-E)/(3(E-3))$ to the spin-one part of $P_p\phi_p$ of amplitude $1/2$. Centering removes the constant. For a shared pair the two correction coefficients on $P_q\phi_p$ are $1/3,-1/21$ and the corresponding squared Haar norms before these factors are $1/16,3/16$, by [the two spin channels](plaquette-motion.md). Each pair enters with amplitude $c_p+c_q$. The link parity test makes different pairs orthogonal. Thus the squared norms of the first-order corrections by free energy are

| $E$ | $w_E$ | $E-3$ |
|---|---:|---:|
| $8$ | $1/225$ | $5$ |
| $9/2$ | $v/144$ | $3/2$ |
| $13/2$ | $v/2352$ | $7/2$ |

These are perturbative weights. Exact interacting levels need not coincide with any of the three free energies.

## 3. Follow the same disturbance in preparation time

For $s$ in bounded intervals of $[0,\infty)$, with $\delta_E=E-3$,

$$
\begin{aligned}
K(s)&=3+b^2\left[d(v)+\sum_E w_E\delta_E e^{-s\delta_E}\right]+O(|b|^3),\\
1/I(s)&=3+b^2\left[d(v)+\sum_E w_E\delta_E\frac3E e^{-s\delta_E}\right]+O(|b|^3),\\
\omega(s)&=3+b^2\left[d(v)+\tfrac12\sum_E w_E\delta_E(1+3/E)e^{-s\delta_E}\right]+O(|b|^3).
\end{aligned} \tag{2}
$$

At zero time these give
$$
K(0)=3+\tfrac5{36}b^2+O(|b|^3),\quad
I(0)=\tfrac13+\left(-\tfrac1{72}+\tfrac v{2106}\right)b^2+O(|b|^3),\quad
\omega(0)=3+\left(\tfrac{19}{144}-\tfrac v{468}\right)b^2+O(|b|^3).
$$

The initial mean energy shift is independent of the pattern. All the dependence on coherence is in how much a pattern can lower its energy as the higher modes fade.

**Justification of the error estimate.** This step uses the paper bounds in [UniformBand, §§3–5](uniform-band.md). In the weighted space let $S$ denote its corrected centered trial map, $D=7I_{\rm op}/60-(12I_{\rm op}+\mathrm{Adj})/84$, and $J_0$ the centered raw map. Then
$$
AS=S(3I_{\rm op}+b^2D)+O(|b|^4),\qquad
S^*S=I_{\rm op}+O(|b|),\qquad
J_0=S-b\sum_E H_E+O(b^2)
$$
where $H_E$ are the centered first-order columns in the table. The last remainder holds in the graph norm of $A$. In detail, finite-range columns and bounded overlap bound the gradient of every normalized combination uniformly. Applying $A$ gives a local Laplacian term and a drift term. The gradient of the latter is bounded by the vacuum Hessian operator norm times the gradient norm, plus a bounded-overlap term times the maximum link derivative of the logarithm of the vacuum. These are $O(|b|)$ by the curvature note. Weighted Poincaré after centering bounds the norm of the result. In particular $(A-E)H_E=O(|b|)$ uniformly as operators on coefficients. The Dirichlet Grams of $H_E,H_{E'}$ equal their Haar values plus $O(|b|)$ by bounded overlap and local density comparison. The preceding approximate eigenvalue equation gives the same estimate for their ordinary Grams since $E>0$. The Dirichlet Gram for $S$ and its trial equation give the displayed estimate on $S^*S$.

For $B_s(x)=(x-3)e^{-s(x-3)}$ or $B_s(x)=(1/x-1/3)e^{-s(x-3)}$, one has $B_s(3)=0$. On the centered spectrum bounded below by the [uniform gap](hamiltonian.md), the divided difference at each fixed $E$ is bounded uniformly for bounded $s$. Also $[B_s(x)-B_s'(3)(x-3)]/(x-3)^2$ is bounded there. The spectral theorem now gives
$$
\langle J_0c,B_s(A)J_0c\rangle
=b^2\left[B_s'(3)d(v)+\sum_E w_E B_s(E)\right]+O(|b|^3).
$$
The mixed term with $S$ costs $O(|b|^3)$ since $B_s(A)S=O(b^2)$. Dividing by $\langle J_0 c,e^{-s(A-3)}J_0c\rangle=1+O(|b|)$ proves (2) after taking the reciprocal and square root. No expansion of the vacuum in a volume-independent wavefunction norm is assumed.

## 4. A crossover in time and a threshold in the initial pattern

Each bracket in (2) decreases strictly from a positive value to $d(v)$. A finite second-order crossing exists precisely when $v>49/5$. This is a threshold for a change of **sign of the correction**. The absolute gap stays positive in the whole regime under study.

| Preparation | $v$ | $1/I=3$ | $\omega=3$ | $K=3$ |
|---|---:|---:|---:|---:|
| All faces in phase | 24 | 0.06927 | 0.21286 | 0.32609 |
| One face | 12 | 0.78921 | 0.93671 | 1.05625 |
| Alternating parallel faces | 8 | none at this order | none at this order | none at this order |

Times are in units $\kappa^{-1}$ and are the roots of the leading coefficients. For either crossing row the roots are simple, so uniform errors on a bounded time interval and exact monotonicity locate the true crossing at the listed value plus $O(|b|)$ for sufficiently small nonzero $b$. For the uniform pattern the mean-energy crossing solves
$$
\frac1{45}e^{-5s}+\frac14e^{-3s/2}+\frac1{28}e^{-7s/2}
=\frac{71}{420}.
$$

The series is not uniform as $s\to\infty$. For example, a single local plaquette has overlap with many momenta and can ultimately select a much lower edge than the diagonal coefficient $-11/420$. For the uniform pattern the global low coefficient $-71/420$ follows separately from the [band argument](uniform-band.md).

For the uniform pattern the final gap shift splits into one direct increase and a larger decrease,
$$
-\frac{71}{420}=\frac5{36}-\frac{97}{315}.
$$
The magnetic interaction does not create the original $3\kappa$ gap in this regime. The calculation establishes competition and its observable consequences at fixed spatial spacing. A continuum mechanism would have to explain why an irreducible energy in physical units survives the removal of that spacing.
