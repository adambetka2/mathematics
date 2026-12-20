# Can the rotor succeed while a singlet freezes?

[Mechanism](../self-rotor.md) · [Heat bound](excursions.md) · [Lean comparison](../../../ym/lean/ym_mass_gap/self_rotor/control.lean) · [Independent check](../../../ym/experiments/self-rotor/square.py) · [Output](../../../ym/data/self-rotor/square.txt)

**Yes, in a nearby gauge Hamiltonian.** This control changes the spatial potential while keeping the radius-two $SU(2)$ links, electric Laplacian and the full gauge-invariant Hilbert space. It is not a counterexample to the four-dimensional Yang–Mills conjecture.

## Keep the rotor, change one symmetry

On the entire cubic lattice consider

$$
K=-\Delta+G^2\sum_p(1-w_p^2)-E_0,\qquad
w_p=\tfrac12\operatorname{Tr}U_p .
$$

Write $F_i=-X_i(G^2\sum v_p)$ for the force. The color bound, force commutator, singlet divergence formula and [defect estimates](excursions.md) apply. The spatial potential does not distinguish the two central holonomies. This is the familiar center blindness of [adjoint plaquette actions](https://arxiv.org/abs/hep-lat/0405004), since $\chi_{\rm ad}=4w^2-1$. We keep a continuous-time kinetic operator on $SU(2)$ and do **not** quotient the Hilbert space by independent link flips. In an $SO(3)$ link theory the test below would not even be an observable.

For a fixed elementary face set $f=\max(-1,\min(1,2w_p))$. This is an ordinary, local gauge singlet even under the global electric flux seams. Multiplication of any incident link by $-I$ commutes with the Hamiltonian and reverses $f$. The unique positive ground state $\Psi$ is fixed, so $\langle f\rangle=0$. Because $f$ is Lipschitz the form computation needs no second derivative.

The event $|w_p|\le1/2$ costs $v_p\ge3/4$. Equation (4) of the heat bound applied to the stationary state gives it probability at most $\eta=\exp(2C-3G/8)$. Elsewhere $f^2=1$ and the gradient vanishes. The four link derivatives of $w_p$ have total squared norm $1-w_p^2$. Therefore

$$
\|f\Psi\|^2\ge 1-\eta,\qquad
\langle f\Psi,Kf\Psi\rangle_{\rm form}\le4\eta .
$$

The physical Rayleigh quotient is at most $8\kappa\eta$ once $\eta\le1/2$. For fixed physical $\tau>0$, spectral positivity and $1-e^{-x}\le x$ give

$$
1-(1+4\kappa\tau)\eta\le
\langle f\Psi,e^{-\kappa\tau K} f\Psi\rangle\le1 .
$$

Along $G\to\infty$ with $\kappa\to\infty$ and $\kappa\le e^{G/4}$, this tends to **one**. For example take $\kappa=e^{G/4}$, for which the force prefactors grow only logarithmically in $\kappa$. The individual adjoint propagators decay at least as fast as $e^{-\kappa\tau/3}$. Thus the integrated connected four-point term in the [bounded reading construction](force.md) tends to one as well on this example. There is no common positive drop for these correlations. For the entire range $\kappa\le e^{G/4}$ the persistence estimate stands independently of whether the polynomial prefactor condition for that construction holds.

Distinct face signs have zero cross-correlation at **every** time by flipping a link of one face outside the other. Every sign pattern made from a finite set of faces has a definite character of the independent link-flip group. The sign states on different faces furnish mutually orthogonal trial vectors with zero cross energy. Any normalized superposition obeys the same Rayleigh bound, even after imposing nonzero spatial momenta. Hence merely excluding seven topological sectors or a few exceptional momenta would miss the failure of this action. This frozen local behavior has no demonstrated relativistic vacuum limit. For example, an unsuppressed exactly zero-energy centered mode would violate uniqueness of the continuum vacuum.

## What changes in Wilson theory

For $v_p=1-w_p$ the event $w_p\le1/2$ costs at least $1/2$. For electric times $s\ge1/G$,

$$
\|(f-1)e^{-sK}\|\le2 e^{C-G/8},
\qquad \operatorname{Var}_{\Psi^2} f\le4 e^{2C-G/4}.
$$

The same **unnormalized** sign becomes constant. In fact [the normalized estimate](rare.md) excludes low spectral weight even after dividing this centered sign by its standard deviation. A collective reading supported on many faces remains a separate problem. The [small-cube calculation](../bending/patch-cost.md) and [balanced-sign test](../bending/balanced-signs.md) give complementary restrictions. In particular our sign is not a viable source of a nonzero, bounded physical signal in Wilson theory.

## Check with a square

The script diagonalizes a **single** square of four links, with no spatial continuum extrapolation. Averaging at the other three vertices leaves a holonomy in $SU(2)$. The kinetic operator is $-4\Delta$, the sum of the four same-size link operators. At the base vertex conjugation decomposes into singlet and triplet angular channels. For class functions of the quaternion angle $\theta$, the orthonormal basis is $\sin((n+1)\theta)/\sin\theta$. The triplet radial functions are proportional to $\sin\theta\,C^{(2)}_{n-1}(\cos\theta)$, $n\ge1$. Both channels have kinetic eigenvalues $n(n+2)$. Differentiation on one outgoing link maps the singlet into an adjoint vector with coefficient $-\sqrt{n(n+2)}/2$. Multiplication by $Xw$ uses the adjacent-level coefficients $-\sqrt{(n+3)/(n+1)}/4$ and $\sqrt{(n-1)/(n+1)}/4$.

We form force matrices by multiplication independently of the Hamiltonian commutator. We test the time integral using the exact integral of each pair of exponentials. The energies of a four-link square sum to the full Hamiltonian, so the off-diagonal matrix elements of the symmetric link share must vanish in the singlet energy basis. The oriented exchange is tested against the time derivative of the face energy. The two crossed pairings use rotational invariance, which gives one third of the traced two-point function for each component. The printed fourth cumulant is the difference of the integrated centered signal and those two terms. At finite separation the truncated answer need not increase monotonically to the original signal.

At $G=12$ the two-minimum square has first singlet splitting about $1.17\,10^{-6}$ and triplet cost about $22.90$ in the same units. The corresponding Wilson numbers are $32.65$ and $17.25$. The numerical test uses 64 and 96 singlet modes. It checks signs and factors. The large-volume argument above uses the analytic energy and reflection estimates.
