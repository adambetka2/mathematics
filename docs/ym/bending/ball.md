# An Einstein constraint as a measurement of a spectral threshold

[Summary](../bending.md) · [One stress field](normal.md) · [Independent checks](results.md)

## 1. The scalar that remains after bending

Assume a Euclidean reconstruction with the spectral cone, rotation covariance and the stress field in [Normal](normal.md). Use a real, smooth, nonnegative radial spacetime bump $f$ of unit integral supported in radius $a_0$. Set $B=f*\partial_1T^E_{11}$, with the derivative implemented on the test. For $t>2a_0$ let
$$
C(t,z)=\langle B(0) B(t,0,z_2,z_3)\rangle,\quad z=(z_2,z_3),\quad D(t)=C(t,0).
$$

The observable is even under time reflection. The derivative removes all constant phase expectations. The radial smearing preserves the positive support because its Fourier–Laplace transform on the forward cone is strictly positive, by the moment argument in [Width](../recovery/width.md). We assume a nonzero signal. The key simplification is **exact** at any separated time,
$$
C(t,z)=D(\sqrt{t^2+|z|^2}),\qquad D(t)=\int e^{-tE}\,d\mu(E),\qquad d\mu\ge0. \tag{1}
$$
Rotations of the three coordinates $0,2,3$ leave every index of $B$ fixed. Reflection positivity and the spectral representation give the second identity. The measure can have infinite total mass, with the displayed Laplace integral finite in the indicated range. Its lower edge is $\Gamma$ from (3) of [Normal](normal.md). The same formula holds in a positive mixture, with the essential infimum of the component edges.

Write $M(t)=-D'(t)/D(t)$. Exponential tilting makes this the mean energy and $M'(t)$ minus the variance. In particular $M(t)\downarrow\Gamma$. To see the limit, fix $\eta>0$. The part above $\Gamma+\eta$ is exponentially suppressed relative to that below $\Gamma+\eta/2$, including the first moment by using any earlier finite time. This proof includes $\Gamma=0$, a continuous threshold and arbitrarily small overlaps.

## 2. Compose two operators from the geometry work

In spatial variables $\xi=(\xi_1,z)\in\mathbb R^3$, the [flat linearized Einstein Hamiltonian constraint](../../../constraints/lean/gromov/physics/einstein/flat_correction/operator.lean#L390) is
$$
\mathcal L h=\partial_i\partial_jh_{ij}-\Delta\operatorname{tr}h.
$$
Restrict [the helix variation](normal.md) to a spatial slice. The substitution $h=w\,e_1\otimes e_1$ gives
$$
\boxed{\mathcal L\left(L_X\left(-\frac{w n}{2\kappa}\right)\right)
=\partial_1^2w-\Delta w=-\Delta_z w.} \tag{2}
$$
Thus the two directions left by the constraint are exactly those in which the quantum observable transforms as a scalar. The extra coordinate $\xi_1$ is integrated over the auxiliary three-ball. We only move the detector in the transverse plane.

For a concrete unit-ball experiment choose
$$
w=(1-|\xi|^2)_+^2,\quad h=w\, e_1\otimes e_1,\quad
q=\mathcal Lh=8(1-\xi_1^2-2|z|^2),\quad
a=-z\cdot\nabla_z w=4|z|^2(1-|\xi|^2)
$$
inside the ball, extended by zero. The value and first derivatives of $w$ vanish at the boundary, so $h\in H^2_0$ and the extension creates no surface distribution. The equation holds weakly. A smooth profile supported strictly inside the ball can equally be used. The fixed source $q$ is orthogonal to $1,\xi_1,\xi_2,\xi_3$ by integration by parts. The momentum source is zero.

This is precisely the admissible subspace of our [flat solver](../../../constraints/lean/gromov/physics/einstein/flat_correction/solver.lean#L130). Its projection [uses dual bumps](../../../constraints/lean/gromov/physics/einstein/flat_correction/projection.lean#L528), so $\operatorname{projH}q=0$. Hence $\mathcal L S_Hq=q$ and
$$
h=S_Hq+(I-S_H\mathcal L)h,\qquad
\mathcal L(I-S_H\mathcal L)h=0.
$$
In this formula restrict $\mathcal Lh$ to the ball before applying $S_H$. This is the earlier separation between a prescribed change and invisible freedom. Every compact correction producing $q$ gives the same measurement below. Only the explicitly displayed $h$ is asserted to be in the given normal row. The argument uses the linear constraint as an operator on a spatial test. It imposes no Einstein dynamics on the field theory.

## 3. A compact measurement and its exact bounds

Fix a physical length $b>0$. At each time $t$ set
$$
r_t(z)=\sqrt{t^2+bt|z|^2},\qquad F_t(\xi)=C(t,\sqrt{bt}\,z).
$$
All integrals below use Lebesgue measure on the Euclidean unit three-ball. Define
$$
\boxed{\displaystyle
A_b(t)=\frac{\int q F_t}{b\int a\,(t/r_t)\,F_t}.} \tag{3}
$$
The denominator is positive. Integrating (2) by parts in $z$ and using (1) gives
$$
\int q F_t
=\int\nabla_z w\cdot\nabla_z F_t
=b\int a\,\frac{t}{r_t}\,D(r_t)\,M(r_t).
$$
Therefore (3) is a positive weighted average of the mean energies over a time interval of length at most $b/2$. In particular
$$
\boxed{\Gamma\le M(\sqrt{t^2+bt})\le A_b(t)\le M(t),\qquad
\lim_{t\to\infty}A_b(t)=\Gamma.} \tag{4}
$$
The same derivation works for any nonzero profile in $H^2_0$ with $-z\cdot\nabla_z w\ge0$ and positive integral of that weight. A finite reading gives an **upper** bound. A fixed positive lower bound surviving at arbitrarily late times gives a lower bound on $\Gamma$ because the limit exists.

For numerical evaluation integrate out $\xi_1$ and the angle. With $u=|z|^2$, $r=\sqrt{t^2+btu}$ the common factor $16\pi/3$ cancels,
$$
A_b(t)=
\frac{\int_0^1(2-5u)\sqrt{1-u}\,D(r)\,du}
{b\int_0^1u(1-u)^{3/2}(t/r)D(r)\,du}.
$$
The numerator has zero integral against a constant. For stability one can subtract $D(t)$ before integrating it. Equivalently, integrate by parts using $2[u(1-u)^{3/2}]'=(2-5u)\sqrt{1-u}$. Every quantity is a two-point function of the same single stress label. The unknown overall normalization cancels. Relative error in the late signal still matters.

## 4. How this changes the proposed trial

Under the [Ward hypotheses](../recovery/ward.md) the exact remaining inequality in this channel is
$$
\int qF_t\ \ge\ c b\int a(t/r_t)F_t \qquad(c>0)
$$
along unbounded physical times after both cutoff limits. It implies $m\ge c/2$ in a single phase, or in almost every component of a positive mixture under the phase hypotheses. For a finite cutoff one can sample the two transverse translates of the same renormalized label with the indicated weights. Use the fixed physical $t$ continuum and volume limits before increasing $t$. The finite lattice has no continuous rotation symmetry.

There is an alternative with a nonnegative numerator already in the reflected Hilbert space. Choose $w(\xi)=\zeta(\xi_1)(\psi*\widetilde\psi)(z)$ where $\zeta\ge0$ is smooth with unit integral, $\psi$ is a smooth nonnegative radially decreasing transverse bump and $\widetilde\psi(z)=\psi(-z)$. Use small enough supports for their product to lie in the ball. The convolution is radially decreasing, as can be seen by superposing overlaps of disks. For $X_t$ the reflected state at time $t/2$ and $U$ spatial translation,
$$
\int qF_t=\sum_{i=2,3}\left\|\int(\partial_i\psi)(z)U(\sqrt{bt}\,z)X_t\,d^2z\right\|^2 .
$$
This follows by expanding the squares and integrating by parts. A finite sum of translated operators and its autocorrelation give the discrete counterpart exactly. A lower bound on one squared overlap of one such differentiated average with a normalized trial state suffices if measured against the denominator of (3). [The trial calculation](trial.md) gives an explicit choice and an independent projection test.
