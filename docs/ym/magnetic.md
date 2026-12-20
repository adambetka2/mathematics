# Measuring the vacuum response with the magnetic force

[Vacuum mechanism](vacuum.md) · [Lean calculation](../../ym/lean/ym_mass_gap/vacuum/magnetic.lean) · [Link geometry and continuum implication](../../ym/lean/ym_mass_gap/vacuum/frame.lean)

**Question.** How much of the signed vacuum contribution can we recover without knowing the derivatives of the vacuum wavefunction? We can bound it using the magnetic force and its derivatives at one time. Whether that bound suffices on the refining Wilson lattice is open.

## What goes in

Use electric units at a fixed regulator. Let $X_i$ run over an orthonormal frame of link rotations, with $i$ specifying a link and color. Write $D f=(X_i f)_i$, $\Delta=\sum_i X_i^2$, and use brackets for expectation against $\rho=\psi^2\,dU$. For $\ell=\log\psi$ we assume

$$
\Delta\ell+|D\ell|^2=V-E_0,\qquad
\langle X_i f\rangle=-2\langle(X_i\ell) f\rangle .
$$

The [observable algebra](../../ym/lean/ym_mass_gap/vacuum/magnetic.lean) has a positive normalized expectation and real derivations commuting with $\Delta$. The derivations can fail to commute with one another. Put

$$
H=-\Delta-2D\ell\cdot D,\quad g_i=X_i\ell,\quad F_i=-X_iV .
$$

The product rule for $\Delta$ and the commutator with $X_i$ give

$$
Hg_i=F_i,\quad
\langle Dg_i\cdot Du\rangle=\langle F_i u\rangle,\quad
C_i:=\langle |Dg_i|^2\rangle=-\tfrac12\langle X_i F_i\rangle.
$$

The second identity holds for any test $u$. No estimate on an inverse in the neutral sector is involved. For the Wilson potential $V=b\sum_p(1-w_p)$ and a link occurring once in each incident plaquette, the radius-two convention gives $X_i^2w_p=-w_p/4$ on incident faces. Thus $C_i=(b/8)\sum_{p\ni e}\langle w_p\rangle$ for a single color. The theorem `wilson_contact` records the hypotheses on the force and the generator.

## How much can the vacuum cancel?

For the same real, filtered probe $f$ set $v_i=X_i f$, $T_i=v_i Df$ and $K_i=\langle|Dv_i|^2\rangle$. Write $(U,W)=\langle U\cdot W\rangle$ for fields of components in the frame and $\|U\|^2=(U,U)$. Lean derives

$$
\langle (Hf)^2\rangle=\sum_i (K_i-2(Dg_i,T_i)).
$$

For the three cyclic brackets on each link and commuting different links, the ordered derivatives in $\sum_i K_i$ split into the squared symmetric Hessian and $\langle |Df|^2\rangle/2$. This gives the curvature coefficient in the [original balance](vacuum.md). The sign of the mixed term stays free.

For any $a>0$ and trial observable $u$, completing a square gives the exact identity

$$
\begin{aligned}
K_i-2(Dg_i,T_i)
={}& K_i+2\langle F_i u\rangle-a C_i
       -\frac{\|T_i+Du\|^2}{a}\\
&+\frac{\|aDg_i-T_i-Du\|^2}{a}.
\end{aligned}
$$

The first line is a lower bound. All its quantities use the ground-state law without derivatives of its density. The last square gives the price of using the trial. Allowing $u$ to use the unknown score $g_i$ would obscure the actual difficulty.

## A test with a fixed set of observables

Use $u=rF_i$ and optimize in $r$ and $a$. Suppress the index and set

$$
P=\langle F_i^2\rangle,\quad J=\|DF_i\|^2,\quad
L=(DF_i,T_i),\quad Q=\|T_i\|^2.
$$

For $J>0$ the two nonnegative determinants are $Z=JC_i-P^2$ and $Y=JQ-L^2$. The [proved bound](../../ym/lean/ym_mass_gap/vacuum/magnetic.lean) is

$$
(Dg_i,T_i)\le U_i:=\frac{PL+\sqrt{ZY}}{J},\qquad
\mathcal F(f):=\sum_i(K_i-2U_i)\le\langle(Hf)^2\rangle .
$$

The known projection onto $DF_i$ contributes the signed term $PL/J$. The square root is the largest possible contribution from the two remaining components given their lengths. If either determinant vanishes the comparison is exact. When both are large, the estimate may be useless. A negative $\mathcal F$ rejects this particular estimate at that reading. It does not imply a negative energy.

## What would prove a gap

The physical Hamiltonian in the transformed variables is $\kappa H$. Take the probe at half the physical separation. From the weak heat equation tested against fixed observables and the overlap law at two positive times, `Run.first` and `Run.second_moment` derive

$$
-D'(t)=\kappa\langle |Df|^2\rangle,\qquad D''(t)=\kappa^2\langle(Hf)^2\rangle .
$$

Here $D(t)$ denotes the return amplitude. The filtered state is unnormalized. For a common $\delta>0$, every nonzero centered probe in a total family and every $r<\delta$, the sufficient test is

$$
\kappa_n\,\mathcal F_n(f)\ \ge\ r\,\langle |D f|^2\rangle_n
$$

at arbitrarily late fixed $t$ and, for each such $t$, arbitrarily fine cutoffs with positive stiffness in every tested component. With the common regulators and separated convergence, [`Final.from_magnetic`](../../ym/lean/ym_mass_gap/vacuum/frame.lean) gives $m\ge\delta$ for the supplied theory.

**Open inputs.** We need the actual compact-group realization of the algebra, the vacuum and its filtered probes, their match to the continuum fields, and the inequality above. In particular we have no uniform control of the two residuals across links and scales. The spectral conclusion uses the entire neutral family. The charged equation alone never supplies it.

## A control that breaks the simplest estimate

[Reproduce the calculation](../../ym/experiments/self-rotor/magnetic.py) · [Numbers](../../ym/data/self-rotor/magnetic.txt)

Take one isolated SU(2) Wilson square with electric energies $n(n+2)$ and potential $-bx$, where $x$ is the half-trace. The normalized first excitation divided by the positive ground state gives $f$. In the character basis, multiplication by $x$ has off-diagonal entries $1/2$. We diagonalize the resulting tridiagonal matrix and check the contact identity, the Dirichlet energy and the full signed balance against the eigenvalues. We compare 40 and 64 modes, using 128 and 256 quadrature points respectively.

Now take $N$ independent squares and the normalized sum $N^{-1/2}\sum_j f_j$. The first gap stays fixed. Set $M=\langle |Df|^2\rangle$ on one copy. In the summed bound the tensor norm $Q$ becomes $Q+(N-1)M^2$. The new terms are ordered pairs of derivatives on distinct copies. The actual vacuum Hessian has zero entries there. The estimate pays for them anyway.

For more trials we project onto gradients of $U_k(x)X_i x$ for $0\le k<r$, with $U_k$ the Chebyshev polynomials of the second kind. With $G$ their Gram matrix, $d$ the vector of force pairings and $l$ the pairings with $T$, the projected term is $d^\top G^{-1}l$. The squared residuals become $C-d^\top G^{-1}d$ and $Q+(N-1)M^2-l^\top G^{-1}l$. The numerical experiment uses this finite-dimensional extension. At any fixed rank with positive first residual, the resulting bound eventually becomes negative as $N$ grows.

At $b=4$, in electric units, the reference gap is about $4.392972$.

| Copies | One trial | Two trials | Six trials |
|---:|---:|---:|---:|
| 1 | 3.398717 | 4.225615 | 4.392383 |
| 256 | −3.003229 | 2.700166 | 4.382946 |
| 4096 | −23.942311 | −2.206746 | 4.352888 |

These are floating-point checks. Independent squares omit the shared links of a physical spatial lattice. The failure concerns this delocalized detector and this estimate. A total family can use other probes. The diagnostic suggests controlling the spatial structure of $Dg_i$ before taking a norm of the entire probe tensor.
