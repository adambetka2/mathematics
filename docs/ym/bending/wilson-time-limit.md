# The continuous-time limit of the SU(2) Wilson calculation

16 December 2026 · [Wilson slabs](../../quantum/wilson-slabs.md) · [Volume-independent Hamiltonian estimate](hamiltonian.md) · [Quantum inverse](../../../quantum/readme.md)

Use the transfer kernel in the parallel Wilson calculation with temporal spacing $h$, $\beta_t=1/h$ and $\beta_s=ch$, where $c\ge0$. Fix the spatial lattice and use its units for time. **The continuum time generator before vacuum subtraction is $H_c=-2\Delta-cW$**, up to a scalar normalization. For $0\le c\le 2b_*=0.05885979\ldots$ the resulting physical rate exceeds $16/5$ for every finite periodic cubic spatial lattice of side $N\ge5$. The constants here are for half-traces, a unit quaternion dot product in the kernel, and radius-two SU(2) in the differential operator.

This note takes the time limit at fixed spatial size first. The semigroup and eigenvalue convergence proof gives no error bound uniform in $N$. The estimates *after* taking the time limit are uniform in $N$. Keeping the spatial lattice spacing fixed is essential.

## 1. Diagonalize one time step without the magnetic term

Divide the per-link kernel $\exp(x\cdot y/h)$ by its Haar integral. This scalar does not change eigenvalue ratios or vacuum-normalized correlations. The convolution is central. On spin $j=n/2$, the character is $\sin((n+1)\theta)/\sin\theta$ and the radial Haar density is $2\sin^2\theta/\pi$. Integration by parts gives multiplier

$$
q_h(n)=I_{n+1}(1/h)/I_1(1/h),\qquad n=0,1,\ldots,
$$

where $I_\nu$ is the modified Bessel function. Indeed integration of the character against the kernel gives $I_n-I_{n+2}=2(n+1)h I_{n+1}$, and the convolution eigenvalue divides by both the representation dimension and $2hI_1$.

The [integral representation](https://dlmf.nist.gov/10.32#E2) shows $0<I_{\nu+1}(z)/I_\nu(z)<1$ for positive $z$ and $\nu\ge0$. The ratio is the mean of $x$ against $e^{zx}(1-x^2)^{\nu-1/2}$ on $[-1,1]$, by differentiation or integration by parts. Thus $q_h$ decreases with $n$. The [fixed-order asymptotic expansion](https://dlmf.nist.gov/10.40#E1) gives

$$
q_h(n)=1-h\,n(n+2)/2+O_n(h^2).
$$

The single-link Casimir is $n(n+2)/4$. Thus the product convolution $Q_h$ over all links has derivative $2\Delta$ on finite sums of matrix coefficients. With $W$ the sum of spatial half-traces, the full transfer is

$$
K_h=B_h Q_h B_h,\qquad B_h=e^{chW/2},\qquad
(K_h-I)/h\ \longrightarrow\ 2\Delta+cW .
$$

This derivative statement is on the stated core, since $Q_h\to I$ strongly, $W$ is a bounded multiplication at fixed $N$ and the two half-weights contribute equally. All operators commute with the gauge projection. Work either on the full product or its gauge-invariant subspace.

## 2. Why high link spins cannot produce an extra low level

An expansion at each fixed spin leaves a potential loophole at spins growing with $1/h$. Put $A_h=(I-K_h)/h$ and let $v=B_h u$. Its Rayleigh quotient on $u$ is

$$
\frac{\langle v,(I-Q_h)v\rangle/h+
\int [(e^{-chW}-1)/h]|v|^2\,dU}
{\int e^{-chW}|v|^2\,dU}. \tag{1}
$$

The potential multiplier converges uniformly to $-cW$ at fixed $N$. If any link label exceeds $M$, the free form multiplier is at least $(1-q_h(M+1))/h$, tending to $(M+1)(M+3)/2$. For normalized sequences with bounded Rayleigh quotient the weight outside the finite collection of representations with all labels at most $M$ is therefore $O_N(M^{-2})$ in the limit superior as $h\downarrow0$.

This gives strong subsequential compactness for bounded-energy vectors by finite-dimensional truncation, since $B_h\to I$ in norm. On each fixed truncation the free form converges. Its nonnegativity lets us pass to a lower bound for the full limiting form by increasing $M$. The potential term converges by (1).

For the upper min–max bound approximate each fixed finite set of low eigenfunctions of $H_c$ in its form norm by finite representation sums. For the lower bound take the same number of orthonormal bottom eigenvectors of $A_h$, extract a common convergent subsequence and apply the form lower bound to every fixed linear combination. The limits remain orthonormal. Gauge projection commutes with representation truncation. This proves convergence of each fixed low eigenvalue and, by simplicity and positivity, convergence of the normalized vacuum vector.

In particular, if $\lambda_0(h),\lambda_1(h)$ are the two largest eigenvalues on the physical space, with multiplicity, then

$$
\boxed{\displaystyle
-\frac1h\log\frac{\lambda_1(h)}{\lambda_0(h)}
\ \longrightarrow\ E_1(H_c)-E_0(H_c).}
$$

For the semigroup, the same compactness argument on any subsequence gives convergence of the low eigenspaces cut at energies in gaps of the discrete limiting spectrum. Indeed any subsequential limit of eigenvectors satisfies the limiting eigenvalue equation by testing against the core, and min–max gives the multiplicities. Above a fixed energy cutoff $R$, the normalized powers with $n h\to t>0$ are bounded by $[(1-hR)/\lambda_0(h)]^n$ for small $h$, since the convolution multipliers are positive. Sending $R$ to infinity proves convergence to $e^{-t(H_c-E_0)}$ at every positive time. In particular finite products with bounded spatial observables and vacuum endpoints converge.

## 3. The excitation remains visible

Apply [the Hamiltonian result](hamiltonian.md) with $\kappa=2$ and $b=c/2$. For $c\le2b_*$, the limiting gap is greater than $16/5$ at every size. For the centered spatial plaquette correlation $C_N(t)$, its equation (8) gives

$$
C_N(t)\ge\tfrac14 e^{-4\pi G_*}\exp(-8e^{4\pi G_*}t)>0,
\qquad
C_N(t)\le e^{-16t/5}C_N(0).
$$

These estimates are simultaneous and volume independent. The unperturbed check $c=0$ gives the exact physical plaquette rate $6$ since four fundamental links each cost $3/2$. Its correlation is $e^{-6t}/4$. The factor of two in the generator is important for this check.

## 4. A subsequential infinite-volume interpretation

One can retain a physical Hilbert space on an infinite **spatial lattice** as follows. On growing tori take a countable dense algebra of smooth local gauge-invariant multiplication operators at rational times, with unit and adjoints. Form words using vacuum-subtracted positive time evolution between operators. Every word vector has norm bounded by the product of the sup norms. Equalities of local functions at sufficiently large sizes are preserved. A diagonal subsequence gives limiting inner products of all rational words. Quotient their positive semidefinite Gram form by its null space and complete. Unit vacuum and contractive self-adjoint positive transfers at rational times pass to this limit, as does their semigroup law.

For clarity, continuity at time zero follows from a uniform energy bound for each fixed word. The vacuum starts at energy zero. A transfer contracts both the norm and the square root of the energy form. For multiplication by a fixed smooth local $F$, the ground-state formula gives

$$
\mathcal E_N(Fv)^{1/2}
\le\|F\|_\infty\mathcal E_N(v)^{1/2}
 +\sqrt2\,\|\nabla F\|_\infty\|v\|,\qquad
\mathcal E_N(v)=\langle v,(H_c-E_0)v\rangle .
$$

The constants are independent of larger volumes. Thus
$\|(I-T_s)v\|^2\le s\mathcal E_N(v)$
provides strong continuity on the dense word space, hence everywhere. The rational transfers extend to all positive times. The inequality
$\langle v,T_t v\rangle-|\langle\Omega,v\rangle|^2
\le e^{-16t/5}(\|v\|^2-|\langle\Omega,v\rangle|^2)$
passes to every limiting word and then the completion. The lower plaquette estimate prevents collapse to the vacuum. This constructs a nontrivial gapped subsequential time evolution in that sector. We have not proved uniqueness of the thermodynamic limit.

The anisotropic time limit leaves the compact spatial link geometry in place. Spatial refinement, the running coupling and a four-dimensional relativistic continuum stress tensor are separate questions. The proof does not interchange the two lattice limits.
