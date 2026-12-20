# From a point to the whole state space

[Overview](../crossing.md) · [Lattice bounds](wilson.md) · [Counterexample](rotor.md)

Let a compact group act isometrically on a compact connected boundaryless Riemannian manifold. The product of links with gauge action is our primary example. Fix a smooth, strictly positive, nonconstant invariant $\psi$ with $\int\psi^2 dx=1$. Write

$$
\ell=\log\psi,\quad d=\nabla\ell,\quad G=|d|^2,\quad T=-2\nabla^2\ell,\quad d\rho=\psi^2dx.
$$

We identify symmetric tensors with self-adjoint endomorphisms via the metric. Use smooth real invariant readings modulo constants, choosing the centered representative when a state is needed. The physical vector is $f\psi$. Write

$$
N(f,h)=\int fh\,d\rho,\qquad J(f,h)=\int\langle\nabla f,\nabla h\rangle d\rho,\qquad
B(f,h)=\int\langle T\nabla f,\nabla h\rangle d\rho .
$$

Write $J(f)=J(f,f)$, similarly for the other forms. In the [ground-state representation](../response/vacuum.md) the first energy moment is $\kappa J(f)$ and the explicit vacuum contribution to the second moment is $\mathcal V[f]=\kappa^2 B(f)$. Vanishing of $B(f)$ allows cancellation. The stronger equation $T\nabla f=0$ almost everywhere would imply $B(f,h)=0$ for every reading $h$.

## Slide the maximum

Let $M=\max|d|$ and $\omega=\max\ell-\min\ell$. For any $|s|<M^2/\omega$ maximize

$$
G+s\ell.
$$

At a maximum $x$ comparison with a maximizer of $G$ gives $G(x)\ge M^2-|s|\omega>0$. Differentiating in every direction gives

$$
\boxed{T_x d(x)=s\,d(x).}
$$

The zero at $s=0$ is genuine. It is also one member of a continuous interval of possible eigenvalues as the configuration varies. This requires no continuous selection of maximizing points. The gradient direction is orthogonal to the gauge orbit by invariance. [Lean checks the full vector equation](../../../ym/lean/ym_mass_gap/crossing/peak.lean) using the first directional derivatives of $\ell$ and $G$.

## Put that direction into an invariant function

Fix an interior $s$ and $\epsilon>0$. Put $R=T-sI$. Near the maximizing orbit we have the strict invariant inequality

$$
\epsilon^2 |d|^2-|Rd|^2>0 .
$$

Choose a nonzero smooth invariant cutoff $\eta$ supported there. For example take a smooth function of the positive margin that vanishes below a small positive threshold. Define $f_c=\eta\cos(k\ell)$ and $f_s=\eta\sin(k\ell)$. For either bundle map $A=I,R$, the mixed terms cancel exactly,

$$
|A\nabla f_c|^2+|A\nabla f_s|^2
=|A\nabla\eta|^2+k^2\eta^2|Ad|^2.
$$

Consequently the sum over the two readings of
$\epsilon^2 J(f)-\int |R\nabla f|^2d\rho-N(f)$
is a finite constant plus $k^2$ times the strictly positive integral of $\eta^2(\epsilon^2|d|^2-|Rd|^2)$. For sufficiently large $k$, one reading satisfies

$$
\boxed{\|(T-sI)\nabla f\|_\rho^2+\|f\|_\rho^2<\epsilon^2 J(f).} \tag{1}
$$

Centering decreases the norm term. This is a global estimate on the full residual vector. [Lean verifies the rotation and integral selection](../../../ym/lean/ym_mass_gap/crossing/packets.lean) with the cutoff and its gradient supplied as data.

There are arbitrarily many such readings with disjoint gradient supports. The function $\ell$ has nonzero differential in the patch. Its image contains an interval. Multiply the cutoff by scalar bumps on disjoint subintervals before applying (1). Work with the uncentered readings for orthogonality of their $L^2$ norms and center their linear combinations afterward. The same strict estimate holds on their entire nonzero span since all three quadratic integrals add.

## Which spectrum has zero in it?

Complete the invariant readings modulo constants in the gradient norm. Its isometric gradient image is a closed subspace of vector fields in $L^2(\rho)$. On that image let $A=P T$ where $P$ projects orthogonally onto the image. This is a bounded self-adjoint operator with quadratic form $B$. For $\epsilon=1/j$ use (1) and the finite-dimensional kernel argument below to choose a gradient of norm one orthogonal to all previously chosen gradients. Projection is contractive, so these orthonormal vectors have residual at most $1/j$ for $A-sI$. By [Weyl's criterion](https://web.math.princeton.edu/~js129/PDFs/teaching/MAT520_fall_2025/MAT520_Lecture_Notes.pdf#page=112) and closedness,

$$
[-M^2/\omega,M^2/\omega]\ \subseteq\ \sigma_{\rm ess}(A).
$$

This concerns the **vacuum contribution measured relative to gradient energy**. The Hamiltonian on the same compact lattice has compact resolvent. Its first positive eigenvalue can be strictly positive at the very same time. Indeed the readings in (1) have mean energy greater than $\kappa/\epsilon^2$ after normalizing their state norm.

This argument uses established ideas from [generalized spectra of elliptic operators](https://arxiv.org/abs/2002.00676) and [their higher-dimensional extension](https://arxiv.org/abs/2306.10604). Here the phase $\ell$ itself supplies the invariant direction. The proof stays on the smooth configuration manifold and avoids assuming a smooth orbit space.

## Exact zeros and finite tests

By Cauchy–Schwarz, (1) implies $|B(f)-sJ(f)|<\epsilon J(f)$. Choose $s>0$ and $s<0$ with $\epsilon<|s|$. Each sign is available on an arbitrarily large linear space. If $n$ homogeneous linear conditions are prescribed on centered smooth readings, $n+1$ independent readings of either sign leave a nonzero combination satisfying all conditions.

Let $B(x)<0<B(y)$ in this common kernel. Then

$$
B(x+u y)=B(x)+2uB(x,y)+u^2B(y)
$$

has two simple real roots, one on each side of zero. At either root, $B(x+uy,y)\ne0$. Thus the exact cancellation is visible in a mixed measurement. The [Lean proof](../../../ym/lean/ym_mass_gap/crossing/mix.lean#L75) gives a nonzero reading and a witness to this distinction. Iterating and imposing $N$- and $B$-orthogonality to all previous readings produces an infinite-dimensional linear subspace on which $B$ vanishes identically.

One can also arrange **both exact cancellation and an arbitrarily small full residual relative to gradient norm**. Take disjoint patches for $s=\pm\delta$ with $\epsilon<\delta/2$, using the two strict residual inequalities to separate their supports. On each patch $\|T\nabla f\|_\rho < 3\delta\|\nabla f\|_\rho/2$. This bound survives their linear combinations. The exact zero on their span still has large mean energy.

## Why ordinary state distance misses the cancellation

Given a centered smooth reading $x$ with $B(x)<0$, fix $0<r<M^2/\omega$. Choose $s>r$ inside the interval and $\epsilon<s-r$. By the construction above choose $y$ with $B(y)>rJ(y)$, $N(y)<\epsilon^2 J(y)$ and

$$
N(x,y)=J(x,y)=B(x,y)=0 .
$$

Any extra finite set of linear conditions on $y$ can be included. Put $z=x+\sqrt{-B(x)/B(y)}\,y$. Then

$$
B(z)=0,\quad N(z)\ge N(x),\quad
J(z)\le J(x)+|B(x)|/r,\quad
N(z-x)\le\epsilon^2 |B(x)|/r.
$$

For $B(x)>0$ apply the same proof to $-B$. For $B(x)=0$ take $z=x$. The [exact energy comparison](../../../ym/lean/ym_mass_gap/crossing/mix.lean#L89) uses three orthogonality constraints. Taking $\epsilon\downarrow0$ proves density in the centered invariant $L^2$ space by density of smooth readings. On normalized states, renormalizing $z$ preserves the zero and convergence. There is no corresponding density in gradient norm because $B$ is continuous in that norm.

This distinction disappears after any **fixed positive** Euclidean filtering time. In the physical Hilbert space denote the signed form by $\mathcal V$ and set $P_t=e^{-tH/2}$. The spectral bound $\|H^{1/2}P_t\|^2\le1/(et)$ yields

$$
|\mathcal V[P_t x]-\mathcal V[P_t y]|
\le \frac{\kappa\|T\|_\infty}{et}(\|x\|+\|y\|)\|x-y\|.
$$

Thus every unfiltered vector can be approximated in state norm by exact zeros while its filtered signed response can stay strictly negative. The constant depends on the regulator.

## The original quantum test on exact zeros alone

Let $Z$ be the set of centered physical states $f\psi$ with smooth invariant $f$ and $B(f)=0$. Write $\Delta$ for the bottom of the spectrum of the Hamiltonian on the centered sector. For every fixed $h>0$ the [two-time prediction error](../response/quantum.md) on unit vectors has the same infimum on $Z$ as in the entire centered sector,

$$
\boxed{\displaystyle
\inf_{x\in Z,\ \|x\|=1}\langle x,\tanh(hH)x\rangle
=\tanh(h\Delta).}
$$

The proof is continuity of the quadratic form of a bounded operator, the density just proved, and spectral calculus. For a discrete transfer step the same argument applies to the bounded form $I-e^{-hH}$. The [earlier persistence test](../bending/escape.md) thus has the same variational infimum even if the smooth trial vectors are required to have zero instantaneous vacuum contribution.

[Lean proves the closure step](../../../ym/lean/ym_mass_gap/crossing/density.lean#L58) under explicit assumptions. For every $K>0$ its hypothesis requires two disjoint positive readings for each of $B-KN$ and $-B-KN$. To supply them choose a fixed positive or negative interior $s$ and make $\epsilon$ in (1) small enough that $|s|-\epsilon>K\epsilon^2$. Use **four** disjoint uncentered readings of the chosen sign. In each pair take a nonzero combination with zero mean before combining the pairs. This preserves disjoint supports, including for the state inner product, and supplies the two readings. The [gap theorem](../../../ym/lean/ym_mass_gap/crossing/density.lean#L101) then extends the prediction inequality for every fixed endpoint predictor and invokes the previous continuous semigroup equivalence.

The order of choices matters. Here we may vary the initial reading to approximate any target in state norm. In the [recurrence theorem](wilson.md) we must follow one fixed initial reading throughout its evolution. Nor can we pass a state-norm approximation directly through the unbounded Hamiltonian.

A way to see the tension experimentally is to start with a soft isolated eigenmode $x$ of energy $\lambda<a$. Approximate it by unit vectors $z_j\in Z$ as above. Every fixed positive time gives $P_t z_j\to P_t x$ in the energy norm and
$\mathcal V[P_t z_j]\to e^{-\lambda t}\mathcal V[x]<0$. The signed response stays exactly zero at $t=0$ for every $j$. Taking the two limits in opposite orders gives zero and $\mathcal V[x]$. The gap can therefore be encoded in arbitrarily accurate state approximations while the instantaneous curvature term fails to converge.
