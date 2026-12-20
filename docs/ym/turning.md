# When the free direction moves

16 December 2026 · [Earlier cancellations](crossing.md) · [Wilson calculation](turning/wilson.md) · [Lean statements](../../ym/lean/ym_mass_gap/turning/statement_audit.lean) · [Verification targets](../../checks/targets.tsv)

Suppose an excitation is free to align with a direction that fluctuates quantum mechanically. It can follow that direction at a kinetic cost or stay fixed at an interaction cost. Can a superposition, or many particles together, avoid both?

Here is an exactly solvable example. It separates the hypothesis from a difficulty with the earlier signed curvature. A zero of an indefinite expectation can arise by cancellation between positive and negative readings. The kernel of a positive operator has a stronger meaning. Below we have two positive operators with different kernels. The earlier calculation did not establish that the pure Yang–Mills Hamiltonian takes this form.

## One dynamical direction

Take a rotor $n\in S^2$ with normalized area measure and bosons with three internal components transforming as the adjoint of $SU(2)$. In the sector with $k$ bosons take

$$
H_k=B(-\Delta_{S^2})+\sum_{j=1}^k\left[|p_j|+g(I-nn^\top)_j\right],\qquad B,g>0.
$$

Here $|p|$ is optional free massless dispersion on a periodic spatial box. One may keep just its zero mode. The full Hilbert space is the direct sum over $k$ with Bose symmetry on combined internal and spatial labels. Take the singlet sector for **simultaneous global** internal rotations. Thus an allowed amplitude satisfies $F(Rn)=R^{\otimes k}F(n)$ with the spatial arguments suppressed. The unique singlet vacuum at $k=0$ is constant over the sphere.

Each term is positive. At each fixed $n$, the interaction costs exactly zero for any number of bosons aligned with $n$. The rotor energy vanishes for amplitudes independent of $n$. Neither part alone gives a positive floor above this vacuum. For the full system the exact excitation threshold is

$$
\boxed{\displaystyle
\Delta=\min\left\{2B,\;3B+g-\sqrt{(3B-g)^2+4Bg}\right\}>0.}
$$

The result holds for every periodic box. Taking continuous spatial momenta gives the same infimum since all momenta can approach zero. This toy uses one shared rotor, an imposed number-conserving coupling, a global singlet constraint and two input energy scales. It is not a local relativistic gauge theory and does not derive the scales themselves.

## Why adding particles cannot defeat the bound

Use the even and odd parts under $n\mapsto -n$, a symmetry of the energy. The [spherical harmonics](https://webhome.phy.duke.edu/~palmer/Phy318/S09/handouts/SphericalHarmonics.pdf) have eigenvalues $l(l+1)$ for $-\Delta$ and parity $(-1)^l$. Thus the odd part costs at least $2B$. The state $F(n)=n$ with one zero-momentum boson attains it.

On the even part let $P$ project onto the constant angular harmonic. Let $Q$ project pointwise onto the internal line $n^{\otimes k}$, keeping all spatial labels. It preserves rotational equivariance and parity. Rotations around $n$ act with weights $0,1,-1$ on a triplet. A singlet amplitude evaluated at $n$ must have total weight zero. Any component outside the aligned line has at least one $+1$ and one $-1$ label. Thus, for the even part $x$,

$$
\langle x,H_k x\rangle\ge6B\|(I-P)x\|^2+2g\|(I-Q)x\|^2.
$$

The angular coefficient of $Qx$ along $n^{\otimes k}$ is independent of $n$ by equivariance. For odd $k$ the projection of an even amplitude therefore vanishes. For even $k\ge2$,

$$
\left\|\int n^{\otimes k}dn\right\|^2
=\iint(n\cdot m)^k\,dn\,dm
=\frac12\int_{-1}^1 u^kdu=\frac1{k+1}\le\frac13 .
$$

This proves $3|\langle Px,Qx\rangle|^2\le\|Px\|^2\|Qx\|^2$ uniformly in particle number. It also works with arbitrary spectator labels. Use an arbitrary unsymmetrized spin tensor for the lower bound. Restricting to bosons preserves it.

For clarity, set $a=6B$, $b=2g$ and let $d$ be the smaller root of $(a-d)(b-d)=ab/3$. It lies strictly between zero and $\min(a,b)$. By the overlap bound and the arithmetic-geometric mean inequality,

$$
2ab\,\mathrm{Re}\langle Px,Qx\rangle
\le a(b-d)\|Px\|^2+b(a-d)\|Qx\|^2.
$$

Expand $\|(a+b-d)x-aPx-bQx\|^2\ge0$ to obtain the asserted lower bound $d\|x\|^2$ on the even part. This is a [two-projection calculation](https://link.springer.com/article/10.1007/s13373-018-0118-0). [Lean verifies the Hilbert-space inequality](../../ym/lean/ym_mass_gap/turning/angle.lean#L28) and [the even and odd comparison](../../ym/lean/ym_mass_gap/turning/rotor.lean#L68).

## The lightest state switches

For two bosons use the orthonormal internal tensors $nn^\top$ and $(I-nn^\top)/\sqrt2$. Their span contains a constant tensor and a traceless degree-two tensor. At zero momentum the Hamiltonian on the span is exactly

$$
\begin{pmatrix}
4B & -2\sqrt2 B\\
-2\sqrt2 B & 2B+2g
\end{pmatrix}.
$$

The trace is $6B+2g$ and the determinant is $8Bg$. Its smaller eigenvalue is $d$ above. The two basis states are symmetric, so the lower bound is attained in the physical toy sector. [Lean checks the eigenvector](../../ym/lean/ym_mass_gap/turning/rotor.lean#L79) and [the switch](../../ym/lean/ym_mass_gap/turning/rotor.lean#L41).

* For $g<2B$ the pair is cheaper. As $g/B\to0$, $\Delta\sim4g/3$.
* For $g>2B$ the single aligned excitation is cheaper. Increasing the penalty further leaves the threshold at $2B$.
* At $g=2B$ both realize the threshold $2B$. At $B=g=1$ the pair gives $4-2\sqrt2$.

## Checks and precedents

With the rotor axis fixed to the north pole in a rotating frame, the angular Hamiltonian reduces to $B\,\mathbf J_{\rm tot}^2+g\sum_j (J_j^z)^2$ on the total magnetic-weight-zero subspace. This follows by differentiating equivariance about all three axes and summing squares. The positive kinetic coefficient is essential. The rotor in its stationary ground state has no prescribed classical motion.

For the single spatial mode this is a familiar spin-one Hamiltonian with a quadratic Zeeman term. Compare [Barnett et al.](https://arxiv.org/abs/1003.2634) and [their rotor treatment](https://arxiv.org/abs/1011.3517). We make no priority claim. The comparison here holds the coefficients fixed across particle numbers. The [independent numerical check](../../ym/experiments/turning/rotor.py) constructs all weight-zero words through six particles, including nonsymmetric tensors, and diagonalizes the magnetic-weight-zero matrix directly. See the [outputs](../../ym/data/turning/rotor.txt). The angular decomposition and physical identifications above are paper arguments.
