# What self-interaction lifts in a periodic box

16 December 2026 · [Question](../rigidity.md) · [Matrix estimate](matrix-valley.md) · [Gauge derivatives](gauss-cost.md) · [Growing boxes](growing-box.md) · [Measurement limits](local-visibility.md) · [Checks](weak-box.md)

**Proposed paper proof, for review.** Keep every spatial link of the continuous-time cubic SU(2) Hamiltonian. At fixed side $N$ and sufficiently weak bare coupling, the first excitation in the vacuum's electric-flux sector costs order $\kappa b^{1/3}/N$. Yet there are seven other gauge-invariant states with excitation energies at most $C_N\kappa\exp(-c_N b^{1/4})$. A measurement built from contractible loops cannot create them from the vacuum.

The same interaction does two things. It makes classically flat changes of a commuting field costly because the transverse quantum fluctuations must narrow. It also concentrates the wavefunction around **eight** symmetry-related regions. Changing the relative signs between those regions costs very little. Both effects enter the [vacuum deformation identity](vacuum-geometry.md). The identity alone predicts neither one.

This is a fixed spatial lattice, with a continuous group on every link and no spin truncation. We first fix $N$. The [quantitative extension](growing-box.md) tracks the errors when $N$ also grows, under the restrictive condition $N^{84}/\sqrt b\to0$. Neither limit controls large volumes at fixed coupling.

## Statement and units

Take $N\ge5$, $M=N^3$, unit lengths for the generators $-i\sigma_a/2$ and one half-trace $P_p$ per unoriented plaquette. Add a constant to the [earlier Hamiltonian](self-interaction.md) and set
$$
H_b/\kappa=-\Delta+bV,\qquad V=\sum_p(1-P_p),\qquad
h=b^{-1/2},\qquad P_h=-h^2\Delta+V=h^2H_b/\kappa .
$$
Each of the three operations multiplying the links crossing a periodic seam in one direction by $-I$ commutes with the Hamiltonian and with vertex gauge transformations. The characters $\chi$ of this $(\mathbb Z/2)^3$ label electric flux. We always impose vertex gauge invariance. Write $E_{\chi,j}$ for the eigenvalues of $H_b$ in that sector, counting multiplicities from zero, and $+$ for the trivial character. The unique positive ground state belongs to $+$.

Let $\mu_j$ be the eigenvalues, in the simultaneous color singlet space, of
$$
K=\tfrac12\left(-\Delta_X+\sum_{i<j}|X_i\times X_j|^2\right),
\qquad X_i\in\mathbb R^3 .
$$
Its compact resolvent and a conservative bound $\mu_1-\mu_0>0.2535$ are derived in [Matrix valley](matrix-valley.md). Simplicity and positivity of the ground state alone suffice for a strictly positive coefficient.

For each fixed $j,N$ the claim is
$$
\boxed{\frac{E_{\chi,j}}{\kappa}
=\sqrt b\,e_N+\frac{b^{1/3}}{N}\mu_j+O_{N,j}(b^{1/4}),\qquad
0<\frac{E_{\chi,0}-E_{+,0}}{\kappa}\le C_N e^{-c_N b^{1/4}}\quad(\chi\ne+).} \tag{1}
$$
In particular the scaled **neutral** gap tends to $\mu_1-\mu_0$. The **full** gauge-invariant gap in units of $\kappa$ goes to zero. Equation (1) gives an upper bound on the splitting, without claiming its prefactor or a matching lower bound. Section 6 identifies contractible measurements of the limiting neutral excitations.

The physical picture is classical in the literature. See [Lüscher on low levels in a periodic box](https://doi.org/10.1016/0550-3213(83)90436-4), [van Baal on the eight regions](https://cds.cern.ch/record/182683/files/198712340.pdf#page=2), [van Baal and Koller on flux tunnelling](https://doi.org/10.1016/0003-4916(87)90032-7) and [Lüscher's lectures, §4](https://luscher.web.cern.ch/luscher/lectures/LesHouches88.pdf#page=62). Here we derive the comparison directly for the finite link Hamiltonian, with the normalization above. We make no priority claim. No continuum effective action or tunnelling formula is assumed.

## 1. Quantum cost along the flat configurations

$V=0$ exactly on flat connections. Transport from a basepoint on the covering lattice makes all contractible holonomies trivial. The three generators of the torus then give commuting holonomies, up to simultaneous conjugation. Conversely these determine the flat connection up to vertex gauge. Diagonalize the holonomies and take commuting $N$th roots to give constant links. Write $\phi_i\in[-\pi,\pi]$ for the adjoint rotation angles. All three vanish exactly at the eight central gauge orbits, according to the signs of the fundamental holonomies.

At a flat connection the quadratic potential is $\|d_A a\|^2/8$ for an infinitesimal link field $a$. Indeed a small plaquette with log vector $u$ costs $1-\cos(|u|/2)$. In the neutral and two complex charged color lines the forward differences have symbols $D_i=e^{i(2\pi k_i+\theta_i)/N}-1$ for $\theta=0,\phi,-\phi$ up to a momentum relabelling. The curl $a\mapsto D\wedge a$ has squared singular values $|D|^2,|D|^2,0$. Complexification counts the real multiplicities. Put
$$
\lambda_k(\theta)=4\sum_i\sin^2\frac{2\pi k_i+\theta_i}{2N},\quad
S_N(\theta)=\sum_{k\bmod N}\sqrt{\lambda_k(\theta)},\quad
e(\phi)=\frac{2}{\sqrt8}\,[S_N(0)+2S_N(\phi)],\quad e_N=e(0).
$$
A positive quadratic mode $-h^2\partial^2+q x^2$ costs $h\sqrt q$. Thus the sum of transverse oscillator ground energies is $h e(\phi)$, including only nonzero modes.

There is a useful **uniform** estimate for this one part of the proof,
$$
\boxed{e(\phi)-e_N\ge \frac{\min(1,|\phi|)}{2\sqrt\pi\,N}.} \tag{2}
$$
To prove it set $Z_t(\theta)=\sum_k e^{-t\lambda_k(\theta)}$. Expanding the heat kernel as $e^{-6t}$ times the exponential of the twisted nearest-neighbor adjacency matrix gives a sum over closed walks. A winding $w$ contributes a phase $e^{i w\cdot\theta}$ with a nonnegative weight. Pair reversed walks to get $Z_t(0)\ge Z_t(\theta)$. The square-root integral is
$$
S_N(\phi)-S_N(0)=\frac1{2\sqrt\pi}\int_0^\infty
 [Z_t(0)-Z_t(\phi)]\,t^{-3/2}\,dt .
$$
For $r=|\phi|>0$ take $T=2N^2/\min(1,r)^2$. Choose representatives with $|2\pi k_i+\phi_i|\le\pi N$, retaining zero. The sine chord gives $\lambda_0\ge4r^2/(\pi^2 N^2)$ and $\lambda_k\ge4|k|^2/N^2$ for $k\ne0$. At $t\ge T$,
$$
Z_t(\phi)\le e^{-8/\pi^2}+\left(1+\frac{2}{e^8-1}\right)^3-1<\tfrac12,
\qquad Z_t(0)\ge1 .
$$
Integrate just this tail and multiply by $4/\sqrt8$ to get (2). In an abelian theory the adjoint twist is trivial. The two shifted sums responsible for this cost disappear.

**Excluding the exterior.** Outside any fixed open neighborhoods of the eight central orbits, compactly supported tests satisfy $P_h\ge h(e_N+\epsilon)$ in form sense for all small $h$, with $\epsilon>0$ depending on the neighborhoods and $N$. At points with $V>0$ use the potential. At another flat point choose orthonormal coordinates in the positive Hessian directions $y$ and the remaining directions $z$. The positive block stays positive in a small patch. At fixed $z$ solve $\partial_y V=0$ by the implicit function theorem. Taylor expansion about that center gives a lower quadratic bound with coefficients arbitrarily close to the positive ones at the point, since the minimum value is nonnegative. Compare the metric and density with their values at the point, drop the other kinetic directions, and apply the oscillator bound in $y$. By (2) the patch can be chosen to keep a strict margin above $he_N$. A fixed finite partition with $\sum\chi_i^2=1$ costs only $h^2\sum |\nabla\chi_i|^2$ by the product rule (IMS localization). This argument needs no regularity of the entire zero set.

## 2. Coordinates near a central orbit

Work first around identity links. The normal space to the gauge orbit is the orthogonal complement of lattice gradients, the divergence-free link fields. In link exponential coordinates split it orthogonally as
$$
a_i(x)=z_i/\sqrt M+y_i(x),\qquad \sum_x y_i(x)=0 .
$$
There are nine constant coordinates and $6(M-1)$ remaining real transverse coordinates. The stabilizer is diagonal SU(2), acting by simultaneous color rotations. Use the normal tube of the compact gauge orbit, keeping this stabilizer action. Gauge-invariant functions in the tube are exactly the stabilizer-invariant functions of $(z,y)$. In particular there is no singular density from diagonalizing the three constant vectors.

For precision, in a local section of the orbit rotate the normal vectors by the gauge action, then take the product Riemannian exponential. At the base orbit the tangent and normal blocks are orthogonal. At normal distance $r$ the mixed metric block is $O_N(r)$, the orbit block stays invertible, and the normal block equals $I+O_N(r^2)$ by geodesic normal coordinates at each base point. The inverse normal block has the same quadratic error by the Schur complement. Integrating out the orbit gives a smooth positive density $J$ on the slice, invariant under the stabilizer. This follows also by transporting the volume density in an orthonormal normal frame by the transitive gauge action. Multiplication by $J^{1/2}$ transfers the form to Lebesgue measure, with a bounded $O_N(h^2)$ scalar potential after integration by parts. The kinetic form is therefore bounded above and below by
$$
h^2\int (1\pm C_N r^2)(|\partial_z u|^2+|\partial_y u|^2)\,dz\,dy
\ \pm C_N h^2\|u\|^2,\qquad r^2=|z|^2+|y|^2 . \tag{3}
$$
The three seam operations transport this description isometrically to the other seven orbits.

Translation symmetry gives $\partial_yV(z,0)=0$ for every constant link field. For the constant part the exact SU(2) commutator formula gives
$$
V(z,0)=\frac1{8M}\sum_{i<j}|z_i\times z_j|^2
\operatorname{sinc}^2\frac{|z_i|}{2\sqrt M}
\operatorname{sinc}^2\frac{|z_j|}{2\sqrt M}.
$$
Here $\operatorname{sinc} t=\sin t/t$, extended by one. Call the leading quartic $V_4$. In particular the error is bounded by $C|z|^2 V_4$ **even along the commuting valley**. For the slow operator
$$
S_h=-h^2\Delta_z+V_4(z),\qquad
z=h^{1/3}\sqrt{2N}\,X,\qquad S_h\simeq h^{4/3}K/N . \tag{4}
$$
The [ordered squares](matrix-valley.md#2-a-sum-of-squares-that-retains-the-quantum-cost) give $K\ge\sum_i|X_i|/\sqrt2$ before imposing the singlet constraint. In particular $S_h\ge c_N h |z|$. This is where the noncommuting magnetic interaction enters the estimate on the slow motion.

## 3. Keeping the spatial fluctuations

Let $F_h=-h^2\Delta_y+Q_0(y)$ be the positive fast oscillator at zero, with ground energy $h e_N$, normalized Gaussian $g_h$ and projection $\Pi$ onto that Gaussian in $y$ alone. The fast gap is $h\gamma_N$ for some $\gamma_N>0$. Color and spatial symmetry preserve the Gaussian.

Here is the bound needed for the next order. On a tube $r\le\delta$ of sufficiently small radius, with constants independent of smaller $\delta$, we have
$$
\begin{split}
\langle u,P_hu\rangle\ \ge\ &
 h e_N\|u\|^2+(1-C\delta^2)\langle u,S_h u\rangle
 + c h\|(1-\Pi)u\|^2\\
 &{}- C h\int |z|^2 |u|^2 - C h^2\|u\|^2 . \tag{5}
\end{split}
$$
All local tests are extended by zero to the full slice. Constants in the rest of the proof may depend on $N$.

To check (5), Taylor expand
$$
V(z,y)-V(z,0)=Q_0(y)+Q_1(z,y)+Q_3(y)
       +O(|z|^2|y|^2+|y|^4),
$$
where $Q_1$ is linear in $z$ and quadratic in $y$, and $Q_3$ is cubic in $y$. The mixed remainder $|z||y|^3$ obeys the displayed bound. Localize the difference from $Q_0$ by a fixed small radial cutoff in $y$ identically one on the tube. Do likewise for the fast kinetic error in (3). This permits the Gaussian decomposition on the whole $y$ space.

At fixed $z$, denote the resulting fast form error by $B_z$. On a sufficiently small fixed patch,
$$
|B_z(v,v)|\le \eta F_h[v],\quad
|B_z(g_h,g_h)|\le C h (|z|^2+h),\quad
|B_z(g_h,v)|\le C\sqrt h (|z|+\sqrt h) F_h[v]^{1/2},
$$
where $\eta$ can be made arbitrarily small. For the first bound use $Q_0\ge c|y|^2$. For the second, the cubic integrates to zero by parity. The Gaussian average of $Q_1$ is a color-invariant linear functional of the three vectors $z_i$, hence zero. For the third, apply Cauchy–Schwarz with $|y|v$ to the potential error bounded by $C(|z|+|y|)|y|^2$ and with $h\nabla_y v$ to the kinetic error. The Gaussian moments follow by $y=\sqrt h\,Y$. These arguments apply to either scalar comparison in (3).

Write $u=a(z)g_h+v$ with $v\perp g_h$ at each $z$. On $v$ the excess $F_h[v]-h e_N\|v\|^2$ controls $\gamma_N F_h[v]/(e_N+\gamma_N)$. Absorb $B_z(v,v)$ and the cross term by this excess, losing at most $C h(|z|^2+h)|a|^2$ and retaining a positive fraction of the fast gap. Together with (3) and the quartic comparison this proves (5). Estimating the term linear in $z$ by absolute value on the Gaussian would lose the order we need.

## 4. Comparing the eigenvalues, including the lower bound

By (4), on support $|z|\le\delta$ the negative integral in (5) costs at most $C\delta S_h[u]$. Use a fixed partition into the eight disjoint tubes and the exterior from §1, respecting the seam symmetries. Within each tube split again at $|z|=R=h^{1/6}$, with inner support $|z|\le 2R$ and outer support $|z|\ge R$. The total localization error is $O(h^2/R^2)=O(h^{5/3})$. On the outer part (5) with fixed small $\delta$ leaves an excess at least $c h R-C h^2$ above $h e_N$. On the inner part the slow kinetic error in (3) still contains $|y|^2$. To make its coefficient small, also cut at $|y|=R$ with the same localization cost. On the additional outer part $V\ge c|y|^2$ by positivity of the fast Hessian and $\partial_y V(z,0)=0$. This is more than sufficient there.

Consequently on the inner piece, apart from $O(h^2)$ in the form, we retain
$$
h e_N+(1-C R)S_h+c h(1-\Pi). \tag{6}
$$
In a fixed character sector the eight inner pieces are translates of one another, with signs fixed by $\chi$. Take its Gaussian projection in the identity tube, rescale by (4) and multiply by $\sqrt8$ to preserve the combined projected norm. Call this contraction $J_h$. Its image is a **color singlet** because the input and the Gaussian are invariant under the stabilizer. Since $\Pi$ commutes with $S_h$, combining all pieces yields
$$
P_h[u]-h e_N\|u\|^2\ge
(1-C R)\frac{h^{4/3}}N K[J_h u]
+c h R\,(\|u\|^2-\|J_h u\|^2)-C h^{5/3}\|u\|^2 . \tag{7}
$$
Here $P_h[u]$ and $K[v]$ denote quadratic forms. Impose $j$ linear conditions making $J_hu$ orthogonal to the first $j$ singlet eigenfunctions. The cost $c h R$ exceeds $h^{4/3}\mu_j/N$ for small $h$. Min–max now gives a lower bound $h e_N+h^{4/3}\mu_j/N-O_{N,j}(h^{3/2})$. The dimension count uses one copy of the slow space per character, not eight copies in a single sector.

For the other direction take the span of the first $j+1$ singlet eigenfunctions in (4), multiply by $g_h$, cut both variables off at $R,2R$, transfer back with the inverse density factor and sum the eight translates with character signs. The Gaussian cutoff errors are exponentially small in $R^2/h$. For a unit slow vector $s$ in this span,
$$
\int_{|z|>R}|s|^2\le C_j h^{1/3}/R=O_j(h^{1/6}),\qquad
S_h[\zeta s]=\operatorname{Re}\langle\zeta^2 s,S_h s\rangle
+h^2\|s\nabla\zeta\|^2\le h^{4/3}\mu_j/N+C h^2/R^2 .
$$
Here $\zeta$ is the radial cutoff, and the first estimate uses $S_h\ge c_N h|z|$. In the fast Gaussian diagonal estimate $C h|z|^2$ costs $O(R h^{4/3})$ by the same inequality. The upper comparison in (3) and the sinc factors give at most $O(R^2)$ relative errors on the slow form. Subtract $h e_N$ **before** dividing by the remaining norm. The resulting upper bound agrees with the lower one to $O_{N,j}(h^{3/2})$. Dividing by $h^2$ proves the first part of (1).

## 5. Why the full gap is much smaller

Let $\Psi$ be the true normalized positive ground state of $P_h$ with eigenvalue $p_0$. For every real Lipschitz multiplier $f$,
$$
P_h[f\Psi]-p_0\|f\Psi\|^2=h^2\int |\nabla f|^2\Psi^2 . \tag{8}
$$
This is precisely the identity in the question. We now have a dynamical estimate on its weight.

Let $d$ be distance from the union of the eight central orbits. Take fixed small $0<r_0<r_1<r_2<r_3$ inside the disjoint tubes. For tests supported at $d\ge r_0$, §1 and $p_0=h e_N+O(h^{4/3})$ give an excess at least $\epsilon h$. Take $f=\eta(d)\exp(\alpha(d-r_1)_+/\sqrt h)$ with $\eta=0$ up to $r_0$ and $\eta=1$ from $r_1$ onward. Because $|\nabla d|\le1$ and the two derivatives have disjoint support, (8) gives
$$
(\epsilon-\alpha^2)h\|f\Psi\|^2\le C h^2 .
$$
Choose $0<\alpha^2<\epsilon$. The vacuum weight of $d\ge r_2$ is at most $C\exp(-c/\sqrt h)$.

For each nontrivial $\chi$, define $f_\chi$ to equal the corresponding sign on each tube up to $r_2$, smoothly going to zero by $r_3$ and zero elsewhere. These functions are gauge invariant. $f_\chi\Psi$ is orthogonal to the vacuum by symmetry, its squared norm tends to one, and its gradient **as a multiplier** is supported only in the exponentially depleted region. Equation (8) bounds the excess by $C h^2\exp(-c/\sqrt h)$. Ground-state simplicity gives strict positivity at each finite $b$. This proves the second part of (1). Eigenvectors in distinct characters are mutually orthogonal.

This also gives a concrete test of the [curvature estimate](gauss-cost.md). For an exact lowest nontrivial-flux eigenfunction divided by $\Psi$, the positive Gauss-law contribution must be cancelled to exponential accuracy in the **total** weighted identity. A universal volume- and coupling-independent positive remainder in electric units for every periodic gauge-invariant state is impossible.

## 6. Which disturbances actually survive?

A contractible Wilson loop has zero winding across every seam. Multiplication by any function of such loops preserves $+$. Hence the exponentially cheap flux changes make no contribution to its vacuum correlation. There is also a converse at the scale in (4). A bounded family built from contractible loops can see the full limiting singlet space.

Choose the three straight based winding holonomies $L_i$. In cyclic order $(i,j,k)$ put $C_i=[L_j,L_k]$, and put $D=[L_1,C_2]$, with $[A,B]=ABA^{-1}B^{-1}$. These words all have zero winding. Write $U=P(U)I+2v(U)\cdot T$ with $T_a=-i\sigma_a/2$. Then $v(U)\cdot v(V)=P(UV^{-1})-P(U)P(V)$. Each reading below uses only traces of contractible loops, though their size can reach around the box.

In the identity tube take $z=h^{1/3}\sqrt{2N}X$, $y=\sqrt h\,Y$. At fixed $X,Y$, $\log L_i=\sqrt2 h^{1/3} X_i\cdot T+O_{N,X,Y}(\sqrt h)$. Other tubes supply signs that cancel in the commutators. With $B_i=X_j\times X_k$ the readings converge as follows,
$$
\frac{v(C_i)\cdot v(C_j)}{h^{4/3}}\to B_i\cdot B_j,\qquad
\frac{v(C_3)\cdot v(D)}{\sqrt2 h^{5/3}}\to B_3\cdot(X_1\times B_2)
=\det(X)\,|X_1|^2 . \tag{9}
$$
Here $X$ has the three color vectors as columns. Indeed $v(C_i)=h^{2/3}B_i+o(h^{2/3})$ and $v(D)=\sqrt2 h(X_1\times B_2)+o(h)$. For invertible $X$, the Gram matrix $G$ of the $B_i$ is the adjugate of $X^\top X$, so $X^\top X=\sqrt{\det G}\,G^{-1}$. The final reading distinguishes the two orientations. The singular set has Lebesgue measure zero.

Take a fixed bounded continuous real function of these seven scalar readings. Call the resulting multiplier $F_h$ and its limiting multiplier $F$. For time $t=Ns/(\kappa b^{1/3})$, $s>0$, the centered correlation tends to
$$
\langle (F-\langle F\rangle)\psi_0,
 e^{-s(K-\mu_0)}(F-\langle F\rangle)\psi_0\rangle, \tag{10}
$$
where $\psi_0$ is the matrix ground state and every centering uses its own vacuum.

Here are the convergence details. On any fixed set of low normalized eigenvectors (7) gives $1-\|J_hu\|^2=O(h^{1/6})$ and bounded matrix form. Compactness of the matrix form embedding gives strongly convergent subsequences with orthonormal limits. The upper eigenvalue bound gives limiting Rayleigh quotients at most $\mu_j$ by lower semicontinuity. Induction by min–max identifies the limits as an ordered eigenbasis, allowing rotations in degenerate eigenspaces. Use a diagonal subsequence for all fixed indices. The discarded part of each localized vector has norm tending to zero. On the retained product with the Gaussian, (9), boundedness and dominated convergence give convergence of all fixed-index matrix elements. For the spectral sum at $s>0$ the tail starting at $j$ is bounded by the squared uniform multiplier bound times $\exp[-t(E_{+,j}-E_{+,0})]$, with limiting exponential $e^{-s(\mu_j-\mu_0)}$. Send $j$ to infinity. The sum is independent of basis choices, proving (10) on the full sequence.

The limiting readings recover the orbit almost everywhere, so bounded continuous functions of them are dense in the singlet $L^2(\psi_0^2 dX)$ by pushforward and ordinary measure approximation. In particular some such function has nonzero pairing with the first excited singlet. The **family** detects the threshold. This does not identify a fixed bare plaquette with the lightest state.

## 7. The remaining scale problem

In the iterated limit the neutral scale is $\kappa b^{1/3}/N$. Using $\kappa=g_0^2/(2a)$ and $b=B/g_0^4$ with fixed normalization $B>0$, this reads $B^{1/3}|g_0|^{2/3}/(2Na)$. Substituting a running coupling and a growing $N$ into the error term of (1) would be unjustified. For example $\gamma_N$ shrinks like $1/N$ while $e_N$ grows like $N^3$. Absorbing the fast form error in §3 used their ratio. The normal tube and exterior estimates are also size dependent.

The [all-coupling derivative estimate](gauss-cost.md) is insensitive to the number of sites. Its remaining term is a signed response of the vacuum between distinct links. The flux calculation shows why the observable class matters before trying to bound that term. To obtain the physical gap one still needs control on large boxes in physical units, a nontrivial continuum theory and identification of the limiting observables. The [four-dimensional problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) remains open.

[Reproduction and scope of the checks](weak-box.md)

## Verification of the weak-coupling box calculation

16 December 2026 · [Question and results](self-interaction.md) · [Gauge derivatives](gauss-cost.md) · [Fixed box](weak-box.md) · [Growing boxes](growing-box.md) · [Which tests see it](local-visibility.md)

**Status.** The spectral and observability results are proposed mathematical arguments. The scope of the mechanical checks is narrower. None of the computations below diagonalizes the interacting Hamiltonian or estimates its continuum mass gap.

### Formal results

[gauss_cost.lean](../../../ym/lean/ym_mass_gap/bending/gauss_cost.lean) is a standalone Lake module under the existing Yang–Mills library. Its [statement checks](../../../ym/lean/ym_mass_gap/bending/gauss_cost/statement_audit.lean) and [list of roots](../../../ym/lean/ym_mass_gap/bending/gauss_cost/audit.lean) use the project's shared verification driver. The existing pinned Bending proof bundle is unchanged.

| Lean roots | Verified implication | Input still on paper |
|---|---|---|
| `vertex`, `weighted`, `symmetric`, `next_layer` | Antisymmetric row-sum bound for six links and weighted Hilbert-space inequalities | Identification of the Hessian blocks by differentiating Gauss's law |
| `incidence`, `mixed`, `response` | Summing the local inequalities gives $7/18$ and $7/15$ under the stated incidence identities, and the indicated bound on the signed response | Cubic graph geometry, Casimir normalization, conditional comparison and weighted Bochner identity |
| `matrix_gap` | The stated variational and radial inputs imply a matrix gap above $0.2535$ | Spectral comparison and Airy analysis |
| `localize`, `clipped` | Scalar inequalities for a projected lower bound and removing the measurement cutoff | Localization, mode separation, change of variables, probability bounds and min–max argument |

### Independent calculations

* [Exact arithmetic](../../../ym/experiments/bending/weak_bounds.py) checks the finite Taylor enclosures for the Airy comparison, the angular supersolution and the nine-variable Gaussian moments in [the matrix estimate](matrix-valley.md). The Rayleigh quotient is $81855873/19827520$. The resulting rational lower comparison for the gap is $628416033/2478440000>0.2535$. The code also substitutes $h=\epsilon^{12}/N^{84}$ into 32 monomials from 18 error estimates. This tests the powers after the analytic inequalities are supplied. [Output](../../../ym/data/bending/weak-bounds.txt)
* [Graph and group checks](../../../ym/experiments/bending/weak_box.py) count the outer incidences for every side from 5 to 65, differentiate products of SU(2) quaternions on sides 5 and 6, and verify both vertex equations. A direct real-space covariant curl calculation on $5^3$ sites gives 744 and 748 positive modes in the untwisted and twisted tests. All squared frequencies agree with the Fourier calculation within $6\cdot10^{-14}$. The finite samples of the twist estimate are checks of normalization. Positivity on the full angle domain comes from the heat-trace argument.
* The same program checks the limiting loop invariants symbolically, then evaluates commutators with nonconstant path fluctuations at four values of $h$. Direct subtraction in the nested group commutator loses precision at $10^{-24}$. The implementation forms the small vector using $(pq-qp)p^{-1}q^{-1}$ and checks it against ordinary multiplication at moderate angles. It checks all eight **seam transformations** on these readings. The spanning-tree test on an open $5^3$ cube reconstructs 176 chord holonomies with maximum quaternion coordinate error below $10^{-15}$. [Output](../../../ym/data/bending/weak-box.txt)

### Reproduction

Run from `math/` with the project toolchain, Python, NumPy and SymPy. The two Python programs use assertions, so use normal Python mode. The floating-point script uses a fixed random seed. Last digits can depend on the linear algebra library.

```sh
./verify.sh gauss-cost
uv run python -B ym/experiments/bending/weak_bounds.py
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 uv run python -B ym/experiments/bending/weak_box.py
```

### Points for independent review

1. Check the normal chart at a central orbit and the use of anchored gauge transformations. The singlet restriction is essential. Treating the nine constant coordinates as a regular quotient would change the measure.
2. Check the linear-in-$z$ cancellation in the fast Gaussian, the absorption of the perpendicular part and the size dependence in (4)–(7) of [GrowingBox](growing-box.md). These are needed for an actual lower bound.
3. Check that the spectral projection selects one copy of each slow state per electric-flux character. Applying the neutral result to all periodic physical states would contradict the multiplier test.
4. Check the uniformity over measurable tests in [LocalVisibility](local-visibility.md), particularly the Gaussian change of variables and the clipping step. The support restriction is stronger than asking that an individual loop be contractible.
