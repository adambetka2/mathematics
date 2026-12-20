# Can the field close its own flat directions?

16 December 2026 · [Hypothesis](../rigidity.md) · [Quantum threshold](quantum-threshold.md) · [Spatial fields](vacuum-geometry.md)

**A paper bound for three spatially homogeneous SU(2) gauge matrices.** The magnetic energy vanishes along an unbounded family of commuting fields. The same field that moves along this family makes the transverse restoring force stronger. Quantization assigns a positive cost to this loss of freedom. In the normalization below we obtain the explicit bound

$$
\boxed{E_{1,\mathrm{singlet}}-E_0>0.2535\,|g|^{2/3}\quad (g\ne0).}
$$

The result concerns the actual difference between two levels of the interacting matrix Hamiltonian. Spatial derivatives, nonconstant modes and global gauge identifications of the full torus theory are absent. The constant $0.2535$ is a conservative lower bound. It has no connection with the $1/4$ from the normalized Lanczos recurrence.

The matrix model and the confinement of bosonic valleys by transverse quantum motion have a long history. See [Pavel's SU(2) calculation](https://arxiv.org/abs/hep-th/0701283) for the model and variational spectrum and [Simon on quantum Hamiltonians with classically open directions](https://doi.org/10.1016/0003-4916(83)90057-X) for the general phenomenon. We make no priority claim for the method or the constant.

## 1. Begin with the classical freedom

Use canonical gauge-field normalization and $[T^a,T^b]=i\epsilon^{abc}T^c$. In temporal gauge, retain three spatially constant color vectors $X_i\in\mathbb R^3$. For unit spatial volume this gives, in units $\hbar=1$,

$$
H_g=-\tfrac12\sum_{j=1}^3\Delta_j
    +\tfrac{g^2}{2}\sum_{i<j}|X_i\times X_j|^2
$$

on $L^2(\mathbb R^9)$ with the physical Gauss law of invariance under simultaneous color rotations. Use the Friedrichs realization. The substitution $X_i=|g|^{-1/3}\xi_i$ scales every energy by $|g|^{2/3}$, so first fix $|g|=1$.

Every configuration $X_i=c_i n$ for a common unit vector $n$ has zero potential. The $c_i$ can be arbitrarily large. Varying one other vector at fixed $X_i$ gives the field-dependent linear map

$$
L_i h=X_i\times h,\qquad
R_i=-L_i/r_i^2,\qquad
R_i L_i=\Pi_i=I-\hat X_i\hat X_i^\top,\qquad r_i=|X_i|.
$$

$R_i$ is a right inverse on the measured plane $X_i^\perp$. Our kernel projection $I-R_iL_i$ leaves the direction parallel to $X_i$ free. The two nonzero singular values are each $r_i$. At zero use $r_i\Pi_i=0$. Along the commuting family the potential itself stays zero while the two singular values grow. This is the geometry to quantize.

## 2. A sum of squares that retains the quantum cost

For each **ordered** pair $i\ne j$ set

$$
A_{ij}=\nabla_j+\sqrt 2\, r_i\Pi_i X_j .
$$

Since $\operatorname{div}_j(\Pi_i X_j)=2$, completion of squares yields the exact quadratic-form identity

$$
\boxed{
H_1=\sum_i\left(-\tfrac14\Delta_i+\frac{r_i}{\sqrt2}\right)
              +\tfrac18\sum_{i\ne j} A_{ij}^* A_{ij}.} \tag{1}
$$

Indeed each ordered square contributes $-\Delta_j/8+|X_i\times X_j|^2/4-r_i/(2\sqrt2)$. There are two partners for each $i$. Derivatives fall on $X_j$ only, so no derivatives of the singular inverse at $X_i=0$ occur. One can first work on compactly supported smooth functions and then close the forms.

**The restoring term came from differentiating the transverse displacement $\Pi_i X_j$ in $X_j$, holding $\Pi_i$ fixed.** Its coefficient is the trace of the positive square root of $L_i^*L_i$ times a fixed normalization. Restoring $\hbar$ makes it $\hbar |g|r_i/\sqrt2$. Deleting the commutator deletes the term. It disappears in the classical limit as well.

At fixed large $r_i$ the transverse width favored by a single square is of order $r_i^{-1/2}$. The wavefunction can stay close to the commuting set by narrowing, but then localization costs kinetic energy. Equation (1) is global and requires no assumption that the different squares can be minimized simultaneously.

## 3. Bound the second physical level from below

After dropping the nonnegative squares and changing variables to $x_i=\sqrt2 X_i$, the comparison operator is

$$
H_1\ge H_{\mathrm c}\simeq\tfrac12\sum_{i=1}^3(-\Delta_{x_i}+|x_i|).
$$

$H_{\mathrm c}$ has compact resolvent by local compactness and the linear potential at infinity. Its form bound transfers compactness to $H_1$. Both operators preserve the singlet space. We will compare the second eigenvalues by min–max. A positive lower bound on $H_1$ alone would say too little about the difference above its own vacuum.

For one vector, separation into spherical harmonics and multiplication of the radial wavefunction by $r$ give the Dirichlet half-line operators

$$
L_\ell=-\frac{d^2}{dr^2}+\frac{\ell(\ell+1)}{r^2}+r .
$$

For $\ell=0$ the two lowest values are the first two positive magnitudes $a_1,a_2$ of the negative zeros of $\operatorname{Ai}$, since the decaying solution is $\operatorname{Ai}(r-a)$. We use only $a_1>2.3380$ and $a_2>4.0879$. See [DLMF Table 9.9.1](https://dlmf.nist.gov/9.9#T1) and the elementary enclosures in §6.

For $\ell\ge1$ it suffices to bound $L_1$. Take a positive function $u$ with
$u'/u=2/r-(2/3)r/(1+r/5)$. Direct substitution gives

$$
(1+r/5)^2(L_1u/u-10/3)
=r\left(\tfrac15-\tfrac8{45}r+\tfrac1{25}r^2\right)>0 .
$$

The discriminant is negative. Integration by parts leaves the nonnegative remainder $\int u^2 |(v/u)'|^2$ in the form for any compactly supported $v$ away from zero. Thus $L_\ell\ge10/3$ for all positive $\ell$.

A color singlet cannot have precisely one nonzero angular momentum among the three vectors. A single nontrivial representation tensored with two trivial ones contains no invariant. The only comparison ground state is the product of three radial grounds. The next singlet must excite a radial level or carry at least two nontrivial angular momenta. Therefore

$$
E_{1,\mathrm{singlet}}(H_1)
\ge\tfrac12\min\{2a_1+a_2,\ a_1+20/3\}>4.38195. \tag{2}
$$

This argument does not assume the actual first excitation has any specified spatial spin. The separate angular momenta are used for the comparison operator only.

## 4. Bound the interacting vacuum from above

A trial state can gain energy by following the commuting directions. Use $\omega=4/3$, $Y_i=\sqrt{2\omega}X_i$, $s=\sum|Y_i|^2$, $W=\sum_{i<j}|Y_i\times Y_j|^2$ and

$$
\Psi=P e^{-s/4},\qquad P=320+32s+s^2-9W .
$$

This state obeys Gauss law. It is an upper-bound trial and need not have the sign of the ground state. With $\mathbb E$ the standard nine-dimensional Gaussian expectation, integration by parts gives

$$
\frac{\langle\Psi,H_1\Psi\rangle}{\|\Psi\|^2}
=\frac{\omega\,\mathbb E[P\mathcal N P+(9/2-s/4)P^2]
              +(8\omega^2)^{-1}\mathbb E[WP^2]}{\mathbb E[P^2]},
\qquad \mathcal N=Y\cdot\nabla-\Delta .
$$

For transparency, $\Delta W=8s$ and $\mathcal N P=4s^2-36W+92s-576$. Wick expansion gives $\mathbb E W^j=1,18,720,51120$ for $j=0,1,2,3$ respectively. One can check them by expanding the nine squared $2\times2$ minors in $W$ and replacing each even monomial $Y^\alpha$ by $\prod_k(\alpha_k-1)!!$, all other monomials by zero. Radial integration gives
$\mathbb E[s^i W^j]=\mathbb E[W^j]\prod_{k=0}^{i-1}(9+4j+2k)$.
The denominator, kinetic bracket and magnetic moment are respectively $309805$, $2532141/4$ and $6185970$. Thus

$$
E_0(H_1)\le\frac{81855873}{19827520}=4.128396945\ldots . \tag{3}
$$

For comparison the numerical variational result in [Pavel, Table 1](https://arxiv.org/pdf/hep-th/0701283#page=5) is about $4.11672$ in this normalization. No numerical eigenvalue enters the bound. Equations (2) and (3) give a difference greater than $0.25355$ before rounding down. This also separates the ground from all other singlets. Restoring units gives a factor $\hbar^{4/3}|g|^{2/3}$.

## 5. Where the volume enters

For a box of side $L$ with spatially uniform canonical potentials $A_i$, the kinetic Lagrangian is $L^3\sum|\dot A_i|^2/2$. The orthonormal coordinates are $X_i=L^{3/2}A_i$, and the matrix coupling is $g/L^{3/2}$. Therefore the *exact scaling* within the truncation is

$$
\Delta_{\rm matrices}(L)=\Delta_{\rm matrices}(1,1)\,\frac{|g|^{2/3}}L .
$$

At fixed $g$ even the true gap of this truncation tends to zero as $L$ grows. One cannot fix that by improving the decimal in (3). Allowing the four-dimensional coupling to run would require a controlled derivation of the effective Hamiltonian. The constant-field ansatz is a different quantum system from the full torus, and its eigenvalues alone give neither upper nor lower bounds on the full excitation gap.

In the language of the [quantum inverse](../../../quantum/readme.md), at a fixed physical step $\tau$ this model has inverse cost $(1-e^{-\tau\Delta_{\rm matrices}})^{-1}$, growing linearly in $L$ at fixed coupling. So the transverse mechanism is real in the model and fails the required uniform test. The next question is how spatially varying fluctuations react to changes along the commuting family. The [vacuum calculation](vacuum-geometry.md) retains them.

## 6. Reproducible Airy enclosures

Let $F,G$ solve $y''=xy$ with initial pairs $(1,0),(0,1)$. Write $\operatorname{Ai}(x)/\operatorname{Ai}(0)=F(x)-\gamma G(x)$. Since $\operatorname{Ai}(5)>0$ and $\operatorname{Ai}'(5)<0$, we have
$F'(5)/G'(5)<\gamma<F(5)/G(5)$.

For $F$ start at $k=0$, for $G$ at $k=1$, in each case with coefficient one. Keep 25 terms using $c_{k+3}=c_k/[(k+3)(k+2)]$. For $|x|\le5$ the first omitted terms of both series and their first derivatives have magnitude below $10^{-20}$, and the remaining ratios are below $1/30$. Rational arithmetic with error $2\cdot10^{-20}$ gives

$$
0.72901<\gamma<0.72902,\qquad
F(-2.338)-\gamma G(-2.338)>0.00021,\qquad
F(-4.0879)-\gamma G(-4.0879)<-0.00011 .
$$

For $v(x)=\operatorname{Ai}(-x)$, $v''+xv=0$. There is no zero up to one by comparison with the solution of $w''+w=0$ with the same positive initial value and slope. Two consecutive zeros up to $R$ are separated by at least $\pi/\sqrt R$ by integration and the Dirichlet Poincaré inequality. The first sign therefore excludes any zero up to $2.338$ and the second allows exactly one up to $4.0879$. This proves the bounds used in (2).
