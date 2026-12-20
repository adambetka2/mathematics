# Can the energy density miss a light sector?

[Overview](../recovery.md) · [Transfer criteria](recovery.md) · [Euclidean test](test.md)

**Research argument for independent checking.** We derive a conditional theorem about a relativistic field theory that already exists. The essential input is the local Ward identity. A two-point estimate in an arbitrary scalar channel would be insufficient.

## Statement

Work in at least one spatial dimension, with speed of light one. Use the vacuum representation, positive Hilbert metric, a unique invariant vacuum $\Omega$ at zero energy and joint translation spectrum in the closed forward cone, invariant under proper orthochronous Lorentz transformations. Let $H$ and $P$ denote the commuting energy and spatial momentum operators. Assume a nontrivial positive-energy sector. Write

$$
m=\inf(\operatorname{spec}H\cap(0,\infty)).
$$

This allows $m=0$. Consider a Hermitian bosonic local density $T_{00}$ for time translations. Center it in the chosen vacuum. Let $A$ be its smearing with **one** real compactly supported smooth spacetime function of integral one, and $A(t,x)$ its translates. Assume the following conditions.

1. Compactly smeared local field polynomials $B$ give a dense set $B\Omega$. Fields satisfy locality, the Wightman spectral condition and temperedness on the common field domain. Schwartz smearing of the joint translations of a word is allowed. Below we spell out the precise spectral bounds used for the three-point functions.
2. On these vectors the local translation Ward identity holds in commutator form
   $$
   \int_{\mathbb R^d} [A(t,x),B]\,\Omega\,d^d x=H B\Omega . \tag{W}
   $$
   Matrix elements as distributions in $t$ suffice. Use the convention $U(t,x)=e^{iHt-iP\cdot x}$. A spatial cutoff equal to one on the support of the commutator defines the integral on each compact time interval. No operator limit of individual global charges is assumed. The identity for an unsmeared density implies (W) by averaging. A fixed nonzero normalization would also work.

If the vector $A\Omega$ has no spectral weight at energies below $M>0$, then

$$
\boxed{m\ \ge\ M/2.} \tag{1}
$$

In particular for the actual lower spectral edge $M_A$ of $A\Omega$ we find $m\le M_A\le 2m$. A vanishing $A\Omega$ would allow arbitrary $M$ and is excluded by (1). The upper bound on $m$ follows from the spectral theorem. The factor two in the other direction is sharp even if the infimum is not an eigenvalue.

The argument uses a variation on the slit-plane cluster estimate of [Fredenhagen](https://doi.org/10.1007/BF01213409). We treat (W) as an explicit hypothesis, in the spirit of [Kastler, Robinson and Swieca](https://doi.org/10.1007/BF01773346). Deriving (W) for a particular continuum construction is a separate task.

## 1. Put a low-energy state on the left

Suppose $2m<M$. Pick a small $\tau>0$, to be fixed **after** the geometric estimates below. Lorentz invariance of the joint spectrum implies that every nonvacuum spectral point obeys $E\ge\sqrt{m^2+|p|^2}$. Indeed a timelike point may be boosted to rest and a nonzero lightlike orbit would force $m=0$. There are positive-energy spectral points arbitrarily close to $(m,0)$, including when $m=0$.

By density, choose $B$ and a nonnegative smooth compact joint spectral cutoff $h$ supported in
$$
0<E<m+\tau,\qquad |p|<\tau
$$
so $\psi=h(H,P)B\Omega$ satisfies $c=\langle\psi,HB\Omega\rangle>0$. This choice can depend on $\tau$. It involves no sharp one-particle state. The vector is a Schwartz smear of translates of $B\Omega$.

With inner products linear on the right, set
$$
F(t,x)=\langle\psi,A(t,x)B\Omega\rangle,\qquad
G(t,x)=\langle\psi,B A(t,x)\Omega\rangle.
$$

These functions and their time derivatives have polynomial bounds in $(t,x)$ by smearing tempered distributions. Use the Fourier convention $e^{i\omega t-ik\cdot x}$ for reconstruction. The support bounds we need are

$$
G:\ \omega\ge M,\qquad
F:\ \omega\le \tau,\quad \omega\le 2\tau+m-\sqrt{m^2+|k|^2}. \tag{2}
$$

For $G$, the translated vector is $U(t,x)A\Omega$. For $F$, the transfer $(\omega,k)$ is the left spectral variable minus the intermediate one. The vacuum contribution is zero because $\langle\psi,A(t,x)\Omega\rangle=0$ for $m+\tau<M$. The remaining intermediate energy is at least $\sqrt{m^2+|p_{\rm left}-k|^2}$. The square root is 1-Lipschitz in the momentum. This proves (2). Equivalently, insert independent translation variables on the two sides of $A$ in the smeared Wightman distribution. Project the left variable with $h$, subtract the intermediate vacuum, then take the difference of the two momenta. This pushforward is proper on compact transfer sets since the left variable is compact. It avoids applying an unbounded field to an arbitrary projected state.

## 2. Locality gives a complex momentum bound

For fixed $x$, $F$ continues to $t-is$ and $G$ to $t+is$ for $s>0$. With polynomial prefactors their bounds are $e^{2\tau s}$ and $e^{-(M-\tau)s}$ respectively. These bounds are uniform in the sense that the prefactors are at most $C(1+|t|+|x|+s)^N$. The constants may depend on the chosen vectors.

Here is a justification of the small slack in the exponents. In the lower half-plane multiply the time Fourier distribution by $e^{s\omega}$ and a smooth cutoff equal to one through the upper support edge and zero at distance $\tau$ above it. For $s\ge1$ the multiplier has Schwartz seminorms bounded by the stated exponential times polynomials in $s$. For $0<s\le1$ move sufficiently many derivatives to the smooth boundary function, dividing the multiplier by $(1+\omega^2)^j$. Its inverse Fourier kernel then has uniform integrable polynomial moments of any fixed required order by integration by parts. This gives continuity to the boundary. Reverse signs for the upper half-plane.

Choose $r$ depending on the compact supports of $A,B$. Locality gives $F=G$ for $|t|<R=|x|-r$ whenever $R>0$. The left vector need not be local. Glue the two analytic functions on the plane slit along the two real rays outside $(-R,R)$. Call the result $J(z,x)$. Put
$$
\alpha=2\tau,\qquad \gamma=(M-3\tau)/2,\qquad b_0=\alpha+\gamma .
$$
With $w(z)=\sqrt{R^2-z^2}$ of positive real part, apply the maximum principle to
$$
J(z,x)e^{-ib_0 z+\gamma w(z)}(1+w(z))^{-N'}
$$
for $N'$ larger than the polynomial order. On the cuts $w$ is imaginary, and $|t|\le R+|w|$, so the bound there is polynomial in $1+|x|$. At infinity for fixed $x$, $\operatorname{Re}w=|\operatorname{Im}z|+O(R^2/|z|)$, so the expression tends to zero. The endpoints have finite one-sided bounds. This gives, writing $\mathrm{poly}$ for fixed polynomial upper bounds,

$$
|F(-is,x)|\le \mathrm{poly}(1+s+|x|)
\exp\{\alpha s-\gamma(\sqrt{s^2+(|x|-r)_+^2}-s)\}. \tag{3}
$$

For $|x|\le r$ use the original bound. For real $t$ and $|x|>r+|t|$ we similarly get a factor $\exp[-\gamma\sqrt{(|x|-r)^2-t^2}]$ for both functions. The same slit bound gives exponential spatial tails on every compact set of complex times in the respective closed half-planes.

In particular both real-time spatial Fourier integrals are continuous in real momentum with polynomial growth in $t$ uniform in momentum. This follows by splitting at $|x|=2(r+|t|+1)$. Their time-frequency supports obey (2) **at each real momentum**. Test in time frequency outside the given closed support at that point. The resulting continuous function in momentum vanishes distributionally in a neighborhood, hence at that point.

Write $f_s(k)=\int e^{ik\cdot x}F(-is,x)\,d^d x$. It continues holomorphically to $|\operatorname{Im} k|<\gamma$. For $p=|\operatorname{Im} k|$ in a fixed small neighborhood of zero, (3) yields

$$
|f_s(k)|\le C(1+s)^N\exp\{s(\alpha+\gamma-\sqrt{\gamma^2-p^2})\}. \tag{4}
$$

Indeed maximize $p u-\gamma\sqrt{s^2+u^2}$ over $u\ge0$. Inside $u\le C'(1+s)$ only a polynomial volume is lost. Outside, take $C'$ large so the exponent decreases with a uniformly negative slope.

## 3. The value at zero momentum cannot decay

For real $k$ use the time Fourier support in (2) **after** spatial integration. Uniformly on compact real momentum sets, for $s\ge1$ this gives
$$
|f_s(k)|\le C(1+s)^N
\exp\{s(3\tau+m-\sqrt{m^2+|k|^2})\}. \tag{5}
$$
In detail, apply the Fourier multiplier with slack $\tau$ from section 2 to the real-time spatial transform. Its tempered seminorm bounds are uniform by the real-time spatial integrability estimate there. This continuation agrees with the spatial integral at complex time by uniqueness. Both are holomorphic inside and continuous up to the same boundary. Uniqueness follows by gluing their difference to zero across a boundary interval.

At $k=0$ the two real-time spatial integrals have disjoint frequency supports, respectively $\omega\le\tau$ and $\omega\ge M$. Their difference is the constant $c$ by (W). Thus the first is $c$, the second is zero, and

$$
f_s(0)=c>0\quad\text{for every }s>0. \tag{6}
$$

This is where using the translation density matters. It prevents a vanishingly small matrix element from being silently treated as a nonzero constant.

## 4. Incompatible curvatures

Choose
$$
1/M<b<q<a<1/(2m),
$$
with infinite right endpoint if $m=0$. Fix a spatial unit vector $e$. On a disk $|z|\le \rho$ small enough, (4) and (5) imply
$$
\begin{aligned}
|f_s(ze)|&\le C(1+s)^N e^{s(2\tau+b(\operatorname{Im}z)^2)},\\
|f_s(xe)|&\le C(1+s)^N e^{s(3\tau-a x^2)}\qquad (x\text{ real}).
\end{aligned} \tag{7}
$$
The radius works for **all** sufficiently small $\tau$, because $1/(2\gamma)\to1/M$. When $m=0$ use $|x|\ge ax^2$ on the small real interval. The constants $C,N$ may vary with $\tau$.

Apply the elementary lemma below to the subharmonic function
$$
u(z)=s^{-1}\log|f_s(ze)e^{sqz^2}|-3\tau-s^{-1}\log(C(1+s)^N).
$$
It satisfies $u(z)\le q|z|^2$ in the disk and $u(z)\le-d|z|^2$ on both axes with $d=\min(a-q,q-b)>0$. The lemma gives $u(0)\le-\kappa$ for $\kappa>0$ depending only on the fixed geometry. Therefore
$$
c\le C(1+s)^N e^{(3\tau-\kappa)s}.
$$
Choose $3\tau<\kappa$ first, then take $s\to\infty$ for that one vector. This contradicts (6).

### The elementary lemma

Suppose $u$ is subharmonic on a neighborhood of the closed disk of radius $\rho$, bounded above by $q|z|^2$ there and by $-d|z|^2$ on both axes, with $q,d>0$. Then $u(0)\le-\kappa(q,d,\rho)<0$.

Work in the first quadrant and write $w=z^2$, $L=\rho^2$. The upper half-disk in $w$ has the harmonic majorant
$$
V(w)=-d\operatorname{Re} w
 +\frac{2d}{\pi}\operatorname{Im}\{w\log(w/L)\}
 +(q+3d)L\,\frac{2}{\pi}\arg\frac{L+w}{L-w}.
$$
The logarithm has argument in $(0,\pi)$. On the diameter this is $-d|w|$. On the semicircle the argument factor including $2/\pi$ is one, and the first two terms are at least $-3dL$. The maximum principle gives $u(z)\le V(z^2)$. At the two corners the first terms tend to $-dL$ and the remaining term is nonnegative, so upper semicontinuity suffices.

For $w=r e^{i\theta}$, $0<r<L/2$, the last argument is at most $2Lr\sin\theta/(L^2-r^2)$. Hence
$$
V(w)/r\le d(2\theta/\pi-1)\cos\theta
+\left(\frac{2d}{\pi}\log(r/L)+C_*\right)\sin\theta,
\qquad C_*=\frac{16}{3\pi}(q+3d).
$$
Choose a fixed small $r>0$ making the parenthesis at most $-d$. The first term is nonpositive on $[0,\pi]$ and strictly negative at the endpoints. The sum has a strictly negative maximum. Rotate the argument through all four quadrants. On the full circle $|z|=\sqrt r$ the same strict negative bound times $r$ holds. The maximum principle on its interior proves the lemma.

## 5. Checks and limits of the claim

* A free real massive scalar field with the canonical normal-ordered stress tensor has one-particle states of mass $m$. Its quadratic energy density applied to the vacuum creates two particles. At threshold the pair creation coefficient vanishes at zero total spatial momentum, but there is nonzero weight arbitrarily close. For momenta $p=q\ne0$ the coefficient is proportional to $-E_p E_q-p\cdot q+m^2=-2|p|^2$. Compact smearing with a Fourier transform nonzero near threshold gives edge $2m$. Thus replacing $M/2$ by $M$ fails.
* Tensor a massive theory with an independent massless one and retain only the massive factor's energy density. Its correlator is still gapped. Its charge commutes with the massless factor and fails (W). A bound on the scalar trace alone also misses a decoupled traceless stress tensor.
* A spatially constant insertion can annihilate the vacuum because the total charge is $H$. Local smearing and the full momentum neighborhood are essential.
* The proof does not infer a vacuum, a stress tensor or a Ward identity from lattice reflection positivity. Nor does it prove decay of the stress correlator. Its conclusion is conditional on a specific continuum field theory and a positive threshold for one vector.

For background on the separate two-particle form factor approach see [Karateev](https://arxiv.org/abs/2012.08538). This derivation uses neither scattering completeness nor form factor crossing. We make no priority claim.
