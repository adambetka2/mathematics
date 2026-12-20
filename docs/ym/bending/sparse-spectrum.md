# How many momenta would a physical escape require?

16 December 2026 · [The flux question](local-flux.md) · [Earlier spatial difference argument](../../quantum/cone.md) · [Verification](local-flux.md)

**Conditional result on paper.** A family of exceptions occupying $o(L)$ longitudinal momenta, or $o(L^3)$ three-dimensional momenta, disappears from every fixed centered local probe in the limit below. This counts distinct momenta, regardless of multiplicities or normalization of individual states. Conversely, gaplessness would require essentially every momentum in the physical ball $|\mathbf p|<M$ to have a neutral state below energy $M$, for each fixed $M>0$. With rotated probes one can test just **one nonzero longitudinal momentum**, allowing exceptional transverse momenta even there.

The first input is coordinate reflection positivity, available for the periodic Wilson action. The other input is convergence of local correlations to a specified relativistic vacuum theory. A proof of this second input for four-dimensional Yang–Mills remains outside this calculation. No gap, mixing rate, convergence rate or comparison of running couplings is assumed.

## 1. Precise assumptions

Let $N$ be even, $a\downarrow0$, $L=Na\to\infty$ in fixed physical units. Take infinite Euclidean time, with a reflection-positive transfer $e^{-tH_a}$, vacuum energy zero, and translations $U_a(z)$ on the periodic spatial lattice. Fixed physical times can be rounded to allowed times tending to them. Use $U(z)=e^{i\mathbf P\cdot z}$. Assume the following.

1. The underlying expectations are translation and coordinate-reflection invariant, with positive reflected forms in each coordinate. Use site mirrors at integer lattice positions and opposite sites $N/2$ apart. For Wilson plaquettes one can condition on all tangential links in the two mirrors. No elementary face meets both open halves. The conditional integrations on the two halves are reflected copies and give an absolute square. First do this on an even time ring and then take its vacuum limit. See [Menotti and Pelissetto](https://www.sciencedirect.com/science/article/pii/0920563288901715) for site reflection positivity and [the transfer calculation](../../quantum/wilson-slabs.md) for positive time steps. Only coordinate mirrors enter. A continuous-time Hamiltonian can use these estimates whenever its spatially reflected label pairings are limits of these positive forms at fixed spatial lattice, for example [time-slice words of bounded spatial loops](wilson-time-limit.md).
2. A centered positive-time label $F_a$, supported in a fixed physical region, represents $x_a$ in the time-reflected Hilbert space. Its physical norm is bounded. In **each spatial direction used**, require a bound $B$ on its two spatially reflected squared norms at some fixed physical separation beyond its support. Precisely, with $R_i$ the geometric reflection about zero, $\tau$ a shift in sites along $i$, and $aq_0$ tending to a fixed buffer greater than the support radius, require
   $$
   0\le \mathbb E_a[\overline{R_i F_a}\,\tau_{\pm 2q_0} F_a]\le B.  \tag{1}
   $$
   These are separated correlations. They follow, for instance, from convergence for these reflected pairs of compact probes. The unreflected path variance may diverge. Time shifts or reflections of the entire label do not change (1).
3. For each fixed time $t\ge0$ and bounded spatial displacement $z$ assume convergence
   $$
   \langle x_a,U_a(z_a)e^{-t_aH_a}x_a\rangle
   \longrightarrow \langle x,U(z)e^{-tH}x\rangle                 \tag{2}
   $$
   along lattice approximations $z_a\to z$, $t_a\to t$ (use the identity for $t=0$). This includes the finitely many displacements from finite differences. Prepared vectors with an initial positive time buffer avoid contact singularities. For the conclusions about the whole theory assume such local vectors have dense linear span in the centered vacuum sector of [§3 of the flux argument](local-flux.md#3-a-proof-in-infinite-space). For the single longitudinal slice result in §5 require in addition that the rotation of any limiting test vector by a spatial rotation has such representatives. This last property holds if all rotated compact continuum tests admit the stipulated convergence. It does not follow from cubic lattice symmetry alone.

All counted levels below refer to the neutral sector. By [the exact selection rule](local-flux.md#1-what-a-local-measurement-can-do) the local vectors are already in it. The argument also works without flux labels if all levels are counted.

## 2. A bound on the translated correlations

Fix $d=1,2$ or $3$ coordinate directions. Take an even number of sites $s$ with $as\to\ell>0$. For these directions form
$$
 D_{i,a}=U_a(as e_i)+U_a(-as e_i)-2I,\qquad
 X_a=\prod_{i=1}^{d}D_{i,a}\,x_a .
$$
For each $t\ge0$ the kernel on these coordinates satisfies
$$
 |C_a(t,z)|=|\langle X_a,U_a(z)e^{-t_aH_a}X_a\rangle|
 \le C_F(1+\|z\|_\infty)^{-4}.                                  \tag{3}
$$
Use the shortest periodic displacement in physical units. The constant may depend on the probe, units and $\ell$. It is independent of $a,L,t$. Derivatives in time, an energy gap and estimates on the speed of propagation are unnecessary.

**Interior estimate in a spatial mirror.** Work in the Hilbert space from reflection in direction $i$ and use the underlying real space if needed. Let $V(q)$ be the class of $F_a$ translated by $q$ sites, $q_0\le q\le q_1=N/2-q_0$. Its Gram matrix depends only on the sum of indices, by translation invariance. The diagonal is convex since
$$
 \|V(q-1)\|^2+\|V(q+1)\|^2-2\|V(q)\|^2=\|V(q+1)-V(q-1)\|^2 .
$$
The endpoints are exactly (1) by periodicity. Thus $\|V(q)\|\le\sqrt B$ throughout. This also applies to the spatially reversed label, with the two endpoint values interchanged. Transverse shifts are isometries of this reflected form.

Write $w_s(q)=V(q-s)+V(q+s)-2V(q)$. When $q\pm2s$ are interior or endpoints, the translated $w_s$ again have a Gram matrix depending on the sum. Expand $w_{2s}(q)=w_s(q-s)+2w_s(q)+w_s(q+s)$. The exact identity
$$
 \operatorname{Re}\langle w_s(q),w_{2s}(q)\rangle
   =4\|w_s(q)\|^2+\|w_s(q+s/2)-w_s(q-s/2)\|^2                   \tag{4}
$$
uses only the sum property, with $s$ even to keep the half steps integral. Cauchy–Schwarz gives $4\|w_s(q)\|\le\|w_{2s}(q)\|$. Double until the largest $2^j s\le r=\min(q-q_0,q_1-q)$, assuming $r\ge s$. The last norm is at most $4\sqrt B$, so
$$
 \|w_s(q)\|\le 16\sqrt B\,s^2/r^2.                               \tag{5}
$$
The [Lean identity](../../../ym/lean/ym_mass_gap/bending/local_flux.lean) works on nine points and iterates this bound.

**Two insertions.** Write $C_a$ as an expectation with the time-reflected label on the left and a time-shifted label on the right. Choose a spatial axis of greatest separation, $D=\|z\|_\infty/a\le N/2$ sites. Place a site mirror between them. The reflected left and the right centers are $\lfloor D/2\rfloor$ and $\lceil D/2\rceil$ steps from the mirror, up to interchanging them. Each has $r\ge\lfloor D/2\rfloor-q_0$. For $D\ge4(q_0+s+1)$ both second differences in this axis fit on their respective sides. Each is bounded by (5), with all other coordinate differences costing at most $4^{d-1}$ per label by the triangle inequality. Spatial reflection Cauchy–Schwarz gives a constant times $(s/D)^4$. At smaller $D$ use the time-Hilbert bound $4^{2d}\|x_a\|^2$. The small region has bounded physical radius. This proves (3). The two labels need not be spatial mirror images of one another.

## 3. Sparse momentum families are invisible

Let $\Pi_a(k)$ project onto a specified lattice momentum in the chosen $d$ coordinates, unrestricted in the others. The spacings are $2\pi/L$. Finite Fourier inversion gives
$$
 L^d \langle X_a,\Pi_a(k)e^{-t_a H_a}X_a\rangle
 = a^d\sum_z e^{-ik\cdot z} C_a(t,z).                             \tag{6}
$$
Since $4>d$, (3) bounds the right side in absolute value by a common $A_F$. At $t=0$ this yields, for any set of $K_a$ distinct momenta,
$$
 \left\|\Pi_a(\mathrm{set})X_a\right\|^2
       \le A_F\,K_a/L^d .                                        \tag{7}
$$
All multiplicities are included. A finite-rank projection commuting with translations uses at most its rank in momenta. Products of operators with definite momenta add their momenta modulo the lattice, while homogeneous evolution keeps them. For two mode sets it is the size of their sum set that matters. One cannot apply (7) to an arbitrary subspace of small dimension without controlling its translates.

**Remove the differences.** In the continuum $D=\prod_i(U(\ell e_i)+U(-\ell e_i)-2)$ has multiplier $\prod_i(2\cos(\ell p_i)-2)$. Its kernel on the centered sector is zero by [the boost argument](local-flux.md#3-a-proof-in-infinite-space). More explicitly,
$$
 B_j=(I-(-1)^d D/4^d)^j,\qquad B_j x\longrightarrow0 .
$$
Indeed the normalized positive multiplier is in $[0,1]$ and is strictly positive almost everywhere for the scalar spectral measure of $x$. For fixed $j$, the analogous $B_{j,a}$ uses a finite number of translates, and $\|B_{j,a}x_a\|\to\|B_j x\|$. Also $I-B_{j,a}$ factors as a uniformly bounded polynomial (for this fixed $j$) times $\prod_i D_{i,a}$. It commutes with the projections in (7). Thus first taking the cutoff limit and then $j\to\infty$ gives
$$
 \boxed{ K_a=o(L^d)\quad\Longrightarrow\quad
     \|\Pi_a(\mathrm{set}) x_a\|\longrightarrow0. }               \tag{8}
$$
The explicit rate (7) is for differenced probes. There is no universal rate asserted for (8). Both estimates allow the selected modes to depend on the cutoff. In particular every normalized family concentrated up to $o(1)$ in norm on such a set converges weakly to zero against the fixed local probes. Uniformity over the chosen modes holds separately for each convergent probe family.

## 4. A lower bound on the number of occupied momenta

Let $m=\inf(\operatorname{spec}H\cap(0,\infty))$ in a nontrivial vacuum theory. A threshold need not be an eigenvalue. Let $K_a(M)$ count distinct three-momenta with **some** neutral energy in $(0,M)$ in physical units. Then
$$
 \boxed{\quad \liminf_a\frac{K_a(M)}{L^3}
 \ \ge\ \frac{(M^2-m^2)_+^{3/2}}{6\pi^2}.\quad}                  \tag{9}
$$
In fact the occupied points fill the open ball of radius $\sqrt{M^2-m^2}$ up to a fraction tending to zero when $M>m$. The bound counts at most one per momentum even for an interacting continuum. No scattering or particle assumption is used.

**Why individual grid points are controlled.** Use $d=3$. For $k_a\to k$ the right side of (6) converges to the ordinary spatial Fourier integral by (2), (3) and dominated convergence applied to piecewise constant cells. This holds for every sequence of approximating grid points. The resulting function of $k$ is continuous. For a fixed $t_*>0$ use polynomials in $e^{-t_* E}$, rounding the time step and using its multiples. Equation (7) bounds the error of uniform approximation after multiplication by $L^3$. Consequently, for every continuous energy filter $g$ of compact support in $(0,M)$,
$$
 L^3\langle X_a,\Pi_a(k_a)g(H_a)X_a\rangle\longrightarrow b_{x,g}(k),
 \qquad
 b_{x,g}(k)\,\frac{d^3k}{(2\pi)^3}
    =\langle Dx,\mathsf E_{\mathbf P}(d^3k)g(H)Dx\rangle .        \tag{10}
$$
Here $b_{x,g}$ is continuous. For exponential filters the measure identity is Fourier inversion against smooth compact momentum tests. Uniform approximation then gives it for $g$ (use the same polynomial of the actual rounded time, whose uniform error tends to the same bound). The convergence on grid points is locally uniform by subsequence compactness. This step is essential. Weak convergence of measures alone would allow every other grid point to be missing.

Choose a single continuous $g$ zero outside $[0,M]$, strictly positive on $(0,M)$ and zero at its ends, for example $E(M-E)$ inside. Equation (10) holds also for this filter by the same uniform approximation. Wherever any such limiting density is positive, all nearby grid points eventually have a neutral level in $(0,M)$. More precisely, every compact subset of the union $\mathcal O$ of these positivity sets over all probes is eventually covered, by compactness. Away from the zero planes of $D$ one can divide by the squared multiplier to use the **undifferenced** probe density there.

**Why there cannot be a missing positive-volume set.** The vectors $Dx$ have dense span in the centered sector by the kernel argument of §3. Hence $\mathsf E\{0<p^0<M,\ \mathbf p\notin\mathcal O\}=0$, by (10), positivity of $g$ and density. For clarity, here is the required converse to this null-set assertion from Poincaré covariance.

Take a positive Lebesgue measure set $A$ in the ball of radius $\sqrt{M^2-m^2}$. Restrict it to a smaller shell $0<r_-<|\mathbf p|<r_+<\sqrt{M^2-m^2}$ retaining positive measure. There is a nonzero vector spectrally supported on $0<p^0<\sqrt{M^2-r_+^2}$ by the definition of $m$. Every nonzero four-momentum there has invariant mass $\mu<\sqrt{M^2-r_+^2}$. For each such momentum first rotate it uniformly, then boost in axis 1 with any strictly positive rapidity density, then rotate uniformly again. With positive probability the first rotation leaves transverse length $b<r_-$ and nonnegative longitudinal component. On the positive-longitudinal branch the boost scans every radius $r\in(r_-,r_+)$ with nonzero smooth Jacobian since $dp'_1/du=p'^0>0$ and $r^2=b^2+(p'_1)^2$. This works at rest and on the light cone. The final rotation makes the direction uniform. Thus $A$ is hit with positive probability, at energy $\sqrt{\mu^2+r^2}<M$. Integrate against the vector's spectral measure. If the projection onto this target were zero, covariance would give zero for every Lorentz transform of it, a contradiction.

It follows that $\mathcal O$ has full measure in the ball. Exhaust its intersection with the ball from within by finite unions of closed boxes, whose lattice counts divided by $L^3$ converge to their volume divided by $(2\pi)^3$. This proves (9). In particular $m=0$ would demand at least $M^3/(6\pi^2)$ occupied momenta per unit volume below **every** $M>0$. An upper bound strictly below this at any one $M$ along a subsequence forces $m>0$.

## 5. A test at just one fixed nonzero component

Assume rotated probes as in §1. Fix $k\ne0$ in physical units and **any** sequence of lattice longitudinal momenta $k_a\to k$. Count transverse momenta with at least one neutral level below $M$ and above zero at that longitudinal component, writing this count as $K_a(M;k_a)$. Then
$$
 \boxed{ \liminf_a \frac{K_a(M;k_a)}{L^2}
       \ \ge\ \frac{(M^2-m^2-k^2)_+}{4\pi}. }                     \tag{11}
$$
One cannot simply intersect a three-dimensional set of full measure with a prescribed plane. Instead choose $\ell$ so small that $\ell M<2\pi$ when $0<|k|<M$. The only zero planes of $D$ in the ball are the coordinate planes. At almost every radius $r$ in the ball there is a point in $\mathcal O$ off these planes by spherical integration. The undifferenced density of the witnessing vector is continuous and positive near that point. Rotation carries it to any other point of that radius off the planes. The rotated probe has a continuous density there by (10), and the two versions agree pointwise since they agree almost everywhere in a neighborhood. Thus in the slice $p_1=k$ almost every transverse momentum in the disk is covered. Indeed its area element in radial coordinates is $r\,dr\,d\theta$, and the two transverse axes have area zero. Every compact union of interior rectangles in that open covered set stays covered also at $k_a$ for large boxes. Counting with grid spacing $2\pi/L$ proves (11).

Two useful consequences follow. Let $e_a(k_a)$ be the infimum of neutral excitation energies in that longitudinal sector, allowing all transverse momenta. Then
$$
 \limsup_a e_a(k_a)\le\sqrt{k^2+m^2}.
$$
If one could prove even along a subsequence $e_a(k_a)\ge |k|+\delta$ for some fixed $\delta>0$, then
$$
 \boxed{\quad m\ge\sqrt{2|k|\delta+\delta^2}.\quad}               \tag{12}
$$
More generally one may ignore $o(L^2)$ exceptional **transverse momenta** in that single sector. One may even allow a nonzero density $c=\liminf_a K_a(M;k_a)/L^2$, obtaining $m^2\ge M^2-k^2-4\pi c$ when the right side is positive. Only **one** choice of $M>|k|$ is needed. The test deliberately avoids $k=0$, where a longitudinally invariant remainder can live. Extra lattice levels invisible to local probes can make this sufficient test fail in a gapped theory.

**A sufficient inequality in the original variables.** In the continuous-time model take $d\rho_a=\Psi_a^2dU$, $U_a(ae_1)f=e^{iak_a}f$, impose gauge and seam invariance, and work in physical energy units. The simplest sufficient test becomes
$$
 \kappa_a\int |\nabla f|^2\,d\rho_a
      \ \ge\ (|k|+\delta)\int|f|^2\,d\rho_a                       \tag{13}
$$
for that one sequence of longitudinal characters. For the Wilson transfer use the normalized norm bound $e^{-t_a(|k|+\delta)}$ on that subspace at any allowed time $t_a>0$. The coefficient of $|k|$ is fixed by the limiting speed of light, here one. A cone estimate with a smaller slope or merely the cone bound itself cannot give (12). The [weak-box comparison](growing-box.md) and [geometric cost](gauss-cost.md) do not prove (13) on a physical refinement trajectory.

## 6. A check on what the test can distinguish

For a free scalar field the one-particle dispersion is $\sqrt{|\mathbf p|^2+m^2}$. One particle realizes every interior point of the ball. A multiparticle state cannot lower this threshold for a given total momentum. Both counts are saturated in the continuum. For $m=0$ the longitudinal threshold is $|k|$ exactly. The missing ingredient for pure Yang–Mills is a **strict** excess or a demonstrable shortage of the required moving neutral states. Either would be a dynamical theorem. Neither follows just from charge selection, spatial reflection positivity or a census of the eight wells.
