# Two large stress probes and a fourth moment from local charges

20 December 2026 · [Gauge tensor search](gtg-search.md) · [One smoothed end](gtg-charge.md) · [Transverse Ward charge](stress-transverse.md) · [Invariant mass reading](stress-invariant.md)

**Paper result for review.** On the reconstructed stress of the Wilson hierarchy, in a phase and in the unselected reading, one has
$$
                   \boxed{\limsup_{t\to\infty}t^3 A(t)>0.}                \tag{1}
$$
Here $A(t)$ is the mean of $m^2/E$ in the actual spatially differenced energy pair. This includes the case where the stress itself has a massless pole. In that case the conclusion holds for the spin-two numerator alone, with the original denominator. A bound for both spacelike probes is the key gain over [the previous powers](gtg-charge.md). The argument takes place in the **physical** field theory. All radii below are in physical units.

The target for a gap by this method is $\limsup A(t)>0$. The last section gives a gapless control with the power three. It locates a limitation of the Ward identities used here.

**Lean scope.** [Five Lean theorems](../../../ym/lean/ym_mass_gap/shift/gtg_energy.lean) check the ring identity in (10), its vacuum expectation, the quadratic estimate, the fourth-moment implication and the scalar charge comparison in (12). Run `sh checks/gtg_energy.sh`. The inputs include adjoint symmetry, the energy and variance estimates, the bounds on the centered pairing and nested commutator, and the Ward and charge estimates. The spectral analysis, local field arguments and limit in (1) remain on paper. [Compact time filters](gtg-energy-filter.md) give the related bound for all late times.

## 1. Operators and the estimates to prove

Use $H$ for the nonnegative energy in one phase, $\Omega$ for its unit vacuum, $\partial_0 X=i[H,X]$ for infinitesimal translation of an operator, and $\mathcal E(X)=\|H^{1/2}X\Omega\|^2$. A superscript $\circ$ subtracts the vacuum expectation in the phase. Work with finite polynomials of compactly smeared fields on the common domain. In particular every time derivative is again such a polynomial, with the negative derivative of a test in one slot. We use the [pinned conservation, adjoint, tensor and local implementation laws](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L51-L143). No restriction of the fields to a sharp time is needed.

Take real smooth nonnegative compact probability bumps $g$ on time and $\chi,w$ on three-space. Use $g$ even and $\chi,w$ radial, with $w$ supported in a ball of radius $1/32$. For any pair of tensor indices put
$$
   T_{ab}(x)=T_{ab}(g\otimes\chi(\cdot-x)),\qquad
   w_R(x)=R^{-3}w(x/R),\qquad
   B=\int w_R(x) T_{00}(x)^\circ\,dx .
$$
Here $x$ is spatial and the second use of $T_{ab}$ means the physical Minkowski field paired with the whole spacetime test. Let $B'$ be the translate of $B$ by $R e_1$. Then, with constants uniform over the phases at large $R$,
$$
 \boxed{\quad
     \|B\Omega\|^2=O(R^{-6}),\quad
     \mathcal E(B^2)=O(R^{-13}),\quad
     \langle B^4\rangle=O(R^{-12}),\quad
     \|B' B\Omega\|=O(R^{-6}).
       \quad}                                                        \tag{2}
$$
These are absolute estimates. They do not assume rapid spatial clustering. Even when the first two-point bound is sharp, applying ordinary Cauchy with a uniformly bounded *unsmoothed* fourth moment would miss the last power in (2).

**Domain and uniformity.** The translation derivative on compact words follows by the [domain argument here](shift-charge.md#1-the-local-commutator-on-the-published-domain). Alternatively the joint vacuum distribution gives norm differentiability by taking finite differences in the squared norm. Hence each word on the vacuum lies in the domain of every required power of $H$. For fixed labels the joint tempered distributions at all phases form an equicontinuous family by character continuity, compactness and uniform boundedness on Schwartz space. Thus all fixed moments and translation derivatives of words with tests in compact families are bounded uniformly in phase. We apply this also to bounded relative translations of the tests. Integrals of translates below may first be taken inside the joint test functions. Multilinear identities for finite sums then pass by continuity on compact sets. This avoids applying an unbounded field to an arbitrary Hilbert space integral.

## 2. Two local spectral estimates

For a compactly supported Hermitian word $Y$ let $d\mu_Y(E,p)$ be the joint measure of $Y^\circ\Omega$, and let $d\lambda_Y(p)=\int E\,d\mu_Y(E,p)$. Its mass is $\mathcal E(Y)$. The spatial Fourier transform of its even part is
$$
 \operatorname{Re}\langle H^{1/2}Y\Omega,
                    U(x)H^{1/2}Y\Omega\rangle
            =\tfrac12\langle[Y,[H,Y(x)]]\rangle .
$$
The equality holds as a vacuum matrix element, since the two middle terms with $H$ on the vacuum vanish. The right side vanishes when the supports are spacelike, including the derivative. If the time and space diameters are at most $b$, this Fourier transform is supported in $|x|\le 3b$ and is bounded by $\mathcal E(Y)$. Fourier inversion gives a density bound $C b^3\mathcal E(Y)$ for the even part. The cone and vacuum uniqueness then give
$$
 \|Y^\circ\Omega\|^2=\int d\mu_Y\le C b\,\mathcal E(Y).                  \tag{3}
$$
Indeed on $|p|\le1/b$ integrate $1/|p|$ against the bounded even density. On the complement use $1/E\le b$. The centered measure has no atom at zero energy.

For a fixed local $Y$ and a smooth real compact weight $h$ put $Y_R(h)=\int R^{-3}h(x/R)Y(x)\,dx$. The same density bound gives
$$
 \|H^{-1/2} Y_R(h)^\circ\Omega\|^2
   \le C\int |p|^{-2}|\widehat h(Rp)|^2\,d^3p=O(R^{-1}).               \tag{4}
$$
Here and below the inverse vanishes on the vacuum. This is a bound for **any** local Hermitian polynomial in a fixed compact test family. The constant uses the diameter and $\mathcal E(Y)$, and finitely many seminorms of $h$. For a single component of stress smeared by a fixed smooth spacetime test, the stronger estimate is
$$
          \|H^{-1/2} T_{ab,R}(h)^\circ\Omega\|^2=O(R^{-3}).             \tag{5}
$$
Indeed [the positive tensor shell formula](stress-invariant.md#2-positive-shell-measures) bounds each component's diagonal measure by $C E^4\,d\nu(m)\,d^3p/(2E)$ before the fixed smearing. In the rest frame its boost costs at most $C(E/m)^4$ in squared amplitude, canceled by the $m^4$ in that normalization. The null formula has the same upper bound. The extra $1/E$ leaves a factor $O(E^2)$ and the fixed test has rapid decay. Spatial averaging therefore costs $O(R^{-3})$. For $T_{00}$ the numerator is exactly $|p|^4$, so without the inverse energy we have the first bound of (2) by $1/E\le1/|p|$. Also
$$
                         \mathcal E(B)=O(R^{-7}).                    \tag{6}
$$
The uniform polynomial growth required of $\nu$ follows from the uniform tempered two-point bounds by testing in a fixed nonzero spatial momentum annulus with expanding energy cutoff. Equivalently a Schwartz test whose Fourier transform is bounded below on that annulus and on $0\le E\le M+2$ can be chosen with seminorms bounded by powers of $1+M$. The annulus in the $00$ pair measures at least $c(1+M)^{-1}\nu([0,M])$.

## 3. Cancellation by translations and boosts

Set $D=[B,[H,B]]=-i[B,\partial_0 B]$. We prove
$$
 \|H^{-1/2}D^\circ\Omega\|\le C R^{-13/2},\qquad
                     |\langle[B,[B,D]]\rangle|\le C R^{-13}.          \tag{7}
$$
Conservation gives $\partial_0 B=-\sum_i\int(\partial_i w_R)(x)T_{i0}(x)\,dx$ in the convention of the pinned implementation. Thus $D$ integrates local brackets $i[T_{00}(y),T_{i0}(x)]$ against $w_R(y)\partial_i w_R(x)$. The bracket vanishes outside $|y-x|\le b_0$ for a fixed $b_0$.

Here are the two moment identities used inside such a bracket, for a Hermitian local word $Y(x)$ translated from a fixed bounded set about the origin. In the following spatial integrals a compact cutoff equal to one on a sufficiently large ball about $x$ is implicit.
$$
\begin{split}
 i\int [T_{00}(y),Y(x)]\,dy
     &=\partial_0 Y(x),\\
 i\int (y_j-x_j)[T_{00}(y),Y(x)]\,dy
     &=\delta_{K_j,x}Y(x).
\end{split}                                                        \tag{8}
$$
Here $\delta_{K_j,x}$ is the infinitesimal boost with velocity field $(t,z)\mapsto(z_j-x_j,t e_j)$, centered at $(0,x)$. To prove these, integrate the translates of $\chi$ first. The resulting spatial functions are one and $z_j-x_j$ on the relevant region since $\int \chi=1$ and its first moments vanish. Changes outside it commute with $Y(x)$. The boost charge has the additional current term $t g(t)T_{0j}$ with a spatial plateau. Its commutator is zero by the spatial translation law and $\int t g(t)dt=0$. To see this for a zero-integral profile, subtract the identities for two real unit-integral profiles. The same cutoff can be used after enlarging its plateau. This proves (8) on each letter and hence on products. Both right sides have zero vacuum mean by invariance. Acting on a single stress component the boost gives a finite linear combination of single stress components with fixed translated tests by tensor covariance. The tests include multiplications by the coordinates relative to the center of the boost.

Taylor expand $w_R(y)$ at $x$ in $D$ through degree one. The constant term in (8) acts on $T_{i0}(x)$. By symmetry and conservation $\partial_0 T_{i0}(x)=\sum_j\partial_{x_j}T_{ji}(x)$. Move the derivative onto $w_R\partial_i w_R$. This is a weight of size $O(R^{-8})$. The linear term is a boost of $T_{i0}(x)$ with weight $\partial_j w_R\partial_i w_R$, also $O(R^{-8})$. The integral Taylor remainder has one more inverse power of $R$ since $|y-x|\le b_0$. More precisely one obtains
$$
     D=R^{-5}\sum_l T^{(l)}_R(h_l)
             +R^{-6}\int Y_{s,R}(h_{s,R})\,d\theta(s).                 \tag{9}
$$
The first sum consists of single stresses with fixed compact smearings. The second uses a finite parameter measure over $z=y-x$ in its fixed ball, the Taylor parameter $v\in[0,1]$ and component indices. Its Hermitian word is $i[T_{00}(z),T_{i0}(0)]$ translated by $x$. Its weights are products of a derivative of $w(u)$ and a second derivative of $w(u+v z/R)$ times bounded factors in $z,v$. All supports and seminorms are uniform. The powers in (9) include the normalized spatial averaging factor $R^{-3}$. Now (5) for the first term and (4) for the second give the first bound in (7).

For the second bound, take any one local word $Y(x)$ on the right of (9). In the inner bracket $[B,Y(x)]$ only a fixed neighborhood of $x$ contributes, costing $O(R^{-3})$ from the weight. The resulting words have bounded support relative to $x$. In the outer bracket with $B$ expand $w_R$ again about $x$. The constant and linear terms have **zero vacuum expectation** by (8), now applied to the whole inner word. The remainder costs $O(R^{-5})$ by locality. All residual vacuum products are uniformly bounded on these compact test families. Hence $|\langle[B,[B,Y(x)]]\rangle|\le C R^{-8}$. Integrate against (9) to obtain the second bound of (7). No estimate of the sign of a local energy density enters these cancellations.

## 4. Closing the fourth-moment estimate

On the common domain, by expansion of commutators,
$$
 2\mathcal E(B^2)=\langle[B^2,[H,B^2]]\rangle
       = 4\operatorname{Re}\langle D\Omega,B^2\Omega\rangle
                             -\langle[B,[B,D]]\rangle.                \tag{10}
$$
In fact the operator on the left inside the expectation is $2BDB+B^2D+DB^2$. The vacuum piece of $\langle D\Omega,B^2\Omega\rangle$ is $2\mathcal E(B)\|B\Omega\|^2=O(R^{-13})$ by (6). Center the remaining $D$ and use the inverse-energy Cauchy estimate in (7). For $y=\sqrt{\mathcal E(B^2)}$ this gives
$$
             2y^2\le C R^{-13/2}y+C R^{-13}.
$$
Therefore $\mathcal E(B^2)=O(R^{-13})$. Apply (3) to $Y=B^2$ of diameter $O(R)$ and add $\langle B^2\rangle^2$. This gives $\langle B^4\rangle=O(R^{-12})$. Since $B$ and $B'$ commute at these spacelike supports,
$$
             \|B'B\Omega\|^2=\langle (B')^2\Omega,B^2\Omega\rangle
                       \le\langle B^4\rangle.
$$
This proves (2). The key use of positive energy is in (3), (4) and the pairing of the *centered* double commutator with the very quantity being bounded.


## 5. A physical bound on timelike weight

Let $Q_R$ implement spatial translation by a divergence-free vector field equal to $e_1$ on radius $R/4$, vanishing outside radius $R/3$, as in [the transverse charge proof](stress-transverse.md#2-a-spatial-translation-that-sees-only-spin-two). Use the same time support $|s|<R/8$ and integral one. For $R$ large the Ward commutator is exact on $B$ and zero on $B'$. We obtain
$$
 c R^{-7}\nu([0,1/R])
      \le |\langle B'\partial_1 B\rangle|
      \le 2\|Q_R\Omega\|\,\|B'B\Omega\|
      \le C R^{-6}\|Q_R\Omega\|.                                    \tag{11}
$$
For the first inequality it matters that the probes here use $T_{00}$. Before averaging, the connected spacelike pair at relative time $s$ and spatial radius $r>|s|$ equals
$$
 \int d\nu(m)\int\frac{d^3q}{2\omega}\,
     (m^2+q_1^2)^2 e^{-r\omega+s q_1},\qquad \omega=\sqrt{m^2+|q|^2}.
$$
Indeed the $00$ pair applies $(\partial_{\rm Euclidean\ time}^2-m^2)^2$ to the scalar Euclidean shell. Rotate the separation's spatial direction into Euclidean time, with $q_1$ now the old time momentum, then continue the old time as in [the transverse calculation](stress-transverse.md#3-a-lower-bound-on-the-other-side-of-the-commutator). The sign of $s$ is immaterial. The spatial derivative has one sign throughout the two supports, introducing $\omega$ times a direction cosine bounded below by a positive constant. Restrict to $1\le R|q|\le2$, $|q_1|\ge |q|/2$, $Rm\le1$. This gives the first inequality uniformly over the smearing, using nonnegative normalized bumps.

In particular, writing $d\sigma=m^2 d\nu_2$ on the positive timelike spin-two spectrum, a smooth fixed rescaled time profile gives for each fixed sufficiently large $N$
$$
    \boxed{\quad \nu([0,1/R])^2
               \le C_N R^4\int (1+Rm)^{-N}\,d\sigma(m).\quad}          \tag{12}
$$
This uses the transverse projection in the charge, whose squared vacuum norm is at most $C_N R^2$ times the integral. The null term and scalar sector contribute nothing to that norm. For the unselected law first integrate (11) in the phase, using the common upper bound from (2), and apply Cauchy before squaring. This proves (12) for the averaged measures without any interchange of a phase integral and a limsup.

If $\nu(\{0\})>0$ then $\limsup_{x\downarrow0}\sigma((0,x])/x^4>0$. Otherwise integration by parts on a sufficiently small fixed interval in (12), then polynomial growth on the rest, makes the right side tend to zero. At $a=\sqrt{t^2+1}$ the [positive invariant-mass test](stress-invariant.md#7-a-local-wilson-reading-for-both-spin-channels) and $D(t)\lesssim t^{-8}$ give
$$
                  A_2(t)\gtrsim t\,\sigma((0,1/a]).
$$
Taking $1/a$ along the successful sequence proves (1), including integer times by rounding $t$ down. If there is no pole, the [divergence of the integral of $A$](stress-transverse.md#1-the-pole-free-case) already gives (1), with infinite limsup. Positive Laplace transform ratios allow rounding in that case as well.

## 6. What power three can mean

Consider one free massless real scalar in four dimensions, its conformally improved stress, and the additional conserved improvement
$$
      c(\partial_\mu\partial_\nu-\eta_{\mu\nu}\Box)\phi,\qquad c\ne0 .
$$
This local symmetric addition has vanishing charges. At fixed time its $00$ component is a spatial Laplacian and its $0i$ component is a spatial derivative of the time derivative of $\phi$. Integrating against the translation plateaux gives a commutator supported away from the test. For a boost the extra linear spatial weight on the Laplacian is also killed, and for rotations the linear derivatives contract with an antisymmetric matrix. Thus the local implementation laws used here persist. The free wave equation makes the additional trace zero.

The linear and quadratic stresses create orthogonal particle numbers. The former gives a nonzero null atom, the latter a timelike spin-two measure proportional to $m\,dm$ by scaling and the nonzero traceless two-particle matrix element. For example in the pair rest frame the traceless spatial part contains the traceless square of the relative momentum. Hence $\sigma((0,x])$ is proportional to $x^4$. At large $t$ the null term gives $D(t)\asymp t^{-8}$ while the timelike numerator scales as $t^{-11}$ by rescaling $p$ and $m$ in the shell integral. It follows that $A(t)\asymp t^{-3}$. This tests sharpness of the Ward argument. It does not have the Yang–Mills short-distance trace anomaly or the pinned gauge-field hierarchy. A separate Wilson-specific constraint is needed for a positive edge.

