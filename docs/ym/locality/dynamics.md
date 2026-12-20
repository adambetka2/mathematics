# A growing range of neutral correlations in the true vacuum

19 December 2026 · [Energy and log vacuum](polar.md) · [Longer disturbances](packets.md) · [Lean identities](../../../ym/lean/ym_mass_gap/locality/dual.lean)

**Paper proof for review.** On spatial SU(2) link tori of unbounded side, the two errors in a single variational comparison suffice for a quantitative Gaussian comparison in Euclidean time. The comparison uses a weak generator identity. It does not require the time evolution of a local function to stay local. We give first the general estimate and then the explicit correlation of a bounded gauge-invariant observable. The last note uses the same estimate to treat growing supports.

## 1. Statement for one plaquette

Use the notation of [the energy estimate](polar.md), with
$$
 m=\min(\lfloor N/3\rfloor,\lfloor h^{-1/4}\rfloor),\qquad
 \mathcal H=hH=-h\Delta-2h g\cdot D .
$$
Thus the ground-transformed semigroup is $P_t=e^{-t\mathcal H}$, and the time t here is in units reciprocal to **h times the electric Hamiltonian**. We always use the true normalized positive ground state. Its probability measure is invariant for this symmetric Markov semigroup by conjugating the Schrödinger semigroup by the positive ground state. The product of invariant link Laplacians is elliptic on a compact manifold. Equivalently, all the integrations below follow from the positive-time heat equation and the ground-state integration by parts. Take m sufficiently large.

For fixed real $\lambda\ne0$ and any plaquette p consider
$$
 f(U)=\operatorname{sinc}\left(\lambda\,\frac{|\operatorname{Im} U_p|}{\sqrt{2h}}\right),\qquad
 D_f(t)=\langle f P_t f\rangle-\langle f\rangle^2 ,
$$
where $\operatorname{sinc}(x)=\sin(x)/x$ with its value 1 at zero. Put $s(k)^2=4\sum_j\sin^2(\pi k_j/N)$, $u_k=s(k)/\sqrt8$ and
$$
 c_N(t)=\frac1{3N^3}\sum_k u_k e^{-2tu_k},\qquad \sigma_N^2=c_N(0).
$$
Then uniformly for $0\le t\le m$,
$$
 \boxed{\displaystyle
 D_f(t)=e^{-\lambda^2\sigma_N^2}
 \left(\frac{\sinh(\lambda^2 c_N(t))}{\lambda^2 c_N(t)}-1\right)
 +O_\lambda\!\left(\frac{\log(2+t)}m\right).
 } \tag{1}
$$
In particular, along any $m\to\infty$, $t\to\infty$ with $t^8\log(2+t)=o(m)$,
$$
 t^8D_f(t)\longrightarrow
 \frac{\lambda^4 e^{-\lambda^2\sigma_\infty^2}}{3\pi^4}.
 \tag{2}
$$
Here $\sigma_\infty^2$ is the limiting Brillouin zone integral of $u/3$. The power in (2) describes an expanding range in cutoff units. It is compatible with a strictly positive physical mass. The proof makes no uniform extrapolation to later physical times.

## 2. Two errors from the same energy difference

Use the windows of the energy estimate with a flat middle. For example take a product of sampled piecewise linear tents equal to one on the middle half, bounded by one, and zero beyond the ends, with slope at most $C/m$. Write $a_r$ for the translates before normalization, and $w_r=a_r/L$, where $L^2=\sum_r a_r(x)^2\asymp m^3$. All estimates in the energy proof apply. The label of a copy will be suppressed. In that copy set
$$
 Y=S W/\sqrt h,\quad X=aY,\quad T=\sqrt h Rg,\quad
 e=X+P a T,\qquad e'=aT+P^* X .
$$
In this note P without a time subscript is the **polar factor** of $A_0$, while $P_t$ is the time semigroup. A weight a acts at the base on faces and the start on links. Superscript $*$ denotes transpose. Set
$$
 C=A_0P^*=P A_0^*=\sqrt{A_0 A_0^*},\qquad
 F=\sqrt{-\Delta_{\rm lat}/8}
$$
on the face space, F acting as a scalar Fourier multiplier on every component. Thus $C=F\Pi$, where $\Pi$ projects onto the range of $A_0$, and $(F-C)P=0$. Each frequency except zero has two transverse directions per color.

Both errors satisfy
$$
 \frac1{L^2}\sum_r\langle\|e_r\|^2\rangle,\quad
 \frac1{L^2}\sum_r\langle\|e'_r\|^2\rangle
 \ \le\ E/h-\langle\operatorname{div} Z\rangle\ \le C_1 n/m^2. \tag{3}
$$
Indeed expand each square. The cross terms coincide and sum after division by $L^2$ to $2\langle g\cdot Z\rangle=-\langle\operatorname{div}Z\rangle$. Bound the other terms by the energy using the contractions P and $P^*$. This is the content of [dual_estimate](../../../ym/lean/ym_mass_gap/locality/dual.lean) after multiplying the fields by $\sqrt h$.

Fix a spatial center o. Take r uniformly over the $\asymp m^3$ translations with o in the middle quarter in each coordinate. Every such window is one on the cube of radius $m/10$ about o for m large, including adjacent links after decreasing the radius slightly. Denote an average in this choice and the ground law by $\mathbb E$. At *any* specified face or link,
$$
 \mathbb E|e_p|^2+\mathbb E|e'_l|^2\le C_1/m^2. \tag{4}
$$
For each orientation the sum over all r of its expected error at a site is independent of the site by translation covariance. Apply (3), divide by n, and use the cardinality of the selected translations. In particular no exchange of a supremum and a volume average is required. The comparisons below hold in mean absolute error over the selected translations, even when the observables depend on r.

## 3. Comparing derivatives

For a deterministic real face array $\phi$ define
$$
 u=\phi\cdot X,\qquad d=\sqrt h D u,\qquad q=R^*a A_0^*\phi,
 \qquad b(\phi)=\|1_{\{a\ne1\}} A_0^*\phi\|_2 .
$$
Use Euclidean spatial norms with the sum of block magnitudes for $\|\cdot\|_1$. Norms of random vectors explicitly include $\mathbb E$. Two elementary inequalities are
$$
 \|d-q\|_{L^2(\mathbb E)}
 \le C_1\left(\frac{\|\phi\|_2}{m}+\frac{\|\phi\|_1}{m^{3/2}}\right)=:J(\phi),
 \quad
 0\le\|A_0^*\phi\|_2^2-\|q\|_2^2\le2 b(\phi)^2. \tag{5}
$$
To prove the first bound, the part differentiating W gives the transpose of $a A'-A_0 a$ in the rotated frame. It has at most four incidences at either end of each scalar block and mean square $O(m^2 h+m^{-2})$ per block by the tree estimate. The contribution from differentiating S is bounded by the triangle inequality over p. For one block, $\langle\|D S_p\, W_p\|_{\rm HS}^2\rangle\le C_1 m h$ by path length and the plaquette second moment. Use $h\le m^{-4}$. The bound for q follows directly from the definition of b. Every field $R^* a v$ with deterministic link array v has zero divergence because the path to the start of a link avoids that link.

## 4. Static Gaussian comparison

Write $b_*(\phi)=\sup_r b(\phi)$ over the selected translations. We claim
$$
 \mathbb E_r\left|\langle e^{i\phi\cdot X}\rangle-
    e^{-\phi\cdot C\phi/4}\right|
 \le C_2\left[\frac{\|\phi\|_1}m+\|\phi\|_2(J(\phi)+b_*(\phi))\right].
 \tag{6}
$$
In fact put $v=R^*a P^*\phi$. Since $u=\phi\cdot e-\sqrt h\,v\cdot g$ and $\operatorname{div}v=0$, integration by parts against the ground density gives
$$
 \langle u e^{i\xi u}\rangle
   =\langle(\phi\cdot e)e^{i\xi u}\rangle+
    (i\xi/2)\langle(v\cdot d)e^{i\xi u}\rangle .
$$
By (4) the first error is at most $C_1\|\phi\|_1/m$ in translation average. Replacing $v\cdot d$ by $\phi\cdot C\phi$ costs at most $\|\phi\|_2(J(\phi)+b_*(\phi))$ since $v\cdot q=(P^*\phi)\cdot a^2 A_0^*\phi$. Multiply the identity by i and integrate the resulting scalar differential equation for the characteristic function from 0 to 1. The propagator of the homogeneous equation has magnitude at most one. This proves (6).

## 5. Time comparison in the energy form

Let $\theta,\eta$ be deterministic face arrays. Put $\phi_s=e^{-2sF}\theta$, $u_s=\phi_s\cdot X$ and
$$
 w_s=\exp\left(-\int_0^s\|A_0^*\phi_v\|_2^2\,dv\right)e^{iu_s}.
$$
For $|G|\le1$ let $v_s=P_{t-s}G$, using complex bilinear pairings. We have $|v_s|\le1$ and
$\int_0^t\langle\|\sqrt h Dv_s\|^2\rangle ds\le1/2$ by the energy identity for the modulus squared. Smooth data suffice. Differentiate $\langle w_s v_s\rangle$. The time derivative of $w_s$ contributes
$$
 \left\langle w_sv_s\left(-\|A_0^*\phi_s\|_2^2-2i F\phi_s\cdot X\right)\right\rangle .
$$
The other contribution is $i\langle w_s d_s\cdot\sqrt h D v_s\rangle$. Replace $d_s$ by $q_s$ here at total cost at most $(\int_0^t J(\phi_s)^2 ds/2)^{1/2}$ in translation average. Integrating by parts with $q_s$ makes this contribution
$$
 \left\langle w_s v_s (q_s\cdot d_s-2i\sqrt h\,q_s\cdot g)\right\rangle.
$$
The real coefficients cancel up to (5). For the imaginary coefficients the exact identity is
$$
 F\phi_s\cdot X+\sqrt h\,q_s\cdot g
 = (F-C)\phi_s\cdot e+(A_0^*\phi_s)\cdot e' .
 \tag{7}
$$
Here the use of scalar F allows scalar heat estimates without any assertion of locality for a transverse projection. For $G=e^{i\eta\cdot X}$ compare the final endpoint $\langle w_t G\rangle$ by (6) at $\eta+\phi_t$. The identity
$$
 \int_0^t\|A_0^*\phi_s\|^2ds=(\theta\cdot C\theta-\phi_t\cdot C\phi_t)/4
$$
follows from $CF=C^2$. The answer is
$$
 \boxed{
 \langle e^{i\theta\cdot X}P_t e^{i\eta\cdot X}\rangle
 \simeq
 \exp\left(-\frac{\theta\cdot C\theta+\eta\cdot C\eta+
                 2\eta\cdot C e^{-2tF}\theta}4\right).
 }\tag{8}
$$
Precisely, the translation average of the absolute error is bounded by the right side of (6) at $\eta+\phi_t$, plus a constant times
$$
 \left(\int_0^t J(\phi_s)^2 ds\right)^{1/2}
 +\int_0^t\left[
 b_*(\phi_s)^2+\frac{\|(F-C)\phi_s\|_1+\|A_0^*\phi_s\|_1}{m}
 \right]ds .
 \tag{9}
$$
For the term from $q_s\cdot(d_s-q_s)$ use Cauchy–Schwarz in s and the integral identity above. Its constant depends on $(\theta\cdot C\theta)^{1/2}$, bounded in both applications.

## 6. Scalar heat estimates with constants independent of the side

Here are details of the analytic bounds used in (9). All kernels are on the discrete torus. The scalar Poisson semigroup $L_s=e^{-2sF}$ is convolution by a probability measure. For any one lattice first difference $\partial$ and any pair $\partial,\partial'$,
$$
 \|\partial L_s\|_{1\to1}\le C_1/(1+s),\quad
 \|\partial\partial' L_s\|_{1\to1}\le C_1/(1+s)^2,\quad
 \|F L_s\|_{1\to1}+\|C L_s\|_{1\to1}\le C_1/(1+s).
 \tag{10}
$$
Indeed, the one-dimensional continuous-time nearest-neighbor heat kernel on the integers is even and decreasing away from the origin. Its first differences $p_j-p_{j+1}$ for $j\ge0$ solve the heat equation on a half-line with boundary derivative $-3(p_0-p_1)+(p_1-p_2)$ at 0. This system preserves positivity by the exponential of its bounded matrix after adding three times the identity. Thus the sum of absolute differences is $2p_0\le C_1(1+v)^{-1/2}$ at heat time v by the Fourier integral. Take products in three directions, periodize, and use the semigroup law for second differences. Subordination now gives the first two bounds. Explicitly for $s>0$ the scalar identity
$$
 e^{-2s\sqrt x}=\frac{s}{\sqrt\pi}\int_0^\infty v^{-3/2} e^{-s^2/v} e^{-vx}\,dv
$$
follows by Gaussian integration. Apply it to $x=-\Delta_{\rm lat}/8$ and substitute $v=s^2/u$. Finally $C L_s=2\int_s^\infty A_0 A_0^* L_v\,dv$ and $F L_s=2\int_s^\infty F^2 L_v\,dv$. The zero mode contributes nothing. Each second-order operator is a fixed sum of second differences, giving (10).

For $\theta$ supported in a bounded cube about o and bounded independently of N,
$$
 \int_0^t \|L_s\theta\|_2^2 ds\le C_1(1+t/n),\qquad
 b_*(L_s\theta)\le C_1/m . \tag{11}
$$
The first bound follows by summing $1/u_k$ off the constant mode as in [the trial](shear.md). For the second, the symbol of $A_0^* L_s$ has a uniform Lipschitz bound in the frequency angles for every $s\ge0$. Indeed the symbol of $A_0^*$ vanishes to first order at the origin and $x e^{-x}$ is bounded. Parseval applied to a one-step frequency difference times N bounds the $\ell^2$ norm after multiplying the kernel by the distance to o. In centered representatives, $N|e^{2\pi i x_j/N}-1|\ge4|x_j|$. A fixed number of bounded shifts preserves this estimate. The complement of the plateau has distance at least $c m$.

By (10) and (11), the square root in (9) is $O(1/m)$ for $t\le m$, and its integral term is $O(\log(2+t)/m)$. The right side in (6) at $\eta+L_t\theta$ is $O(1/m)$ for the same bounded support assumption on $\eta$.

## 7. A neutral signal and its coefficient

Choose $\theta$ and $\eta$ on the three imaginary components of p, with lengths $|\lambda|$, and integrate their directions independently with uniform probability on the unit two-sphere. Each averaged exponential is exactly f in every chosen window. The common rotation about the root disappears. In (8) the covariance of the three colors is scalar. Cubic symmetry and the two transverse directions give the diagonal block of $C L_t/2$ equal to $c_N(t)I_3$. The spherical average of $e^{-\lambda^2 c_N(t)\cos\gamma}$ is $\sinh(\lambda^2 c_N(t))/(\lambda^2 c_N(t))$. Subtract the squared mean from (6). This proves (1).

If $t\to\infty$ and $t/N\to0$, a Riemann sum in the rescaled momentum $t(2\pi k/N)$ gives
$$
 t^4 c_N(t)\longrightarrow
 \frac{4\pi}{3(2\pi)^3\sqrt8}\int_0^\infty r^3 e^{-r/\sqrt2}\,dr
 =\frac{\sqrt2}{\pi^2}.
$$
The centered symbol is comparable to distance from zero so exponential tails after rescaling are uniform by counting shells. Squaring this coefficient and multiplying by $1/6$ in the hyperbolic sine expansion proves (2). The absence of a term linear in $c_N(t)$ reflects the color averaging. A gauge-invariant local detector first sees a pair of free transverse fluctuations in this regime.

The statement concerns an explicit cutoff-dependent bounded probe. No continuum field normalization, continuation to a fixed physical time, or estimate for the later crossover has been used.
