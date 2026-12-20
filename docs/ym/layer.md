# The transverse response of a full Wilson layer

[Column calculation](strand-cost.md) · [Global displacement bound](layer-orbit.md) · [Lean audit](../../ym/lean/ym_mass_gap/layer/audit.lean) · [Numerical test](../../ym/experiments/layer.py)

## 1. What changes on integrating an entire direction?

Here we integrate all links in one direction in four-dimensional SU(2) Wilson theory. Each spatial layer of the deleted variables is a three-dimensional spin system. Its two external fields are the two configurations of retained links on the adjacent slices. When the deleted direction is time, this gives the gauge-averaged electric kernel of the physical transfer matrix. The result below is a **paper calculation** for this actual integral, including the response to two different boundary fields.

Let $E$ contain the three positive edge directions on the cubic torus of even side $L\ge4$ with $V=L^3$ sites. Use probability Haar on $S^3$ and the real quaternion dot product. For group-valued edge fields $A,C$ write
$$
 Z_b(A,C)=\int\exp\left[-\frac b2\sum_{e=xy}|q_x-A_e q_y C_e^{-1}|^2\right]\prod_x dq_x .
$$
Each term is precisely the temporal Wilson deficit times $b$, by choosing the orientation of the temporal links. Take $Z_0=Z_b(I,I)$, where the subscript zero denotes zero background. The full one-step kernel also has spatial magnetic factors on each boundary, which cancel in its diagonal normalization.

For imaginary quaternion arrays $a,c$ on $E$ let $\|a\|^2=\sum_e |a_e|^2$. Say $a$ is transverse if its outgoing sum minus incoming sum vanishes at every vertex, in the flat frame. Write $A_b(a)_e=\exp(a_e/\sqrt b)$. The following limit is uniform in $L$, including changing profiles and supports, for transverse $a,c$ of norms at most $R$:
$$
 \boxed{\quad
 \frac{Z_b(A_b(a),A_b(c))}{Z_0}
 =\int_{SU(2)}\exp\left[-\tfrac12\sum_e|a_e-\operatorname{Ad}_g c_e|^2\right]dg
 + O_R\left(\frac{(1+\log b)^2}{b}\right).\quad} \tag{1}
$$
This takes $b\to\infty$ without holding the box fixed. The fixed bound on the **total** squared displacement is essential. The two sides of the physical transfer need not be the same. The same estimate holds for bounded complex values of a common scalar multiplying the profiles, using analytic continuation of the bilinear squares.

In particular the unnormalized cost of a transverse departure from the flat field survives the vacuum adjustment of the entire layer. In the **normalized** kernel the quadratic term cancels, including at finite cutoff. The leading difference on the physical orbit space is quartic in the boundary amplitudes. Both facts matter when testing a mass mechanism.

## 2. A reflected Gaussian inequality

The starting point is the Gaussian domination idea of [Fröhlich, Simon and Spencer](https://math.caltech.edu/SimonPapers/65.pdf) for spin systems. Here is the reflection proof allowing both orthogonal bond transports and affine shifts. For $R_e\in O(4)$ and arbitrary real vectors $h_e$,
$$
 Z(R,h)=\int e^{-b\sum_e|q_x-R_eq_y-h_e|^2/2}\,dq\le Z_0 . \tag{2}
$$
Allow every label used in the test, its inverse affine isometry and the identity as a finite alphabet on every edge. Pick a maximizing array with the fewest nonidentity bonds. Reflect in a pair of planes halfway between adjacent vertex layers. Split each crossing Gaussian by convolution into two half kernels on $\mathbb R^4$ with a common midpoint. The orthogonal map and translation on a seam act on this midpoint by a measure-preserving change of variable. Reverse the affine label if the edge points the other way. The integral is an inner product of two half amplitudes in the midpoint variables. Each squared norm gives the reflected double of that half with the seam labels set to identity. All interior reflections still use the alphabet. The sum of the two squared norms dominates twice the original integral. Both doubles must maximize. If any crossing bond had a nontrivial label, the combined count on the doubles would be strictly less than twice the minimal count. Every bond can be crossed. This proves (2). The spins on the two halves are never translated off their spheres.

At $R=I$ the law of the aligned layer will be denoted $\mathbb E_0$. With $d q$ the array $q_x-q_y$ and $H=d^*d$, (2) gives
$$
 \mathbb E_0 e^{b\langle h,dq\rangle}\le e^{b\|h\|^2/2}.
$$
Hence on the mean-zero subspace the covariance in any real spin component is at most $H^{-1}/b$, by taking second derivatives with $h=dH^{-1}f$. The diagonal of this inverse, extended by zero on constants, is bounded by one. Indeed with integer representatives $|k_j|\le L/2$, the eigenvalues $4\sum_j\sin^2(\pi k_j/L)$ are at least $16\|k\|_\infty^2/L^2$. Shell $n\ge1$ has at most $24 n^2+2\le26n^2$ points. Divide the sum of reciprocals by $L^3$ and sum to $L/2$ to obtain at most $26/32$.

Two consequences used below, for $\bar q=V^{-1}\sum_x q_x$ and deterministic mean-zero $f$, are
$$
 \mathbb E_0|q_x-\bar q|^2\le4/b,\qquad
 \max_x|f_x|^2\le\|df\|^2. \tag{3}
$$
The second follows by Cauchy–Schwarz against the Green function, summed over components. In particular $m=\mathbb E_0(q_x\cdot q_y)\ge1-8/b$ on a nearest-neighbor bond.

## 3. How much can the integrated spins cancel?

For a transverse $a$ with $\|a\|\le1$ let $J_a=\sum_e q_x\cdot(a_e q_y)$. We claim for $b\ge1$ that
$$
 \boxed{\qquad \mathbb E_0 e^{\pm bJ_a/8}\le e\, b^2 .\qquad} \tag{4}
$$
Here $e$ on the right is Euler's number. Right multiplication has the same bound. The dependence on $b$ is polynomial even for an arbitrarily large number of active bonds. A direct tilt using only $Z(R,0)\le Z_0$ would cost an exponential in $b$.

Set $t=1/8$, $c_e=\sqrt{1-t^2|a_e|^2}$ and let $R_e$ be left multiplication by $c_e+t a_e$. Put $s=\sum_e(1-c_e)\le1/64$. Write $D_R q=(q_x-R_e q_y)_e$ and split $L_R=D_R^*D_R=K+W$, with $W$ diagonal at each site, equal to the sum of the incident $1-c_e$ times the identity in four components. Then
$$
 (q,Kq)=\sum_e c_e|q_x-q_y|^2-2t J_a(q),\qquad
 (q,Wq)=2s\quad\text{on unit spins}.
$$
Transversality and skew symmetry imply that adding any constant vector to every $q_x$ leaves $J_a$ unchanged. Indeed the cross terms collapse to the divergence of $a$. On a mean-zero array $f$, subtract $f_x$ from $f_y$ in the skew product and apply (3):
$$
 |J_a(f)|\le\|a\|\max_x|f_x|\,\|df\|\le\|df\|^2 .
$$
Thus $K$ kills the constants and satisfies $K\ge H/2$ on their orthogonal complement. We may assume $a\ne0$, so $L_R$ is strictly positive.

**The determinant estimate.** Set $P=L_R^{-1/2}W L_R^{-1/2}$. Its eigenvalues are in $[0,1]$. The four generalized constant directions have eigenvalue one. The other eigenvalues together have sum at most $16s\le1/4$. To see this, compress the generalized quotient $W/L_R$ to the ordinary mean-zero arrays $F$. This means orthogonal compression of $P$ to $L_R^{1/2}F$, of codimension four. Its trace dominates the sum of the smallest $4V-4$ eigenvalues by expanding a basis in the eigenbasis of $P$. The compressed trace is
$$
 \operatorname{Tr}[(L_R|_F)^{-1}W|_F]\le 2\operatorname{Tr}[H_F^{-1} W|_F]\le16s,
$$
where restrictions of forms mean compressions. The last step uses four components, diagonal Green bound one, and $\sum_x W_{xx}^{(1)}=2s$.

For $\gamma=1-1/b$, (2) integrated over shifts implies
$$
 \frac{Z(R,0)}{Z_0} e^{(b-1)s}\le\det(I-\gamma P)^{-1/2}. \tag{5}
$$
Indeed expand (2) to put the term $b\|h\|^2/2$ on the right. Average with $\sqrt b\,h=\sqrt\gamma D_R L_R^{-1}W^{1/2}\xi$ for independent standard Gaussians $\xi$. On the left this gives $\exp[b\gamma(q,Wq)/2]$. On the right diagonalize $W^{1/2}L_R^{-1}W^{1/2}$, with the same eigenvalues as $P$, and integrate each normal variable. No spin law with shifted fields has to be approximated.

The logarithm of the right side is at most $2\log b+1/4$, since on the small eigenvalues $-\log(1-\gamma x)\le2x$. On the other hand
$$
 \frac{Z(R,0)}{Z_0}
 =\mathbb E_0\exp\left[bt J_a-b\sum_e(1-c_e) q_x\cdot q_y\right]
 \ge e^{-bs}\mathbb E_0 e^{bt J_a}.
$$
The large factor cancels against the one in (5), leaving at most $2\log b+1/4+s$ in the log moment. Replace $a$ by $-a$ for the other sign. This proves (4).

Let $D=2\log b+2$. Applying the [two-sided moment estimate](../../ym/lean/ym_mass_gap/layer/current.lean) to $J=bJ_a$ yields
$$
 b^2\mathbb E_0 J_a^2\le 64(4D^2+16).
$$
For unit transverse $a$, the second derivative of $-\log Z_b(\exp(u a),I)$ at $u=0$ is $b m-b^2\mathbb E_0 J_a^2$. Here $u$ is unscaled. Thus the stiffness divided by $b$ tends to one uniformly in the transverse mode. A pure gradient has zero cost to second order by change of frame. This explains why transversality was necessary.

## 4. A single global rotation remains

Use a scalar $z$ multiplying both profiles, allowed to be complex in a fixed disk. The real skew maps $B_e q=a_e q-q c_e$ here use $c$ for the **second profile**, independent of the square roots in §3. They satisfy $\sum_e\|B_e\|_{\rm op}^2\le4R^2$. Define $g=\bar q/|\bar q|$, which is Haar by global symmetry. The exceptional set $\bar q=0$ has measure zero by conditioning on any one spin. Expanding the change in the exponent gives
$$
 X+Y= z\sqrt b\sum_e q_x\cdot B_e q_y+
 b\sum_e q_x\cdot\left[e^{zB_e/\sqrt b}-I-zB_e/\sqrt b\right]q_y .
$$
Let $Y_0=-z^2\sum_e|B_e g|^2/2$. We give the error estimates to specify the uniformity of (1).

* $|Y|,|Y_0|$ are bounded by a constant depending only on the two norm and radius bounds. The power series after the linear term is bounded per edge by $C\|B_e\|_{\rm op}^2$ after multiplying by $b$.
* For every fixed $p\ge1$, $\|X\|_p=O_{p,R,z}((1+\log b)/\sqrt b)$ and $\mathbb E e^{2|X|}=O_{R,z}(1)$ for large $b$. Indeed for a normalized left or right profile (4) gives $\Pr(b|J_a|/8>D+u)\le e^{-u}$, $u\ge0$. Use the triangle inequality and Cauchy–Schwarz for the two profiles.
* By (3), $\|q_x-g\|_2\le4/\sqrt b$. Also $\mathbb E_0[q_x-g\mid g]=(\mathbb E_0|\bar q|-1)g$ by translation and global rotation, and $1-\mathbb E_0|\bar q|\le4/b$. Thus $\|Y-Y_0\|_2=O_{R,z}(1/\sqrt b)$ and $\mathbb E_0[(Y-Y_0)e^{Y_0}]=O_{R,z}(1/b)$. For the latter assertion, expand the quadratic spin term about $g$. Single errors use the conditional mean, double errors use Cauchy–Schwarz. The cubic power of $B_e$ is skew and vanishes between identical vectors, so even one spin difference buys the extra $b^{-1/2}$ needed for that term. Powers of order at least four already cost $O(1/b)$ in total.
* $\mathbb E_0[X e^{Y_0}]=0$ exactly. For each bond separately reflect the torus to swap its endpoints, leaving the global mean unchanged. Its skew product reverses sign. This argument does not require the profiles themselves to be reflection symmetric.

Taylor expansion of $e^Y$ about $Y_0$ now costs $O(1/b)$ in expectation. The term $X(e^Y-e^{Y_0})$ costs $O((1+\log b)/b)$ by Cauchy–Schwarz. The rest costs at most $C\mathbb E_0[|X|^2e^{|X|}]=O((1+\log b)^2/b)$ using the fourth moment. This proves (1), since $|B_e g|=|a_e-\operatorname{Ad}_g c_e|$. The constants can be taken uniform over a bounded complex disk. Hence fixed Taylor coefficients converge at the same rate by the circular integral formula.

## 5. The physical normalization

Write $F_b(a,c)=Z_b(A_b(a),A_b(c))/Z_0$ and
$$
 \mathcal K_b(a,c)=\frac{F_b(a,c)}{\sqrt{F_b(a,a)F_b(c,c)}}.
$$
This is also the diagonal normalization of the full physical transfer kernel. It is the inner product of two normalized transfer representatives prepared by half a step from definite boundary configurations. It does not divide the operator by its top eigenvalue. In particular it need not equal a stationary time correlation. For real bounded profiles the limiting denominator is bounded away from zero. The limiting kernel is
$$
 \mathcal K_\infty(a,c)=\frac{I(a,c)}{\sqrt{I(a,a)I(c,c)}},\qquad
 I(a,c)=\int\exp\left(\sum_e a_e\cdot\operatorname{Ad}_g c_e\right)dg.
$$
The limiting form retains a common color frame for every edge. Replacing the integral by independent rotations on each edge would give a different answer. For profiles with a single common color axis, $I=\sinh s/s$ where $s$ is the scalar profile inner product, with continuous value one at zero. This follows by integrating a uniform coordinate on the two-sphere.

Let $G(a)_{ef}=a_e\cdot a_f$. Averaging over the adjoint group gives zero for the first moment of the exponent and $\langle G(a),G(c)\rangle/3$ for its second moment. Indeed the average of $R c_e c_f^\top R^\top$ commutes with every rotation and has trace $c_e\cdot c_f$. Thus
$$
 \boxed{\quad -\log\mathcal K_\infty(za,zc)
 =\frac{z^4}{12}\|G(a)-G(c)\|_{\rm HS}^2+O_R(z^6).\quad} \tag{6}
$$
This is a nonlocal response even when the profiles are spatially separated. Each Gram pairing can be computed as the squared norm of a $3\times3$ matrix, independently of the volume. At finite $b$, independent global conjugation of the two boundaries kills the mixed quadratic term, and symmetry under interchanging the boundaries cancels both pure quadratic terms upon normalization. The coefficient of $z^4$ in (6) changes by at most $O_R((1+\log b)^2/b)$ at finite large $b$. To apply the coefficient estimate, take a fixed small complex disk where all three limiting factors are within $1/4$ of one. Equation (1) then gives the same analytic logarithm branch for all sufficiently large $b$. Equal Gram matrices can still differ by an orientation reversal. No claim is made that the quartic term separates all orbits.

## 6. The test and what is missing

The [simulation](../../ym/experiments/layer.py) uses a red-black heat bath in the exact flat-background spin layer. If the local field has length $k$, draw $u$ from a gamma law of shape $3/2$ and rate $k$ and accept on $[0,2]$ with probability $\sqrt{1-u/2}$. The axial coordinate $1-u$ then has the correct tilted Haar law. Integrate one global rotation analytically per observation. Test a unit cosine in direction 1 varying along direction 2. A second cosine varying along direction 1 has zero circulation and is a pure gauge, so its one-sided ratio is exactly one. The [data](../../ym/data/layer.txt) report 20 batches of 120 draws after 300 warmup sweeps. Batch errors omit equilibration and systematic effects.

| Side | $b$ | Stiffness divided by $b$ | One-sided ratio | Diagonal ratio | Normalized overlap with flat |
|---|---:|---:|---:|---:|---:|
| 4 | 3 | 0.80184 | 0.67003 | 0.50253 | 0.94518 |
| 8 | 3 | 0.78526 | 0.67531 | 0.50730 | 0.94814 |
| 4 | 48 | 0.98811 | 0.61016 | 0.43555 | 0.92454 |
| 8 | 48 | 0.98695 | 0.61050 | 0.43601 | 0.92457 |
| Any | Limit | 1 | 0.60653 | 0.43233 | 0.92245 |

The error estimate concerns a fixed norm ball in **rescaled** boundary coordinates. At ordinary fluctuation size per bond its radius would grow as $\sqrt V$. Nor is a limit of individual matrix elements a statement about powers of the operator at time of order $1/a_{\rm lat}$. In particular the spatial factors that cancelled in the diagonal normalization are needed again when integrating the intermediate configurations. A mass gap cannot be inferred by exponentiating (6).

Run `./verify.sh ym-layer`. The [reflection inequality and minimizing argument](../../ym/lean/ym_mass_gap/layer/reflection.lean), [precision estimates](../../ym/lean/ym_mass_gap/layer/precision.lean), [two-sided variance bound](../../ym/lean/ym_mass_gap/layer/current.lean), [response and Gram algebra](../../ym/lean/ym_mass_gap/layer.lean) and [global orbit estimates](../../ym/lean/ym_mass_gap/layer/orbit.lean) have 18 audited theorem roots. The Wilson disintegration, construction of the reflected seam functions, Fourier bound, compression and Gaussian determinant argument, and analytic expansion are on paper. This is a finite lattice result. No proof of a continuum theory or of its mass gap is claimed.
