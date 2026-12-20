# What two Wilson links can detect

[Odd observables](odd.md) · [Local plaquette tests](plaquettes.md) · [Bridge fluctuations](../ym/feedback.md)

**Paper argument for review.** On a four-dimensional isotropic $SU(2)$ Wilson lattice take half trace, normalized Haar measure and coupling $\beta\ge0$. Fix all links except two sharing exactly one face. The following bound is uniform in the volume and in the exterior links, including configurations at which the total field on one link vanishes. Set

$$
K=\min\{32\beta^2/9,85\beta\},\qquad
\rho=\sqrt{K/(1+K)} .
$$

Write $q,y$ for the free links. In the conditional two-link law, every square-integrable function of $y$ satisfies

$$
\boxed{\operatorname{Var}(\mathbb E[g(y)\mid q])
\le K\,\mathbb E\operatorname{Var}(g(y)\mid q).} \tag{1}
$$

Thus every pair of centered functions of the individual links has absolute correlation at most $\rho$. At large $\beta$ the loss $1-\rho$ is of order $1/\beta$, and this order is necessary in an exterior-uniform estimate. The constants are conservative. The proof uses the spherical geometry of a single Wilson face.

A one-link heat bath is a conditional expectation and hence an orthogonal projection. Its own spectrum is contained in $\{0,1\}$. What matters in (1) is the angle **between** two conditional projections. Below we derive a physical restriction on surviving states and explain what this angle leaves open.

## 1. Conditional geometry

Assume a regular lattice with no repeated edges within a plaquette, for example a periodic lattice with all periods at least four. Identify a link with a unit quaternion in $S^3$. Multiplication by a fixed unit quaternion on either side and inversion are orthogonal transformations of $\mathbb R^4$. Thus the common plaquette is a dot product after an orthogonal change of variable on one link. All other touching plaquettes give linear fields. Up to normalization the two-link density is

$$
 \exp(h\cdot q+k\cdot y+\beta q\cdot y).
$$

No estimate on $h,k$ is needed. This calculation also applies to a conditional Gibbs specification at fixed cutoff. It does not apply to an arbitrary effective action produced by integrating other links first.

Let $Z(s)=\int_{S^3}\exp(su\cdot y)\,dy$ for a unit vector $u$, $m=(\log Z)'$, and $X=u\cdot y$. Integration of the weighted divergence of $\nabla X$ gives $3m=s\mathbb E(1-X^2)$. In particular $m/s$ is nonincreasing for $s>0$. Indeed the derivative of $\mathbb E X^2$ is $\operatorname{Cov}(X^2,X)\ge0$ because the conditional mean of $X$ given $|X|=r$ is $r\tanh(sr)$, increasing in $r$. Consequently

$$
 \phi(z)=\log Z(\sqrt z)\quad\text{is concave},\qquad
 \|\operatorname{Cov}_s(y)\|_{\rm op}\le\min\{1/4,1/s\}.
$$

Here $\phi'(z)=m(\sqrt z)/(2\sqrt z)$. The transverse covariance is $m/s$ and the longitudinal one is $m'\le m/s$. At zero use the limit $m/s\to1/4$ and omit $1/s$.

Integrating $y$ gives the marginal law $\mu$ of $q$, with density proportional to $\exp[h\cdot q+\phi(|k|^2+\beta^2+2\beta k\cdot q)]$. Choose a two-plane containing $h,k$, extending their span if necessary, and let $z$ be the projection of $q$ to it. In coordinates $q=(z,\sqrt{1-|z|^2}\,\omega)$ with $\omega\in S^1$, spherical volume is a constant times $dz\,d\omega$. Thus $z$ has a log-concave density on the unit disk, with independent uniform angle. The squared spherical gradient is
$$
 |\nabla F|^2=(\partial_z F)^\top (I-zz^\top)\partial_z F+
     |\partial_\theta F|^2/(1-|z|^2).
$$

## 2. A weighted disk estimate

Let $e$ be any unit vector in the two-plane, $\delta(z)=1-e\cdot z$. We prove

$$
 \operatorname{Var}_\mu F\le\frac{128}{9}\int|\nabla F|^2\,d\mu,
 \qquad
 \operatorname{Var}_\mu F\le60\int\sqrt{\delta(z)}\,|\nabla F|^2\,d\mu . \tag{2}
$$

It suffices first to bound the variance of the angular mean $G(z)$. Take independent $z,w$ with the projected density $p$, put $x=(1-t)z+tw$, $d=w-z$, $u=t(1-t)$ and $A=I-xx^\top$. For $0<t<1$ the following two bounds hold almost surely,
$$
 d^\top A^{-1}d\le u^{-1},\qquad
 d^\top A^{-1}d\le\sqrt{\delta(x)}\,u^{-3/2}.
$$

In fact $A\succeq u dd^\top$ by subtracting the second moment of the two endpoints from the identity. For the weighted bound use $D=1-|x|^2\le2\delta(x)$. The endpoint constraints $|x-td|,|x+(1-t)d|\le1$ imply $|x\cdot d|\le D/(2u)$. The identity for the weighted mean of $|z-e|^2,|w-e|^2$ gives $u|d|^2\le2\delta(x)$. Hence
$$
 d^\top A^{-1}d=|d|^2+(x\cdot d)^2/D
 \le (2u+1/2)\delta(x)/u^2\le\delta(x)/u^2 .
$$
Take the geometric mean with the first bound.

For $t\le1/2$ the density of $x$ is at most $(1-t)^{-4}p(x)$. To see this, fix $x$ and replace $z$ by $(x-tw)/(1-t)$, paying Jacobian $(1-t)^{-2}$. Log concavity gives $p(z)p(w)\le p(x)\|p\|_\infty^t p(w)^{1-t}$. If $z_*$ maximizes $p$, integrate
$p(tz_*+(1-t)w)\ge\|p\|_\infty^t p(w)^{1-t}$ over $w$ to pay at most another $(1-t)^{-2}$. Our density extends continuously to the closed disk. For larger $t$ exchange the endpoints.

Integrate $d\cdot\nabla G(x)$ along the segment, use Cauchy–Schwarz in the metric $A$, then the triangle inequality in $L^2(p\otimes p)$. Since $2\operatorname{Var}G=\mathbb E|G(z)-G(w)|^2$, the two bounds for the variance have constants

$$
 2\left(\int_0^{1/2}[t(1-t)]^{-\alpha}(1-t)^{-2}dt\right)^2,
 \quad \alpha=1/2,\ 3/4
$$

multiplying the integrals of $\nabla G^\top(I-zz^\top)\nabla G$ with weights $1,\sqrt\delta$, respectively. With $v=t/(1-t)$ the first integral is $8/3$. The second is $\int_0^1 v^{-3/4}(1+v)^{3/2}dv\le4+4(2\sqrt2-1)/5$ by the chord bound. Its constant is below $60$. The computations apply to smooth functions on the sphere since the endpoints and connecting segment are in the open disk almost surely.

Jensen bounds the angular mean's gradient energy by the averaged horizontal energy. For the conditional angular variance use the unit circle Poincaré inequality, with constant one by Fourier series. The angular part of the spherical gradient suffices for both weights because $1-|z|^2\le\min(1,2\delta(z))\le 2\sqrt{\delta(z)}$. Adding the two variance components proves (2).

## 3. Price of predicting the other link

For $F(q)=\mathbb E[g(y)\mid q]$, differentiation of the normalized kernel and conditional Cauchy–Schwarz give

$$
 |\nabla F(q)|^2\le
 \beta^2\min\{1/4,1/|k+\beta q|\}
 \operatorname{Var}(g(y)\mid q).
$$

The function $F$ is smooth even for square-integrable $g$ since the fields are fixed and the positive smooth density on the compact space is bounded above and below. The unweighted bound gives $32\beta^2/9$. For $\beta>0$ take $e=-k/|k|$, or any direction in the plane if $k=0$. Minimizing $|q-re|^2$ over $r\ge0$ gives $|k+\beta q|^2\ge\beta^2\delta(z)/2$. The weighted bound now gives $60\sqrt2\,\beta<85\beta$. At $\beta=0$ the two links are independent. This proves (1).

**Check of the order.** Take opposite links on one face. Set the perpendicular links to the identity. The five other parallel neighbors of each active link may be chosen as a regular pentagon on a great circle of unit quaternions, containing the identity. The two sets are disjoint on a sufficiently large torus. Thus $h=k=0$. With $q_0,y_0$ their real coordinates, $\mathbb E[y_0\mid q]=m(\beta)q_0$ and each variance is $1/4$. These tests can be read as neighboring plaquette half traces using the respective identity staples. Every uniform $K$ in (1) must satisfy
$$
 K\ge\frac{m(\beta)^2}{1-m(\beta)^2}
 \ge\frac{\sqrt{\beta^2+4}-2}{4}.
$$
Indeed $m'=1-3m/\beta-m^2\le m/\beta$ gives both $1-m^2\le4m/\beta$ and $\beta m\ge\sqrt{\beta^2+4}-2$ for $\beta>0$. The conditional ratio varies continuously with the exterior, so nearby configurations also witness the loss. This rules out a coupling-independent angle for all exteriors. It does not preclude better bounds after averaging over exteriors.

## 4. Local elimination and odd probes

Unfreeze any number of disjoint pairs, with no plaquette meeting two pairs. Given the exterior, their joint law is a product. In each pair call the two members left and right. The conditional expectation between the two collections on centered functions still has norm at most $\rho$. Indeed decompose each factor into its constant and centered subspaces. On a nonempty tensor component the norm is at most $\rho$ to the number of centered factors, and distinct components stay orthogonal.

Let $P$ integrate all active links given the exterior. Let $P_L,P_R$ update just one side at a time by the exact conditional law. For $n\ge1$ this gives
$$
 \|(P_LP_R)^n W-PW\|_2\le
 \rho^{2n-1}\|W-PW\|_2.
$$
After the first projection each subsequent alternating projection contracts by $\rho$ on the complement of the exterior functions. All norms here are ordinary path norms. Each update uses at most the original support and the incident plaquettes.

For an [odd trial](odd.md) use a reflection-stable matched collection strictly inside the slab, with its incident faces still in the slab. The updates preserve pairing with outside tests because they are conditional expectations. If reflection preserves each side, they preserve oddness too. Otherwise average the sweep with its reflected conjugate to preserve parity, with the same bound. The squared price above $\|PW\|_2^2$ decreases to at most $\rho^{4n-2}\|W-PW\|_2^2$. Gauge-invariant functions remain gauge invariant by equivariance of the conditional laws. This implements the paired interior integration with constants independent of the number of active links. It need not improve a probe already measurable on the exterior.

## 5. A restriction on surviving states

Assume a stationary vacuum slice realization with the Wilson conditional laws at the cutoff, and transfer $T$ acting on slice functions. This applies to the ground-state chain at fixed finite spatial size with time unbounded. Extending the slice representation to a selected infinite-volume state is an additional question. The next one-step inequality itself uses only the conditional law and stationarity.

Pick spatial links $J$ at time zero with no common spatial plaquette and their copies at time one. The active pairs share temporal plaquettes. Freeze the other links, including the temporal links. Let $\mathcal B$ be this exterior and define
$$
 V_J(f)=\mathbb E\operatorname{Var}(f(X_0)\mid\mathcal B).
$$
For given exterior, write $v_0,v_1$ for the two conditional variances of the same slice function at times zero and one. The conditional variance of the difference is at least $v_0+v_1-2\rho\sqrt{v_0v_1}\ge(1-\rho)(v_0+v_1)$. Time reflection interchanges their means. Consequently
$$
 \langle f,(I-T)f\rangle
 =\tfrac12\mathbb E|f(X_0)-f(X_1)|^2
 \ge(1-\rho)V_J(f).
$$
Here time reflection must be a symmetry of the chosen state. Without that symmetry use the average of the two expected conditional variances.

For $g_j=T^j f$, $S_j=\|g_j\|^2>0$, positivity and contraction give $\langle g_j,Tg_j\rangle\ge S_{j+1}$. With a possibly different matching at each step,
$$
 \frac{S_n}{S_m}\le
 \exp\!\left[-(1-\rho)\sum_{j=m}^{n-1}\frac{V_{J_j}(g_j)}{S_j}\right].
$$
Thus a ratio bounded below over $n-m$ steps of order $1/a$ forces the average normalized conditional variance to be $O(a(1+\beta))$, since $(1-\rho)^{-1}\le2(1+K)$. Conversely a lower bound of order $a(1+\beta)$ on that average gives a strict loss over the block. The unproved part is such a lower bound for the propagated physical sources. It requires the relevant slice functions and must survive linear combinations.

This test leaves collective motion unresolved. A single matching can miss a reading supported entirely on its complement. Summing many raw link variances can overcount a joint reading, as the [product example](../ym/feedback/blocks.md) illustrates. Integrating a long chain of links can generate interactions beyond the two-field density in §1. The local angle therefore gives no estimate for a general many-link sweep or for the physical continuum gap by itself.
