# The electric cost of moving one time step

[Two fluctuating boundaries](overlap.md) · [Divergence identities](../quantum/currents.md) · [Lean estimates](../../ym/lean/ym_mass_gap/overlap/energy.lean)

## 1. Two comparisons in the Wilson vacuum

Take a finite periodic cubic spatial lattice with even side lengths at least four. Use SU(2) with the unit three-sphere metric, Wilson half traces and equal temporal and spatial couplings $b\ge1$. Use infinite time at this fixed cutoff. Write $T$ for the ground-state transition and $Z,X,Y$ for three consecutive slices in temporal gauge. For a real gauge-invariant function set
$$
 L(f)=\mathbb E(f(X)-f(Y))^2=2\langle f,(1-T)f\rangle,\qquad
 Q(f)=\mathbb E\sum_e |\nabla_e f(X)|^2 .
$$
Here $Q$ uses the stationary marginal. The normalization of the Lie generators matters. Left multiplication by a unit imaginary quaternion generates a unit vector in this note.

**Fixed total degree.** For every restriction $f$ of a polynomial of total degree at most $d$ in all real link coordinates,
$$
 \boxed{\quad c_d Q(f)/b\le L(f)\le C_d Q(f)/b.\quad} \tag{1}
$$
There is no bound on the number of terms or the size of their union of supports. The constants are independent of the volume, the coefficients, their cancellations and $b$.

**Growing degree.** Let $F_i$ be half traces on nonempty closed paths of lengths $\ell_i$, using each unoriented link at most once in the entire collection. Put $f=\sum_i a_i F_i$, $U_i=\mathbb E(1-F_i^2)$ and $Q_i=\ell_i U_i$. For arbitrary lengths,
$$
 \boxed{\quad L(f)\ge \frac1{155}\sum_i\frac{a_i^2 Q_i}{b+\ell_i}.\quad} \tag{2}
$$
If all $\ell_i\le b$, then
$$
 \boxed{\quad Q(f)/(155b)\le L(f)\le C Q(f)/b,\qquad Q(f)=\sum_i a_i^2 Q_i .\quad} \tag{3}
$$
Here $C$ is absolute. Paths may meet at vertices. No independence of loop observations is assumed. These are paper estimates. The essential distinction between (1) and (3) is that (3) has no constant growing with the length of the loops.

## 2. Why a sum over all derivative links costs no volume factor

The unprojected symmetric kernel on product Haar measure is proportional to
$$
 K(x,y)=\exp[-(V(x)+V(y))/2+b x\cdot y],\qquad
 V(x)=b\sum_p(1-\operatorname{Re}x_p)
$$
with spatial plaquettes $p$. Its strictly positive top eigenfunction $\psi$ is gauge invariant by uniqueness. The transition density is $K(x,y)\psi(y)/(\lambda_0\psi(x))$ and the marginal density is $\psi^2$ for unit $\psi$. Gauge-invariant functions give the physical transfer correlations. In particular the common boundary amplitude in [the signed identity](overlap.md#4-a-common-amplitude-and-a-signed-identity) is $e^{-V/2}\psi$ relative to Haar measure.

Color the positive spatial links by direction and parity of the sum of the three starting coordinates. No plaquette meets a color twice. Given both neighbors $Z,Y$ and the other colors of $X$, the remaining links are independent, with densities proportional to $e^{s u\cdot x}$, $|u|=1$ and $0\le s\le6b$. Four spatial and two temporal faces enter each conditional.

Use the [one-link polynomial estimate](../quantum/transport.md#2a-polynomial-fields-including-growing-supports)
$\|\nabla p\|_2^2\le C_d(1+s)\|p\|_2^2$ in this tilted measure. The bound follows by comparing Gram matrices of monomials in $\sqrt{1+s}\,x_\perp$ and $(1+s)(1-u\cdot x)$ after eliminating one squared transverse coordinate by the sphere relation. The cited argument proves nondegeneracy also as $s\to\infty$.

In one conditional product expand a polynomial $p$ into orthogonal components by applying the average or its complementary centering in each link. A component with centered set $S$ vanishes for $|S|>d$. For derivative link $e$ only sets containing $e$ contribute. Distinct such sets differ at another link, so their derivatives are still orthogonal. Apply the one-link estimate to each component, sum over $e$ and count each component at most $d$ times. The empty component costs nothing. Summing over six colors gives
$$
 Q(p)\le C_d b\sum_{c=1}^6\mathbb E\operatorname{Var}(p(X)\mid Z,Y,X_{c^c})
 \le 6 C_d b L(p). \tag{4}
$$
The final inequality uses $p(Y)$ as an admissible predictor in every conditional. This already proves the lower half of (1). The argument applies to functions without gauge invariance for the unprojected chain. Replacing the conditional variance by the second moment also gives $Q(p)\le C'_d b\mathbb E p^2$.

Let $D^j f$ list all ordered derivatives of length $j$ in the unit left multiplication fields on all links. These fields are linear in the ambient coordinates, so derivatives preserve the degree bound. Apply the last estimate to each component, retaining $Q(f)$ at the first level. For $j\ge1$ this gives
$$
 \mathbb E |D^j f|^2\le(C'_d b)^{j-1}Q(f). \tag{5}
$$

## 3. Extending the polynomial without charging constant directions

For each link choose a linear polynomial representative of each spherical polynomial of degree at most $d$, preserving constants and the degree filtration. Such a choice follows by successively extending bases of the restrictions. In this representative substitute
$$
 x\longmapsto x\,T_{2d}(x\cdot x-1),
$$
where $T_{2d}$ is the Taylor polynomial of $(1+s)^{-1/2}$ at zero of order $2d$. Apply the resulting extension as a tensor product to obtain $G$. On the real product of spheres $G=f$. Since the original polynomial is a sum of products with total degree at most $d$, the degree of $G$ is at most $D=d(4d+1)$.

For a single link, each ambient partial derivative of order $r\ge1$ of this extension at a unit point is a linear combination of intrinsic ordered derivatives of orders $1$ through $\min(r,2d)$ there, with coefficients bounded in terms of $d$ for $r\le D$.

* For $r\le2d$ the substitution has the same derivatives through order $r$ as radial normalization. Use the chain rule in a rotated sphere chart. The value alone contributes zero.
* For $r>2d$, the intrinsic derivatives through $2d$ determine the function modulo constants. Subtract its value and use stereographic coordinates centered at the evaluation point. After multiplication by $(1+|z|^2)^d$ the numerator has degree at most $2d$. Vanishing of those jets forces the numerator to vanish. Thus the derivative evaluation factors through the indicated finite list. Rotating the point back to a fixed pole makes the intrinsic jet map fixed up to orthogonal frame changes. A fixed inverse on its image is bounded and the rotated ambient evaluation maps are uniformly bounded by compactness.

Tensor these identities over exactly the links touched by an ambient derivative. Every touched link carries at least one intrinsic derivative. Total intrinsic order is at most $r$. For any fixed set of touched links there are at most a constant depending on $D$ many assignments of the $r$ slots and four coordinates, since the set has size at most $r$. Different sets use disjoint entries of the ordered derivative lists. Hence, pointwise,
$$
 \sum_{|\alpha|=r}\frac{|\partial^\alpha G(X)|^2}{\alpha!}
 \le C_d\sum_{j=1}^r |D^j f(X)|^2.
$$
This step would fail for a representative that charged a derivative to the value on an untouched link. Combining with (5) and $b\ge1$ bounds the expectation by $C_d b^{r-1}Q(f)$. The Gaussian identity in [§4 of the overlap calculation](overlap.md#4-a-common-amplitude-and-a-signed-identity) gives
$$
 L(f)\le \mathbb E[B_G(X)-f(X)^2]
 =\sum_{r=1}^D b^{-r}\mathbb E\sum_{|\alpha|=r}\frac{|\partial^\alpha G(X)|^2}{\alpha!}
 \le C_d Q(f)/b.
$$
The constant-function case holds directly. This proves (1).

## 4. A loop cannot stay arbitrarily close to the center

Suppress the loop index. Among its $\ell$ links greedily choose $m\ge\ell/13$ sharing no spatial face in pairs. Each choice removes itself and at most twelve others. Given the two neighbors and all unchosen links at time zero, the chosen links again have independent tilted laws.

For a link tilted by $e^{s u\cdot x}$, the mean adjoint rotation has operator norm at most $q=6b/(6b+4)$. Here is [the rotation calculation](../quantum/zero-response.md) specialized to the conditional. Rotate the tilt to identity and let $w$ be the resulting real part. Isotropy makes the mean rotation scalar with coefficient $(4\mathbb E w^2-1)/3$. This is nonnegative since weighting by $\cosh(sw)$ increases the second moment. Integrating the divergence of $w\nabla w$ gives
$$
 4\mathbb E w^2-1=s\mathbb E[w(1-w^2)]\le s(1-\mathbb E w^2).
$$
Thus the coefficient is at most $s/(s+4)\le q$. Undoing the rotation or inverting a link preserves the norm bound.

The adjoint trace of the holonomy is $4F^2-1$. Conditional independence bounds its mean above by $3q^m$, since all intervening fixed matrices are orthogonal. Bernoulli's inequality yields
$$
 U\ge\tfrac34(1-q^m)\ge\frac{3m}{6b+4+4m}
 \ge\frac{3\ell}{130b+4\ell}. \tag{6}
$$
This holds even conditional on the specified exterior. In particular $\ell^2\le45(b+\ell)Q_i$ with $Q_i=\ell U$, and $\ell^2\le45b Q_i$ when $\ell\le b$.

## 5. The lower bound at unbounded length

At fixed $Z,Y$ write $S=V(X)-bX\cdot(Z+Y)$. For any smooth field $v(X)$ on the spatial product put $J_v=-\operatorname{div} v+dS(v)$. The [two integrations by parts](../quantum/currents.md#the-wilson-test-without-a-vacuum-wavefunction) give
$$
 \mathbb E J_v(f(X)-f(Y))=\mathbb E\langle v,\nabla f\rangle,\qquad
 \mathbb E J_v^2\le\mathbb E\|\nabla v\|_{\rm HS}^2+(2+18b)\mathbb E|v|^2 .
$$
Indeed the second integration gives $\operatorname{tr}((\nabla v)^2)$, Ricci $2|v|^2$ and $\operatorname{Hess} S(v,v)$ in expectation. Each spatial face contributes at most $b(\sum_{e\in p}|v_e|)^2$, hence all contribute at most $16b|v|^2$. The two temporal terms cost at most $2b|v|^2$.

For a single path each link gradient has squared norm $1-F^2$. A diagonal Hessian block is $-F$ times the metric by linearity in that quaternion. Between distinct links the mixed derivative is a restriction of an orthogonal bilinear pairing to two three-dimensional tangent planes, since all other factors are unit quaternions. Each ordered block therefore has squared Hilbert–Schmidt norm at most three. Different paths use disjoint blocks.

Take $s_i=b+\ell_i$, or $s_i=b$ for any paths with $\ell_i\le b$. Define
$$
 v=\sum_i a_i\nabla F_i/s_i,\qquad R=\sum_i a_i^2 Q_i/s_i .
$$
Then $\mathbb E\langle v,\nabla f\rangle=R$, $b\mathbb E|v|^2\le R$ and by (6)
$$
 \mathbb E\|\nabla v\|_{\rm HS}^2\le 3\sum_i a_i^2\ell_i^2/s_i^2\le135 R .
$$
Hence $R^2\le155 L(f)R$, proving (2) and the lower half of (3) including $R=0$.

## 6. A radial correction that adapts to the observed trace

For one path with $h=\ell/b\le1$, use the polynomial
$$
 G(W)=F(W)(1-R(W)/2),\qquad R(W)=\sum_{e\text{ in path}}(W_e\cdot W_e-1).
$$
The dot is bilinear. Set $W=X+z/\sqrt b$ for standard complex Gaussian $z$ as in [the feature calculation](overlap.md#2-a-polynomial-test-that-keeps-both-diagonal-factors). The squared Gaussian norm of the linear term in $G(W)$ is exactly $h(1-F(X)^2)$ because the derivative at $X$ is tangential in every block.

The higher terms together have Gaussian $L^2$ norm at most $C h$ uniformly in $X$. To see this, the homogeneous terms of $R$ have norms $2\sqrt h$ and $\sqrt{8\ell}/b\le\sqrt8 h$. The homogeneous $r$-th term of $F$ has norm $\sqrt{4^{r-1}\binom\ell r b^{-r}}$ for $r\ge1$ by [the subset calculation](overlap.md#3-correct-the-radial-directions-before-taking-powers). Its $L^4$ norm is bounded by $2^{r/2}$ times this. Since $\sum_{r\ge1}(\sqrt8)^r/\sqrt{r!}$ converges, $\|F(W)-F(X)\|_4\le C\sqrt h$, and the terms of $F$ of degree two or higher cost at most $C h$ in $L^2$. Also $\|R(W)\|_4\le C\sqrt h$. The higher terms from the correction consist of $-F(X)R_2/2$ and $-(F(W)-F(X))R(W)/2$, both of norm at most $C h$ by Hölder. Orthogonality of homogeneous degrees gives
$$
 B_G(X)-F(X)^2\le h(1-F(X)^2)+C h^2 .
$$
For a sum, take $\sum_i a_i G_i$. Conditional on $X$ the Gaussian increments in different paths are independent and have zero mean by holomorphicity. Thus the costs add with coefficients $a_i^2$. The signed identity and $h_i\le45 U_i$ give
$$
 L(f)\le\sum_i a_i^2(h_i U_i+C h_i^2)\le (1+45C)Q(f)/b.
$$
This proves (3). The choice of correction is essential to retain the factor $U_i$ even when the trace varies across the ensemble.

## 7. Spectral meaning and limits

For a centered polynomial sequence of fixed total degree, (1) says that bounded mean loss per unit physical time is equivalent to $Q(f)=O(ab\|f\|^2)$ at spacing $a$. By (2) and (6), for any of the disjoint path sums,
$$
 L(f)\ge \frac1{6975}\sum_i a_i^2\left(\frac{\ell_i}{b+\ell_i}\right)^2 .
$$
Thus even a coherent sum of such paths must have sufficiently small weighted coefficient norm to have low mean loss. This does **not** bound its variance by the coefficient norm. A small high-energy component could also dominate the one-step loss. In particular, applying (1) after positive time propagation would require control of the new degree dependence. The comparisons alone give neither a continuum vacuum nor a gap. For very long sparse paths, see the separate [low spectral projection estimate](bending/thin-loops.md).

Run `./verify.sh ym-overlap` for the [Lean results](../../ym/lean/ym_mass_gap/overlap/audit.lean). The file [energy.lean](../../ym/lean/ym_mass_gap/overlap/energy.lean) checks derivative iteration, summing the jet prices, the divergence comparison and the scalar estimates from the packing bound. The Wilson conditioning, intrinsic extension, Gaussian integration and geometric estimates are on paper.
