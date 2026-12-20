# The leading log-vacuum Hessian at weak coupling on growing three-tori

19 December 2026 · [Current identity](../../../ym/lean/ym_mass_gap/locality/curl.lean#L55) · [Two faces](../../quantum/vacuum-balance.md) · [Earlier low levels in a small box](../bending/weak-box.md)

**Paper proof for review.** This is a statement about the true continuous-time SU(2) vacuum at a spatial cutoff. It is an estimate on a density and on the cost of localized disturbances. It leaves extended infrared modes open. The key estimates are independent of how fast the side increases relative to the inverse electric parameter. No small-box restriction of the form $N^{84}h\ll 1$ is used. We pay for this by estimating an average of squared derivatives, not individual low eigenvalues.

## 1. Statement

Take a periodic spatial cube with $n=N^3$ sites, $N\ge5$, positive oriented links $e=(x,j)$, one orientation per elementary face, and SU(2) in the unit quaternion coordinates. The metric has radius two. Each left multiplication generator $X_{ea}$ has quaternion length $1/2$. Let $D$ list the $9n$ derivatives. Use probability Haar measure. Put
$$
 V=\sum_p(1-\mathrm{Re}\,U_p)=\|W\|^2,\quad W_p=(U_p-1)/\sqrt2,\qquad
 H_h=-h^2\Delta+V,\quad 0<h\le1.
$$
Here $h=b^{-1/2}$ in the electric convention. Let $E$ be the lowest energy, $\psi>0$ the normalized ground state, $\ell=\log\psi$, $g=D\ell$, and brackets the expectation under $\psi^2$. The full link ground state is unique and gauge invariant by positivity on the compact connected manifold and gauge symmetry. We can therefore use a gauge-dependent trial state in an upper bound. Let $A=DW$ and $A_0=A(1)$. Write
$$
 Q=A_0^* A_0=d^*d/8,\qquad B=\sqrt Q,\qquad \tau_N=\mathrm{Tr}(B)/n,\qquad
 \epsilon=\sqrt h+N^{-2}.
$$
Here d is spatial lattice curl on three independent color copies. The scalar symbol of the lattice Laplacian is $s(k)^2=4\sum_j\sin^2(\pi k_j/N)$. On the two transverse directions B has symbol $s(k)/\sqrt8$ per color. Thus $\tau_N=6\sum_k s(k)/(\sqrt8 n)$ and $\|B\|\le\sqrt2$. All constants below are absolute.

There is an explicit isometric embedding $\mathcal R=\mathcal R(U)$ of link fields into translated copies of the same space. It uses smooth windows of width $m\asymp\min(N,h^{-1/4})$ and parallel transport within each window. Let $B_U=\mathcal R^*(\bigoplus B)\mathcal R$. With $(Dg)_{ij}=X_jg_i$, the estimates are
$$
\boxed{
 \left|\frac{E}{hn}-\tau_N\right|\le C\epsilon,
 \qquad \frac1n\left\langle\|hDg+B_U\|_{\rm HS}^2\right\rangle\le C\sqrt\epsilon .
} \tag{1}
$$
The trial field Z constructed below satisfies
$$
 \frac1n\langle\|hg+Z\|^2\rangle\le Ch\epsilon,
 \qquad \frac1n\langle\|DZ-B_U\|_{\rm HS}^2\rangle\le C\epsilon. \tag{2}
$$
No assertion of small operator norm at a configuration is made. On an exponentially large box the total squared error may be large.

## 2. Upper bound without a global chart event

The [triangular trial](shear.md) proves $E/(hn)\le\tau_N+C(\sqrt h+1/n)$. A Gaussian is shifted to follow pure gauge motion to second order. This shift acts on transverse coordinates conditionally on the gradient coordinates, with determinant one. In particular $\langle V\rangle\le Chn$. Translation and cubic symmetry imply $\langle |U_p-1|^2\rangle\le Ch$ for every face. The argument needs no independence under the true ground law.

## 3. Rotation of the local frames

Take $m=\min(\lfloor N/3\rfloor,\lfloor h^{-1/4}\rfloor)$. Let $w_r(x)$ be all translates r of a real product window supported on $\{1,\ldots,m\}^3$ with
$$
 \sum_r w_r(x)^2=1,\qquad \sum_r(w_r(x+j)-w_r(x))^2\le C/m^2.
$$
For example, normalize the product of $\sin(\pi a/(m+1))$ on the three coordinates, extended by zero. The squared one-step difference in one dimension is $2-2\cos(\pi/(m+1))$ after normalization. Use the same weight at a link start and a face base. Write them as $w_{re}$ and $w_{rp}$.

For each r use the unwrapped box $r+\{0,\ldots,m+1\}^3$. Let $G_{rx}$ be the path product from r to x, first along axis 1, then 2, then 3. Off this box take identity. Put $U'_{re}=G_{rx} U_e G_{r,x+j}^{-1}$ for $e=(x,j)$. On an edge internal to the unwrapped box the loop defining $U'_{re}$ is a product of at most $2(m+1)$ conjugated elementary faces or their inverses. Move the extra step back through the later coordinate runs one square at a time. This gives
$$
 \langle|U'_{re}-1|^2\rangle\le Cm^2h.
$$
Use the deterministic triangle inequality for products of unit quaternions, then Cauchy–Schwarz. This applies to every edge in a face with nonzero window weight.

Let $R_r$ rotate each color triple by $\mathrm{Ad}(G_{rx})$ at the start of its link. Let $S_r$ conjugate the quaternion of each face at its base. For any *fixed* collection of gauge rotations, differentiation of the plaquette gives covariance. Applying that identity at the chosen values, without differentiating their dependence on U, gives
$$
 A'_r=S_r A R_r^*=A(U'_r),\qquad W(U'_r)=S_r W(U).
$$
In each nonzero block of $A'_r$ the three columns are quaternion products with one generator inserted, up to sign and the factor $1/\sqrt2$. Each column has norm $1/\sqrt8$, exactly as at identity. Product differences on internal faces are bounded by a constant times the sum of the four link differences. Consequently on incidences of window faces
$$
 \langle\|(A'_r-A_0)_{pe}\|_{\rm HS}^2\rangle\le Cm^2 h,\qquad
 \|A\|_{\rm HS}^2=9n/2,\qquad\|A\|_{\rm op}\le\sqrt2 .
$$
For the operator bound use four links per face and four faces per link.

## 4. A polar factor makes a trial for the score

Let $A_0=P B$ be the polar decomposition, with P zero on the kernel. Use the isometries $\mathcal R v=(w_r R_r v)_r$ and $\mathcal S u=(w_r S_r u)_r$. On direct sums write P, B and $A_0$ also for the operators acting in each copy. Put
$$
 Z=\mathcal R^* P^* \mathcal S W .
$$
In particular $\|Z\|^2\le V$ pointwise and $B_U$ is positive with $\|B_U\|_{\rm HS}^2\le\|B\mathcal R\|_{\rm HS}^2=9n/2$. The last equality follows by summing column norms and using the window normalization. Differentiating gives
$$
 DZ=\mathcal R^* P^* \mathcal S A+J,\qquad \|J\|_{\rm HS}^2\le Cm V,\qquad \operatorname{Tr}J=0 . \tag{3}
$$
For any vector y held fixed at the point, $\sum_i\|(X_i\mathcal R^*)y\|^2\le Cm\|y\|^2$. For each output link, first use Cauchy–Schwarz in r with $\sum_r w_{re}^2=1$. The sum of squares of the derivatives of a rotation acting on a three-vector is bounded by the path length times a constant times the squared length of that vector. Each path is simple with length at most $3(m+1)$. Likewise $\sum_i\|(X_i\mathcal S)W\|^2\le Cm V$ by summing weighted squares over face blocks. Apply contraction to the remaining factors to obtain the middle estimate of (3).

For the trace, a path to x never contains an outgoing edge e at x, so the diagonal derivative of $R_{re}^*$ contributes zero. If a positive edge e occurs on a path to the base of p, the prefix is exactly the path to its start. Differentiating $S_{rp}$ by the generator $T_a$ on e gives the commutator with $\mathrm{Ad}(G_{rx}) T_a$. This is orthogonal to that same rotated color direction. The block $P_{pe}$ is a scalar times the standard inclusion into the three imaginary coordinates since the free incidence operator acts separately and identically in each color. Thus every diagonal contribution from $DS_r$ vanishes as well. This cancellation avoids taking a square root of the path derivative bound.

For the other terms,
$$
 \left\langle\|\mathcal S A-A_0\mathcal R\|_{\rm HS}^2\right\rangle\le C n (m^2h+m^{-2}).
$$
Indeed, after right rotation the block on an incidence is $w_{rp}(A'_r-A_0)_{pe}+(w_{rp}-w_{re})(A_0)_{pe}$. The start and base coincide or differ by one step. This proves the second estimate of (2) by (3), since $m^2 h+m^{-2}+mh\le C\epsilon$.

For the trace, cyclically moving the rotations gives a sum of the pairings of $P_{pe}$ with $(A'_r)_{pe}$ weighted by $w_{re}w_{rp}$. Only incidences contribute. The absolute value of each scalar in $P_{pe}$ is at most one. Since the columns of $A_0$ at incidences are signed unit imaginary directions divided by $\sqrt8$, the identity $u\cdot(v-u)=-|v-u|^2/2$ for equal lengths bounds the error of replacing $A'_r$ by $A_0$ in this pairing by $C\|(A'_r-A_0)_{pe}\|_{\rm HS}^2$. The weight sum differs from one by $-\tfrac12\sum_r(w_{re}-w_{rp})^2$. Thus
$$
 \langle\mathrm{div} Z\rangle\ge\mathrm{Tr} B-C n(m^2h+m^{-2}).
$$
Here divergence in the invariant frame is the sum of the diagonal derivatives.

Integration by parts gives the exact identity
$$
 E=h\langle\mathrm{div} Z\rangle+
    \langle\|hg+Z\|^2\rangle+\langle V-\|Z\|^2\rangle . \tag{4}
$$
The last two terms are nonnegative. Combined with the Gaussian upper trial this proves the energy bound and the first estimate in (2). In particular all these inequalities concern the actual ground state, without differentiating an approximate wavefunction.

## 5. From a score to its derivative

The charged equation is essential. With $H=-\Delta-2g\cdot D$ in electric units, it gives $H g_i=-X_i V/h^2$. Its weak form and the contact identity give
$$
 h^2\langle\|Dg\|_{\rm HS}^2\rangle
  =\tfrac12\langle\Delta V\rangle=:C_0
  =\tfrac32(3n-\langle V\rangle).
$$
The last equality uses the four fundamental links of each plaquette. Therefore
$$
 \langle\|hDg+DZ\|_{\rm HS}^2\rangle
  = C_0+\langle\|DZ\|_{\rm HS}^2\rangle
       -2h^{-1}\langle DV\cdot Z\rangle .
$$
The last pairing divided by h equals $C_0+O(n\sqrt\epsilon)$ because $-\langle DV\cdot g\rangle=C_0$, $DV=2A^*W$, and (2) bounds the error. The middle term is at most $9n/2+O(n\sqrt\epsilon)$ by (2) and $\|B_U\|_{\rm HS}^2\le9n/2$. This proves (1) by the squared triangle inequality. Replacing the ordered Hessian by the covariant one costs $O(hn)$ in squared norm after scaling since the connection acts linkwise with bounded coefficients and $h^2\langle\|g\|^2\rangle\le E$.

## 6. A consequence for localized neutral probes

For any smooth real gauge-invariant f set $v=Df$, $M=\langle|v|^2\rangle>0$, and define
$$
 S_f=\langle(\sum_e |v_e|)^2\rangle/M,\qquad
 T_f=\sum_e \sqrt{\langle |v_e|^2|v|^2\rangle}/M .
$$
The norms on links combine the three colors. If at most s fixed links are active, then $S_f\le s$ and $T_f\le\sqrt s\,\langle|v|^4\rangle^{1/2}/M$. Write $q=\mathcal R v$. By translation invariance (1) bounds the expected sum of squares in any one link row of $hDg+B_U$ by $C\sqrt\epsilon$. Cauchy–Schwarz row by row bounds the error when contracted against $v\otimes v$ by $C\epsilon^{1/4} T_f M$.

Gauss's law in the rotated frames writes the ordinary lattice divergence in each copy as a sum over incoming links of rotation errors $w_{r,x}(\mathrm{Ad}((U'_{re})^{-1})-I)R_{re}v_e$ at their endpoint x and weight differences $(w_{r,x}-w_{re})R_{re}v_e$, up to an overall sign. All incoming links with nonzero endpoint weight lie inside the box. The weighted squared rotation error per link is $O(m^2 h)$ in expectation, with bounded supremum. Cauchy–Schwarz thus gives $\langle\|\mathrm{div}_{\rm lat} q\|^2\rangle\le C\sqrt\epsilon T_f M$ including the $O(m^{-2}M)$ window error, since $T_f\ge1$. In Fourier space the energy in modes with $s(k)<r$ is at most $C(r+1/N)^3 S_f M$ by the unitary Fourier normalization and counting lattice momenta. Indeed the squared spatial one-norms of the copies sum to at most $(\sum_e|v_e|)^2$ by the window normalization and Cauchy–Schwarz. At $s(k)\ge r$ the longitudinal part is bounded by $r^{-2}\|\mathrm{div}_{\rm lat}q\|^2$. On the remaining transverse space $B\ge r/\sqrt8$. The ordered Bochner identity therefore gives, for $0<r\le1$,
$$
\boxed{
 \frac{h\langle(H f)^2\rangle}{M}
 \ge \frac{2r}{\sqrt8}\left[1-C(r+1/N)^3 S_f-Cr^{-2}\sqrt\epsilon T_f\right]
      -C\epsilon^{1/4}T_f.
} \tag{5}
$$
The positive ordered bending has been dropped here. This inequality applies to a normalized filtered probe if the displayed spatial norms are controlled for that filtered probe. It does not bound a Rayleigh quotient from below for arbitrary states.

For example, take any sequence with $h\to0$, $N\to\infty$, fixed fourth-moment ratio bound, and at most $s=o(\epsilon^{-3/10})$ active links. Choosing $r=c s^{-1/3}$ with c small and fixed gives an eventual lower bound $c' s^{-1/3}$ in (5). Indeed $\epsilon^{1/4}s^{5/6}\to0$ and $\sqrt\epsilon s^{7/6}\to0$. A slowly varying neutral mode must escape these restrictions. In particular a small residual per link in (1) cannot simply be summed in absolute value against an arbitrarily delocalized detector.

## 7. Physical scope

The leading square root is transverse and becomes small at long wavelengths. Even a free Abelian field has this feature. The estimates isolate the precision that a proof must gain after subtracting the leading vacuum response. They do not predict the infrared mass. With the convention here a physical energy is $\kappa$ times an electric eigenvalue, so a lower bound for $hH$ at a scale shrinking like $h/\kappa$ would still matter. The error in (5) need not be that small. This is a continuous-time link Hamiltonian, not an identification with the isotropic Wilson continuum construction. No gauge projection is imposed on the upper trial, no spectral gap estimate is assumed and no uniform pointwise approximation of the vacuum has been proved.
