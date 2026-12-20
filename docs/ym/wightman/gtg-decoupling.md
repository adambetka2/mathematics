# Fixed spatial patches in the low Wilson band

20 December 2026 · [Search](gtg-search.md) · [Deletion](gtg-recoupling.md#2-a-simultaneous-deletion-estimate) · [Gaussian comparison](../recovery/comparison.md) · [Physical test](../status.md)

**Paper theorem for review.** On every fixed coplanar patch, including a complete plaquette, the reduced density of every normalized low-band vector in the electric square-root representation converges in trace norm to that of the vacuum at the same cutoff. This includes superpositions and requires no momentum assumption. The patch size is fixed in **links**. Thus it shrinks to zero physical size. This result leaves the physical mass gap open.

## 1. Statement

Use the normalized Wilson cost $s(g)=1-\operatorname{ReTr}(g)/d_0$ in a faithful unitary embedding of dimension $d_0$ and write $w_p=\beta s(U_p)$. The compact group may be disconnected. Let $m=\dim G>0$. Use the metric $|M|^2=\operatorname{ReTr}(M^*M)/d_0$. On a cubic spatial torus of even side $L$ use product Haar and
$$
  C(X,Y)=\prod_e e^{-\beta s(X_e^{-1}Y_e)},\qquad
  D(X)=\exp(-\tfrac12\textstyle\sum_{p\text{ spatial}}w_p(X)),
  \qquad A=DCD,\quad B=C^{1/2}D^2 C^{1/2}.
$$
Here $D$ denotes multiplication, distinct from the mesh denominator $D_N$. The one-link kernel is positive definite by the tensor power series of the real trace. Both operators preserve the gauge-invariant subspace. In temporal gauge, $A$ restricted to that subspace is the physical transfer. The unprojected $A$ has a strictly positive continuous kernel, so its unique normalized positive Perron vector $\psi$ is gauge invariant. Write $\lambda_0$ for its eigenvalue and $\Omega=C^{1/2}D\psi/\sqrt{\lambda_0}$ for the $B$ vacuum. The nonzero spectra agree by the two orders of the product.

Fix a finite set $J$ of nearest-neighbor spatial links in a coordinate two-plane of $\mathbb Z^3$. For a unit vector $f$ in the physical subspace let $\rho_J(f)$ be its reduced density in the ambient product link Hilbert space. Let $E_\eta$ be the physical spectral projection of $B$ onto $[\eta\lambda_0,\lambda_0]$. Take $\beta\to\infty$, $L/(\log\beta)^4\to\infty$, $0<\eta\le1$ with $\eta\to1$. Then
$$
 \boxed{\quad
  \sup_{\substack{f\in\operatorname{ran}E_\eta\\ \|f\|=1}}
          \|\rho_J(f)-\rho_J(\Omega)\|_1\ \longrightarrow\ 0 .
 \quad}                                                        \tag{1}
$$
This holds uniformly in the translate of the patch. Equivalently, for self-adjoint contractions $Q$ on those links,
$$
 \sup_Q \| E_\eta Q E_\eta-\langle\Omega,Q\Omega\rangle E_\eta\|\to0 .
$$
No invariance constraint on $Q$ occurs. The conclusion applies in particular to even spatial sides proportional to $D_N$ at the pinned $\beta\sim\sigma\log D_N$, with $\eta=e^{-E/D_N}$ for any fixed physical $E$. This is a result on the corresponding finite-volume **transfer spectrum**, using arbitrarily long auxiliary time circles at each fixed spatial volume to estimate its top eigenvalue. No change of the pinned family in the continuum test is inferred.

One reason to compare with the vacuum is that a direct operator upper bound by the electric product $C_J$ need not hold on a loop. The configuration diagonal of $C_J^{1/2} Q C_J^{1/2}$ can depend on the holonomy of a cycle. The proof below keeps this dependence.

## 2. A stationary law for the modulus of a low vector

Let $P(X,dY)=A(X,Y)\psi(Y)\,dY/(\lambda_0\psi(X))$ and $\nu(dX)=\psi^2 dX$. For a unit vector $a$ on the $A$ side with $\langle a,Aa\rangle\ge\eta\lambda_0$, take $u=a/\psi$, $v=|u|$, $r=\langle v,Pv\rangle_\nu$. Assume $a$ is physical and in the positive spectral band so it is continuous at each cutoff. Kernel positivity gives $1\ge r\ge\eta$. Use
$$
   P_v(X,dY)=P(X,dY)\frac{v(Y)}{(Pv)(X)},\qquad
   \nu_v=\frac{v Pv}{r}\nu,\qquad
   \nu_v P_v(dX,dY)=\frac{v(X)v(Y)}r\nu(dX)P(X,dY).
$$
The last expression denotes the stationary **pair** law. Thus the new chain is reversible. Its relative entropy rate with respect to the vacuum chain satisfies
$$
  h=\int D_{\rm KL}(P_v(X,\cdot)\Vert P(X,\cdot))\,\nu_v(dX)
    =\frac1r\int v Pv\log(v/Pv)\,d\nu
    \le\frac{1-r}r .                                             \tag{2}
$$
Use stationarity and $\log z\le z-1$. Zeros of $v$ contribute zero. $Pv$ is strictly positive on the compact slice. On any slab of $b$ steps the path divergence from the chain with **initial law $\nu_v$** and transitions $P$ is exactly $b h$ by the chain rule. In particular their total variation is at most $\sqrt{b h/2}$. The comparison does not pay the divergence of their stationary marginals.

Restore time links on the slab by independent Haar vertex frames at every time. The temporal links are successive frame ratios, hence have product Haar reference by the time-tree change of variables. In the reference chain, the $\psi$ factors telescope to the endpoints. Its full density after restoration is the Wilson density in the slab, with half spatial costs at both ends and gauge-invariant endpoint weights. Therefore integration by parts on every strictly interior link has the ordinary Wilson form. Applying the same randomization to both chains preserves the total variation bound. This argument uses gauge invariance of $v$ and of the two initial and terminal weights. It applies to any fixed length, with no control over changes of the remote boundary required.

## 3. Sharp one-face control at every location

Write $Z$ for the ordinary periodic integral on a rectangle of sides $L,L,L,T$, with $T$ even, and $Z_i(t)$ when **all** plaquettes of one fixed orientation $i$ have coefficient $\beta(1-t)$, $0<t\le1/2$. Put $V=L^3T$. The required pressure inequality is
$$
  \limsup_{\beta,L}\limsup_{T\to\infty}
      V^{-1}\log(Z_i(t)/Z)\le\frac m4[-\log(1-t)].                  \tag{3}
$$
Below is a finite-box derivation. It adapts the free-boundary tree gauge used in [Chatterjee's weak-coupling free energy calculation](https://arxiv.org/abs/1602.01222) and the [local comparison](../recovery/comparison.md). In particular no extension of a $U(N)$ result to the present group is assumed.

**First use of (3).** Change only a single column of plaquettes of orientation $i$, extending for all times. For spatial faces put half the modification on each endpoint of a time step. For temporal faces change just the corresponding convolution factor. Let $\lambda_i(t)$ be the top eigenvalue of that transfer. The spatial chessboard inequality gives
$$
 \log(\lambda_i(t)/\lambda_0)\le
             \limsup_{T\to\infty} V^{-1}\log(Z_i(t)/Z).
$$
Indeed, in an axis belonging to the face use site reflections, and in a perpendicular spatial axis use link reflections. In the latter the crossing plaquettes remain unchanged. The seam kernel is the positive real trace exponential on parallel links followed by the commuting Haar projection on vertex gauges. This gives reflection Cauchy in both cases. Treat each column as one mark. Normalize a marked integral by the geometric interpolation of the empty and fully repeated integrals at its density of marks. A maximizing array stays maximizing when either half is doubled, by Cauchy and additivity of the counts. Along each axis reflect a longest run of identical layers at its start, doubling it until a constant array is reached. The normalized constant arrays have value one. This yields the exponent $1/L^3$ for one column. The $T$th root gives the stated transfer estimate by the physical trace formula. See also the [one-orientation argument](gtg-swap.md#2-a-raw-local-split-is-forced-to-lock-the-two-copies).

Evaluate the modified transfer on $|a|$. At a temporal face let $W=w_p$, and at a spatial face let $W=(w_p(X)+w_p(Y))/2$. Then
$$
  r\mathbb E_v e^{tW}
     =\langle |a|,A_i(t)|a|\rangle/\lambda_0
     \le\lambda_i(t)/\lambda_0.
$$
Here and below $\mathbb E_v$ uses the tilted chain of §2. By stationarity and Jensen, first fix $t$ and then let it decrease to zero. This proves uniformly in location
$$
           \limsup \mathbb E_v w_p\le m/4,\qquad
           \sup \mathbb E_v e^{w_p/4}<\infty                        \tag{4}
$$
along the tails in (1). For the second estimate take $t=1/2$ and use nonnegative costs. No spatial translation invariance of $a$ was used.

### Proof of (3)

Take $l=\lceil(\log\beta)^2\rceil$. Tile the torus by open cubes of $l$ vertices per side, leaving fewer than $l$ vertices per axis as remainder strips. Their volume fraction is $O(l/L+l/T)$. Regard all links touching the remainder and links between cubes as cut. Discarding all noninternal costs gives the upper product of cube integrals. The number of cut links or faces and of internal boundary links is $O(V(1/l+l/L+l/T))$.

On a cube of $v_l=l^4$ vertices, gauge an ordered coordinate tree to identity. There are $b_l=4(l-1)l^3-l^4+1$ off-tree links, integrated against product probability Haar. In principal coordinates $U_e=\exp(A_e/\sqrt\beta)$ on those links let $d$ be the open edge-to-face curl, zeroing the tree entries of its input. It is injective by path independence of curl-free potentials on a box. For the weighted action the cube integral is
$$
  (1+o(1))(c_H\beta^{-m/2})^{b_l}
     \int \exp\big(-\tfrac12\langle dA,(I-t\Pi_i)dA\rangle\big)\,dA,   \tag{5}
$$
where $\Pi_i$ retains faces of orientation $i$. This includes $t=0$.

Here are details on uniformity. On the good set each plaquette chord is at most $\beta^{-2/5}$. Every tree-gauged edge is a product of at most $C l^2$ conjugated faces or inverses, by commuting the steps of its two paths from the root. Hence it lies in the identity chart with $|A_e|\le C l^2\beta^{1/10}$. This works also for disconnected groups. The complement costs at most $\exp(-c\beta^{1/5})$ in the Haar integral. On the chart just indicated a Taylor expansion of the finitely many unitary factors per square bounds the total action error by $O(l^{10}\beta^{-1/5})$ and the log Jacobian error by $O(l^6\beta^{-2/5})$. The same estimates hold on a larger polylogarithmic multiple of the indicated chart with the corresponding extra log powers. The Gaussian normalizer in (5) with the Haar prefactor is at least $\exp(-C l^4\log\beta)$ by restricting off-tree coordinates to the unit ball per link. The Gaussian on the curl subspace has covariance at most $2I$. The inverse tree formula expresses every $A_e$ as a signed sum of at most $C l^2$ curls. Thus the Gaussian has probability $1-o(1)$ that all $|A_e|\le\beta^{1/10}/10$, where the good-set condition holds. These estimates give (5).

For the lower product bound on the unmodified integral, require every cut link and every internal boundary link after tree gauge to have chord at most $c/\sqrt\beta$, with $c$ fixed. The resulting cut face cost is bounded per face. Each cut link costs $O(\log\beta)$ in log probability. On each cube project the standard Gaussian curl onto the span of the linear coordinates of boundary links, of dimension $O(l^3)$. A ball of radius $c'/l^2$ in that span forces the boundary requirement and costs $O(l^3\log l)$ in log probability, by inscribing a coordinate cube. Conditional on the projected vector in the ball the remaining independent Gaussian still satisfies the preceding good bounds with probability $1-o(1)$ by the same coordinate variance estimates. This proves the lower product comparison with log error per site
$$
           O((1/l+l/L+l/T)\log\beta)+o(1).
$$
It tends to zero in the specified limits.

In the ratio of the two integrals (5), Haar and linear coordinate determinants cancel. Let $P_l$ denote the orthogonal projection onto the image of the cube curl. The remaining log ratio is $-\tfrac12\operatorname{Tr}\log(I-tP_l\Pi_iP_l)$. All eigenvalues of $P_l\Pi_iP_l$ lie in $[0,1]$ and their sum is $mb_l/6$ by the coordinate symmetries of the full curl image. The chord upper bound for $-\log(1-tx)$ on $[0,1]$ gives a log ratio at most $mb_l[-\log(1-t)]/12$. Now $b_l/l^4\to3$. This proves (3).

## 4. Every local curvature limit is the same Gaussian

Use the stationary path law of §2 on any fixed finite portion of space-time, restoring time links. These windows are consistent by stationarity and by using independent frames at all times. Transport each positively oriented plaquette to a common root by a fixed finite path and write
$$
             Z_p=\sqrt\beta\,(U_{\gamma_p}U_pU_{\gamma_p}^{-1}-I).
$$
By (4) these matrix variables are tight, $|Z_p|^2=2w_p$, and all fixed moments are uniformly integrable. Changing a fixed path changes $Z_p$ by $o(1)$ in probability. Indeed a fixed closed path in the lifted lattice is a product of finitely many transported plaquettes, each tending to identity. A subsequential local limit $Z$ takes values in $\mathfrak g$ by the identity chart. Use a diagonal subsequence over finite collections if needed.

For the infinite-lattice curl $d$ and every finitely supported Lie algebra edge array $a_0$, the limit satisfies
$$
      \mathbb E\partial_{d a_0} H(Z)
            =\mathbb E H(Z)\langle d a_0,Z\rangle                  \tag{6}
$$
for smooth compact cylinder tests using the incident faces. To verify it take just one edge and direction $h$. Rotate that edge on the left in the direction transported from $h$ at the root along a fixed path to its tail **avoiding the edge itself**. The resulting field has zero Haar divergence. Work in a fixed slab where the edge is strictly interior. Under the reference law of §2 integrate by parts with derivative scaled by $1/\sqrt\beta$. The differentiated test and its product with the scaled action derivative are uniformly bounded, provided the test has compact support in all incident $Z_p$. Indeed each differentiated plaquette matrix contributes boundedly many unitary products with one generator inserted. The derivative of the action is the sum of their pairings with $Z_p$, using $w_p=|Z_p|^2/2$. Therefore the identity transfers to the tilted law with $o(1)$ error by (2).

Derivatives hitting a transport stem contribute a commutator with $U_p-I$, vanishing in probability. For a face incident once to the edge, the differentiated factor, transported to the root, tends to $h$ or $-h$ according to its incidence. This follows by composing the two paths to the edge and using the convergence of every fixed closed path to identity. Passing to the limit proves (6). Linearity and cutoffs using (4) permit linear and characteristic-function tests. Include every face incident to any of the finitely many differentiated edges in the cutoff. This argument imposes no smallness condition on the field outside the fixed chart neighborhood of the observed paths.

Let $P_\infty$ be the orthogonal projection onto the closure of the finitely supported curls in the square-summable face space. For any one face and orthonormal color coordinate $e$, (6) gives
$$
    \mathbb E[Z_e\langle h,Z\rangle]=\langle e,h\rangle,\qquad
    \mathbb E\langle h,Z\rangle^2=\|h\|^2
       \quad(h=d a_0).
$$
Consequently $\mathbb E Z_e^2\ge\|P_\infty e\|^2=1/2$. For the last equality Fourier transform the lattice curl. Away from the zero frequency its symbol is exterior multiplication by $(e^{ip_j}-1)_{j=1}^4$, of rank three into six face coordinates. Permutations give equal integrated diagonals. The symbol acts separately on each color. Summing over the $m$ colors and using (4) forces equality in every coordinate. This step excludes any additional background, even a nonstationary one in the spatial coordinates.

In detail, for $h=d a_0$ the scalar $\langle h,Z\rangle$ is centered normal of variance $\|h\|^2$ by applying (6) to its characteristic function and solving the resulting first-order equation. These variables are jointly Gaussian by linearity. If $h_j\to P_\infty e$ in the curl closure through finite curls then
$$
   \mathbb E|Z_e-\langle h_j,Z\rangle|^2
       =\tfrac12-2\langle e,h_j\rangle+\|h_j\|^2\to0 .
$$
Thus the whole field is centered Gaussian with covariance $P_\infty$. This holds on every subsequence, for every choice of low states and observed translates. It holds in particular for the vacuum chain. The result is a statement at a fixed number of lattice spacings.

## 5. A deletion moment beyond the critical exponent

Let $W_J=\sum_{e\in J}\beta s(X_e^{-1}Y_e)$ for consecutive slices in temporal gauge. For $j=|J|\ge1$ and $\epsilon=1/(20j)$,
$$
       r\,\mathbb E_v\exp((1+\epsilon)W_J)\le C_G^{j} .         \tag{7}
$$
To prove it, extend every selected temporal face to a cube in the third spatial direction perpendicular to the plane. Bianchi writes its product as a product of conjugates of the other five faces or their inverses. The chord triangle inequality and Cauchy give $w_p\le5\sum_{q\text{ other}}w_q$. No other selected temporal face occurs in those five. Thus in a single step we may delete all $j$ temporal weights and pay for the extra $\epsilon W_J$ by reducing the other indicated coefficients by at most half. For a spatial endpoint face the step weight originally contains $w_q/2$, and the reduction is at most $5j\epsilon w_q=w_q/4$. Modify both endpoints symmetrically. The resulting step kernel dominates the integrand pointwise and has nonnegative operator spectrum, by the temporal character expansion including constant kernels at deleted links. These operations preserve gauge covariance.

For its top eigenvalue compare periodic traces as in §3. Choose the **third spatial direction** as the distinguished axis in the [simultaneous deletion argument](gtg-recoupling.md#2-a-simultaneous-deletion-estimate). The completely removed faces are transverse to that axis. Faces containing that axis have at least half the original coupling. There are at most $6jT$ modified faces for $T$ steps. For clarity, place on every active unit four-cell an exponential with exponents $w_q/4$ on transverse faces and $w_q/8$ on the others in the cell. Activate every cell incident to a modified face. Each face belongs to four cells. This dominates the increase and needs at most $24jT$ active cells. Reflection at sites and the maximizing argument of §3 bound its expectation by the fully marked ratio to the power $24jT/V$ or less. In the fully marked integral gauge along the distinguished direction, leaving $V/L$ seam links. Dropping seam costs and integrating open lines gives an upper bound $e^{O(V)}\beta^{-3m(V-V/L)/2}$. Restricting the $3V+V/L$ remaining links to identity balls of radius $c/\sqrt\beta$ gives the original integral a lower bound $e^{-O(V)}\beta^{-m(3V+V/L)/2}$. The excess log cost per site is bounded since $\log\beta/L$ is bounded. These comparisons use local Haar volume at the identity and compactness, including for disconnected groups. Take $T$th roots and evaluate on $|a|$ to get (7).

The extra positive exponent is important. A bound for the first moment of $e^{W_J}$ alone would not ensure that its large values have vanishing total contribution.

## 6. From a classical local limit to arbitrary quantum tests

Given a unit $f\in\operatorname{ran}E_\eta$, let $S=DC^{1/2}/\sqrt{\lambda_0}$ and $a=S(S^*S)^{-1/2}f$ with the inverse on the band. Then $a$ is a unit vector in the corresponding $A$ band. In the notation above
$$
     g=S^*a=(B/\lambda_0)^{1/2}f,\qquad \|g-f\|\le1-\sqrt\eta .
$$
For each $x$ on $J$, let $\chi_x$ denote the unit kernel vector $C_J^{1/2}|x\rangle$. These vectors exist by the spectral expansion of the continuous positive kernel on a compact space and satisfy
$$
        \langle\chi_x,\chi_y\rangle=C_J(x,y),\qquad
        \|\chi_x-\chi_y\|^2\le\beta\sum_{e\in J}|x_e-y_e|^2 .
$$
For a contraction $Q$ on $J$, average it first over the spatial vertex gauges. This leaves both physical expectations unchanged, since the gauge action factors on the links and the identity on the complement is preserved. Use this averaged $Q$ and set
$$
       H_Q(X,Y)=e^{W_J}\langle\chi_{X_J},Q\chi_{Y_J}\rangle .
$$
The electric convolution commutes with the spatial vertex gauges. Thus $H_Q$ is invariant under the same vertex transformation of $X$ and $Y$. Direct multiplication, with $C_{J^c}$ left untouched, gives
$$
        \langle g,Qg\rangle
          =\mathbb E_{\nu P}\bar u(X)u(Y)H_Q(X,Y).                    \tag{8}
$$
Replacing $\bar u(X)u(Y)$ by $v(X)v(Y)$ costs $o(1)$ uniformly in $Q$. On $W_J\le b$ the absolute error is at most $e^b\sqrt{2r(r-\langle u,Pu\rangle)}$ by Cauchy applied to the relative phase. On the complement it is at most $2 C_G^j e^{-\epsilon b}$ by (7). Take the limit first for fixed $b$, then send $b$ to infinity. Thus (8) equals $r\mathbb E_v H_Q+o(1)$.

It remains to compare this expectation to $\mathbb E_{\nu P}H_Q$. Truncate smoothly at $W_J\le b+1$, keeping the function unchanged up to $b$. The discarded terms are bounded using (7) for both laws. In a fixed spatial box containing $J$, use a tree gauge on the initial slice, with the same gauge on the next slice in the temporal frame. Equivalently after restoration of the time links, carry the next slice back by those links before using the initial tree. Now each entry of $X_J$ is identity or a fixed loop product. Each $Y_e$ differs from its $X_e$ by the corresponding transported temporal plaquette. Thus the array
$$
          (\sqrt\beta(X_e-I),\sqrt\beta(Y_e-I))_{e\in J}
$$
in these frames has the same weak limit under the two laws, by §4. In fact each loop is a fixed product of transported elementary faces and inverses, and its scaled difference tends to the corresponding signed sum of the limiting variables. This argument also treats closed loops in $J$.

The truncated functions $H_Q$ on these scaled arrays are uniformly bounded and Lipschitz for each $b$, independently of $Q$ and $\beta$. Use the kernel vector estimate above and $W_J=\tfrac12\sum_e|\sqrt\beta(X_e-Y_e)|^2$. A real and imaginary Lipschitz extension followed by clipping gives the same conclusion on a common Euclidean space. Weak convergence to the same limit controls the bounded Lipschitz distance there. Thus the two truncated expectations differ by $o(1)$ uniformly in $Q$. Remove the truncation and use $r\to1$. The vacuum version of (8) uses $a=\psi$, $g=\Omega$, $u=1$. Trace duality and the estimate on $\|g-f\|$ prove (1).

## 7. The complementary channel retains the normalized slow transition

Let $T=B/\lambda_0$ on physical states, $\Pi_0=|\Omega\rangle\langle\Omega|$, $r_1=\|T-\Pi_0\|$. For any positive integer $b$ define
$$
  H_J(b)=\sup_R\langle R\Omega,(T^b-\Pi_0)R\Omega\rangle
$$
over gauge-invariant contractions acting only on the **complement** of $J$. Then along the volume and coupling limits of (1), for any sequence $b\to\infty$,
$$
                     0\le r_1^b-H_J(b)=o(1).                       \tag{9}
$$
In particular, at $b\sim cD_N$ the exterior-only test is as strong for the first normalized transfer ratio, up to vanishing additive error, as the unrestricted test. A localized probe on $J$ itself cannot have this property if $r_1^b$ stays positive. Indeed (1) at $\eta=e^{-1/\sqrt b}$ makes the corresponding supremum on $J$ tend to zero by compression and the bound $\eta^b$ on the remaining spectrum. For non-self-adjoint tests use the real and imaginary operator parts.

For (9), the upper bound is the operator norm. If $r_1<\eta$ the difference is at most $e^{-\sqrt b}$. Otherwise take a physical normalized $r_1$ eigenvector $f$ perpendicular to $\Omega$. By polarization of the Schmidt factors and trace duality,
$$
  \sup_{\|R\|\le1,\ R\text{ on }J^c}|\langle f,R\Omega\rangle|
      = \|\sqrt{\rho_J(f)}\sqrt{\rho_J(\Omega)}\|_1
      \ge 1-\tfrac12\|\rho_J(f)-\rho_J(\Omega)\|_1 .
$$
For the equality view both vectors as Hilbert–Schmidt maps from the conjugate of the complementary space to the patch space. The trace norm of their cross product on the complement equals the displayed norm by polar decomposition. The inequality is the [Fuchs–van de Graaf bound](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf#page=38), extended by finite Schmidt approximation. Gauge averaging $R$ preserves the transition and its support property. Inserting a near-maximizer into the spectral sum gives (9). The optimizing operation can involve essentially the entire exterior. This argument makes no claim that individual local probes detect every low mode.

## 8. Control with a vanishing physical transfer gap

A nearest-neighbor spin example tests the implication from patch decoupling to a normalized gap without adding an unobserved variable. Use qubits on a cubic three-torus of side $L$, $a_i=|0\rangle\langle1|_i$, $n_i=a_i^*a_i$ and
$$
 H_L=\sum_{i\sim j}(a_i-a_j)^*(a_i-a_j)+L^{-2}\sum_i n_i,
 \qquad \widetilde H_L=H_L-e^{-L}\sum_i(a_i+a_i^*).
$$
The vector of all zeros is the unique ground state of $H_L$. On its complement the number term is at least $L^{-2}$ and a uniform one-particle wave attains this value. The perturbation norm is at most $L^3e^{-L}$. Thus the first gap of $\widetilde H_L$ is $L^{-2}+O(L^3e^{-L})$. The kernel $e^{-\widetilde H_L}$ has strictly positive entries, by expanding the exponential after a scalar shift to a nonnegative irreducible matrix. It is also positive as an operator. At lattice spacing $1/L$ the physical transfer gap tends to zero.

For every normalized $f$ in the upper relative band $[\eta,1]$ of this normalized transfer with $\eta\to1$,
$$
         \langle f,H_L f\rangle\le -\log\eta+2L^3e^{-L}=:q_L\to0.
$$
Take an open chain of $k\le L$ consecutive sites beginning at any site. On this chain set $c_j=\prod_{i<j}(1-2n_i)a_j$. The two-by-two matrix identities give $\{c_i,c_j^*\}=\delta_{ij}$ and $\{c_i,c_j\}=0$. Consecutive sites have $c_i^*c_{i+1}=a_i^*a_{i+1}$, so
$$
 \sum_{j<k}\|(c_j-c_{j+1})f\|^2\le q_L,\qquad
 \|k^{-1}\textstyle\sum_{j\le k}c_j\|\le k^{-1/2}.
$$
Hence $\|a_1 f\|=\|c_1 f\|\le k^{-1/2}+\sqrt{kq_L}$. Choose $k\to\infty$ with $k q_L\to0$. On any fixed set of sites the probability of at least one occupation tends uniformly to zero by a union bound. The reduced density has trace distance tending to zero from the all-zero patch state by the pure-state fidelity bound. This includes the perturbed vacuum, proving the analog of (1) even for arbitrary fixed subsets. Yet the first excitation survives $L$ steps almost perfectly.

The missing estimate for Wilson theory must control the surviving extended information. Even a strict bound on (9) at a physical scale would concern the first transfer ratio. Multiplicities in the [thermal trace](physical-purity.md) or the actual [stress response](../status.md) still require their own bridge to the continuum. None of the paper estimates here establishes that bridge or a spectral gap.
