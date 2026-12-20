# An energy bound for a disturbance visible in a cube

16 December 2026 · [Balanced signs](balanced-signs.md) · [Color obstruction](color-cost.md) · [Matching packets](fast-tuning.md) · [Checks](color-cost.md)

**Proposed paper proof for review.** In the continuous-time spatial SU(2) Hamiltonian at weak bare coupling, an arbitrary bounded deformation with a fixed amount of signal in a cube of $r$ lattice spacings costs at least a constant times $\kappa\sqrt b/r$. The deformation can also depend on everything outside the cube. The proof estimates the actual vacuum, allows arbitrarily large total volume, and leaves a restriction on the size of the **observed** cube. It does not reach fixed physical radii on a logarithmic coupling trajectory.

The local leading law is Gaussian. This part of the cost is also present in free fields. The separate [non-Abelian estimate](color-cost.md) controls a fluctuating adjoint direction in the full space. For context on weak-coupling Gaussian approximations see [Chatterjee's Euclidean free energy result](https://arxiv.org/abs/1602.01222), which treats a different partition function. No statement of priority is intended.

## 1. Statement

Use [the notation of the color calculation](color-cost.md#1-statement) and write
$$
 s=b^{-1/4},\quad M=N^3,\quad
 \mathcal Q(u)=\kappa\int|D u|^2\,d\rho .
$$
Here $s$ is dimensionless. Let $\mathcal B$ be all links inside a translate of $[0,r]^3$ with integer endpoints, $r\ge1$. Suppose $s$ is sufficiently small, $r\le s^{-1/60}$ and $N\ge100\lceil s^{-2/9}\rceil$. For a centered real bounded gauge-invariant $u$ in the form domain, the proposed estimate is
$$
 \boxed{\quad
 \|\mathbb E_\rho[u\mid\mathcal B]\|_{L^1(\rho)}
 \le C\sqrt{\frac{r\,\mathcal Q(u)}{\kappa\sqrt b}}
       + C r^{10}s^{2/9}\|u\|_\infty .\quad}                       \tag{1}
$$
Constants are absolute and may change from line to line. There is no upper limit on $N$. The exponents in the assumptions are conservative. The error is at most $C s^{1/18}\|u\|_\infty$ in this range. The left side is the largest correlation with a bounded test on these links of sup norm at most one. A gauge average of such a test leaves its support in the cube and its correlation with $u$ unchanged.

In particular, for $\|u\|_\infty\le 8$, $\|u\|_2^2\ge1/2$, measurable in the cube, the left side is at least $1/16$. For all sufficiently small $s$ the energy is at least $c\kappa\sqrt b/r$. The same order of cost holds if the deformation is measured anywhere but has fixed nonzero correlation with a bounded cube test. One can give $u$ the three translation constraints of [Balanced signs](balanced-signs.md) without changing the proof.

For $\kappa=g_0^2/(2a)$ and $b=B/g_0^4$ with $B>0$ fixed this lower bound is $c\sqrt B/(2ar)$. The largest allowed $r$ grows only like $g_0^{-1/60}$. In particular $ar$ still goes to zero if $1/g_0^2$ grows logarithmically with $1/a$. In that limit every bounded deformation of bounded physical energy becomes undetectable by any one of these small cubes. A sign depending on a large spatial average may well have this property. No control of a coherent sum of arbitrarily many tests is claimed.

## 2. A volume-uniform square for the interacting vacuum

Let $F(U)$ be the real quaternion array $(U_p-I)/\sqrt2$ based at the lower corner of each positive face. Then $|F|^2=V$. Write $J=DF$ in the orthonormal left-multiplication frame, $J_0=J(I)$, and
$$
 S_\delta=(J^\top J+\delta^2 I)^{-1/2}J^\top,\qquad
 \delta=\sqrt s,\qquad e_N=\operatorname{tr}|J_0| .
$$
The matrix $S_\delta$ is a contraction from face coordinates to link coordinates. $J_0$ is the usual lattice curl divided by $\sqrt8$ in the three imaginary components. Hence $e_N$ is exactly the flat oscillator sum of [Weak box](weak-box.md#1-quantum-cost-along-the-flat-configurations). All unqualified matrix norms in the proof are operator norms. HS denotes Hilbert–Schmidt. Define
$$
 R=sD\ell+S_\delta F/s,\qquad Z=(I-S_\delta^\top S_\delta)F/s .
$$
The estimates used below, uniformly in $N\ge5$, are
$$
 \left|s^2 E_0/\kappa-e_N\right|\le C M\sqrt s,\qquad
 \mathbb E_\rho(|R|^2+|Z|^2)\le C M\sqrt s,\qquad
 \mathbb E_\rho\big(s^2|D\ell|^2+|F|^2/s^2\big)\le CM .             \tag{2}
$$
All energies here include the constant in $bV$. Translation symmetry gives the corresponding per-site bounds, including each orientation separately.

**Trial upper bound.** Use stereographic coordinates $x_e$ with unit differential in the link metric at the identity. The unit quaternion is $(1-|x|^2/16,x/2)/(1+|x|^2/16)$ and the metric factor is $(1+|x|^2/16)^{-2}$. Pass to flat Lebesgue measure by absorbing the square root of the Haar density. Use the normalized Gaussian wave function proportional to
$\exp(-x^\top\omega x/(2s^2))$ with $\omega=(J_0^\top J_0+s^{4/3}I)^{1/2}$. At fixed volume the wave function including the inverse measure factor extends by zero at the missing poles. Gauge invariance of the trial function is unnecessary since the strictly positive absolute ground state is gauge invariant.

The flat quadratic energy in scaled units, $-s^2\Delta+|J_0 x|^2/s^2$, is at most $\operatorname{tr}\omega\le e_N+CMs^{2/3}$. To check the coordinate errors, each marginal component of $x$ has variance at most $s^{4/3}/2$ and each component of the Gaussian log derivative has variance $O(s^{-2})$. The inverse metric differs from identity by $O(|x_e|^2+|x_e|^4)$ and the added link log derivative from the Jacobian is $O(|x_e|)$. Cauchy–Schwarz and Gaussian moments bound the scaled kinetic error by $CMs^{4/3}$ for $s\le1$. In the Taylor expansion of a plaquette the cubic has zero expectation. The remainder is bounded by $C(\sum_{e\in p}|x_e|)^4$, also outside a fixed small ball by boundedness of the plaquette and polynomial growth of the Taylor terms. This costs $CMs^{2/3}$ after division by $s^2$. Thus the upper bound holds and gives the last bound of (2) by nonnegativity.

**Square completion.** Write $S=S_\delta$. Haar integration by parts gives
$$
 \frac{s^2 E_0}{\kappa}
  =\mathbb E_\rho\left[
    |R|^2+\frac{F^\top(I-S^\top S)F}{s^2}
    +\operatorname{tr}(S J)+(\operatorname{div}S)\cdot F\right],   \tag{3}
$$
where $(\operatorname{div}S)_p=\sum_i D_i S_{ip}$, including component indices. The second term dominates $|Z|^2$. The scalar inequality $x^2/\sqrt{x^2+\delta^2}\ge x-\delta$ gives $\operatorname{tr}(SJ)\ge\operatorname{tr}|J|-CM\delta$.

Here are derivative estimates needed to use (3):
$$
 \|D_i S\|\le C/\delta,\qquad |\operatorname{div}S|\le C\sqrt M/\delta .   \tag{4}
$$
Dilate $J$ to the symmetric matrix $B=\left(\begin{smallmatrix}0&J^\top\\J&0\end{smallmatrix}\right)$. $S$ is the upper right block of $B(B^2+\delta^2 I)^{-1/2}$. Write this last matrix as $1/\pi$ times the integral from zero to infinity of $(B+iq)^{-1}+(B-iq)^{-1}$ with $q=\sqrt{\delta^2+t^2}$. The derivative of either resolvent is $-R_q(D_i B)R_q$. Each $D_i B$ has bounded norm and is supported on rows and columns in a bounded neighborhood $P_i$ of the link. These coordinate projections have bounded overlap. Against a unit vector $v$ on the face side the divergence integrand is bounded by
$$
 C q^{-1}\sum_i |P_i R_q v|
 \le C q^{-1}\sqrt M\,|R_q v|\le C\sqrt M/q^2 .
$$
Integrate to obtain (4). In particular the last term of (3) costs at most $CMs/\delta$ in expectation. No derivative of a zero singular vector is used.

**Trace lower bound in a curved field.** Let $d_0$ be the covariant forward difference on vertex colors and $d_1$ its antisymmetric curl on link colors as in [the magnetic remainder](color-cost.md#4-the-magnetic-remainder-is-local-and-can-have-either-sign). Comparing each varied word with the word having the middle holonomy set to identity gives
$\|\sqrt8 J-d_1\|_{\rm HS}\le C|F|$, with $d_1$ embedded in the imaginary components. Hence their trace norms differ by at most $C\sqrt M|F|$. With $\Delta_U=d_0^*d_0$ the elementary curl identity gives
$$
 d_1^*d_1+d_0d_0^*=\operatorname{diag}(\Delta_U,\Delta_U,\Delta_U)+B_U,
 \qquad \|B_U\|_1\le C\sqrt M |F|.
$$
Here $\|\cdot\|_1$ is trace norm. Each off-diagonal commutator is a difference of two transports around a square and the HS bound follows by summing their squared entry bounds. For positive matrices $X,Y$ of dimension $n$,
$|\operatorname{tr}\sqrt X-\operatorname{tr}\sqrt Y|\le\sqrt{n\|X-Y\|_1}$. Indeed $X\le Y+|X-Y|$. Use trace monotonicity and subadditivity of the trace square root, the latter by the trace norm triangle inequality for a vertical stack of the two square roots. Interchange $X,Y$ as needed.

The same stack inequality subtracts at most $\operatorname{tr}\sqrt{\Delta_U}$ for $d_0^*$ from the combined trace, so
$$
 \operatorname{tr}|d_1|
 \ge 2\operatorname{tr}\sqrt{\Delta_U}-C M^{3/4}|F|^{1/2}.
$$
Finally $\operatorname{tr}\sqrt{\Delta_U}\ge\operatorname{tr}\sqrt{\Delta_I}$. In the positive walk expansion for the covariant heat trace each closed walk carries the trace of an orthogonal color transport, bounded above by three. Integrate the difference of the heat traces with the positive square-root kernel $t^{-3/2}/(2\sqrt\pi)$. At identity the curl trace is exactly twice the vertex square-root trace by Fourier decomposition, including zero modes. This proves $\mathbb E_\rho\operatorname{tr}|J|\ge e_N-CM\sqrt s$. Equations (3) and (4) now prove all of (2).

## 3. A well-conditioned Gaussian comparison for the cube

Use the rooted coordinate-ordered tree in the cube. Transform its links to identity by transport from the root, leaving $O(r^3)$ off-tree links called chords. For chord $c$ let $H_c$ be its holonomy in this frame, and set $Y_c=\operatorname{Im}H_c/(\sqrt2 s)$. A gauge-invariant local test is a function of the chord holonomies. It is a function of $Y$ alone wherever the real parts are positive. Denote the signed chord-cycle matrix on link colors by $T$. Each row has length at most $Cr$ in number of links and the chord columns form an identity. The loops lie entirely in the cube.

Write $J_{\rm box}$ for the flat curl divided by $\sqrt8$ inside the cube with open boundary. There is a face matrix $L$ (zero on real quaternion components), with
$$
 L J_0=T/\sqrt8,\quad
 \operatorname{ran} L^\top\subset\operatorname{ran} J_{\rm box},
 \qquad \|L\|_{\rm HS}\le C r^3 .
$$
Use the minimum norm solution row by row, extending the face coefficients by zero. Every cycle row kills the kernel of $J_{\rm box}$ since a curl-free field on a cube is a vertex gradient by path integration. The smallest nonzero singular value of $J_{\rm box}$ is at least $c/r$. One proof uses the singular value decomposition of the forward difference on a path of $r+1$ vertices with nonzero singular values $2\sin(k\pi/(2r+2))$, $1\le k\le r$. Take tensor products of vertex bases on unoccupied directions and edge bases on occupied directions. At each triple of frequencies exterior differentiation wedges with the vector of the three singular values, with zero-frequency directions absent from the edge slots. Nonzero singular values of this wedge are the length of the vector. This proves the claimed inverse bound and the bound on $L$ since $\|T\|_{\rm HS}\le Cr^2$.

Put $K_0=(J_0J_0^\top)^{1/2}$ and $\Sigma=L K_0 L^\top/2$. We use
$$
 \Sigma\ge cI,\qquad \|\Sigma^{1/2}\|\le Cr^3,\qquad
 \|\Sigma^{-1/2}L\|\le C\sqrt r .                                \tag{5}
$$
The first follows from $K_0\ge J_0 J_0^\top/\|J_0\|$ and the identity chord columns. The second follows from the HS bound. To see the last estimate, take $y=L^\top v$. Solve $J_{\rm box}z=y$ with $\|z\|\le Cr\|y\|$. Extend $z$ to a global link field $\tilde z$ by folding an enlarged cube back onto the original one in each coordinate, then cutting off outside. More explicitly use the triangular wave of period $2r$, equal to the identity on $[0,r]$, and pull a link back with the sign of its orientation. Each elementary face maps to an elementary face with a possible sign. In $[-2r,3r]^3$ all multiplicities are bounded by an absolute constant. Multiply by a cutoff equal to one on the original links, zero near the outer boundary and varying by at most $C/r$ on adjacent links. The product rule on each face gives
$\|\tilde z\|\le Cr\|y\|$ and $\|J_0\tilde z\|\le C\|y\|$. The torus size assumption makes this construction unambiguous. By the singular decomposition of $J_0$,
$$
 \|y\|^4=|\langle y,J_0\tilde z\rangle|^2
  \le \langle y,K_0y\rangle\,\|\tilde z\|\,\|J_0\tilde z\|
  \le Cr\langle y,K_0y\rangle\|y\|^2 .
$$
This is (5). In what follows write $L_*=\Sigma^{-1/2}L$ and $z=\Sigma^{-1/2}Y$ for the standardized observations.

## 4. Controlling the actual derivatives of the observations

Let $G$ denote the tree gauge transformation on the given configuration, $\mathcal R$ its rotation of face quaternions by conjugation at their basepoints, and $\mathcal U$ its rotations of the link tangent frames at their origins. We only need the values of $\mathcal R$ on faces in the cube. Write $U^G$ for the fixed-gauge configuration. Covariance at each fixed $U$ gives $J(U^G)=\mathcal R J(U)\mathcal U^\top$. When differentiating the gauge-fixed chord readings one must also differentiate the tree paths. This is included in $T$.

A tree cycle of length $O(r)$ is filled by at most $Cr^2$ elementary plaquettes by exchanging adjacent coordinate steps and cancelling inverse steps. Bi-invariance of quaternion distance and (2) give
$$
 \|H_c-I\|_{L^2(\rho)}\le Cr^2s,\qquad
 \mathbb E_\rho\sum_c (1-\operatorname{Re}H_c)\le Cr^7s^2 .        \tag{6}
$$
We record two linearization errors:
$$
 \mathbb E_\rho |z-L_*\mathcal R F/s|\le Cr^{15/2}s,\qquad
 \|sDz-L_*J_0\mathcal U\|_{L^2({\rm HS})}\le Cr^4s .              \tag{7}
$$
For the first, expand the plaquettes after tree fixing using link coordinates $2\operatorname{Im}U_e^G$. The difference of $F(U^G)$ from its linear part on a face is bounded by $C\sum_{e\in p}|U_e^G-I|^2$ globally by multiplication of four unit factors. On tree links the coordinates vanish and on chords $T$ acts as the identity. Sum, apply (5) and divide by $s$. For the second, compute the derivative of the complete based loop word at $U^G$ with the gauge choice held fixed in this computation. All its factors except the chord are identity. Each differentiated occurrence differs from its value at identity by at most $C|H_c-I|$. Each link occurs at most twice. Sum squares over the $O(r)$ occurrences per row, then over the rows and apply (5).

We also need the local comparison for $K(U)=(J J^\top)^{1/2}$. With $P$ projecting onto faces inside the cube,
$$
 \left\|\,\|P(\mathcal R J S\mathcal R^\top-K_0)P\|\,\right\|_{L^2(\rho)}
 \le C s^{2/9}.                                                   \tag{8}
$$
First $\|JS-K(U)\|\le\delta$ by the scalar singular value bound. To localize the square root, use the face block of $|B|$ for the symmetric dilation in §2. On the fixed spectral interval $[-C,C]$, approximate absolute value by a polynomial of degree $k=\lceil s^{-2/9}\rceil$ with uniform error $O(1/k)$. Indeed the cosine series of $|\cos t|$ has coefficients $O(n^{-2})$ by integration by parts on its smooth pieces. Truncation and the Chebyshev identity give the polynomial. The compressed polynomial uses only links within distance $O(k)$, since $B$ is a face-link incidence matrix. The box $[-4k,5k]^3$ suffices. Extend the coordinate-ordered tree from the same root into this box, using negative steps for negative coordinates. The paths in the original cube are unchanged. Fix this gauge there and replace links outside the enlarged box by identity. This changes neither compressed polynomial. The HS difference between the modified dilation and its flat value has $L^2(\rho)$ norm at most $C k^{7/2}s$ by the argument of (6), counting $O(k^3)$ links. For symmetric matrices the absolute-value map is 1-Lipschitz in HS norm. Express both differences between an eigenbasis of the first and an eigenbasis of the second, then use $||x|-|y||\le|x-y|$. Combining the two polynomial errors with this HS comparison gives (8).

## 5. A right inverse with controlled divergence

Let $B_z=sDz$, and use the link-by-observation matrix $t_0=S\mathcal R^\top L_*^\top/2$. It has norm at most $C\sqrt r$. Equations (2), (4), (5), (7) and (8) imply
$$
 \begin{aligned}
 \mathbb E_\rho |z+2s t_0^\top D\ell| &\le C(r^{15/2}s+r^2s^{1/4}),\\
 s\,\mathbb E_\rho|\operatorname{div} t_0| &\le C(r^2\sqrt s+r^{7/2}s),\\
 \|I-B_z t_0\|_{L^2({\rm HS})} &\le C r^5 s^{2/9} .
 \end{aligned}                                                    \tag{9}
$$
For the first line the residuals are $L_*\mathcal R(Z+S^\top R)$ and the first error in (7). The field $S^\top R$ has squared norm per site at most $C\sqrt s$ in expectation by contraction and translation covariance before gauge fixing. The local restriction to $O(r^3)$ faces costs $Cr^{3/2}$ in norm, followed by (5). For the second line the derivative on $S$ uses the per-site version of (4) by translation symmetry. A single link derivative of the tree rotation has norm bounded by a constant since each tree path uses it at most once. At most $Cr^3$ derivatives contribute. For the last line the error replacing $B_z$ by $L_* J_0\mathcal U$ is at most $Cr^{9/2}s$ in the product. The remaining matrix is $L_*\mathcal R J S\mathcal R^\top L_*^\top/2$. Compare with $L_*K_0 L_*^\top/2=I$ using (8), the operator bound (5) twice and a factor $Cr^{3/2}$ to bound the HS norm.

To test a bounded measurable reading it is useful to have an **exact** inverse, avoiding any control of its derivatives. Let $\chi$ be a smooth cutoff of $\sum_c(1-\operatorname{Re}H_c)$ equal to one below $1/8$ and zero above $1/4$. Denote the injection of the chord tangent columns by $I_c$. On this support $B_c=s(DY)I_c$ is block diagonal with inverse bounded by an absolute constant. In fact each block is the imaginary part of multiplication of a unit tangent quaternion by $H_c$ up to rotations and the fixed factor $1/\sqrt8$. Its minimum singular value is $|\operatorname{Re}H_c|/\sqrt8$. Put
$$
 t=\chi t_0+t_1,\qquad
 t_1=\chi I_c B_c^{-1}\Sigma^{1/2}(I-B_z t_0).
$$
Extend the correction by zero. Then $B_z t=\chi I$ and
$$
 \|t_1\|_{L^2({\rm HS})}\le C r^8s^{2/9},
 \qquad
 \mathbb E_\rho|\chi z+2s t^\top D\ell+s\operatorname{div}t|
       \le Cr^{10}s^{2/9}.                                      \tag{10}
$$
For the correction to the score use (9), (5) and Cauchy–Schwarz with $\|s D_{\rm chords}\ell\|_{L^2}\le Cr^{3/2}$. To check the divergence, only chord derivatives act on $t_1$. Each differentiates $\chi$ or $B_c^{-1}$ by at most a constant on this support. The deterministic HS bounds for $B_z$ and any single chord derivative of it are $Cr^2$ by the loop words. A single derivative of $t_0$ has norm at most $C\sqrt r/\delta$ by (4). The product rule, $\|\Sigma^{1/2}\|\le Cr^3$ and summation over at most $Cr^3$ chord indices bound $s|\operatorname{div}t_1|$ by $C r^{17/2}\sqrt s$. For $\chi t_0$ the additional derivative is bounded by $s\|t_0\||D\chi|\le C s r^5$ even using the crude bound $Cr^3$ on each of $O(r^3)$ derivatives of the cutoff. These terms fit (10).

## 6. Remove derivatives of the test

For a smooth bounded reading $g$ on the observation space with $|g|\le1$, let $Z_0$ be a standard normal vector of the same dimension. There is a vector field $v$ with
$$
 \operatorname{div}v-z\cdot v=g(z)-\mathbb E g(Z_0),\qquad
 \sup|v|\le\sqrt{\pi/2}.
$$
Indeed use minus the gradient of the time integral of the centered Ornstein–Uhlenbeck evolution of $g$. The directional derivative of the Gaussian average at $e^{-t}z+\sqrt{1-e^{-2t}}Z_0$ costs at most $\sqrt{2/\pi}\,e^{-t}/\sqrt{1-e^{-2t}}$ by Gaussian integration by parts. Integrate in $t$, initially using smooth compactly supported tests. No dimension factor occurs.

Integrate the weighted divergence of $u\,t\,v(z)$ on link space. Since $B_z t=\chi I$ the exact result is
$$
 \mathbb E_\rho \chi u(g(z)-\mathbb E g(Z_0))
  =-\mathbb E_\rho\left\langle
   s\,t^\top Du+u(\chi z+2s t^\top D\ell+s\operatorname{div}t),v(z)\right\rangle .
$$
The first term costs at most $C s\sqrt r\,\|Du\|$ by (10) and the restriction on $r$. The second is bounded by the error in (1). By (6), $\Pr(\chi\ne1)\le C r^7 s^2$. Thus the estimate extends to bounded Borel tests by approximation in the finite measures involved. For a test on the full cube, gauge average it and take its version on chord coordinates using the positive real branches on the support of $\chi$. Elsewhere extend by any value of modulus at most one. Since $u$ is centered the constant Gaussian mean costs only the cutoff error. Taking the supremum proves (1).

The same computation with $u=1$ gives total variation convergence of the standardized chord readings to standard normal in the indicated range, with error $Cr^{10}s^{2/9}$. This assertion concerns the chosen tree coordinates with a growing but restricted number of lattice links. The proof uses the bare spatial Hamiltonian, with time already continuous. It does not construct an interacting four-dimensional continuum measure or bound the energy of an arbitrary spatially distributed neutral deformation.
