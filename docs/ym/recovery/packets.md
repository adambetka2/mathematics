# A family of Wilson excitations and their sharp recovery cost

[Overview](../recovery.md) · [Comparison lemma](comparison.md) · [General recovery criterion](recovery.md)

We work with the four-dimensional isotropic $SU(2)$ Wilson law in [Comparison](comparison.md). At each fixed $\beta$ let the state be **any weak subsequential limit of periodic even tori** as the side tends to infinity. Such limits exist by compactness, with no uniqueness assumption. All bounds below hold for any such selection. This is the thermodynamic limit first. A construction taking the continuum limit in a fixed physical volume first requires its own passage of limits.

## Statement

Let $\epsilon_\beta=\beta^{-1/12}(\log\beta)^{1/3}$ and $R_\beta=\epsilon_\beta^{-1/2}$. There exist positive constants $c_0,c_1,c_2,p_0$ and an integer $R_0$ independent of the volume and coupling. For sufficiently large $\beta$ and every integer
$$
R_0\le R\le c_0 R_\beta
$$
we construct a gauge-invariant observable $0\le F_R\le1$ supported in a spatial cube of side $O(R)$ on a single time slice. Its transfer spectral measure in lattice energy units has
$$
\nu_{F_R}\big([c_1/R,c_2/R]\big)\ \ge\ p_0. \tag{1}
$$
This interval excludes all zero energy. It follows that the infimum of positive lattice energies is at most $C\beta^{-1/24}(\log\beta)^{1/6}$. The estimate goes in the **upper** direction. A positive physical mass would require a lower estimate at a much smaller energy.

A time difference $g_R$ of the packet has norm bounded above and below by constants. For $D^*D=I-T$, where $T$ translates by two lattice steps in the reflected Hilbert space, we obtain
$$
\inf_{D^*j=g_R}\|j\|^2\asymp R . \tag{2}
$$
The lower bound persists for sufficiently small absolute residuals. The proof constructs a current at the upper bound. This is a result for a family of sources.

## Reflection and the spectral variable

Use time-zero site reflection $\Theta$ with conjugation of the values of observables. For bounded cylinder functions supported at nonnegative times, the sesquilinear form is $\langle A,B\rangle=\mathbb E[(\Theta A)B]$. Reflection positivity follows from conditioning on the two separating site planes as in [the comparison proof](comparison.md). A bounded cylinder observable lies in one half for all large tori. Positivity passes first to continuous cylinder functions and then by ordinary $L^2$ approximation. Take the quotient by its null space and complete. For observables using only the spatial links at time zero the norm is the ordinary $L^2$ norm.

Translation $S$ forward by one lattice step is symmetric on the cylinder domain by reflection and translation invariance. For bounded $f$,
$$
\|Sf\|^2=\langle f,S^2f\rangle\le\|f\|\,\|S^2f\|.
$$
This first gives preservation of the null space. Iterating and using $\|S^k f\|\le\|f\|_\infty$ gives contractivity. Hence $T=S^2$ is a positive self-adjoint contraction. We use even separations throughout to need only site reflection positivity.

For an observable $F$, let $\nu_F$ be the spectral measure of $T$ on $F$ expressed in $E=-\frac12\log\lambda$, allowing $E=\infty$ for $\lambda=0$. Thus for even $t>0$
$$
C_F(t)=\langle F,T^{t/2}F\rangle=\int e^{-tE}\,d\nu_F(E),\qquad C_F(0)=\nu_F([0,\infty]).
$$
Here $[0,\infty]$ includes the point at infinity. We work with uncentered correlations until explicitly centering. An atom at zero cancels out of all the differences below.

## A single plaquette

Write $K_{pq}$ for the one-color infinite-lattice Gaussian curl projection kernel. The finite-torus multiplier is the orthogonal projection onto $\{q\wedge v\}$ with $q_j=e^{ik_j}-1$, set to zero at $k=0$. The kernel at fixed displacement converges by Riemann sums. In four dimensions the diagonal is $1/2$, by symmetry and rank three per nonzero momentum among six orientations.

From (1) and (2) of [Comparison](comparison.md), averaging a common translation of any pair of faces gives
$$
\mathbb E w_p=\tfrac34+O(\epsilon_\beta),\qquad
\operatorname{Cov}(w_p,w_q)=\tfrac32 K_{pq}^2+O(\epsilon_\beta). \tag{3}
$$
Indeed $w_p=|W_p|^2/2$ with $W_p=\sqrt\beta(U_p-1)$. Replace each $W$ by its coupled Gaussian in the product of two squares. Cauchy–Schwarz uses the mean squared error and bounded sixth moments. Wick's rule gives the displayed coefficient. Uniform tails from (2) allow the averages and moments to pass to the thermodynamic limit. At equal faces the variance tends to $3/8$.

For a spatial face in directions $1,2$ and a purely time displacement $t$, set
$$
b_j(k)=4\sin^2(k_j/2),\quad B=\sum_{j=1}^3 b_j,\quad
\omega(k)=2\operatorname{arsinh}(\sqrt B/2).
$$
Fourier inversion in time gives
$$
K(t)=\int_{[-\pi,\pi]^3}
 \frac{b_1+b_2}{2\sinh\omega(k)}e^{-|t|\omega(k)}\,\frac{d^3k}{(2\pi)^3}. \tag{4}
$$
For $B>0$, the inverse of $B+2-2\cos k_4$ is the decaying sequence $e^{-|t|\omega}/(2\sinh\omega)$, verified by the three-term recurrence and its unit source at zero. At spatial momentum zero use the zero numerator. Rescale $k=u/t$. The bounded comparison $\omega(k)\asymp |k|$ on the cube provides an integrable majorant after rescaling. Spherical integration yields $t^4 K(t)\to1/\pi^2$.

Thus a single centered and equal-time normalized plaquette has vanishing correlation for **every** $t_\beta\to\infty$ as $\beta\to\infty$. Equation (3) supplies an absolute error. It gives a relative $t^{-8}$ asymptotic only when $t^8\epsilon_\beta\to0$.

## Transport first, square afterwards

Fix $\phi(u)=\prod_{i=1}^3 (1-4u_i^2)_+^6$ on $\mathbb R^3$. For the spatial $12$ face based at $(x,t)$ choose a path in that slice from $(0,t)$ to $(x,t)$ in coordinate order. Let $P_{x,t}$ be its holonomy and put
$$
Z_R(t)=\frac{\sqrt\beta}{R}\sum_{x\in\mathbb Z^3}\phi(x/R)\,
 \operatorname{Im}\left(P_{x,t}U_{12}(x,t)P_{x,t}^{-1}\right).
$$
Under gauge change the entire vector rotates by the single conjugation at the root. All its scalar products at that root are invariant. We use
$$
F_R(t)=\exp\left(-\frac{|Z_R(t)|^2}{2v_R}\right),\qquad
v_R=\operatorname{Var}\left(\frac1R\sum_x\phi(x/R) G_{12}^1(x,0)\right),
$$
where $G^1$ denotes one color of the infinite-lattice Gaussian. This $v_R$ is a computable normalization independent of $\beta$ and of the unknown Wilson correlations. For any sufficiently large $R$, it is bounded away from zero and infinity, as shown below.

Write $Z_R^G=R^{-1}\sum_x\phi(x/R)G_{12}(x,t)$ with three colors. Its one-color covariance at time $t$ is
$$
k_R(t)=\int_{[-\pi,\pi]^3}
 \left|R^{-1}\sum_x\phi(x/R)e^{ik\cdot x}\right|^2
 \frac{b_1+b_2}{2\sinh\omega(k)}e^{-|t|\omega(k)}
 \,\frac{d^3k}{(2\pi)^3},\qquad v_R=k_R(0).
$$
For $t_R/R\to s\ge0$, change variables to $u=Rk$ to obtain
$$
k_R(t_R)\longrightarrow k(s)=\int_{\mathbb R^3}
 |\widehat\phi(u)|^2\,\frac{u_1^2+u_2^2}{2|u|} e^{-s|u|}
 \,\frac{d^3u}{(2\pi)^3}. \tag{5}
$$
We take the Fourier transform with no prefactor. The normalized sum $R^{-3}\sum_x\phi(x/R)e^{iu\cdot x/R}$ converges to $\widehat\phi(u)$ and is bounded by $C(1+|u|)^{-4}$ on the rescaled cube, by four finite differences in a largest component. The remaining rescaled factor is at most $C|u|$. This proves dominated convergence, including at $s=0$. There is strictly positive weight on a set of nonzero momenta, so $k(0)>0$, $k$ strictly decreases, and $k(s)\to0$.

## Transferring the packet estimate to Wilson

Use the ordered-tree comparison at $L=\lfloor L_0\rfloor$. For $R\le L/10$, average over translations of the packet or the pair of packets on the torus. The fraction hitting a tile seam, counting the paths, is at most $C R/L$, uniformly in the time separation. Their scalar observables are bounded by one. On the other translations all links on a path are internal. In the tree gauge (3) of [Comparison](comparison.md) and its uniform moment bound give
$$
\|P_{x,t}-1\|_2\le C R L/\sqrt\beta .
$$
Conjugating a vector $u$ by $P$ changes it by at most $2|P-1||u|$. By Cauchy–Schwarz, replacing each transported scaled curvature by the untransported one costs at most $C R L/\sqrt\beta$ in mean absolute error. Replacing the latter by $G_p$ costs at most $C\epsilon_\beta$ after the translation average, by (1) of the comparison proof. The total absolute weight is $O(R^2)$. The function $z\mapsto e^{-|z|^2/(2v_R)}$ is uniformly Lipschitz for large $R$. We compare the two scalars at their own roots, without comparing root frames between times.

Taking $n\to\infty$ at fixed $\beta,R,t$ gives for the mean and for every time separation
$$
\begin{aligned}
|\mathbb E F_R-2^{-3/2}|+
\left|C_{F_R}(t)-(4-\rho_R(t)^2)^{-3/2}\right|
&\le C\big[R/L+R^2(\epsilon_\beta+RL/\sqrt\beta)\big]\\
&\le C'R^2\epsilon_\beta,\qquad \rho_R(t)=k_R(t)/v_R .
\end{aligned} \tag{6}
$$
The formula on the right of the comparison follows by integrating two standard three-dimensional normals with component-wise correlation $\rho_R$. The constants are independent of $t$. The last bound uses $R\le L/10$ and $L^2/\sqrt\beta\lesssim\epsilon_\beta^2$. No error term is multiplied by the number of time steps.

## A band of positive energy

Set $b=2\lfloor R/16\rfloor$. In the Gaussian reference the difference $C(b)-C(2b)$ tends, by (5), to
$$
d_*=\left[4-\big(k(1/8)/k(0)\big)^2\right]^{-3/2}
-\left[4-\big(k(1/4)/k(0)\big)^2\right]^{-3/2}>0 .
$$
Choose $R_0$ so this reference difference is at least $3d_*/4$. Then choose $c_0$ small enough for (6) to cost at most $d_*/4$ on the difference for $R\le c_0\epsilon_\beta^{-1/2}$. Thus $C(b)-C(2b)\ge d_*/2=:d>0$ for the Wilson fields.

In the spectral integral this difference is the integral of $x(1-x)$, $x=e^{-bE}$. Outside $d/2\le x\le1-d/2$, the integrand is at most $d/2$. Total spectral mass is at most one. Inside it is at most $1/4$, so there is mass at least $2d$ inside. Since $b\asymp R$, this proves (1). Both an exactly frozen mode and an instantly erased mode contribute zero to this test.

## An explicit current with matching lower bound

Let $j_R=D\sum_{i=0}^{b/2-1} T^i F_R$ and $g_R=(I-T^{b/2})F_R$. Telescoping gives $D^*j_R=g_R$. We have
$$
\|j_R\|^2=
 \sum_{i=0}^{b/2-1}\big(C_{F_R}(2i)-C_{F_R}(2i+b)\big)\le b/2 .
$$
It is the least-norm current because it belongs to $\operatorname{ran}D$, orthogonal to $\ker D^*$. On the band in the preceding proof, $g_R$ has norm at least $(d/2)\sqrt{2d}=:c$, and $1-\lambda=1-e^{-2E}\le 2c_2/R$. Writing $Q$ for the band projection, $\|QD^*\|^2=\|Q(I-T)Q\|\le2c_2/R$. Every $j$ with $\|D^*j-g_R\|\le c/2$ therefore satisfies $\|j\|\ge (c/2)\sqrt{R/(2c_2)}$. This proves (2) with stability to residual error.

## The full rescaled packet spectrum in the interior of the range

If $R\to\infty$ and $R^2\epsilon_\beta\to0$, the spectral measures of the **centered** packet in the variable $u=RE$ have a weak limit. Let $\pi_\phi$ be the probability law of $|u|$ in the positive integral (5) at $s=0$, normalized by $k(0)$. Then
$$
d\nu_\infty = \frac18\sum_{j\ge1}
 \frac{(3/2)_j}{j!\,4^j}\,d(\pi_\phi^{*2j}). \tag{7}
$$
Here $(x)_j$ is the rising factorial. Indeed the transform from (5)–(6) is $(4-(k(s)/k(0))^2)^{-3/2}-1/8$. Expanding the power gives (7). To see convergence directly, map energies to $y=e^{-RE}\in[0,1]$. Each positive integer moment is obtained at a nearest even time to $jR$. Rounding is harmless since $y^{j+O(1/R)}\to y^j$ uniformly for $j>0$. The zeroth moment follows at time zero. Polynomial density gives weak convergence, and the displayed limiting law has no mass at infinite energy. This is a spectrum in a growing microscopic window. It does not identify a fixed-physical-time spectrum.
