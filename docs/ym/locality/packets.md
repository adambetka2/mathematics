# A neutral disturbance on its own spatial and time scale

19 December 2026 · [Gaussian comparison](dynamics.md) · [Earlier low levels in small volumes](../bending/growing-box.md)

**Paper proof for review.** For the continuous-time Wilson SU(2) Hamiltonian at arbitrarily large spatial volume, the log-vacuum estimate gives a local gauge-invariant trial in the trivial electric-flux sector. It has variance bounded below and Dirichlet energy of order at most the inverse of its spatial width. The construction also gives its two-time scaling limit strictly inside the range of control. This is an upper bound on the neutral threshold. In particular any proposed uniform rigidity estimate on the scale of the elementary transverse fluctuations must lose strength with distance.

## 1. Observable and conclusions

Keep the notation and hypotheses of [the time comparison](dynamics.md). For an integer width R with $1\le R\le\sqrt m$ and center o, fix a nonzero real smooth compactly supported profile $j$ in the unit ball of $\mathbb R^3$. Use one plaquette orientation, say 12. For p in this orientation based at x put
$$
 \theta_p=R^{-1}j((x-o)/R).
$$
Take the short coordinate path from o to x inside this support cube, with negative steps when necessary. Let $S^0_p$ conjugate by its parallel transport. Define the three-vector and its spherical probe
$$
 B_R=\sum_p\theta_p S^0_p \frac{\operatorname{Im} U_p}{\sqrt{2h}},
 \qquad f_R=\operatorname{sinc}(\lambda|B_R|),
 \qquad 0\ne\lambda\in\mathbb R .
$$
Vertex gauge transformations rotate $B_R$ at o. The scalar is invariant, also under any of the three center transformations across periodic seams. In fact every plaquette has even total seam parity and conjugating paths cancel central signs. The support comprises just the faces and paths within a cube of side $2R+3$. No path to a distant auxiliary window root is part of the observable.

There exist $c,c_0,C>0$ depending only on the chosen profile and $\lambda$ such that for m sufficiently large and $R=\lfloor c\sqrt m\rfloor$,
$$
 \operatorname{Var}(f_R)\ge c_0,\qquad
 h\langle|D f_R|^2\rangle\le C/R,\qquad
 \boxed{\displaystyle
 h\,(E_{+,1}^{\rm el}-E_{+,0}^{\rm el})\le C/\sqrt m
 \le C'(h^{1/8}+N^{-1/2}) .}
 \tag{1}
$$
Here $E_{+,j}^{\rm el}$ are eigenvalues of $-\Delta+V/h^2$ in the trivial electric-flux gauge singlet sector. No assumption relating N to h is required. This estimate yields a growing-volume range, while the sharper fixed-volume low-level expansion concerns a different regime.

For $R\to\infty$ with $R^2/m\to0$, at each fixed $\tau\ge0$ the centered correlation tends to
$$
 \boxed{\displaystyle
 \langle f_R P_{R\tau} f_R\rangle-\langle f_R\rangle^2
 \longrightarrow
 e^{-\lambda^2 c_j(0)}
 \left[\frac{\sinh(\lambda^2 c_j(\tau))}{\lambda^2 c_j(\tau)}-1\right],}
 \tag{2}
$$
where $\widehat j(\xi)=\int j(x)e^{-i x\cdot\xi}\,dx$ and
$$
 c_j(\tau)=\frac1{2\sqrt8}\int_{\mathbb R^3}
  |\widehat j(\xi)|^2\frac{\xi_1^2+\xi_2^2}{|\xi|}
       e^{-\tau |\xi|/\sqrt2}\,\frac{d^3\xi}{(2\pi)^3}.
 \tag{3}
$$
The limit is positive for finite $\tau$ and tends to zero as $\tau\to\infty$. It is a limit on increasing numbers of links. A physical time in a continuum construction can require many more.

## 2. First use the long transport paths

Work in the central windows of [the time comparison](dynamics.md), using their own rotated color frames. For m large the support, the adjacent links and the short paths lie on the plateaus. Temporarily replace $S^0_p$ by $S_p$ from the window. To test its characteristic function take the face array $\theta$ times any fixed bounded color vector, with zero real coordinate. The notation $\theta$ below includes this vector. We need the following estimates for $\phi_s=L_s\theta=e^{-2sF}\theta$, $0\le s\le T R$, T fixed:
$$
 \|\phi_s\|_1\le C R^2,\quad \|\phi_s\|_2\le C\sqrt R,\quad
 \|A_0^*\phi_s\|_1+\|(F-C_{\rm face})\phi_s\|_1\le C R,\quad
 \|A_0^*\phi_s\|_2\le C R^{-1/2},\quad
 b_*(\phi_s)\le C\sqrt R/m.
 \tag{4}
$$
Here $C_{\rm face}=\sqrt{A_0 A_0^*}$ is denoted by C in the time comparison. The first, second and first-difference estimates follow by summation and scalar convolution contraction. For $F$ and $C_{\rm face}$, split their integral formulas in (10) of that note at time R. Before R apply the second differences to the initial profile, which has second-difference one-norm bounded by a constant. Later use the kernel bound $C/(1+s)^2$ times $\|\theta\|_1$. For the last estimate, multiply $A_0^* L_s\theta$ by the distance to o. The frequency difference of the symbol contributes $O(\|\theta\|_2)$ as in (11) there. For clarity, write $A_0^* L_s\theta=L_s(A_0^*\theta)$. The weight on $A_0^*\theta$ itself gives $O(R\|A_0^*\theta\|_2)$, and the commutator with $L_s$ gives $O(s\|A_0^*\theta\|_2)$ since its multiplier is $O(s)$-Lipschitz. This proves the claimed bound directly for $s\le TR$.

In (6) and (9) of that note,
$$
 J(\phi_s)\le C(\sqrt R/m+R^2/m^{3/2}),\qquad
 \theta\cdot C_{\rm face}\theta\le\|\theta\|_2\|A_0^*\theta\|_2\le C.
$$
The full error for the one-time or two-time characteristic function is therefore at most $C_T R^2/m$ in translation average. This holds for arbitrary bounded color vectors at either endpoint. All estimates are estimates on the actual finite Hamiltonian before taking any limit.

## 3. Remove the long paths

One must control the change in the observable, since comparing each rotation separately by absolute first moments needlessly loses a power of R. Let $S_{r,o}$ denote conjugation by the path from the window origin to o. Define
$$
 L_p=S_{r,o} S^0_p S_p^{-1}.
$$
The rotation is that of a product of at most $3R$ links of the long-path transformed configuration. By the internal edge estimate, the triangle inequality and boundedness of rotations,
$$
 \|L_p-I\|_{L^2}\le C R/m,\qquad
 \|D L_p\|_{\rm HS}\le C\sqrt m .
$$
For the derivative, the three constituent simple paths each have length $O(m)$. An edge can be used at most three times in the unreduced concatenation. All estimates here hold for each central window.

Put $c_p=(L_p-I)^*\theta_p$, now with a fixed color vector included. Write $D_0=c\cdot X$ for the scalar difference. The plaquette weight equals one on the support. With $v=R_r^* a P^* c$ where $R_r$ denotes the link rotation, we have
$$
 D_0=c\cdot e-\sqrt h\,v\cdot g,\quad
 \|c\cdot e\|_{L^2(\mathbb E)}\le C R^2/m,
 \quad \|v\|_{L^2(\mathbb E)}\le C R^{3/2}/m.
$$
The first bound uses (4) of the time comparison and the uniform bound $|c_p|\le2|\theta_p|$. Moreover
$$
 \|\sqrt h\operatorname{div} v\|_{L^2(\mathbb E)}\le C R^2/m^{3/2},\qquad
 \|\sqrt h D D_0\|_{L^2(\mathbb E)}
 \le C(R^{3/2}/m+R^2/m^{3/2}).
 \tag{5}
$$
For divergence the link rotations contribute zero as before. Each differentiated coefficient $c_p$ pairs with a row of $P a R_r$, of Euclidean norm at most one. Sum $\sqrt{mh}|\theta_p|$ over faces and the fixed number of colors. For the gradient, the part differentiating the actual plaquettes is bounded by the uniform operator bound on A times the norm of c. The derivatives of $S_p$ and $L_p$ cost at most $C\sqrt{mh}|\theta_p|$ per face in $L^2$, using $\langle|W_p|^2\rangle\le Ch$.

Integrate the equation for $D_0$ against $D_0$ itself. The result is
$$
 \mathbb E D_0^2=
 \mathbb E(D_0 c\cdot e)+\tfrac12\mathbb E(\sqrt h D_0\operatorname{div}v)
 +\tfrac12\mathbb E(v\cdot\sqrt h D D_0).
$$
Cauchy–Schwarz and (5) give $\|D_0\|_{L^2(\mathbb E)}\le C R^2/m$. This step uses the integration by parts of the true measure and does not assume independence of the color rotations and the field. Thus the spherical averages can be replaced at either endpoint, with total error $O(R^2/m)$ by the Lipschitz bound for the exponential and Markov contraction. The remaining common color rotation $S_{r,o}$ disappears exactly in the spherical average. We have also proved
$$
 h\langle |D f_R|^2\rangle\le C(R^{-1/2}+\sqrt R/m+R^2/m^{3/2}+R^{3/2}/m)^2\le C'/R.
$$
Indeed apply (5) and the long-path gradient estimate before spherical averaging. The scalar average removes the possibly configuration-dependent common rotation identically, including its derivative. Use Jensen's inequality for the average.

## 4. The finite covariance and its limit

Take the color vector to have length one. The exact free covariance on the right of (8) of the time comparison for this packet is
$$
 c_{N,R}(\tau)=\frac{1}{2 N^3}\sum_{k\ne0}
 \left|\sum_x R^{-1}j((x-o)/R)e^{-2\pi i k\cdot x/N}\right|^2
 \frac{|d_1(k)|^2+|d_2(k)|^2}{\sqrt8\,s(k)}
 e^{-2 R\tau u_k},\quad d_j(k)=e^{2\pi i k_j/N}-1 .
$$
The factor is the 12 diagonal of $A_0A_0^*/u_k$. By Poisson summation or repeated finite differences, the inner amplitude is bounded by $C_D R^2(1+R|k|/N)^{-D}$ in centered representatives for every fixed D. After dividing by $R^2$ and removing the center phase, it tends to $\widehat j(\xi)$ at $\xi=2\pi R k/N$ on compact subsets. Since $R/N\to0$, the sums converge to (3) by Riemann summation with uniform tails. This holds also at $\tau=0$.

Spherical averaging now gives (2) with the corresponding finite covariance and an $O_T(R^2/m)$ error before passing to the limit. The limit at zero is strictly positive since $j\ne0$. Taking $R=\lfloor c\sqrt m\rfloor$ with c small enough keeps the error below a quarter of that limiting variance for all large m. The energy bound above and the variational principle applied to $(f_R-\langle f_R\rangle)\psi$ give (1).

## 5. Meaning for the gap attempt

The scale in (1) is for h times the electric Hamiltonian. For $H_{\rm phys}=\kappa H_{\rm el}$ a physical threshold has to be compared with $\kappa/(h\sqrt m)$, which can still be very large. The proof explains why a uniform **bare** cost for all neutral disturbances cannot persist in these units. It is also a test of the theory of rigidity. The same sign-sensitive equations that detect a local cost allow soft neutral packets as their support grows. The part still missing is the scale dependence of the interacting remainder beyond the free transverse term.
