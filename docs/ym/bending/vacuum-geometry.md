# How does the vacuum change the geometry of the allowed motions?

16 December 2026 · [Hypothesis](../rigidity.md) · [Homogeneous model](matrix-valley.md) · [Computed lattice response](plaquette-motion.md) · [Quantum inverse](../../../quantum/readme.md)

**An exact calculation at finite spatial cutoff.** A field fluctuation changes a measured loop and can also rearrange the links while leaving that loop unchanged. These are precisely the two parts of our [right inverse and kernel projection](../../plan/program.md). The interacting vacuum tells us how much one type of motion can imitate the other. We can write the coupling between them as a conditional covariance, and calculate its first nonzero term.

## 1. Energy in two geometries

On a periodic cubic spatial lattice with $N^3$ sites let the configuration space be one SU(2) per link, with product Haar measure $dU$. Use the bi-invariant metric in which $i\sigma_a/2$ are orthonormal, so $-\Delta$ has eigenvalues $j(j+1)$ on a single link. Use continuous time. Write the [Kogut–Susskind Hamiltonian](https://arxiv.org/pdf/hep-lat/9312060#page=5), up to a constant, in the normalization

$$
H=\kappa(-\Delta-b W),\qquad \kappa=\frac{g_0^2}{2a},
\qquad W=\sum_p P_p,\qquad P_p=\frac12\operatorname{Tr}U_p .
$$

Here $\Delta$ is the sum of the link Laplacians, $a$ the spatial spacing, each unoriented elementary face occurs once, and $b$ denotes the dimensionless coefficient in this displayed Hamiltonian. This fixes the meaning of any series coefficient without needing to identify it with a Euclidean lattice coupling. We work in the Gauss-invariant space.

Compactness, ellipticity and strict positivity of the heat kernel give a unique smooth positive normalized ground state $\Psi$ invariant under gauge transformations. Put $E_0=\inf\operatorname{spec}H$ and $d\rho=\Psi^2dU$. For every smooth invariant $u$, integration by parts using $H\Psi=E_0\Psi$ gives

$$
\boxed{\displaystyle
\langle u\Psi,(H-E_0)u\Psi\rangle
=\kappa\int|\nabla u|^2\,d\rho,\qquad
\|u\Psi-\langle\Psi,u\Psi\rangle\Psi\|^2=\operatorname{Var}_\rho u.} \tag{1}
$$

The magnetic energy is now encoded in the probability measure. Writing $\Psi=e^{-S}$ gives
$E_0/\kappa=\Delta S-|\nabla S|^2-bW$.
Any use of $\rho$ to infer a gap must explain how the dynamics constrain it.

For a real centered physical excitation $v$ take
$y_t=e^{-t(H-E_0)/2}v/\|e^{-t(H-E_0)/2}v\|$ and $u_t=y_t/\Psi$. The [earlier evolution identity](quantum-rigidity.md) becomes

$$
\boxed{\displaystyle
-\partial_t\log\langle v,e^{-t(H-E_0)}v\rangle
=\kappa\int|\nabla u_t|^2d\rho,\qquad
-\partial_t\!\left[\kappa\int|\nabla u_t|^2d\rho\right]=4\|y_t'\|^2.} \tag{2}
$$

This answers one part of the hypothesis exactly. For the same deformation, decay in physical Euclidean time and the cost of a gradient in field configuration space give the same energy. We have used a weighted geometry of configurations. A dynamical embedding of spacetime would be an additional claim.

## 2. A measurement for which the inverse is explicit

Choose an elementary plaquette $p$. Set $\theta=\arccos P_p\in[0,\pi]$. Away from the two endpoint sets of zero Haar measure,

$$
|\nabla_\ell P_p|^2=(1-P_p^2)/4\quad(\ell\in p),\qquad
|\nabla\theta|^2=1,\qquad \Delta\theta=2\cot\theta.
$$

For the first identity express the loop matrix as $P_p I+i\mathbf w\cdot\sigma$, $|\mathbf w|^2=1-P_p^2$. A derivative on one link reads the three components of $\mathbf w/2$ up to an orthogonal transformation. The Laplacian follows from $\Delta P_p=-3P_p$. Consequently the right inverse of $D\theta$ of minimal norm is explicit,

$$
n=\nabla\theta,\qquad R_\theta c=c n,\qquad
P_{\rm tan}=I-n\otimes n,\qquad X u=n\cdot\nabla u.
$$

The energy density splits into $|Xu|^2+|P_{\rm tan}\nabla u|^2$. The second term accounts for every link deformation invisible to the chosen angle at first order. Gauge directions cost nothing in this expression for invariant functions.

Let $p_\rho(\theta)$ be the marginal density of the angle and $\mathbb E_\theta$ conditional expectation on its level set. Put $\bar u=\mathbb E_\theta u$. The weighted divergence of $n$ and its centered part are

$$
B=\operatorname{div}_\rho n=2\cot\theta+2X\log\Psi,\qquad
s=B-\mathbb E_\theta B=2(X\log\Psi-\mathbb E_\theta X\log\Psi).
$$

Integration against a smooth test of $\theta$ supported inside $(0,\pi)$ gives
$(p_\rho\bar u)'=p_\rho\mathbb E_\theta[Xu+Bu]$ and $p_\rho'=p_\rho\mathbb E_\theta B$. Subtracting gives the feedback equation

$$
\boxed{\displaystyle \bar u'=\mathbb E_\theta[Xu]
                   +\mathbb E_\theta[(u-\bar u)s].} \tag{3}
$$

The angular Jacobian $2\cot\theta$ has canceled exactly. The second term is controlled entirely by how the vacuum changes along the measured motion **at different points of the same fibre**. It vanishes for Haar measure. It also vanishes for a vacuum depending only on the chosen angle. This separates a change in the distribution of readings from the ability of hidden variables to imitate a change of reading.

## 3. Turn the equation into a lower bound

Define three constants in the Gauss-invariant class. The first is the best marginal Poincaré constant $C_B$ in
$\operatorname{Var}_{p_\rho}h\le C_B\int |h'|^2p_\rho\,d\theta$.
The second is a uniform conditional constant $C_F$ in
$\operatorname{Var}_\theta u\le C_F\,\mathbb E_\theta|P_{\rm tan}\nabla u|^2$.
The third measures the cost of compensating the vacuum response,

$$
\chi=\operatorname*{ess\,sup}_{\theta}\ \sup_u
\frac{|\mathbb E_\theta[(u-\bar u)s]|^2}
     {\mathbb E_\theta|P_{\rm tan}\nabla u|^2}. \tag{4}
$$

Take the least constant for this inequality, including zero denominators. The crude estimate is $\chi\le C_F\operatorname*{ess\,sup}_\theta\mathbb E_\theta s^2$. A sharper estimate uses the dual norm of the specific forcing $s$ on the fibre. For example, a tangential current with weighted divergence $s$ and conditional squared norm at most $\chi$ is a sufficient certificate by integration by parts.

Let $E_N,E_F$ be the integrals of $|Xu|^2, |P_{\rm tan}\nabla u|^2$ under $\rho$. Equation (3) and the law of total variance imply

$$
\operatorname{Var}_\rho u
\le C_B\big(\sqrt{E_N}+\sqrt{\chi E_F}\big)^2+C_F E_F .
$$

Thus with $M$ the displayed two-by-two matrix,

$$
\boxed{\displaystyle
\frac{\kappa}{\lambda_{\max}(M)}\le \Delta_{\rm phys}\le\frac{\kappa}{C_B},
\qquad
M=\begin{pmatrix} C_B&C_B\sqrt\chi\\
C_B\sqrt\chi&C_F+C_B\chi\end{pmatrix}.} \tag{5}
$$

Here $\Delta_{\rm phys}$ is the first physical excitation energy on this finite lattice. The upper bound follows by varying only $u=h(\theta)$. The lower bound uses every physical $u$ in (1). When $s=0$, the two costs separate. When the measured spectrum is stiff and hidden motions remain cheap, the full gap can be much smaller than the measured cost.

This proof gives a sufficient criterion. To survive refinement one needs an upper bound on $\lambda_{\max}(M)/\kappa$ uniform in physical units, as well as a nontrivial continuum construction. Conditioning on a single plaquette leaves most of the theory in $C_F$. A bound on that constant is a major dynamical input.

## 4. A first computation of the feedback in the interacting theory

Take $N\ge5$ and fixed finite lattice. At $b=0$ the ground state is constant. Nondegenerate perturbation theory and $-\Delta W=3W$ give
$\Psi=1+bW/3+O_N(b^2)$ in $C^1$ by elliptic regularity. Only the chosen plaquette and its twelve neighbors sharing one link contribute to $XW$. The chosen term $XP_p=-\sin\theta$ is constant along its fibre and drops out. Every neighbor $q$ is centered under conditional Haar even if all four links of $p$ are fixed. Hence

$$
s=\frac{2b}{3}\sum_{q\sim p} XP_q+O_N(b^2).
$$

On the shared link the angle gradient has length $1/2$. Conditional on the links of $p$, the remaining product in $q$ is Haar, so the link gradient of $P_q$ has variance $1/16$ in any fixed unit direction. Indeed a Haar unit quaternion has component variance $1/4$. Thus $\mathbb E_{\theta,0}|XP_q|^2=1/64$. Distinct terms have an unpaired exterior link and are orthogonal. We obtain

$$
\boxed{\displaystyle
\mathbb E_\theta s^2=\frac{b^2}{12}+O_N(b^3),\qquad
\chi\le\frac{b^2}{27}+O_N(|b|^3).} \tag{6}
$$

For the second estimate, each $XP_q$ has eigenvalue $9/4$ under the negative sum of the Laplacians on links outside $p$. Its three outside links each carry spin $1/2$. That exterior energy is part of the tangential energy. Integration by parts with this exterior Laplacian bounds the squared dual norm of the leading term by $(4/9)(b^2/12)$.

To control the remainder uniformly in interior $\theta$ at fixed $N$, parametrize the Haar fibre by three independent links of $p$, the uniform axis on $S^2$ in $U_p=\cos\theta\,I+i\sin\theta\,\hat n\cdot\sigma$, and all exterior links. The fourth link is determined by the product. This map has bounded differential uniformly in $\theta$ since multiplication and inversion preserve lengths in each argument and the axis derivative has a factor $\sin\theta$. Product Poincaré therefore bounds the Haar fibre constant. The perturbed conditional density relative to Haar is $1+O_N(b)$ uniformly. Center $u$ with respect to the Haar fibre when estimating (4), which is allowed because $\mathbb E_\theta s=0$. The density change and the $O_N(b^2)$ remainder then cost $O_N(b^2)$ in dual norm. Squaring proves (6).

This computation detects an interaction between a single gauge reading and its hidden environment. The [full spectral calculation](plaquette-motion.md) shows that the local stiffness and the true gap actually move in opposite directions to second order.

## 5. What can be localized?

For a collection of link-disjoint loops $\ell_\alpha$ of lengths $k_\alpha$ with no repeated links, take $\theta_\alpha=2\arccos P_{\ell_\alpha}/\sqrt{k_\alpha}$. Their gradients are orthonormal. Equations (3)–(5) extend with a vector of derivatives, projection off their span and the squared Euclidean norm of the vector covariance in (4). The geometric summand in each divergence depends only on the corresponding angle and cancels. The operator norm of the covariance is the relevant quantity. Adding separate worst-case bounds over all loops can introduce a volume factor.

For **one specified source** there is a weaker requirement. In the continuum setting of [the stress threshold argument](quantum-threshold.md), suppose physical approximations to the normalized evolved energy-density states in (2) exist with convergence of their vacuum-subtracted energies. It suffices that the three inequalities used in §3 hold *along those states* with $\lambda_{\max}(M)/\kappa\le1/\delta$ for some fixed $\delta>0$ at unbounded physical preparation times. Then their mean energies stay above $\delta$, so the detector edge is at least $\delta$. With the additional [total translation and locality assumptions](prior-art.md) the physical gap is at least $\delta/2$. A spatial plaquette by itself has no such charge identification.

This is where one could try to improve the bound. A trial current only has to repair the actual conditional response of a chosen family of deformations. It need not reconstruct all hidden variables of the vacuum. No such uniform construction has yet been obtained here.
