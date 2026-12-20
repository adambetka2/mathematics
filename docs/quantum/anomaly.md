# What the trace anomaly measures at the rigidity threshold

16 December 2026 · [Adam's hypothesis](../ym/rigidity.md) · [Infinitesimal bending](vacuum-jet.md) · [Lattice proof](anomaly-bound.md) · [Lean](../../quantum/lean/gromov/quantum/anomaly.lean) · [Checks](../../quantum/data/anomaly.txt)

**Try to lower the energy of the cheapest physical disturbance by giving it more room.** In a scale-invariant theory, doubling the box halves the energy of a nonzero level with fixed dimensionless quantum numbers. The integrated trace measures exactly how much of that decrease the field resists. The relevant quantity is the change in the trace between the excitation and the vacuum.

The calculations below give two results with different scopes.

* For a continuum theory with the dilation Ward identity, the trace gives the scale derivative of the angular rigidity threshold. A quantitative condition on this response would imply a volume-independent gap.
* In continuous time with a spatial lattice, we derive a lower bound from the electric term, Gauss law and the interacting vacuum of pure $SU(2)$ Yang–Mills. We also obtain a sign that restricts the hypothesis. Turning on a weak plaquette potential **lowers** the cheapest collective energy in electric units, even though it raises the cost of changing one loop in isolation. The estimate holds at strong bare coupling. Removing the spatial cutoff is open.

## 1. Where the anomaly enters

Consider a periodic spatial cube of physical side $L$ in a fixed renormalized theory. Let $m_n(L)=E_n(L)-E_0(L)>0$ be a differentiable energy branch, with states normalized to one. Define the diagonal, vacuum-subtracted trace

$$
\mathcal A_n(L)=\int_{[0,L]^3}d^3x\,
\big(\langle n|\Theta(x)|n\rangle-\langle 0|\Theta(x)|0\rangle\big),
\qquad \Theta=T^\mu{}_\mu .
$$

Measuring the diagonal difference lets us follow even a state with $\langle0|\Theta|n\rangle=0$. The latter transition amplitude has scalar selection rules. The constant part of the vacuum energy cancels here.

In four-dimensional pure Yang–Mills the classical action has a dimensionless coupling. Quantum renormalization introduces a reference scale, and the non-Abelian gauge dynamics make the coupling run. In canonical normalization $F=dA+g A\wedge A$ the trace at physical separated insertions is

$$
\Theta=\frac{\beta_{\rm RG}(g)}{2g}[F^a_{\rho\sigma} F^{a\rho\sigma}]_R ,
\qquad \beta_{\rm RG}=\mu\,dg/d\mu .
$$

We work up to an identity term and operators vanishing in physical matrix elements. See [Meyer, eq. (2.1)](https://arxiv.org/pdf/0808.3151#page=3). To see the coefficient, rescale the connection to $\mathcal B=gA$. Differentiating the Euclidean action density $\mathcal F(\mathcal B)^2/(4g^2)$ at fixed $\mathcal B$ gives $-F^2/(2g)$. A dilation acts on $g(1/L)$ by $-\beta_{\rm RG}$. The renormalized insertion is needed to make this argument an operator statement. Even the sign of a **difference** of expectation values requires information about the states.

For an isotropic change of all three lengths the finite-volume Ward identity is

$$
\boxed{\mathcal A_n=m_n+\partial_{\log L}m_n=\frac{d}{dL}(L m_n).} \tag{1}
$$

This is [Meyer, eq. (2.6) and its normalization caveat](https://arxiv.org/pdf/0905.1663#page=4), applied to the difference of the two states. Equivalently, writing $m_n=L^{-1}f_n(g(1/L))$ with other dimensionless data fixed gives $\mathcal A_n=-\beta_{\rm RG} f_n'/L$. The beta function tells us how fast the coupling runs. We still need the level's response $f_n'$.

## 2. The angular threshold has a scale derivative

Follow the actual lowest excitation $m(L)$ in the chosen physical vacuum sector. In using (1) assume positive, locally absolutely continuous finite-box gaps with the appropriate branch identity almost everywhere. At crossings follow the lower envelope, including all physical symmetry channels. In a degenerate subspace use branches diagonalizing the first variation. No transition between distinct vacua is required.

At fixed physical Euclidean time $\tau>0$ the loss of a unit vector orthogonal to the vacuum is $q(x)=\langle x,(1-e^{-\tau(H-E_0)})x\rangle$. The [earlier rotation calculation](vacuum-jet.md#3-a-sharp-test-by-infinitesimal-rotations) gives the least angular speed $c_*$ for a unit fractional change of this loss at fixed length. For unbounded excitation spectrum the upper loss endpoint is one. Hence

$$
c_*^2=e^{2\tau m}-e^{\tau m},\qquad
\boxed{\frac{d\,c_*^2}{d\log L}=
\tau(2e^{2\tau m}-e^{\tau m})\,(\mathcal A-m).} \tag{2}
$$

The prefactor is positive. Equality of the integrated trace and the excitation energy is precisely the point of zero **scale derivative** of the rigidity. A plateau at a single scale cannot establish a lasting gap.

Equation (1) integrates to

$$
m(L)=\frac{L_0}{L}m(L_0)+\frac1L\int_{L_0}^L \mathcal A(\ell)\,d\ell . \tag{3}
$$

In particular, a lower bound $\mathcal A(\ell)\ge m_*>0$ for every $\ell\ge L_0$ would give $m(L)\ge\min(m(L_0),m_*)$. A weaker sufficient estimate works even with repeated intervals of softening. Put $u=\log(L/L_0)$ and $\eta=\mathcal A/m$. Then

$$
\frac{d\log m}{du}=\eta-1,\qquad
\int_0^\infty(1-\eta)_+\,du\le B
\quad\Longrightarrow\quad
\boxed{m(L)\ge m(L_0)e^{-B}.} \tag{4}
$$

A bounded supremum of the **signed** accumulated deficit is equivalent to a positive infimum of $m(L)$ on this range. The positive-part estimate is stronger. As an identity this simply changes variables. Its use as a proof depends on estimating the response independently.

[Can the vacuum keep getting softer?](softening.md) derives the positive-part bound on successive periodic boxes at fixed spatial spacing and strong coupling. It separates the cost of changing momentum from the effects of connected interactions that span the box.

Two tests show how delicate the condition is. Both start at the same $m_0>0$ and both have $\eta\to1$.

| Energy $m/m_0$ | Relative shortfall $1-\eta$ | Limiting energy |
|---|---|---|
| $1/(1+u)$ | $1/(1+u)$ | $0$ |
| $\exp[-u/(1+u)]$ | $1/(1+u)^2$ | $m_0/e$ |

Both traces are positive for every $u>0$. Even a trace-to-energy ratio that approaches one leaves the two cases possible. These functions test the logic of the inference. Whether Yang–Mills realizes either behavior requires dynamics.

### Can the commutator create a cost on its own?

There is a useful control experiment. Retain the three spatially homogeneous $SU(2)$ color vectors $X_i=L^{3/2}A_i$ on the unwrapped space $\mathbb R^9$. The commutator is a cross product. The reduced Hamiltonian in the singlet sector is

$$
H_{\rm hom}=-\tfrac12\sum_i\Delta_i+\frac{g^2}{2L^3}
\sum_{i<j}|X_i\times X_j|^2 .
$$

Parallel vectors cost no classical potential energy however far they extend. At fixed $X_i$ the two transverse components of $X_j$ see oscillator frequency $|g||X_i|/L^{3/2}$. Completing squares with a share of the kinetic energy gives

$$
H_{\rm hom}\ge\sum_i\left(-\tfrac14\Delta_i+
\frac{|g|}{\sqrt2 L^{3/2}}|X_i|\right).
$$

The linear term comes from differentiating the transverse displacement. This is a concrete quantum cost of narrowing a classically flat direction. A separate upper bound on the vacuum is needed to bound a difference of levels. The [matrix calculation, sections 2–5](../ym/bending/matrix-valley.md) supplies it and gives

$$
m_{\rm hom}(L)=c_{\rm hom}|g|^{2/3}/L,\qquad c_{\rm hom}>0.2535.
$$

At fixed $g$ the dilation reading $d(Lm_{\rm hom})/dL$ vanishes exactly. The self-interaction has created a cost, yet the entire cost scales away. As a diagnostic, suppose one only replaces $g$ by the four-dimensional running coupling $g(1/L)>0$ in this formula. Then the fractional response would be

$$
\frac{d(Lm_{\rm hom})/dL}{m_{\rm hom}}
=-\frac{2\beta_{\rm RG}(g)}{3g}=\frac23 b_0 g^2+O(g^4).
$$

This is small in the ultraviolet. The replacement is a test of an ansatz. The truncated quantum mechanics has no derivation of the four-dimensional running, and integrating out spatial modes would also change the Hamiltonian. This example separates making a direction costly from keeping that cost as the disturbance spreads.

## 3. Derive a response from the field itself

Use the [continuous-time Hamiltonian and metric](../ym/bending/vacuum-geometry.md) on an even periodic cubic lattice of side $N\ge6$ at fixed spatial spacing. Each unoriented plaquette occurs once. Use $i\sigma_a/2$ as the orthonormal Lie algebra basis. With $T=-\Delta$ the positive electric operator and $dU$ probability product Haar measure,

$$
H=\kappa(T-b W),\quad W=\sum_p \tfrac12\operatorname{Tr}U_p,\qquad
\psi_b=e^{u_b},\quad d\rho_b=\psi_b^2dU,\quad \int d\rho_b=1 .
$$

Here $\psi_b$ is the unique normalized positive ground state and $e_0=E_0/\kappa$. Use $\rho_b$ also for its density relative to Haar. Conjugate by $\psi_b$ and put $\Gamma(f,h)=\nabla f\cdot\nabla h$. The two equations for the vacuum and the allowed motion are

$$
T u_b=bW+\Gamma(u_b,u_b)+e_0,\qquad
\mathcal L_b=\psi_b^{-1}(T-bW-e_0)\psi_b
=T-2\Gamma(u_b,\cdot)=-\rho_b^{-1}\operatorname{div}(\rho_b\nabla).
$$

Thus $\lambda_n=m_n/\kappa$ is an excitation eigenvalue of $\mathcal L_b$. Its energy form is $\int |\nabla f|^2d\rho_b$. The field changes its own probability measure, and this measure determines the cost of every physical deformation. The space in question is the space of gauge configurations with a weight. We keep the spacetime geometry fixed.

Differentiate the vacuum equation with the electric unit held fixed. A dot means $\partial_b$. Since $\dot e_0=-\langle W\rangle_{\rho_b}$ and $\int \dot u_b\,d\rho_b=0$, solve

$$
\mathcal L_b\dot u_b=W-\langle W\rangle_{\rho_b},\qquad
\mathcal L_b w_b=2\dot u_b,\qquad
\partial_b\rho_b+\operatorname{div}(\rho_b\nabla w_b)=0 . \tag{5}
$$

These equations are solvable on each finite compact lattice by ellipticity and centering. They give no automatic estimate uniform in $N$. The [Fourier construction](anomaly-bound.md#5-bound-the-motion-of-the-vacuum) supplies one directly from $W$ at small $b$, without assuming an interacting gap.

Let $\Phi_b$ be the flow starting at the identity with velocity $\nabla w_b$. It is gauge equivariant and carries Haar measure to $\rho_b$. For a function carried with the flow, $\dot f=-\Gamma(w_b,f)$. Its variance stays fixed and

$$
\frac{d}{db}\int |\nabla f|^2d\rho_b
=-2\int \nabla^2 w_b(\nabla f,\nabla f)\,d\rho_b .
$$

Indeed the material derivative of $|\nabla f|^2$ cancels the two terms containing $\nabla^2 f$. The derivative remaining is the change in the metric measured by this direction. For a varying eigenfunction an extra first variation of the Rayleigh quotient vanishes by stationarity. On a real smooth eigenbranch let

$$
S_n=\frac{\int \nabla^2 w_b(\nabla f_n,\nabla f_n)\,d\rho_b}
{\int|\nabla f_n|^2\,d\rho_b}.
$$

Comparing the resulting derivative with Feynman–Hellmann gives

$$
\boxed{\partial_b\log\lambda_n=-2S_n,\qquad
\langle W\rangle_n-\langle W\rangle_0=2\lambda_n S_n .} \tag{6}
$$

In the second equation the states are those of $H$, including the ground state factor. Positive $S_n$ means the transported geometry stretches the part of configuration space sampled by the gradient, reducing its energy in electric units. This is a signed response.

There is also a sufficient bound using only the flow. Apply the electric Poincaré inequality to $f\circ\Phi_b$ and use the chain rule. With $K_b=\sup_U\|D\Phi_b(U)\|_{\rm op}$ we get

$$
\operatorname{Var}_{\rho_b} f\le\frac{K_b^2}{3}\int|\nabla f|^2\,d\rho_b,\qquad
m_N(b)\ge 3\kappa/K_b^2. \tag{7}
$$

A vacuum estimate on $K_b$ bypasses a search over all possible excited states. It can be much stronger than necessary, since it samples even the least probable configurations.

## 4. What the interaction actually does

The [companion derivation](anomaly-bound.md) solves the logarithmic vacuum equation by a convergent expansion. It uses gauge invariance on both ends of each edge to bound products of derivatives. The result holds for the full physical spectrum at every even $N\ge6$.

$$
\boxed{m_N(b)\ge 3\kappa\sqrt{1-16b/3}\quad (0\le b<3/16),\qquad
m_N(b)\ge 2.322\,\kappa\quad (0\le b\le1/10).} \tag{8}
$$

For example, at $\kappa\tau=1$ the second estimate implies $c_*\ge 9.6831$ in the earlier convention. The calculation also bounds a local plaquette correlation away from zero at fixed time, independently of the size of the box.

The first electric band consists of elementary face excitations. A simultaneous center sign changes the sign of every plaquette, so the first-order shift within that band vanishes. A single loop on its own has energy $3+7b^2/60+O(b^4)$ in electric units. The [neighboring loops](../ym/bending/plaquette-motion.md) lower the collective quadratic coefficient by $2/7$. Eliminating the higher electric bands gives the explicit estimate

$$
\lambda_{\min}=\frac{m_N(b)}{\kappa}=3-\frac{71}{420}b^2+R_N(b),\qquad
|R_N(b)|\le7220b^4\quad (0\le b\le1/210). \tag{9}
$$

In this interval the collective shift is strictly negative for $b>0$. Equation (6) therefore gives an **integrated** sign without differentiating a uniform error estimate,

$$
\int_0^b S_{\min}(v)\,dv=\frac12\log\frac{3}{\lambda_{\min}(b)}
=\frac{71}{2520}b^2+O(b^4)>0 .
$$

At each fixed finite $N$, analytic perturbation close to zero gives $S_{\min}(b)=71b/1260+O_N(b^3)$. For the isolated loop the strain is $-7b/180+O(b^3)$. The sign reversal matters. Local stiffening alone would have given the wrong prediction for the lightest state.

The number three comes from compact electric dynamics and the Gauss constraint. Small $b$ means strong bare coupling. This example gives a lower bound **in the presence of the self-interaction** and tests its sign. It cannot explain the creation of a continuum mass from a classically scale-free theory on its own.

## 5. Turn the coupling derivative into a scale derivative

For a two-coefficient Hamiltonian take $\kappa=g_0^2/(2a)$ and $b=C/g_0^4$ with $C>0$ fixed by convention. For example, the [Kogut–Susskind form in eq. (1)](https://arxiv.org/pdf/hep-lat/9312060#page=5) gives $C=8$ when each unoriented face is counted once, since $2N_c-\operatorname{Tr}(U_p+U_p^\dagger)=4(1-P_p)$ for $N_c=2$. The spatial spacing is $a$, and the physical side is $L=Na$. Suppose an independent scale setting prescribes $g_0(a)$ and write $\xi=d\log g_0/d\log a$. At **fixed $N$**, equations (5) and (6) give

$$
\begin{aligned}
\frac{(1+d/d\log a)m_{n,N}}{m_{n,N}}
 &=1+\frac{d\log\kappa}{d\log a}-2S_n\frac{db}{d\log a}\\
 &=\boxed{\xi(2+8 b S_n)}.
\end{aligned} \tag{10}
$$

Indeed $d\log\kappa/d\log a=2\xi-1$ and $db/d\log a=-4\xi b$. This is a finite-resolution dilation response. The term $8\xi b S_n$ is determined by the deformation of the vacuum geometry. In particular at fixed $N$ near zero the bracket for the collective mode is $2+(142/315)b^2+O_N(b^4)$. A decrease in the dimensionless gap with increasing $b$ contributes **positively** to the bracket. A claim about the full response also needs $\xi$.

There are two changes in (10). Varying $a$ at fixed $N$ changes both physical box size and resolution. If a matched excitation can be expressed as $m^{\rm reg}(L,a)$, this derivative is $(\partial_{\log L}+\partial_{\log a}|_L)m^{\rm reg}$. Recovering (1) requires a normalized physical clock, renormalized stress, controlled cutoff derivatives and the continuum limit. More general Hamiltonians add derivatives of their other coefficients. See [Meyer's lattice sum rules](https://arxiv.org/pdf/hep-lat/0609007#page=5). Using this same gap to set the scale would make the comparison circular.

### A sufficient estimate to try next

Choose $b_*=1/10$ with an independently fixed $\kappa_*=\kappa(b_*)$. For the family at each $N$ along a prescribed refinement trajectory we have

$$
\log\frac{m_N(b_*)}{m_N(b)}
=\int_{b_*}^b\left(2S_{\min,N}(v)-\frac{d\log\kappa(v)}{dv}\right)dv .
$$

Thus a **vacuum-only sufficient condition** for a lower bound through refinement is

$$
\sup_{\substack{N\ge6\ {\rm even}\\ b\ge b_*}}\int_{b_*}^b
\left(2\sup_U\lambda_{\max}(\nabla^2 w_{v,N}(U))
-\frac{d\log\kappa(v)}{dv}\right)dv\le B_* . \tag{11}
$$

The supremum is over the allowed even lattices and the couplings on the trajectory. The right side would give $m_N(b)\ge2.322\,\kappa_* e^{-B_*}$, including along sequences with $N$ growing. The proof uses (6) and an upper bound on the directional Hessian. Equivalently one can estimate the accumulated stretching of the map from $b_*$ directly, which allows directions to rotate. Restricting to physical gradients in a weighted energy integral can further weaken the required pointwise estimate.

In the two-coefficient convention, the threshold for $S$ in this comparison is

$$
\tfrac12\frac{d\log\kappa}{db}
=\frac{1/\xi-2}{8b}
=\frac{1}{8b_0\sqrt{Cb}}
-\left(\frac14+\frac{b_1}{8b_0^2}\right)\frac1b+O(b^{-3/2}).
$$

The expansion assumes standard weak-coupling matching $\xi=b_0g_0^2+b_1g_0^4+O(g_0^6)$, using [the universal perturbative coefficients](https://arxiv.org/pdf/hep-lat/9801007#page=2). It is only an asymptotic target. For example, even an uncancelled positive excess of order $1/b$ has a divergent integral. In (4) increasing the physical size at fixed continuum theory is the experiment. Here we are decreasing the spacing at each fixed $N$ and demanding a bound independent of $N$. The two estimates have different independent variables.

**What remains open.** Our explicit vacuum expansion controls $b<3/16$. The asymptotically free trajectory needs $b\to\infty$. No estimate above bridges this range. The trace identity identifies what must be measured and how much softening is compatible with a gap. It supplies no bound on that response by itself. A construction of the continuum theory with nontrivial observables and the required physical properties would still be needed.

## Verification and scope

* [anomaly.lean](../../quantum/lean/gromov/quantum/anomaly.lean) checks twelve implications, including the two-band comparison, numerical interval, remainder and sign arithmetic, transfer to a rotation inequality, cancellation in the Rayleigh derivative, agreement of two derivative formulas, the coupling chain rule, (2) in derivative form and a differentiable comparison underlying (4). The [statement audit](../../quantum/lean/gromov/quantum/anomaly/statement_audit.lean) exposes the input inequalities.
* The Fourier estimates, elliptic and spectral arguments, vacuum transport, dilation identity and continuum interpretation are paper derivations or cited inputs. The Lean results begin with explicit hypotheses on these inputs. The estimates have not had independent peer review.
* [anomaly.py](../../quantum/experiments/anomaly.py) checks the spin contraction through twice-spin 64, the center signs on three tori, the adjacency matrix for 648 faces, the rational constants and the majorant. In an isolated plaquette it diagonalizes the character Hamiltonian with diagonal $n(n+2)$ and adjacent entries $-b/2$. It constructs $w$ from the vacuum response using $2\mathcal L_b^{-2}(W-\langle W\rangle)$, differentiates the character ratios twice, and integrates with the radial vacuum weight. It compares $2\lambda S$ to the diagonal plaquette difference and a finite-difference derivative at six couplings. It repeats with 32 and 48 characters and 480 and 960 quadrature points. [Recorded output](../../quantum/data/anomaly.txt). The numerical single-face check tests (6) separately from the analytic many-face argument.

Reproduce from `math` with

```sh
./verify.sh anomaly
uv run python -B quantum/experiments/anomaly.py
```
