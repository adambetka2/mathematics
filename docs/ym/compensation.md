# How much of an excitation's cost can the vacuum cancel?

19 December 2026 · [Hypothesis](rigidity.md) · [Vacuum balance](vacuum.md) · [Softening in the box size](../quantum/softening.md) · [Lean](../../ym/lean/ym_mass_gap/compensation.lean) · [Checks](../../ym/experiments/compensation.py) · [Log](../../ym/data/compensation.txt)

**Result.** Split the energy of an excitation above the vacuum into its electric and magnetic parts. On a Hamiltonian lattice both parts are exact functions of the gap and of its derivative in the coupling. In four dimensions asymptotic scaling makes the magnetic part negative and almost equal to the electric part. The vacuum rearranges its magnetic field and gives back all but the fraction $4b_0g^2$ of the electric cost. A gap at every coupling says that this fraction never reaches zero.

The magnetic part is also a geometric quantity. When the coupling changes, a vector field on configuration space carries the vacuum measure along. **The gap softens by exactly the strain of that field in the direction of the excitation.** A flow that only bends configuration space leaves the mass unchanged. Compression can only raise it. Only stretching lowers it.

The split in §1 is known as a lattice sum rule. The strain identity in §3 is the first variation of an eigenvalue under a change of metric, used here for the coupling flow of a vacuum. Sections 1 and 4 are in Lean for bounded operators. Section 3 is a paper proof with numerical checks. The bound that would give a mass gap is open, and §6 says what it must use. §8 records one attempt at it. The attempt gives a variational inequality that holds in every volume and falls short by two powers of the box size. §9 shows that the vacuum term of the balance is the same strain identity for the heat flow, and compares how finely the two forms must cancel.

## 1. Two exact identities

Take a finite spatial lattice, gauge group $SU(N)$, continuous time, and the gauge-invariant states. In units of the spacing,
$$
 aH=\frac{g^2}{2}\,\mathcal E+\frac1{g^2}\,\mathcal B,\qquad
 \mathcal E=\sum_\ell E_\ell^2\ge0,\qquad
 \mathcal B=\sum_p\bigl(2N-2\operatorname{Re}\operatorname{tr}U_p\bigr)\ge0 .
$$
Put $W(\lambda)=\mathcal E+\lambda\mathcal B$ with $\lambda=2/g^4$, so that $aH=\tfrac{g^2}{2}W(\lambda)$. For a normalized eigenvector with level $\varepsilon_i(\lambda)$,
$$
 \varepsilon_i=\langle\mathcal E\rangle_i+\lambda\langle\mathcal B\rangle_i,\qquad
 \varepsilon_i'=\langle\mathcal B\rangle_i .
$$
The second equation is the Hellmann–Feynman theorem. Let $f=\varepsilon_1-\varepsilon_0$ be the gap of $W$ and $\mu=\tfrac{g^2}{2}f$ the mass in units of the cutoff. Write
$$
 K=\frac{g^2}{2}\bigl(\langle\mathcal E\rangle_1-\langle\mathcal E\rangle_0\bigr),\qquad
 U=\frac1{g^2}\bigl(\langle\mathcal B\rangle_1-\langle\mathcal B\rangle_0\bigr)
$$
for the electric and magnetic parts of the excitation, each measured against the vacuum. Then
$$
 \boxed{\quad \mu=K+U,\qquad g^2\frac{d\mu}{dg^2}=K-U .\quad} \tag{1}
$$
Both hold at every coupling and in every finite volume. No continuum limit is used.

Put $r=d\log\mu/d\log g^2$. From (1),
$$
 \frac{U}{K}=\frac{1-r}{1+r},\qquad
 \frac{\mu}{K}=\frac{2}{1+r}. \tag{2}
$$
We call $\mu/K$ the **surviving fraction**. It is the part of the electric cost that the magnetic rearrangement of the vacuum does not give back. Holding the physical mass $\mu/a$ fixed defines a running of the bare coupling, and (2) reads
$$
 \frac{a}{g}\frac{dg}{da}=\frac{1}{2r}=\frac{K+U}{2(K-U)} .
$$
The beta function defined by the gap is the ratio of the total energy to the difference of its two parts.

## 2. What scaling says about the fraction

| Regime | Law for $\mu$ | $r$ | $U/K$ | Surviving fraction |
|---|---|---|---|---|
| Strong coupling, any dimension | $\propto g^2$ | $1$ | $0$ | $1$ |
| One plaquette at weak coupling | constant | $0$ | $1$ | $2$ |
| $2+1$ dimensions, scaling | $c\,g^2$ | $1$ | $0$ | $1$ |
| $3+1$ dimensions, asymptotic scaling | $\propto e^{-1/(2b_0g^2)}$ | $1/(2b_0g^2)$ | $-\dfrac{1-2b_0g^2}{1+2b_0g^2}$ | $\dfrac{4b_0g^2}{1+2b_0g^2}$ |

Here $b_0=11N/(48\pi^2)$, so the leading fraction is $11Ng^2/(12\pi^2)$. The power of $g$ in front of the exponential changes it at relative order $g^2$. In $2+1$ dimensions $g^2$ denotes the dimensionless $g_3^2a$ and the mass is proportional to $g_3^2$.

Read the last row from the vacuum's side. In four dimensions an excitation raises the electric energy by $K\approx\mu/(4b_0g^2)$, far more than its own energy. It lowers the magnetic energy by almost as much. Classical Yang–Mills is scale invariant and has no stable lump. The row says how close the quantum vacuum comes to the same cancellation, and that asymptotic freedom is exactly the amount by which it fails. In three dimensions the coupling has a dimension and the cancellation does not even begin.

**The statement to prove.** A mass gap at every coupling, uniform in the volume, holds if and only if the surviving fraction stays positive locally uniformly in the coupling. §4 makes this quantitative in both directions.

## 3. The magnetic part is a strain

Let $M$ be a compact Riemannian manifold with metric $\mathsf g$, here a product of copies of the group. Let $\nu_\lambda=\rho_\lambda\,d\mathrm{vol}$ be smooth positive probability densities, and let
$$
 f(\lambda)=\inf\Bigl\{\int|\nabla h|^2d\nu_\lambda:\ \int h^2d\nu_\lambda=1,\ \int h\,d\nu_\lambda=0\Bigr\}
$$
be the gap of the Dirichlet form. Call a smooth vector field $v_\lambda$ a **flow field** of the family when it carries the measures along,
$$
 \partial_\lambda\rho_\lambda+\operatorname{div}(\rho_\lambda v_\lambda)=0 .
$$

**Theorem.** Let $h$ be a normalized minimizer at $\lambda$ and let $f$ be differentiable there. For every flow field,
$$
 \boxed{\quad f'(\lambda)=-\int(\mathcal L_{v}\mathsf g)(\nabla h,\nabla h)\,d\nu_\lambda
 =-2\int\langle\nabla_{\nabla h}v,\nabla h\rangle\,d\nu_\lambda .\quad} \tag{3}
$$
Without differentiability the right side bounds the right derivative from above and the left derivative from below. The gap is locally Lipschitz, so (3) holds for almost every $\lambda$.

*Proof.* Carry $\nu_{\lambda+\epsilon}$ back by the flow of $v$. The measure is then fixed and the metric has moved by $\epsilon\,\mathcal L_v\mathsf g$. The gap is a minimum of Rayleigh quotients, so its derivative is the derivative of the quotient at the fixed minimizer, and the inverse metric moves by $-\mathcal L_v\mathsf g$. Directly, differentiate the quotient at fixed $h$ and integrate by parts,
$$
 \int(|\nabla h|^2-fh^2)\,\partial_\lambda\rho
 =\int\bigl[2\operatorname{Hess}h(\nabla h,v)-2fh\,\langle v,\nabla h\rangle\bigr]d\nu .
$$
Test the eigenvalue equation with $\langle v,\nabla h\rangle$. This gives $f\int h\langle v,\nabla h\rangle d\nu=\int[\operatorname{Hess}h(\nabla h,v)+\langle\nabla_{\nabla h}v,\nabla h\rangle]d\nu$. The Hessian terms cancel. ∎

Three consequences.

1. **Only stretching matters.** If $\tfrac12\mathcal L_v\mathsf g\le c(\lambda)\,\mathsf g$, or only its average against $|\nabla h|^2d\nu$, then $f'\ge-2cf$ and
$$
 f(\lambda_2)\ge f(\lambda_1)\exp\Bigl(-2\int_{\lambda_1}^{\lambda_2}c\Bigr). \tag{4}
$$
No lower bound on the strain is needed. A Killing field gives $f'=0$.
2. **The choice of flow field is free.** Two flow fields differ by a field $w$ with $\operatorname{div}(\rho w)=0$, and (3) gives $\int(\mathcal L_w\mathsf g)(\nabla h,\nabla h)d\nu=0$ for every lowest mode. There is one scalar equation for a vector field. This is the underdetermined situation in which Gromov's question about prescribing a metric change makes sense.
3. **Symmetry.** If a compact group acts by isometries preserving $\nu_\lambda$ and $v$ is equivariant, the same proof gives (3) for the gap on invariant functions. For gauge-invariant $h$ the gradient is horizontal, so only the horizontal strain enters.

**The vacuum.** Let $\Omega_\lambda>0$ be the ground state of $W(\lambda)=-\Delta+\lambda\mathcal B$ on $M$ and $\nu_\lambda=\Omega_\lambda^2$. The ground-state transformation $\psi=h\Omega$ turns the gap of $W$ into the gap of the Dirichlet form. With §1,
$$
 \langle\mathcal B\rangle_0-\langle\mathcal B\rangle_1=-f'(\lambda)
 =\int(\mathcal L_v\mathsf g)(\nabla h,\nabla h)\,d\nu_\lambda . \tag{5}
$$
The magnetic energy that an excitation gives back equals the strain of the vacuum's flow along the excitation. One deformation $v$ is measured twice. Its divergence is how far the vacuum moves. Its strain is what the mass loses. The flow field solves
$$
 \operatorname{div}_\nu v=2L^{-1}\bigl(\mathcal B-\langle\mathcal B\rangle_0\bigr),\qquad
 L=-\Delta-2\nabla\log\Omega\cdot\nabla,\qquad \operatorname{div}_\nu v=\rho^{-1}\operatorname{div}(\rho v).
$$

**The Euclidean measure.** For $\nu_\beta\propto e^{\beta P}$ with $P$ the sum of the plaquette traces, the flow field solves $\operatorname{div}_\nu v=\langle P\rangle_\beta-P$ and (3) is the derivative of the gap of the Langevin dynamics. The gradient solution $v=\nabla u$ with $Lu=P-\langle P\rangle$ is the generator of [Lüscher's trivializing flow](https://arxiv.org/abs/0907.5491). That paper constructs it as a local expansion for sampling. It does not discuss functional inequalities.

## 4. What a bound would give

Write $s=g^2$ and let $\mu$ be differentiable on $[s_1,s_0]$ with (1).

* **Any fixed fraction gives a power law.** If $-U\le(1-\delta)K$ on the interval for a fixed $\delta\in(0,1]$, then $s\mu'\le\tfrac{2-\delta}{\delta}\mu$ and
$$
 \mu(s_1)\ge\mu(s_0)\Bigl(\frac{s_1}{s_0}\Bigr)^{(2-\delta)/\delta}.
$$
* **The scaling fraction gives the scaling law.** If $-U\le(1-\delta(s))K$ with $\delta(s)=4b_0s/(1+2b_0s)$, then
$$
 \mu(s_1)\ge\mu(s_0)\exp\Bigl[-\frac1{2b_0}\Bigl(\frac1{s_1}-\frac1{s_0}\Bigr)\Bigr],
$$
with equality for $\mu=A\,e^{-1/(2b_0s)}$.
* **A gap that closes forces complete cancellation.** If $\mu>0$ on $(s_c,s_0]$ and $\mu\to0$ at some $s_c>0$, then for every $\delta>0$ there are couplings in $(s_c,s_0]$ with $-U>(1-\delta)K$.

[rate_of_fraction, power_bound, scaling_bound and closing](../../ym/lean/ym_mass_gap/compensation/flow.lean) prove these in Lean. [hellmann_feynman, split and mass_deriv](../../ym/lean/ym_mass_gap/compensation/split.lean) prove (1) for bounded symmetric operators on a real Hilbert space and a differentiable branch of unit eigenvectors. The lattice electric operator is unbounded, so the Lean statement covers finite truncations and models. The general form of the Hellmann–Feynman theorem there, for any differentiable family of symmetric operators, is also the algebraic content of (3) when the metric moves and the measure is fixed.

**A linear bound is needed.** The magnetic part must be bounded by a multiple of the gap itself, $-f'\le Cf$, possibly with a factor $\log(1/f)$. A bound $-f'\le Cf^{1-\kappa}$ with $\kappa>0$ allows the gap to close at a finite coupling. Perturbation theory around a gapped Hamiltonian gives bounds of the second kind, with constants that grow like a power of the correlation length. The linear form is what a marginal perturbation would give, and the action density is marginal exactly in four dimensions.

## 5. Controls

All numbers are in the [log](../../ym/data/compensation.txt).

**One plaquette.** In the character basis $\mathcal E\chi_j=4j(j+1)\chi_j$ and $\mathcal B=4-2\chi_{1/2}$. Both identities in (1) hold to $7\cdot10^{-9}$ at six couplings. The magnetic part is positive at all of them, and $U/K$ tends to $1$ at weak coupling. One plaquette gives nothing back.

**Strain identity.** On the circle, for a Gibbs family and for a ground-state family, the two sides of (3) agree to relative error $1.5\cdot10^{-5}$, which is the accuracy of the difference quotient. Two flow fields that differ by a divergence-free field give the same value. On a two-dimensional torus the gradient flow field and the same field plus a rotation agree with the difference quotient to $1.2\cdot10^{-8}$. For the ground-state family (5) holds to seven digits.

**Complete cancellation at a critical point.** For the Ising chain $W=\sum_i(1-X_i)+\lambda\sum_i(1-Z_iZ_{i+1})$ the gap is $2(1-\lambda)$. Hence $K=2$, $U=-2\lambda$ and the surviving fraction is $1-\lambda$. Flipping a spin costs two. The vacuum gives back $2\lambda$, and at $\lambda=1$ everything. On a ring of 14 sites the measured values are $K=2.0000$, $U=-0.6000$ at $\lambda=0.3$ and $K=1.9808$, $U=-1.3793$ at $\lambda=0.7$. The identities are the same as in gauge theory. A proof must therefore use something that the Ising chain lacks.

**Asymptotic freedom without a critical point.** For the chain of $O(N)$ rotors $H=\tfrac{g^2}{2}\sum L_i^2-\tfrac1{g^2}\sum n_i\cdot n_{i+1}$ at $N=\infty$ with $t=g^2N$, the gap solves
$$
 \int_{-\pi}^{\pi}\frac{dk}{2\pi}\frac{1}{\sqrt{m^2+4\sin^2(k/2)}}=\frac2t .
$$
Then $m\approx 8e^{-2\pi/t}$ and the surviving fraction is $2/(1+d\log m/d\log t)\to t/\pi$. At $t=0.35$ it is $0.1055$ against $t/\pi=0.1114$. It is positive for every $t>0$ and vanishes only in the continuum limit.

**The estimate holds at $N=\infty$.** There the vacuum is Gaussian, and mode $k$ of the field has variance $t/(2N\omega_k)$ with $\omega_k^2=m^2+4\sin^2(k/2)$. The linear field that rescales each mode is a flow field. Toward weak coupling, per unit decrease of $\log t$, it stretches mode $k$ at the rate
$$
 \sigma_k=\frac12\Bigl[\frac{m^2}{\omega_k^2}\,r-1\Bigr],\qquad r=\frac{d\log m}{d\log t}.
$$
The largest rate is $(r-1)/2$ at $k=0$, given by the same formula in every volume, and (3) gives $d\log(m/t)/d\log t=r-1$ exactly. Modes with $|k|\gg m$ are compressed at the rate $\tfrac12$. Asymptotic freedom shows up as stretching confined to wavelengths longer than the correlation length. This model has no self-interaction left, so it shows the shape of the estimate and proves nothing about the gauge theory.

**The free field.** For a Gaussian measure $\nu_\beta\propto e^{-\beta\langle x,Ax\rangle/2}$ the field $v=-x/(2\beta)$ is a flow field. It is a pure contraction, and (3) gives $f'=f/\beta$. Nothing is lost.

**Dilation, formally.** In the continuum let $v_\mu=x^\nu F_{\nu\mu}$ be the covariant dilation. For a horizontal variation $a$, with $D_\mu a_\mu=0$,
$$
 \langle a,\delta_a v\rangle=\int\bigl(a_\mu,x^\nu D_\nu a_\mu\bigr)-\int\bigl(a_\mu,x^\nu D_\mu a_\nu\bigr)
 =\Bigl(1-\frac D2\Bigr)\|a\|^2 ,
$$
since $D_\nu$ is antisymmetric for every connection and the second integral equals $-\|a\|^2$ after one integration by parts. In four dimensions the horizontal strain of the dilation is $-1$ at every connection. This calculation has no measure and no cutoff. It says that a change of scale is a homothety of the horizontal field space, which is why the scaling law saturates (4).

## 6. What is open

**The estimate.** For a non-abelian group in four dimensions, find a flow field of the coupling family whose stretching along the lowest excitations is bounded uniformly in the volume,
$$
 \int(\mathcal L_v\mathsf g)(\nabla h,\nabla h)\,d\nu_\lambda\le 2c(\lambda)\int|\nabla h|^2d\nu_\lambda ,
$$
for the vacuum measure or for the Wilson measure. Equivalently, bound the surviving fraction below. With $c$ locally bounded this gives a gap at every coupling. With the scaling value it gives the scaling law. I have no proof and no partial bound at weak coupling.

**What any proof must use.** Identities (1), (3) and the theorems of §4 hold for the Ising chain and for the four-dimensional abelian theory. Both have a coupling at which the gap closes. By (4) the stretching of every flow field along the soft mode, integrated up to that coupling, grows without bound with the volume. The bound can only come from the two facts that separate the non-abelian four-dimensional theory, and §5 shows where each acts. The group is compact and non-abelian, which makes the horizontal strain of a change of scale independent of the connection. The dimension is four, which makes the action density marginal and the required bound linear.

**What the transport literature supplies and what it lacks.** A map with Lipschitz constant $\ell$ transfers a Poincaré inequality with a factor $\ell^2$. Recent work builds such maps along the heat flow and along the Polchinski flow of scalar fields, using convexity or a bound on the Hessian of the renormalized potential. The Wilson action has neither at weak coupling. By a simple count, not proved here, its Hessian has indefinite terms of order $\sqrt\beta$ at typical configurations, so the pointwise curvature criterion of Bakry and Émery is not available there. The identity (3) asks for less. It needs the strain only along the lowest modes, in the average, and from above.

**A test that can be run now.** The right side of (5) is an expectation in the Wilson ensemble once a flow field is chosen. For the gradient field at leading order, which is the Wilson flow, it is a correlation of smeared plaquettes with a glueball operator. Measuring it at several couplings would show whether the leading field already has bounded stretching in the scaling window or whether the higher terms of the expansion carry the dilation. I have not done this.

## 7. Prior work

The split (1) is the Hamiltonian form of the lattice sum rules of [Michael](https://arxiv.org/abs/hep-lat/9504016) and [Rothe](https://arxiv.org/abs/hep-lat/9508005). [Meyer](https://arxiv.org/abs/hep-lat/0609007) derives them from the transfer matrix and writes the derivative of a mass in the coupling through electric and magnetic plaquettes. Those papers use the rules to measure field distributions. I did not find them used as a criterion for the gap. I checked these three references through search summaries and did not read them in full.

Identity (3) is the classical first variation of a Laplace eigenvalue under a change of metric, applied after the flow has fixed the measure. I did not find it stated for the coupling flow of a lattice gauge theory. [Lüscher](https://arxiv.org/abs/0907.5491) constructs the gradient flow field. Lipschitz transport and Poincaré constants along flows are treated by [Serres](https://arxiv.org/abs/2208.08186), in the [heat-flow](https://arxiv.org/abs/2404.15205) and [Bakry–Émery](https://arxiv.org/abs/2310.02478) constructions, and for one-sided Lipschitz velocity fields in [flow matching](https://arxiv.org/abs/2604.06065). The passage from a Poincaré inequality for the Wilson measure to exponential decay is in the work of [Shen, Zhu and Zhu](https://arxiv.org/abs/2401.13299) at strong coupling.

Two unrefereed manuscripts of 2026 use volume-uniform Poincaré inequalities for the Wilson measure. Their record pages were read, their proofs were not. [One](https://zenodo.org/records/24410760) states that no four-dimensional mass gap is proved. [The other](https://zenodo.org/records/18837540) claims one through a lower bound on a Hessian. Neither page mentions a flow in the coupling. The search was limited, and none of this establishes priority.

## 8. One attempt at a bound

This section is on paper, with numerical checks of (6) and (7). It produces one inequality, which holds in every volume and is too weak.

**The slope as a defect of force balance.** For the Wilson measure $\nu_\beta\propto e^{\beta P}$ let $h$ be the lowest mode of the Dirichlet form and $f$ its gap. Since $|\nabla h|^2-fh^2=-\tfrac12L(h^2)$,
$$
 f'(\beta)=-\int h\,\langle\nabla h,\nabla P\rangle\,d\nu
 =\frac12\int h^2\bigl(\Delta P+\beta|\nabla P|^2\bigr)\,d\nu . \tag{6}
$$
The same integral without $h^2$ vanishes. For $SU(2)$ with unit quaternions $\Delta P=-3\sum_e s_e$ and $|\nabla P|^2=\sum_e|F_e|^2$, where $s_e$ is the sum of the six plaquette traces at link $e$ and $F_e$ the transverse staple force. The vacuum identity is the link identity $\beta\langle|F_e|^2\rangle=3\langle s_e\rangle$ of the [entropy note](entropy.md#4-thermal-route-and-the-size-of-the-bulk-cancellation). So
$$
 f'=\frac12\sum_e\Bigl[\beta\bigl(\langle|F_e|^2\rangle_h-\langle|F_e|^2\rangle\bigr)-3\bigl(\langle s_e\rangle_h-\langle s_e\rangle\bigr)\Bigr],
$$
with $\langle\cdot\rangle_h$ the mean in $h^2\nu$. The slope is half the amount by which the excited measure violates the force balance of the vacuum.

**Why the local bounds do not feed it.** That note bounds $\beta(1-m_L)$ and the moments of $\beta B_p$ to order one, for one plaquette, in the vacuum and in every state of the low band. In (6) each link of a zero-momentum mode contributes a difference of order $f/V$, and the sum has to be bounded by a multiple of $f$. A bound of order one per link loses the factor $V/f$. As that note says, a difference of lower bounds gives no lower bound for a difference.

**A variational inequality.** Return to $W(\lambda)=\mathcal E+\lambda\mathcal B$ in a finite volume. The vacuum energy is concave in $\lambda$, and the excited state at $\lambda$ is a trial state for the vacuum at $\lambda+d$. For $d>0$,
$$
 E_0(\lambda)+d\,\langle\mathcal B\rangle_0(\lambda+d)\ \le\ E_0(\lambda+d)\ \le\ E_0(\lambda)+f(\lambda)+d\,\langle\mathcal B\rangle_1(\lambda).
$$
Hence
$$
 \boxed{\quad \langle\mathcal B\rangle_0(\lambda)-\langle\mathcal B\rangle_1(\lambda)\ \le\ \frac{f(\lambda)}{d}
 +\Bigl[\langle\mathcal B\rangle_0(\lambda)-\langle\mathcal B\rangle_0(\lambda+d)\Bigr]\qquad(d>0).\quad} \tag{7}
$$
The excitation gives back at most what the vacuum itself sheds over the next $d$ of coupling, plus $f/d$. The mirror argument at $\lambda-d$ bounds the left side from below. If $\chi=-E_0''\le\chi_{\max}$ within $\sqrt{f/\chi_{\max}}$ of $\lambda$, optimizing $d$ gives
$$
 |f'(\lambda)|\le2\sqrt{f\,\chi_{\max}},\qquad
 \frac{\mu}{K}=\frac{f}{f-\lambda f'}\ \ge\ \frac{1}{1+2\lambda\sqrt{\chi_{\max}/f}} . \tag{8}
$$
There is no hypothesis on the model. For the crossing of two levels (7) becomes an equality as $\lambda+d$ approaches the crossing. On an Ising ring of 12 sites at $\lambda=0.3$ the give-back is $2.000$, the best value of the right side of (7) is $6.24$ and the trivial bound $\|\mathcal B\|$ is $24$.

**How far it reaches.** The susceptibility $\chi$ is extensive. Take a box of side $L$ in three space dimensions at the threshold $f\approx c/L$ and write $\chi\approx\bar\chi L^3$.

| Bound on $-f'$ | Size at the threshold | Change of coupling the box survives |
|---|---|---|
| Trivial, $\|\mathcal B\|$ | $\propto L^3$ | $\propto L^{-4}$ |
| (8) | $2L\sqrt{c\bar\chi}$ | $\propto L^{-2}$ |
| Scaling law, $-f'=Cf$ | $\propto L^{-1}$ | independent of $L$ |

The inequality gains two powers of $L$ on the trivial bound and is two powers short. Along boxes of side $3^k$ the surviving changes $9^{-k}$ are summable, so a ladder of boxes built on (8) ends at a finite coupling. A local version of (7) would need excitations localized in a region, which requires an isolated one-particle band. I did not pursue it.

**The same split in the notation of the balance.** In the setting of [What the vacuum contributes](response/vacuum.md), with $H=-\kappa\Delta+V-E_0$, $\ell=\log\psi$, $d\rho=\psi^2dx$ and a centered normalized reading $f$,
$$
 M_1=K+U,\qquad
 K=\kappa\int f(-\Delta f)\,d\rho+\kappa\operatorname{Cov}_\rho\bigl(f^2,|\nabla\ell|^2\bigr),\qquad
 U=\operatorname{Cov}_\rho(f^2,V)=\kappa\operatorname{Cov}_\rho\bigl(f^2,\Delta\ell+|\nabla\ell|^2\bigr). \tag{9}
$$
For the lowest mode the bound on the fraction reads $K\le M_1/\delta$. It is an upper bound on the bare kinetic energy of the reading plus its correlation with the kinetic density of the vacuum.

**How finely each split must cancel.** Let $\xi=1/\mu$ be the correlation length in lattice units, and assume scaling.

| Split | Positive part | Over the answer |
|---|---|---|
| Balance for the lowest mode, $m^2=\mathcal B+\kappa m/2+\mathcal V$ | $\mathcal B+\kappa m/2$ | at least $\kappa/(2m)\propto g^2\xi$ |
| Four-slice identity of the [entropy note](entropy.md#5-a-signed-test-on-four-consecutive-slices) | color loss $4/(6t+4)$ | about $2\xi/(3t)\propto g^2\xi$ |
| This note, $\mu=K+U$ | $K$ | $(1+r)/2\approx\tfrac12\log\xi$ |

In the first two the signed term has to be known to one part in $g^2\xi$. Here it has to be known to one part in $\tfrac12\log\xi$. This is the one respect in which the coupling form is better conditioned. It does not make the bound easier to prove.

**A limit on the strategy.** Carrying a gap from strong coupling needs a path with no transition. For the Wilson action numerical studies report a crossover for $N\le4$ and a [first-order bulk transition for $N\ge5$](https://arxiv.org/abs/hep-th/0511081). At such a coupling the lattice vacuum is degenerate and the lattice gap closes, although the continuum theory is not affected. The path from strong coupling can therefore serve at most for $N\le4$ with this action, or with an [action built to avoid the transition](https://arxiv.org/abs/2306.14319). Otherwise the flow must start from an anchor at weak coupling, which is the estimate at one physical scale that every route needs.

## 9. The balance is the same identity for another flow

On paper, with a numerical check of (10)–(12) on a flat torus. Notation as in [What the vacuum contributes](response/vacuum.md): $H=-\kappa\Delta+V-E_0$, $\ell=\log\psi$, $d\rho=\psi^2dx$, and $M_2=\mathcal B+\mathcal R+\mathcal V$ with $\mathcal V=-2\kappa^2\int\nabla^2\ell(\nabla f,\nabla f)\,d\rho$.

**The vacuum term is a strain.** The field $v=-\nabla\log\rho$ carries $\rho$ along the heat flow of configuration space, $\partial_s\rho=\Delta\rho$, and its strain is $-2\nabla^2\ell$. Apply (3) to this flow. For the lowest mode $f$, with mass $m$ and Dirichlet gap $m/\kappa$,
$$
 \boxed{\quad \mathcal V=-\frac{\kappa^2}{2}\,\frac{d}{ds}\Big|_{s=0}\operatorname{gap}\bigl(e^{s\Delta}\rho\bigr).\quad} \tag{10}
$$
The vacuum term of the balance measures how the gap responds when the vacuum measure is smoothed by the heat flow. The magnetic part $U$ of §1 measures how it responds when the coupling moves. Both are the strain identity (3), for two flows of the same measure.

**The balance as a rate.** Let the links have $\operatorname{Ric}=k\,\mathsf g$, with $k=\tfrac12$ in the $SU(2)$ convention of that note. Inserting the Bochner split into (10),
$$
 \frac{d}{ds}\Big|_{s=0}\operatorname{gap}\bigl(e^{s\Delta}\rho\bigr)
 =2k\,\frac m\kappa-2\Bigl(\frac m\kappa\Bigr)^2+2\int\|\nabla^2f\|^2d\rho . \tag{11}
$$
Smoothing raises the gap at the curvature rate $2k$, lowers it by twice its square, and raises it by the bending of the mode. The boxed inequality of the [vacuum note](vacuum.md#the-estimate-to-attack), in the limit of zero spacing and for the lowest mode, is an upper bound on the left side. By (11) it then says $m\ge\delta$ and nothing else, as that note states. A proof needs an independent bound on how fast heat smoothing can open the gap of the vacuum measure.

**Where the cancellation sits.** For left-invariant $X,Y$, integration by parts gives $\int XY\ell\,d\rho=-2\int X\ell\,Y\ell\,d\rho$. The log-vacuum is concave on average, by twice its Fisher matrix $\mathsf F=\int\nabla\ell\otimes\nabla\ell\,d\rho$. Split the vacuum term into the part from this mean and the rest,
$$
 \mathcal V=\mathcal V_{\rm mean}+\mathcal V_{\rm conn},\qquad
 \mathcal V_{\rm mean}=4\kappa^2\operatorname{tr}(\mathsf F\,\mathsf G)\ge0,\qquad
 \mathcal V_{\rm conn}=-2\kappa^2\sum_{X,Y}\operatorname{Cov}_\rho\bigl(\nabla^2\ell(X,Y),\,Xf\,Yf\bigr), \tag{12}
$$
with $\mathsf G=\int\nabla f\otimes\nabla f\,d\rho$. For the lowest mode
$$
 \mathcal V_{\rm conn}=m^2-\mathcal B-k\kappa m-\mathcal V_{\rm mean}\ \le\ m^2-k\kappa m .
$$
Whenever $m<k\kappa$, the whole cancellation is a correlation: along the lowest mode the log-vacuum is less concave than on average, by at least the curvature term. On the torus at $\lambda=0.6$ the mean and connected parts of the strain are $-1.2816$ and $+0.8409$, and the three expressions for the rate in (10) and (11) agree to $10^{-6}$.

**Two exact forms and how they are conditioned.** With $\xi$ the correlation length in lattice units and scaling assumed:

| Flow of the vacuum measure | Its strain along the mode gives | Accuracy needed |
|---|---|---|
| Heat flow of configuration space | vacuum term $\mathcal V$ of the balance | one part in $g^2\xi$ |
| Coupling | magnetic part $U$ | one part in $\tfrac12\log\xi$ |

The [softening budget in the box size](../quantum/softening.md) is the second row in other variables. With $r=d\log\mu/d\log g^2$ and under scaling, $\mathcal A/m=2b_0g^2\,r=2b_0g^2(K-U)/(K+U)$.

**What this says about attacking the boxed inequality.** In the form of the balance the open estimate is a bound on the response of the vacuum to smoothing at the scale of one link. The curvature rate dominates that response, and the mass is what remains after a cancellation to one part in $g^2\xi$. A criterion that bounds the fluctuation of $\nabla^2\ell$ against the curvature of the group can only give a gap of the order of $\kappa$, which is the strong-coupling regime. I see no way to reach weak coupling in that form. The same estimate in the coupling form needs one part in $\tfrac12\log\xi$, and (8) is the best I have there.

## Scope and checks

Run `uv run python ym/experiments/compensation.py` and `./verify.sh ym-compensation` at the repository root. Lean proves the identities (1) for bounded operators, the three statements of §4 and the two-level and scaling controls. The strain identity (3) and its corollaries are proved on paper and checked numerically in one and two dimensions. The identities and inequalities of §8 and §9 are on paper. (6) and (10)–(12) are checked on the torus and (7) on an Ising ring. The table in §2 and the last table of §8 assume the stated scaling laws. The statement about bulk transitions rests on search summaries of the cited papers. Nothing here bounds the surviving fraction in four-dimensional Yang–Mills.
