# Can the rotation charge of a gauge invariant field force a gap?

20 December 2026 · [Stress test](../status.md) · [Gauge tensor labels](../rigidity/continuum-gtg-master.md) · [Wick check](../../../ym/experiments/gtg_continuum.py)

**The gap remains open.** On a realizing Wilson refinement the translation and rotation charges measure two orthogonal components of one three-point correlation on a fixed physical sphere. Rotation forces a positive lower bound on its norm relative to the two-point signal. Its coefficient is sharp even in the interacting hierarchy at shrinking scales. Translation reads a signed component of that norm. A uniform positive fraction in this component would suffice. The free Maxwell comparison, even with a nonzero cubic color bracket, gives a fraction tending to zero.

Sections 1–4 are paper arguments using the [pinned hierarchy](../wightman.md). Section 5 computes the comparison exactly and describes a numerical check. No new Lean theorem or estimate at the physical running coupling is claimed.

## 1. Two charges of the same source

Write $4$ for Euclidean time. Let $A e_1=-e_2$, $A e_2=e_1$, $A e_3=A e_4=0$, so $v=e_1+i e_2$ satisfies $Av=iv$. Use the stress label
$$
 L=T_{11}-T_{22}+2iT_{12}=v_i v_j T_{ij}.
$$
The [tensor and rotation laws](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/StressTensor.lean#L63-L92) give rotation generator $2i$ on $L$. This is an ordinary spatial rotation. The color contraction is gauge invariant and carries no gauge charge.

More generally let $O$ have this rotation weight. Write $O^*$ for the physical reflection adjoint, and use either one phase or the unselected mixture. Set
$$
 S_O(t)=\langle O(0)O^*(t e_4)\rangle,\qquad
 M_{ab}(y;t)=\langle O(0)T_{ab}(y)O^*(t e_4)\rangle .
$$
The one-point function of $O$ vanishes by rotation. The separated pair is a positive Laplace transform by the [phase reconstruction](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L90-L145). Equivalently one can first smear the point with a smooth approximate identity at positive Euclidean height and pass to the limit at separated times. Positivity, monotonicity and log convexity pass to this limit and to positive mixtures. Thus $-S'_O/S_O$ decreases to its lower energy edge for a nonzero signal.

Take $0<R<t$ and average over unit $n\in S^3$ with probability measure $d\sigma$. Define the surface traction and remove the constant radial mode by
$$
 b_j(n)=2\pi^2R^3\sum_a n_a M_{aj}(Rn;t),\qquad
 u(n)=b(n)-n\int n'\cdot b(n')\,d\sigma(n').
$$
This removes any contribution from a constant isotropic stress expectation, including phase-dependent vacuum energies. Both fluxes below are unchanged. Denote the norm in $L^2(d\sigma;\mathbb C^4)$ by $\|\cdot\|$ and use the real scalar product $(f,g)=\operatorname{Re}\int \overline f\cdot g\,d\sigma$.

The two [Ward flux identities](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/StressTensor.lean#L34-L56) give
$$
 (e_4,u)=-S'_O(t)=F,\qquad (iAn,u)=2S_O(t)/R .                 \tag{1}
$$
Indeed use a smooth radial window equal to one inside $R-\epsilon$ and zero beyond $R+\epsilon$. Its negative radial derivative can be taken to be a positive approximate delta at $R$. Smoothness away from the endpoints gives the surface integrals. Translation differentiates the first point, hence the minus sign. Rotation contributes $A(Rn)$ in the flux and $2iO$ at the first point.

The two test vectors are orthogonal with squared norms $1$ and $1/2$. Consequently
$$
 \boxed{\quad \|u\|^2\ \ge\ F^2+8S_O(t)^2/R^2 .\quad}        \tag{2}
$$
In particular the unnormalized response cannot disappear relative to the two-point signal. Only the part even under $n\mapsto-n$ contributes to $F$. Only the odd part contributes to the rotation flux.

## 2. Why a spatial polarization sees even the scalar spectrum

For $O=L$ write $P(t)$ for the connected $T_{44}$ pair, subtracting the vacuum in each phase before averaging. Use the positive scalar and spin-two measures of [the stress decomposition](stress-invariant.md#2-positive-shell-measures), with $k$ the spatial momentum, $r=|k|$, $m$ the invariant mass and $E^2=r^2+m^2$. Normalize both measures by the $T_{44}$ weight $r^4$. On averaging over momentum directions the corresponding weights for $S_L$ are

| Channel | Weight |
|---|---|
| scalar, also the possible null term at $m=0$ | $8r^4/15$ |
| spin two | $6m^4+4m^2r^2+8r^4/15$ |

For the scalar the contracted amplitude is proportional to $(v\cdot k)^2$, so its squared magnitude gives $k_\perp^4$ with $k_\perp^2=k_1^2+k_2^2$. For spin two, the traceless projection in the three-dimensional rest space subtracts one third of the squared trace. With $\Pi_{ij}=m^2\delta_{ij}+k_i k_j$ the weight is
$$
 \tfrac32\left[(\bar v\cdot\Pi v)^2-\tfrac13|v\cdot\Pi v|^2\right]
 =6m^4+6m^2 k_\perp^2+k_\perp^4 .
$$
The factor $3/2$ makes the analogous temporal contraction $r^4$. Use $\langle k_\perp^2\rangle=2r^2/3$, $\langle k_\perp^4\rangle=8r^4/15$. The sign of the spatial stress under continuation cancels between its two occurrences.

Since the spatial difference multiplier $2(1-\cos k_1)$ is at most four, the [unselected reading](../status.md#one-physical-measurement) satisfies
$$
 D_n\le 4P(n+2)\le\tfrac{15}{2} S_L(n+2).                   \tag{3}
$$
In particular $S_L$ is nonzero. The argument does not require the lightest state to transform as a spin-two particle.

## 3. A signed Wilson estimate

Set $\eta_R(t)=F/\|u\|$ for $L$. For a fixed $R>0$ the sufficient estimate is
$$
 \exists\,0<\delta<1\qquad \eta_R(t)\ge\delta
 \quad\text{at arbitrarily large physical }t .                \tag{4}
$$
By (2) the logarithmic slope of $S_L$ at these times is at least
$\kappa=2\sqrt2\,\delta/(R\sqrt{1-\delta^2})$. Log convexity extends this to all earlier positive times. Integrating gives $S_L(t)\le S_L(t_0)e^{-\kappa(t-t_0)}$ for $t\ge t_0>0$. By (3) the same exponential upper bound with a changed prefactor holds for $D_n$. For every $0<\gamma<\kappa$ there must be arbitrarily late one-step drops of rate $\gamma$, since an eventual smaller rate contradicts the upper bound. The [local charge theorem](shift-charge.md) and [single-pair transfer](../status.md#proof-dependencies) then give
$$
 \boxed{\displaystyle m_{\rm selected}\ge
 \frac{\sqrt2\,\delta}{R\sqrt{1-\delta^2}} .}                  \tag{5}
$$
Conversely a gapless selected phase forces $\eta_R(t)\to0$ for every fixed $R$. This angle concerns correlation functions. It gives no upper bound on the spatial size of the excitation.

**What to measure.** Lift the finitely many labels of $M$ by [token surjectivity and adjoints](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L75-L88). For each $n$ on the sphere use the actual unselected three-insertion Wilson moment at $0,Rn,t e_4$ with the run's rounding. Form $u$ from those moments. The two sides of the test are
$$
 \operatorname{Re}\int u_4\,d\sigma
 \quad\text{and}\quad
 \delta\left(\int\sum_{b=1}^4 |u_b|^2 d\sigma\right)^{1/2}.
$$
Square the expectation in the norm, or use two independent boxes. A single six-field expectation in one box introduces an extra covariance. The fixed sphere is compact and separated for fixed $t>R$. For sufficiently large periods this sphere and the two endpoints lie inside the period patch. Nearest-site rounding is uniformly accurate as the mesh tends to zero. Thus [fixed-period convergence](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FiniteVolume.lean#L34-L44) followed by [uniform pointwise convergence on compacts](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean#L18-L42) passes these integrals and their products through the mesh and then period limits. Equivalently use finite angular quadrature and then take its limit. A sufficient finite test requires the left side to dominate the right at arbitrarily late $t$, then arbitrarily large refined periods, then arbitrarily fine meshes. No exact rotational identity is needed at finite mesh.

The missing signed term is the difference of the integrals of the positive and negative parts of $\operatorname{Re}u_4$. Estimating the sum of those integrals or the sum of squared color contractions cannot establish (4). In particular the [cyclic tensor norm](../rigidity/gauge-tensor-geometry.md) controls a different expression.

## 4. A physical cubic with the same rotation charge

Use the trace-normalized color metric of the [pinned Maxwell reference](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FreeFields.lean#L30-L78), extended bilinearly. A concrete grade-six polynomial is
$$
 G=\langle [F_{v3},F_{v4}], F_{34}\rangle,\qquad
 F_{vj}=F_{1j}+iF_{2j}.
$$
The three curvatures can be prescribed independently on the order-zero Maxwell shell. Adjoint invariance puts $G$ in the reference sector. Choosing the first two colors noncommuting and the last their bracket proves it is nonzero. Its rotation weight is two. It has two time indices, so its free reflection adjoint is the complex conjugate polynomial.

### Transport through the ultraviolet frame

The physical rotation eigenvector can be recovered in the interacting hierarchy. A bare plaquette commutator need not give this field. Let $J_r$ be the grade-six field frame and $B$ the physical generator of $A$ in this grade. Define $B_r=J_r^{-1} B J_r$. Choose finitely many separated reference probes detecting this finite-dimensional sector and use their framed spectators. Such probes exist by [detection](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FreeFields.lean#L99-L110) and finite dimensionality. The matrices reading these probes on a fixed framed basis converge to an injective matrix by [mixed moment convergence](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ShortDistance.lean#L97-L110). Their left inverses can be chosen uniformly bounded for small $r$.

Read the same probes on $B J_r w$ for each reference basis vector $w$. The rotation Ward identity expresses each reading as a shell integral around the first point. Scale the shell along with the entire probe by $r$. The volume, derivative of the window and rotational velocity give the factor $r^4$, precisely the factor in a marked stress slot. On the compact support of the differentiated window all points are separated in scaled coordinates. Mixed moment convergence therefore gives finite limits for these readings. The left inverses show $\|B_r\|=O(1)$.

For $w=G$ the limiting rotation flux equals the reading on $2iG$. This can be seen directly in the Wick expansion. Take an arbitrarily small comparison sphere about the first insertion, keeping all spectators fixed. Represent a leg by a two-form $D$ and use $\langle D,E\rangle=\frac12\sum D_{ab}E_{ab}$. The covariance along $n$ at distance $\rho$ is $(\pi^2\rho^4)^{-1}$ times $D\mapsto H_n D H_n$, where $H_n=I-2nn^T$. The cross term in the free stress is
$$
 Q_{ab}(X,Y)=-\sum_j(X_{aj}Y_{bj}+Y_{aj}X_{bj})+\delta_{ab}\langle X,Y\rangle.
$$
With zero lines from the stress to $G$ the flux vanishes in the small-sphere limit. With two such lines the angular integral vanishes exactly, since $Q(H_n D H_n,H_n E H_n)=H_n Q(D,E)H_n$ and $\operatorname{tr}(Q A)=0$. With one line the other stress leg can be evaluated at the origin up to $O(\rho)$ after integration. The angular identity is
$$
 2\int n_a(An)_b Q_{ab}(H_n D H_n,E)\,d\sigma
 =\langle AD+DA^T,E\rangle .
$$
Indeed $n_aQ_{ab}=n_b\langle D,E\rangle+\sum_j[(n^TD)_j E_{bj}-(n^TE)_jD_{bj}]$ here. Use $\int n_i n_j\,d\sigma=\delta_{ij}/4$. The factor two is the sphere area divided by $\pi^2$. The remaining Wick contractions are precisely the generator acting on each leg. This argument also allows fixed differentiated spectators since their kernels are smooth away from the origin. One first takes $r\to0$ at any fixed comparison radius. The limit is independent of that radius by the physical Ward identity, so one may then shrink the comparison sphere.

Thus $B_rG\to2iG$. The uniform bound on $B_r$ gives $e^{sB_r}G-e^{2is}G\to0$ uniformly on $[0,2\pi]$ by integrating the generator error. Set
$$
 G_r=\frac{1}{2\pi}\int_0^{2\pi} e^{-2is}\,e^{sB} J_rG\,ds .
$$
The physical circle action gives $BG_r=2iG_r$ exactly and $J_r^{-1}G_r\to G$. These are genuine grade-six labels for small $r$. Indeed, lift the framed grade-five basis through the filtered inclusions to grade six. In the $J_r$ coordinates its columns tend to the inclusion of that free basis, by the same left inverses and mixed moment convergence. Their limiting span excludes $G$. No field of grade at most five can therefore account for $G_r$ at all sufficiently small $r$.

### Renormalization and soft spectral overlap

Fix one such small $r$ in physical units. Either $O=G_r$ or $O=G_r+aL$ has the flux law (1). For the second assertion one can use linearity of the Ward integrals and equality of separated moments for different grade presentations of the same label. The status of a lower-grade admixture matters. For example $a=c\,r^4(r/\ell)^2$ at fixed reference length $\ell>0$ preserves the above ultraviolet limit for any fixed $c$. Indeed the lifted $r^4 L$ has bounded coordinates by the marked stress comparison.

Write $S_a$ for the pair of $G_r+aL$. At every $t>0$ reflection positivity gives the parallelogram identity
$$
 S_a+S_{-a}=2S_0+2|a|^2 S_L,
 \qquad |a-b|^2 S_L\le 2(S_a+S_b).                             \tag{6}
$$
Consequently (4) on any **two distinct** such fields, even along different unbounded time sequences, suffices for (5) with the smaller rate. If the selected phase is gapless, at most one coefficient $a$ can have a positive unselected detector edge. This follows by the same inequality applied to exponential bounds with any common smaller positive rate. A fixed cubic by itself would require a separate overlap argument. Their difference is an explicit multiple of the stress, which accounts for the two-field implication. The construction of an interacting rotation eigenvector and its nonzero ultraviolet coefficient alone supplies no bound in (4).

## 5. A gapless control with the cubic color contraction

Take $\dim\mathfrak g$ free Maxwell fields with the compact group acting on the global color indices by its adjoint representation. Both $L$ and the Wick polynomial $G$ are invariant. The free stress generates rotations and translations on these polynomials. Put $h(t)=1/(\pi^2t^4)$ and $f_{abc}=\langle[e_a,e_b],e_c\rangle$ in an orthonormal color basis. Direct contraction gives
$$
 S_L(t)=16\dim\mathfrak g\,h(t)^2,\qquad
 S_G(t)=4\sum_{abc} f_{abc}^2\, h(t)^3 .
$$
Indeed $L=-F_{v3}\cdot F_{v3}-F_{v4}\cdot F_{v4}$. The three legs $v\wedge e_3,v\wedge e_4,e_3\wedge e_4$ are orthogonal on the time axis, with diagonal covariances $2h,-2h,-h$ against their conjugates. The positive color factor in $S_G$ is present even in this free theory.

Let $N=2$ for $L$ and $N=3$ for $G$. For either source the full traction has the following large-time limit, uniformly on the fixed sphere,
$$
 \frac{b(n)}{S_O(t)}=\frac2R\big(Nn+2iAn\big)+O(1/t).
$$
To verify it, replace one source-to-spectator contraction by the path through the stress. The long leg differs from its time-axis value by relative scale $O(R/t)$ in matrix norm after removing $h(t)$. The sign of the time-axis reflection cancels against the original contraction. Each leg contributes $n_a Q_{ab}(H_n D H_n,\bar D)/\langle D,\bar D\rangle$ times $2/R$. The identity in section 4 gives $n+iAn$ for $v\wedge e_j$, $j=3,4$, and $n$ for $e_3\wedge e_4$. For $L$ average the two equal-weight choices of repeated leg. This yields the displayed formula.

Subtracting the radial mode leaves the rotation flux at leading order. Thus
$$
 \frac{F}{S_O}=\frac{4N}{t},\qquad
 \frac{\|u\|}{S_O}=\frac{2\sqrt2}{R}+O(1/t),\qquad
 \eta_R(t)\sim\sqrt2 N R/t .
$$
On the time axis the opposite energy insertions before radial subtraction are
$$
 \frac{M_{44}(\pm R e_4;t)}{S_O(t)}
 =\frac{N}{\pi^2 R^4}\left(\frac{t}{t\mp R}\right)^4 .
$$
Both are positive. Their outward normals have opposite signs. Their ratio tends to one, so even positive local readings need not yield a positive fraction of signed flux. This control uses the color bracket only in observables. It has neither the nonlinear Wilson dynamics nor the required trace anomaly. The [pinned anomaly](stress-invariant.md#5-where-the-non-abelian-wilson-input-enters) concerns a scalar pair in a shrinking configuration. The shell test keeps $R$ fixed while the spectator recedes. Mixed moment convergence does not bound that ratio of distances uniformly.

**A consequence in the actual Wilson hierarchy.** For $L$ one can go further than the free control. For every fixed $0<q<1$, put $R=qt$ and first let $t$ decrease to zero. The three marked stress slots in the mixed comparison give uniform convergence of $t^{12} M_{ab}(qtn;t)$ to the Maxwell expression at $qn,1$. The configurations for fixed $q$ form a compact separated set. Thus $t^9u$ and $t^9F$ converge, and (2) ensures a nonzero limiting denominator. The color multiplicity cancels. In particular
$$
 \lim_{q\downarrow0}\frac1q\lim_{t\downarrow0}\eta_{qt}(t)=2\sqrt2 .
$$
Small angles alone follow already from (2) as $R$ shrinks at fixed $t$. The extra content is sharpness. Since $t F/S_L\to 8$ in the inner limit, the same double limit gives
$$
 \lim_{q\downarrow0}\lim_{t\downarrow0}
 \frac{R^2}{S_L(t)^2}\big(\|u\|^2-F^2\big)=8,\qquad R=qt .
$$
Thus the coefficient in (2) cannot be increased uniformly even on the interacting hierarchy. The opposite limit needed in (4), with $R$ fixed and $t$ tending to infinity, remains uncontrolled.

**Energy positivity.** [Averaged null energy](https://arxiv.org/abs/1610.05308) concerns integration along a complete null line in a state. The [deformed half-space argument](https://arxiv.org/abs/1605.08072) uses horizon integrals and modular Hamiltonians. Here the integration is over a compact Euclidean sphere enclosing just one of the source insertions. A sign for its mixed matrix element would require an additional argument. Even in the free example the two exact Ward charges coexist with an arbitrarily small value of $\eta_R$. Applying positivity of total energy to $H-\omega J_{12}$ for a fixed $\omega>0$ would insert an additional assumption. In the normalized state propagated from a weight-two source for imaginary time $t/2$, the mean energy is $4N/t$ while the magnitude of the rotation eigenvalue is two. Choose the polarization with the sign of $\omega$. This explicitly precludes such a bound in the comparison theory. A compact source at the end of the propagation interval gives no compact spatial support for that state.

Run `uv run python -B ym/experiments/gtg_continuum.py`. The [check](../../../ym/experiments/gtg_continuum.py) contracts the three-point tensor before integrating on $S^3$. It tests the two charges, the axis formula, (2) and the large-time traction. Representative values of the cosine after radial subtraction are

| $t/R$ | $L$ | $G$ |
|---:|---:|---:|
| 3 | 0.5100384 | 0.6000988 |
| 100 | 0.0282631 | 0.0423668 |
| 10000 | 0.0002828 | 0.0004243 |

The open issue is a nonvanishing signed fraction for the actual unselected Wilson moments at a fixed physical radius. A large rotation response by itself holds even for the gapless control.
