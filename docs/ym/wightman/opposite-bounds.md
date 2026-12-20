# Which part of thermal calibration is left?

[Lean import](../../../ym/lean/ym_mass_gap/opposite.lean) · [Unfolded statements](../../../ym/lean/ym_mass_gap/opposite/statement_audit.lean) · [Pressure and physical units](thermal-calibration.md) · [Continuum argument](calibration-to-spectrum.md)

**The unsolved part is an upper bound on the information jointly carried by the two slices at a fixed physical separation.** The estimates below give a guaranteed finite resolution for that test on each lattice. The number of measured variables and the required precision both grow with refinement. A finite list of fixed observables does not suffice.

The [macroscopic estimates](macroscopic.md) give the proved small-coupling range, the limitation of a worst-case single-link update and a two-sided mean-square target at arbitrary coupling.

Run `./verify.sh ym-opposite` at the repository root. Sections 1–4 give the mathematics of the Lean results. The example, Wilson-specific link count and interpretation are paper calculations. Section 5 is a further paper derivation.

## 1. What calibration measures

Use the full spatial slices $X,Y$ separated by $t$ links on the periodic $(6t)^3\times 2t$ torus. All densities are relative to probability Haar. Write $K$ for the **$t$-step** symmetric slab, $Z=\int K^2$, $r(x)^2=\int K(x,y)^2\,dy$. The joint law $P$ and the product $Q$ of its own marginals have positive amplitudes

$$
 f=\sqrt p=K/\sqrt Z,\qquad g=\sqrt q=r(x)r(y)/Z,\qquad
 h=1-\int fg.
$$

Put $s=\lambda_{\max}(K)/\sqrt Z$. The [comparison](../../../ym/lean/ym_mass_gap/opposite/calibration.lean) gives

$$
s^3\le 1-h\le s,\qquad (1+Y_t)s^2=1.
$$

Here $Y_t$ is the entire excited thermal trace divided by the vacuum contribution. To get the lower bound take the positive normalized top eigenvector $v$. Cauchy–Schwarz gives $r\ge\lambda_{\max}v$ pointwise. Use positivity of the kernel on both sides of $\langle r,Kr\rangle$. This works at odd $t$ too. See [opposite slices](opposite-slices.md) for the spectral interpretation.

## 2. Macroscopic discrimination without overweighting rare outcomes

On each end take the same continuous finite measurement $M_i\ge0$, $\sum_i M_i=1$, with independent randomization. Denote the outcome-pair masses by $P_{ij}=\mathbb E_P[M_i(X)M_j(Y)]$ and $Q_{ij}=m_i m_j$, $m_i=\mathbb E_P M_i(X)$. Define

$$
 h_M=1-\sum_{ij}\sqrt{P_{ij}Q_{ij}},\qquad
 B_M=\sum_{ij}\frac{(P_{ij}-Q_{ij})^2}{P_{ij}+Q_{ij}},
 \qquad 0/0:=0.
$$

The [score comparison](../../../ym/lean/ym_mass_gap/opposite/discrimination.lean) is $2h_M\le B_M\le 4h_M\le4h$. It follows by bounding $(\sqrt P+\sqrt Q)^2$ between $P+Q$ and $2(P+Q)$ in each cell. Thus $B_M$ is useful even for a very large alphabet. If the experiment chooses joint or independent with equal probability and records this choice as $L=\pm1$, then

$$
 B_M/2=\mathbb E\big[\mathbb E(L\mid i,j)^2\big].
$$

A predictor $u_{ij}$ earns $\sum[2u(P-Q)-u^2(P+Q)]\le B_M$. The exact deficit is the weighted square error against $(P-Q)/(P+Q)$. A successful predictor can disprove a proposed length. Failure of a particular predictor cannot certify it.

There is an alternative sufficient [diagonal estimate](../../../ym/lean/ym_mass_gap/opposite/coarse.lean) at even $t$. Write $C_{ij}=P_{ij}-Q_{ij}$. Cutting at the two midpoints expresses $C$ as a Gram matrix of centered half-slab insertions. If $C_{ii}\le d_i m_i$ with $d_i\ge0$, then $C_{ij}^2\le C_{ii}C_{jj}$ gives

$$
2h_M\le\sum_{Q_{ij}>0}\frac{C_{ij}^2}{Q_{ij}}\le(\sum_i d_i)^2.
$$

**Why we use $B_M$ for the main test.** On $n$ states with counting measure take the positive kernel $K=(1-u)\mathbf1\mathbf1^T/n+u I$, $0<u<1$. Then $Y=(n-1)u^2$, $m_i=1/n$ and for the exact state measurement

$$
 \sum_i C_{ii}/m_i=\frac{(1+(n-1)u)^2}{1+Y}-1 .
$$

Choose $u=n^{-3/4}$. The comparison in §1 implies $h\to0$, yet the sum grows like $\sqrt n$. The example is a finite transfer model. It makes no claim that Wilson dynamics has this pathology.

## 3. Microscopic resolution by independent link exchanges

One [bound](../../../ym/lean/ym_mass_gap/opposite/mesh.lean) applies even to nonproduct measurements. If every configuration assigned positive weight by an outcome differs from its center by at most $b$ in vertical action, uniformly in the adjacent slice and time links, then

$$
 h\le h_M+\tfrac12(e^{4b}-1)^2 .
$$

The half spatial action multiplies the whole row and cancels in $K(x,y)/(r(x)r(y))$. Estimating $b$ by summing absolute changes in every link is expensive.

For product masks the following stronger scaling is [proved in Lean](../../../ym/lean/ym_mass_gap/opposite/product.lean). Write $J$ for spatial links on **one** end, $m=|J|=3(6t)^3$. If replacing link $j$ by another value allowed by its local outcome changes the full adjacent step action by at most $d_j$, uniformly in the other variables, then

$$
 \boxed{\quad B_M/4\le h\le \tfrac12\left[B_M+\sum_{j\in J}(e^{4d_j}-1)^2\right].\quad} \tag{1}
$$

To see why squares add, work inside one outcome pair with mask $w$. Set $u=\sqrt w f$, $v=\sqrt w g$, $F(z,z')=u(z)v(z')$ where $z=(x,y)$. Swap the $j$th spatial link **at both ends** between the copies. The involutions $S_j$ commute and preserve product Haar. For the simultaneous exchange $S$ of all links,

$$
2(\|u\|^2\|v\|^2-\langle u,v\rangle^2)
 =\|F-F\circ S\|^2
 \le\sum_j\|F-F\circ S_j\|^2.
$$

The [induction](../../../ym/lean/ym_mass_gap/opposite/switches.lean) compares the sum of squared diagonals of a square with the sum of its four squared edges. The difference is the squared mixed difference. In particular no independence of Wilson links is used. Each exchange preserves the mask product and changes each of $f,g$ by a factor at most $e^{2d_j}$ in either direction. The right side is at most $\sum_j(e^{4d_j}-1)^2\|u\|^2\|v\|^2$. Factor the difference of squares and sum over outcomes, using $\sum\|u\|\|v\|\le1$.

The [resolution theorem](../../../ym/lean/ym_mass_gap/opposite/resolution.lean) constructs such a measurement for any positive common tolerance from compactness and a partition of unity. The choice

$$
 d_j=\tfrac14\log\left(1+\frac{1}{64\sqrt{m+1}}\right)
$$

gives a sum of squares at most $1/4096$. For the Wilson action $E(U)=\beta(1-\operatorname{Re}\operatorname{Tr}U/d)$ a link change by normalized Frobenius distance $r$ changes each incident plaquette by at most $\beta r$. There is one vertical plaquette and four half-weight spatial plaquettes in a step. Thus $3\beta r\le d_j$ suffices. For fixed error the required link precision scales as $1/(\beta\sqrt m)$ instead of $1/(\beta m)$. No uniform bound on the number of outcomes follows.

## 4. Same physical size across refinements

[Resolved](../../../ym/lean/ym_mass_gap/opposite/refinement.lean) asks for one such measurement with $B_M\le1/4096$. At any positive $t$,

$$
 h\le1/16384\quad\Longrightarrow\quad\mathrm{Resolved}
 \quad\Longrightarrow\quad h\le1/4096.
$$

The latter implies $Y_t\le1/2000$ and the rectangular two-period test at $t\ge3$. At $t\ge2000$ the pressure test $P_t=81\log Z_{2t}-\log Z_{6t}\le3/2000$ implies $h_t\le 1/1000$. Propagation gives $Y_{4t}\le1/(96\cdot5^4)$, sufficient for $\mathrm{Resolved}(4t)$. Conversely $\mathrm{Resolved}(t)$ gives $P_{6t}\le1/2000$.

[physical_iff](../../../ym/lean/ym_mass_gap/opposite/physical.lean) proves equivalence for existence of a single positive $A$ divisible by six, $t=A D_N\ge2000$, on arbitrarily large periods with arbitrarily fine successful meshes **within each**. It uses a threshold attained on those meshes, while the [liminf formulation](thermal-calibration.md) allows slack. The action may depend on both indices. The fixed factors four and six only change $A$.

[Final.from_resolved](../../../ym/lean/ym_mass_gap/opposite/refinement.lean) gives a sharp positive edge $m_{\rm gap}\ge\log(125/98)/\tau$ given the local theory and [Match](../../../ym/lean/ym_mass_gap/torus/limit.lean#L177) on the same sequence, with $\tau=\lim 2a t$. The local theorem needs both correlation-difference limits on a dense class. The [external continuum argument](calibration-to-spectrum.md) has a different interface and remains a paper argument. Neither the existence of a successful $A$ nor this continuum identification follows from the kernel checks.

## 5. A force estimate that would actually suffice

**Paper calculation.** There is a way to ask what part of the local rigidity is visible across the box. Work with a smooth Wilson action, connected compact matrix group, and a bi-invariant metric. Add independent heat noise of duration $u$ to the links of $X$ only, keeping $Y$ exact. Use generator $\Delta_X=\sum_{j,a}D_{ja}^2$ in orthonormal invariant directions. This is observation noise. The Euclidean separation remains $t$ throughout. Write $p_u,q_u$ for the resulting densities, $q_u=p_{X,u}p_Y$.

### A positive sum of conditional prediction gains

Let $S_{ja}=-D_{ja}\mathcal A$ be the force from the full Wilson action $\mathcal A$ on the unobserved, original field, and set

$$
 R_{ja}(u)=\mathbb E[S_{ja}\mid X_u,Y]-\mathbb E[S_{ja}\mid X_u].
$$

The heat kernel commutes with invariant derivatives. Differentiating the original density before integrating out hidden links gives $R=\nabla_X\log(p_u/q_u)$. At $u=0$ the spatial staple terms are functions of $X$ and cancel, leaving only the two temporal staples at each spatial link. At positive noise the spatial terms must be included. This distinction matters for any application of the [local prediction theorem](../../../ym/lean/ym_mass_gap/entropy/prediction.lean#L39).

Set $B(u)=\int(p_u-q_u)^2/(p_u+q_u)$. Write $a=p_u+q_u$ and $z=(p_u-q_u)/a$. Both $a$ and $az$ solve the heat equation. Integration by parts gives

$$
 -B'(u)=2\int a|\nabla z|^2
 =\underbrace{8\int \frac{p_u^2q_u^2}{(p_u+q_u)^3}
     \sum_{j,a}|R_{ja}(u)|^2}_{W(u)} . \tag{2}
$$

Indeed $\nabla z=2p_u q_u R/(p_u+q_u)^2$. All differentiations at finite lattice size involve smooth positive densities on compact spaces. Unlike the full squared force, the integrand vanishes whenever the far endpoint adds no predictive power. The [local commutator inequality](../entropy.md#7-a-bound-on-the-whole-low-energy-band) allows a contribution common to every low state, including the vacuum. It does not bound (2).

### Fine end of the range

Since $8r/(1+r)^3\le32/27$ for $r\ge0$, conditional orthogonality and Haar integration by parts give

$$
 W(u)\le\frac{32}{27}\mathbb E_P\|R(u)\|^2
 \le\frac{32}{27}\sum_{j,a}\mathbb E S_{ja}^2
 =\frac{32}{27}\mathbb E\Delta_X\mathcal A
 \le \frac{64}{9}\,c_\rho\beta m . \tag{3}
$$

In the expectation of $R(u)$ use the joint law including the observation noise. Here $c_\rho=\|\sum_a -d\rho(e_a)^2\|_{\rm op}$ in the Wilson representation. Each link touches six plaquettes and the absolute link Laplacian of a normalized trace is at most $c_\rho$ by unitarity, also for the inverse occurrence. Thus the loss over $[0,u_0]$ costs at most $(64/9)c_\rho\beta m u_0$. This averaged estimate has only one power of the coupling. It concerns a different, noisy observation from the pointwise product cells in §3.

### Coarse end of the range

Write $k_u$ for the one-link heat kernel relative to probability Haar. The conditional density $f_y$ of $X_u$ given $Y=y$ is a mixture of translates of the product kernel. By Jensen and the semigroup identity,
$$
 \int(f_y-1)^2\le k_{2u}(1)^m-1=:D_u.
$$
Write $\bar f=\mathbb E_Y f_Y$. By the variance identity $\mathbb E_Y\int(f_Y-\bar f)^2\le D_u$. Since $(a-b)^2/(a+b)\le|a-b|$ for nonnegative $a,b$, Cauchy–Schwarz gives
$$
 B(u)\le\sqrt{D_u}. \tag{4}
$$
This goes to zero at fixed lattice size by heat convergence on the compact connected group. One can choose $u_1$ from the one-link kernel alone. Equations (2)–(4) give the bounds
$$
 \boxed{\int_{u_0}^{u_1}W(u)\,du\ \le\ B(0)\ \le\
 \frac{64}{9}c_\rho\beta m u_0+\int_{u_0}^{u_1}W(u)\,du+\sqrt{D_{u_1}} .} \tag{5}
$$

For example take $u_0$ small enough to spend $1/2000$ in (3) and $u_1>u_0$ large enough to spend $1/2000$ in (4). A bound $\int_{u_0}^{u_1}W\le1/1000$ gives $B(0)\le1/500$, hence $h\le1/1000$, sufficient for [resolve_larger](../../../ym/lean/ym_mass_gap/opposite/physical.lean). In the reverse direction a lower bound above $4/1000$ on this integral rules out $h\le1/1000$ at the tested size. Neither bound follows from a large one-link rotation cost. Given translation and cubic symmetry each link contributes equally, so the positive weighted integral per link must be at most $1/(1000m)$ for the sufficient estimate. No rate of that size has been established at growing Wilson coupling.

For an analytic attack one can replace the integrand by the upper bound $\frac{32}{27}\sum_{ja}\mathbb E|R_{ja}|^2$. The terms are the exact reductions in squared prediction error from including the opposite slice. This upper bound loses the suppression of rare events in (2). If that loss is material, work with the original weight. Success must hold at fixed $A$ along the same two-index family. Taking $t$ large at a fixed mesh alone misses this requirement.

### A sharper coarse bound from gauge symmetry

For the unmodified Wilson law the strength of the coarse bound improves by an entire power of the shortest cycle. This step uses **independent gauge invariance of $X$ conditional on $Y$**, valid because the two slices are distinct and the remaining time links are integrated out. It would fail for a generic link potential.

Write $v=(6t)^3$ and $r=k_{2u}(1)-1$. For a fixed $Y=y$, let $\pi_y$ be the unsmoothed conditional law on $X$. Expand the product
$$
 f_y(z)=\int\prod_{e\in J}(1+H_e(x_e,z_e))\,d\pi_y(x),
 \quad H_e(x,z)=k_u(x^{-1}z)-1 .
$$
Each $H_e$ is centered in $z$ and in $x$, and its squared norm in $z$ is $r$ for every $x$. Distinct edge sets are orthogonal under Haar in $z$ by taking a link in their symmetric difference. Jensen bounds the squared norm of the term indexed by $S$ by $r^{|S|}$. If a vertex has degree one in $S$, average a gauge transformation there. Exactly one factor varies and its Haar mean vanishes. No factor at $Y$ is changed.

Every nonempty surviving component contains a cycle, hence at least four edges on the spatial torus of side $6t$. There are at most $v\,36^k$ connected sets of $k$ edges. Doubling each edge gives an Euler tour of length $2k$ and there are at most six choices at each step. The tour determines its edge set. Summing over unordered components and dropping compatibility restrictions gives
$$
 \int(f_y-1)^2\le
 \exp\left(\frac{v(36r)^4}{1-36r}\right)-1=:D_u^{\rm loop},
 \qquad 36r<1.
$$
Thus (4) and (5) hold with $\min(D_u,D_u^{\rm loop})$ wherever the loop bound is defined. For example $36r\le\min(1/2,(16\cdot10^6 v)^{-1/4})$ gives $B(u)\le1/2000$ since $e^x-1\le2x$ on $[0,1/2]$. This allows $r$ of order $v^{-1/4}$ at fixed error, compared to order $v^{-1}$ in (4). It retains winding cycles. It still requires a noise level that changes with volume.

This cancellation uses gauge symmetry alone and would also hold in an Abelian gauge theory. A proof explaining the non-Abelian gap must supply additional dynamics inside (5). In particular $R_{ja}$ is an adapted force difference. The existing prediction inequality assumes a comparator blind to the rotated link. At positive noise $\mathbb E[S_{ja}\mid X_u]$ generally depends on that link. Substituting it as the blind comparator would invalidate the argument.
