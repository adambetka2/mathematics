# What information survives a Wilson path measurement?

20 December 2026 · [Search](gtg-search.md) · [Stress test](../status.md) · [Gauge tensor geometry](../rigidity/gauge-tensor-geometry.md) · [Earlier thin-loop bound](../bending/thin-loops.md)

**Paper results on the ordinary periodic lattice.** For a connected group on the published Wilson family, even the optimal nonlinear reader of an entire grid of thin blocked links loses the stress prediction at suitable spacings tending to zero in physical units. At these same spacings the mean GTG cube commutator approaches its non-Abelian Haar value. A different estimate permits coherent combinations of paths with a growing number of crossings and a prescribed nontrivial representation through many cuts. It gives an exact independent erasure calculation for their conditional subspace. Neither estimate controls the remaining singlet functions of the pins. The physical mass gap remains open.

The distinction matters for a proof search. The [stress test](../status.md#what-the-vacuum-must-predict) needs a fractional change of a *full* conditional mean in one physical step. Below we prove that two proposed classes of detectors capture a vanishing fraction of that mean, even for a fixed positive separation.

The [pinned simple-Lie-algebra condition](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Geometry.lean#L25-L45) does not impose connectedness. We give the full detector conclusion for connected groups and isolate the precise additional component channel for disconnected groups below.

## 1. Growth of the actual insertion

Keep the pinned group, family, realization, refined periods and one fixed stress token of grade four. Let $D=D_N$ count links per unit of physical length and $R$ be the period. Work at the original coupling $\beta=\sigma\log D+o(\log D)$. On spatial pins at times zero and $RD/2$ write $Y$ for all their links. For a fixed $n$, $M_n$ is the [microscopic spatial difference](../../../ym/lean/wightman/shift_read.lean) with its prescribed heights, $F_n=\mathbb E[M_n\mid Y]$ and $B_n=\|F_n\|_2^2$. The stencils are eventually inside the open positive half in the required order of limits. By translation $\mathbb E M_n=0$. The separated reflected norm tends to $D_n>0$ in the [ordered limit](../status.md#one-physical-measurement).

A grade-four choice exists. Lift the actual [grade-four stress element](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L39-L40) by [AdjointOn.covers](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L75-L83). Surjectivity of the raw tokens and the grade identity in AdjointOn.quotient force the raw grade to be four. This is a choice of lift before any quantitative test. A different lift of the same label might have another grade.

For any fixed native token $v$ of grade $d$,
$$
          \sup_{p,x,U}|O_{N,p}(v,x,U)|\le D_N^{d+o(1)} .
          \tag{1}
$$
This uses the [admissibility of the published lattice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/PublishedLattice.lean#L23-L27) and its [native coordinates](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/NativeLattice.lean#L12-L38). The [native insertion](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Extraction/LatticeFamily.lean#L20-L28) is exactly the original cylinder. The abstract continuity and support assertions alone would leave the growth unknown.

Indeed let $r$ be the fixed reference level, $T$ the terminal map and $u=T^{-1}v$. Follow the coefficient vectors $x_m$ of the **same** transfer at $(N,p,d)$ applied to $u$. By [Makes.calibrated](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Source/Construction.lean#L38-L62) and [Based.back, bare_coord and reads](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Source/Insertion.lean#L89-L114),
$$
 x_r=v,\qquad x_N=u,\qquad
 \|u\|_1\le\|v\|_1\prod_{m=r}^{N-1}\mathrm{columns}_{m+1}.
$$
By [Fits.logCost and deep](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L68-L109) the logarithm of this product is bounded by $\sum_{m=r}^{N-1}J_{m+1}^{-2}\log(D_{m+1}/D_m)=o(\log D_N)$. Split off a fixed prefix and use $J_m\to\infty$ on the tail. The [initial cylinder](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Source/Insertion.lean#L77-L87) costs $D_N^d$ and multiplies each coordinate by a fixed power of the inverse threshold, which is at most $\sqrt{\widehat\beta_N}=O(\sqrt{\log D_N})$. Finally the [section](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Source/Local.lean#L85-L108) is a fixed finite set of polynomials in entries of unitary matrices and their conjugates. This proves (1), uniformly in $p$. In particular $\|M_n\|_2\le D^{4+o(1)}$. No bare plaquette is substituted for the stress.

## 2. A strong data-processing bound with an arbitrary exterior

Use the normalized real trace Wilson weight in the faithful unitary embedding. Take the induced bi-invariant metric $|X|^2=-\operatorname{ReTr}(X^2)/d_0$ where $d_0$ is the matrix dimension. Write $c_\pi$ for the positive Laplace eigenvalue of a nontrivial irreducible representation $\pi$. Connectedness is used here. Take $J$ path products on the pins. Select $M$ private links per product, each traversed once and in no other product. No two selected links share a face. Other path factors can depend arbitrarily on the unselected links. Let $Z$ contain every unselected link of the entire torus and $X$ the array of products. For $\beta>0$ set
$$
   e_M=\sum_{\pi\ne 1}(\dim\pi)^2
            (1+c_\pi/(6\beta))^{-M/2},\qquad
   \delta=(1+e_M)^J-1 .
$$
For $\delta<1$ the following inequalities hold with no regularity or boundedness requirement on square-integrable detectors,
$$
 \boxed{\quad
  \operatorname{Var}\mathbb E[f(X)\mid Z]\le\delta^2\operatorname{Var} f(X),
  \qquad
  \operatorname{Var}\mathbb E[g(Z)\mid X]\le\delta^2\operatorname{Var} g(Z).
 \quad}                                                       \tag{2}
$$
The $Z\to X$ channel contracts relative entropy by at most $\delta^2$ for arbitrary input laws. At $\beta=0$ the product law is exactly independent Haar for $M\ge1$.

**Conditional Fourier estimate.** At fixed $Z$ the selected links are independent. For one of them the log density $\ell$ has second derivative at least $-6\beta$ in each unit left rotation, since the link occurs once in each of six faces and $|\operatorname{ReTr}(X^2 U)|\le-\operatorname{Tr}(X^2)$ for unitary $U$. For an orthonormal left rotation frame let $S_a=D_a\ell$. Integration by parts gives $\mathbb E SS^t\preceq6\beta I$. For a unit vector $v$ put $V=\pi(U)v$ and $y=\mathbb E V$. Then $d\pi(X_a)y=-\mathbb E[(V-y)S_a]$. Applying the score covariance bound componentwise gives
$$
       c_\pi |y|^2\le 6\beta(1-|y|^2).
$$
Multiplying the resulting operator norm bounds, including inverses, and inverting the Fourier series gives a density within $e_M$ of one on each product. This extends the [SU(2) argument](../bending/thin-loops.md#3-random-rotations-along-a-path) to the compact connected group and both actual pins. Convergence for large $M$ follows from the compact Laplacian counting bound. For example group the factors into blocks of length $b=\lceil\max(1,6\beta)\rceil$. Bernoulli gives $e_M\le\sum_{\pi\ne1}(\dim\pi)^2(1+c_\pi)^{-\lfloor M/b\rfloor/2}$. The sum is finite above exponent $\dim G/2$ and decays exponentially in $M/b$ thereafter. Thus the product density $k(z,x)$ relative to product Haar lies in $[1-\delta,1+\delta]$.

**Sharp constant from this interval.** For any input prior, the likelihood ratio between any two forward rows has maximum divided by minimum at most $((1+\delta)/(1-\delta))^2$. The same holds for reverse rows, because normalizations and common priors cancel from the cross ratio. For a probability likelihood ratio in $[a,b]$ of mean one the total variation is at most $(1-a)(b-1)/(b-a)$ by the chord bound on the positive part. Maximizing at fixed $b/a$ gives $(\sqrt{b/a}-1)/(\sqrt{b/a}+1)$. Thus both conditional averages contract real oscillation by at most $\delta$. Their composition is positive self-adjoint on $L^2$ and contracts oscillation by $\delta^2$. For a bounded centered input the $k$th power therefore has $L^2$ norm at most $\delta^{2k}$ times its oscillation. The spectral theorem and density give (2), also for complex functions. A binary channel with densities $1\pm\delta$ relative to fair counting probability attains the squared coefficient.

For the entropy assertion let $P_s=(1-s)P+sQ$, $0<s<1$, and take $g=d(Q-P)/dP_s$. Its conditional expectation given $X$ is $d(QK-PK)/d(P_s K)$. Multiply (2) by $1-s$ and integrate in $s$. Taylor's formula for $x\log x$ along this segment gives $D_{\rm KL}(QK\Vert PK)\le\delta^2 D_{\rm KL}(Q\Vert P)$. The infinite right side is immediate and singular endpoints follow by the scalar integral formula. This uses contraction uniformly in the input law, as in [Polyanskiy and Wu, §5](https://arxiv.org/pdf/1508.06025#page=18).

### A direct test of the blocked cube

Place a whole cubic grid on both pins at spacing $l\ge3$ in links, with $M=l-2$ interior links on every straight grid edge. Use spacing at least $l$ and allow a longer final interval to avoid divisibility conditions. At fixed physical period $J=O_R(D^3)$, and
$$
 (\log D)^2\ll l\ll D
 \quad\Longrightarrow\quad
 \delta=o_R(D^{-A})\quad\text{for every fixed }A .
$$
Here $a\ll b$ means $a/b\to0$. Since $X$ is on the pins and $M_n$ off them, (1) and (2) give
$$
 \|\mathbb E[F_n\mid X]\|_2^2
       =\|\mathbb E[M_n\mid X]\|_2^2\le \delta^2 D^{8+o(1)}.       \tag{3}
$$
This covers arbitrary nonlinear decisions, including events with very small probability. Divide by $B_n$ in the ordered limit at fixed $n$, using the strictly positive limiting norm. The retained fraction is zero. For a grid at a fixed positive physical spacing the same conclusion holds. The proof uses straight products with private links. It does not cover the smoothed block transformations of the construction.

For the [six GTG faces in their actual order](../../../ym/experiments/gtg_multiscale_blocking_probe.py#L207-L218), under independent Haar on the twelve coarse cube edges, the first five faces are independent Haar and the sixth is determined by Bianchi. Indeed gauge the tree $X_{00},Y_{00},Z_{00},Y_{10},Z_{10},Z_{01},Z_{11}$ to identity leaving the root fixed. The five other links are still independent Haar. The six words reduce to
$$
 X_{10}^{-1},\quad X_{10} X_{11}^{-1},\quad Y_{01}^{-1},\quad
 Y_{01} X_{11}Y_{11}^{-1}X_{01}^{-1},\quad X_{01},\quad Y_{11}.
$$
Expose the first, second, third, fifth and fourth in that order. Each introduces one fresh Haar factor. Every pair among the six is therefore independent Haar. In an irreducible nontrivial probe of dimension $d_\pi$, Schur averaging over one member gives
$$
 \mathbb E\left[1-\operatorname{ReTr}\pi([F_i,F_j])/d_\pi\right]
 =1-d_\pi^{-2}\int|\chi_\pi|^2=1-d_\pi^{-2}.
$$
The Wilson expectation differs by at most $2\delta$, even conditionally on the unselected links. In a reducible probe take the dimension-weighted sum over irreducible constituents, with multiplicities. Thus the non-Abelian Haar value can occur at a physical scale tending to **zero**. It cannot certify infrared rigidity by itself.

## 3. Repeated crossings, arbitrary coherent sums and erasure

Products with private links do not exhaust the possible path detectors. The next bound handles an arbitrary coherent sum, including overlapping paths, with no count of its coefficients. It requires a condition on which representation survives in each term. The condition and its failure are both testable.

Partition selected pin links into disjoint layers $i$, each of at most $w_i$ parallel links, with no plaquette meeting two layers. Distinct cuts across one axial tube satisfy the condition even when consecutive. Within a layer any number of the allowed plaquette interactions can be present. Condition first on all unselected links. Align each chosen link by fixed left and right group factors determined by those links. In each layer condition also on the ratios $V_1^{-1}V_j$ of aligned links, leaving the common rotation $g_i=V_1$. Call all the conditioning data $Z$. Haar invariance and the face condition give the *exact* conditional law $\prod_i p_i(g_i)\,dg_i$. With the metric of §2,
$$
             D_X^2\log p_i\ge-B_i |X|^2,\qquad B_i=12\beta w_i .       \tag{4}
$$
In a face with $q\le2$ selected factors, the $q$ pure derivatives and $q(q-1)$ ordered mixed derivatives each have normalized trace of modulus at most $|X|^2$ by unitarity and matrix Cauchy. Sum $q^2\le2q$ and count each selected link six times. The conditioning must leave the entire common rotation free.

Choose a maximal torus with $r=\operatorname{rank}G$ circle generators $H_1,\ldots,H_r$ of period $2\pi$ and put $a_G=\sum_j|H_j|$. Let $H(k)$ be the span of matrix entries of the nontrivial irreducibles whose torus weights have all coordinates in $[-k,k]$, for integers $k\ge1$. Thus every $h\in H(k)$ has Haar mean zero. Along any translated conjugate torus the frequencies are bounded by $k$ in each coordinate. At fixed exterior let $P_i$ project onto $H(k_i)$ in $L^2(p_i)$, extended by the identity on the other factors. Then, for any $0<t_i\le1$,
$$
   \boxed{\quad \|P_i 1\|^2\le1-\eta_i,\qquad
   \eta_i=2^{-r}\exp(-B_i a_G^2 t_i^2/2)
                     (t_i/100)^{4rk_i}.\quad}                  \tag{5}
$$
This is a loss for the projection of the constant onto a whole representation space in the **tilted** norm. It is different from the norm of the mean of a single group matrix.

**Short-arc proof.** A trigonometric polynomial $q$ of degree at most $k$ satisfies
$$
     \sup |q|^2\le (100/t)^{4k}\,t^{-1}\int_I |q(s)|^2\,ds
$$
for an interval $I$ of length $t\le1$. Divide $I$ into $m=2k+1$ equal intervals and choose on the first half of each a point where the squared value is at most $(2m/t)\int_I |q|^2$. The chordal distances of points $j,l$ are at least $|j-l|t/(\pi m)$. Interpolate $z^k q$ on the unit circle at these points. The sum of absolute Lagrange weights is bounded by $(4\pi m/t)^{2k}/(2k)!\le(6\pi e/t)^{2k}$. Squaring and using $2m(6\pi e)^{4k}\le100^{4k}$ gives the claim.

Fix $g$, let $h\in H(k)$ and $f=1-h$. Then $\int |f(ug)|^2du\ge1$. Use the Weyl integration formula, averaging conjugates of elements of the maximal torus with the normalized Weyl density. For each conjugating element $v$, bound the torus integral by the torus supremum and apply the short-arc inequality in each variable to
$$
        f\left(v\exp(\textstyle\sum_j s_j H_j)v^{-1}g\right).
$$
Take each arc to be $[0,t]$ or $[-t,0]$, with sign chosen to make its first derivative contribution to $\log p$ at $g$ nonnegative. By (4) the density throughout that box is at least $p(g)e^{-B a_G^2 t^2/2}$. Multiply the bound by $p(g)$ and integrate over $g$. Enlarge the chosen box to the sum over all $2^r$ sign choices before changing variables in Haar. This proves $\|1-h\|_{p}^2\ge\eta$ and hence (5).

### Sharp rank-one asymptotic

For the round $SU(2)$ sphere and one tilted link $p_B(g)\propto e^{B\operatorname{Re}(g)}$ in quaternion notation, the exact leading constant at fixed $k$ is
$$
     \lim_{B\to\infty} B^{2k}(1-\|P1\|^2)
       =\frac{k!\,(3)_k^2}{4^k(3/2)_k}.
$$
Here $(a)_j$ is the rising factorial. This proves sharpness of the power of $B$ in (5) at $r=1$, $t=B^{-1/2}$ for this class. The numerical factors in (5) could be improved.

To see this minimize $\|1-h\|_{p_B}^2$ over $h\in H(k)$. Conjugation averaging leaves the minimizer unchanged by uniqueness. The characters through highest weight $k$ span the polynomials of degree at most $k$ in $u=1-\operatorname{Re}(g)$, by the character recurrence. Thus the residual is an arbitrary such polynomial with Haar mean one. Set $T=Bu$, $A_{ij}=\mathbb E_{p_B}T^{i+j}$ and $m_j=\mathbb E_{\rm Haar}T^j$ for $0\le i,j\le k$. The minimum is $(m^tA^{-1}m)^{-1}$. The Haar density is proportional to $\sqrt{u(2-u)}$, giving $m_j=B^j 2^j(3/2)_j/(3)_j$. Under the tilt $T$ tends in moments to the gamma distribution of shape $3/2$ and rate one by dominated convergence. Thus $A$ tends to the positive definite moment matrix $[(3/2)_{i+j}]$. Its determinant is $\prod_{j=0}^k j!(3/2)_j$, by factoring $(3/2)_i$ from row $i$ and using the monic polynomials $(3/2+i)_j$ in $i$. The last cofactor divided by the determinant gives the claimed limit.

### Projection on overlapping families

Fix a family $\mathcal A$ of subsets of the layer indices. At each exterior allow the sum of the subspaces $\operatorname{ran}\prod_{i\in A}P_i$ for $A\in\mathcal A$. Thus a term associated to $A$ has to lie in $H(k_i)$ in every variable $i\in A$ with all others held fixed. All variables outside $A$ are unrestricted. Write $W$ for a pin detector satisfying this restriction on almost every fiber. Let $\omega$ retain each layer $i$ independently with probability $1-\eta_i$ and put
$$
        \theta^2=\Pr\{\exists A\in\mathcal A:\ A\subset\omega\}.
$$
Then
$$
 \boxed{\quad
  \|\mathbb E[W\mid Z]\|_2^2\le\theta^2\|W\|_2^2,\qquad
  |\langle F_n,W\rangle|^2
       \le D^{8+o(1)}\theta^2\|W\|_2^2 .
 \quad}                                                       \tag{6}
$$
Indeed the $P_i$ commute. The projection onto the sum is $I-\prod_{A\in\mathcal A}(I-\prod_{i\in A}P_i)$. Its squared norm on the constant is **exactly** the displayed event probability with retention probabilities $\|P_i1\|^2$, by expanding against the product constant. Monotonicity and (5) give the bound. Apply Cauchy on each fiber, then integrate. For the second estimate use $\langle F_n,W\rangle=\langle M_n,W\rangle$ and the fact that $M_n$ is measurable in $Z$. Centering $W$ afterward is unnecessary and can change the subspace.

This is a conditional, squared-norm version of the erasure idea in [Polyanskiy and Wu, Theorems 2–3](https://arxiv.org/pdf/1806.04195#page=5) and [Abbe and Boix, §1.2](https://arxiv.org/pdf/1806.03227#page=4). The erasures here are an identity for commuting projections. There is no assumption of independent plaquette noise on an underlying planted configuration. Inference bounds averaged over random observed syndromes would not by themselves apply to the Wilson law conditioned at the identity syndrome.

For example, let every term cross all layers of one of polynomially many candidate tubes of length $M\ge cD$, where layer widths stay bounded. The tube choices may overlap as subsets of the fixed independent layers. Take $k=\max(1,\lfloor\alpha\log D\rfloor)$, $B=12\beta\max_i w_i$ and $t^2=k/(B+k)$. Then
$$
 -\log\eta\le r\log2+
 k\left(a_G^2/2+4r\log100+2r\log(1+B/k)\right).
$$
As $\alpha\downarrow0$ the limiting upper bound on $-\log\eta/\log D$ tends to zero. Choose a fixed positive $\alpha$ making it less than $1/2$. Consequently $\theta^2\le |\mathcal A|e^{-M\eta}$ is smaller than every inverse power of $D$. For fixed $k$ the same conclusion holds when $\max w_i\le D^\xi$ for any $\xi<1/(2rk)$, since $M\eta\gtrsim D^{1-2rk\xi}/(\log D)^{2rk}$. In either case the squared projection fraction of $F_n$ onto the whole allowed pin subspace tends to zero, by (6) and the ordered positivity of $B_n$. There is no factor counting individual paths through a tube.

A bounded number of matrix factors per crossing gives a frequency cap proportional to the number of crossings, by adding torus weights. For fundamental $SU(2)$ any odd number of crossings through a layer ensures zero Haar mean there by $g\mapsto-g$. This permits order $\log D$ revisits under the bounded width condition. For groups with trivial center one can impose the nontrivial irreducible projection explicitly. A pair of crossings can already contain a singlet, and arbitrary path recrossings need not satisfy this hypothesis.

### Disconnected compact groups

Let $G_0$ be the identity component and $C_X$ the array of cosets of the measured path products. Add all selected links' component labels to $Z$. In each selected link write $U=g a$ with $g\in G_0$ and $a$ a fixed representative. Passing the representatives through products only conjugates the connected variables by fixed elements of $G$. These conjugations preserve the metric and permute the irreducibles of $G_0$ at the same Casimir. Thus (2) holds on each $C_X$ fiber, with Fourier constants for $G_0$ and the enlarged exterior. The product cosets are determined by that exterior, so conditioning on $C_X$ changes only its prior. In place of (3) the proved estimate is
$$
   \|\mathbb E[F_n\mid X]-\mathbb E[F_n\mid C_X]\|^2
       \le\delta^2 D^{8+o(1)} .
$$
For (4)–(6) use common rotations in $G_0$, fixing the components, and exclude the trivial representation of $G_0$ on each required layer. The same proof applies. The cube calculation has independent Haar variables on their respective cosets for the first five faces after fixing the coarse edge cosets. If the probe restricts irreducibly to $G_0$, the same commutator mean follows by Schur orthogonality on the translated cosets. There is no estimate here for the finite component signal itself.

## 4. A massless control with the signal measured on plaquettes

This tests the information estimates, including the conditional channel, the cube commutator and the stress-like power counting. The comparison model includes a scalar and changes the plaquette action. It is not a Wilson counterexample.

On the periodic $L^4$ torus, $L=RD$ even, take a centered real Gaussian $\phi$ with precision $L^{-2}-\Delta_{\rm lat}$, where $\Delta_{\rm lat}$ is the nearest-neighbor lattice Laplacian. Write $v_L=\mathbb E\phi_0^2$ and $z_x=\phi_x/\sqrt{v_L}$. At all times and all first spatial coordinates, use spatial plaquettes in directions $2,3$ based at even second and third coordinates. They are link-disjoint. Given the scalar let the density of $SU(2)$ links relative to product Haar be
$$
     \prod_x \left(1+\tfrac18 h(z_x)\tau(P_x)\right),\qquad
 h(s)=\cos s-\tfrac14 e^{3/2}\cos(2s)-\tfrac34 e^{-1/2},
 \qquad \tau(P)=\tfrac12\operatorname{Tr}P .
$$
Here $x$ runs over the specified bases. Each factor integrates to one and $|h|<3$. The law is gauge invariant and admits the reflected half-square calculation on pins enlarged to include the scalar on both slices, since the scalar action is nearest-neighbor and all other factors are within a slice. Translation along the first spatial axis is intact.

Condition on $Z$ as before including the scalar everywhere. For a face with $q$ selected links the second derivative of its log factor along a common unit rotation is bounded below by $-[(3/5)+(3/5)^2]q^2$. Thus the estimates of §§2–3 apply for any nominal $\beta\ge1$, including the logarithmic schedule. The Haar limit of the thin cube is unchanged. For the specific gauge-only mark $D^4\tau(P_x)$, however,
$$
  \mathbb E[\tau(P_x)\mid\phi]=h(z_x)/32
$$
because $\int\tau^2=1/4$. For two different bases multiply the conditional means to compute the two-point function. For standard normal variables with correlation $\rho$,
$$
  \mathbb E[h(z)h(z')]=\frac{9e^{-1}}{24}\rho^4+O(\rho^6).
$$
Indeed $\mathbb E[\cos(az)\cos(bz')]=e^{-(a^2+b^2)/2}\cosh(ab\rho)$. The coefficients at degrees zero and two vanish and the fourth coefficient is as displayed.

For completeness the Green function gives, at fixed physical times $0<t<R$ and spatial displacements $x$, with lattice placements converging after division by $D$,
$$
 D^2\mathbb E[\phi_0\phi_{(Dt,Dx)}]\longrightarrow
 \frac1{R^3}\sum_{k\in\mathbb Z^3}
 e^{2\pi i k\cdot x/R}
 \frac{e^{-t E_k}+e^{-(R-t)E_k}}{2 E_k(1-e^{-R E_k})},
 \qquad E_k=\frac{\sqrt{1+4\pi^2|k|^2}}{R}.
$$
Fourier transform in space and sum the two geometric tails of the temporal Green function on the circle. Before the limit the sum is over centered residues and the energy in the exponent is $D\omega_k$ with $2\sinh(\omega_k/2)=(L^{-2}+4\sum_i\sin^2(\pi k_i/L))^{1/2}$. The first denominator $2E_k$ is replaced by $2D\sinh\omega_k$. The lower bound $D\omega_k\ge c E_k$ provides exponential domination at fixed $R,t$. The variance $v_L$ tends to the positive integral $v_\infty$ of $(4\sum_{i=1}^4\sin^2(\pi u_i))^{-1}$ over the centered unit cube, by Riemann sums with a bounded $O(\epsilon^2+L^{-2})$ contribution within radius $\epsilon$ of zero. As $R\to\infty$ the second exponential and periodic corrections contribute $O(R^{-2})$ at fixed $t$. The first term tends to the Fourier integral of $e^{-t|p|}/(2|p|)$, equal to $1/(4\pi^2(t^2+|x|^2))$.

It follows that in mesh then period limits, the two-point function of the rescaled gauge mark is $K(t^2+|x|^2)^{-4}$ with $K=9e^{-1}/[24\cdot32^2(4\pi^2v_\infty)^4]$. Its spatial difference, using one physical unit and $t=n+2$, has
$$
  D_n^{\rm ctl}=2K\left[t^{-8}-(t^2+1)^{-4}\right]
     =8K t^{-10}+O(t^{-12}),\qquad
  D_{n+1}^{\rm ctl}/D_n^{\rm ctl}\longrightarrow1.
$$
Thus the properties proved here can coexist with a power-law gauge reading. The detector in this control is not a stress charge. The enlarged pins and the modified action are essential to the example.

## 5. Remaining estimate

The obstruction to using (6) on a general pin predictor is visible already on the tensor product of two matrix entries. For a unitary representation $\sum_b\pi(g)_{ab}\overline{\pi(g)_{cb}}=\delta_{ac}$. A contracted pair can pass a scalar coefficient determined entirely by other links without any reduction. In terms of (6) the empty set is allowed for this component, giving event probability one. A localized gauge-invariant loop can likewise avoid every prescribed long tube. The spatial difference kills the translation average but leaves spatially varying singlets. Equations (3) and (6) eliminate specific detector spaces. They give no bound on the projection onto their arbitrary joint sum without a bound on the angles between those spaces.

A closed proof on this route still requires a lower bound for the relative loss in the remaining signal, for example $\|F_{n+2}-F_n\|^2/B_n\ge\epsilon>0$ at recurring large separations in the ordered limits of the [prediction test](../status.md#what-the-vacuum-must-predict). A small upper bound on the information from the *restricted* detectors cannot replace it. These calculations are analytic and have not been formalized in Lean.


## Numerical checks

Run `uv run python -B ym/experiments/gtg_information.py` from the repository root with NumPy and mpmath. The [check](../../../ym/experiments/gtg_information.py) computes an overlapping projection by singular value decomposition and the same probability by enumeration, both $0.678107040$. It evaluates the rank-one loss independently using the character Gram matrix $[I_{|i-j|}(B)-I_{i+j+2}(B)]/[I_0(B)-I_2(B)]$ from sine orthogonality with the tilt. At $B=3000$ the scaled losses at $k=1,2,3$ are $1.50125,4.81121,25.83030$ against limits $1.5,4.8,25.71429$. It also checks the scalar coefficient and $t\log(D_n^{\rm ctl}/D_{n+1}^{\rm ctl})=9.99995$ at $t=100000$. These checks use no Monte Carlo data.
