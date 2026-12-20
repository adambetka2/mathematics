# Matching the November Wilson construction to thermal calibration

Paper calculation, 19 December 2026. This is a conditional spectral argument for the external theory. The pressure estimate in (1) is open. No construction has been recompiled or independently certified here.

[Positive-time vectors](positive-time.md) · [Definition comparison](../wightman.md) · [Thermal ladder](../boxes.md) · [Original submission](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317)

## The comparison to try first

Fix one connected compact simple group with its faithful unitary matrix realization of dimension $d$. Take the [published matched run](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/PublishedLattice.lean) for that realization. Its lattice spacing is $D_N^{-1}$ and its full torus has $R_pD_N$ links per side. Write $b_{N,p}$ for its bare coupling. Let $Z_L(b)$ be the unnormalized partition function on the symmetric four-torus of side **L links**, with probability Haar measure. Put

$$
P_t(b)=81\log Z_{2t}(b)-\log Z_{6t}(b),\qquad c=3/2000 .
$$

The following sufficient condition uses one fixed physical length $2A$, with $A$ any positive integer divisible by three.

$$
\boxed{\quad \exists A\in 3\mathbb N_{>0},\quad
\liminf_{p\to\infty}\liminf_{N\to\infty} P_{A D_N}(b_{N,p})\le c .\quad} \tag{1}
$$

Both auxiliary boxes use the **same** coupling from the main run at $(N,p)$. Their sides in physical units are $2A$ and $6A$. Neither auxiliary volume needs to be a member of the run's sequence of periods. The order of lower limits is essential. Condition (1) gives a sequence of periods with arbitrarily fine successful cutoffs within each one, allowing a little slack at the threshold. A single arbitrary diagonal would not justify convergence of the local insertions.

Subject to the positive-time identification detailed below, (1) implies for the refinement of that period sequence

$$
\boxed{\qquad m\ \ge\ \frac{\log(1900/96)}{2A}
       =\frac{2.98526097\ldots}{2A} .\qquad} \tag{2}
$$

This constant comes from using the project's stronger one-step thermal estimate. It is conservative. It applies only after the finite-volume test succeeds. No value of $A$ has been established.

## 1. The action can be matched exactly

Use the [external Wilson energy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonLattice.lean#L25) in the [local torus definition](../../../ym/lean/ym_mass_gap/torus/grid.lean#L51). With $U$ already in the chosen representation,

$$
f(U)=1-\frac{\operatorname{Re}\operatorname{Tr}U}{d}
     =\frac{\|U-I\|_F^2}{2d},\quad E=b f,\quad E_{\rm link}=0 .
$$

The local sum over ordered directions divided by two equals the external sum over $i<j$. Diagonal terms vanish and opposite orientations give equal real traces. Haar probability and the exponential weight then coincide under the site relabeling. The two-link convention enters only through the [local box lengths](../../../ym/lean/ym_mass_gap/torus/box.lean#L107).

The default [adjoint calibration](../../../ym/lean/ym_mass_gap/final/boxes.lean#L124) cannot be substituted verbatim. On a nonidentity central element the adjoint cost is zero while the faithful cost is positive. We can apply the [general size criterion](../../../ym/lean/ym_mass_gap/torus/gauge.lean#L679) to the correct action instead. Indeed for any represented Lie algebra matrix $X$,

$$
\|UXU^*-X\|_F\le 2\|U-I\|_F\|X\|_F .
$$

Thus $\|\operatorname{Ad}_U-I\|_{\rm op}^2\le 8d f(U)$ in the induced metric. Any other fixed Lie algebra coordinates change the constant by norm equivalence. Conversely $\|\exp X-I\|_F\le\|X\|_F$ for skew-Hermitian $X$ by integrating $\exp(sX)X$. This supplies the quadratic upper bound in the chart. These arguments use the usual Lie identification of the chosen matrix presentation. They avoid a universality assumption between different lattice actions.

## 2. A ladder on the actual mesh sequence

The [cutoff schedule](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CutoffTrajectory.lean#L28) has $D_0=1$, $D_{N+1}=L_ND_N$, with odd integers $L_N\ge3$, and $4\mid R_p$. We do not need $D_N=3^N$. Put $t_N=A D_N$. Then the physical time per two-link step is $2/D_N$ and the block duration is $2A$. The main torus has $n=R_pD_N/2$ steps and $n\ge3t_N$ as soon as $R_p\ge6A$.

Here is the useful extension of the tripling reserve. At a fixed coupling let $X_t$ denote the log of the top-normalized transfer trace at spatial side $6t$ links and duration $2t$ links. Write $Y_t=e^{X_t}-1$. The [symmetric pressure estimate](../../../ym/lean/ym_mass_gap/thermal_bridge/pressure.lean#L51) and [inverse purity bound](../../../ym/lean/ym_mass_gap/thermal_bridge/defect.lean#L33) give

$$
X_t\le\Psi_t\le 2P_t/3,\quad
2Y_t\le(e^{\Psi_t}-1)(1+Y_t^2),\quad
\Psi_t=2\log Z_{(6t)^3\times2t}-\log Z_{(6t)^3\times4t}.
$$

For $P_t\le0.00151$, first $Y_t\le e^{2(0.00151)/3}-1<0.00102$, then $Y_t<0.00102(1+0.00102^2)/2<1/1900$. This explains the slack in (1).

Set $q=96/1900$, $w=q^{1/t}$. For $t\ge2000$ we have $Y_t\le w^t/96$. Apply [propagate and all_larger](../../../ym/lean/ym_mass_gap/bending/thermal_steps.lean#L232) at this value of $w$ to get

$$
Y_m\le\frac{q^{m/t}}{96}\quad(m\ge t),\qquad
r_i\le w,\quad \sum_{i>0} r_i^n\le\frac{q^{n/t}}{96}\quad(n\ge3t).
$$

Here $r_i$ are the excited ratios for two-link time evolution on the spatial cube of side $2n$ links. For **every** $s$ divisible by three with $s\ge3t$, use $m=s/3$ and $X_m\le Y_m\le 1/1900$. The project's [symmetric estimate from the seed](../../../ym/lean/ym_mass_gap/thermal_bridge/pressure.lean#L102) now yields

$$
P_t(b)\le0.00151\quad\Longrightarrow\quad P_s(b)\le1/2000 . \tag{3}
$$

In particular the reserve holds for $s=t_{N+1}$, regardless of the increasing block factors. This step keeps $b$ fixed. The change to $b_{N+1,p}$ is a separate dynamical question.

Define $B(t)=\inf\{b\ge0:P_t(b)\ge c\}$. It is positive and finite by continuity, $P_t(0)=0$, and the [fixed-box weak-coupling bound](../../../ym/lean/ym_mass_gap/torus/weak.lean#L498) applied at that integer size. At every $0\le b\le B(t)$ the pressure is at most $c$. Applying (3) on the entire interval proves $B(t_{N+1})>B(t_N)$ for all sufficiently large $N$. This is a calibration ladder directly on the external mesh sequence. Monotonicity of pressure in $b$ was never invoked.

In fact the existence of a bounded physical pressure crossing along the ordered subsequences is equivalent to the existence of some $A$ in (1). Given passing boxes with $t\le H D_N$, choose $A\ge 3H$ divisible by three and apply (3). The initial $t$ eventually exceeds 2000 since $b_{N,p}\to\infty$ uniformly and every fixed box eventually fails. The reverse implication uses the small slack as above and one application of (3) if needed. The same argument starting from $\Psi_t\le 10^{-3}$ uses the purity estimate directly. Thus fixing $A$ loses no qualitative freedom for this test.

## 3. What the actual running estimate buys

The [microscopic field data](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L13) give $b_{N,p}/\log D_N\to\sigma>0$ uniformly in $p$, with

$$
\sigma=\frac{11 C_{\rm tr}}{24\pi^2},\qquad
C_{\rm tr}=\frac1{\dim\mathfrak g}\sum_{a,b}\|[E_a,E_b]\|_{\rm tr}^2,
\quad \langle X,Y\rangle_{\rm tr}=-\operatorname{Re}\operatorname{Tr}(XY)/d .
$$

The basis is orthonormal in this last metric. For fundamental $SU(d)$ the value is $C_{\rm tr}=2d^2$. Indeed the trace of the adjoint product on traceless matrices is $2d\operatorname{Tr}(XY)$, by expanding the commutators as left minus right multiplication and taking the trace on all matrices, where the omitted scalar direction contributes zero. Thus $\sigma=11d^2/(12\pi^2)$ in this Wilson normalization.

Looking into the [selected history](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L211), the [bare endpoint](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Source/Construction.lean#L38) and the [shooting estimate](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Shoot/Race.lean#L19) gives a more precise comparison. Keep one final $(N,p)$ fixed. Write $\beta^{N,p}_j$ for its intermediate coupling at level $j$, with $\beta^{N,p}_0=\bar b$ and $\beta^{N,p}_N=b_{N,p}$. Then

$$
e_j^{N,p}=\beta^{N,p}_{j+1}-\beta^{N,p}_j-\sigma\log L_j,\qquad
|e_j^{N,p}|\le d_j,\qquad
d_j\le\frac{\log L_j}{J_{j+1}^2},\quad J_j\to\infty .
$$

The last estimate is the [calendar drift constraint](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L105). Hence

$$
b_{N,p}=\bar b+\sigma\log D_N+\sum_{j<N}e_j^{N,p},
\qquad \sum_{j<N}d_j=o(\log D_N).
$$

There is no bounded cumulative error in this estimate. The intermediate $\beta^{N,p}_j$ need not equal the bare coupling of a different run ending at $j$. The coarse measure contains additional interactions and a vacuum term even though its integral is preserved by the exact blocking map. The partition identity at a given period supplies no automatic subtraction between two auxiliary volumes at common bare coupling.

For $B_j=B(A D_j)$ the exact comparison is

$$
B_N-b_{N,p}
=B_0-\bar b+\sum_{j<N}
\left[B_{j+1}-B_j-\sigma\log L_j-e_j^{N,p}\right]. \tag{4}
$$

A nonnegative right side on cofinally many meshes in each of an increasing sequence of periods suffices. The two sides of the comparison can have identical leading slopes and differ by an unbounded amount, for example $\sqrt{\log D_N}$. A fixed change $A\mapsto 3^k A$ adds only a constant to the logarithmic leading term. A better-than-physical leading slope for the first crossings would force arbitrarily short passing times, inconsistent with a finite excitation in a fixed selected refinement. See the [earlier scale obstruction](positive-time.md#a-consistency-check-on-how-fast-the-crossing-can-move). The same proof applies to this pressure by the implication from $P_t$ to $\Psi_t$.

### Why test the actual endpoint first

If (4) succeeds, then $B_N$ is unbounded, and **every fixed finite coupling** must pass at some size for this action. This follows by testing any smaller coupling at the same first-crossing rung. A failure at even one intermediate coupling could therefore defeat that strategy. Condition (1) only tests the actual endpoints. There is no requirement to prove that all weaker couplings pass.

There is an exact signed version of the remaining estimate. Write $u_L(b)$ for the mean normalized real plaquette trace averaged over the $6L^4$ plaquettes. Differentiating the finite Haar integrals, for $L=2t$,

$$
P'_t(b)=486L^4\big[u_L(b)-u_{3L}(b)\big],\qquad
P_t(b)=486L^4\int_0^b [u_L(x)-u_{3L}(x)]\,dx . \tag{5}
$$

The volume terms cancel. No absolute value is required inside the integral. The target in (1) is the corresponding ordered lower limit of this expression with $L=2A D_N$ and upper endpoint $b_{N,p}$. An independent bound is still needed. Normalized separated correlation limits do not by themselves give the needed integrated finite-size correction for all intermediate $x$.

## 4. Passing the test to the reconstructed spectrum

The [direct spectral argument](calibration-to-spectrum.md) gives a second derivation of (2) using the joint Wightman boundary law. It also proves uniqueness of the observable character on the chosen refinement under (1). The argument below uses positive-time vectors instead.

This argument uses the external hierarchy directly. It does not construct an instance of every additional local reference and operator-product requirement.

Take an increasing sequence of periods with inner lower limit below $0.00151$, then use [the run's own refinement](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean#L39). At each such period there are arbitrarily fine successful meshes. For them the preceding ratio estimate reads

$$
r_i^{t_N}\le q,\qquad
\epsilon=\sum_{i>0}r_i^n\le\frac1{96}q^{R_p/(2A)} .
$$

For a fixed positive-time word with distinct ordered times use a padded slab $B$ and the normalized positive two-link transfer operator $R$. Rounding the word and slab to even link intervals leaves all fixed physical separations unchanged in the limit. The [external reflection and translation laws](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L54) identify the reflected insertion with $B^*$. At separation $j t_N$ set $H_j=B^*R^{jt_N}B$, let $v$ be the slab width in two-link steps and put

$$
F_j=\frac{\operatorname{Tr}(R^{n-2v-jt_N}H_j)}{1+\epsilon},
\qquad a_j=\langle 0,H_j0\rangle .
$$

For fixed $j$, $2(2v+jt_N)\le n$ eventually. The [periodic trace estimate](../../quantum/periodic-limit.md) gives
$|F_j-a_j|^2\le\epsilon G_j$ with
$G_j=\operatorname{Tr}(R^{n-2(2v+jt_N)}H_j^*H_j)/(1+\epsilon)$.
The padding makes this a separated four-copy moment. Thus [fixed-period convergence](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FiniteVolume.lean#L32) followed by [pointwise convergence on the refinement](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean#L20) bounds $G_j$ for each fixed $j$. No operator norm bound uniform in cutoff or time is required. In the actual transfer eigenbasis,

$$
a_j-a_{j+1}=\sum_{i>0}|\langle i,B0\rangle|^2
(r_i^{t_N})^j(1-r_i^{t_N}) .
$$

Consequently the limiting unselected differences satisfy $0\le F_j-F_{j+1}\le q^j(F_0-F_1)$, where here $F_j$ denotes the limiting correlation. Using [phase reconstruction](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L105) and the [full-support mixture](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L118) these differences are phase averages of

$$
f_j(\alpha)=\int e^{-2AjE}(1-e^{-2AE})\,d\rho_{\alpha}(E).
$$

If the selected phase had weight in $0<E<-\log q/(2A)$ for this vector, some compact band inside it would have positive weight. Its contribution makes $q^{-j}f_j$ unbounded. To justify passage from one phase to the average, the nonnegative sequence $q^{-j} f_j(\alpha)$ is log-convex by Cauchy–Schwarz. Unboundedness at the selected phase gives two consecutive terms with strict growth and a positive first term. By continuity this ratio is bounded below by $1+\eta$ and the first term bounded away from zero in an open neighborhood. Log-convexity propagates that growth throughout the neighborhood. Full support then contradicts the uniform integral bound. This proves exclusion for each such vector. The [positive-time argument](positive-time.md) supplies the paper justification of totality by Gaussian regularization, continuation and cyclicity. Identifying those vectors and the padded lattice kernels is still analytical work to audit before formalization. The [selected centered trace](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L177) gives the nontriviality check.

## Decision

The matrix energy and the physical lengths can be aligned. Equation (3) removes the restriction to factors of three. Equation (4) exhibits the signed drift that the first-crossing comparison would have to control. Neither the published running estimate nor the partition conservation identity supplies (1). The strongest decision point is to derive an upper bound on the same-coupling finite-size correction (5), or another independent bound implying (1). This is an infrared research problem. The failed inference is from the existence of the normalized continuum correlations to small thermal pressure at some finite physical length.
