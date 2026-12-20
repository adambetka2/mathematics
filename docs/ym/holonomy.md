# Can a smooth patch of the Wilson vacuum carry a slow signal?

[Lean entry point](../../ym/lean/ym_mass_gap/holonomy.lean) · [Unfolded statements](../../ym/lean/ym_mass_gap/holonomy/statement_audit.lean) · [Physical target](../../ym/lean/wightman/physical_decay.lean#L23)

**A signal confined to uniformly smooth spatial slices loses its correlation with every other time slice.** This holds in the unmodified four-dimensional fundamental $SU(2)$ Wilson measure. It applies even to the best joint measurement of the other times, and even after normalization by both standard deviations.

There is a distinction here between paying to forbid fluctuations and paying to keep an excitation alive. We can make the first cost diverge. The second is the open problem.

## What we proved

Use the periodic $L^3\times T$ lattice, $L\ge D$, $T\ge2$, and write $u_p=\tfrac12\operatorname{ReTr}U_p$. The weight relative to normalized product Haar measure is proportional to $\exp(\beta\sum_p u_p)$. We take $D$ strictly increasing and assume

$$
\frac{\beta}{\log D}\longrightarrow \sigma=\frac{11}{3\pi^2}.
$$

Here $D$ is the number of links per physical unit. This is the [running convention](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L10-L18) in the fundamental representation. The three $i\sigma_j$ Pauli generators are orthonormal in $-\operatorname{ReTr}(XY)/2$. The [matrix calculation](../../ym/lean/ym_mass_gap/holonomy/calibration.lean) gives Casimir 8 in this convention. The running law itself is an input.

Fix a time $t$ and count only spatial squares in the 01 orientation on that slice. Let $N$ count those with $|u_p-u_*|<\delta$, for any prescribed half-trace $u_*$ and fixed $\delta>0$. Set $K=D^{1/50}$. For any fixed $d>0$ the [joint result](../../ym/lean/ym_mass_gap/holonomy/bulk.lean#L163) is

$$
\Pr\!\left[\frac1{6L^3T}\sum_p u_p\le1-d\ \text{or}\ N\le K\right]\longrightarrow0.
$$

In particular the average approaches $+1$ while more than $K$ squares can lie arbitrarily close to $-1$. The tolerance must be chosen before taking the limit. The theorem gives a lower bound on the count. It allows a vanishing fraction. Even the choice $K=D^{1/50}$ only reaches ten at $D=10^{50}$. This statement concerns raw elementary plaquettes. Smoothing at a fixed positive physical flow time is a different operation, as in [Lüscher's Wilson flow](https://arxiv.org/abs/1006.4518).

**Time dependence.** Write $A=\{N\le K\}$. For sufficiently fine meshes, let $F$ vanish off $A$, and let $G$ use only links based at times other than $t$. Both can be any bounded measurable real functions with bounds depending on the mesh. We [prove](../../ym/lean/ym_mass_gap/holonomy/correlation.lean#L176)

$$
\operatorname{Cov}(F,G)^2\le e^{-K}\operatorname{Var}(F)\operatorname{Var}(G).
$$

The [positive-plaquette corollary](../../ym/lean/ym_mass_gap/holonomy.lean#L34) just requires $F$ to vanish whenever one selected square has negative trace. It follows by taking $u_*=-1$ and $\delta=1$. The restriction is on the signal, while the probability law is still Wilson's.

**A consequence for a measured pair.** Take any bounded real observable $X$ on this slice and an exterior observable $G$. Split $X$ into $X\mathbf 1_A$ and $X\mathbf 1_{A^c}$. Linearity of covariance and the preceding theorem give
$$
\left|\operatorname{Cov}(X,G)-\operatorname{Cov}(X\mathbf 1_{A^c},G)\right|
\le e^{-K/2}\sqrt{\mathbb E[X^2]\operatorname{Var}(G)}.
$$
This corollary is on paper. At fixed physical separation the error vanishes even for polynomially growing second moments. Thus in any such comparison, an order-one correlation must already be accounted for on the rough configurations. The bound is absolute. A comparison of two *tiny* correlations at increasing separation still needs relative control and the right order of limits. We have not shown that the continuum construction supplies the stated growth bound for its renormalized insertions.

If neither insertion touches the chosen time slice, the weighted inequality below applies directly with $H=|XG|$. Thus $|\mathbb E[\mathbf 1_A XG]|\le e^{-K}\mathbb E|XG|$, with no growth restriction. The [local support condition](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L12-L22) motivates using a slice strictly between separated insertions. For a signed stress pair $\mathbb E|XG|$ can be much larger than $|\mathbb E[XG]|$. Replacing one by the other would assume away the cancellation we need to understand.

**What if the signal is only partly localized there?** Drop the support assumption. Normalize $\mathbb E F^2=\mathbb E G^2=1$. A [second inequality](../../ym/lean/ym_mass_gap/holonomy/slow.lean#L69) gives

$$
\mathbb E[\mathbf 1_A F^2]\le 4(1-\mathbb E[FG])+2e^{-K}.
$$

Consequently any signal that persists across a time step keeps asymptotically all its squared norm on slices containing many large rotations. This includes the case where the correlation loss is $O(1/D)$, as one expects for a finite physical decay rate over a step of size $1/D$. The estimate also allows a loss of $o(1/D)$. That last possibility is precisely why this argument cannot decide a mass gap.

## How a local rotation gives a time estimate

1. **Split the rotation four ways.** If the initial plaquette is $P$ and the desired one is $Y$, choose a unit quaternion $z$ with $z^2=YP^{-1}$. Normalize $1+z$ and $1-z$ to obtain $r,s$ with respective lengths before normalization $a,b$. Then
   $$
   r^4=s^4=YP^{-1},\qquad ar+bs=2,\qquad 2\le a+b\le\sqrt8.
   $$
   The [root lemma](../../ym/lean/ym_mass_gap/holonomy/roots.lean) covers a zero weight too. Insert the same root on each oriented edge, conjugating by the original path prefix. The four factors collect on the left of $P$.

2. **Control the cost on every exterior field.** Each of the at most 20 surrounding faces shares only one changed edge for $L\ge3$, $T\ge2$. Its average new half-trace, weighted by $a,b$, is $2/(a+b)$ times its old one. The central face loses at most 2. Thus at least one exact move costs at most
   $$
   [2+20(1-1/\sqrt2)]\beta \simeq 7.85786438\,\beta .
   $$
   This numerical bound is the paper estimate. The [Lean proof](../../ym/lean/ym_mass_gap/holonomy/energy.lean#L116) allows a finite approximation and proves the working bound $8\beta$. Compactness supplies a fixed [finite set](../../ym/lean/ym_mass_gap/holonomy/net.lean) of $M_\delta$ translations. We sum over it. A field-dependent best rotation alone would give no Haar change-of-variables argument.

3. **Keep the exterior arbitrary.** For any finite set $S$ of 01 faces let $N_S$ be its hit count. For every nonnegative integrable $H$ unchanged by editing the boundary links of the selected faces, [the weighted inequality](../../ym/lean/ym_mass_gap/holonomy/tail.lean#L53) is
   $$
   \mathbb E[H\mathbf 1_{\{N_S\le k\}}]
   \le \exp\left(k-\frac{|S| e^{-8\beta}}{42M_\delta}\right)\mathbb E H.
   $$
   To see the factor 42, give a hit the weight $e^{-1}\le1/2$. Remove the selected face and its neighbours, at most 21 faces. The Haar average over the fixed changes recovers at least $e^{-8\beta}/(2M_\delta)$ of the remaining weighted integral as a loss. Iterate. No plaquette independence enters. On one slice $|S|=L^3$, and $3-8\sigma\simeq0.027912>1/50$. This is an asymptotic guarantee with no practical threshold for $D$ supplied by the compactness proof.

4. **Center the measurements.** The previous inequality applies to $H=Q^2$ for every exterior $Q$. On the support of $F$, $2FQ-F^2\le Q^2$. Off it the left side vanishes. Optimize with $Q=a(G-\mathbb E G)+\mathbb E F$ to obtain the covariance inequality. For unrestricted $F$, integrate $F^2\le2(F-G)^2+2G^2$ on $A$.

5. **Check average flatness independently.** A fixed identity neighbourhood on each link ensures every half-trace exceeds $1-d/2$. If the neighbourhood has Haar mass $v>0$, its entropy penalty is $-4L^3T\log v$. The action gain against configurations of mean at most $1-d$ is $3\beta d L^3T$. The latter wins for large $\beta$. This proves the average statement separately, then the union bound gives simultaneous control.

## Two ways of mistaking a vacuum effect for mass

**Changing the allowed configurations.** Let $Z_+$ use the same normalized Haar measure and the same coupling as $Z$, with every elementary plaquette constrained to nonnegative half-trace. The [partition estimates](../../ym/lean/ym_mass_gap/holonomy/restriction.lean#L95) give, uniformly in $T\ge2$,

$$
\frac{\log Z-\log Z_+}{T}\ge D^{1/50},
\qquad
\frac{\log Z-\log Z_+}{\beta L^3 T}\longrightarrow0.
$$

The first estimate uses all $L^3T$ squares in one orientation. For the second, the identity neighbourhood used above is allowed even with all six orientations constrained. This compares two bare partition functions. A common shift of all energies changes a partition function while preserving energy differences. Neither bound determines what happens to the first excitation above the respective vacua. [Fingberg, Heller and Mitrjushkin](https://arxiv.org/abs/hep-lat/9407011) reported numerical evidence for continuum universality of a positive plaquette model. Our inequalities do not prove universality or contradict that observation.

**Counting stationary sectors.** There is another problem with absolute thermal tests. The earlier local finite-group note `wightman/shift-finite-group.md` treats fixed sufficiently large coupling on paper. Our [Lean count](../../ym/lean/ym_mass_gap/holonomy/classification.lean) works on every finite quotient of the four-dimensional translation lattice. Its elementary partition estimate uses the stronger scaling $Vq\to0$, with $V$ the number of sites and $q$ the relative Boltzmann weight of a negative sign plaquette.

An independent $\mathbb Z_2$ gauge field has $2^{V+3}$ flat link assignments. There are four winding signs and one constant gauge redundancy. The normalized log partition function has the form
$$
\log Z_{\rm sign}=(3-3V)\log 2+e,\qquad 0\le e\le 6Vq .
$$
Every [original-field moment](../../ym/lean/ym_mass_gap/holonomy/product.lean#L64) is unchanged by the product. The log inverse purity picks up $3\log 2+o(1)$, forcing [failure of every bounded physical thermal budget](../../ym/lean/ym_mass_gap/holonomy/running.lean#L49). In contrast the sign factor cancels asymptotically in equal-volume partition ratios. We checked [preservation of the nested shifted test](../../ym/lean/ym_mass_gap/holonomy/seam.lean#L76) for bounded base ratios on such grids. Identifying a specific slab implementation with the skew quotient is a separate step.

One realization on paper is $\operatorname{diag}(U,\varepsilon I_{24})$ with $U\in SU(2)$ and $\varepsilon=\pm1$. At bare coupling $13\beta$ the normalized trace action splits into the fundamental Wilson action and cost $24\beta$ for a negative sign plaquette. Thus $D^4q\to0$ at the slope above. The Lie algebra is simple while the group is disconnected. The [pinned predicate](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Geometry.lean#L36-L48) tests the Lie algebra. Lean proves the scalar splitting and the product action estimates. We have not constructed a full continuum realization for this group. No such added factor occurs in the connected $SU(2)$ result.

## Implication for the research programme

The test that failed is the extrapolation from small average curvature to simultaneous control of every microscopic face in a physical slice. The conclusion also applies if the slice has at most $D^{1/50}$ exceptions of the specified kind. Results about fixed finite sets of links (see the local `wightman/gtg-cleaning.md`), conditional [wall estimates](walls.md) on smaller sets, and smoothed fields can still hold. A hypothesis on an entire raw slice needs its own probability estimate.

The crucial remaining distinction is between the *presence* of these rotations and the *time memory* of collective, gauge-invariant patterns on typical configurations. Measuring curvature, its fluctuation cost, or the number of available lifts alone does not provide that comparison. For example, the existing stress-pair target (`FiniteDrops` in the local `wightman/shift_stress.lean`) asks for a recurring fixed fractional loss over a fixed physical separation on the same realizing run. Our bounds give no such loss for a general stress insertion. They do not establish [positive physical decay](../../ym/lean/wightman/physical_decay.lean#L23), a continuum Yang–Mills construction, or a mechanism for gravity.

## Reproduction

Run from the root of the local checkout.

~~~sh
checks/run.sh ym_mass_gap.holonomy ym/lean/ym_mass_gap/holonomy
uv run python ym/experiments/holonomy.py
~~~

The [independent numerical check](../../ym/experiments/holonomy.py) computes binary incidence ranks and uses explicit $2\times2$ matrices for the four rotations. It tests the local construction. It samples no Wilson histories.
