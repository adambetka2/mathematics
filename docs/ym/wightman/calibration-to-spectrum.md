# From the calibrated periodic Wilson law to the external Wightman gap

**Conditional paper argument, 19 December 2026.** This uses the [November submission](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) as an input. The [thermal calibration inequality](thermal-calibration.md) is open. The argument below has not been formalized. It works in the reconstructed Hilbert space of the submission itself. It bypasses the construction of sharp Euclidean point vectors in [positive-time.md](positive-time.md).

## Statement and quantifiers

Fix a matrix gauge group and a run satisfying [Construction.Realizes](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean#L39). Put $a_N=1/D_N$, where $D_N$ is the mesh denominator. The periodic lattice has $R_pD_N$ links per side and bare coefficient $b_{N,p}$. Use its exact Wilson plaquette energy on every auxiliary box, with probability Haar measure. For the unnormalized partition function on a symmetric torus of $L$ links per side define

$$
P_t(b)=81\log Z_{2t}(b)-\log Z_{6t}(b).
$$

Assume one finite $A\in3\mathbb N_{>0}$ satisfies

$$
\liminf_{p\to\infty}\liminf_{N\to\infty}P_{AD_N}(b_{N,p})\le {3\over2000}. \tag{C}
$$

Then on a refinement selected by this run there is only one observable character, and the selected Wightman energy projection satisfies

$$
\boxed{E_H((0,\delta))=0,\qquad
\delta={\log(1900/96)\over 2A}>0.}
$$

This is an existence conclusion for one refinement. Neither coincidence of limits on different refinements nor convergence of all bare trajectories is required. The same proof works with any calibration supplying the two estimates in (1) with a fixed positive rate.

## 1. One refinement with uniform transfer estimates

Choose increasing periods with inner lower limit strictly below $0.00151$, then fix the [run's own refinement](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VolumeLimit.lean#L10) once. At each retained period arbitrarily fine meshes satisfy $P_{AD_N}\le0.00151$. We call these good meshes. Put

$$
a=2/D_N,\qquad t=AD_N,\qquad n=R_pD_N/2,\qquad q=96/1900 .
$$

Here $a$ is the duration of a **pair** of links. The period is divisible by four. Eventually $n\ge3t$ and $t\ge2000$. Let $K$ be the real symmetric one-link transfer operator and $\lambda$ its top eigenvalue. Set $R=K^2/\lambda^2$. The [torus spectrum](../../../ym/lean/ym_mass_gap/torus/spectrum.lean#L367) gives a positive compact transfer operator with a unit top vector $v$. The normalized trace is $Z_*=\operatorname{Tr}R^n=1+\epsilon$. The [pressure and inverse-purity calculation](thermal-calibration.md) gives initial excited trace at most $1/1900$ on side $6t$ links. Apply [all_larger](../../../ym/lean/ym_mass_gap/bending/thermal_steps.lean#L241) with $w^t=q$ to obtain, on the **actual** spatial box, for every eigenvalue after removing one copy of the top,

$$
0\le r_i\le e^{-a\delta},\qquad
\epsilon=\sum_{i>0} r_i^n\le {1\over96}e^{-\delta R_p}. \tag{1}
$$

In particular the top is simple. The small parameter for removing the periodic boundary is the full trace excess including multiplicities.

## 2. Recovering a ground-state matrix element on a periodic lattice

Let $U,V$ be two fixed words of microscopic tokens at separated positive Euclidean times in $(0,w)$, with positive padding at both ends. Use the same physical width $w$ for both. Round the width to $v_N$ two-link steps and the word positions to the grid. The [fixed stencils](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L11) eventually lie strictly inside the slabs.

Define $B_U(x,y)$ by integrating the word times the slab weight over all internal spatial and temporal links with initial and final spatial slices $x,y$ fixed. Use [half the spatial energy](../../../ym/lean/ym_mass_gap/torus/grid.lean#L136) on each end and divide by $\lambda^{2v_N}$. Use the earlier slice as the row. The empty slab gives $R^{v_N}$. At a fixed cutoff all these kernels are bounded by compactness and continuity. Integration over shared slices restores their full action. Changing variables by time reflection inverts temporal links and reverses the endpoints. Haar invariance, the real Wilson weight and the [token identities](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L54) therefore give the adjoint kernel for the reflected conjugate word. Round reflected copies by reflecting the original rounded sites.

For $s\ge0$ choose $k$ with $ka\to s$, using $k=0$ at zero. With $\Theta$ denoting reflection and adjunction, the periodic correlation of $\Theta U$ and $V$ translated by $ka$ is

$$
F_{UV}(k)={\operatorname{Tr}(R^{n-l}H)\over Z_*},
\qquad H=B_U^*R^kB_V,\qquad l=2v_N+k .
$$

Indeed the two inserted slabs occupy opposite sides of the empty interval of length $k$. The rest of the periodic circle contributes $R^{n-l}$. The normalization is exactly that of the original periodic Wilson measure.

For any such kernel $H$ and $2l<n$, write $F=\operatorname{Tr}(R^{n-l}H)/Z_*$ and $G=\operatorname{Tr}(R^{n-2l}H^*H)/Z_*$. Then

$$
|F-\langle v,Hv\rangle|^2\le\epsilon(G-|F|^2)\le\epsilon G . \tag{2}
$$

To see this, take the diagonal entries $h_i$ in a transfer eigenbasis. Cauchy–Schwarz gives
$|Z_*F-h_0|^2\le \epsilon(Z_*G-|h_0|^2)$
using weights $r_i^{n/2}$ and $r_i^{(n-2l)/2}$ on the excited indices. Expand and use $Z_*=1+\epsilon$. This also works for a single slab $H=B_U$.

The $G$ for the pair consists of four inserted words in the same periodic volume. Positive padding leaves distinct sites even where slabs touch. For fixed $s$ and sufficiently large periods the four-copy pattern fits entirely in a period patch after translation. The same is true of the two-copy patterns with $s=0$ and the single words. [Fixed-period convergence](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FiniteVolume.lean#L32) applies to each rounded pattern, followed by [pointwise convergence on the chosen refinement](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean#L20). Thus on sufficiently fine good meshes the needed $G$'s stay bounded as the periods grow. No uniformity in $s$ is used.

For a fixed pair of words, enumerate nonnegative rational separations. At the $i$th stage take a sufficiently large retained period for the first $i$ patterns and their reflected products, then a good mesh making the finitely many fixed-period discrepancies less than $1/i$. The periods may be thinned within the fixed refinement. Equations (1) and (2) give, writing $S$ for the unselected limiting reading,

$$
S(U)=\lim\langle v,B_Uv\rangle,\qquad
S(\Theta U,\tau_s V)=\lim\langle B_Uv,R^k B_Vv\rangle . \tag{3}
$$

Here $\tau_s$ shifts a whole word forward in Euclidean time. In particular $\|B_Uv\|$ and $\|B_Vv\|$ stay bounded, by applying (3) also to the two diagonal pairs at zero. Operator norms need not stay bounded.

## 3. Selection follows from the same estimate

For any separated token word $W$ with times of either sign, enclose it in a padded symmetric slab $(-w,w)$. The preceding calculation works with its initial slice at $-w$ instead of zero. The reflected slab has the adjoint kernel. For a fixed integer $j>2w$ the empty interval between $\Theta W$ and $\tau_j W$ now has limiting duration $j-2w$. At zero interval the two reflected copies are still separated by their padding. Splitting off the top eigenvector in (3) yields

$$
\left| S(\Theta W,\tau_j W)-\big|S(W)\big|^2\right|\le C_W e^{-\delta(j-2w)} .
$$

The constant comes from the fixed zero-interval two-copy moment. Take the mesh and period limits at each fixed $j$ **before** sending $j$ to infinity.

Let $S_\alpha(W)$ be the character reading. The external [two-word train identity](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Phases.lean#L43) gives the limit $\int |S_\alpha(W)|^2\,d\nu(\alpha)$. By [mixture, continuity and full support](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L118),

$$
\int |S_\alpha(W)-S(W)|^2\,d\nu(\alpha)=0
\quad\Longrightarrow\quad
S_\alpha(W)=S(W)\quad\text{for every }\alpha .
$$

This holds separately for every $W$, with no intersection of uncountably many almost-sure events. The signatures separate characters, so the character space of this refinement is a singleton. In particular all separated data in (3) are selected-phase data. This does not claim uniqueness across different thermodynamic subsequences.

## 4. A Laplace representation across a cut

For each positive-time pair $U,V$, at each good lattice in (3) push the mixed spectral measure of $R$ between $B_Uv$ and $B_Vv$ forward by $r\mapsto x=r^{1/a}$. The resulting complex measure has variation bounded by $\|B_Uv\|\|B_Vv\|$ and support in the fixed compact set

$$
K_\delta=[0,e^{-\delta}]\cup\{1\}.
$$

By weak-star compactness on this compact metric space pass to a subsequence with limit $\mu_{UV}$. For each positive rational $s$, $x^{ka}\to x^s$ uniformly on $[0,1]$ as $ka\to s$. Thus (3) and continuity at separated positions give

$$
S(\Theta U,\tau_s V)=\int_{K_\delta}x^s\,d\mu_{UV}(x)\qquad(s>0). \tag{4}
$$

The atom at zero, if present, makes no contribution for positive $s$. We never take the limit of unsmeared coincident fields.

Fix spatial coordinates and a field list split into two nonempty consecutive groups. Choose strictly increasing heights $\eta$ with the first group negative and the second positive. Denote by $e$ the indicator vector of the second group. These Euclidean data can be written as $\Theta U,V$ by [surjectivity onto labels](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L118) and the [microscopic adjoint involution](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L61). Let $W(z)$ be the selected analytic wave in the time variables. By the Euclidean evaluation identity and (4),

$$
W(i\eta+iz e)=\int_{K_\delta} x^z\,d\mu_{UV}(x),\qquad \operatorname{Re} z>0 .
$$

Indeed both sides are holomorphic there and agree for positive real $z$. Take $z=b-iu$ with $b>0$. The right side has only real-time frequencies $E=-\log x$ in $\{0\}\cup[\delta,\infty)$ for the convention $e^{iuE}$.

## 5. From the interior of the tube to all Wightman words

Choose any smooth $\varphi$ compactly supported in $(0,\delta)$ and a Schwartz function $g$ with $\int g(u)e^{iuE}\,du=\varphi(E)$. Equation (4) continued as above gives

$$
\int_{\mathbb R} g(u) W(i\eta+ib e+u e)\,du=0 .
$$

One can take $b\downarrow0$ by the [uniform bound on each ordered slice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L119). That bound applies independently of the real parts and spatial positions, and is locally uniform in the heights away from collisions. It also makes
$J(z)=\int g(u)W(z+ue)\,du$
holomorphic on the entire connected tube of strictly ordered imaginary times. The tube is invariant under the real shifts $ue$. Since $J(i\eta)=0$ on an open set of imaginary heights, successive one-variable identity theorems on a small box and then analytic continuation give $J=0$ throughout the tube. This holds for every fixed spatial configuration.

For any joint Schwartz test $f$, let $d$ translate only the second group in the real time coordinate, and define

$$
f_g(y)=\int g(u)f(y-ud)\,du .
$$

It is Schwartz since the translation seminorms grow at most polynomially in $u$. At each strictly positive height scale $r$, multiply the identity $J=0$ by $f$ and integrate in all real variables. Fubini and the substitution $y=x+ud$ give

$$
0=\int W(y+i r\eta) f_g(y)\,dy .
$$

In this formula only time coordinates are complexified. Now apply the [joint tempered boundary law](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L129) to the **single fixed test** $f_g$. This gives $\mathcal W(f_g)=0$. This order avoids any need for uniform domination as $r\downarrow0$.

Take a tensor test for a smeared word state $\psi$ paired with itself, using the reversed adjointed word on the left. The continuous linear boundary functional commutes with the Schwartz integral defining $f_g$. The tensor identity, adjoint identity, translation covariance and vacuum invariance in [W0–W2](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Wightman.lean#L226) now give

$$
0=\int g(u)\langle\psi,U(u)\psi\rangle\,du
 =\int \varphi(E)\,d\rho_\psi(E) .
$$

Time is the last coordinate of the external system. Its pure translations send each test to $f(x-u e_{\rm time})$, matching the sign above. For nonnegative $\varphi$ exhausting compact subintervals this shows $\rho_\psi((0,\delta))=0$. The empty word already has energy zero. A spectral projection killing every word kills their dense span and hence the whole Hilbert space, as in [projection_zero](../../../ym/lean/wightman/wightman_gap.lean#L61).

The [centered trace test](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L177) excludes a vacuum-only theory. More explicitly, if there were only zero energy, the forward cone would force zero momentum, so W0 would make the entire space the vacuum line. Centering would then make every smeared centered trace zero. By [faithfulness](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Wightman.lean#L116) the corresponding physical label would be zero. The phase wave is multilinear in these physical labels. Its Euclidean two-point value at times $(-s/2,s/2)$ would therefore be zero for every $s>0$, contradicting the strictly positive scaled limit in the trace test. Thus positive spectral weight exists at finite energy. Taking the infimum of the positive spectral support gives a finite sharp edge $m\ge\delta$. Every interval $[m,m+\varepsilon)$ with $\varepsilon>0$ has nonzero spectral projection, without assuming an isolated eigenstate.

## What this establishes and what remains

Under (C) and the supplied external construction the argument gives an open excluded energy interval on the same nontrivial selected theory. It needs no independent decay estimate for each observable and no separate uniqueness hypothesis for the selected refinement. The phase conclusion uses the trace excess in (1). A bound on the largest excited eigenratio alone would not justify (2).

To apply this to every group requires (C) on an appropriate run for every required presentation, with $A$ allowed to depend on the group. The result is a paper implication, subject to independent review. It does not certify the imported continuum construction, prove (C), or identify the external field and coefficient tables with the additional prescriptions of the repository's [Final.Problem](../../../ym/lean/ym_mass_gap/shared/target.lean#L30). See the [interface comparison](../wightman.md) for the latter distinction.
