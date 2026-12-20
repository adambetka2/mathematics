# Angular calibration on opposite slices

**Conditional result.** A bound on the opposite-slice score would give a gap of at least $\log(5)/(2L)$ in a matched hierarchy at physical separation $L$. The [shifted-boundary theorem](../../../ym/lean/wightman/opposite_realizes.lean) works on the pinned construction interface. It needs a realization witness, the macroscopic estimate and local identification of the insertions. The finite SU(2) estimates below cover every finite coupling. Their smallness on the refining family remains open. The [periodic trace theorem](../../../ym/lean/wightman/opposite_transfer.lean) uses two different matching hypotheses and also gives phase selection.

[Microscopic resolution](opposite-bounds.md) · [Other macroscopic bounds](macroscopic.md) · [Continuum comparison](calibration-to-spectrum.md) · [Lean statement audit](../../../ym/lean/ym_mass_gap/opposite/statement_audit.lean)

## What has to be small

On the periodic $(6t)^3\times 2t$ lattice let $X,Y$ be the spatial links at times $0,t$. Fix one finite continuous partition of unity $M$ on SU(2). Use its product $N$ over the $d=3(6t)^3$ spatial links to measure each slice. The two distributions of interest are
$$
p_{ij}=\mathbb E[N_i(X)N_j(Y)],\qquad q_{ij}=\mathbb E[N_i(X)]\mathbb E[N_j(Y)] .
$$
We compare the laws by reading $Y$ first and then revealing the links of $X$ in some order. At a prefix $i$ (including the outcome on $Y$), write $U_i$ for the partial product of near masks and $V_i$ for the far mask. Put
$$
F_i=U_i V_i,\quad G_i=U_i\,\mathbb E[V_i],\quad
P_i=\mathbb E[F_i],\quad Q_i=\mathbb E[G_i].
$$
The expectations throughout are for the same Wilson law. For $H^2(p,q)=\sum_i(\sqrt{p_i}-\sqrt{q_i})^2$ the [chain identity](../../../ym/lean/ym_mass_gap/opposite/chain.lean) is exact
$$
H^2_{\rm new}=H^2_{\rm old}+
  \sum_i\sqrt{P_i Q_i}\ H^2(p_{\cdot|i},q_{\cdot|i}) .
$$
The initial laws agree. An initial set of near links forming a directed forest peelable from its sources also contributes zero. This follows by independent Haar gauge rotations at the leaves, with the far mask fixed. See [forest_independent](../../../ym/lean/ym_mass_gap/opposite/forest.lean) and [free_forest](../../../ym/lean/ym_mass_gap/opposite/schedule.lean).

### What the Wilson action gives at each fresh link

Identify SU(2) with the unit quaternions. With all other links fixed the fresh link $u$ has density proportional to $e^{v\cdot u}$ with $|v|\le R=6|\beta|$. Define
$$
k_j(a)=\frac{\int M_j(u)e^{R a\cdot u}\,du}{\int e^{R a\cdot u}\,du},\qquad |a|=1.
$$
Every fresh prediction, even after conditioning on only a partial history, lies in the convex hull of $k(a)$. To see why, put $T_f(v)=\int f(u)e^{v\cdot u}\,du$. Haar invariance gives
$$
\int T_f(v+r a)\,da=Z(r)T_f(v),\qquad Z(r)>1\quad(r>0).
$$
A positive interior maximum of $T_f-cT_1$ would violate this identity on a small sphere around the maximum. Each linear inequality for the normalized boundary readings therefore holds throughout the ball. Separation and averaging give the claim. Lean proofs are in [sphere](../../../ym/lean/ym_mass_gap/opposite/sphere.lean), [hull](../../../ym/lean/ym_mass_gap/opposite/hull.lean), and [boundary_law](../../../ym/lean/ym_mass_gap/opposite/boundary_law.lean).

At a fresh link $e$ find a probability distribution of direction pairs $(a_s,b_s)$ with weights $w_s$ such that
$$
\begin{aligned}
\mathbb E[F_i M_j(u_e)] &= P_i\sum_s w_s k_j(a_s),\\
\mathbb E[G_i M_j(u_e)] &= Q_i\sum_s w_s k_j(b_s).
\end{aligned}
$$
Neither equation divides by a prefix probability. The [existence proof](../../../ym/lean/ym_mass_gap/opposite/angular_plan.lean) starts with independent representations, which can be expensive even when the predictions agree.

The cost is $c_i=\sum_s w_s\|a_s-b_s\|^2$. The [symmetric relative entropy calculation](../../../ym/lean/ym_mass_gap/opposite/angular.lean) for two directions gives $R\,\mathrm{tilt}(R)\|a-b\|^2$, where $\mathrm{tilt}(R)$ is the mean in the preferred direction and is at most one. Data processing and convexity give
$$
H^2(p_{\cdot|i},q_{\cdot|i})\le R c_i/4
$$
for positive masses. Null histories have zero weight in the chain identity.

### A dual test, including a way to refute a proposed price

For a fixed prefix let $x$ be the pair of left hand sides above and $f(a,b)=(P_i k(a),Q_i k(b))$. A price $z$ is achievable exactly when every linear functional $\ell$ on the two outcome vectors satisfies
$$
\ell(x)\le z+\sup_{a,b}\big\{\ell(f(a,b))-\|a-b\|^2\big\}.
$$
The quantifier over $\ell$ involves finitely many real coefficients. The direction search is continuous. The proof separates the compact convex hull of $(f(a,b),\|a-b\|^2)$ from the ray $\{x\}\times(-\infty,z]$. Feasibility handles the multiplier zero. In particular one violated inequality rules out that price. If a price works, a plan using at most $2|J|+2$ atoms works, where $J$ is the one-link alphabet. See [price_iff and fixed_price](../../../ym/lean/ym_mass_gap/opposite/dual.lean).

The [schedule](../../../ym/lean/ym_mass_gap/opposite/schedule.lean) theorem `finite_total` proves existence of a fine product measurement, an order and some finite total cost for every $t>0$. Its stronger predicate `Affordable` requires
$$
\boxed{|\beta| C\le 1/900},\qquad C=\sum_{\rm reveals}\sum_i\sqrt{P_i Q_i}\ z_i .
$$
Here each $z_i$ passes the dual test. A crude bound on individual direction displacements cannot give this estimate. For example $z_i\le4$ yields at best $C\le4d$ from normalization alone. A sufficient uniform cost per link for $\beta\ne0$ is $1/(900|\beta|d)$, although the actual condition allows a nonuniform allocation.

The [resolution theorem](../../../ym/lean/ym_mass_gap/opposite/refinement.lean) uses local step tolerance $\log(1+1/(64\sqrt{d+1}))/4$. The microscopic charge is at most $1/4096$. With the proposed macroscopic price,
$$
H^2(p,q)\le\tfrac32|\beta| C\le1/600,\qquad
2\,\mathrm{loss}\le1/600+1/4096<2(101/100000).
$$
This gives the pressure and thermal test at $6t$ and the transfer estimates below. See [angular_budget](../../../ym/lean/ym_mass_gap/opposite/angular_budget.lean).

## A proved lower bound on the uniform component

For every spatial link and every continuous nonnegative history $G$ that ignores that link and is invariant under a flip of the outgoing temporal link at its source, [fresh_reserve](../../../ym/lean/ym_mass_gap/opposite/reserve.lean) gives, for $|\beta|\ge3$ and both lattice sides at least two,
$$
\mathbb E[G M_j(u_e)]=\mathbb E[G]\big((1-\alpha)p'_j+\alpha\bar k_j\big),\qquad
\alpha=\tfrac12 e^{-36|\beta|},\quad
\bar k=\int k(a)\,da,\quad p'\in\operatorname{conv} k(S^3).
$$
The [identity for the uniform shell](../../../ym/lean/ym_mass_gap/opposite/change.lean) says $\bar k_j=\int M_j(u)\,du$. Thus this statement controls what remains after subtracting the uniform component. A pointwise lower bound for the density of $u_e$ alone would leave that question open.

The proof has two parts.

For any linear test of the readings, subtract its upper bound on the outer sphere from the test function, obtaining $f$. Then $T_f\le0$ on the whole ball. On each interior sphere of radius two the first harmonic identity gives
$$
\int (a\cdot d)T_f(v+2a)\,da
=J(2)\,\partial_dT_f(v),\qquad J(2)/Z(2)\ge1/3 .
$$
Since $a\cdot d\ge-1$ and $T_f\le0$, it follows that $\partial_dT_f+3T_f\le0$. Integrating along the radius from zero gives $T_f(v)\le e^{-3|v|}T_f(0)$ when $|v|+2\le R$. Normalize using $Z(v)\le e^{|v|}$ and separate convex sets. The mixture contains a fraction $e^{-4R}$ of the uniform reading. See [harnack](../../../ym/lean/ym_mass_gap/opposite/harnack.lean).

The [single temporal flip](../../../ym/lean/ym_mass_gap/opposite/flip.lean) replaces a staple sum $s+a$ by $s-a$, with $|a|=1$ and $|s|\le5$. The lesser squared norm is at most $26$. Thus at least one of the two fields has distance at least two to the outer sphere. The flip preserves the product Haar measure and reduces the Boltzmann weight by at most a factor $e^{12|\beta|}$. Pairing the two configurations costs a factor of two. This yields the stated component after integrating with the history.

### Transport by short rotations

Suppose the posterior and reference predictions differ by $\int h(a) k(a)\,da$ for a continuous real $h$ with $\int h=0$ and $\|h\|_\infty\le\varepsilon$. The definition `Change` handles prefix masses without division. For every integer $n\ge1$ with $2n\varepsilon\le\alpha$,
$$
c_i\le \frac{\pi^2\varepsilon}{n}.
$$
Here $c_i$ denotes the least achievable angular cost. Taking $n=\lfloor\alpha/(2\varepsilon)\rfloor$ yields
$$
c_i\le4\pi^2\varepsilon^2/\alpha\quad (2\varepsilon\le\alpha).
$$
The zero case follows directly. Larger verified values of $\alpha$ may be used in [quadratic_price](../../../ym/lean/ym_mass_gap/opposite/relay.lean).

To see the mechanism, write the pointwise dual condition as $f(a)+g(b)\le u+\|a-b\|^2$. The slack $s(b)=u-f(b)-g(b)$ is nonnegative. Hence $f(a)-f(b)\le\|a-b\|^2+s(b)$. Fix a rotation and divide its [great circle](../../../ym/lean/ym_mass_gap/opposite/arcs.lean) into $n$ equal steps. Telescope the last inequality, multiply by $h+\varepsilon$ and integrate. Each rotated argument still has Haar law. Averaging the endpoint rotation gives
$$
\int h f\le\varepsilon\pi^2/n+2n\varepsilon\int s .
$$
The shared uniform component supplies the last term. The proof chooses a path for each fixed rotation before averaging the scalar endpoint inequality. It requires no measurable choice of logarithm. The [change_step theorem](../../../ym/lean/ym_mass_gap/opposite/change.lean) applies this estimate to each prefix of the actual Wilson schedule. The remaining dynamical quantity is the signed change in the prediction upon revealing the far mask.

### A limitation under refinement

The following scaling check is a paper calculation. Suppose $|\beta|=(\sigma+o(1))\log D$ and $t=AD$. The guaranteed component is then $\alpha=D^{-36\sigma+o(1)}$. If we insist on $2\varepsilon_i\le\alpha$ at every history using only this worst-case value, the total variation change of each one-link prediction is at most $\varepsilon_i/2$. Sequential maximal coupling bounds the total variation between the two whole-slice readings by $d\alpha/4$. For $\sigma>1/12$ this tends to zero at **fixed physical separation**. The hypothesis on the signed changes would therefore force every bounded statistic of these readings to lose all correlation in this limit.

This is a warning against using the worst-case component as the sole physical estimate. It is not a contradiction without a surviving bounded statistic on these specific masks. The dual test and the angular comparison allow large changes on rare histories, common components much larger than the guaranteed minimum, and concentrated distributions transported by small rotations.

## A test that avoids the worst-case uniform component

The [paired mass calculation](../../../ym/lean/ym_mass_gap/opposite/split_mass.lean) and [reweighting bound](../../../ym/lean/ym_mass_gap/opposite/reweight.lean) use the same [chain identity](../../../ym/lean/ym_mass_gap/opposite/chain.lean) with a different estimate at the split. Using the full angular price at every step is optional.

Let $p_j,q_j$ here denote the two conditional predictions at a positive-mass prefix. Take any paired representation with possibly different weights
$$
p_j=\sum_s w_s k_j(a_s),\qquad q_j=\sum_s v_s k_j(b_s).
$$
Such representations always exist. Use the same alphabet, adding atoms of weight zero when needed. Cauchy–Schwarz at each $j$ gives
$$
\begin{aligned}
H^2(p,q)
&\le \sum_{s,j}(\sqrt{w_s k_j(a_s)}-\sqrt{v_s k_j(b_s)})^2\\
&= \sum_s(\sqrt{w_s}-\sqrt{v_s})^2
 +\sum_s\sqrt{w_s v_s}\,H^2(k(a_s),k(b_s))\\
&\le \sum_s\left[(\sqrt{w_s}-\sqrt{v_s})^2+
 \sqrt{w_s v_s}\min\left(2,\frac R4\|a_s-b_s\|^2\right)\right].
\end{aligned}
$$
This distinguishes a change in the odds of two distant angular populations from an actual motion of the populations. For example, take two fixed directions with reference weights $(1/2,1/2)$ and posterior weights $(1/2+\eta,1/2-\eta)$, $|\eta|\le1/2$. Reusing the directions costs at most $4\eta^2$ by rationalizing the square roots. Moving the surplus $|\eta|$ across a fixed chord instead incurs a linear cost in this particular coupling. The reweighting estimate has no inverse Haar factor.

There is also a finite-dimensional dual test for the combined upper bound. Let $s\in[0,1]$ be the fraction of a paired atom's mass on the left. The atom contributes the two vectors $(s k(a),(1-s)k(b))$ and has cost
$$
g(s,a,b)=(\sqrt{s}-\sqrt{1-s})^2+
 \sqrt{s(1-s)}\min(2,R\|a-b\|^2/4).
$$
Normalize the total mass of a plan to one by using weights $(w_i+v_i)/2$ on the atoms. The target is $(p,q)/2$ and the cost budget is $z/2$. Conversely a plan of probability weights $\lambda_i$ gives $w_i=2\lambda_i s_i$ and $v_i=2\lambda_i(1-s_i)$. Thus [dual_hull](../../../ym/lean/ym_mass_gap/opposite/dual.lean) applies on the compact domain $[0,1]\times S^3\times S^3$.

In fact the test over $s$ can be eliminated analytically. With dual potentials $f(a)=\ell_1(k(a)),g_2(b)=\ell_2(k(b))$, absorb the constant multiplier into the two potentials using $\sum k_j=1$. Put $h(a,b)=\max(0,1-R\|a-b\|^2/8)$. The constraint is
$$
s(1-f(a))+(1-s)(1-g_2(b))\ \ge\ 2\sqrt{s(1-s)}\,h(a,b)
\quad(0\le s\le1).
$$
The endpoints impose nonnegativity of both diagonal entries. The remaining condition is exactly
$$
(1-f(a))(1-g_2(b))\ge h(a,b)^2 .
$$
Sufficiency follows by the arithmetic–geometric mean inequality. Necessity follows by choosing $s$ so the two summands on the left are equal, or by a limit at a zero diagonal entry. Feasibility removes the zero cost multiplier. Consequently the least combined price is at most $z$ precisely when $\ell_1(p)+\ell_2(q)\le z$ for every such pair of potentials.

Lean uses $x,y\ge0$ with $x^2+y^2=2$, $x^2=2s$. The pair of vectors and the price in the code are twice the ones in this normalization. [Mixed.finite_budget](../../../ym/lean/ym_mass_gap/opposite/mixed_dual.lean) needs at most $2|J|+2$ atoms for a feasible bound on alphabet $J$. The dual still tests a continuum of directions. To retain the feasibility test too, Lean allows any linear form $\ell$ on pairs, multiplier $r\ge0$ and intercept $u$. Put
$$
A(a)=u/2+r-\ell(k(a),0),\qquad B(b)=u/2+r-\ell(0,k(b)).
$$
The exact test is $\ell(p,q)\le u+rz$ whenever $A,B\ge0$ and $A(a)B(b)\ge r^2h(a,b)^2$ for all $a,b$. This includes $r=0$. [Mixed.of_angular](../../../ym/lean/ym_mass_gap/opposite/mixed_schedule.lean) embeds every earlier affordable angular schedule. The same schedule can use a free forest and then switch to the new estimate.

For this option the sum of the **combined** prices weighted by $\sqrt{P_i Q_i}$ must be at most $1/600$. The factor $R/4$ is already included. The open task is a bound on these weighted sums for actual Wilson predictions. The two-population calculation does not establish that the predictions of the gauge field have that form.

## A direct Wilson calculation with a protected slice

The identities through the eleven estimates are in [dissipation.lean](../../../ym/lean/ym_mass_gap/opposite/dissipation.lean) and [bath_bound.lean](../../../ym/lean/ym_mass_gap/opposite/bath_bound.lean). They use the actual torus action at any finite $\beta$. Fix the links $Y$ on the opposite slice. For each outcome $i$ independently start with $F_i=N_i(X)$, $q_i=\mathbb E F_i$. In an arbitrary finite order replace $F_i$ by $\Gamma_e F_i$ where $e$ is any link outside $Y$ and
$$
\Gamma_e F(U)=\frac{\int F(U^{e\gets u})\exp S(U^{e\gets u})\,du}
{\int\exp S(U^{e\gets u})\,du}.
$$
The convention for $S$ here is the Wilson **log weight**. Each step preserves $\mathbb E[F_i G(Y)]$ for every bounded measurable $G$. No evolution of the physical time coordinate is involved.

Write $s_q(x)=(x-q)/(x+q)$, $\phi_q(x)=(x-q)^2/(x+q)$, both zero for $x=q=0$. Define $\mathcal E=\sum_i\mathbb E\phi_{q_i}(F_i)$. A single update $F\mapsto F'=\Gamma_e F$ has exact decrease
$$
\mathbb E\phi_q(F)-\mathbb E\phi_q(F')=
\mathbb E\left[(F+q)(s_q(F)-s_q(F'))^2\right].
$$
Indeed, the pointwise difference is the displayed integrand plus $(F-F')(2s_q(F')-s_q(F')^2)$. The multiplier is bounded and independent of the old link, so that last term integrates to zero. This also covers zero-mass outcomes.

For any lists of updates let $C$ be the sum of all the decreases. Then
$$
B=\sum_{ij}\frac{(p_{ij}-q_{ij})^2}{p_{ij}+q_{ij}}
\ \le\ \mathcal E_{\rm final}=\mathcal E_{\rm initial}-C,\qquad
\mathcal E_{\rm initial}\le 2 .
$$
For each $i,j$ test the identity $\phi_q(x)=\sup_u[2u(x-q)-u^2(x+q)]$ with $u=(p_{ij}-q_{ij})/(p_{ij}+q_{ij})$, multiply by $N_j(Y)$ and integrate. Summing uses $\sum_j N_j=1$. The initial estimate uses $\phi_q(x)\le x+q$. There is no factor counting outcomes.

The [microscopic estimate](../../../ym/lean/ym_mass_gap/opposite/refinement.lean) gives $2\,\mathrm{loss}\le B+1/4096$. Thus $\mathcal E_{\rm final}\le1/600$ suffices. For example, eleven stages satisfying
$$
\mathcal E_{n+1}\le\mathcal E_n/2+1/3000
\quad\Longrightarrow\quad
\mathcal E_{11}\le2^{-10}+1/1500=631/384000<1/600
$$
would do. The arithmetic is verified. The eleven inequalities are open. The Lean statement even allows a new list from the initial observable at each stage. For nested lists the credit gained in stage $n$ must be at least $\mathcal E_n/2-1/3000$.

### What arbitrarily many sweeps can achieve

This limiting calculation is on paper. At **fixed finite volume** put $h_i(Y)=\mathbb E[N_i(X)\mid Y]$. The exact infimum over update lists is
$$
\inf_{\text{lists}}\mathcal E_{\rm final}
=\sum_i\mathbb E\,\phi_{q_i}(h_i(Y))=:\mathcal E_*.
$$
The lower bound follows from preservation and conditional Jensen. For the upper bound write the finite product Haar measure as $dY\,dW$ and condition the Wilson density on $Y$. The conditional law $\pi_Y(dW)$ is invariant for each allowed update. Take a sweep visiting every free link exactly once. With $m$ free links, $|v|\le6|\beta|$ makes every one-link density at least $e^{-12|\beta|}$ relative to normalized Haar. Iterated integration gives $P_Y(W,dW')\ge\delta\,dW'$ for $\delta=e^{-12|\beta|m}$. The sweep contracts oscillation in $W$ by $1-\delta$, since its common Haar term cancels in a difference. Consequently $P_Y^n F_i$ converges uniformly to its invariant mean $h_i(Y)$ with error at most $(1-\delta)^n$. The finite sum converges since $|\phi_q(x)-\phi_q(y)|\le 3|x-y|$ for $x,y,q\ge0$ (use $\phi_q(x)=x-3q+4q^2/(x+q)$ when $q>0$). This proves the claimed infimum. A strict bound below the threshold suffices for a finite list.

This calculation separates the two questions. Even extremely slow relaxation in the auxiliary sweep count suffices at each volume. The surviving quantity $\mathcal E_*$ measures dependence on **all** the protected links. More sweeps cannot force it to zero. For any bounded statistics $|a_i|,|g(Y)|\le1$, weighted Cauchy–Schwarz gives
$$
\left|\operatorname{Cov}\left(\sum_i a_i N_i(X),g(Y)\right)\right|^2
\le \mathcal E_* \sum_i\mathbb E[(h_i+q_i)a_i^2 g(Y)^2]\le 2\mathcal E_* .
$$
So a covariance greater than $1/\sqrt{300}$ in absolute value rules out this particular budget. This is a falsification test for an update strategy. It gives no evidence that the required upper bound holds on a physical sequence.

There is a useful check on the difficulty of this strategy. In the normalization here $\mathrm{loss}=1-\mathrm{affinity}$. Starting with the two raw laws of $(X,Y)$, randomizing the $X$ coordinate by $N$ only decreases triangular discrimination. This follows by Cauchy–Schwarz in each fiber with weight equal to the sum of the densities. Its raw value is at most twice the squared Hellinger distance by [score_bounds](../../../ym/lean/ym_mass_gap/opposite/discrimination.lean). Consequently
$$
2\,\mathrm{loss}-1/4096\ \le\ B\ \le\ \mathcal E_*\ \le\ 4\,\mathrm{loss}.
$$
The limiting floor is thus comparable to the original dependence up to the microscopic tolerance. To gain information from the update argument one must bound the **sum of the local decreases** using the action, or find a separate physical mechanism. Uniform mixing of the free links at fixed boundary alone cannot do it.

## Using the shifted boundary on the pinned hierarchy

The [pinned theorem](../../../ym/lean/wightman/opposite_realizes.lean) is a second route to a gap. It uses [Neon's shifted-boundary proof](shift.md) and does not require uniqueness of the phase. Take a fixed positive integer $L$ (called $A$ below in the trace argument), period $R_p$, denominator $D_N$ and the actual coupling $\beta(N,p)$. The auxiliary box uses $t=L D_N$, the main cube uses $2n=R_pD_N$. The physical side of the auxiliary spatial box is $6L$. The hypothesis is a nested cofinal estimate
$$
\forall p_0\ \exists p\ge p_0\ \forall N_0\ \exists N\ge N_0:\quad
 B_{p,N}(M)\le 1/600\quad\text{for some fine }M.
$$
This is the direct branch of `SliceTest`. There is no SU(2) restriction on that branch. The measurement is on the target group, with the specified Wilson action and Haar measure. Strict increase of $R_p,D_N$ allows us to discard initial segments to guarantee $3t\le n$ and $t\ge2000$. Even periods come from the supplied trajectory. The auxiliary box need not itself occur as a main cube of the construction.

For the SU(2) calculations it suffices instead to prove `Mixed.Pass` or `Bath.Pass` on the same nested set. [Change of coordinates](../../../ym/lean/ym_mass_gap/opposite/presentation.lean) gives exact equality of all rectangular tables given a measurable group isomorphism carrying probability Haar to the target measure and preserving the normalized trace. The theorem `fundamental_gap` requires this map explicitly. For a different presentation there is a weaker, one-sided transfer proved in [shifted.lean](../../../ym/lean/ym_mass_gap/opposite/shifted.lean). Write $Z(j)$ for the partition function at time length $2j$ and spatial lengths $6t$, holding the coupling fixed, and put $Q=Z(t)^2/Z(2t)$. A term linear in time in $\log Z$ cancels. It suffices that
$$
Q_{\rm target}\le Q_{\rm measured}+\frac1{12000}.
$$
Indeed, the measured loss bound yields $s\ge0.99899$ for $s=(1+\eta_t)^{-1/2}$ and hence $Q_{\rm measured}\le (1+\eta_t)^2\le 1+406/100000$. For the target, $\eta_t\le Q_{\rm target}-1\le 1/241$ and $2\eta_t\le(Q_{\rm target}-1)(1+\eta_t^2)$ imply $\eta_t\le1/480$. The inequality between different presentations would itself require proof. No universality across representations or groups is assumed as a fact.

From this one-size excess bound the ladder gives $\eta_n\le 5^{-n/t}/96$. For every shift $h$, including $h=D_N$, the main-box estimate becomes
$$
\mathcal D_h=2(1-Z_h/Z)\le4\eta_n
 \le\frac1{24}\exp\left(-\frac{\log5}{2L}R_p\right).
$$
All these implications are checked. `selected_of_slices` takes an actual `Construction.Realizes` witness and the slice test. It chooses increasing periods and produces the hierarchy's axioms together with a conditional conclusion on **that** refinement. For the gap on that hierarchy one still needs [local identification](../../../ym/lean/wightman/shift_local.lean) there. For each fixed moment order this asks for a total set of vectors, the energy laws of their spatial translation differences in the selected phase, and the identification of their Laplace transforms in the phase family with finite insertion formulas admitting the specified slab gluings and reflected copies. This is a separate mathematical problem. The original periodic-trace argument below is an alternative with different hypotheses.

With this identification the conclusion is exclusion of $(0,\log(5)/(2L))$ and existence of a finite sharp positive edge on the selected hierarchy. Conversely, `obstruction` proves that if local identification is available throughout but **every** refinement has nonzero projection in that interval, then for all sufficiently late periods and, for each such period, all sufficiently late cutoffs, every fine observation has $B>1/600$. This gives a necessary consequence of failure.

## Getting from a periodic trace to the Wightman projection

Set $t=AD_k$ with $A$ a fixed positive integer and $D_k$ the inverse spacing. The quantifiers for the price estimate are
$$
\forall p_0\ \exists p\ge p_0\ \forall k_0\ \exists k\ge k_0:
\quad 2000\le AD_k\quad\text{and}\quad
\big(\mathrm{Mixed.Pass}(\beta_{p,k},AD_k)\ \lor\ \mathrm{Bath.Pass}(\beta_{p,k},AD_k)\big).
$$
Here $p$ indexes periods, $k$ indexes cutoffs. The parameters must be those of a common run. For a selected refinement one must reindex the estimators and the convergence statements together. A single good diagonal of pairs is insufficient.

The [transfer theorem](../../../ym/lean/ym_mass_gap/opposite/scheduled_transfer.lean) also accepts arbitrary compact-group torus data under the hypotheses there. Either a resolved measurement or the recurring pressure bound $81\log Z_{2t}-\log Z_{6t}\le151/100000$ supplies the required one-size excited trace estimate. The pressure branch uses Neon's `pressure_threshold_1900`. This extends the conditional spectral argument to other groups. It does not extend the quaternion estimates.

The [trace bound](../../../ym/lean/ym_mass_gap/opposite/periodic.lean) for any matched table on a torus of $2n$ links per side is
$$
n\ge3t,\quad n\ge mt\quad\Longrightarrow\quad
0\le r_i^t\le1/5,\qquad \eta_n=\sum_{i>0}r_i^n\le5^{-m}.
$$
Each $r_i$ is a ratio for **two** links of time. Thus the time per tested power is $\tau=2A$. For a slab of width $l$ in two-link units, write its ground diagonal entry as $y$ and its other diagonal entries as $h_i$. With $2l\le n$ put
$$
F=\frac{y+\sum_{i>0}r_i^{n-l}h_i}{1+\eta_n},
\qquad B\ \ge\ \frac{|y|^2+\sum_{i>0}r_i^{n-2l}|h_i|^2}{1+\eta_n}.
$$
Then $|F-y|^2\le\eta_n B$. Each fixed test may have its own finite $B$. Taking $m$ large after fixing the test makes the boundary error arbitrarily small. The proof uses the [periodic trace inequality](../../quantum/periodic-limit.md).

1. **Phase selection.** [TrainMatch](../../../ym/lean/ym_mass_gap/opposite/selection.lean) asks for periodic one-word and reflected two-word approximations with the same ground amplitude $y$. The latter ground entry is $|y|^2+\sum_i u_i(r_i^t)^j$, with $u_i\ge0$ and $\sum_i u_i\le M_W$ independent of $j$. For padded positive-time insertions the intended source of $M_W$ is a zero-separation reflected norm. The sum is bounded by $M_W5^{-j}$. With the mixture, full support and train limit in Neon's core this gives a single character. No separate exponential clustering hypothesis occurs.
2. **Spectral exclusion.** [PeriodicMatch](../../../ym/lean/ym_mass_gap/opposite/periodic.lean) asks for periodic approximations to three samples $s_k=\int e^{-\tau k E}\,d\mu_u(E)$ at $k=j+1,j+2,j+3$ for each cyclic vector and each $j$. The three corresponding ground entries must have the form $c+\sum_i a_i(r_i^t)^k$ with common $c,a_i$ and $a_i\ge0$. The constant cancels. Passing to the limit gives
$$
D_{j+2}\le \tfrac15D_{j+1},\qquad D_k=s_k-s_{k+1}.
$$
For $0<E<\log(5)/\tau$, $x=e^{-\tau E}$ lies strictly between $1/5$ and $1$. A compact band with positive weight there would make $5^j D_{j+1}$ unbounded since the integrand is $x^{j+1}(1-x)$. Positivity excludes cancellation. Exhaust the open band and use cyclic density. The [moment argument](../../../ym/lean/ym_mass_gap/opposite/moments.lean) ignores vacuum atoms automatically.

The [combined theorem](../../../ym/lean/ym_mass_gap/opposite/bath_bound.lean) concludes
$$
P_H\big((0,\log(5)/(2A))\big)=0,\qquad
\log(5)/(2A)\le m_*<\infty .
$$
Here $m_*$ is the supremum of empty energy intervals starting at zero. Nonzero excited spectral weight is used for finiteness. There is no assertion that $m_*$ is an isolated eigenvalue.

## Scope of verification

The opposite-slice audit checked 174 roots. The combined hierarchy adapter checked nine roots, including `gap_of_slices`, `fundamental_gap` and `obstruction`. Its final export contained 52,371 declarations and passed Lean's default kernel, Lean's paranoid kernel, con-leche and con-ron with only the usual axioms (`propext`, `Classical.choice`, `Quot.sound`). The [checker](../../../checks/openai_continuum.sh) confirms the presence of the named roots before replay. A header alone can otherwise pass a check without verifying any theorem.

The combined run below checks the [pinned hierarchy adapter](../../../ym/lean/wightman/opposite_realizes.lean). Its scratch copies of the pinned hierarchy sources have five implicit multilinear scalar arguments made explicit for the local Mathlib. The check imports the definition of `Realizes` and assumes a witness. It does not rebuild the upstream existence proof.

The [separate periodic adapter](../../../ym/lean/wightman/opposite_transfer.lean) checks the conditional statement on the pinned Wightman types. The scripts audit declarations and their dependencies. They do not construct the periodic matching witnesses for the published run. In particular a Wightman word smeared in real time is not automatically a separated Euclidean slab. In this periodic route one must also verify the precise group representation, coupling normalization, period and insertion kernels on the same lattice. The abstract matching predicates allow existential tables and approximating data, so their instantiation with that run needs a proof.

The [Clay problem statement, section 4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) covers every compact simple gauge group and includes existence and identification of a nontrivial Yang–Mills theory on $\mathbb R^4$. The spherical argument here uses the unit-quaternion Wilson action. It covers neither all groups nor the existence requirements by itself.

```sh
./verify.sh ym-opposite
CHECK_OPPOSITE=1 checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
CHECK_OPPOSITE=1 CHECK_SHIFT=full sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
```

