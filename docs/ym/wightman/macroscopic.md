# The macroscopic opposite-slice bound

[Angular calibration and spectral transfer](angular-calibration.md) · [Lean package](../../../ym/lean/ym_mass_gap/opposite.lean) · [Statement checks](../../../ym/lean/ym_mass_gap/opposite/statement_audit.lean) · [Microscopic resolution](opposite-bounds.md) · [Physical calibration](thermal-calibration.md)

**Status.** The full measurement bound is proved for the SU(2) Wilson family at fixed $0<\beta<1/18$ and sufficiently large lattice separations. At arbitrary coupling we have a sufficient estimate in terms of local link updates, a limitation of worst-case updates and an independent estimate from signed changes of pressure. The required upper bound on the refining family remains open.

Use $X,Y$ for the spatial slices at times $0,t$ in the periodic $(6t)^3\times 2t$ box. A measurement consists of continuous $M_i\ge0$ summing to one. Write
$$
m_i=\mathbb E M_i(X)=\mathbb E M_i(Y),\qquad
p_{ij}=\mathbb E[M_i(X)M_j(Y)],\qquad q_{ij}=m_i m_j,
\qquad B_M=\sum_{ij}\frac{(p_{ij}-q_{ij})^2}{p_{ij}+q_{ij}},
$$
with zero terms for empty cells. The [marked integral](../../../ym/lean/ym_mass_gap/opposite/marked.lean) identifies these quantities in the full Wilson law with the two-slice slab calculation. The required test for one sufficiently fine product mesh is $B_M\le1/4096$.

## 1. Subtract the part the other slice cannot see

[One side](../../../ym/lean/ym_mass_gap/opposite/residual.lean) · [Both sides](../../../ym/lean/ym_mass_gap/opposite/bilateral.lean)

Write $\Gamma_e$ for conditional expectation over one link given all others, using its exact Wilson weight. Choose a set $A$ of links off $Y$. For arbitrary bounded measurable functions $f_{ie}$ define
$$
R_i=M_i(X)-m_i-\sum_{e\in A}(I-\Gamma_e)f_{ie}.
$$
Every summand in the correction has conditional mean zero against any function independent of the value at $e$. Hence $p_{ij}-q_{ij}=\mathbb E[R_i M_j(Y)]$. Positivity and the partition of unity give
$$
 B_M\le\sum_{ij}|p_{ij}-q_{ij}|\le\mathbb E\sum_i |R_i|.
$$
The correction functions can have either sign. Cancellation happens **inside** the absolute value. A trial function fitted with knowledge of the full configuration is allowed.

Now form $S_j$ at $Y$ with a second update set $B$ and functions $g_{jd}$. Require $R_i$ to be unchanged by updating any link in $B$. It suffices that $B$ misses $X$, $A,B$ are disjoint, no plaquette meets both sets and the $f_{ie}$ ignore $B$. The parts of the action outside the star of an updated link cancel from its conditional density. Lean checks the sufficient separation via the Wilson incidence matrix. The far trials $g$ can still use the full field. We obtain
$$
 p_{ij}-q_{ij}=\mathbb E[R_i S_j],\qquad
 2B_M\le 2\mathbb E[\|R\|_1\|S\|_1]
 \le\mathbb E\|R\|_1^2+\mathbb E\|S\|_1^2.
$$
Thus **$1/64$ RMS on each side** suffices. Here RMS means $(\mathbb E(\sum_i|R_i|)^2)^{1/2}$. An estimate for individual cells without a summable budget does not suffice. The theorem `resolve_trials` includes the finite resolution requirement. There is no restriction on $\beta$ in this argument.

### Constructing trials and finding their optimum (paper calculation)

Start with $r_i^0=M_i(X)-m_i$. Choose any finite sequence of links in $A$, and set $r_i^{k+1}=\Gamma_{e_k}r_i^k$. Then $f_{ie}=\sum_{k:e_k=e}r_i^k$ gives exactly $R_i=r_i^{\rm last}$. This follows by telescoping. For disjoint buffered regions, the near iterates never acquire dependence on the far update sites. Each sweep contracts the mean square of the total absolute error by conditional Jensen. The same construction allows convex mixtures of schedules.

There is an exact diagnostic for spending more effort on a given region. Put $\mathcal E_A=\sigma(U_e:e\notin A)$. Then
$$
\inf_f\mathbb E\|R\|_1^2=
\mathbb E\Big\|\mathbb E[M(X)\mid\mathcal E_A]-m\Big\|_1^2. \tag{1}
$$
The lower bound is conditional Jensen. For the upper bound cycle through all links of $A$ at fixed exterior. Each SU(2) conditional density relative to Haar is at least $e^{-12|\beta|}$ since at most six normalized plaquette traces vary. One sweep therefore dominates product Haar on $A$ with mass $e^{-12|\beta||A|}$. Splitting off that common component contracts oscillation by at most $1-e^{-12|\beta||A|}$ per sweep. The conditional Wilson law is invariant, so the iterates converge uniformly to the conditional expectations. This proves (1) at every finite volume. The rate deteriorates rapidly under refinement. We use it only to identify the optimum. If the exterior retains too much information, no choice of the trials on that region can repair the estimate.

### A direct test with two boundary slices (paper calculation)

For $t=2h$ take the two separating spatial slices $z,w$ at times $h,3h$. Assign all other links to the two interiors, including their time links up to the separating slices. No plaquette meets both interiors. Conditioning on the exterior of the near interior reduces to conditioning on $z,w$ by Wilson locality. Write $K$ for the $h$-step symmetric slab on this **same spatial box**, $D=K^2$ for operator composition and $Z=\int D(z,w)^2\,dz\,dw$. Then
$$
 N_i(z,w)=\int K(z,x)M_i(x)K(x,w)\,dx,\qquad
 \Pr(i\mid z,w)=N_i(z,w)/D(z,w).
$$
Since the separator density is $D^2/Z$, the two denominators in (1) cancel exactly. Both optimal costs are
$$
 \mathcal C_M=\frac1Z\int\left(\sum_i |N_i(z,w)-m_iD(z,w)|\right)^2 dz\,dw.
 \tag{2}
$$
Consequently $B_M\le\mathcal C_M$. This uses the conditional independence and identical conditional laws of the two interiors given $z,w$. For any bounded test $|a_i(z,w)|\le1$, replacing the sum of absolute values by $\sum_i a_i(N_i-m_iD)$ gives a rigorous lower bound on (2). A value above $1/4096$ rules out these particular symmetric RMS budgets at that size. The original score could still pass.

For example, partition the boundary pairs into cells $C$. Cauchy–Schwarz on each cell with weight $D^2/Z$ gives the computable lower test
$$
 \sum_{C:\Pr(C)>0}\frac{(\sum_i|\Pr(i,C)-m_i\Pr(C)|)^2}{\Pr(C)}\le\mathcal C_M.
$$
Coarsening the near outcomes also preserves the lower bound. This tests the proposed correction scheme before attempting a uniform upper bound. Monte Carlo estimates alone would need separate error control.

## 2. A proved regime for the complete measurement

[Weighted covariance](../../../ym/lean/ym_mass_gap/opposite/posterior.lean) · [Slice count](../../../ym/lean/ym_mass_gap/opposite/slice_sweep.lean) · [Aggregation](../../../ym/lean/ym_mass_gap/opposite/aggregate.lean) · [Constants](../../../ym/lean/ym_mass_gap/opposite/regime.lean)

For $0<\beta<1/18$ set
$$
 \ell=\frac{1-6\beta}{6\beta},\quad
 s=\frac{(1-18\beta)(1-2\beta)}{\beta(1+6\beta)},\quad
 r=\log\frac{2+s+\sqrt{s(s+4)}}2.
$$
The [two types of links](../../../ym/lean/ym_mass_gap/feedback/law.lean) give the balance equations $6\beta(1+\ell)=1$ and
$\beta[12\ell+4+(\ell+2)(e^r+e^{-r})]=\ell$. The link influence row sum is bounded by $18\beta$. In a sweep that holds $Y$ fixed, the weighted variation cannot increase, and the variation away from $Y$ can be driven to zero. The weight dominates one at $Y$ and is bounded on $X$ by $2(\ell+2)e^{-r(t-1)}$. If $|u|\le1$ and $v\ge0$, integrate the remaining oscillation against $v(Y)$. There are at most $3(6t)^3$ spatial links on $X$, each with variation at most two. This gives
$$
 \operatorname{Cov}(u(X),v(Y))\le
 2592(\ell+2)t^3 e^{-r(t-1)}\mathbb E v(Y).
$$
For each $j$ choose $u_j=\sum_i M_i(p_{ij}-q_{ij})/(p_{ij}+q_{ij})$ with zero coefficients at empty cells. Then $|u_j|\le1$ and
$$
 B_M=\sum_j\operatorname{Cov}(u_j(X),M_j(Y))
 \le\boxed{2592(\ell+2)t^3e^{-r(t-1)}}.
$$
Crucially $\sum_j\mathbb E M_j(Y)=1$. This avoids a factor growing with the mesh alphabet.

For $1/72\le\beta\le1/20$ we have $\ell\le11$, $s\ge1$ and $e^r\ge2$. At $t=48$,
$10616832\cdot13\cdot48^3\le2^{47}$, so $B_M\le1/4096$ for **every** finite continuous measurement. In the torus convention the thermal conclusion is
$$
 2\log Z_{288^3\times96}-\log Z_{288^3\times192}\le10^{-3}.
$$
The same test eventually holds at every fixed coupling in the open interval $0<\beta<1/18$. The statement named `physical_small` holds with frozen bare coupling. It does not give a refining weak-coupling trajectory.

## 3. Why sharpening this worst-case row cannot finish the argument

[Conditional law and row obstruction](../../../ym/lean/ym_mass_gap/opposite/local_limit.lean)

Let $a$ be the normalized SU(2) trace and $m(b)=\int a e^{ba}/\int e^{ba}$ under Haar. For real $x$,
$$
 3x\sinh(2x)-\cosh(2x)\ge 4x^2-1 .
$$
Indeed $x\sinh(2x)\ge2x^2$ and $\cosh(2x)-1\le x\sinh(2x)$. Haar symmetry and $\int a^2=1/4$ give $m(2)\ge1/3$. For $b\ge2$ compare $(3a-1)e^{ba}$ to $(3a-1)e^{2a}e^{(b-2)/3}$ on each side of $a=1/3$. Hence $m(b)\ge1/3$.

Restrict the six staples around one link to signs $\pm1$ in the center. Pair them by transverse direction. Cancel the two other pairs internally and flip the selected pair from $++$ to $--$. The conditional mean changes by $2m(2\beta)\ge2/3$ for $\beta\ge1$. If $C_e$ bounds total variation when just staple $e$ changes, the two coefficients in that pair sum to at least $1/3$. All three pairs together cost at least one. Lean proves the row inequality for the signed six-staple conditional model under the corresponding mean-control hypothesis.

The geometric realization is a paper observation. On a periodic lattice of all side lengths at least three, set the transverse links to the identity and choose the six distinct parallel opposite links independently in the center. Each supplies its corresponding staple sign, unchanged by inversion. Thus a direct worst-case contraction over single links fails even on these backgrounds. This argument leaves open averaged estimates, gauge-invariant tests and larger update regions.

## 4. A separate signed pressure estimate

[Force](../../../ym/lean/ym_mass_gap/opposite/macroscopic.lean) · [Powers](../../../ym/lean/ym_mass_gap/opposite/power.lean) · [Iteration](../../../ym/lean/ym_mass_gap/opposite/balance.lean)

Set $P_t(b)=81\log Z_{(2t)^4}(b)-\log Z_{(6t)^4}(b)$. In the Lean Wilson namespace this is $P(2t,b)$. Let $V_n$ be the mean squared component of the six-staple quaternion perpendicular to its link, averaged over the $4n^4$ links on the symmetric torus. The [Schwinger–Dyson identity](../../../ym/lean/ym_mass_gap/master_assembly/su2_schwinger_dyson.lean) gives
$$
 F(n,b)=27bn^4(V_n(b)-V_{3n}(b)),\quad
 P_t'(b)=F(2t,b),\qquad B_M\le4 P_t(b)\quad(t\ge3).
$$
For $t\ge2000$, $3\mid t$, integers $L\ge3$ and $P_t(a)\le c\le3/2000$ we proved
$$
 P_{Lt}(b)\le4(34c)^L+\int_a^b F(2Lt,x)\,dx .
$$
The pure size step also gives $400P_{Lt}(a)\le(400P_t(a))^L$. At $L=3,c=0.0015$, the first bound spends at most $0.000530604$ on size and leaves $0.000969396$ for the **signed** force integral. Start at zero coupling and iterate at variable factors, in either coupling direction. A successful path ending at size $T$ supplies $B_M\le1/4096$ for every measurement at size $4T$ and the same final coupling. The theorem does not show existence of such paths at the target couplings.

## 5. What would close the macroscopic part?

At one fixed positive multiple $t=A D_N$ with $6\mid A$, we need success for arbitrarily large periods $p$, and for each selected $p$ arbitrarily fine cutoffs $N$, at their prescribed $\beta_{N,p}$. The near and far trial families can change with $(p,N)$. A proof of the two RMS budgets for one fine mesh at each such box would suffice. Equation (2) identifies what an optimized symmetric trial can achieve. It also exposes a genuine remaining dynamical question about propagation from the two boundaries. Neither the finite-volume convergence rate in (1) nor a single successful lattice answers it.

Run `./verify.sh ym-opposite` from the repository root. The kernel checks apply to the Lean declarations. The trial optimization, separator formula and geometric realization above are paper arguments.
