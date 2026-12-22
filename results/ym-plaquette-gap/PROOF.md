# One plaquette controls the transfer matrix gap of SU(2) lattice gauge theory

The question is whether four-dimensional lattice Yang–Mills theory with gauge group SU(2) and the Wilson action has a spectral gap uniform in the volume. This folder reduces the question at coupling $\beta$ to one inequality about four SU(2) matrices. Numerically the inequality holds up to $\beta\approx0.73$. It is proved here only for $\beta<2/9$, so the proved range of the gap is still $\beta\le0.34$ from the [cube argument](../ym-cube-gap/).

Let $T_\beta$, $\lambda_0$ and $\Omega$ be the transfer operator on $(\mathbb Z/n)^3$, its top eigenvalue and its vacuum, as in the [cube argument](../ym-cube-gap/). For $0\le b\le\beta$ and vectors $h_0,\dots,h_3\in\mathbb R^4$ with $|h_i|\le5\beta$ let $\mu_{b,h}$ be the probability measure on $SU(2)^4$ with density proportional to
$$
\exp\Big(b\,\tfrac12\operatorname{tr}(U_0U_1U_2^{-1}U_3^{-1})+\sum_i h_i\cdot U_i\Big),
$$
where $U\in SU(2)$ is read as a unit vector in $\mathbb R^4$. Let $\operatorname{Var}_i F$ be the variance of $F$ in $U_i$ with the other three links fixed.

**Square gap.** $G(\beta,\gamma)$ is the statement that for all such $b,h$ and all continuous $F$
$$
\gamma\operatorname{Var}_{\mu_{b,h}}(F)\le\sum_{i=0}^3E_{\mu_{b,h}}\operatorname{Var}_iF .
$$

**Theorem.** Let $\beta\ge0$ and $5/6<\gamma\le1$. If $G(\beta,\gamma)$ holds, then for every $a>0$ there are $n_0\ge3$ and $m>0$ such that for all $n\ge n_0$
$$
\big\|T_\beta/\lambda_0\ \text{restricted to}\ \Omega^\perp\big\|\le e^{-am}.
$$
(`volume_gap_of_square_gap`)

**Corollary.** The conclusion holds without any assumption for $0\le\beta<2/9$. The influence of one link of a plaquette on another is at most $\beta/4$, which gives $G(\beta,1-3\beta/4)$. (`square_gap_small`, `volume_gap_small`) This range is smaller than the known one. It shows that the assumption can be met.

## Proof

Write $E_e$ for the conditional expectation that resamples the link $e$ with all others fixed, $Q_e=1-E_e$, and $H=\sum_eQ_e$ on $L^2$ of the Gibbs measure.

**Step 1. Two links share at most one plaquette.** On a periodic box with sides at least 3, two different links lie in at most one common plaquette. (`plaquette_unique`)

**Step 2. Links in no common plaquette commute.** Then $E_eE_f=E_fE_e$, so $\langle Q_eF,Q_fF\rangle=\|Q_eQ_fF\|^2\ge0$. (`avg_comm`, `rest_pair_nonneg`)

**Step 3. Outside a plaquette everything is a linear field.** Fix all links outside a plaquette $p$. By Step 1 every other plaquette meets $p$ in at most one link, so the conditional law on the four links of $p$ is $\mu_{b,h}$ with $|h_i|\le5\beta$. (`fibre_action`)

**Step 4. The local inequality.** $G(\beta,\gamma)$ gives $\|\sum_{e\in p}Q_eF\|^2\ge\gamma\sum_{e\in p}\|Q_eF\|^2$ on every fibre, hence
$$
\sum_{e\ne f\in p}\langle Q_eF,Q_fF\rangle\ge-(1-\gamma)\sum_{e\in p}\|Q_eF\|^2 .
$$
(`energy_le_of_gap`, `local_gap_of_fibres`)

**Step 5. From one plaquette to every volume.** Each link lies in six plaquettes. Summing Step 4 over plaquettes and using Step 2 for the remaining pairs gives $\|HF\|^2\ge(6\gamma-5)\langle F,HF\rangle$. The same sum with weights $w_e=a^{2\operatorname{dist}(o,e)}$ and $a>1$ close to 1 gives
$$
\sum_ew_e\langle Q_eF,HF\rangle\ge\delta\sum_ew_e\|Q_eF\|^2,\qquad \delta=\tfrac12(6\gamma-5)>0 .
$$
(`cells`, `shared_gap`, `weighted_gap`)

**Step 6. Exponential decay.** Iterating $F\mapsto F-\eta HF$ for small $\eta$ contracts the weighted energy, so covariances of local observables decay like $a^{-\operatorname{dist}}$ with constants that do not depend on the box. (`covariance_le`, `covariance_decay`) The iteration converges to the mean because in a finite box the mean is the only invariant function. (`ergodic`)

**Step 7. Insensitivity to the time extent.** Switching one plaquette off changes an expectation by a covariance divided by a mean. Switching off all plaquettes outside a cube of half-width $K$, one at a time, changes the mean plaquette at the centre by at most $C\,L^3T\,a^{-(K-1)}$, for all couplings up to $\beta$. (`switch_off`, `cube_expect`, `mean_near_cube`)

**Step 8. Small defect.** The thermal defect $D(t,\beta)$ of the cube argument is the integral of differences of mean plaquettes on boxes $3t\times3t\times3t\times t$ and $3t\times3t\times3t\times2t$, so Step 7 bounds it by $C\,t^8a^{-t/2}$. (`defect_of_square_gap`) For large $t$ it is below $1/1000$, and the defect criterion gives the gap. $\qquad\blacksquare$ (`wilson_transferGap_of_defect`, `volume_gap_of_square_gap`)

## The square gap

The unknowns are the four sizes $|h_i|$ and one angle, because gauge transformations at the corners remove everything else. In floating point the smallest gap over $|h_i|\le5\beta$ is found at $|h_i|=5\beta$ with the product of the four directions equal to $-1$. There $1-\gamma=0.094$ at $\beta=0.50$, $0.141$ at $\beta=0.65$ and $1/6$ at $\beta=0.74$. ([square-gap.txt](../../ym/data/square-gap.txt)) These are eigenvalue computations at sample fields, not bounds over all fields.

## Control

The same criterion stops at $\beta=0.34$ for U(1), whose transition is at $1.011$, and at $0.21$ for $\mathbb Z_2$, whose transition is at $0.4407$. So it does not produce a gap where there is none.

## Limits

The assumption covers every outside field, including fully aligned ones, which are rare.

- With the neighbouring links averaged instead of frozen, the largest loss drops from 0.183 to 0.151 at $\beta=0.8$ and from 0.207 to 0.176 at $\beta=0.9$. That would move the limit from 0.74 to about 0.87. Lean's `shared_gap` allows such cells, but the inequality for them has not been stated for the Wilson action.
- For outside fields taken from thermal configurations at $\beta=1$, six times the mean loss is 1.03. So cells of a single plaquette stop near $\beta=1$.
- The heat bath on the whole lattice forgets a link at a rate of 0.47 per sweep at $\beta=1.65$, 0.30 at $2.0$ and 0.19 at $2.3$. ([heat-bath-memory.txt](../../ym/data/heat-bath-memory.txt)) So the limit at 1 comes from the size of the cell, not from the dynamics.
- A proof of $G(\beta,\gamma)$ by hand, with one constant for each pair of link subsets, reaches only about $\beta=0.36$.

## Lean

| File | Content |
|---|---|
| [LocalGap.lean](../../ym/lean/MassGap/VolumeGap/LocalGap.lean) | Local to global gap and exponential decay for families of projections |
| [PlaquetteGap.lean](lean/PlaquetteGap.lean) | The heat bath on SU(2) links, the plaquette cells, the comparison of boxes and the theorem |
