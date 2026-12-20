# A test of correction maps on two thermal boxes

18 December 2026 · [Project assessment](assessment.md) · [Lean comparison](../../../ym/analysis/transport.lean) · [Reproducible control](../../../ym/analysis/q8.py)

**Question.** Can we pay for one refinement by correcting local changes in the integration variables? The following estimate connects a trial correction to the existing [Refinement](../../../ym/lean/ym_mass_gap/torus/scaling.lean) structure. It works in a soluble control. I have no such estimate for a refining four-dimensional Wilson measure.

## Compare the two shapes and both meshes together

Let S denote the short box and L the doubled-time box, at the same spatial size. At one mesh write
$$
D=2\log Z_S-\log Z_L.
$$
Each shape is held fixed in physical units. Subscripts f and c denote fine and coarse. Form two products of **unnormalized** weights with masses
$$
e^u=Z_{fS}^2Z_{cL},\qquad e^v=Z_{fL}Z_{cS}^2 .
$$
Then $u-v=D_f-D_c$. A constant added to the action per site cancels independently at each mesh. The link counts on both sides agree even before blocking.

On a common space let the weights be p and q, with q pulled back by any trial bijection including its Jacobian, or after exact integration of auxiliary variables. Set $W=\log(p/q)$, $P=p/e^u$, $Q=q/e^v$. For positive densities
$$
\boxed{D_f-D_c=\mathbb E_P W-\mathrm{KL}(P\Vert Q)\le \mathbb E_P W.}
$$
Indeed $\log(P/Q)=W-u+v$. The Lean file proves the upper bound directly by integrating $1+\epsilon-W\le e^{\epsilon-W}$ against p. It constructs the existing refinement object from trials whose mean costs are bounded by signed numbers $\epsilon_k$ with
$$
D_0+\sum_{k<m}\epsilon_k\le 10^{-3}\quad\text{for all }m.
$$
The four-dimensional application would then use [all_meshes](../../../ym/lean/ym_mass_gap/torus/scaling.lean) and, given a common continuum theory and matching, [from_one_box](../../../ym/lean/ym_mass_gap/final/boxes.lean). A dyadic mesh has to be realized by that construction. For other mesh ratios the comparison itself still applies.

**Scope of the proof.** The formal object accepts any densities with the two mass identities. A one-point space with weights $e^u,e^v$ just recovers the desired inequality as input. A useful trial has to be specified from the action without those unknown numbers. The proof does not formalize change of variables, entropy, or the control below. I claim no novelty for the variational inequality. Related tools include [Lüscher's field transformations](https://arxiv.org/abs/0907.5491) and the project's [weighted divergence equations](../../quantum/wilson-slabs.md).

## A failure that matters in four dimensions

Simply joining the two fine time circles and cutting the coarse one is a poor map. Take pure SU(2) Wilson weights $\exp(\beta\sum P_p)$, half trace, spatial side L in links, periods at least three. Keep every link variable and change its temporal neighbor at the two joins. There are $6L^3$ affected time-space plaquettes on each mesh. Each new plaquette contains a spatial link at the wrong time or on the other copy. In the source measure a gauge change by the central minus identity at one unmatched endpoint flips its trace. Its expectation vanishes. All unchanged plaquettes cancel. The identity map therefore costs exactly
$$
6\beta_f L_f^3\langle P\rangle_{fS}
+6\beta_c L_c^3\langle P\rangle_{cL},
$$
with the expectations averaged over the affected source faces. This grows like a boundary area if both means stay bounded below and the couplings grow. Cancelling the volume terms alone is insufficient.

## A local alternative and a test for rejecting it

Integrate out fine variables conditional on coarse link products, giving effective densities $b_S,b_L$ on coarse fields. Denote the actual coarse weights by $a_S,a_L$. Exchange the two resolutions **within each shape**. After exact marginalization the trial uses
$$
p=b_S\otimes b_S\otimes a_L,\qquad q=a_S\otimes a_S\otimes b_L .
$$
One can first transform the blocked fields using the same local prescription on each shape. The excess over the desired increment is exactly
$$
2\mathrm{KL}(B_S\Vert A_S)+\mathrm{KL}(A_L\Vert B_L)
$$
for the corresponding normalized laws. Independent estimates that are extensive in the number of cells are disqualifying. In particular with $D_k\ge0$, a successful infinite budget forces the sum of these relative entropies to be finite by telescoping. This is a stringent additional requirement of this trial. It can fail even in a massive theory.

Here is a sufficient quantitative test on the correction. For one shape set $U=\log(b/a)$ and $P_s\propto a e^{sU}$. Differentiating the finite log integral twice gives $\mathrm{Var}_{P_s} U$. Integrating with weights s and 1−s gives respectively KL(B‖A) and KL(A‖B). If the variance is at most v per shape throughout the interpolation, the extra cost is at most $3v/2$. A constant in U is irrelevant. This controls the **slack**, so one must still upper bound the signed work or the signed increment. It does not provide both estimates.

For $a=e^{-S}$ a small change of variables generated by X changes the log weight to first order by $\mathrm{div} X-X S$. Fit a local, gauge-equivariant X to cancel the fluctuating part of U, leaving the normalization free. Control the Jacobian and the nonlinear remainder. Solving an unrestricted Poisson equation using an inverse whose norm requires the sought gap would defeat this purpose. With $O(a_{\rm mesh}^{-4})$ cells and summable correlations in lattice units, an rms residual per cell $O(a_{\rm mesh}^{2+\eta})$, $\eta>0$, would give a summable variance along dyadic meshes. This is a design requirement under that correlation assumption. Naive power counting on smooth fields does not bound fluctuations on the Wilson measure.

## A non-Abelian control with an all-refinement estimate

Take the quaternion group $Q_8$ in two Euclidean dimensions. This is a finite group with no simple Lie algebra. The point is to test the proposed estimate under exact blocking. Use Haar probability and normalized Wilson plaquette density proportional to $e^{\beta\operatorname{Re}(g)}$. With $x=e^{-\beta}=\lambda/N$, N the short torus area in faces, its probabilities for 1, −1 and each of the six remaining elements are
$$
p_x=(1,x^2,x,\ldots,x)/(1+6x+x^2).
$$
The long box has 2N faces at the same coupling. Doubling each side gives four times the area. Integration of an edge common to two faces convolves their central weights by Haar invariance. Applying this within every two-by-two cell and multiplying the remaining half-links gives the exact blocked law $q_x=p_{x/4}^{*4}$. No long-torus partition function is needed to specify the trial.

For completeness the three nontrivial one-dimensional characters have common coefficient r and the two-dimensional character has coefficient s after division by dimension,
$$
r=(1-x)^2/(1+6x+x^2),\qquad s=(1-x^2)/(1+6x+x^2).
$$
For a torus of M faces the normalized partition function is $Z_M=1+3r^M+s^M$. This follows by expanding the density as $\sum d_\rho c_\rho\chi_\rho$. Integrating each edge identifies adjacent representations and contributes $1/d_\rho$, each vertex contributes $d_\rho$, and the Euler characteristic vanishes. See also the [finite-group character formula](https://utensil.github.io/forest/grip-003Y/). Varying one face replaces one coefficient in each power. The one-face marginal is thus the plaquette probability multiplied by
$$
(1+3r^{M-1}+s^{M-1},\ 1+3r^{M-1}-s^{M-1},\ 1-r^{M-1})/Z_M
$$
on the three classes of values. This multiplier is at most 5, also for the blocked coefficients. The script computes the mean work from those marginals and checks its sign relative to the increment independently.

### A bound without floating point

For $0<x\le10^{-3}$ both distributions give the identity at least $1-6x-x^2$ by a union bound, and each axial element at least $x(1-7x)$ by keeping exactly one such jump and the other three identities. Hence total variation is at most $43x^2$. Their likelihood ratios in either direction are at most 50. For −1 the blocked probability is at least $x^2/8$ by keeping one central jump and at most $4(x/4)^2+6(7x/4)^2<19x^2$ by counting two or more nonidentity jumps. The original central probability lies between $x^2/2$ and $x^2$. The identity and axial bounds follow from the previous lower bounds and total nonidentity probability at most $7x$.

On the set where a probability p exceeds q, $p\log(p/q)\le50(p-q)$. Discard negative terms and apply the marginal bound. Summing over the four copies of N faces in the trial yields
$$
\mathbb E W\le4N\cdot5\cdot50\cdot43x^2=43000\lambda^2/N .
$$
For $\lambda=2$, $N_0=3\cdot32768^2$, $N_k=4^kN_0$, the entire budget of increments is below $8\cdot10^{-5}$. Since $1-r\ge7x$ and $1-s\ge5.5x$ there, $D_0\le2(3e^{-14}+e^{-11})<4\cdot10^{-5}$. This proves the toy analogue of the small-defect bound on every refinement. The estimate is deliberately loose.

For $\lambda=0.1$, the same summability argument works but the limiting defect is
$$
2\log(1+3e^{-8\lambda}+e^{-6\lambda})-\log(1+3e^{-16\lambda}+e^{-12\lambda})>1.
$$
Thus even exact local blocking and vanishing comparison errors can coexist with failure at the chosen physical size. This does not imply gaplessness.

Run `uv run python ym/analysis/q8.py` for smaller starting lattices. The two-dimensional convolution is precisely the step that fails on a four-dimensional grid where a link belongs to six plaquettes. Any four-dimensional analogue must control the resulting interactions among several loops. The [wall calculation](../walls.md) is a place to try that estimate.
