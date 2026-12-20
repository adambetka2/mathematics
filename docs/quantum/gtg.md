# Dynamical Gauge Tensor Geometry

[Lean entry point](../../quantum/lean/gromov/quantum/gtg.lean) · [PDEs, chaos and vacuum](gtg-evolution.md) · [Yang–Mills adapter](../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_dynamics.lean) · [Experiments](../../quantum/experiments/gtg_dynamics.py) · [Output](../../quantum/data/gtg-dynamics.txt)

The practical question is how much of a defect survives the corrections we allow, and how much of a state our surviving probes can detect. Both estimates use the same finite family of vectors in a real inner product space. Completeness enters only when needed to obtain a projection. The transfer results use the existing positive, symmetric vacuum block.

## One geometry, two applications

Write $Wc=\sum_i c_i w_i$, $P(c)=\sum_i c_i^2$ and $r_i(x)=\langle w_i,x\rangle$. An overlap budget $L$ means $\|Wc\|^2\le L P(c)$ for **every** coefficient vector. A maximum absolute row sum of the Gram matrix suffices. Matching the coefficients to the responses gives $\langle Wr(x),x\rangle=P(r(x))$. This works for redundant families and singular Gram matrices.

* **Static obstruction.** If the probes annihilate the allowed repair space $U$, then $P(r(x))\le L\|x-u\|^2$ for every $u\in U$. For $x=B(tv,tv)$ and $U=\operatorname{ran}D$, this gives a quartic lower bound $t^4 P(r(B(v,v)))/L$ after any second-order correction. The application supplies the Taylor coefficient $B$, the tangent condition and the allowed $D$. A bound on the full nonlinear remainder is a separate problem.
* **Transfer loss.** Let $w_i$ live in a trial space and $j_i$ in the state space. Write $Jc=\sum_i c_i j_i$. Joint testing means $2\langle Jc,x\rangle^2\le\|Wc\|^2(\|x\|^2-\|Tx\|^2)$. Matching to $r_i=\langle j_i,x\rangle$ now gives

$$
2\sum_i r_i^2 \le L(\|x\|^2-\|Tx\|^2).
$$

A lower bound $\sum_i r_i^2\ge a\|x\|^2$ for every centered state yields the existing `Transfer.Coercive` conclusion with constant $a/L$. One way to get $a$ is to reconstruct each centered $x$ with $\|Jc-x\|^2+sP(c)\le\eta\|x\|^2$. Then $a=s(1-\eta)$. Positive $s$ and $\eta<1$ are needed for a positive certificate. A finite family cannot cover an infinite-dimensional centered space. In that case use the observable result below or prove a uniform estimate on approximating spaces.

### What constitutes a valid test?

[Odd traces](../../quantum/lean/gromov/quantum/odd.lean) give joint testing if the trace identity holds for all mixtures. Separate diagonal identities leave the cross terms unverified. Alternatively an endpoint difference $d(x)$ with squared norm twice the loss and pairings $\langle w_i,d(x)\rangle=2\langle j_i,x\rangle$ suffices. Subtracting projections of the probes onto directions orthogonal to every $d(x)$ preserves all sources and reduces the cost of each mixture by exactly the squared norm removed.

### How refinement enters

For nested subspaces $U_n$ subtract the best fit in $U_n$ from each probe in $U_{n+1}$. These residuals are orthogonal across levels. A common within-level absolute row budget therefore controls the full family at **any finite depth**. The resulting sources must still satisfy joint testing and coverage. When the discarded part couples to the endpoint differences, recompute the sources.

For a single observable $x$, take $D_n=\|T^n x\|^2$. It suffices at arbitrarily late $n$ to have $2\sum_i r_i(T^n x)^2\ge L(1-q)D_n$ with the same $0\le q<1$. The dimension, sources and budget can change at every hit. Symmetry gives $D_{n+1}^2\le D_nD_{n+2}$. Propagating the successful bound backwards gives $D_n\le q^nD_0$ for all $n$, including zero correlations. This certifies the selected orbit only.

## Lean module map

| File | Main use |
|---|---|
| [repair](../../quantum/lean/gromov/quantum/gtg/repair.lean) | Normal equations, joint elimination, isometric transport, shared corrections |
| [collective](../../quantum/lean/gromov/quantum/gtg/collective.lean) | Gram budgets, matched coefficients and dual residual bounds |
| [obstruction](../../quantum/lean/gromov/quantum/gtg/obstruction.lean) | Projection, exact dual alternative for attained fits, quadratic jets |
| [dynamics](../../quantum/lean/gromov/quantum/gtg/dynamics.lean) | Odd and endpoint tests, removal of silent directions, loss and coercivity |
| [reconstruction](../../quantum/lean/gromov/quantum/gtg/reconstruction.lean) | Lower coverage from penalized reconstruction |
| [scales](../../quantum/lean/gromov/quantum/gtg/scales.lean) | Nested projections and depth-independent overlap |
| [orbit](../../quantum/lean/gromov/quantum/gtg/orbit.lean) | Sparse contraction measurements and geometric decay |

## Wilson stress application

The [stress adapter](../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_dynamics.lean) combines GTGPacking.translate_test with StressLimit.drop and one_step. At a fixed time $n$, the score envelope $S$ must bound every trial in the probe span and obey the finite-box estimates. On frequent cutoffs the packed response must reach $\epsilon A$ where $A\to D_n$. The limits, estimates and successes use one filter. For the Wilson application choose the [ordered period and mesh filter](../ym/wightman/stress-innovation.md). The two-step drop is $D_{n+2}\le(1-\epsilon)D_n$. With reflection and arbitrarily late hits, $D_n\le(1-\epsilon)^{n/2}D_0$.

**Open input.** Construct admissible Wilson probes, justify their score envelope and prove a uniform positive captured fraction along that refinement. The adapter treats real probe spaces. Using real components of complex trials requires checking the corresponding pairing and norm bounds. The rate above is per index of the stress sequence. Conversion to physical time and identification of the vacuum sector require the separate Yang–Mills argument.

The [stress sequence proof](../../ym/lean/wightman/shift_gtg.lean) integrates reflection over the phases and checks log-convexity. Applying recurrence after each time shift promotes the recurring gain to a bound at every fixed separation. The [status note](../ym/status.md#what-the-vacuum-must-predict) gives a separate, sharper threshold for the normalized second difference. That threshold applies to a different quantity from the slab score.

## Reproduce the checks

    ./verify.sh gtg-dynamics
    ./verify.sh gtg-stress-dynamics
    CHECK_SHIFT=gtg sh checks/openai_continuum.sh
    uv run python quantum/experiments/gtg_dynamics.py

The NumPy experiment uses lazy symmetric walks on the quaternion group and cycles. For $P=T^2$ each unordered edge gives an antisymmetric word with values $\pm\sqrt{n/(2P_{ab})}$. Conditional means at the first endpoint give the source vectors. The code checks the full matrix identity $2J J^*=I-P$ in the column convention above. Duplicate probes leave the bound unchanged. Projecting out the response of one slow mode destroys its certificate while leaving other responses.

The dyadic experiment groups the edge list into intervals, purely as a test of nested subspaces. Across five to nine levels the raw row budget rises from 11.24 to 52.21. Removing the parent projections keeps it at 1 and preserves the full loss matrix. On cycles the slowest centered loss still falls from 0.27145 to 0.00120. Even perfect control of overlap can coexist with vanishing coverage.
