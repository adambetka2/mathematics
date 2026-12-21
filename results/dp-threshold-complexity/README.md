# Computational Complexity and Threshold Theory of the DP Color Function Threshold $N(G)$

Unconditional Lean 4 formalization of the exact thresholds governing DP color functions:
- **Equality threshold**: $N(G) = \inf \{ Q_0 \in \mathbb{N} \mid \forall q \ge Q_0,\ P_{\mathrm{DP}}(G, q) = P(G, q) \} \in \mathbb{N} \cup \{\infty\}$,
- **Polynomiality threshold**: $N_{\mathrm{poly}}(G) = \inf \{ Q_0 \in \mathbb{N} \mid \exists P \in \mathbb{R}[X],\ \forall q \ge Q_0,\ P_{\mathrm{DP}}(G, q) = P(q) \}$,
- **Strict-separation threshold**: $N_<(G) = \inf \{ Q_0 \in \mathbb{N} \mid \forall q \ge Q_0,\ P_{\mathrm{DP}}(G, q) < P(G, q) \}$,
- **First-drop witness**: $q_{\mathrm{drop}}(G, Q_0) = \inf \{ q \ge Q_0 \mid P_{\mathrm{DP}}(G, q) < P(G, q) \}$.

## Main Verified Theorems

### 1. Direct Undecidability & Busy-Beaver Uncomputability Bridge ([`dp_threshold_bridge.lean`](lean/dp_threshold_bridge.lean))
Directly imports `DPUndecidability` (`results/dong-yang-dp-undecidability/`):
- **$\Pi_1^0$-Hardness / Undecidability of Finiteness (`eqThreshold_lt_top_iff_not_seeing_gen`, `polyThreshold_lt_top_iff_not_seeing_gen`, `ltThreshold_lt_top_iff_seeing_gen`)**:
  For every finite group presentation $R$ and marked generator $g$,
  $$N(G(R, g)) < \infty \iff N_{\mathrm{poly}}(G(R, g)) < \infty \iff \neg\,\mathrm{HasFinActionSeeingGen}(R, g).$$
  Combined with Bridson–Wilton Theorem A, deciding whether $N(G) < \infty$ (or $N_{\mathrm{poly}}(G) < \infty$) is undecidable ($\Pi_1^0$-hard).
- **Explicit Branch-2 Upper Bound (`dpMin_eq_chrom_of_branch2Bound`, `eqThreshold_branch2_le`)**:
  Whenever $\neg\,\mathrm{HasFinActionSeeingGen}(R, g)$,
  $$N(G(R, g)) \le \max\!\Bigl(3 \cdot 2^E,\; 2^E \cdot E \cdot (2n + 1) \cdot \bigl(1 + \sum_r \ell_r\bigr)\Bigr) + 1.$$
- **Busy-Beaver / Non-Computable Growth of $N_<(G)$ (`ltThreshold_bound_decides_finAction`)**:
  For ANY function $B : \mathbb{N} \to \mathbb{N}$ upper-bounding $N_<(G)$ on graphs with eventual strict separation, evaluating the single finite comparison $P_{\mathrm{DP}}(G(R, g), q_*) < P(G(R, g), q_*)$ at $q_* = \max(B(|V(G)|), \mathrm{branch2Bound}(R, g))$ decides `HasFinActionSeeingGen R g`. Thus NO computable function of $|V(G)|$ can upper-bound $N_<(G)$.
- **No Computable Bounded Certification of $N(G) < \infty$ (`firstDrop_bound_decides_finAction`)**:
  Even the first strict drop above $\mathrm{branch2Bound}$ grows faster than every computable function of $|V(G)|$; verifying $P_{\mathrm{DP}}(G, q) = P(G, q)$ up to ANY computable horizon $B(|V(G)|)$ cannot certify $N(G) < \infty$.

### 2. Effective Upper Bounds, #P-Hardness Above $N(H)$, and Unbounded Finite Thresholds ([`dp_threshold.lean`](lean/dp_threshold.lean))
Standalone Lean 4 `module`:
- **Partial-Cover Completion Invariance (`dpMinPartial_eq_dpMin`)**:
  Arbitrary partial $q$-fold covers (`PartialCover`) attain the exact same minimum `dpMinPartial G q = dpMin G q` as full covers.
- **Abstract Dichotomy Principles (`ltThreshold_bound_decides_of_dichotomy`, `firstDrop_bound_decides_of_dichotomy`)**.
- **Exact Whitney Inclusion–Exclusion & Chromatic Polynomial (`dpCount_eq_sum_powerset`, `chromCount_eq_chromPoly`, `chromPoly_natDegree_le`)**.
- **Cone-Join Effective Threshold & Unique Extremal Cover Rigidity (`coneJoin_dpCount_rigidity`, `coneJoin_eqThreshold_le`, `coneJoin_eqThreshold_lt_top`)**:
  For EVERY finite simple graph $G$ on $n$ vertices,
  $$N(G \vee K_1) \le 2^{|E(G \vee K_1)|} \cdot n + 1 < \infty,$$
  and for every $q > 2^{|E(G \vee K_1)|} \cdot n$, every non-canonical-gauge cover $\sigma$ satisfies strictly $P(G \vee K_1, q) < Z(G \vee K_1, \sigma)$.
- **#P-Hardness Polynomial-Interpolation Reduction Above $N(H)$ (`coneJoin_reconstructs_chromPoly`, `coneJoin_reconstructs_chrom_at_three`)**:
  Evaluating $P_{\mathrm{DP}}(G \vee K_1, m)$ at ANY $|V(G)| + 1$ distinct integers $m \ge N(G \vee K_1) + 1$ uniquely determines the entire chromatic polynomial $P(G, X) \in \mathbb{R}[X]$ (and in particular the #P-complete count $P(G, 3)$).
- **Explicit Infinite Family with Exact Constant $\chi(G_k) = 3$ and Unbounded Finite Threshold (`unbounded_finite_eqThreshold_chi3`, `chromCount_unboundedCone_two_eq_zero`, `unbounded_finite_eqThreshold_chi3_exact`)**:
  For every $k \ge 2$, the explicit cone-join complete bipartite graph $G_k = K_{k, (k+1)^k} \vee K_1$ has exact chromatic number $\chi(G_k) = 3$ (`chromCount G_k 2 = 0` and `0 < chromCount G_k 3`), admits an explicit cyclic-shift $(k+1)$-cover with zero proper colorings (`dpMin_unboundedCone_eq_zero`, also over partial covers via `dpMinPartial_eq_dpMin`), and satisfies BOTH $N(G_k) < \infty$ AND $N(G_k) \ge k + 2$.
- **Exact Zero Threshold for Complete Graphs (`dpMin_complete_eq_chromCount`, `eqThreshold_complete_eq_zero`)**:
  $N(K_n) = 0$ for every $n \in \mathbb{N}$.

## Verification

- Both `dp_threshold.lean` (`module`, 25 audited roots in [`dp_threshold/audit.lean`](lean/dp_threshold/audit.lean)) and `dp_threshold_bridge.lean` (direct `dp_undecidability` bridge, 7 audited roots in [`dp_threshold_bridge/audit.lean`](lean/dp_threshold_bridge/audit.lean)) compile under `-DwarningAsError=true` with zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only (32 audited theorems total).
