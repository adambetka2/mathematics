# Kaul–Mudrock Extremal DP-Covers: Asymptotics, Cone Joins, and Non-Adherence

This self-contained, unconditional Lean 4 `module` package ([km_extremal.lean](lean/km_extremal.lean)) formalizes the resolutions (with strengthened uniqueness, explicit girth-$g$ bounds, and partial-cover equivalence) of the extremal-cover questions from:

> H. Kaul and J. A. Mudrock, *On the chromatic polynomial and counting DP-colorings of graphs*, `arXiv:1904.07697` (v1 & v2; published in *Adv. Appl. Math.* **123** (2021), 102131).

**Literature status:** In the published literature, v1 Q8 / v2 Q9 and v1 Q11 / v2 Q12 were proved by J. A. Mudrock and S. Thomason (*Answers to two questions on the DP color function*, `arXiv:2005.13426`, *Electron. J. Combin.* **28**(2) (2021), P2.24), and v2 Q15 was disproved by M. Bui, H. Kaul, M. Maxfield, J. A. Mudrock, P. Shin, and S. Thomason (*Non-chromatic-adherence of the DP color function via generalized theta graphs*, `arXiv:2110.04425`, *Graphs Combin.* **39** (2023), 108). This package gives a self-contained Lean 4 formalization of these results, including unique extremal cover rigidity for $G \vee K_1$, explicit girth-$g$ asymptotics, and a connected $\chi = 3$ counterexample to v2 Q15 over both full and arbitrary partial DP-covers.

## Exact Literature Mapping (`arXiv:1904.07697` v1 vs. v2 / published)

In the LaTeX source of `arXiv:1904.07697`, `\newtheorem{ques}[thm]{Question}` shares the theorem counter, shifting question numbers by +1 between v1 and v2/published:

| Question in `arXiv:1904.07697` | Label | Statement | Resolution |
|---|---|---|---|
| v1 Q6 / v2 Q7 | `ques: polynomial` | Is $P_{DP}(G, m)$ eventually polynomial? | **FALSE** (previously proved in `results/kaul-mudrock-dp-coloring/` and `results/dong-yang-dp-undecidability/`). |
| **v1 Q8 / v2 Q9** | `ques: asymptotic` | For every $n$-vertex graph $G$, is $P(G, m) - P_{DP}(G, m) = O(m^{n-3})$ as $m \to \infty$? | **TRUE** — proved unconditionally with explicit constant $2^{|E(G)|}$ for all $m \ge 1$ ([kaul_mudrock_q9_asymptotic_bound](lean/km_extremal.lean#L2207-L2210)). |
| **Thm 5 & Cor 6** | girth-$g$ asymptotics | Sharp girth-$g$ separation: $O(m^{n-g})$ for odd girth $g$, and $\Theta(m^{n-g+1})$ strict separation for even girth $g$. | **PROVED** unconditionally ([odd_girth_asymptotic_bound](lean/km_extremal.lean#L2148-L2202), [even_girth_strict_separation](lean/km_extremal.lean#L2216-L2501), [even_girth_dpMin_lt_chromCount](lean/km_extremal.lean#L2506-L2520)). |
| **v1 Q11 / v2 Q12** | `ques: join` | For every graph $G$, do there exist $p, N \in \mathbb{N}$ such that $P_{DP}(G \vee K_p, m) = P(G \vee K_p, m)$ for all $m \ge N$? | **TRUE (strengthened to $p = 1$ + unique extremal cover rigidity)** for all $m \ge 2^{|E(G \vee K_1)|}$ ([kaul_mudrock_q12_cone_join_exact](lean/km_extremal.lean#L3054-L3060), [kaul_mudrock_q12_unique_extremal](lean/km_extremal.lean#L3066-L3070), [kaul_mudrock_q12_cone_join_gt_bound](lean/km_extremal.lean#L3075-L3092)). |
| **v2 Q15** (6th question) | `ques: mono` | If $P_{DP}(G, m_0) = P(G, m_0)$ for some $m_0 \ge \chi(G)$, is $P_{DP}(G, m) = P(G, m)$ for all $m \ge m_0$? | **FALSE** (published: Bui et al. 2023) — formalized via the connected 10-vertex generalized theta graph $G_{10} = \Theta(2, 3, 3, 4)$ with $\chi(G_{10}) = 3$, $P_{DP}(G_{10}, 3) = P(G_{10}, 3) = 414$, and $P_{DP}(G_{10}, m) < P(G_{10}, m)$ for **all** $m \ge 4$ ([kaul_mudrock_q15_not_chromatic_adherent](lean/km_extremal.lean), [kaul_mudrock_q15_disproof](lean/km_extremal.lean), [G10_connected](lean/km_extremal.lean), [kaul_mudrock_q15_disproof_connected](lean/km_extremal.lean)). |

## Formalized Results (`namespace KMExtremal`)

All proofs live in [km_extremal.lean](lean/km_extremal.lean) (with type-signature & `#print axioms` audit in [audit.lean](lean/km_extremal/audit.lean)):

1. **Core Extremal-Cover & Gauge-Frame Engine** ([km_extremal.lean](lean/km_extremal.lean#L50-L1712)):
   - Full and partial `q`-fold DP-covers (`FinGraph`, `Cover`, `PartialCover`, `Proper`, `ProperPartial`, `dpCount`, `dpMin`, `dpMinPartial`, `chromCount`) and [dpMinPartial_eq_dpMin](lean/km_extremal.lean#L295-L315).
   - Gauge equivalence (`gaugeTransform`, `GaugeEquiv`) and exact gauge invariance [dpCount_gaugeTransform](lean/km_extremal.lean#L318-L334).
   - Whitney inclusion–exclusion [dpCount_eq_sum_powerset](lean/km_extremal.lean#L582-L647) and [chromCount_eq_sum_powerset](lean/km_extremal.lean#L1289-L1297).
   - Component factorization [N_eq_prod_compN](lean/km_extremal.lean#L997-L1034), upper bound `N_le_pow_comps`, exact forest count [N_forest](lean/km_extremal.lean#L1366-L1389), exact triangle count [N_triangle](lean/km_extremal.lean#L1427-L1616), and union-bound Inequality (1) ([prod_pow_sub_prod_le](lean/km_extremal.lean#L477-L517), [pow_comps_sub_N_le_sum_edge_moved](lean/km_extremal.lean#L1647-L1670), [pow_comps_sub_N_le_sum_tree_loops](lean/km_extremal.lean#L1675-L1712)).

2. **Kaul–Mudrock v1 Q8 / v2 Q9 & Sharp Girth-$g$ Asymptotics** ([km_extremal.lean](lean/km_extremal.lean#L1714-L2524)):
   - Simple cycle extraction from any non-forest (`exists_cycle_in_comp_of_not_forest`) and exact rank-$(g-1)$ chordless $g$-cycle classification (`rank_ge_of_not_forest_of_girth`, `card_eq_g_of_rank_eq_g_sub_one`).
   - [odd_girth_asymptotic_bound](lean/km_extremal.lean#L2148-L2202): for odd $g \ge 3$ and girth $\ge g$, $P(G, q) - P_{DP}(G, q) \le 2^{|E(G)|} q^{n-g}$ for all $q \ge 1$.
   - [kaul_mudrock_q9_asymptotic_bound](lean/km_extremal.lean#L2207-L2210): the $g = 3$ specialization $P(G, q) - P_{DP}(G, q) \le 2^{|E(G)|} q^{n-3}$ for every simple graph on $n \ge 3$ vertices and all $q \ge 1$.
   - [even_girth_strict_separation](lean/km_extremal.lean#L2216-L2501) & [even_girth_dpMin_lt_chromCount](lean/km_extremal.lean#L2506-L2520): twisting a single edge of a $g$-cycle ($g \ge 4$ even) by a derangement yields $P(G, q) - P_{DP}(G, q) \ge q^{n-g+1} - 2^{|E(G)|} q^{n-g}$ for all $q \ge 2$, hence $P_{DP}(G, q) < P(G, q)$ for all $q > 2^{|E(G)|}$.

3. **Kaul–Mudrock v1 Q11 / v2 Q12: Cone Join Exactness & Unique Extremal Cover Rigidity** ([km_extremal.lean](lean/km_extremal.lean#L2526-L3094)):
   - Cone join `coneJoin G : FinGraph (Option V)` and apex star gauge fixing (`apexGauge`, `apexNormalize`, `apexNormalize_apex_one`, `apexNormalize_eq_canonical_iff`).
   - [coneJoin_dpCount_rigidity](lean/km_extremal.lean#L2717-L3049): in apex gauge, apex triangles contribute $+D_{\mathrm{cone}}(\sigma') q^{n-2}$ to $Z(\sigma) - P(G \vee K_1, q)$, while every rank-$\ge 3$ subset loses at most $D_{\mathrm{cone}}(\sigma') q^{n-3}$ by `pow_comps_sub_N_le_sum_edge_moved`.
   - [kaul_mudrock_q12_cone_join_exact](lean/km_extremal.lean#L3054-L3060), [kaul_mudrock_q12_unique_extremal](lean/km_extremal.lean#L3066-L3070), and [kaul_mudrock_q12_cone_join_gt_bound](lean/km_extremal.lean#L3075-L3092): for every finite simple graph $G$ and every $q \ge 2^{|V| + |E(G)|} = 2^{|E(G \vee K_1)|}$ (in particular $q > 2^{|E(G \vee K_1)|} \cdot |E(G \vee K_1)|$), `dpMin (coneJoin G) q = chromCount (coneJoin G) q` and every cover not gauge-equivalent to `canonicalCover` has strictly larger DP count.

4. **Kaul–Mudrock v2 Q15: Exact Generalized Theta Theory & Disproof of Chromatic-Adherence** ([km_extremal.lean](lean/km_extremal.lean#L3099-L4043)):
   - Computable path-coloring weights `pathD`, `pathO`, `pathW` with closed forms [pathDO_closed_int](lean/km_extremal.lean#L3140-L3161) and exact bijection [card_pathProper](lean/km_extremal.lean#L3447-L3529).
   - 4-path generalized theta graph `Theta4 l₁ l₂ l₃ l₄` with exact gauge reduction [theta4_gauge_normalize](lean/km_extremal.lean#L3701-L3837), exact DP count [dpCount_theta4Cover](lean/km_extremal.lean#L3545-L3683), and exact cyclic-shift minimum [theta4_dpMin_eq](lean/km_extremal.lean#L3897-L3939).
   - 10-vertex counterexample $G_{10} = \Theta(2, 3, 3, 4)$:
     - `card_G10V`: $|V(G_{10})| = 10$;
     - `G10_has_five_cycle` & `chromCount_G10_two`: $G_{10}$ contains $C_5$ and $P(G_{10}, 2) = 0$;
     - `chromCount_G10_three` & `dpMin_G10_three`: $P_{DP}(G_{10}, 3) = P(G_{10}, 3) = 414$ (so $\chi(G_{10}) = 3$, verified via kernel `decide` over all 27 triples `thetaF 2 3 3 4 3 0 y₂ y₃ y₄ ≥ 138`);
     - `chromCount_G10_four` & `dpMin_G10_four_le`: at $q = 4$, $P_{DP}(G_{10}, 4) \le 32552 < 32592 = P(G_{10}, 4)$;
     - [thetaF_2334_shift_lt](lean/km_extremal.lean#L3198-L3272) & [dpMin_G10_lt_chromCount_of_ge_four](lean/km_extremal.lean#L3997-L4008): for **all** $q = r + 4 \ge 4$, the single-path shift $(0, 0, 0, 1)$ beats the canonical cover by $q(r^4 + 8r^3 + 23r^2 + 27r + 10) > 0$, yielding [kaul_mudrock_q15_not_chromatic_adherent](lean/km_extremal.lean#L4014-L4024) and [kaul_mudrock_q15_disproof](lean/km_extremal.lean#L4030-L4039).

     - `G10_connected` & `kaul_mudrock_q15_disproof_connected`: packages explicit connectedness of $G_{10}$, exact $\chi(G_{10}) = 3$ ($P(G_{10}, 2) = 0 < 414 = P(G_{10}, 3)$), and simultaneous full/partial cover witnesses (`dpMin` and `dpMinPartial`).

## Verification

Compiled cleanly with Lean 4.38 (`leanprover/lean4:nightly-2026-12-13`):

```sh
lake build Res_km_extremal
lake env lean -DwarningAsError=true --root=results/kaul-mudrock-extremal-covers/lean results/kaul-mudrock-extremal-covers/lean/km_extremal/audit.lean
```

- **Exit code**: `0` (zero errors, zero warnings).
- **Forbidden tokens**: `0` occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom`.
- **Axioms**: Every exported theorem (all 34 audited theorems in [audit.lean](lean/km_extremal/audit.lean)) depends exclusively on Lean's standard foundations `[propext, Classical.choice, Quot.sound]`.
