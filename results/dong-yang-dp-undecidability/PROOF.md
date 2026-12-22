# DP color functions and finite quotients

[Dong and Yang, Problem 2](https://arxiv.org/pdf/2105.11081) asks to determine the graphs whose DP color function $P_{DP}(G,q)$ eventually equals the chromatic polynomial $P(G,q)$, or is eventually strictly smaller. [Kaul and Mudrock, Question 7](https://arxiv.org/pdf/1904.07697) asks whether $P_{DP}(G,q)$ is always eventually a polynomial in $q$.

Here $P_{DP}(G,q)$ is the minimum, over all $q$-fold covers of $G$, of the number of proper colorings, and $P(G,q)$ is the count for the trivial cover. Minimizing over partial covers gives the same function.

**Theorem 1 (reduction).** Let $\Gamma=\langle X\mid R\rangle$ be a finite presentation and $g\in X$. There is an explicit finite connected $K_4$-free graph $G=G(R,g)$ such that the following are equivalent.

1. Some finite permutation action of $\Gamma$ moves $g$; equivalently, $g$ has nontrivial image in some finite group.
2. $P_{DP}(G,q)$ is not eventually a polynomial in $q$.
3. $P_{DP}(G,q)<P(G,q)$ for all sufficiently large $q$.
4. $P_{DP}(G,q)$ is not eventually equal to $P(G,q)$.

If 1 fails, then $P_{DP}(G,q)=P(G,q)$ for all large $q$.

**Theorem 2 (quasiperiod eight).** There is a connected $K_4$-free graph $G_8$ with $248$ vertices and $778$ edges such that $P_{DP}(G_8,q)$ is eventually a quasipolynomial of period $8$, every eventual quasiperiod is a multiple of $8$, and $P_{DP}(G_8,q)$ is not eventually a polynomial. For $q>20\cdot2^{778}$ every minimizing cover is flat, and its two loop permutations $a,b$ at the base vertex do not commute.

**Corollary (not formalized).** By [Bridson and Wilton, Theorem A](https://arxiv.org/pdf/1401.2273), no algorithm decides from a finite presentation whether the group has a nontrivial finite quotient, so no algorithm decides condition 1 of Theorem 1 for all pairs $(R,g)$. The graph $G(R,g)$ is produced from $(R,g)$ by a finite explicit procedure. Hence no algorithm decides, for finite connected graphs, whether $P_{DP}$ is eventually a polynomial, eventually equal to $P$, or eventually below $P$. Lean proves Theorem 1; the undecidability input and the computability of $(R,g)\mapsto G(R,g)$ are outside Lean.

## Proof

A $q$-fold cover assigns to each directed edge a permutation of $\{1,\dots,q\}$, with the reverse edge carrying the inverse. A cover is flat if the transport around every triangle is the identity.

**Step 1. Counting.** Partial covers can be completed to full covers without increasing the count, so $P_{DP}$ is the same for both. (`dpMinPartial_eq_dpMin`) Relabeling colors at vertices preserves the count. (`dpCount_gaugeTransform`) Inclusion and exclusion over edge sets $A$ gives
$$
\#\{\text{proper colorings}\}=\sum_{A\subseteq E}(-1)^{|A|}N(A),
$$
where $N(A)$ counts colorings matched along every edge of $A$ and factors over the components of $A$. (`dpCount_eq_sum_powerset`, `N_eq_prod_compN`) Moved counts of products are subadditive, and a product of factors $a_i\le q$ with $q-a_i\le d_i$ satisfies $q^{|S|}-\prod a_i\le q^{|S|-1}\sum d_i$; together they bound $q^{\,n-\operatorname{rank}A}-N(A)$. (`moved_mul_le`, `prod_pow_sub_prod_le`)

**Step 2. Nonflat covers cost more.** Let $G$ be $K_4$-free with at least four vertices and at most one chordless $4$-cycle. If a cover is not flat and $q>3\cdot2^{|E|}$, its count is strictly larger than $P(G,q)$. A nonflat cover has triangle defect at least two, and the single square cannot compensate. (`uniform_nonflat_exclusion`)

**Step 3. The presentation graph.** For a presentation with a marked involution $z$ and further generators, build a bouquet with a $4$-cycle for $z$ and a $7$-cycle for each other generator. For each relator attach three rings along its walk and a tip, which triangulates a disk. Every relator walk has length at least $7$ and no immediate reversals. The graph is connected and $K_4$-free, its only chordless $4$-cycle is the $z$-square, and with $k$ further generators and relator walk lengths $\ell_r$ it has
$$
4+6k+\sum_r(3\ell_r+1)\ \text{vertices},\qquad 4+7k+\sum_r10\,\ell_r\ \text{edges}.
$$
(`presGraph`, `card_presV`, `card_edges_presGraph`, `presGraph_connected`, `presGraph_isK4Free`, `presGraph_chordlessSquares_subset`)

**Step 4. Flat covers are group actions.** Every permutation action of the presented group defines a flat cover, and every flat cover is gauge equivalent to the cover of the action read off its loop transports. (`coverOfAction_isFlat`, `gauge_eq_coverOfAction`)

**Step 5. The leading correction.** For an action with $\rho(z)^2=1$ the count equals
$$
B(q)+\operatorname{fix}(\rho(z))\,q^{\,n-4}+O\big(2^{|E|}(\operatorname{fix}(\rho(z))+1)\,q^{\,n-5}\big),
$$
where $B$ is a polynomial collecting the edge sets of rank at most four with trivial loop images. (`flat_rank4_estimate`, `flat_rank4_of_involution`)

**Step 6. Actions with trivial $z$.** If $\rho(z)=1$ but some generator acts nontrivially, then only single $7$-cycles contribute at rank six, with total $+M\,q^{n-7}$ where $M\ge1$ is the sum of their moved counts. Higher ranks contribute $O(Mq^{n-8})$. So the count exceeds $P(G,q)$ for large $q$. (`flat_branch2_exclusion`, `branch2_of_rho_z_one`)

**Step 7. The extension.** Adjoin fresh generators $h,z$ to $\langle X\mid R\rangle$ with relations $z=[g,h]$ and $z^2=1$, and cyclically reduce the relators. A finite action of the new group moves $z$ if and only if a finite action of $\Gamma$ moves $g$. One direction is restriction. For the other take two copies of an action moving $g$ and let $h$ swap the two copies of one point moved by $g$. (`extendPres`, `exists_action_seeing_z_iff`) Finite permutation actions may be replaced by finite groups. (`hasFinActionSeeingGen_iff_finGroup`)

**Step 8. The dichotomy.** Let $G=G(R,g)$ be the presentation graph of the extension.

If a finite action moves $z$, use regular orbits of that action. On multiples of its order the fixed count of $z$ is zero and the minimum is $B(q)+O(q^{n-5})$, while the trivial cover has fixed count $q$. On odd $q$ the involution $\rho(z)$ has a fixed point, which gives a lower bound $B(q)+q^{n-4}/2$. Two different asymptotics on two progressions exclude a polynomial. (`not_poly_of_two_asymptotics`, `branch1_of_seeing_gen`)

If no finite action moves $z$, every flat cover has trivial $z$. Steps 2 and 6 exclude every cover other than the trivial one up to gauge, so the minimum is eventually $P(G,q)$. (`branch2_of_not_seeing_gen`)

The four equivalences follow. $\qquad\blacksquare$ (`dong_yang_problem2_reduction`)

**Step 9. The $Q_8$ graph.** Apply Step 3 to
$$
Q_8=\langle a,b,z\mid z^2=1,\ a^2=z,\ b^2=z,\ z=[a,b]\rangle .
$$
The graph has $248$ vertices and $778$ edges and is connected and $K_4$-free. (`q8Pres`, `card_q8Graph_vertices`, `card_q8Graph_edges`, `q8Graph_connected`, `q8Graph_isK4Free`) In every action of $Q_8$ the nonidentity elements fix no point moved by $z$, so $8$ divides the number of points moved by $z$. (`q8_eight_dvd_moved_z`) By Step 5 an optimal cover for large $q$ has fixed count of $z$ equal to $q\bmod 8$. (`q8_optimal_f_eq_mod8`) On each residue class finitely many residual actions remain, each giving a polynomial, and a finite list of polynomials is eventually ordered. (`eventually_min_poly_list`, `q8_eventually_quasipolynomial_8`) The coefficients of $q^{n-4}$ on the eight residue classes are distinct, which forces least quasiperiod $8$. (`q8_least_quasiperiod_8`) If $a$ and $b$ commuted then $z=1$, which loses the leading improvement. (`q8_eventual_minimizer_noncommuting`) $\qquad\blacksquare$

## Lean

| File | Content |
|---|---|
| [DPUndecidability.lean](lean/DPUndecidability.lean) | Library root |
| [Basic.lean](lean/DPUndecidability/Basic.lean) | Covers, DP counts, inclusion and exclusion, polynomial asymptotics |
| [Estimates.lean](lean/DPUndecidability/Estimates.lean) | Nonflat exclusion and the flat rank estimates |
| [PresentationGraph.lean](lean/DPUndecidability/PresentationGraph.lean) | The presentation graph, its counts, connectivity, $K_4$-freeness and unique square |
| [FlatCovers.lean](lean/DPUndecidability/FlatCovers.lean) | Flat covers as actions and the two branch estimates |
| [Undecidability.lean](lean/DPUndecidability/Undecidability.lean) | The extension $z=[g,h]$ and the reduction |
| [Q8Counterexample.lean](lean/DPUndecidability/Q8Counterexample.lean) | The $248$-vertex graph with least quasiperiod $8$ |
| [Audit.lean](lean/DPUndecidability/Audit.lean) | Axiom reports for the main theorems |
