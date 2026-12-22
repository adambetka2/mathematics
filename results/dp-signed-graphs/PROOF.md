# DP colorings of signed graphs

The questions come from [Mudrock and Sharbel](https://arxiv.org/abs/2407.04807) on signed DP color functions and from Zaslavsky's signed chromatic polynomial (1982).

**Setting.** Colors are $\{0,\dots,q-1\}$ with the involution $\iota_q$ that pairs $2k\leftrightarrow2k+1$ when $q$ is even, and fixes $0$ and pairs $2k+1\leftrightarrow2k+2$ when $q$ is odd. A cover $\sigma$ of a graph assigns to every oriented edge $uv$ a permutation $\sigma_{uv}$ of the colors with $\sigma_{vu}=\sigma_{uv}^{-1}$. A coloring $c$ is proper if $\sigma_{uv}(c(u))\ne c(v)$ on every edge, and $Z(\sigma)$ is the number of proper colorings. A cover is signed if every $\sigma_{uv}$ commutes with $\iota_q$. Then

* $P(G,q)$ is $Z$ of the identity cover (the chromatic polynomial),
* $\chi(G,s;q)$ is $Z$ of the cover that is the identity on positive edges and $\iota_q$ on negative edges (Zaslavsky's signed chromatic count),
* $P_{DP}$ and $P^*_{DP}$ are the minimum and maximum of $Z$ over all covers,
* $P^{\mathrm{sgn}}_{DP}$ and $P^{*,\mathrm{sgn}}_{DP}$ are the minimum and maximum over signed covers.

For a cover of the cycle $C_L$ let $\mathrm{hol}(\sigma)$ be the product of the permutations around the cycle and $|\mathrm{Fix}|$ its number of fixed points.

**Theorem.**

1. $|\mathrm{Fix}(\iota_q)|=q\bmod2$. For odd $q$ every permutation commuting with $\iota_q$ fixes $0$.
2. $Z$ is invariant under gauge transformations $\sigma_{uv}\mapsto g_v\sigma_{uv}g_u^{-1}$. Switching a signed graph at a vertex set does not change $\chi(G,s;q)$, and $\chi(G,s;q)=P(G,q)$ for balanced signed graphs. For every signed graph
$$
P_{DP}\le P^{\mathrm{sgn}}_{DP}\le\chi(G,s;q)\le P^{*,\mathrm{sgn}}_{DP}\le P^*_{DP}.
$$
3. For $L\ge3$ and every cover $\sigma$ of $C_L$,
$$
Z(\sigma)=(q-1)^L+(-1)^L\big(|\mathrm{Fix}(\mathrm{hol}\,\sigma)|-1\big).
$$
For the unbalanced cycle, $\chi(C_L,-;q)=(q-1)^L+(-1)^L\big((q\bmod2)-1\big)$, which is not eventually a polynomial in $q$.
4. For even $L\ge4$, $P^{\mathrm{sgn}}_{DP}(C_L,q)=(q-1)^L+(q\bmod2)-1$. For odd $q\ge3$, $P_{DP}(C_L,q)<P^{\mathrm{sgn}}_{DP}(C_L,q)$. The function $q\mapsto P^{\mathrm{sgn}}_{DP}(C_L,q)$ is not eventually a polynomial, already for $C_4$.
5. For odd $L\ge3$, $P^{\mathrm{sgn}}_{DP}(C_L,q)=P(C_L,q)=(q-1)^L-(q-1)$.
6. For the triangle, $\chi(K_3,-;q)=q^3-3q^2+3q-(q\bmod2)$ for the all-negative signature, $P^{*,\mathrm{sgn}}_{DP}(K_3,q)=\chi(K_3,-;q)$ for all $q$, and $P^*_{DP}(K_3,2l)=\chi(K_3,-;2l)$. The function $q\mapsto P^{*,\mathrm{sgn}}_{DP}(K_3,q)$ is not eventually a polynomial.
7. Every cover of a path is gauge equivalent to the identity cover. Hence $P_{DP}$, $P^{\mathrm{sgn}}_{DP}$ and $\chi(P_{n+1},s;q)$ all equal $P(P_{n+1},q)$ for every signature.

## Proof

**Step 1. Fixed points of the involution.** A color is fixed by $\iota_q$ only if $q$ is odd and the color is $0$. If $\pi\iota_q=\iota_q\pi$ then $\iota_q(\pi(0))=\pi(\iota_q(0))=\pi(0)$, so $\pi(0)=0$ for odd $q$. (`fixedCount_negInv`, `signedPerm_fixes_zero_of_odd`)

**Step 2. Gauge invariance and switching.** A gauge transformation $g$ maps proper colorings of $\sigma$ bijectively to proper colorings of $g\sigma$ by $c\mapsto(g_vc(v))_v$. (`dpCount_gaugeTransform`) Switching at a set $S$ is the gauge transformation equal to $\iota_q$ on $S$ and to the identity elsewhere. (`signedChromCount_switch`, `signedChromCount_of_balanced`) The sandwich follows because the signed covers form a subset of all covers and contain the canonical signed cover, and all counts are at most $q^{|V|}$. (`dp_signed_sandwich`)

**Step 3. Cycles.** Gauge by the partial products along the path $0,1,\dots,L-1$. This moves the whole cover onto the edge from $L-1$ to $0$, which then carries $\mathrm{hol}(\sigma)$. (`gauge_fix_cycle`) For this twisted cover with $\pi=\mathrm{hol}(\sigma)$, the proper colorings of the path with prescribed end colors $a,b$ are counted by $(J-I)^{L-1}_{ab}$, where
$$
(J-I)^m=\tfrac{(q-1)^m-(-1)^m}{q}\,J+(-1)^mI .
$$
Subtracting the colorings with $c(0)=\pi(c(L-1))$ from $q(q-1)^{L-1}$ gives the formula of item 3. (`dpCount_cycle_exact`) The canonical cover of the unbalanced cycle has holonomy $\iota_q$, and Step 1 gives its count. (`signedChromCount_unbalancedCycle`)

**Step 4. Not eventually polynomial.** If $f(q)$ equals $B(q)$ for even $q$ and $B(q)+c$ for odd $q$ with $c\ne0$, then no polynomial agrees with $f$ for all large $q$, since the difference with $B$ would be a polynomial with infinitely many zeros and infinitely many values $c$. (`not_eventuallyPolynomial_of_parity_jump`, `unbalanced_cycle_not_eventually_polynomial`)

**Step 5. Even cycles.** The holonomy of a signed cover commutes with $\iota_q$. For even $L$ the count is $(q-1)^L+|\mathrm{Fix}|-1$, so the minimum needs the fewest fixed points: none for even $q$, and exactly one for odd $q$ by Step 1. Both are attained by the cover twisted by $\iota_q$. (`signedDpMin_evenCycle_exact`) For odd $q\ge3$ the cyclic shift $x\mapsto x+1$ has no fixed point, so an unsigned cover reaches $(q-1)^L-1$. (`dpMin_lt_signedDpMin_evenCycle_odd`) Step 4 gives the remaining claims. (`signedDpMin_evenCycle_not_eventually_polynomial`, `signedDpMin_C4_not_eventually_polynomial`)

**Step 6. Odd cycles.** For odd $L$ the count is $(q-1)^L-|\mathrm{Fix}|+1$. It is smallest when the holonomy is the identity, which every signed cover with identity permutations attains. (`signedDpMin_oddCycle_exact`)

**Step 7. The triangle.** The all-negative triangle has holonomy $\iota_q^3=\iota_q$, which gives $\chi(K_3,-;q)$. (`signedChromCount_allNegK3`) The maximum of $(q-1)^3-|\mathrm{Fix}|+1$ needs the fewest fixed points. Over signed covers this is $q\bmod2$ by Step 1, attained by the all-negative cover. (`signedDualDpMax_K3_eq_allNeg`) Over all covers with $q$ even the bound $|\mathrm{Fix}|\ge0$ is attained by the same cover. (`dualDpMax_K3_even_eq_allNeg`, `signedDualDpMax_K3_not_eventually_polynomial`)

**Step 8. Paths.** Gauge by the partial products along the path. Every transition becomes the identity. (`gauge_fix_path`, `signedDpMin_path_eq_chrom`) $\qquad\blacksquare$

**Remark.** Lean states item 4 as a strict inequality and item 5 for $P^{\mathrm{sgn}}_{DP}$ only. The formula of item 3 also gives $P_{DP}(C_L,q)=(q-1)^L-1$ for even $L$ and $q\ge2$, and $P_{DP}(C_L,q)=P(C_L,q)$ for odd $L$, but these equalities are not stated as theorems.

## Lean

| File | Content |
|---|---|
| [DPSigned.lean](lean/DPSigned.lean) | Palette involution, covers, gauge transformations, cycle and path formulas, signed and dual DP color functions |
| [Audit.lean](lean/DPSigned/Audit.lean) | Axiom reports for the main theorems |
