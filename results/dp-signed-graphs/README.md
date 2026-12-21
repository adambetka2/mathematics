# DP-Coloring and DP Color Functions of Signed Graphs (`B_q` Hyperoctahedral Covers)

Unconditional Lean 4 formalization of DP-coloring, signed DP color functions, Zaslavsky signed chromatic quasi-polynomials, and signed/dual DP color functions (cf. Mudrock–Sharbel `arXiv:2407.04807` and Zaslavsky 1982).

## Core Structural Discovery: Hyperoctahedral Parity Rigidity

For a finite palette `Fin q`, the canonical signed negation involution `negInv q : Equiv.Perm (Fin q)` pairs `2k ↔ 2k + 1` on even `q = 2k` (fixed-point-free) and fixes `0` while pairing `2k + 1 ↔ 2k + 2` on odd `q = 2k + 1` (`fixedCount_negInv : fixedCount (negInv q) = q % 2`). A signed DP-cover takes edge transitions in the centralizer (hyperoctahedral group)
$$B_q = C_{S_q}(\iota_q) = \{ \pi \in S_q : \pi \circ \iota_q = \iota_q \circ \pi \}.$$
On every **odd** palette `q = 2k + 1`, color `0` is the **unique** fixed point of $\iota_q$, forcing every $\pi \in B_q$ to fix `0` (`signedPerm_fixes_zero_of_odd`), and hence $|\mathrm{Fix}(\pi)| \ge 1$ for every signed cover transition and every cycle holonomy!

## Main Verified Theorems ([`dp_signed.lean`](lean/dp_signed.lean))

1. **Hyperoctahedral Parity Rigidity (`fixedCount_negInv`, `signedPerm_fixes_zero_of_odd`)**:
   `fixedCount (negInv q) = q % 2`, and every $\pi \in B_q$ fixes `0` whenever `q` is odd.
2. **Gauge Invariance, Zaslavsky Switching, and Sandwich (`dpCount_gaugeTransform`, `signedChromCount_switch`, `signedChromCount_of_balanced`, `dp_signed_sandwich`)**:
   - Arbitrary vertex gauge transformations preserve `dpCount`.
   - Zaslavsky vertex switching `(G, s^S)` is a central $\mathbb{Z}_2$-gauge transformation (`g v = negInv q` for `v ∈ S`), immediately proving `χ(G, s^S; q) = χ(G, s; q)` and `χ(G, s; q) = P(G, q)` for every balanced signed graph.
   - Universal sandwich: `P_DP(G, q) ≤ P_DP^{sgn}(G, q) ≤ χ(G, s; q) ≤ P_DP^{*, sgn}(G, q) ≤ P_DP^*(G, q)`.
3. **Exact Holonomy Formula for Every Cycle Cover (`gauge_fix_cycle`, `dpCount_cycle_exact`)**:
   For every $L \ge 3$ and every $q$-cover $\sigma$ of $C_L$,
   $$Z(C_L, \sigma) = (q - 1)^L + (-1)^L \bigl(|\mathrm{Fix}(\operatorname{hol}(\sigma))| - 1\bigr).$$
   Corollary (`signedChromCount_unbalancedCycle`, `unbalanced_cycle_not_eventually_polynomial`): every unbalanced signed cycle $(C_L, -)$ has Zaslavsky quasi-polynomial $\chi(C_L, -; q) = (q - 1)^L + (-1)^L ((q \bmod 2) - 1)$, which is **not** eventually a single polynomial.
4. **Signed DP Color Function of Even Cycles & 4-Vertex Non-Polynomiality (`signedDpMin_evenCycle_exact`, `dpMin_lt_signedDpMin_evenCycle_odd`, `signedDpMin_evenCycle_not_eventually_polynomial`, `signedDpMin_C4_not_eventually_polynomial`)**:
   For every even cycle $C_L$ ($L \ge 4$ even),
   $$P_{\mathrm{DP}}^{\mathrm{sgn}}(C_L, q) = (q - 1)^L + (q \bmod 2) - 1.$$
   Consequently:
   - On every odd $q \ge 3$, $P_{\mathrm{DP}}(C_L, q) = (q - 1)^L - 1 < (q - 1)^L = P_{\mathrm{DP}}^{\mathrm{sgn}}(C_L, q)$ — strictly separating unsigned and signed DP color functions.
   - Already on the **4-vertex** graph $C_4$, the signed DP color function $P_{\mathrm{DP}}^{\mathrm{sgn}}(C_4, q)$ is **not** eventually polynomial (in sharp contrast to unsigned $P_{\mathrm{DP}}(C_4, q) = (q-1)^4 - 1$).
5. **Signed DP Color Function of Odd Cycles (`signedDpMin_oddCycle_exact`)**:
   For every odd $L \ge 3$ and $q \ge 1$, $P_{\mathrm{DP}}^{\mathrm{sgn}}(C_L, q) = P_{\mathrm{DP}}(C_L, q) = P(C_L, q) = (q - 1)^L - (q - 1)$.
6. **Signed Dual DP Color Function & Mudrock–Sharbel Question 4 on $K_3$ (`signedChromCount_allNegK3`, `signedDualDpMax_K3_eq_allNeg`, `dualDpMax_K3_even_eq_allNeg`, `signedDualDpMax_K3_not_eventually_polynomial`)**:
   - Exact all-negative $K_3$ formula: $\chi(K_3, -; q) = q^3 - 3q^2 + 3q - (q \bmod 2)$.
   - For every $q$, $P_{\mathrm{DP}}^{*, \mathrm{sgn}}(K_3, q) = \chi(K_3, -; q)$ (non-eventually-polynomial!).
   - On every even $q = 2\ell$, the unrestricted dual DP color function equals the all-negative signed chromatic quasi-polynomial: $P_{\mathrm{DP}}^*(K_3, 2\ell) = \chi(K_3, -; 2\ell)$ (Mudrock–Sharbel `arXiv:2407.04807` Question 4 for $n = 3$).
7. **Spanning-Tree / Path Gauge Rigidity (`gauge_fix_path`, `signedDpMin_path_eq_chrom`)**:
   Every cover on a path $P_{n+1}$ is gauge-equivalent to the canonical cover, so $P_{\mathrm{DP}}^{\mathrm{sgn}}(P_{n+1}, q) = P(P_{n+1}, q)$.

## Verification

- Standalone `module`-style Lean 4 file (`results/dp-signed-graphs/lean/dp_signed.lean`), compiled with `-DwarningAsError=true`.
- Zero `sorry`, `admit`, `native_decide`, or custom axioms; uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
