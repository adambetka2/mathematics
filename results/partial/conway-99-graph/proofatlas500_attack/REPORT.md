# Reconstructed ProofAtlas500 Full-Resolution Follow-Up — Conway's 99-Graph (Famous #63)

Reconstructed verbatim from Neon's coordinator hands-on attack in `b73579f6` (steps 2269–2297).

## Key Equations & Exact Algebraic/Flag-Algebra Findings

1. **Forced Exact Spectrum of the 84-Vertex Second Subconstituent $H = G[M(u)]$:**
   - Relative to any vertex $u$: $N(u) \cong 7 K_2$ (14 vertices), $M(u)$ has 84 vertices bijecting to non-adjacent pairs $\{a,b\} \subset N(u)$ with incidence matrix $B \in \{0,1\}^{14 \times 84}$.
   - Exact matrix identities: $A_M^2 + A_M = 12 I + 2 J - B^T B$, $B A_M = C_{14} B$.
   - Forced spectrum of $A_M$: **`12^1, 0^7, (-2)^6`** on $\operatorname{col}(B^T)$ (dim 14) and **`3^{40}, (-4)^{30}`** on $\ker(B)$ (dim 70).
2. **Exact 2-Adic / $\mathbb{F}_2$ Spectral Projection Ranks:**
   - $63 P_{54} = 36 I + 9 A - 2 J \implies \operatorname{rank}_{\mathbb{F}_2}(A) = 54$;
   - $77 P_{44} = 33 I - 11 A + J \implies \operatorname{rank}_{\mathbb{F}_2}(I + A + J) = 44$;
   - $\operatorname{rank}_{\mathbb{F}_2}(B) = 13$, $\operatorname{rank}_{\mathbb{F}_2}(B^T A_N B) = 12$.
3. **6-Class $B_7$ Association Scheme on $M(u)$:** Common eigenspace dimensions `[14, 35, 21, 6, 7, 1]` with exact $P$-matrix; Haemers bound shows any induced $K_3 \square K_3$ in $\mathrm{srg}(99,14,1,2)$ has every external vertex adjacent to **exactly 1** vertex of $K_3 \square K_3$.
4. **Exact 4-, 5-, and 6-Vertex Flag Algebra LP & PSD Feasibility:**
   - All 11 four-vertex counts are 100% forced (`C4=2079, Paw=8316, Claw=27720, K3+K1=13860, P4=91476, 2K2=135135, P3+K1=507276, K2+2K1=1501038, I4=1477476`).
   - **5-vertex LP (21 valid graphs):** Rank 21, **0 DOF**, uniquely feasible and all four $8 \times 8$ 3-vertex-type moment matrices are PSD!
   - **6-vertex LP (62 valid graphs):** Rank 61, **1 DOF** ($P = \#\text{prisms} \in [0, 1386]$); all 4-vertex-type ($16 \times 16$) and 2-vertex-type ($20 \times 20$) moment matrices remain PSD across the entire interval $P \in [0, 1386]$ (validated against exact positive control $K_3 \square K_3$).
5. **18M-Flip C Local Search on $H = G[M(u)]$ (`search84.c`):** 12 restarts stalled at global best energy `E = 4660` (`E_R = 3228, E_BA = 358`).

## Reconstructed Code
- `search84.c` + 11 spectral / $B_7$ / Flag-Algebra LP & PSD Python scripts (`step2269`–`step2294`).
