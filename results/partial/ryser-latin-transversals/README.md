# ProofAtlas #479 & #485 — Ryser & Ryser–Brualdi–Stein Latin Square Transversal Conjectures (Reconstructed Partial Attack)

- **ProofAtlas IDs:** `#479` ([Ryser odd-order transversals](https://www.proofatlas.ai/open-problems/#problem-ryser-conjecture-on-transversals-in-odd-order-latin-squares)) & `#485` ([Ryser–Brualdi–Stein partial transversals](https://www.proofatlas.ai/open-problems/#problem-ryser-brualdi-stein-partial-transversal-conjecture))
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/ryser_lr_exp/` directory (`b73579f6`, subagent `86d28ca6`). **Partial** (10-core C Meet-in-the-Middle exact bitmask engines across ~6M evaluations).

## Key Findings
- **Positive Controls:** Exact match to OEIS A006717 for $\mathbb{Z}_3\dots \mathbb{Z}_{13}$ (`3, 0, 15, 0, 133, 0, 2025, 0, 37851, 0, 1030367`) and instant recovery of $t(5)=3, t(7)=3$.
- **#479 ($n = 9, 11, 13$):**
  - Proved exhaustively that the 5-bad-cell $\mathbb{Z}_4$-subsquare parity family bottoms out at `83` on $n=9$ (falsifying that $t(9)=68$ lives in that basin).
  - Reached **`1,737`** transversals at $n=11$ (vs `37,851` for $\mathbb{Z}_{11}$) and **`51,939`** at $n=13$ (vs `1,030,367` for $\mathbb{Z}_{13}$).
- **#485 ($n = 6, 8, 10, 12$):** Exact MitM partial transversal counts hit **`216`** ($S_3$, $n=6$), **`3,072`** ($\mathbb{Z}_2^3$, $n=8$), **`82,000`** ($D_5$, $n=10$), and **`2,377,728`** ($\mathbb{Z}_2 \times \mathbb{Z}_6$, $n=12$).

## Reconstructed Code (`experiments/`)
9 C engines: `latin_validate.c`, `latin_search.c`, `latin_v2.c`, `latin_v3_semi.c`, `latin_v4_ils.c`, `latin_v5_semi_search.c`, `latin_v6.c`, `test_n9_68.c`, `test_n11_5x5sub.c`.
