# Pinned Wightman continuum routes

All continuum reductions below take an upstream realizing Wilson run `r : run.Realizes B` (`OpenAI-YM-20261104`, pinned commit `c1bb5a5566b2bad9d593980d470439f815895317`) and prove a sharp positive mass gap `Edge T γ` in the selected Wightman theory for every compact simple matrix gauge group.

## Direct routes to `Edge T γ`

| Route | Lean file | Required Wilson-measure input | Replay |
| --- | --- | --- | --- |
| **Disjunctive closure** | [shift_closure.lean](../lean/wightman/shift_closure.lean) | Either `FiniteDrops` (single stress pair) OR `Test` (shifted seam) on the same realizing run | `CHECK_SHIFT=closure sh checks/openai_continuum.sh` |
| **Single stress pair** | [shift_stress.lean](../lean/wightman/shift_stress.lean) | `∃γ>0 ∃^∞ n ∃^∞ j ∃^∞ N, e^γ B_{n+1}(j,N) ≤ B_n(j,N)` for one reflected `T_{00}` spatial difference | `CHECK_SHIFT=stress sh checks/openai_continuum.sh` |
| **Odd-slab dGTG packing** | [shift_gtg.lean](../lean/wightman/shift_gtg.lean) | Recurring finite odd-slab score fraction `0 < ε < 1` (`2 r^* G^† r ≥ η B_n`) | `CHECK_SHIFT=gtg sh checks/openai_continuum.sh` |
| **Transverse block overlap** | [shift_block.lean](../lean/wightman/shift_block.lean) | Unit trial `z` with `K+1` orthogonal translates at `b√t` achieving `|⟨z,F_n⟩|² ≥ (a + 1/K)‖F_n‖²` | `CHECK_SHIFT=block sh checks/openai_continuum.sh` |
| **Moving-separation register** | [shift_register.lean](../lean/wightman/shift_register.lean) | Single successful comparison at growing separation `m' = ⌊R/8⌋` per good box | `CHECK_SHIFT=register sh checks/openai_continuum.sh` |
| **Harmonic pin contraction** | [shift_detector_coupling.lean](../lean/wightman/shift_detector_coupling.lean) | Harmonic-sum capture `∑ p_n = ∞` on a contracting pin event `W` | `CHECK_SHIFT=stress sh checks/openai_continuum.sh` |
| **Shifted Wilson seam** | [shift_edge.lean](../lean/wightman/shift_edge.lean) | `e^{γ R_p} · 2(1 - Z_{D_N}/Z) ≤ A` (or `UniformScaleAnomalyShield` via `shift_pass_of_rg_scale_anomaly`) | `CHECK_SHIFT=edge sh checks/openai_continuum.sh` |
| **Unselected Euclidean words** | [shift_mean.lean](../lean/wightman/shift_mean.lean) | Sparse bound `e^{γ n} D_U(n) ≤ M_U` per padded word `U` | `CHECK_SHIFT=mean sh checks/openai_continuum.sh` |
| **Three correlation drops** | [realized_drops.lean](../lean/wightman/realized_drops.lean) | Exact `↔`: `L_w(n+2) ≤ ½ L_w(n+1)` for every cyclic word at one common step `a` | `CHECK_WORD_DROPS=1 CHECK_SHIFT=full sh checks/openai_continuum.sh` |

Pass a local `OpenAI-YM-20261104/lean` path as the final argument to any script to run offline. Detailed notes live in [docs/ym/status.md](../../docs/ym/status.md) and [docs/ym/wightman.md](../../docs/ym/wightman.md).
