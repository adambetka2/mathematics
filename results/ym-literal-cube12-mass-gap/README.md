# Pure-Lean 4 Literal 4D Wilson $SU(2)$ Mass Gap at $\beta = 17/50 = 0.340$ (12-Link BCC Cube)

100% pure-Lean 4, zero-external-software formal proof upgrading the unconditional literal 4D Wilson $SU(2)$ lattice mass gap from $\beta = 31/100 = 0.310$ (`Res_ym_literal_4d_su2_mass_gap`) to **$\beta = 17/50 = 0.340$** ($24.48\times$ past $1/72$), directly on the untouched `YMMassGap` definitions (`SU2`, `su2Haar`, `wilsonPhysTransfer`, `TransferGap`, `SelectedSectorGap`).

## Key Formalized Results ([`ym_literal_cube12.lean`](lean/ym_literal_cube12.lean))

- **`Results.YMLiteralCube12.wilson_volume_gap_17_50`**: Unconditional `TransferGap` for all $0 \le \beta \le 17/50$, all $a_{\text{time}} > 0$, and all large spatial 3-tori $n \ge n_0$.
- **`Results.YMLiteralCube12.wilson_fluxSector_gap_17_50`**: Unconditional `SelectedSectorGap` on all 7 non-trivial $\mathbb{Z}_2^3$ electric-flux sectors for all $0 \le \beta \le 17/50$.
- **`Results.YMLiteralCube12.bccCube12_disjoint_partition`**: Exact BCC checkerboard partition of 100% of all $3L^3$ spatial links into disjoint 12-link unit cubes on every even 3D spatial torus $L = 2n \ge 4$.
- **`Results.YMLiteralCube12.cube12PiExpect_shift_all_le` & `blockCond_wilsonTempAction4_cube12_chordalLip`**: Exact 12-slot non-additive unit-cube chordal $W_1$ Dobrushin contraction (load $\le 99/100 < 1$ at $d_{\text{ext}} = 8, M_{\text{ext}} = 4$).
- **`Results.YMLiteralCube12.cube12_gate1_u1_separation`**: Mandatory Gate-1 negative-control separation showing the Abelianized 4D $U(1)$ control on the same $d_{\text{ext}} = 8$ neighborhood has load $34/25 = 1.36 > 1$ (strictly failing contraction).

## Verification

- `LEAN_NUM_THREADS=1 lake build Res_ym_literal_cube12_mass_gap` (exit 0, `-DwarningAsError=true`, zero warnings).
- Zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`; `#print axioms` reports strictly `[propext, Classical.choice, Quot.sound]`.
