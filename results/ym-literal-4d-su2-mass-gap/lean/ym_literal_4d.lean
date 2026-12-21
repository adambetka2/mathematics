module

public import ym_literal_4d.plaq_nonadditive_cert
public import ym_literal_4d.su2_w1_lip
public import ym_literal_4d.temporal_gauge_and_blocks
public import ym_literal_4d.plaq_marginal_literal
public import ym_literal_4d.plaq4_nonadditive_kernel
public import ym_literal_4d.literal_single_link_gap
public import ym_literal_4d.literal_plaq_block_gap

/-!
# Literal 4D `SU(2)` Yang–Mills Strong-Coupling Mass Gap (`16×` / `20.57×` / `22.32×` Past `1/72`)

Root barrel module for `Res_ym_literal_4d_su2_mass_gap` (namespace `Results.YMLiteral4DSU2`).

100% pure Lean 4, zero external software, zero `sorry`/`admit`/`native_decide`/custom axioms,
and **zero abstract `GlauberW1System` / `BlockGlauberW1System` / `C¹` / additive-observable
hypotheses** in every headline theorem, proved directly on the repository's genuine literal 4D
`SU(2)` Wilson lattice definitions (`YMMassGap.SU2`, `su2Haar`, `wilsonAction4`, `wilsonExpect4`,
`wilsonCov4`, `meanRect`, `rectDefect`, `wilsonPhysTransfer n n n β`, `TransferGap`,
`SelectedSectorGap`, `wilson4DInfiniteOS`):

1. **16.0× isotropic literal upgrade (`0 < β < 2 / 9 ≈ 0.22222`, zero gauge fixing)**:
   - `wilson4D_chordal_decay_2_9` & `wilson4D_measurable_decay_2_9` (exponential covariance decay
     on literal `wilsonCov4`, including general bounded measurable observables via 1-sweep
     regularization),
   - `wilson4D_infinite_volume_exists_2_9`, `wilson4DInfiniteOS_2_9`, `wilson4D_mass_gap_2_9`
     (literal infinite-volume Osterwalder–Schrader reconstruction & OS mass gap),
   - `wilson_volume_gap_2_9` (`TransferGap (wilsonPhysTransfer n n n β)`) &
     `wilson_fluxSector_gap_2_9` (`SelectedSectorGap` on all 7 non-trivial `ℤ₂³` flux sectors).

2. **20.57× exact temporal-gauge literal upgrade (`0 ≤ β < 2 / 7 ≈ 0.28571`, zero gauge-fixing
   caveat in the final gauge-invariant theorems)**:
   - `wilson_strong_coupling_defect_2_7` & `wilson_strong_coupling_pressure_2_7`,
   - `wilson_volume_gap_2_7` (`TransferGap (wilsonPhysTransfer n n n β)`) &
     `wilson_fluxSector_gap_2_7` (`SelectedSectorGap`).

3. **22.32× non-additive 4-link spatial-plaquette block literal upgrade (`0 ≤ β ≤ 31 / 100 = 0.310`,
   zero gauge-fixing caveat, zero abstract block-system hypothesis, zero additive-observable
   restriction)**:
   - `wilson_strong_coupling_defect_31_100`,
   - `wilson_volume_gap_31_100` (`TransferGap (wilsonPhysTransfer n n n β)`) &
     `wilson_fluxSector_gap_31_100` (`SelectedSectorGap`).
-/
