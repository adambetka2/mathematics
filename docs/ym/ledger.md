# What is proved about the 4D SU(2) mass gap

21 December 2026. Status is read from the statements Lean checks, not from docstrings or notes. Reproduce the list with

```bash
lake env lean checks/YMLedger.lean
```

**The mass gap is open.** The Clay problem needs the continuum limit β → ∞. The unconditional lattice result below stops at β = 0.34.

## 1. Proved with no assumptions

| Statement | Range | Lean |
|---|---|---|
| Transfer-operator gap for the 4D SU(2) Wilson lattice, one `m > 0` for all large spatial volumes | 0 ≤ β ≤ 0.34 | [`wilson_volume_gap_17_50`](../../results/ym-cube-gap/lean/CubeGap.lean) |
| The same in every nontrivial electric-flux sector | 0 ≤ β ≤ 0.34 | [`wilson_fluxSector_gap_17_50`](../../results/ym-cube-gap/lean/CubeGap.lean) |
| Large plaquette defects are exponentially rare, uniformly in the volume: a set `A` of parallel plaquettes all with defect at least η has probability at most (6500 β^(3/8) e^(−βη))^\|A\| | β ≥ 8 | [`top_bound`](../../ym/lean/MassGap/ScaleAnomaly/WeakCouplingTopBound.lean) |


The third row bounds the frequency of defects. It says nothing about a gap.

## 2. Reduced in Lean to explicit inputs that Lean does not have

| β | What Lean still takes as input | Where the input comes from |
|---|---|---|
| 1.02 | Two contraction inequalities for an expansion that is built in Lean ([`wilson_102_transferGap_of_mayer_contraction`](../../results/ym-su2-u1-separation/lean/SU2U1Separation/MayerExpansion.lean)) | `ymcore` computation |
| 1.026 | A polymer representation. The construction used at 1.02 accepts any β, so this can be reduced to the same two inequalities, which nobody has done yet | `ymcore` computation, code read once and not rerun. Two inputs (`su2_sq4_u3_tables`) are maxima over sample angles with a small safety factor. The slack is 0.74% |
| 1.022, 1.045, 1.0235, 1.14 (slab) | A polymer representation with its contraction bound | `ymcore` computation, not audited here |
| 1.40, 1.45, 1.50 | The whole expansion, including an exact formula for the partition function ([`Decimation3DExternalCert`](../../results/ym-3d-decimation/lean/Decimation3D/Certificates.lean)) | Partly an estimate, see below |
| any | A heat-bath spectral gap above 5/6 for **one plaquette**, in every outside field of size at most 5β ([`volume_gap_of_square_gap`](../../results/ym-plaquette-gap/lean/PlaquetteGap.lean)). This is a statement about four SU(2) matrices, with no lattice in it | Floating point eigenvalues at sample fields: true up to β ≈ 0.73, with 15% room at 0.65 ([square-gap.txt](../../ym/data/square-gap.txt)). No guaranteed bound yet. The same criterion stops at 0.34 for U(1) and 0.21 for Z₂, below their transitions |
| any | A two-box defect below log 2 on one box ([`wilson_transferGap_of_any_lt_log2`](../../results/ym-su2-u1-separation/lean/SU2U1Separation/)) | Not available above β = 0.34 |

No certificate structure in the repository has been constructed. For 1.02 and 1.026 no Lean theorem yet turns the computed numbers into the two contraction inequalities. Computer-assisted input is a normal method. It counts as a proof once the numbers are guaranteed bounds and a proof links them to the input Lean asks for.

**β = 1.40 to 1.50 is an estimate.** In `certify_layer1` of [certify.py](../../results/ym-3d-decimation/certify.py) the maximum over `h` is taken at six points, one integral is binned with no error bound, and higher spins are covered by a hand-set factor 1.05. At β = 1.5 the result is 0.957 and has to stay below 1.

## 3. The weak-coupling step (called Steps 1 to 4 in the code)

| Step | Goal | Status |
|---|---|---|
| 1 | A spectral gap γ for the fine links with the coarse links fixed | **Open near flat backgrounds. Not available at order β on every background**, see below. Proved: a curvature floor at configurations with every link within 10⁻⁶ of the identity, in horizontal directions |
| 2 | Bounded cost of moving the coarse links | **Proved given Step 1**, with cost `(1 + 72β/γ)²`, for every background, every volume and all coarse links together ([`coarse_gradient_le`](../../ym/lean/MassGap/WeakCoupling/CoarseGradient.lean)). The sharp cost `4 − c/β` with `c > 1.03` is open |
| 1+2 | One full step on the Wilson measure | **Proved given Step 1 for every background and a coarse Poincaré inequality** ([`scale_step`](../../ym/lean/MassGap/WeakCoupling/ScaleStep.lean)) |
| 3 | The same when some backgrounds are rough | **Open.** Proved: a cutoff inequality, given two gaps as hypotheses |
| 4 | Iterating the step from large β to strong coupling | Not started |

**Why Step 1 cannot hold for every background.** If every coarse plaquette is −1, the fine SU(2) field must choose a colour direction and can rotate it freely. The [computation](../../ym/data/frustrated-background.txt) finds three directions with no restoring force. U(1) has none. In Lean, [`colour_rigidity`](../../ym/lean/MassGap/WeakCoupling/ColourRotation.lean) shows that on a background of links ±1 a gap γ forces `E_V[(Im_a P)²] ≤ 12/γ` for plaquettes based at coarse corners. The rest of the argument is on paper in [PROOF.md](../../ym/lean/MassGap/WeakCoupling/PROOF.md). Rough backgrounds therefore have to be handled as rare events and not by a uniform gap.

Four older theorems in this group are statements about arbitrary real numbers or finite sums, not about the lattice: `coupled_4d_step2_finite_beta_af_beat_cert`, `step3_untruncated_local_cutoff_peierls_beats_af`, `coupled_4d_step2_step3`, `bare_wilson`.

**The constant `c`.** For straight blocking the best possible flux has `c = 2.08` at large volume, computed two independent ways in floating point ([hodge-one-loop.txt](../../ym/data/hodge-one-loop.txt)). The values 44.85 and 12 quoted in older notes belong to a lattice with one coarse cell. Constant commuting backgrounds give the same 2.08 from L = 8 on. Curved backgrounds and nonzero coarse momentum have not been computed.

**U(1).** The same constant is exactly 0 for U(1), so `c` is where the two groups separate at this step. A conditional gap alone does not separate them, and neither does the proved form of Step 2.

## Rules for adding a row

1. Quote the Lean statement, with every hypothesis that is more than a numeric range.
2. A theorem whose statement does not mention the lattice goes in no table.
3. A numerical value needs its lattice size, its background and whether it is a bound or an estimate.
4. Run the U(1) control next to every new claim.
