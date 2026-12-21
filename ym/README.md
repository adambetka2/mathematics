# Yang–Mills mass gap

**Open step.** For each compact simple group, prove a common positive decay rate on one continuum refinement of the [published Wilson construction](../docs/ym/wightman.md). The group may determine the rate. [Main proof hub](main/README.md) · [Proof status and remaining inputs](../docs/ym/status.md) · [Published comparison and dead ends](../docs/controls.md) · [Clay statement, §4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6)

## Shortest routes

| Start with | What Lean gives | What to pursue |
|---|---|---|
| [One Wilson stress pair](../docs/ym/status.md) | [A recurring fractional drop gives a sharp gap](lean/wightman/shift_stress.lean) of at least $\gamma/2$ | Prove $e^\gamma D_{n+1}\le D_n$ for one $\gamma>0$ at arbitrarily late separations. The same two insertions suffice throughout. |
| [Three correlation values](lean/wightman/realized_drops.lean) | Exact equivalence with a sharp mass at least $\log(2)/a$ | Prove halving of successive drops for every cyclic word at one common step $a$. Late times may vary by word. |
| [Unselected Euclidean correlations](../docs/ym/wightman/shift-mean.md) | [Sparse decay implies a gap](lean/wightman/shift_mean.lean#L47) in the selected phase | Bound a single reflected spatial difference per padded word. The phase and [real-time transfer](../docs/ym/wightman/shift-wave.md) are proved. |
| [One fixed energy density](../docs/ym/wightman/shift-charge.md) | [The full gap is at least half the measured threshold](lean/wightman/shift_charge.lean) | Prove a positive energy threshold for the [specified centered stress vector](lean/wightman/shift_sensor.lean). |
| [Shifted Wilson boundary](../docs/ym/wightman/shift-edge.md) | [The full rate on one refinement](lean/wightman/shift_edge.lean) with finite insertion identities proved | Prove the [single boundary estimate](lean/wightman/shift_wilson.lean#L201) at the running coupling. |
| [Local continuum formulation](../docs/ym/final.md) | [Equivalent weighted halving test](../docs/ym/derived.md) and [other sufficient routes](../docs/ym/status.md) | Supply the local fields and reference data if using this formulation. The first five routes use the published types directly. |

## Where to work

| Question | Results and next calculation | Lean entry |
|---|---|---|
| Does the vacuum cancel the deformation cost? | [Signed response](../docs/ym/vacuum.md) · [finite time window](../docs/ym/endpoint.md) · [stress prediction](../docs/ym/status.md#what-the-vacuum-must-predict) | [vacuum](lean/ym_mass_gap/vacuum.lean) |
| What does non-Abelian geometry force? | [Which freedoms make a disturbance cheap](../docs/ym/freedom.md) · [Rigidity and flexibility](../docs/ym/quantum-rigidity.md) · [gauge tensor geometry](../docs/ym/rigidity/gauge-tensor-geometry.md) · [crossover](../docs/ym/rigidity/crossover.md) | [GTG labels](lean/ym_mass_gap/quantum_rigidity/gtg_labels.lean) · [SU(2) descent](../docs/ym/rigidity/dobrushin-paramagnetic-shift.md) |
| Can finite boxes certify decay? | [Thermal pressure](../docs/ym/wightman/thermal-calibration.md) · [physical scales, paper calculation](../docs/ym/wightman/shift-calendar-pressure.md) · [opposite slices](../docs/ym/wightman/opposite-bounds.md) · [complex coupling](../docs/ym/wightman/shift-complex.md) | [pressure to shift](lean/ym_mass_gap/shift/calibration.lean) · [Wilson tests](../docs/ym/boxes.md) |
| Which results hold at a fixed cutoff? | [Stiffness on fluctuating walls](../docs/ym/wightman/shift-walls.md) · [Shifted tori up to exponential side](../docs/ym/wightman/shift-exponential.md) · [Low transfer levels](../docs/ym/wightman/shift-block-spectrum.md) · [Signed action response](../docs/ym/wightman/shift-heat.md) · [Periodic SU(2) through coupling 1/2](../docs/ym/wightman/shift-curvature.md) · [Wilson reports](../docs/ym/reports.md) · [lattice](../docs/ym/lattice.md) · [classical and 2D results](../docs/ym/overview.md) · [finite quantum models](../quantum/README.md) | [base library](lean/ym_mass_gap.lean) |

## Find and verify

- **Default compute & certification engine:** Use [`ymcore`](../ymcore/README.md) (`make -C ymcore -j8 test && make -C ymcore test-py`; `python3 -u ymcore/python/ymcore/beta_cert.py --beta 1.022 --mode cert-gpu`) for all 4D lattice Monte Carlo, APE/RG blocking, Levi–Civita Hessians, Floquet–Bloch dispersion, MPFR-128 intervals, exact GMP $6j^2$, and certified $B_4$ transfer-matrix runs (see [AGENTS.md](../AGENTS.md)).
- `uv run python ym/lookup.py glued_half` shows the declaration and its source. Use `--uses` for callers or `--notes` for research notes.
- `./verify.sh list` lists [verification targets](../checks/targets.tsv). Run from the repository root.
- Run `CHECK_SHIFT=stress sh checks/openai_continuum.sh` for the single stress pair. Use `CHECK_SHIFT=mean` for the sparse transfer and `CHECK_WORD_DROPS=1 CHECK_SHIFT=full` for the exact word test with the same script. These checks use the pinned interfaces and leave the upstream existence proof as an input.
- [Continuum checks](../docs/ym/wightman.md#replay) · [Experiments and outputs](../docs/ym/rigidity/checks.md) · [Proofs](lean/) · [Notes](../docs/ym/) · [Experiments](experiments/) · [Data](data/)
