# Repository Instructions for AI Agents & Researchers (`AGENTS.md`)

## 1. Default High-Performance Compute & Certification Engine: `ymcore`

**Always use [`ymcore`](ymcore/README.md) as the default native compute, simulation, spectral, and computer-assisted certification engine** across Yang–Mills mass gap and related mathematical physics / spectral-graph problems in this repository (do **not** write new ad-hoc single-purpose `.c` + `.dylib` probes or slow pure-Python `mpmath` / `scipy` loops unless `ymcore` genuinely lacks the primitive — and if you need a new reusable primitive, add it cleanly to `ymcore`!).

### Import & Build
```bash
make -C ymcore -j8 all        # builds ymcore/build/libymcore.dylib (zero warnings)
make -C ymcore test           # C++ rigor & hardware directed-rounding self-tests
make -C ymcore test-py        # Full 14-test Python parity, AD, MC, Hessian, Slab 2x2 & Metal suite
```

In Python scripts anywhere in the repo:
```python
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[... ] / "ymcore" / "python"))
import ymcore
```
(Or add `PYTHONPATH=ymcore/python`.)

### Unified Modules in `libymcore.dylib`

| Module | Default Use Cases | Key Entry Points |
| :--- | :--- | :--- |
| **`ym_pool`** | Persistent Apple Silicon P-core (`QOS_CLASS_USER_INTERACTIVE`) thread pool | `ymcore.init(0)`, `ymcore.self_test()` |
| **`ym_rigor`** | 128-bit MPFR interval Bessel $I_d(x)$, gap-free polynomial LP certification (81× faster than `mpmath.iv`), $SU(2)$ moment quadratures | `mpfr_besseli_iv`, `mpfr_bessel_ratios_iv`, `certify_bessel_ratio_poly_iv`, `su2_block_max_norms`, `su2_sq4_u3_tables` |
| **`ym_symgraph`** | Parallel $B_4$ equivariant boundary orbit graphs ($L \ge 3$), $N_0$-coset `24 × 8` blocking, BFS reordering, binary disk cache, Tarjan SCC, bitmask short-loop DFS | `ymcore.SymGraph.hypercube_no8(...)` |
| **`ym_slab`** | 2D periodic All-$K_2$ Slab ($\mathbb{Z}_L^2 \times [0,1]^2$) Switch-Reset orbit graph (`no-10-ALL`/`no-12-ALL`), parity-split ARM64 NEON hardware `FPCR` SpMM, `FE_UPWARD` Collatz–Wielandt & `bn_id`-simple-cycle DFS (`m ≤ 12`), All-$K_2$ Section 3 & Gate-1 4D $U(1)$ control | `ymcore.Slab2x2Graph(T, D)`, `ymcore.slab2x2_section3_solve`, `ymcore/python/ymcore/slab_cert.py` |
| **`ym_transfer`** | Dual-backend equivariant SpMM & spectral engine: **Metal GPU** (`cert-gpu`: `MTLMathModeSafe` + FTZ-safe 1-ULP outward rounding + Knuth TwoSum; `explore`: fast sweep) and **CPU NEON** (`cert-cpu`: ARM64 hardware `FPCR` `FE_UPWARD`/`FE_DOWNWARD`) + `FE_UPWARD` Collatz–Wielandt | `ymcore.TransferEngine(graph)`, `ymcore.collatz_wielandt(...)` |
| **`ym_reptheory`** | Exact GMP rational (`mpq_t`) Wigner $6j^2$, factored L1 contractions, full Section 3 (`DMAX`, `DMAX_V`, Knaster–Tarski 12-component witness, `AUDIT 37`) & Section 4 Gate-1 controls | `wigner6j_table`, `section3_solve`, `section4_controls` |
| **`ym_lattice`** | Unified 4D $SU(2)$ & Gate-1 $U(1)$ periodic torus engine: checkerboard Kennedy–Pendleton heatbath + overrelaxation (CPU P-cores & Metal GPU), $U(1)$ Metropolis, exact APE smearing & reverse-mode AD, 2× RG blocking, zero-trig Levi–Civita `DeTrkLC` coupled Langevin, Wilson/Polyakov/$0^{++}$/$2^{++}$ observables & dislocation census | `ymcore.Lattice4D(L0, L1, L2, L3)` |
| **`ym_spectral`** | Apple Accelerate AMX `dsyevd_`/`dsygvd_`/`dpotrf_` with certified Bauer–Fike & Cholesky–Weyl bounds, certified Dobrushin contraction, parallel matrix-free Lanczos & CG, exact nonlinear Levi–Civita conditional Hessian ($SU(2)$ vs $U(1)$), zero-MC 4D Floquet–Bloch UV dispersion | `sym_eig`, `gevp`, `cert_spd`, `dobrushin_cert`, `lanczos_csr`, `cg_csr`, `lat.su2_cond_hessian`, `bloch_uv_dispersion` |
| **`ym_lean_cert`** | Mandatory Gate-1 negative-control enforcement + Lean 4 rational witness exporter | `ymcore.lean_cert.enforce_gate1_controls`, `export_lean_certificate` |

### Certified $\beta$-Frontier Runner (Default)
```bash
python3 -u ymcore/python/ymcore/beta_cert.py --beta 1.022 --mode cert-gpu --json-out cert.json --lean-out cert.lean
```
(`~25.4s` on Apple M1 Pro vs `905.6s` legacy Python/C baseline; pass `--mode cert-cpu` for strict ARM64 hardware `FPCR` mode or `--mode explore` for rapid frontier sweeps.)

## 2. Mandatory Scientific & Certification Discipline

1. **8-Point Negative-Control Gate ([`docs/controls.md`](docs/controls.md)):** Every Yang–Mills claim or numerical bound must pass Gate 1 (4D $U(1)$ Coulomb control / Abelianized control strictly fails contraction) and all applicable gates (no Griffiths/FKG, no unanchored roughening continuation, no gauge-fixed RP). Always run `su2_*` and `u1_*` controls side-by-side.
2. **Dual-Mode Rigor:** Use `explore` for fast frontier discovery, then lock in every published certificate using `cert-gpu` / `cert-cpu` + 128-bit MPFR intervals + exact GMP $6j^2$ + Lean 4 `lake build` with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
3. **Archived Legacy Engines:** Older standalone single-purpose C engines and slow reference Python scripts are preserved for historical reproducibility in [`ym/experiments/archive/`](ym/experiments/archive/README.md) and [`results/su2-u1-separation-102/archive/`](results/su2-u1-separation-102/archive/README.md). Do not build new work on top of archived scripts.
