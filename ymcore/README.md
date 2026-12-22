# `ymcore` — Unified High-Performance Rigorous Compute & Certification Suite for 4D Yang–Mills

Default repository-wide native C++20 / C11 / ARM64 NEON / Apple Metal / Accelerate AMX / GMP / MPFR engine powering both **rapid frontier exploration** and **certified computer-assisted proofs** across the 4D Yang–Mills mass gap program (and general spectral/graph verification), with a zero-copy Python API and Lean 4 certificate witness exporter.

## Measured Performance on Apple M1 Pro (16 GB Unified RAM)

Full end-to-end certified $\beta = 1.022$ separation proof (`M_EXACT=38`, `DMAX=11`, `DMAX_V=13`, `AUDIT 37`, 2400-subinterval MPFR-128 LP, exact GMP rational $6j^2$, mandatory Gate-1 $U(1)$ & Abelianized controls):

| Stage | Archived Baseline (`certified_scaling.py`) | `ymcore` CPU (`cert-cpu`) | `ymcore` Metal (`cert-gpu`) | Speedup (`cert-gpu`) |
| :--- | ---: | ---: | ---: | ---: |
| Section 0 ($Q_3$-free + Peter–Weyl + BL DP) | 0.46 s | 0.48 s | **0.23 s** | 2.0× |
| Section 1 (2400-sub MPFR-128 iv + `sq4`/`u3`) | 81.87 s | 1.03 s | **1.01 s** | **81×** |
| SymGraph `B₄ no-8-ALL` (1.56M orbits, 12.0M edges) | ~30 s | 0.35 s *(cached)* / 0.9 s *(cold)* | **0.14 s** *(cached)* | **215×** |
| Section 2F (192-col directed SpMM + `tail_f64`) | ~740 s | 226.60 s | **18.77 s** | **39.4×** |
| Section 2G (bitmask short-loop DFS `m=4,6,8` + `j=1,3/2`) | ~15 s | 0.36 s | **0.13 s** | **115×** |
| Section 3 (exact GMP $6j^2$, `DMAX=11`, `AUDIT 37`) | ~25 s | 6.29 s | **2.53 s** | **10×** |
| Section 4 (Gate-1 $U(1)$ + Abelianized controls) | 13.36 s | 0.09 s | **0.044 s** | **304×** |
| **Total Wall Time ($\beta = 1.022$)** | **905.63 s (15.1 min)** | **238.71 s (3.8×)** | **25.44 s** | **35.6×** |
| **Total Wall Time ($\beta = 1.020$)** | **461.79 s (7.7 min)** | — | **31.94 s** | **14.5×** |

Every certified `cert-gpu` upper bound (`max_rat = 0.99920 <= 1`, `core_max = 0.99494 < 1`, `audit_37_max = 0.99218 < 1`, `M_req <= M_used`) strictly encloses both `cert-cpu` (ARM64 hardware `FPCR`) and `certificate_1022.json` within `1e-7–1.5e-6`, with 16-digit exact Gate-1 control parity (`global_inf_ab43 = 1.0459063925824599 > 1`).

## Unified Module Architecture (`libymcore.dylib`)

| Module | Source | Capabilities & Reusability |
| :--- | :--- | :--- |
| **`ym_pool`** | [ym_pool.hpp](include/ymcore/ym_pool.hpp), [ym_pool.cpp](src/ym_pool.cpp) | Persistent Apple Silicon Performance-core (`QOS_CLASS_USER_INTERACTIVE`) thread pool with dynamic atomic chunk stealing |
| **`ym_rigor`** | [ym_rigor.hpp](include/ymcore/ym_rigor.hpp), [ym_rigor.cpp](src/ym_rigor.cpp) | Multithreaded 128-bit **MPFR** interval Bessel $I_d(x)$, gap-free subinterval polynomial LP certifier, and fast zero-trig Chebyshev/Gauss–Legendre $SU(2)$ moment quadratures |
| **`ym_symgraph`** | [ym_symgraph.hpp](include/ymcore/ym_symgraph.hpp), [ym_symgraph.cpp](src/ym_symgraph.cpp) | Bit-packed parallel $B_4$-equivariant boundary orbit graph builder ($L \ge 3$), exact $N_0$-coset `24 × 8` block ordering, BFS cache-locality reordering, versioned binary disk cache, Tarjan SCC, fast parallel `init5` lifting, and hardware `FE_UPWARD` `bn_id`-simple-cycle DFS |
| **`ym_slab`** | [ym_slab.hpp](include/ymcore/ym_slab.hpp), [ym_slab.cpp](src/ym_slab.cpp), [slab_cert.py](python/ymcore/slab_cert.py) | 2D periodic All-$K_2$ Slab ($\mathbb{Z}_L^2 \times [0,1]^2$) Switch-Reset orbit graph (`no-10-ALL`/`no-12-ALL`, binary disk cache), parity-split ARM64 NEON hardware `FPCR` equivariant SpMM & `FE_UPWARD` Collatz–Wielandt, parallel `FE_UPWARD` `bn_id`-simple-cycle DFS (`m ≤ 12`), 36-point Gauss–Chebyshev All-$K_2$ Section 3 & Gate-1 4D Wilson $U(1)$ negative control |
| **`ym_transfer`** | [ym_directed_cpu.c](src/ym_directed_cpu.c), [ym_transfer_metal.mm](src/ym_transfer_metal.mm), [ym_transfer.cpp](src/ym_transfer.cpp) | Dual-backend equivariant SpMM & spectral engine: **(1)** isolated `-ffp-contract=off -frounding-math` ARM64 NEON `FE_UPWARD`/`FE_DOWNWARD` CPU backend with `vqtbl2q_u8` coset shuffles + prefetched NEON `float64x2_t` tail + `FE_UPWARD` Collatz–Wielandt; **(2)** Apple Metal GPU (`MTLMathModeSafe`) 1-SIMD-group (32 threads/row, 6 cols/thread, `uint8_t` permutations, zero barriers) SpMM with FTZ-safe 1-ULP nonnegative directed rounding and register-resident Knuth `TwoSum` compensated readouts |
| **`ym_reptheory`** | [ym_reptheory.hpp](include/ymcore/ym_reptheory.hpp), [ym_reptheory.cpp](src/ym_reptheory.cpp) | Exact GMP rational (`mpq_t`) + interval Racah–Wigner $6j^2$ & CG tables, factored $(j_0,j_1,j_2)\to(j_3,j_4)\to j_5$ L1-cache tensor contractions, full Section 3 ($K_4/K_3/K_2$, `DMAX_V` exact std, Knaster–Tarski 12-component witness, `AUDIT 37`) and Section 4 Gate-1 ($U(1)$ + Abelianized $SU(2)$) solvers |
| **`ym_lattice`** | [ym_quat.hpp](include/ymcore/ym_quat.hpp), [ym_lattice.hpp](include/ymcore/ym_lattice.hpp), [ym_lattice.cpp](src/ym_lattice.cpp), [ym_lattice_metal.mm](src/ym_lattice_metal.mm) | Unified 4D periodic torus $SU(2)$ & Gate-1 $U(1)$ lattice gauge engine (`Lattice4D`): P-core + Metal GPU checkerboard Kennedy–Pendleton heatbath & microcanonical overrelaxation, $U(1)$ Metropolis, exact APE smearing & reverse-mode AD through arbitrary `n_ape` steps, 2× RG blocking, zero-trig Levi–Civita `DeTrkLC` coupled Langevin, Wilson loops, Polyakov/$0^{++}$/$2^{++}$ correlators, and negative-plaquette dislocation census |
| **`ym_spectral`** | [ym_spectral.hpp](include/ymcore/ym_spectral.hpp), [ym_spectral.cpp](src/ym_spectral.cpp) | Apple Accelerate AMX (`dsyevd_`, `dsygvd_`, `dpotrf_`, `zheevd_`) eigensolvers with Bauer–Fike & Cholesky–Weyl rigorous SPD lower bounds, certified `FE_UPWARD` Dobrushin contraction, parallel matrix-free Lanczos & CG, exact nonlinear Levi–Civita conditional Hessian ($SU(2)$ vs $U(1)$), and zero-MC 4D infinite-volume Floquet–Bloch UV dispersion |
| **`ym_lean_cert`** | [lean_cert.py](python/ymcore/lean_cert.py) | Mandatory Gate-1 negative-control guard + Lean 4 rational witness generator feeding `SU2Separation.typed_credit_kp_of_contraction` and `typed_credit_slack_stability` |

## Build & Verify

```bash
make -C ymcore -j8 test      # C++ hardware rigor, MPFR, GMP 6j^2 & SymGraph tests
make -C ymcore test-py       # Full 14-test Python parity, AD, MC, Hessian, Bloch, Slab 2x2 & Metal suite
```

## Run Certified $\beta$ Proofs

```bash
# Certified pure-Wilson Slab 2x2 frontier (beta = 1.140, ~110s strict ARM64 hardware FPCR cert-cpu)
PYTHONPATH=ymcore/python python3 -u ymcore/python/ymcore/slab_cert.py --beta 1.14 --T 16 --depth 9 --c2 0.002 --th-mc 0.24 --mu2-0 0.0355 --mu2-1 0.0220 --mu1-0 0.0545 --mu1-1 0.0545 --p-act-cap 0.258 --exact-m-max 12 --exact-indep-max 12 --m-exact 128 --m-q-end 160 --solve-iters 1 --json-out cert_slab_114.json

# Default certified L = 4 Metal GPU mode (~25.4s for beta=1.022)
python3 -u ymcore/python/ymcore/beta_cert.py --beta 1.022 --mode cert-gpu --json-out cert_1022.json --lean-out cert_1022.lean

# Strict CPU NEON hardware FPCR mode
python3 -u ymcore/python/ymcore/beta_cert.py --beta 1.022 --mode cert-cpu

# Exploration mode for rapid parameter sweeps
python3 -u ymcore/python/ymcore/beta_cert.py --beta 1.022 --mode explore
```
