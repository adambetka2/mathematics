# Archived Legacy C Engines (`ym/experiments/archive/`)

These 16 standalone single-purpose C libraries (`libym_*.dylib`, ~11,000 LOC of duplicated quaternion/lattice/heatbath/smearing/Hessian boilerplate) and `ym_fast.py` are preserved here for historical reproducibility of earlier experimental logs in `ym/data/`.

**All new work should use the unified native engine [`ymcore`](../../../ymcore/README.md) (`ymcore/build/libymcore.dylib` + `import ymcore`).**

| Archived Legacy Engine(s) | Unified `ymcore` Replacement |
| :--- | :--- |
| `ym_fast_engine.c`, `ym_lean_engine.c`, `ym_turbo_wallbreaker.c`, `ym_zeus_kernel.c`, `ym_soft_rg_bridge.c`, `ym_hb_maximal_coupling.c`, `ym_infinity_breaker.c`, `torus_purity_crossover_probe.c` | **`ym_lattice`** (`ymcore.Lattice4D`: 4D $SU(2)$ & Gate-1 $U(1)$ P-core + Metal GPU heatbath, exact APE smearing & reverse-mode AD, 2× RG blocking, zero-trig `DeTrkLC`, Wilson/Polyakov/$0^{++}$/$2^{++}$ observables & dislocation census) |
| `ym_nonlinear_hessian.c`, `ym_w2_bloch_c1.c`, `ym_ds_block_breaker.c`, `ym_spanning_tree_ds.c`, `ym_quantum_greenkubo.c`, `ym_u1_qgk.c`, `ym_dual_thomson_1loop.c`, `ym_wsym_1loop.c` | **`ym_spectral`** (`sym_eig`, `gevp`, `cert_spd`, `dobrushin_cert`, `lanczos_csr`, `cg_csr`, `lat.su2_cond_hessian`, `lat.u1_cond_hessian`, `bloch_uv_dispersion`) |

*(A 1-line `#include "archive/ym_dual_thomson_1loop.c"` shim remains at `ym/experiments/ym_dual_thomson_1loop.c` so existing standalone C files under `results/dp-gtg-holonomy-ym/c/` and `results/ym-dual-thomson-1loop-af/c/` continue to compile without modification.)*
