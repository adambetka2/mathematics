# Archived Legacy C Engines (`ym/experiments/archive/`)

These 16 standalone single-purpose C libraries (`libym_*.dylib`, ~11,000 LOC of duplicated quaternion/lattice/heatbath/smearing/Hessian boilerplate) and `fast_bindings.py` are preserved here for historical reproducibility of earlier experimental logs in `ym/data/`.

**All new work should use the unified native engine [`ymcore`](../../../ymcore/README.md) (`ymcore/build/libymcore.dylib` + `import ymcore`).**

| Archived Legacy Engine(s) | Unified `ymcore` Replacement |
| :--- | :--- |
| `fast_kernel.c`, `lean_kernel.c`, `wall_scaling.c`, `kernel_optimizer.c`, `soft_rg.c`, `maximal_coupling.c`, `large_field_islands.c`, `torus_purity.c` | **`ym_lattice`** (`ymcore.Lattice4D`: 4D $SU(2)$ & Gate-1 $U(1)$ P-core + Metal GPU heatbath, exact APE smearing & reverse-mode AD, 2× RG blocking, zero-trig `DeTrkLC`, Wilson/Polyakov/$0^{++}$/$2^{++}$ observables & dislocation census) |
| `nonlinear_hessian.c`, `bloch_coefficient.c`, `gauge_orbit_dobrushin.c`, `spanning_tree.c`, `green_kubo.c`, `u1_green_kubo.c`, `dual_thomson.c`, `symmetric_flux.c` | **`ym_spectral`** (`sym_eig`, `gevp`, `cert_spd`, `dobrushin_cert`, `lanczos_csr`, `cg_csr`, `lat.su2_cond_hessian`, `lat.u1_cond_hessian`, `bloch_uv_dispersion`) |

*(A 1-line `#include "archive/dual_thomson.c"` shim remains at `ym/experiments/dual_thomson.c` so existing standalone C files under `results/ym-dp-holonomy/c/` and `results/ym-dual-thomson-one-loop/c/` continue to compile without modification.)*

## Probe scripts moved here on 21 December 2026

Sixteen Python probes that load `libym_*.dylib` libraries built from the C sources in this folder. No note, proof or check refers to them. Their repository-root paths were adjusted for the new location and the code is otherwise unchanged. To rerun one, build its library into `ym/experiments/` first. Their outputs remain in `ym/data/`.
