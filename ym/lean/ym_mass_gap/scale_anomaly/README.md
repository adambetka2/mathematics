# `ym_mass_gap.scale_anomaly`

Self-contained Lean 4 package for bulk-cancelled scale-anomaly shields, nonlocal coupling-flow strain, divergence-free swirling perturbations, and the diffusive Langevin bridge (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Modules

- `landau_shield.lean`, `haar_zero_defect.lean`, `corridor_endpoints.lean`: Real-axis `81 Var_L - Var_{3L}` heat-capacity shield, exact `β = 0` cancellation, corridor endpoints, and shifted-seam bridge.
- `strain_compensation.lean`, `dynamical_verdict.lean`, `gromov_strain_audit.lean`: Intensive covariant strain cancellation, strong-coupling & post-crossover shields, bulk-coexistence & local-`StrainFlow` disproofs, and Gromov repair equivalence.
- `nonlocal_strain_revisit.lean`: Exact Stage-2 Casimir 4-eigenfunction split, deterministic Integrated Wilson-Flow (`IWF`) continuity, and `z = 2` Langevin `> 50%` horizontal trace headroom.
- `nonabelian_swirl_flow.lean`: Exact `div_ν([∇f, ∇P]_g) = 0` linkwise bracket swirls and antisymmetric bivector swirls (vanishing in Abelian `U(1)`).
- `diffusive_iwf_bridge.lean`: Diffusive Langevin semigroup `u_diff = ∫₀ᵀ e^{-t L_β} P_c dt`, eliminating deterministic IWF's pullback-Laplacian explosion defect identically (`diffusive_iwf_continuity_and_strain`, `diffusive_vs_deterministic_iwf_defect`, `heat_kernel_gap_free_smoothing_bound`).
- `diffusive_curvature_screening.lean`: End-to-end diffusive screening-time → continuum OS mass gap bridge (`diffusive_screening_time_yields_continuum_gap`), gapped vs. massless `O(1/L²)` screening dichotomy (`diffusive_screening_time_dichotomy`), non-convex late-time Polchinski curvature screening (`nonconvex_polchinski_diffusive_screening_time`), exact two-scale conditional Langevin–Poincaré recursion reproducing the exact 4D asymptotic-freedom scaling exponent (`multiscale_langevin_af_scaling_exact`, `multiscale_langevin_to_continuum_gap`), and Kendall–Cranston / Eberle / O'Neill curvature theorems (`kendall_cranston_sphere_curvature_drift`, `eberle_concave_metric_contraction`, `oneill_submersion_ricci_boost`).
- `audit.lean`, `statement_audit.lean`: Axiom and statement-signature audits.

## Companion overnight modules & 4D Monte Carlo logs

- Closed-surface 4D KP basin (`s_min = 6`, 3×–4.5× sharper threshold), center-twist blocking invariance, & multi-plaquette middle-window non-local stability: [`../multiscale_polymer/closed_surface_bridge.lean`](../multiscale_polymer/closed_surface_bridge.lean), [`../multiscale_polymer/middle_window_multiplaquette.lean`](../multiscale_polymer/middle_window_multiplaquette.lean)
- Multi-channel odd-slab (`0++`, `2++`, 3-point sign-parity non-Gaussianity lock, physical-width `H = D_N` UV suppression): [`../quantum_rigidity/odd_slab_multichannel.lean`](../quantum_rigidity/odd_slab_multichannel.lean)
- Compiled arm64 C + Metal GPU solver suite & archived 4D/2D logs: `ym/experiments/{ym_fast_engine.c,ym_fast.py,langevin_screening_4models.py,reflection_coupling_and_oneill_probe.py,middle_window_sd6_rg_solver.py,gpu_true_eigenmode_diffusive_strain.py}` and `ym/data/{swirling-and-twoscale-iwf,diffusive-langevin-iwf,single-scale-polymer-bridge,physical-slab-and-3pt-odd,langevin-screening-4models,reflection-coupling-oneill,middle-window-sd6-rg,gpu-true-eigenmode-diffusive-strain}.txt`.
