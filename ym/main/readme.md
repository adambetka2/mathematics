# Yang–Mills main proof hub

Clean, constructive entry points for the four active Yang–Mills mass gap formulations in this repository.

## Formulations

| Formulation | Entry point | Scope | Open dynamical input |
| --- | --- | --- | --- |
| **Pinned Wightman run** | [wightman.md](wightman.md) · [shift_closure.lean](../lean/wightman/shift_closure.lean) | Takes `run.Realizes B` from `OpenAI-YM-20261104` as input; proves sharp `Edge T γ` for every compact simple matrix group | Any one of: single stress-pair drop (`shift_stress`), shifted seam (`shift_edge`), odd-slab dGTG (`shift_gtg`), transverse block (`shift_block`), moving register (`shift_register`), or harmonic pin contraction (`shift_detector_coupling`) |
| **Standalone v2 spec** | [v2/final_v2.lean](v2/final_v2.lean) · [v2/README.md](v2/README.md) | Self-contained Lean 4.32.0 Clay specification `YangMills.FinalV2.Problem` (Mathlib only, 330 pinned spec modules) | Existence + mass gap proof with no hypotheses |
| **Local continuum `Final.Problem`** | [local.lean](local.lean) · [final.lean](../lean/ym_mass_gap/final.lean) | Independently fixed perturbative `tables`, local `Theory (tables g)`, unique sharp `AtMass Q m` | Constructive continuum `Theory (tables g)` + one IR bound (`ScaleAnomalyShield`, `clay_track`, `multiscale_polymer`, `from_boxes`, `from_shear`, `from_vacuum`) |
| **Constructive building blocks** | [routes.lean](routes.lean) | All key constructive lattice/RG/flow/dGTG/transfer/vortex Lean packages in one facade | Bridge weak-coupling 4D Wilson Haar dynamics across `β ∈ [√3/7, 2.25]` and along `D_N → ∞` |

## Active constructive levers

- **Nonlocal flow strain & bulk-cancelled shield:** `compensation/{strain,dilation,wilson_flow_gap,models}.lean` (exact bi-invariant Lie-group strain identity with zero curvature error, covariant dilation `(1 - D/2)‖a‖²`, genuine `SU(2)` Haar `-ΔP = 12P`, weak-coupling strain propagation from the unconditional 4D `SU(2)` anchor `β₀ < √3/9` to all `β ≥ β₀` and all compact simple groups), `nonlocal_strain_revisit.lean` (exact Stage-2 Casimir 4-eigenfunction split, non-perturbative Integrated Wilson-Flow continuity with 99.55% bulk screening, `z = 2` 50.5% horizontal trace headroom), `unified_flow_rigidity.lean`, `scale_anomaly/corridor_endpoints.lean`.
- **Dynamical GTG, rotation-shear & odd-slab stress innovation:** `rotation_shear/{lattice_shear_reduction,lattice_hypercubic_geometry,lattice_bridge}.lean` ($B_4$ hypercubic lattice clover shear $T_{3k}^{\mathrm{clover}}$, exact gauge invariance, time-reflection oddness, all-$\beta$ vanishing expectation, strong-coupling `Axis.SmallMean`, universal 4D IR-CFT shear obstruction), `stress_odd_slab_revisit.lean` (conditional interior integration Gram shrinkage, Schur-complement gain, spatial-Fourier block diagonalization), `gtg_dynamics.lean`, `shift_gtg.lean`, `shift_block.lean`, `shift_register.lean`, `shift_detector_coupling.lean`.
- **Multiscale Balaban polymer & universal all-group track:** `multiscale_polymer.lean` (exact `Z`-preserving `2^k` Balaban blocking, zero-degree complex Kotecký–Preiss, 4D self-reproducing threshold `μ ≥ c + log 16`), `clay_track.lean` (all compact simple groups including centerless `G₂, F₄, E₈`, Ricci curvature `Ric_G = (C_A/4) g_G`, Shearer/LLL zero-free disc).
- **Literal 4D `SU(2)` lattice foundations:** `wilson_4d_gap.lean` (`β < √3/9`, `√3/7` temporal gauge), `volume_gap.lean` (all-`β` compact positive simple-vacuum Lüscher transfer operator + exact Mercer trace), `strings/confinement.lean` (all-`β` Tomboulis–Yaffe inequality), `plaquette_decay/all_beta_positivity.lean`.

## Replay

```sh
lake build YMMain
./verify.sh ym-final
CHECK_SHIFT=closure sh checks/openai_continuum.sh
CHECK_SHIFT=stress sh checks/openai_continuum.sh
CHECK_SHIFT=gtg sh checks/openai_continuum.sh
CHECK_SHIFT=block sh checks/openai_continuum.sh
```

For post-proof negative-control auditing (external/internal ruled-out proxies and the 8-point gate), see [docs/controls.md](../../docs/controls.md). For full module search, see [docs/index.md](../../docs/index.md) and [docs/catalog.tsv](../../docs/catalog.tsv).
