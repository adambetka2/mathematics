# Step 2: read this before continuing

21 December 2026. For any agent working on the coupled 4D flux. Nothing was deleted. Additions are marked with this date.

## What to change

1. **Use a flux constant of about 2, not 12 or 44.** Those two were measured on `L = 2`, a single coarse block. Optimal coefficient for straight blocking, `λ = 12`, flat background:

   | L | 2 | 4 | 6 | 8 | 20 to 40 | needed |
   |---|---|---|---|---|---|---|
   | c₁ | 44.85 | 4.24 | 2.32 | 2.12 | 2.0815 | 1.03 |

   No large-volume value is known for `APE2(0.30)`. The last one is 2.51 at `L = 4`.
2. **Test fluxes at `L = 8` or larger**, with enough effective samples to resolve `β(4 - E_W)` near 2.
3. **Move all coarse links together.** The factor 4 comes from the collective mode. Use `cond_flux_bound` and `cond_full_gradient_bound` in [coarse_direction_flux.lean](lean/ym_mass_gap/scale_anomaly/coarse_direction_flux.lean).

## What was confirmed

- The corrected cell-tree flux: `β(4 - E_W)` is 44.3 to 45.3 at `L = 2` for `β ≥ 500`, against 44.85 computed independently.
- The sign changes on constant backgrounds ([part 5](data/uv-w2-dual-thomson-breakthrough.txt)) occur at `L = 2` only. At `L = 8` the same backgrounds give -2.08 and -2.11.

## Still open

- Bounds on `E_W` and the defect for an explicit flux on the coupled lattice, uniform in volume.
- The conditional Poincaré gap for `condWilsonVar4`.
- Curved (rough) backgrounds `V`.
- Smeared blocking in large volume.

Numbers: [hodge-one-loop.txt](data/hodge-one-loop.txt). Script: [hodge_one_loop.py](experiments/hodge_one_loop.py).
