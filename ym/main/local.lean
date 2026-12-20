module

public import ym_mass_gap.final
public import ym_mass_gap.scale_anomaly.corridor_endpoints
public import ym_mass_gap.clay_track.clay_master_bridge
public import ym_mass_gap.multiscale_polymer.clay_blocking_bridge
public import ym_mass_gap.master_assembly.slab_to_final

/-!
# Local Yang–Mills Existence and Mass Gap Entry Point

Constructive assembly facade for `YMMassGap.Final.Problem tables`:
- `ym_mass_gap.final`: target definition (`Problem`, `AtMass`), thermal boxes, vacuum balance.
- `ym_mass_gap.scale_anomaly.corridor_endpoints`: real-axis heat-capacity shield (`ScaleAnomalyShield`,
  `UniformScaleAnomalyShield`, `clay_problem_of_scale_anomaly_shield`, `shift_pass_of_rg_scale_anomaly`).
- `ym_mass_gap.clay_track.clay_master_bridge`: universal all-compact-simple-group finite-box and
  complex-analyticity assembly (`clay_problem_three_tracks`).
- `ym_mass_gap.multiscale_polymer.clay_blocking_bridge`: exact gauge-covariant Balaban blocking and
  complex Kotecký–Preiss polymer assembly (`clay_problem_of_multiscale_polymer`).
- `ym_mass_gap.master_assembly.slab_to_final`: three-route local continuum synthesis.
-/
