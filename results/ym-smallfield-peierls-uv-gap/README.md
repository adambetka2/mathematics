# Small-Field Peierls UV Gap Bridge (`ym-smallfield-peierls-uv-gap`)

Self-contained, zero-`sorry` Lean 4 library breaking **Wall 3** of the 4D `SU(2)` Yang–Mills mass-gap campaign by unifying:

1. **Literal 4D `SU(2)` small-field Weitzenböck coercivity & block-tree gauge fixing** ([`literal_4d_weak_rg_block.lean`](../../ym/lean/ym_mass_gap/quantum_rigidity/literal_4d_weak_rg_block.lean) + [`s3_weitzenbock_explicit.lean`](../../ym/lean/ym_mass_gap/scale_anomaly/s3_weitzenbock_explicit.lean)),
2. **Exact measure-theoretic two-region variance decomposition & small/large-field mixture Poincaré inequalities** (both worst-case and Peierls-tilted under eigenmode non-concentration, plus localization sharpness),
3. **The Peierls-tilted sub-AF exponential barrier recursion & continuum mass-gap theorem** extending [`quantum_greenkubo_uv_theorems.lean`](../../ym/lean/ym_mass_gap/scale_anomaly/quantum_greenkubo_uv_theorems.lean) to lift the Pivot-1A tunneling barrier ceiling strictly past `6π²/11` to `6π²/11 + c_P`, and
4. **Integrated-curvature rebalancing (`Ric_{S³} = 2` vs `Ric_{S¹} = 0`), intermediate-window `APE2`/`APE3` thresholds, and constructive sub-Peierls exponential `β_UV` bounds**.

All formal proofs live in [`lean/ym_smallfield_peierls_uv_gap.lean`](lean/ym_smallfield_peierls_uv_gap.lean) under namespace `Results.YMSmallFieldPeierlsUVGap`.

---

## Theorem Catalog (`lean/ym_smallfield_peierls_uv_gap.lean`)

### Section 1: Volume-Uniform Literal 4D `SU(2)` Small-Field Conditional Hessian Floor
| Declaration | Lines | Summary |
| :--- | :--- | :--- |
| `literal_4d_smallField_weitzenbock_floor` | L131–L181 | For every 4D volume `(L, T)` (`[NeZero L] [NeZero T]`), `U ∈ SmallField4 (2*L) (2*T) η`, `c₀ > 0`, `β > 0`, and `0 ≤ η ≤ c₀² / 1800`: proves every plaquette obeys `1 - P₀ ≤ η ≤ (c₀ / (2 C_W))² / 2` (`C_W = 6(1+√2)`), the `2⁴`-block tree-gauge-fixed field `U' = gaugeTransform4 (blockTreeGaugeField4 U) U` remains in `SmallField4` with `su2ImNormSq (U' e) ≤ 18 η ≤ c₀² / 100` on every intra-block link, and the conditional Bakry–Émery curvature floor obeys `2 + (c₀/2) β ≤ 2 + (c₀ - C_W √(2η)) β` (and per-plaquette) uniformly in `(L, T)`. |
| `su2_vs_u1_ricci_reserve_separation` | L189–L211 | Exact Gate-1 separation between compact `SU(2) ≅ S³` (`Ric = 2`, floor stays `> 2` for all `β > 0`) and Abelian `U(1) ≅ S¹` (`Ric = 0`, small-field floor `(c₀/2) β → 0` as `β → 0⁺`). |
| `literal_4d_smallField_inverse_gap_bound` | L218–L238 | Volume-uniform inverse-gap bound `0 < 1 / (2 + (c₀/2) β) ≤ min (1/2) (2 / (c₀ β))` for all `c₀, β > 0` and any `γ ≥ 2 + (c₀/2) β`. |

### Section 2: Exact Two-Region Variance Decomposition & Mixture Poincaré Inequalities
| Declaration | Lines | Summary |
| :--- | :--- | :--- |
| `two_region_law_of_total_variance` | L310–L368 | Directly on any probability space `(Ω, μ)` (`[IsProbabilityMeasure μ]`), measurable `G`, and square-integrable `f`, proves unconditionally (including degenerate `p = 0, 1` edge cases) `μ_tot = (1 - p) μ_G + p μ_B` and `∫ (f - μ_tot)² dμ = (1 - p) v_G + p v_B + p(1 - p)(μ_G - μ_B)²` where `p = μ.real Gᶜ`. |
| `two_region_poincare_worst_case` | L378–L404 | Zero-delocalization-assumption mixture Poincaré inequality `v_tot ≤ (max (1/γ_G) (1/γ_B) + p(1 - p) C_br) E_tot`. |
| `two_region_poincare_peierls_tilted` | L414–L446 | Under eigenmode non-concentration `E_B ≤ κ_deloc E_tot`, proves `v_tot ≤ (1/γ_G + (p κ_deloc)/γ_B + p(1 - p) C_br) E_tot`, where the Peierls probability `p` explicitly multiplies `1/γ_B`. |
| `two_region_conditional_poincare_mixture` | L459–L507 | Measure-space theorem on `(Ω, μ)` wiring `two_region_law_of_total_variance` and an integrable Dirichlet energy density `e ≥ 0` (`E_tot = (1 - p) E_G + p E_B`) directly to both the worst-case and Peierls-tilted Poincaré bounds. |
| `two_region_poincare_localization_sharpness` | L515–L531 | Proves sharpness of the delocalization factor: when `E_G = 0`, `E_B = (1/p) E_tot` forces `κ_deloc ≥ 1/p`, canceling `p` identically (`(p · 1/p)/γ_B = 1/γ_B`) in agreement with `localized_coarse_block_nogo`. |
| `literal_4d_smallField_variance_decomposition` | L539–L562 | Direct instantiation of `two_region_law_of_total_variance` on literal `Config4 (2*L) (2*T)` partitioned by `SmallField4 (2*L) (2*T) η` (`0 ≤ η < 1`) for any Borel probability measure `μ` and any continuous observable `f`. |

### Section 3: Peierls-Tilted Sub-AF Exponential Barrier Recursion & Continuum Mass Gap
| Declaration | Lines | Summary |
| :--- | :--- | :--- |
| `peierls_tilted_subexp_barrier_recursion` | L656–L822 | For any compact simple `g : Gauge` and any split inverse gap `1/γ_fluct j ≤ 1/(2 + c₁ β_j) + A_P exp(-c_P β_j) · A_B exp(α_B β_j)` with `α_B < c_P + 1/(κ afBetaSlope g)`, unifies BOTH `α_B ≤ c_P` (super-exponential Peierls win) and `c_P < α_B < c_P + 1/(κ afBetaSlope g)` via `α_net = max 0 (α_B - c_P)` to prove `β_0 C_0 ≤ 4^K (β_UV C_UV + M)` with explicit closed-form `K`-independent `M > 0`. |
| `peierls_tilted_subexp_continuum_gap` | L829–L940 | Wires `peierls_tilted_subexp_barrier_recursion` straight through `Survival.Scaling` into `HasContinuousGap` and dyadic `Axis.SmallMean` for every `g : Gauge`. |
| `su2_peierls_tilted_ceiling_gt` | L946–L964 | Proves for 4D `SU(2)` (`ca = 2`, `κ = 4`) that the Peierls-tilted ceiling equals `6π²/11 + c_P`, satisfies `5.38 + c_P < 6π²/11 + c_P`, and strictly exceeds Pivot 1A's `6π²/11` whenever `c_P > 0`. |
| `su2_peierls_tilted_continuum_gap` | L969–L1007 | Explicit 4D `SU(2)` continuum mass-gap instantiation for all `α_B ≤ 5.38 + c_P`. |
| `peierls_tilted_superexp_win_vs_ceiling_lift` | L1018–L1048 | Explicitly certifies the simplified `α_B ≤ c_P` closed form (`α_net = 0`, `r = 1/4`, `M = 1/(3 c₁) + A_P A_B (β_UV/3 + 4 Δβ/9)`) and constructs an explicit exponent `α_B = 1/(κ afBetaSlope g) + c_P/2` strictly above Pivot 1A's ceiling that still converges (`r < 1`). |

### Section 4: Integrated-Curvature Rebalancing, `APE2`/`APE3` Windows, & Sub-Peierls Exponential `β_UV`
| Declaration | Lines | Summary |
| :--- | :--- | :--- |
| `su2NormalizedBE`, `u1NormalizedBE` | L1055–L1059 | Normalized Bakry–Émery curvatures `λ_act + 2/β` (`SU(2)`, `Ric_{S³} = 2`) and `λ_act` (`U(1)`, `Ric_{S¹} = 0`). |
| `ricci_boosted_be_threshold_su2_vs_u1` | L1077–L1108 | Proves `0 < su2NormalizedBE lam_act β ↔ -2/β < lam_act` vs `0 < u1NormalizedBE lam_act ↔ 0 < lam_act`, strict Gate-1 separation on `-2/β < lam_act ≤ 0`, and explicit certification on `β ∈ [3.8, 5.0]` (`APE2(0.30)` and `APE3(0.25)` intermediate window) where `2/5 ≤ 2/β ≤ 10/19`. |
| `peierls_beats_subpeierls_exp_island_beta_uv` | L1123–L1189 | Upgrades `peierls_beats_polynomial_log_beta_uv` from polynomial islands `β^k` to exponential sub-Peierls islands `exp(α_B β)` (`α_B < c_P`): proves `A_P exp(-c_P β) · A_B exp(α_B β) ≤ ε` for all `β ≥ (1/(c_P - α_B)) log(1 + A_P A_B / ε)`, combined `2ε` bound with `1/(2 + c₁ β)`, and dominance over every polynomial `β^k`. |

### Section 5: Volume-Uniform Literal 4D `SU(2)` Master Assembly
| Declaration | Lines | Summary |
| :--- | :--- | :--- |
| `literal_4d_su2_smallfield_peierls_master` | L1221–L1327 | Unifies Sections 1–4 directly on literal `Config4 (2*L) (2*T)`, `SmallField4 (2*L) (2*T) η`, `configHaar4 (2*L) (2*T)`, and `su2Gauge` into one theorem delivering (I) volume-uniform small-field Weitzenböck, block-tree & Jacobian coercivity, (II) literal 4D small/large integral Peierls split, (III) strict ceiling lift past `6π²/11` & Gate-1 `SU(2)` vs `U(1)` curvature separation, and (IV) `HasContinuousGap` & dyadic `Axis.SmallMean`. |

---

## How This Closes the Gap Between Existing Modules

Prior to this library, three pieces existed separately:
- `literal_4d_weak_rg_block.lean` proved literal 4D `2⁴`-block spanning-tree gauge fixing (`blockTreeGauge4D_smallField_link_bounds`) and the literal 4D `SmallField4 / (SmallField4)ᶜ` partition split (`wilson4D_small_large_integral_split`), without connecting `SmallField4` plaquettes to the Weitzenböck constant `C_W = 6(1+√2)` or to a two-region Poincaré decomposition;
- `s3_weitzenbock_explicit.lean` derived `C_W = 6(1+√2)` and `peierls_beats_polynomial_log_beta_uv` (polynomial islands `β^k` only), without connecting to literal `Config4 (2*L) (2*T)` or exponential large-field tunneling islands;
- `quantum_greenkubo_uv_theorems.lean` proved Pivot 1A's sub-AF barrier recursion (`af_weighted_subexp_barrier_recursion`) with tunneling ceiling `6π²/11`, without incorporating the small-field `2 + (c₀/2) β` floor or Peierls dilution `exp(-c_P β)` to lift the ceiling past `6π²/11`.

`lean/ym_smallfield_peierls_uv_gap.lean` directly imports all three modules and formally stitches them end-to-end:
1. Every `U ∈ SmallField4 (2*L) (2*T) η` (`η ≤ c₀² / 1800`) automatically triggers the volume-uniform Weitzenböck floor `2 + (c₀/2) β` and preserves `SmallField4` under block-tree gauge fixing with `su2ImNormSq (U' e) ≤ c₀² / 100`.
2. Any probability space partitioned by a measurable small-field set (in particular `SmallField4 (2*L) (2*T) η` on `Config4 (2*L) (2*T)`) satisfies the exact Law of Total Variance and both worst-case and Peierls-tilted mixture Poincaré inequalities.
3. Plugging the Peierls-tilted mixture inverse gap into the AF recursion lifts Pivot 1A's ceiling from `6π²/11` to `6π²/11 + c_P` (and gives an explicit closed-form `β_UV` threshold whenever `α_B < c_P`).

---

## Gate-8 Radical Honesty: What Remains Open for the Full Clay 4D Yang–Mills Millennium Problem

Every theorem in `lean/ym_smallfield_peierls_uv_gap.lean` is **100% unconditionally proved in Lean 4** with zero `sorry` and strictly standard axioms `[propext, Classical.choice, Quot.sound]`. At the same time, this library **does NOT claim to resolve the Clay 4D Yang–Mills Millennium Problem unconditionally** — the remaining non-perturbative analytic steps appear explicitly and transparently as hypotheses in `literal_4d_su2_smallfield_peierls_master` and `peierls_tilted_subexp_continuum_gap`:

1. **Conditional small-field & large-field Poincaré constants for the literal blocked 4D Gibbs measure**: Upgrading the pointwise Weitzenböck Hessian lower bound (`2 + (c₀/2) β`) on `SmallField4 (2*L) (2*T) η` into an actual conditional Poincaré inequality `v_G ≤ (1/γ_G) E_G` on the non-convex manifold boundary of `SmallField4`, and proving the large-field conditional Poincaré bound `1/γ_B ≤ A_B exp(α_B β)` and inter-region bridge bound `C_br ≤ A_br exp(α_B β)` with `α_B < c_P + 6π²/11` directly for the literal 4D `SU(2)` blocked conditional measure.
2. **Lowest-eigenmode non-concentration / delocalization (`E_B ≤ κ_deloc E_tot`)**: As `two_region_poincare_localization_sharpness` proves rigorously, without bounding the large-field Dirichlet energy share `E_B / E_tot`, the worst-case bound loses the Peierls factor `p` and reverts to `max(1/γ_G, 1/γ_B)`.
3. **All-scale AF Green–Kubo contraction (`θ_j ≤ 4 (β_{j+1}/β_j)`) and middle-window matching**: Proving the exact asymptotically free two-scale step inequality `hstep`, trajectory bounds `hβ_traj` / `hK_le`, and strong-to-UV anchor `hanchor` for the literal 4D `SU(2)` Wilson action.
4. **Continuum scaling limit construction (`Survival.Scaling`) and transfer-matrix mass recovery (`hMassExact`)**: Constructing the continuum Osterwalder–Schrader semigroup along the exact AF scaling curve `hTune` and verifying the Kogut–Susskind / Langevin spectral gap comparison `√(1 / (β_0 C_0)) ≤ m_k`.

---

## Verification & Audit

Verified directly via:
```bash
LEAN_NUM_THREADS=1 lake build Res_ym_smallfield_peierls_uv_gap
lake env lean -DwarningAsError=true results/ym-smallfield-peierls-uv-gap/lean/ym_smallfield_peierls_uv_gap.lean
```
- **Compilation**: Exit code `0`, zero errors, zero warnings (`-DwarningAsError=true`).
- **Forbidden tokens** (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `sorryAx`): **0** in code (only prose references to "zero-`sorry`" inside doc comments).
- **Axioms** (`#print axioms` on all 17 theorems): strictly `[propext, Classical.choice, Quot.sound]`.
