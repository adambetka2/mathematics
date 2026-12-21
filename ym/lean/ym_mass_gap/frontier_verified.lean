module

public import ym_mass_gap.frontier_verified.item1_su2_beckmann_w1
public import ym_mass_gap.frontier_verified.item1_literal_4d_wilson_lift
public import ym_mass_gap.frontier_verified.item2_su2_u1_separation
public import ym_mass_gap.frontier_verified.item3_perturbed_ir_basin
public import ym_mass_gap.frontier_verified.item4_literal_dual_thomson
public import ym_mass_gap.frontier_verified.item5_balaban_uv_rg
public import ym_mass_gap.frontier_verified.item5_bsqrt2_uv_rg
public import ym_mass_gap.frontier_verified.item5_d4_beta8_uv_rg
public import ym_mass_gap.frontier_verified.item6_greenkubo_ape2_peierls
public import ym_mass_gap.frontier_verified.item7_crossover_walls

/-!
# Umbrella Import: All 7 Past-the-Frontier Yang–Mills Results (100% Pure Lean 4)

Collects all 7 sequentially kernel-verified pure-Lean 4 modules (zero Python, zero C, zero external
oracles, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero
`implemented_by`; strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Item 1 (`item1_su2_beckmann_w1`, `item1_literal_4d_wilson_lift`)**:
   All-angle `S³` Beckmann chordal `W₁ ≤ 1/4` lifting literal 4D `SU(2)` Wilson Haar measure to
   `β < 2/9` (isotropic), `2 / (5 + √10)` (periodic temporal-axial), and `2/7` (open-time temporal
   gauge), plus concave cubic reflection lifts (`2/15`, `4/25`).
2. **Item 2 (`item2_su2_u1_separation` + `su2_separation`)**:
   Certified 4D Wilson `SU(2)` vs `U(1)` non-Abelian separation past `β_c^{U(1)} ≈ 1.011133` at
   `β = 51/50 = 1.020` and `β = 511/500 = 1.022`, all-spin & `DMAX = 11` exact `6j²`, and concrete
   rational 5-moment dual LP certificate.
3. **Item 3 (`item3_perturbed_ir_basin`)**:
   Perturbed-action IR contraction basin at `β = 67/100` (`a_KP = 35/100`, `> 39%` headroom, literal
   `su2WeylIntegral` `APE2` character dominance for `d = 2, 3, 4`, `5,454×` box collapse `600,000 → 110`).
4. **Item 4 (`item4_literal_dual_thomson` + `dp_gtg_ym` + `ym_dual_thomson_1loop_af`)**:
   1-loop & 2nd-order spanning-tree Sylvester Dual-Thomson UV wall-breaker instantiated directly on
   literal 4D `Config4 (2*L) (2*T)` (`BundleGraph`, `blockTreeWalk4`, `blockTreeReduce4`,
   `blockTreeFlux4`, and literal 4D plaquette quadratic commutator `plaqCommMat4`).
5. **Item 5 (`item5_balaban_uv_rg`, `item5_bsqrt2_uv_rg`, `item5_d4_beta8_uv_rg`)**:
   Quantitative infinite-volume 4D Balaban UV-RG induction (`∀ p ∈ ℝ⁴` exact intertwining, coarse
   gauge invariance, ghost spectral gap `≥ 2`; exact non-perturbative `S³` quaternion coercivity;
   exact 4-cube Bianchi ratio `≥ 9/5`; trapping cone `ε_k ≤ 2/25` & universal 2-loop asymptotic
   scaling `2^{-K} = Θ(β₀^{51/121} exp(-(3π²/11) β₀))` for ALL `β₀ ≥ 200 → ∞`; Gate-1 `U(1)` stalling),
   sharpened `5.71×` down to `β_* = 35 → ∞` via chiral 4D `b = √2` Balaban RG (all-`p` exact
   intertwining & rank-drop cure, ghost gap `≥ 7/2`, unified orthogonal-projection `S³` coercivity,
   exact infinite-series Kotecký–Preiss Cayley-tree remainder `a - a²/2 - a e^{-a} < 14/100`,
   trapping cone `ε_k ≤ 3/50`, universal 2-loop scaling `(√2)^{-K}`, & Gate-1 `U(1)` stalling `> 4999`),
   and pulled a further `4.375×` down to **`β_* = 8 → ∞`** (`25×` down from `200`) via the
   exact 4D checkerboard `D₄` index-`2` self-similar RG cycle (`ℤ⁴ → D₄ → √2 ℤ⁴ ≅ ℤ⁴`, constant
   Step-1 ghost spectral gap `= 8`, Step-2 ghost gap `≥ 4`, exact all-`p, q` intertwining & coarse
   gauge invariance), exact `SU(2)` cubic Euler-IBP & `Δ_C V₃ ≡ 0` antisymmetry, and the
   Constructive Balaban–Nicolai Normal-Form Stability Theorem at strict `q = 2` Cauchy–Schwarz
   (exact 2-cross-product `S³` coercivity, global bi-Lipschitz diffeomorphism injectivity,
   traceless `[v ×]` Jacobian with sharp FTC `Complex.log_eq_integral` remainder, coupled trapping
   cones `ε_{ℤ⁴} ≤ 13/100`, `ε_{D₄} ≤ 9/50`, universal 2-loop scaling `(√2)^{-K}` on `[8, ∞)`, &
   Gate-1 `U(1)` stalling `> 4999.9`).
6. **Item 6 (`item6_greenkubo_ape2_peierls` + `ym_smallfield_peierls_uv_gap`)**:
   Exact all-momentum 4D infinite-volume Floquet–Bloch `APE2(0.30)` hard spectrum (`λ_min = 162/625`,
   `θ_hard = 625/162 < 4`, sharp at `k* = (π/2)^4`), universal soft-blocking Dirichlet floor
   `θ_soft(λ) ≥ 4`, literal 4D 15/16 residual gauge invariance, and Peierls-tilted Green–Kubo UV bridge.
7. **Item 7 (`item7_crossover_walls`)**:
   Bare `6j²` isolated `K₄` survival past roughening (`β = 39/20 = 1.95`), literal `YMMassGap.su2HeatKernel`
   antipodal concavity (`V''(π) < -51/50 < 0`), exact 7-link `K_{2,2,2,2}` Maxwell `35/24`, exact `[0,2]^4`
   spanning-tree Gaussian DS (`max = 4, mean = 27/7`), universal all-`b ≥ 2` `[0,b]^4` DS `≥ b`, and
   universal `ℤ⁴` `D₄` `K = 2` link-disjointness & `K = 8` 2D-plane zero-cycle forest coloring.
-/
