module

public import ym_mass_gap.nonabelian_rigidity.su2_spectral_gap
public import ym_mass_gap.nonabelian_rigidity.shell_fisher
public import ym_mass_gap.nonabelian_rigidity.ir_cft_obstruction
public import ym_mass_gap.nonabelian_rigidity.wilson_4d_gap
public import ym_mass_gap.nonabelian_rigidity.su2_chordal_w1
public import ym_mass_gap.nonabelian_rigidity.su2_parallel_block_lift
public import ym_mass_gap.nonabelian_rigidity.multiscale_rg_bridge

/-!
# Non-Abelian Rigidity Package (`ym_mass_gap.nonabelian_rigidity`)

Three formally verified pillars for the 4D `SU(2)` Yang–Mills Quantum Rigidity audit & attack:

1. **Pillar 1 — Exact Continuum 4D IR-CFT Obstruction (`shell_fisher`, `ir_cft_obstruction`)**:
   - Exact Bessel `K_ν` shell identities (`VShell z < 6`, `u2Shell z = z² - 4 xShell z`,
     Fisher variance excess `Var ≥ V - 6` with strict inequality on non-trivial mixtures).
   - Exact Banks–Zaks (`banks_zaks_ir_collapse`) and closed-form `N = 2` Seiberg–Witten
     (`seiberg_witten_finite_time_trap`, `seiberg_witten_ir_collapse`, `seiberg_witten_L_spike`)
     obstructions proving continuum 2-point stress-tensor rigidity cannot force `m > 0`
     without independently excluding `c_IR > 0`.
2. **Pillar 2 — Exact Uniform-in-`κ` `S³ = SU(2)` Single-Link Spectral Gap (`su2_spectral_gap`)**:
   - Four exact closed-form Lyapunov supersolutions + Picone/Agmon–Allegretto–Piepenbrink
     integration + Darboux SUSY factorization proving `λ₁^{SU(2)}(κ) ≥ max(3, 7/4 + 3κ/4)`
     and `Var_{p_κ}(⟨u, w⟩) ≤ min(1/4, 4/(11 + 3κ))` for ALL `κ ≥ 0`, defeating pointwise
     Bakry–Émery (`2 - κ`), Holley–Stroock (`3 e^{-2κ}`), and abelian `U(1)` everywhere.
3. **Pillar 3 — 4D `SU(2)` Wilson Gap, All-Angle Chordal `W₁` Lift & Multiscale RG Bridge (`wilson_4d_gap`, `su2_chordal_w1`, `multiscale_rg_bridge`)**:
   - Exact `SU(2)` plaquette mixed-Hessian operator norm `= 1` (Euler four-square identity).
   - Sharp uniform-in-volume `L²` Glauber–Otto–Reznikoff Poincaré inequality (`1 / (ρ(1 - γ))`)
     and weighted exponential covariance decay on arbitrary finite graphs.
   - 4D `SU(2)` Wilson specialization across `0 < β < √3 / 9 ≈ 0.19245` (`√3 / 7 ≈ 0.24744`
     in temporal gauge), strictly beating `Feedback.rate β`, `1/12` (Bakry–Émery), `√2/18` (`U(1)`
     by exact factor `√6`), `1/18`, and `1/72`.
   - Elementary `B⁴` divergence-free Beckmann flow (`su2_chordal_w1`) proving all-angle `S³`
     chordal `W₁ ≤ m(κ)/κ < 1/4` and lifting unconditional `L²` Poincaré & covariance decay via
     `GlauberW1System` (separating chordal `lip` from `L²` `gNorm`) to `β < 2/9` isotropic,
     `β < 2/(5 + √10)` periodic temporal-axial, and `β < 2/7` temporal gauge (`2×` over 4D `U(1)`).
   - Pure-analytic straight-chord-in-`ℝ⁴` multi-link Dobrushin–Shlosman parallel-block lift
     (`su2_parallel_block_lift`): perfect-cube Riccati subsolution `su2MeanCos_cubic_lower`,
     exact `su2Psi`/`su2Psi1`/`su2Psi2`/`su2Psi3` derivatives and sharp bounds (`-1/192 ≤ Ψ'' ≤ 0`,
     `-1/3072 ≤ Ψ''' ≤ 1/1152`), opposite-sign cancellation, Holley–Stroock & perturbed chordal
     `W₁` covariance, exact 4D `Link4 L T` (`4 ≤ L, 4 ≤ T`) parallel-satellite combinatorics
     (`(0, 90, 12)` isotropic & `(2, 44, 8)` temporal gauge), and `block_dlr_exponential_decay`
     pushing unconditional 4D `SU(2)` exponential decay strictly past `2/7` to `β ≤ 31/100 = 0.310`
     isotropic (zero gauge fixing) and `β ≤ 73/200 = 0.365` temporal gauge, plus Gate-1 `U(1)`
     contrast (`U(1)` breaks below `0.19 ≪ 1.01`).
   - Dyadic transfer-gap descent (`B = 2^r`), Multiscale RG-to-Nonabelian-Basin Continuum Mass
     Gap theorem, bare-scale no-go contrast, 1-loop asymptotic freedom RG invariance, and
     4-filter physical separation isolating the open Clay crossover window.
-/
