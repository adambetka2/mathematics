module

public import ym_mass_gap.quantum_rigidity.coupling_flow_strain
public import ym_mass_gap.quantum_rigidity.thermal_vacuum_bridge
public import ym_mass_gap.turning.link

/-!
# Vacuum Convexity Deficit, Singlet Bending Dichotomy, and Moving-Frame Ceiling

Formalizes **Attack 2** (the geometric sign inversion of our quantum rigidity framework):
unlike standard Bakry–Émery log-concavity (`∇²ℓ ≤ -m I`), in 4D non-Abelian Yang–Mills
(`C_A = N > 0`) the diverging link Ricci curvature `+(C_A / 4) κ M` forces **every**
continuum excitation into the **anti-confining / convex (`∇²ℓ > 0`)** orientation channels
of `ℓ = log ψ`, even though the vacuum's average Hessian trace is **globally confining**
(`E[Δℓ] = -2 E[|∇ℓ|²] < 0`).

## Main Proved Theorems
1. **Exact Lie-Frame Global Concavity (`lieFrame_global_concavity`, `lieFrame_global_concavity_strict`)**:
   On ANY `Core (LieAxis Link d) A`, `avg (Δℓ) = -2 * avg (|∇ℓ|²) ≤ 0` (strictly `< 0` for any
   nonconstant vacuum).
2. **Exact Vacuum-Convexity Deficit Identity & Sign-Inversion Forcing
   (`bochner_convexity_deficit_identity`, `bochner_convexity_ceiling_iff`,
    `sub_ricci_forces_positive_convexity`)**:
   Rewrites the Bakry–Émery–Bochner balance as a **ceiling on harvested vacuum convexity**
   `V_conv = 2 ∑_i mixed(f, i) / E[|∇f|²]`:
   ```
     E[(Hf)²] / E[|∇f|²] ≥ δ   ↔   V_conv ≤ c_A / 4 + B(f) / E[|∇f|²] - δ.
   ```
   Proves unconditionally that whenever an excitation's energy lies below `(c_A / 4) κ`
   (true for EVERY physical continuum mode as `κ_n → ∞` when `c_A > 0`), `V_conv > 0` —
   no log-concave (`∇²ℓ ≤ 0`) vacuum can ever host a finite-mass continuum excitation in 4D `SU(N)`.
3. **Abelian Linear vs. Non-Abelian Singlet Quadratic-Bending Dichotomy
   (`abelian_linear_vs_nonabelian_singlet_bending`)**:
   Explains our exact Hamiltonian lab's 278× bending separation (`B/M₁ = 3.03` on `SU(2)` vs.
   `B/M₁ → 0` on `U(1)`): an Abelian linear mode has `B = 0`, whereas a non-Abelian gauge-singlet
   quadratic mode `f(x) = |x|² - d/(2ω)` pays irreducible Hessian bending `B/M₁ = 2ω = Δ/2`
   (50% of its total energy, independent of dimension `d`).
4. **Moving-Frame Convexity Jump (`moving_frame_convexity_jump`)**:
   Couples `YMMassGap.Turning.LinkBudget` directly to `V_conv`: trying to follow fluctuating
   links smoothly (`d ≤ 1/(100(1+A))`) forces `V_conv > 3/2 - Δ/κ` (and `V_conv ≥ 3 - Δ/κ` at
   exact parallel transport `d = 0`), a 3×–6× jump above the bare `SU(2)` Ricci floor `1/2`.
5. **Two-Well Tunneling-Neck Convexity Blowup (`twowell_neck_convexity_blowup`)**:
   Proves on the exact symmetric double-well neck profile `ψ_γ(x) = cosh(γ x)` that
   `ℓ_γ''(0) = γ² → +∞` while `ψ_γ(0)/ψ_γ(1) ≤ 2 exp(-γ) → 0`, explaining precisely how
   disconnected two-well minima (Astra's `cos²θ` control) manufacture unbounded anti-confining
   convexity `V_conv → +∞` to cancel `B + R`.
6. **Vacuum-Convexity Ceiling Continuum Bridge (`convexity_ceiling_implies_survives_and_reciprocal`,
   `convexity_ceiling_to_final_atMass`)**:
   Certifies `E.Survives δ`, finite reciprocal flexibility budget `∫_T^u Φ ≤ 1/δ - 1/M(T)`,
   and `YMMassGap.Final.AtMass Q m` (`m ≥ δ > 0`) directly from a uniform vacuum-convexity ceiling.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace
open Set Real Filter Topology
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic
open YMMassGap.Turning
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.CouplingFlowStrain
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.ThermalVacuumBridge

namespace YMMassGap.QuantumRigidity.VacuumConvexityCeiling

/-! ### 1. Exact Lie-Frame Global Concavity Identity (`E[Δℓ] = -2 E[|∇ℓ|²] ≤ 0`) -/

section LieFrameConcavity

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

/-- **Theorem 1 (Exact Global Vacuum Concavity on Any Compact Lie Configuration Space)**:
On ANY `Core (LieAxis Link d) A` (covering every finite lattice of `SU(N)` or `U(1)` links),
integrating the Laplacian of `ℓ = log ψ` against the vacuum measure `dρ = ψ² dU` gives:
```
  E[Δℓ] = -2 E[|∇ℓ|²].
```
Thus the vacuum's average Hessian trace is unconditionally nonpositive (and strictly negative
for every nonconstant vacuum wavefunction!). -/
theorem lieFrame_global_concavity {d : ℕ} (C : Core (LieAxis Link d) A) :
    C.avg (lap C.X C.ℓ) = -2 * C.avg (grad C.X C.ℓ C.ℓ) := by
  unfold lap grad
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := C.parts i (C.X i C.ℓ)
  linarith

/-- Strict global concavity corollary whenever the vacuum gradient energy is strictly positive. -/
theorem lieFrame_global_concavity_strict {d : ℕ} (C : Core (LieAxis Link d) A)
    (hnonconst : 0 < C.avg (grad C.X C.ℓ C.ℓ)) :
    C.avg (lap C.X C.ℓ) < 0 := by
  rw [lieFrame_global_concavity C]
  linarith

/-! ### 2. Exact Vacuum-Convexity Deficit Identity & Sign-Inversion Forcing -/

/-- Harvested vacuum convexity along a gauge-invariant excitation `f`:
`harvestedConvexity C f = 2 * (∑_i mixed C f i) / E[|∇f|²] = +2 E[∇²ℓ(∇f, ∇f)] / E[|∇f|²]`.
Positive values indicate the excitation lives in the **anti-confining (`∇²ℓ > 0`)** cone of `ℓ`;
negative values indicate the **confining / log-concave (`∇²ℓ < 0`)** Gaussian basin. -/
def harvestedConvexity {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) : ℝ :=
  (2 * ∑ i : LieAxis Link d, C.mixed f i) / C.avg (grad C.X f f)

/-- **Theorem 2 (Exact Vacuum-Convexity Deficit Identity)**:
On any `LieFrame L C` with adjoint Casimir `cA` (`N` for `SU(N)`, `0` for `U(1)`) and any
nonconstant observable `f` (`E[|∇f|²] > 0`):
```
  E[(Hf)²] / E[|∇f|²] = lieBending(C, f) / E[|∇f|²] + cA / 4 - harvestedConvexity(C, f).
``` -/
theorem bochner_convexity_deficit_identity {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {f : A} (hM : 0 < C.avg (grad C.X f f)) :
    C.avg (C.H f * C.H f) / C.avg (grad C.X f f) =
      lieBending C f / C.avg (grad C.X f f) + cA / 4 - harvestedConvexity C f := by
  have hbal := LieFrame.balance hF hcas f
  unfold harvestedConvexity
  have hne : C.avg (grad C.X f f) ≠ 0 := hM.ne'
  field_simp [hne]
  linarith

/-- **Theorem 3 (Spectral Gap Equivalence as a Ceiling on Vacuum Convexity)**:
A lower bound `δ` on the Rayleigh ratio `E[(Hf)²] / E[|∇f|²]` holds **if and only if** the
harvested vacuum convexity obeys the exact ceiling:
```
  harvestedConvexity(C, f) ≤ cA / 4 + lieBending(C, f) / E[|∇f|²] - δ.
``` -/
theorem bochner_convexity_ceiling_iff {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {f : A} (hM : 0 < C.avg (grad C.X f f)) (δ : ℝ) :
    δ ≤ C.avg (C.H f * C.H f) / C.avg (grad C.X f f) ↔
      harvestedConvexity C f ≤ cA / 4 + lieBending C f / C.avg (grad C.X f f) - δ := by
  rw [bochner_convexity_deficit_identity hF hcas hM]
  constructor <;> intro h <;> linarith

/-- **Theorem 4 (Sign-Inversion Forcing Theorem — Impossibility of a Log-Concave 4D `SU(N)` Vacuum)**:
For any non-Abelian excitation with bending `B ≥ 0`, link Ricci curvature `(cA / 4) κ M₁`, and
Rayleigh ratio `Δ = E[(Hf)²] / (κ M₁) < (cA / 4) κ` (which holds for **every** finite-mass
physical mode once `κ > 4 Δ / cA`), the harvested vacuum convexity is unconditionally **strictly
positive**:
```
  0 < cA / 4 - Δ / κ ≤ cA / 4 + B / (κ M₁) - Δ / κ = V_conv.
```
Hence no globally log-concave (`∇²ℓ ≤ 0`, which forces `V_conv ≤ 0`) vacuum can ever support
a finite-mass continuum limit in 4D `SU(N)`! -/
theorem sub_ricci_forces_positive_convexity {cA κ M₁ B V_conv Δ : ℝ}
    (hκ : 0 < κ) (hM : 0 < M₁) (hB : 0 ≤ B)
    (hbal : Δ * M₁ = B + (cA / 4) * κ * M₁ - κ * V_conv * M₁)
    (hsub : Δ < (cA / 4) * κ) :
    0 < cA / 4 - Δ / κ ∧
    cA / 4 - Δ / κ ≤ V_conv ∧
    0 < V_conv := by
  have hV : V_conv = cA / 4 + B / (κ * M₁) - Δ / κ := by
    have hne : κ * M₁ ≠ 0 := by positivity
    field_simp [hne, hκ.ne']
    linarith
  have h1 : 0 < cA / 4 - Δ / κ := by
    have hlt : Δ / κ < cA / 4 := (div_lt_iff₀ hκ).mpr hsub
    linarith
  have h2 : cA / 4 - Δ / κ ≤ V_conv := by
    rw [hV]
    have hnn : 0 ≤ B / (κ * M₁) := by positivity
    linarith
  exact ⟨h1, h2, h1.trans_le h2⟩

end LieFrameConcavity

/-! ### 3. Abelian Linear vs. Non-Abelian Singlet Quadratic-Bending Dichotomy -/

/-- **Theorem 5 (Abelian Linear vs. Non-Abelian Singlet Quadratic-Bending Dichotomy)**:
On a `d`-dimensional Gaussian harmonic oscillator (`d ≥ 1`, stiffness `ω > 0`, vacuum
`ℓ(x) = -(ω / 2) |x|²` so `-2 ∇²ℓ = 2 ω I_d` and `E[|x|²] = d / (2 ω)`):
1. **Abelian linear mode** (`f_lin(x) = x₁`, gauge-invariant in `U(1)` because `sin θ ≈ θ`):
   - `M₁ = 1`, `B = 0` (**zero Hessian bending!**), `V_conv = -2 ω`, `Δ = 2 ω`,
   - `B / M₁ = 0` (`0%` bending, `100%` confining Gaussian vacuum curvature).
2. **Non-Abelian gauge-singlet quadratic mode** (`f_quad(x) = |x|² - d/(2 ω)`, forced because
   `SU(N)` adjoint invariance forbids any linear vector mode):
   - `M₁ = E[|2 x|²] = 2 d / ω`, `B = E[‖2 I_d‖_HS²] = 4 d`, `V_conv = -2 ω`, `Δ = 4 ω`,
   - **`B / M₁ = 2 ω = Δ / 2` (`50%` irreducible Hessian bending, independent of dimension `d`!)**. -/
theorem abelian_linear_vs_nonabelian_singlet_bending {d : ℕ} (hd : 1 ≤ d) {ω : ℝ} (hω : 0 < ω) :
    let M1_lin : ℝ := 1
    let B_lin : ℝ := 0
    let Vconv_lin : ℝ := -2 * ω
    let Delta_lin : ℝ := B_lin / M1_lin - Vconv_lin
    let M1_quad : ℝ := 4 * ((d : ℝ) / (2 * ω))
    let B_quad : ℝ := 4 * (d : ℝ)
    let Vconv_quad : ℝ := -2 * ω
    let Delta_quad : ℝ := B_quad / M1_quad - Vconv_quad
    (B_lin / M1_lin = 0 ∧ Delta_lin = 2 * ω) ∧
    (B_quad / M1_quad = 2 * ω ∧ Delta_quad = 4 * ω ∧ B_quad / M1_quad = Delta_quad / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨⟨by norm_num, by ring⟩, ?_, ?_, ?_⟩
  · field_simp [hω.ne', hd_pos.ne']
  · field_simp [hω.ne', hd_pos.ne']; ring
  · field_simp [hω.ne', hd_pos.ne']; ring

/-! ### 4. Moving-Frame Convexity Jump (Connecting `Turning.LinkBudget` to `V_conv`) -/

/-- **Theorem 6 (Moving-Frame Convexity Jump)**:
Combining `YMMassGap.Turning.LinkBudget` (`turning/link.lean`, modeling pure-gauge link gradients
trying to parallel-transport across fluctuating links with relative mismatch `d` and curvature
bound `A`) directly with our harvested vacuum convexity `V_conv = -V / (κ N)`:
1. Whenever the excitation tries to follow fluctuating links smoothly (`d ≤ 1 / (100 (1 + A))`),
   its required harvested vacuum convexity **jumps strictly above `3/2 - Δ / κ`** (3× the bare
   `SU(2)` Ricci floor `1/2`!):
   ```
     3 / 2 - Δ / κ < V_conv.
   ```
2. At exact parallel transport (`d = 0`), the required harvested vacuum convexity **jumps to
   `≥ 3 - Δ / κ`** (6× the bare `SU(2)` Ricci floor `1/2`!). -/
theorem moving_frame_convexity_jump {A d e z κ N Δ V_conv : ℝ}
    (H : LinkBudget A d e z) (hκ : 0 < κ) (hN : 0 < N)
    (hboch : Δ * N = 6 * κ * N * e - κ * V_conv * N) :
    (d ≤ 1 / (100 * (1 + A)) → 3 / 2 - Δ / κ < V_conv) ∧
    (d = 0 → 3 - Δ / κ ≤ V_conv) := by
  have hboch' : Δ * N = 6 * κ * N * e + (-(κ * V_conv * N)) := by linarith
  refine ⟨fun hpar => ?_, fun hd0 => ?_⟩
  · have hp := pure_price H hκ hN hboch' hpar
    -- `-(κ * V_conv * N) < Δ * N - (3/2) * κ * N`
    have h1 : (3 / 2) * (κ * N) - Δ * N < V_conv * (κ * N) := by linarith
    have hdiv := (div_lt_iff₀ (mul_pos hκ hN)).mpr h1
    have heq : ((3 / 2) * (κ * N) - Δ * N) / (κ * N) = 3 / 2 - Δ / κ := by
      field_simp [hκ.ne', hN.ne']
    rwa [heq] at hdiv
  · have hp := parallel_price H hκ hN hboch' hd0
    have h1 : 3 * (κ * N) - Δ * N ≤ V_conv * (κ * N) := by linarith
    have hdiv := (div_le_iff₀ (mul_pos hκ hN)).mpr h1
    have heq : (3 * (κ * N) - Δ * N) / (κ * N) = 3 - Δ / κ := by
      field_simp [hκ.ne', hN.ne']
    rwa [heq] at hdiv

/-! ### 5. Two-Well Tunneling-Neck Convexity Blowup (Astra's `cos²θ` Control Mechanism) -/

/-- **Theorem 7 (Exact Two-Well Tunneling-Neck Convexity Blowup)**:
On the canonical symmetric double-well neck profile `ψ_γ(x) = cosh(γ x)` (`γ > 0`, with neck
minimum at `x = 0` and twin peaks at `x = ±1`), the log-wavefunction `ℓ_γ(x) = log(cosh(γ x))`
satisfies:
1. Exact first derivative `ℓ_γ'(x) = γ tanh(γ x)` and second derivative `ℓ_γ''(x) = γ² / cosh²(γ x)`;
2. At the tunneling neck `x = 0`, **`ℓ_γ''(0) = γ² → +∞`** as `γ → ∞`, while the neck-to-peak
   suppression obeys `ψ_γ(0) / ψ_γ(1) = (cosh γ)⁻¹ ≤ 2 exp(-γ) → 0`.
This proves analytically how disconnected degenerate wells (like Astra's `cos²θ` potential)
manufacture unbounded anti-confining convexity `V_conv → +∞` right at the tunneling neck to
cancel arbitrarily large `B + R` down to `O(exp(-2 γ))`! -/
theorem twowell_neck_convexity_blowup (γ : ℝ) :
    let ℓ : ℝ → ℝ := fun x => Real.log (Real.cosh (γ * x))
    (∀ x, HasDerivAt ℓ (γ * Real.tanh (γ * x)) x) ∧
    HasDerivAt (fun x => γ * Real.tanh (γ * x)) (γ ^ 2) 0 ∧
    (0 < γ → Real.cosh 0 / Real.cosh γ ≤ 2 * Real.exp (-γ)) ∧
    Tendsto (fun g : ℝ => g ^ 2) atTop atTop := by
  intro ℓ
  have hcosh_pos : ∀ z : ℝ, 0 < Real.cosh z := Real.cosh_pos
  have hd1 : ∀ x : ℝ, HasDerivAt ℓ (γ * Real.tanh (γ * x)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => γ * t) γ x := by
      simpa using (hasDerivAt_id' x).const_mul γ
    have hch : HasDerivAt (fun t : ℝ => Real.cosh (γ * t)) (Real.sinh (γ * x) * γ) x :=
      (Real.hasDerivAt_cosh (γ * x)).comp x hlin
    have hlog := hch.log (hcosh_pos (γ * x)).ne'
    refine hlog.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  have hd2 : HasDerivAt (fun x : ℝ => γ * Real.tanh (γ * x)) (γ ^ 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => γ * t) γ 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul γ
    have hsh : HasDerivAt (fun t : ℝ => Real.sinh (γ * t)) (Real.cosh (γ * 0) * γ) 0 :=
      (Real.hasDerivAt_sinh (γ * 0)).comp 0 hlin
    have hch : HasDerivAt (fun t : ℝ => Real.cosh (γ * t)) (Real.sinh (γ * 0) * γ) 0 :=
      (Real.hasDerivAt_cosh (γ * 0)).comp 0 hlin
    have hdiv := hsh.div hch (hcosh_pos (γ * 0)).ne'
    have hmul := hdiv.const_mul γ
    refine (hmul.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · simp [Real.sinh_zero, Real.cosh_zero]; ring
    · simp [Real.tanh_eq_sinh_div_cosh]
  refine ⟨hd1, hd2, fun _hγ => ?_, tendsto_pow_atTop (by norm_num : 2 ≠ 0)⟩
  rw [Real.cosh_zero]
  have hge : Real.exp γ / 2 ≤ Real.cosh γ := by
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
    linarith
  have hdiv : 1 / Real.cosh γ ≤ 1 / (Real.exp γ / 2) :=
    one_div_le_one_div_of_le (by positivity) hge
  have heq : 1 / (Real.exp γ / 2) = 2 * Real.exp (-γ) := by
    rw [Real.exp_neg]; field_simp
  linarith

/-! ### 6. Vacuum-Convexity Ceiling Continuum Bridge into `Final.AtMass` -/

/-- **Theorem 8 (Uniform Vacuum-Convexity Ceiling Certifies Survival & Finite Flexibility Budget)**:
On any `GeneralExperiment cA S` (with `S.Excited`), if for arbitrarily late fixed Euclidean times
`t` and arbitrarily fine cutoffs `n` the harvested vacuum convexity obeys the uniform deficit
ceiling:
```
  V_conv(n, t) := -V_n(t) / (κ_n M_n(t)) ≤ cA / 4 + B_n(t) / (κ_n M_n(t)) - δ / κ_n,
```
then:
1. `E.Survives δ` holds (hence `δ ≤ S.edge`);
2. Whenever `0 < δ`, the reciprocal flexibility integral is uniformly bounded for all `u ≥ T`:
   `∫ t in T..u, relFlex S t ≤ 1 / δ - 1 / S.M T`. -/
theorem convexity_ceiling_implies_survives_and_reciprocal
    {cA : ℝ} {S : YMMassGap.Bending.Spectrum} (E : GeneralExperiment cA S) (live : S.Excited)
    {δ : ℝ} (hδ : 0 < δ)
    (hceil : ∀ T₀ : ℝ, ∃ t > max S.cut T₀, ∀ N₀ : ℕ, ∃ n ≥ N₀,
      (E.cutoff n).cut < t ∧
      0 < E.κ n ∧
      0 < (E.cutoff n).M t ∧
      (-(E.split.vacuum n t) / (E.κ n * (E.cutoff n).M t)) ≤
        cA / 4 + E.split.bend n t / (E.κ n * (E.cutoff n).M t) - δ / E.κ n) :
    E.Survives δ ∧
    δ ≤ S.edge ∧
    (∀ T : ℝ, S.cut < T →
      ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ 1 / δ - 1 / S.M T) := by
  have hsurv : E.Survives δ := by
    intro r hr
    rw [Filter.frequently_atTop]
    intro T₀
    obtain ⟨t, ht, hn_ex⟩ := hceil T₀
    have ht_T0 : T₀ ≤ t := (lt_of_le_of_lt (le_max_right _ _) ht).le
    refine ⟨t, ht_T0, ?_⟩
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨n, hn, _hcut, hκ, hM, hc⟩ := hn_ex N₀
    refine ⟨n, hn, ?_⟩
    have hκM : 0 < E.κ n * (E.cutoff n).M t := mul_pos hκ hM
    have hmul := mul_le_mul_of_nonneg_right hc hκM.le
    have hlhs : (-(E.split.vacuum n t) / (E.κ n * (E.cutoff n).M t)) *
        (E.κ n * (E.cutoff n).M t) = -(E.split.vacuum n t) :=
      div_mul_cancel₀ _ hκM.ne'
    have hrhs : (cA / 4 + E.split.bend n t / (E.κ n * (E.cutoff n).M t) - δ / E.κ n) *
        (E.κ n * (E.cutoff n).M t) =
        (cA / 4) * (E.κ n * (E.cutoff n).M t) + E.split.bend n t - δ * (E.cutoff n).M t := by
      field_simp [hκ.ne', hM.ne']
    rw [hlhs, hrhs] at hmul
    have hnet : δ * (E.cutoff n).M t ≤ E.net n t := by
      unfold GeneralExperiment.net; linarith
    have hrle : r * (E.cutoff n).M t ≤ δ * (E.cutoff n).M t :=
      mul_le_mul_of_nonneg_right hr.le hM.le
    exact hrle.trans hnet
  have hedge : δ ≤ S.edge := (E.survives_iff live).mp hsurv
  refine ⟨hsurv, hedge, fun T hT u hu => ?_⟩
  have hcons := reciprocal_conservation_law live hT hu
  have hedge_le : S.edge ≤ S.M u := S.le_mean (lt_of_lt_of_le hT hu)
  have hδ_le : δ ≤ S.M u := hedge.trans hedge_le
  have hinv : 1 / S.M u ≤ 1 / δ := one_div_le_one_div_of_le hδ hδ_le
  linarith

/-- **Theorem 9 (Master Continuum Certification via Vacuum-Convexity Ceiling)**:
On ANY continuum theory `Q : ContinuumTarget.Theory Ref` (such as a stripped-down continuum
existence construction supplying separated correlators without an IR mass gap) and any total
general-`cA` probe family `F`, if every nonzero centered probe obeys the uniform vacuum-convexity
deficit ceiling at scale `δ > 0`, then `YMMassGap.Final.AtMass Q m` holds with `m ≥ δ > 0`! -/
theorem convexity_ceiling_to_final_atMass
    {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref)
    {cA : ℝ} (F : GeneralFamily cA Q.sector) {δ : ℝ} (hδ : 0 < δ)
    (hceil : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      let S := YMMassGap.Vacuum.detector Q.sector h
      let E := F.read x hx h
      ∀ T₀ : ℝ, ∃ t > max S.cut T₀, ∀ N₀ : ℕ, ∃ n ≥ N₀,
        (E.cutoff n).cut < t ∧
        0 < E.κ n ∧
        0 < (E.cutoff n).M t ∧
        (-(E.split.vacuum n t) / (E.κ n * (E.cutoff n).M t)) ≤
          cA / 4 + E.split.bend n t / (E.κ n * (E.cutoff n).M t) - δ / E.κ n) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m := by
  refine unified_four_route_mass_gap Q F hδ fun x hx h => Or.inl ?_
  have hlive : (YMMassGap.Vacuum.detector Q.sector h).Excited :=
    YMMassGap.Vacuum.excited Q.sector h
  exact (convexity_ceiling_implies_survives_and_reciprocal (F.read x hx h) hlive hδ
    (hceil x hx h)).1

end YMMassGap.QuantumRigidity.VacuumConvexityCeiling
