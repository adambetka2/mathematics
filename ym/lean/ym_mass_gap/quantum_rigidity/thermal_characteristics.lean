module

public import ym_mass_gap.quantum_rigidity.su4_reflection_positivity
public import ym_mass_gap.quantum_rigidity.weak_coupling_scaling
public import ym_mass_gap.compensation.flow
public import ym_mass_gap.torus.ladder
public import ym_mass_gap.torus.plaquette
public import ym_mass_gap.thermal_bridge.scale
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Thermodynamic Characteristic Propagation & Literal 4D `SU(4)` Finite-Box Pressure Ladder

Connects the microscopic coupling-flow softening rate (`compensation.md`) directly to the
finite-box thermal rigidity engine (`ym_mass_gap.torus.ladder`, `ym_mass_gap.thermal_bridge.scale`)
on the **literal 4D `SU(4)` Wilson Haar–Gibbs measure** (`wilsonPartition4SU4`, `haarSU4`).

## Main Proved Theorems
1. **Thermodynamic Characteristic Propagation (`thermal_characteristic_propagation`,
   `spectral_thermal_characteristic_of_softening_bound`)**:
   - Whenever the bare-lattice thermal excess `H(t, β)` satisfies the first-order characteristic
     PDE inequality `∂_β H + γ(β) * t * ∂_t H ≤ 0` (equivalently `ΔP ≤ γ(β) ΔU`), `H` is
     monotone nonincreasing along the physical-duration characteristic `t(β) = t₀ exp(Γ(β) - Γ(β₀))`:
     `H(t₀ exp(Γ(β) - Γ(β₀)), β) ≤ H(t₀, β₀)`.
   - On ANY finite positive excited spectrum `{E_j(β)}`, `-E_j'(β) ≤ γ(β) E_j(β)` implies
     `log(1 + ∑_j exp(-t(β) E_j(β))) ≤ log(1 + ∑_j exp(-t₀ E_j(β₀)))` with ZERO dependence on
     the multiplicity or spatial volume.
2. **Critical-Point Blowup vs. Asymptotic-Freedom Dichotomy (`thermal_ratio_critical_blowup_vs_af`)**:
   - Any finite-`β_c` power-law critical point `μ(β) = A (β_c - β)^ν` (`ν > 0`) forces the thermal
     softening ratio `-μ'(β)/μ(β) = ν/(β_c - β) → +∞` as `β ↑ β_c` (matching 4D `U(1)` and 1+1D
     Ising), whereas 4D `SU(N)` asymptotic scaling `μ(β) = A exp(-c_N β)` keeps `-μ'/μ = c_N`
     identically constant.
3. **General Single-Passage Attenuation-Scale Law (`general_single_passage_scale`)**:
   - Lifts `ThermalBridge.Wilson.single_passage` from `SU(2)` to ANY differentiable pressure
     function `P : ℝ → ℝ` with `P 0 = 0`, recovering the exact asymptotic-freedom exponent with
     zero multiplicative ladder loss.
4. **Literal 4D `SU(4)` Torus Action, Exact Plaquette Derivative, Ladder & Single-Passage Theorems
   (`su4Action`, `su4_torus_wilson`, `su4_pressure_deriv`, `su4_no_soft_of_plaquette_response`,
    `su4_length_bound_exponential_gap`, `su4_single_passage_asymptotic_freedom`)**:
   - Instantiates `YMMassGap.Torus.Action SU4` with the literal fundamental `SU(4)` Wilson action
     `E(g) = b * (1 - (1/4) Re Tr(g))` and proves `HasDerivAt (su4Pressure n) (su4Response n b) b`
     where `su4Response n b = 486 * n^4 * (su4MeanPlaq n b - su4MeanPlaq (3 * n) b)`.
   - Proves that `su4Response (2 * rung k) z ≤ C * (k + 1)` on the corridor `su4Pressure ≤ 3/2000`
     forces a **uniform-in-volume transfer mass gap on literal 4D `SU(4)` at EVERY finite `b ∈ [0, B]`**.
   - Proves that a constant response bound `≤ C` gives an explicit exponential-in-`b` 4D `SU(4)`
     thermal gap (`su4_length_bound_exponential_gap`), and that the single-passage attenuation bound
     with `v = suNAsympRate 4 = 12 π² / 176` certifies the exact 1-loop 4D `SU(4)` scaling law
     with zero exponent loss (`su4_single_passage_asymptotic_freedom`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Classical
open MeasureTheory Set Real Filter Topology
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.Torus YMMassGap.ThermalBridge YMMassGap.ThermalBridge.Wilson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.SU4RP
open YMMassGap.QuantumRigidity.WeakCouplingScaling

namespace YMMassGap.QuantumRigidity.ThermalCharacteristics

/-! ### 1. Exact Thermodynamic Characteristic Propagation & Critical-vs-AF Dichotomy -/

/-- **Theorem 1 (Exact Thermodynamic Characteristic Propagation)**:
Let `H(t, β)` be the finite-box thermal excess (for a fixed spatial volume) as a function of
inverse temperature `t > 0` and bare coupling `β ≥ β₀`, and let `Γ'(β) = γ(β)` define the
physical-duration characteristic `t(β) = t₀ * exp(Γ(β) - Γ(β₀))`.
If along the characteristic the partial derivatives obey the thermodynamic softening inequality
```
  ∂_β H(t(β), β) + γ(β) * t(β) * ∂_t H(t(β), β) ≤ 0   (equivalently ΔP ≤ γ(β) ΔU),
```
then `H(t(β), β) ≤ H(t₀, β₀)` for ALL `β ≥ β₀`. -/
theorem thermal_characteristic_propagation
    {H Ht Hβ : ℝ → ℝ → ℝ} {Γ γ : ℝ → ℝ} {t₀ β₀ β₁ : ℝ}
    (hβ : β₀ ≤ β₁)
    (_hΓ : ∀ s ∈ Icc β₀ β₁, HasDerivAt Γ (γ s) s)
    (hchain : ∀ s ∈ Icc β₀ β₁,
      let ts := t₀ * Real.exp (Γ s - Γ β₀)
      HasDerivAt (fun u => H (t₀ * Real.exp (Γ u - Γ β₀)) u)
        (Hβ ts s + (γ s * ts) * Ht ts s) s)
    (hchar : ∀ s ∈ Icc β₀ β₁,
      let ts := t₀ * Real.exp (Γ s - Γ β₀)
      Hβ ts s + (γ s * ts) * Ht ts s ≤ 0) :
    H (t₀ * Real.exp (Γ β₁ - Γ β₀)) β₁ ≤ H t₀ β₀ := by
  let g : ℝ → ℝ := fun u => H (t₀ * Real.exp (Γ u - Γ β₀)) u
  have hanti : AntitoneOn g (Icc β₀ β₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc β₀ β₁)
    · exact fun s hs => (hchain s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hchain s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hchain s hs').deriv]
      exact hchar s hs'
  have hle := hanti (left_mem_Icc.mpr hβ) (right_mem_Icc.mpr hβ) hβ
  have hg0 : g β₀ = H t₀ β₀ := by
    dsimp only [g]; rw [sub_self, Real.exp_zero, mul_one]
  simpa only [g, hg0] using hle

/-- **Theorem 2 (Volume- and Multiplicity-Free Spectral Thermal Characteristic Law)**:
For ANY finite excited spectrum `{E_j(β)}_{j ∈ ι}` (of arbitrary multiplicity `|ι|` and on ANY
spatial box!) whose levels satisfy the coupling-flow softening bound `-γ(β) E_j(β) ≤ E_j'(β)`
on `[β₀, β₁]`, the thermal excess `log(1 + ∑_j exp(-t E_j(β)))` is monotone nonincreasing along
the exact characteristic curve `t(β) = t₀ * exp(Γ(β) - Γ(β₀))`:
```
  log(1 + ∑_j exp(-t(β₁) E_j(β₁))) ≤ log(1 + ∑_j exp(-t₀ E_j(β₀))).
``` -/
theorem spectral_thermal_characteristic_of_softening_bound {ι : Type*} [Fintype ι]
    {E E' : ι → ℝ → ℝ} {Γ γ : ℝ → ℝ} {t₀ β₀ β₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (hβ : β₀ ≤ β₁)
    (hdE : ∀ j s, s ∈ Icc β₀ β₁ → HasDerivAt (E j) (E' j s) s)
    (hdΓ : ∀ s ∈ Icc β₀ β₁, HasDerivAt Γ (γ s) s)
    (hsoft : ∀ j s, s ∈ Icc β₀ β₁ → -(γ s * E j s) ≤ E' j s) :
    Real.log (1 + ∑ j : ι, Real.exp (-(t₀ * Real.exp (Γ β₁ - Γ β₀) * E j β₁))) ≤
    Real.log (1 + ∑ j : ι, Real.exp (-(t₀ * E j β₀))) := by
  have hsum_le :
      ∑ j : ι, Real.exp (-(t₀ * Real.exp (Γ β₁ - Γ β₀) * E j β₁)) ≤
      ∑ j : ι, Real.exp (-(t₀ * E j β₀)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    apply Real.exp_le_exp.mpr
    have hlow := YMMassGap.Compensation.lower_flow hβ
      (fun s hs => hdE j s hs) hdΓ (fun s hs => hsoft j s hs)
    -- `E j β₀ * exp(-(Γ β₁ - Γ β₀)) ≤ E j β₁` => `E j β₀ ≤ exp(Γ β₁ - Γ β₀) * E j β₁`
    have hmul := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (Γ β₁ - Γ β₀)).le
    have hcancel : Real.exp (Γ β₁ - Γ β₀) * (E j β₀ * Real.exp (-(Γ β₁ - Γ β₀))) = E j β₀ := by
      rw [mul_comm (E j β₀), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    have ht := mul_le_mul_of_nonneg_left hmul ht₀
    linarith
  have hpos1 : 0 < 1 + ∑ j : ι, Real.exp (-(t₀ * Real.exp (Γ β₁ - Γ β₀) * E j β₁)) := by
    have hnn : 0 ≤ ∑ j : ι, Real.exp (-(t₀ * Real.exp (Γ β₁ - Γ β₀) * E j β₁)) :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    linarith
  exact Real.log_le_log hpos1 (by linarith)

/-- **Theorem 3 (Sharp Dichotomy: Finite-`β_c` Critical Blowup vs. 4D `SU(N)` Asymptotic Scaling)**:
1. For any power-law critical point `μ_crit(β) = A * (β_c - β)^ν` (`A > 0, ν > 0`, modeling 4D
   compact `U(1)` at `β_c ≈ 1.01` and the 1+1D Ising chain at `λ_c = 1`), the exact logarithmic
   softening rate `-μ_crit'(β) / μ_crit(β) = ν / (β_c - β)` blows up to `+∞` as `β ↑ β_c`.
2. For 4D `SU(N)` (`N ≥ 2`) asymptotic-freedom scaling `μ_AF(β) = A * exp(-suNAsympRate N * β)`,
   the exact logarithmic softening rate `-μ_AF'(β) / μ_AF(β)` equals the positive constant
   `suNAsympRate N = 12 π² / (11 N²)` at EVERY `β ∈ ℝ`. -/
theorem thermal_ratio_critical_blowup_vs_af {N : ℕ} {A β_c ν : ℝ}
    (hA : 0 < A) (hν : 0 < ν) :
    (∀ β < β_c,
      HasDerivAt (fun x => A * (β_c - x) ^ ν) (-A * ν * (β_c - β) ^ (ν - 1)) β ∧
      (-(-A * ν * (β_c - β) ^ (ν - 1))) / (A * (β_c - β) ^ ν) = ν / (β_c - β)) ∧
    Tendsto (fun β : ℝ => ν / (β_c - β)) (𝓝[<] β_c) atTop ∧
    (∀ β : ℝ,
      HasDerivAt (fun x => A * Real.exp (-suNAsympRate N * x))
        (-(suNAsympRate N * (A * Real.exp (-suNAsympRate N * β)))) β ∧
      (-(-(suNAsympRate N * (A * Real.exp (-suNAsympRate N * β))))) /
        (A * Real.exp (-suNAsympRate N * β)) = suNAsympRate N) := by
  refine ⟨fun β hβ => ?_, ?_, fun β => ?_⟩
  · have hpos : 0 < β_c - β := sub_pos.mpr hβ
    have hsub : HasDerivAt (fun x : ℝ => β_c - x) (-1) β := by
      have h : HasDerivAt (fun x : ℝ => β_c - x) (0 - 1) β :=
        (hasDerivAt_const β β_c).sub (hasDerivAt_id' β)
      simpa using h
    have hpow : HasDerivAt (fun x : ℝ => (β_c - x) ^ ν) (-1 * ν * (β_c - β) ^ (ν - 1)) β :=
      hsub.rpow_const (Or.inl hpos.ne')
    have hmul : HasDerivAt (fun x : ℝ => A * (β_c - x) ^ ν) (-A * ν * (β_c - β) ^ (ν - 1)) β := by
      refine (hpow.const_mul A).congr_deriv ?_
      ring
    refine ⟨hmul, ?_⟩
    have hrpow : (β_c - β) ^ ν = (β_c - β) ^ (ν - 1) * (β_c - β) := by
      rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    have hp1 : (β_c - β) ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    rw [hrpow]
    field_simp [hA.ne', hpos.ne', hp1]
  · have hsub_zero : Tendsto (fun β : ℝ => β_c - β) (𝓝[<] β_c) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun β : ℝ => β_c - β) := continuous_const.sub continuous_id
        simpa using (hc.tendsto β_c).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with β hβ
        exact sub_pos.mpr hβ
    have hinv : Tendsto (fun β : ℝ => (β_c - β)⁻¹) (𝓝[<] β_c) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub_zero
    have hmul := hinv.const_mul_atTop hν
    simpa [div_eq_mul_inv] using hmul
  · have hlin : HasDerivAt (fun x : ℝ => -suNAsympRate N * x) (-suNAsympRate N) β := by
      simpa using (hasDerivAt_id' β).const_mul (-suNAsympRate N)
    have hexp : HasDerivAt (fun x : ℝ => A * Real.exp (-suNAsympRate N * x))
        (-(suNAsympRate N * (A * Real.exp (-suNAsympRate N * β)))) β := by
      refine (hlin.exp.const_mul A).congr_deriv ?_
      ring
    refine ⟨hexp, ?_⟩
    have hden : A * Real.exp (-suNAsympRate N * β) ≠ 0 := by positivity
    rw [neg_neg, mul_div_cancel_right₀ _ hden]

/-! ### 2. General Single-Passage Attenuation-Scale Law (Arbitrary Gauge Group) -/

/-- **Theorem 4 (General Single-Passage Attenuation-Scale Law)**:
Lifts `ThermalBridge.Wilson.single_passage` from `SU(2)` to ANY differentiable pressure curve
`P : ℝ → ℝ` with `P 0 = 0` and derivative `P'`. On the corridor `exp(-n) < P x < 3/2000`, if
```
  P' x ≤ v x * cost C (P x) = v x * P x * (-log (P x) + C * √(-log (P x))),
```
then `P b ≥ 3/2000` forces `log n + potential C (3/2000) ≤ Φ b - Φ 0` (`Φ' = v`).
Contrapositively, whenever `Φ b - Φ 0 < log n + potential C (3/2000)`, the box passes `P b < 3/2000`! -/
theorem general_single_passage_scale {P P' Φ v : ℝ → ℝ} {C b : ℝ} {n : ℕ}
    (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hP0 : P 0 = 0)
    (hdP : ∀ x, HasDerivAt P (P' x) x)
    (hdΦ : ∀ x, HasDerivAt Φ (v x) x)
    (hmΦ : MonotoneOn Φ (Icc 0 b))
    (hv : ∀ x ∈ Ioo (0 : ℝ) b, P x ∈ Ioo (Real.exp (-(n : ℝ))) high → P' x ≤ v x * Wilson.cost C (P x))
    (lo : Real.exp (-(n : ℝ)) < high)
    (bad : high ≤ P b) :
    Real.log (n : ℝ) + potential C high ≤ Φ b - Φ 0 := by
  have hPcont : Continuous P := continuous_iff_continuousAt.mpr fun x => (hdP x).continuousAt
  obtain ⟨l, r, hl0, hlr, hrb, hPl, hPr, hband⟩ :=
    passage lo hPcont hb (by rw [hP0]; exact Real.exp_pos _) bad
  -- Compute derivative of `x ↦ potential C (P x)` on `[l, r]`.
  have hpot_deriv : ∀ x ∈ Icc l r,
      HasDerivAt (fun z => potential C (P z)) (P' x / Wilson.cost C (P x)) x := by
    intro x hx
    have hPx_band : P x ∈ Icc (Real.exp (-(n : ℝ))) high := by
      rcases hx.1.eq_or_lt with rfl | hlt
      · rw [hPl]; exact ⟨le_rfl, lo.le⟩
      · rcases hx.2.eq_or_lt with rfl | hrt
        · rw [hPr]; exact ⟨lo.le, le_rfl⟩
        · have hb' := hband x ⟨hlt, hrt⟩
          exact ⟨hb'.1.le, hb'.2.le⟩
    have hp : 0 < P x := (Real.exp_pos _).trans_le hPx_band.1
    have hz : 0 < attenuation (P x) := attenuation_pos hp hPx_band.2
    have hg : HasDerivAt (fun z => attenuation (P z)) (-(P' x / P x)) x :=
      ((hdP x).log hp.ne').neg
    have hd := (((hg.sqrt hz.ne').add_const C).log
      (show √(attenuation (P x)) + C ≠ 0 by positivity)).const_mul (-2)
    refine hd.congr_deriv ?_
    simp only [Wilson.cost]
    have he := Real.sq_sqrt hz.le
    have eq : attenuation (P x) + C * √(attenuation (P x)) =
        √(attenuation (P x)) * (√(attenuation (P x)) + C) := by
      rw [mul_add, ← sq, he, mul_comm C]
    rw [eq]
    have hs : 0 < √(attenuation (P x)) := Real.sqrt_pos.mpr hz
    have hden : √(attenuation (P x)) + C ≠ 0 := by positivity
    field_simp [hp.ne', hs.ne', hden]
  -- Compare `g(x) = Φ(x) - potential C (P x)` on `[l, r]`: `g' ≥ 0` on `(l, r)`.
  have hmono : MonotoneOn (fun z => Φ z - potential C (P z)) (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
    · exact fun x hx => ((hdΦ x).sub (hpot_deriv x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => ((hdΦ x).sub (hpot_deriv x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hsub : HasDerivAt (fun z => Φ z - potential C (P z))
          (v x - P' x / Wilson.cost C (P x)) x :=
        (hdΦ x).sub (hpot_deriv x ⟨hx.1.le, hx.2.le⟩)
      rw [hsub.deriv]
      have hx_ab : x ∈ Ioo (0 : ℝ) b := ⟨hl0.trans hx.1, hx.2.trans_le hrb⟩
      have hPx_oo : P x ∈ Ioo (Real.exp (-(n : ℝ))) high := hband x hx
      have hp : 0 < P x := (Real.exp_pos _).trans hPx_oo.1
      have hz : 0 < attenuation (P x) := attenuation_pos hp hPx_oo.2.le
      have hcost_pos : 0 < Wilson.cost C (P x) := by unfold Wilson.cost; positivity
      have hle : P' x / Wilson.cost C (P x) ≤ v x := (div_le_iff₀ hcost_pos).mpr (hv x hx_ab hPx_oo)
      linarith
  have hstep1 := hmono (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le) hlr.le
  dsimp only at hstep1
  rw [hPl, hPr] at hstep1
  have hΦ_le : Φ r - Φ l ≤ Φ b - Φ 0 := by
    have h1 : Φ 0 ≤ Φ l := hmΦ (left_mem_Icc.mpr hb) ⟨hl0.le, hlr.le.trans hrb⟩ hl0.le
    have h2 : Φ r ≤ Φ b := hmΦ ⟨hl0.le.trans hlr.le, hrb⟩ (right_mem_Icc.mpr hb) hrb
    linarith
  have hstep : potential C high - potential C (Real.exp (-(n : ℝ))) ≤ Φ b - Φ 0 := by linarith
  have hn : 0 < (n : ℝ) := by
    have hu := Real.exp_lt_one_iff.mp (lo.trans (show high < 1 by unfold high; norm_num))
    linarith
  have hl := Real.log_le_log (Real.sqrt_pos.mpr hn)
    (le_add_of_nonneg_right hc : √(n : ℝ) ≤ √(n : ℝ) + C)
  rw [Real.log_sqrt hn.le] at hl
  have he : potential C (Real.exp (-(n : ℝ))) = -2 * Real.log (√(n : ℝ) + C) := by
    rw [potential, attenuation, Real.log_exp, neg_neg]
  linarith

/-! ### 3. Literal 4D `SU(4)` Torus Action, Plaquette Derivative, Ladder & Single-Passage Theorems -/

/-- Literal fundamental 4D `SU(4)` Wilson action `E(g) = b * (1 - (1/4) Re Tr(g))` as a
`YMMassGap.Torus.Action SU4` instance. -/
def su4Action (b : ℝ) : YMMassGap.Torus.Action SU4 where
  E := fun g => b * (1 - SU4.normTrace g)
  cont := continuous_const.mul (continuous_const.sub SU4.continuous_normTrace)
  cyc := fun a c => by rw [SU4.normTrace_mul_comm]
  inv := fun a => by rw [SU4.normTrace_inv]
  one := by
    have h1 : SU4.normTrace 1 = 1 := by
      change su4NormTraceMat (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1
      unfold su4NormTraceMat
      rw [trace_one_fin4]; norm_num
    rw [h1]; ring

lemma su4Action_at (b : ℝ) : (su4Action 1).at b = su4Action b := by
  unfold YMMassGap.Torus.Action.at YMMassGap.Torus.Action.along YMMassGap.Torus.Action.none su4Action
  congr 1 <;> funext g <;> ring

lemma su4_hol_plaquette {L T : ℕ} [NeZero L] [NeZero T] (U : Config4SU4 L T) (p : Site4 L T)
    (i j : Fin 4) :
    hol (shift L L L T) U p i j = plaquetteHol4SU4 U p i j := by
  unfold hol plaquetteHol4SU4
  rw [step_shift, step_shift]

/-- Exact match between the `Torus.energy` of `su4Action b` and our bare 4D `SU(4)` Wilson action
`wilsonAction4SU4 b U`: `energy (su4Action b) = 6 * b * |Site4| - wilsonAction4SU4 b U`. -/
theorem su4_energy_wilson {L T : ℕ} [NeZero L] [NeZero T] (b : ℝ) (U : Config4SU4 L T) :
    Torus.energy (su4Action b) (shift L L L T) U =
      6 * b * Fintype.card (Site4 L T) - wilsonAction4SU4 b U := by
  have site (p : Site4 L T) :
      (∑ i : Fin 4, ∑ j : Fin 4, (su4Action b).E (hol (shift L L L T) U p i j)) =
        2 * (6 * b - b * ∑ q ∈ plaqPairs4, SU4.normTrace (plaquetteHol4SU4 U p q.1 q.2)) := by
    have sym (i j : Fin 4) : SU4.normTrace (plaquetteHol4SU4 U p j i) =
        SU4.normTrace (plaquetteHol4SU4 U p i j) := by
      rw [← su4_hol_plaquette, ← su4_hol_plaquette, ← hol_inv, SU4.normTrace_inv]
    have diag (i : Fin 4) : SU4.normTrace (plaquetteHol4SU4 U p i i) = 1 := by
      rw [← su4_hol_plaquette, hol_one]
      change su4NormTraceMat (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1
      unfold su4NormTraceMat; rw [trace_one_fin4]; norm_num
    have pairs : plaqPairs4 = {((0 : Fin 4), (1 : Fin 4)), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
      decide
    change (∑ i : Fin 4, ∑ j : Fin 4, b * (1 - SU4.normTrace (hol (shift L L L T) U p i j))) = _
    simp only [su4_hol_plaquette, pairs]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Fin.sum_univ_four, diag]
    rw [sym 0 1, sym 0 2, sym 0 3, sym 1 2, sym 1 3, sym 2 3]
    ring
  have hl : (∑ p : Site4 L T, ∑ i : Fin 4, (su4Action b).link (U (p, i))) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
  unfold Torus.energy wilsonAction4SU4
  rw [hl, add_zero]
  simp only [site]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.mul_sum]
  ring

/-- Exact log-partition identity connecting `YMMassGap.Torus.torus (su4Action b) haarSU4` with
`wilsonPartition4SU4 m m b`. -/
theorem su4_torus_wilson {m : ℕ} [NeZero m] (b : ℝ) :
    Real.log (torus (su4Action b) haarSU4 m m m m) =
      Real.log (wilsonPartition4SU4 m m b) - 6 * b * (m : ℝ) ^ 4 := by
  have hcard : (Fintype.card (Site4 m m) : ℝ) = (m : ℝ) ^ 4 := by
    simp only [Site4, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  have he : torus (su4Action b) haarSU4 m m m m =
      Real.exp (-(6 * b * (m : ℝ) ^ 4)) * wilsonPartition4SU4 m m b := by
    unfold torus part wilsonPartition4SU4
    change ∫ U : Config4SU4 m m, Real.exp (-Torus.energy (su4Action b) (shift m m m m) U) ∂configHaar4SU4 m m =
      Real.exp (-(6 * b * (m : ℝ) ^ 4)) *
        ∫ U : Config4SU4 m m, Real.exp (wilsonAction4SU4 b U) ∂configHaar4SU4 m m
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [su4_energy_wilson, hcard, ← Real.exp_add]
    congr 1; ring
  rw [he, Real.log_mul (Real.exp_pos _).ne' (wilsonPartition4SU4_pos m m b).ne', Real.log_exp]
  ring

/-- Log partition function of the isotropic 4D `SU(4)` Wilson torus of side `n`. -/
def su4Free (n : ℕ) (b : ℝ) : ℝ :=
  if _ : NeZero n then Real.log (wilsonPartition4SU4 n n b) else 0

/-- Mean normalized plaquette trace `(1/4) Re Tr(U_p)` on the 4D `SU(4)` torus of side `n`. -/
def su4MeanPlaq (n : ℕ) (b : ℝ) : ℝ :=
  if _ : NeZero n then
    wilsonExpect4SU4 n n b (wilsonAction4SU4 1) / (6 * (n : ℝ) ^ 4)
  else 0

/-- Two-box pressure `81 log Z_{SU(4)}(n^4; b) - log Z_{SU(4)}((3n)^4; b)` on literal 4D `SU(4)`. -/
def su4Pressure (n : ℕ) (b : ℝ) : ℝ :=
  81 * su4Free n b - su4Free (3 * n) b

/-- Signed two-box plaquette response `486 n⁴ (⟨w_p⟩_n - ⟨w_p⟩_{3n})` on literal 4D `SU(4)`. -/
def su4Response (n : ℕ) (b : ℝ) : ℝ :=
  486 * (n : ℝ) ^ 4 * (su4MeanPlaq n b - su4MeanPlaq (3 * n) b)

lemma su4Pressure_zero (n : ℕ) : su4Pressure n 0 = 0 := by
  have hfree0 : ∀ m : ℕ, su4Free m 0 = 0 := by
    intro m
    unfold su4Free
    split_ifs with hm
    · have hpart : wilsonPartition4SU4 m m 0 = 1 := by
        unfold wilsonPartition4SU4 wilsonWeight4SU4 wilsonAction4SU4
        simp
      rw [hpart, Real.log_one]
    · rfl
  unfold su4Pressure
  rw [hfree0 n, hfree0 (3 * n)]
  ring

/-- Exact match between the generic `Torus.reading` on `su4Action 1` and `su4Pressure (2 * rung k)`. -/
theorem su4_reading_eq_pressure (k : ℕ) (b : ℝ) :
    Torus.reading (su4Action 1) haarSU4 k b = su4Pressure (2 * rung k) b := by
  have hn1 : NeZero (2 * rung k) := ⟨by have := rung_ge k; omega⟩
  have hn3 : NeZero (3 * (2 * rung k)) := ⟨by have := rung_ge k; omega⟩
  have h23 : 2 * (3 * rung k) = 3 * (2 * rung k) := by ring
  unfold Torus.reading ThermalBridge.pressure ThermalBridge.cube table su4Pressure su4Free
  rw [su4Action_at, dite_eq_left hn1, dite_eq_left hn3, h23]
  rw [su4_torus_wilson (m := 2 * rung k), su4_torus_wilson (m := 3 * (2 * rung k))]
  push_cast
  ring

/-- Exact parametric derivative of `b ↦ log Z_{SU(4)}(n^4; b)` via dominated convergence on the
compact probability Haar space `Config4SU4 n n`. -/
theorem su4_log_partition_deriv (n : ℕ) [NeZero n] (b : ℝ) :
    HasDerivAt (fun x => Real.log (wilsonPartition4SU4 n n x))
      (wilsonExpect4SU4 n n b (wilsonAction4SU4 1)) b := by
  let S : Config4SU4 n n → ℝ := wilsonAction4SU4 1
  let F : ℝ → Config4SU4 n n → ℝ := fun z U => Real.exp (z * S U)
  let G : ℝ → Config4SU4 n n → ℝ := fun z U => S U * F z U
  have hact_eq : ∀ (x : ℝ) (U : Config4SU4 n n), wilsonAction4SU4 x U = x * S U := by
    intro x U
    dsimp only [S]
    unfold wilsonAction4SU4
    ring
  have hc : Continuous S := continuous_wilsonAction4SU4 1
  have hf : ∀ x : ℝ, Continuous (F x) := fun x => (continuous_const.mul hc).rexp
  let M : ℝ := |b| + 1
  let B : Config4SU4 n n → ℝ := fun U => |S U| * Real.exp (M * |S U|)
  have hci : ∀ {g : Config4SU4 n n → ℝ}, Continuous g → Integrable g (configHaar4SU4 n n) :=
    fun hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : ∀ᵐ U ∂configHaar4SU4 n n, ∀ x ∈ {x : ℝ | |x| < M}, ‖G x U‖ ≤ B U := by
    filter_upwards with U
    intro x hx
    dsimp only [G, F, B]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt hx) (abs_nonneg _)))) (abs_nonneg _)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := configHaar4SU4 n n) (F := F) (F' := G)
    (show {x : ℝ | |x| < M} ∈ 𝓝 b from
      (isOpen_lt continuous_abs continuous_const).mem_nhds (show |b| < |b| + 1 by linarith))
    (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
    (hci (hf b)) (hc.mul (hf b)).aestronglyMeasurable (bound := B) he
    (hci (hc.abs.mul ((continuous_const.mul hc.abs).rexp)))
    (Eventually.of_forall fun U x _ => by
      simpa only [G, F, one_mul, mul_comm] using ((hasDerivAt_id' x).mul_const (S U)).exp)
  have hpart_eq : ∀ x, wilsonPartition4SU4 n n x = ∫ U, F x U ∂configHaar4SU4 n n := by
    intro x
    unfold wilsonPartition4SU4 wilsonWeight4SU4
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [F]; rw [hact_eq]
  simp_rw [hpart_eq]
  have hh := hi.2.log (show (∫ U, F b U ∂configHaar4SU4 n n) ≠ 0 by
    rw [← hpart_eq b]; exact (wilsonPartition4SU4_pos n n b).ne')
  refine hh.congr_deriv ?_
  unfold wilsonExpect4SU4 wilsonPartition4SU4 wilsonWeight4SU4
  rw [div_eq_inv_mul]
  congr 1
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [F]; rw [hact_eq]
  · refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [G, F, S]
    simp only [one_mul, hact_eq]

/-- **Theorem 5 (Exact Plaquette-Difference Derivative of the 4D `SU(4)` Two-Box Pressure)**:
For EVERY side length `n : ℕ` and EVERY coupling `b : ℝ`:
```
  d/db [ 81 log Z_{SU(4)}(n⁴; b) - log Z_{SU(4)}((3n)⁴; b) ]
    = 486 n⁴ (⟨w_p⟩_{n, b} - ⟨w_p⟩_{3n, b}).
``` -/
theorem su4_pressure_deriv (n : ℕ) (b : ℝ) :
    HasDerivAt (su4Pressure n) (su4Response n b) b := by
  have hfree : ∀ m : ℕ, HasDerivAt (su4Free m) (6 * (m : ℝ) ^ 4 * su4MeanPlaq m b) b := by
    intro m
    unfold su4Free
    by_cases hm : NeZero m
    · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.out)
      simp only [su4MeanPlaq, dite_eq_left hm,
        mul_div_cancel₀ _ (show (6 : ℝ) * (m : ℝ) ^ 4 ≠ 0 by positivity)]
      exact su4_log_partition_deriv m b
    · simp only [su4MeanPlaq, dite_eq_right hm, mul_zero]
      exact hasDerivAt_const _ _
  have hd := ((hfree n).const_mul 81).sub (hfree (3 * n))
  refine hd.congr_deriv ?_
  unfold su4Response
  push_cast
  ring

/-- **Theorem 6 (Literal 4D `SU(4)` No-Soft-Coupling Ladder Theorem)**:
Suppose on the literal 4D `SU(4)` Wilson lattices of side `L = 2 * 3^(k+1)` and `3L`,
```
  486 L⁴ (⟨w_p⟩_{L, z} - ⟨w_p⟩_{3L, z}) ≤ C * (k + 1)
```
at every coupling `z ∈ [0, B]` where the two-box pressure satisfies `su4Pressure L z ≤ 3/2000`
(for ANY arbitrary constant `C > 0`!). Then the literal 4D `SU(4)` Wilson theory has a
**uniform-in-volume transfer mass gap** at EVERY coupling `b ∈ [0, B]`! -/
theorem su4_no_soft_of_plaquette_response {B C : ℝ} (hC : 0 < C)
    (hmarginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, su4Pressure (2 * rung k) z ≤ 3 / 2000 →
      su4Response (2 * rung k) z ≤ C * (k + 1))
    {b : ℝ} (hb : b ∈ Icc 0 B) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ n : ℕ, 3 * t ≤ n →
      ∃ w L, Level (links haarSU4 (Cube (2 * n) (2 * n) (2 * n) × Fin 3))
        (slab ((su4Action 1).at b) haarSU4 (shift₃ (2 * n) (2 * n) (2 * n)) (2 * t)) w L ∧
        ∀ u, Continuous u → Gromov.Quantum.ThermalScale.dot (links haarSU4 _) w u = 0 →
          Growth (signal (links haarSU4 _)
            (slab ((su4Action 1).at b) haarSU4 (shift₃ (2 * n) (2 * n) (2 * n)) (2 * t)) L u) gain := by
  refine Rigid.gap (no_soft_log (ν := haarSU4) (su4Action 1) hC ?_ hb)
  intro k x y hx hxy hy low
  rw [su4_reading_eq_pressure, su4_reading_eq_pressure]
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x y)
    (fun z _ => (su4_pressure_deriv _ z).continuousAt.continuousWithinAt)
    (fun z _ => (su4_pressure_deriv _ z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
    x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
  rw [interior_Icc] at hz
  rw [(su4_pressure_deriv _ z).deriv]
  have hl := low z (Ioo_subset_Icc_self hz)
  rw [su4_reading_eq_pressure] at hl
  exact hmarginal k z ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩ hl

/-- **Theorem 7 (Literal 4D `SU(4)` Constant-Response Exponential-in-`b` Uniform Gap)**:
If the literal 4D `SU(4)` two-box plaquette response obeys a uniform constant bound
`486 L⁴ (⟨w_p⟩_{L, z} - ⟨w_p⟩_{3L, z}) ≤ C` wherever `su4Pressure L z ≤ 3/2000`, then the
box of side `2 * rung m = 6 * 3^m` passes the `1/1000` thermal rigidity test at coupling `b`
as soon as `1000 * b * C < m` — yielding an explicit exponential-in-`b` uniform 4D `SU(4)` gap! -/
theorem su4_length_bound_exponential_gap {B C : ℝ} (hC : 0 < C)
    (hconst : ∀ k : ℕ, ∀ z ∈ Icc 0 B, su4Pressure (2 * rung k) z ≤ 3 / 2000 →
      su4Response (2 * rung k) z ≤ C)
    {b : ℝ} (hb : b ∈ Icc 0 B) {m : ℕ} (hm : 1000 * b * C < m) :
    Test (table ((su4Action 1).at b) haarSU4) (rung m) := by
  refine length_bound (ν := haarSU4) (su4Action 1) hC ?_ hb hm
  intro k x y hx hxy hy low
  rw [su4_reading_eq_pressure, su4_reading_eq_pressure]
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x y)
    (fun z _ => (su4_pressure_deriv _ z).continuousAt.continuousWithinAt)
    (fun z _ => (su4_pressure_deriv _ z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
    x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
  rw [interior_Icc] at hz
  rw [(su4_pressure_deriv _ z).deriv]
  have hl := low z (Ioo_subset_Icc_self hz)
  rw [su4_reading_eq_pressure] at hl
  exact hconst k z ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩ hl

/-- **Theorem 8 (Literal 4D `SU(4)` Single-Passage Exact 1-Loop Asymptotic-Freedom Certification)**:
On the literal 4D `SU(4)` Wilson torus of side `L = 2 * rung k`, if the two-box plaquette response
obeys the single-passage attenuation bound with the **exact 1-loop 4D `SU(4)` asymptotic-freedom
rate** `c₄ = suNAsympRate 4 = 12 π² / 176`:
```
  su4Response L x ≤ c₄ * cost C (su4Pressure L x)
    = (12 π² / 176) * P * (-log P + C √(-log P))
```
on the corridor `exp(-L) < P < 3/2000`, then the literal 4D `SU(4)` box of side `L = 2 * rung k`
passes the `1/1000` thermal rigidity test (`Test`) at coupling `b ≥ 0` as soon as
`exp(c₄ * b - potential C (3/2000)) < L` — certifying a uniform-in-volume 4D `SU(4)` transfer gap
at the **EXACT** 1-loop asymptotic-freedom scale `a(b) ∝ exp(-(12 π² / 176) b)` with ZERO exponent loss! -/
theorem su4_single_passage_asymptotic_freedom {C b : ℝ} {k : ℕ}
    (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hlo : Real.exp (-((2 * rung k : ℕ) : ℝ)) < high)
    (hsize : Real.exp (suNAsympRate 4 * b - potential C high) < ((2 * rung k : ℕ) : ℝ))
    (hctrl : ∀ x ∈ Ioo (0 : ℝ) b,
      su4Pressure (2 * rung k) x ∈ Ioo (Real.exp (-((2 * rung k : ℕ) : ℝ))) high →
      su4Response (2 * rung k) x ≤ suNAsympRate 4 * Wilson.cost C (su4Pressure (2 * rung k) x)) :
    Test (table ((su4Action 1).at b) haarSU4) (rung k) := by
  refine reading_test (ν := haarSU4) (su4Action 1) ?_
  rw [su4_reading_eq_pressure]
  by_contra! hbad
  have hpass := general_single_passage_scale
    (P := su4Pressure (2 * rung k)) (P' := su4Response (2 * rung k))
    (Φ := fun x => suNAsympRate 4 * x) (v := fun _ => suNAsympRate 4)
    (C := C) (b := b) (n := 2 * rung k) hc hb (su4Pressure_zero _)
    (su4_pressure_deriv _)
    (fun x => by simpa using (hasDerivAt_id' x).const_mul (suNAsympRate 4))
    (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy (suNAsympRate_pos (by omega)).le)
    hctrl hlo hbad.le
  rw [mul_zero, sub_zero] at hpass
  have hlog_lt : suNAsympRate 4 * b - potential C high < Real.log ((2 * rung k : ℕ) : ℝ) := by
    have hLpos : (0 : ℝ) < ((2 * rung k : ℕ) : ℝ) := by
      have := rung_ge k; positivity
    exact (Real.lt_log_iff_exp_lt hLpos).mpr hsize
  linarith

end YMMassGap.QuantumRigidity.ThermalCharacteristics
