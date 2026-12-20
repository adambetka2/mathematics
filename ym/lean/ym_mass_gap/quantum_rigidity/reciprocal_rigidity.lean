module

public import gromov.quantum.rigidity_feedback.trace_feedback_ode
public import ym_mass_gap.quantum_rigidity.general_vacuum
public import ym_mass_gap.final
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exact Reciprocal Rigidity–Flexibility Law & 4D Reciprocal Mass-Shell / Trace-Anomaly Rigidity

Formalizes the reciprocal conservation law unifying quantum flexibility (`M(t)`) and
infinitesimal angular rigidity (`c_inf(t) = M(t) / (2 √Var(t))`), and upgrades the
4D conservation-law stress/trace feedback ODEs (`TotalStressData`, `TraceFeedbackData`)
from linear-escape and additive-Fisher bounds to strictly stronger reciprocal bounds
that survive arbitrary multi-mass crossovers:

1. **Exact Reciprocal Conservation Law on any `S : Spectrum` with `S.Excited`**:
   - Automatic `C²` regularity via iterated `weightedLaw`: `S.D' = -S.N`,
     `S.N' = -second S`, `second S` continuous, `0 < S.M t`, `0 ≤ spectralVar S t`,
     `HasDerivAt S.M (-spectralVar S t) t`, and `HasDerivAt (fun t => 1 / S.M t) (relFlex S t) t`.
   - `relFlex S t = spectralVar S t / (S.M t)² = 1 / (4 * (infAngularRigidity S t)²)`
     whenever `0 < spectralVar S t`.
   - `reciprocal_conservation_law`:
     `1 / S.M u - 1 / S.M T = ∫ t in T..u, relFlex S t`.
   - **Exact Reciprocal Integrability Dichotomy (`reciprocal_gap_iff`)**:
     `0 < S.edge ↔ ∃ I, ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I`, with exact identity
     `∫ t in T..u, relFlex S t → 1 / S.edge - 1 / S.M T` as `u → ∞` when `0 < S.edge`,
     and quantitative gap lower bound `(1 / S.M T + I)⁻¹ ≤ S.edge`.
   - Bridges directly to `GeneralExperiment.Survives` and `Final.AtMass`.
2. **Positivity-Trapping Reciprocal ODE Theorem (`reciprocal_ode_trapping`)**:
   - For any `f' = (f - R) / t` with `0 < f T` and `∫_T^u R / f² ≤ I` on positive intervals,
     automatically traps `0 < f t` for all `t ≥ T` and gives `t / (T / f T + I) ≤ f t`.
   - **4D Reciprocal Mass-Shell Fisher Rigidity (`total_stress_reciprocal_rigidity`)** on
     `TotalStressData`: `(t / x)' = (V - 6) / x²`, yielding
     `(x T / T) / (1 + (x T / T) * I) ≤ Γ` for any majorant `F ≥ V - 6` (e.g., `[V - 6]_+`
     or `Var_{q_t}(x_μ)`), always strictly positive whenever `I < ∞`.
   - **4D Reciprocal Trace-Anomaly Rigidity (`trace_feedback_reciprocal_rigidity`)** on
     `TraceFeedbackData`: `(t / A)' = L / A²`, yielding
     `((5/3) * (A T / T)) / (1 + (A T / T) * I_A) ≤ Γ`, with direct bridges into
     `GeneralExperiment.Survives` and `Final.AtMass`.
3. **Explicit Analytic Witnesses & Sharp Counterexamples**:
   - **Two-Mass Crossover Dominance (`two_mass_crossover_witness`)**: arbitrary peak
     variance `(μ₂ - μ₁)² / 4` at `T_* = log w / (μ₂ - μ₁)` defeats fixed linear escape,
     while the reciprocal integral converges exactly to `1 / μ₁ - 1 / M(T)`.
   - **4D Maxwell Counterexample (`maxwell_reciprocal_diverges`)**: `M(t) = 8 / t` has
     constant positive angular rigidity `c_inf = √2 > 0`, yet `relFlex = 1/8 ∉ L¹`,
     resolving the `vacuum-jet.md` puzzle.
   - **Gapless Unbounded-Trace Counterexample (`gapless_sqrt_reciprocal_diverges`)**:
     `M(t) = √(a / t)` has `relFlex(t) = 1 / (2 √(a t)) → 0` and `c_inf(t) → ∞`, yet
     `∫_T^u relFlex = (√u - √T) / √a → ∞`, proving pointwise `c_inf → ∞` is insufficient
     and `L¹` integrability of `relFlex` is sharp.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Real Filter Topology MeasureTheory
open YMMassGap.Bending YMMassGap.Response YMMassGap.Crossing YMMassGap.Vacuum
open YMMassGap.QuantumRigidity
open Gromov.Quantum.RigidityFeedback.TraceFeedbackODE

namespace YMMassGap.QuantumRigidity.ReciprocalRigidity

/-! ## 1. Second-Order Spectral Geometry & Exact Reciprocal Conservation Law -/

/-- Spectral energy variance `Var_t(H) = second S t / S.D t - (S.M t)²` along the
Euclidean cooling ray `y_t = e^{-t H / 2} x / √D(t)`. -/
def spectralVar (S : Spectrum) (t : ℝ) : ℝ :=
  second S t / S.D t - (S.M t) ^ 2

/-- Dimensionless relative flexibility `Φ(t) = Var_t(H) / M(t)²`. -/
def relFlex (S : Spectrum) (t : ℝ) : ℝ :=
  spectralVar S t / (S.M t) ^ 2

/-- Infinitesimal angular rigidity `c_inf(y_t) = M(t) / (2 √Var_t(H))` from `vacuum-jet.md`. -/
def infAngularRigidity (S : Spectrum) (t : ℝ) : ℝ :=
  S.M t / (2 * Real.sqrt (spectralVar S t))

section SpectrumReciprocal

variable {S : Spectrum}

private lemma weightedLaw_excited (h : S.Excited) : (weightedLaw S h).Excited :=
  (withDensity_absolutelyContinuous _ _).ae_le h

private lemma weightedLaw_D_eq (h : S.Excited) (t : ℝ) :
    (weightedLaw S h).D t = S.N t := by
  unfold Spectrum.D Spectrum.N
  exact weighted_integral h (fun E => exp (-t * E))

private lemma weightedLaw_N_eq (h : S.Excited) (t : ℝ) :
    (weightedLaw S h).N t = second S t := by
  unfold Spectrum.N second
  exact weighted_integral h (fun E => E * exp (-t * E))

/-- For any excited spectrum, `S.N t > 0` for all `t > S.cut`. -/
theorem N_pos_of_excited (h : S.Excited) {t : ℝ} (ht : S.cut < t) : 0 < S.N t := by
  rw [← weightedLaw_D_eq h]
  exact (weightedLaw S h).pos ht

/-- For any excited spectrum, the mean energy `S.M t > 0` for all `t > S.cut`. -/
theorem M_pos_of_excited (h : S.Excited) {t : ℝ} (ht : S.cut < t) : 0 < S.M t :=
  div_pos (N_pos_of_excited h ht) (S.pos ht)

/-- Exact first derivative of the first spectral moment: `(S.N)'(t) = -second S t`. -/
theorem N_hasDerivAt (h : S.Excited) {t : ℝ} (ht : S.cut < t) :
    HasDerivAt S.N (-second S t) t := by
  have hd := (weightedLaw S h).deriv ht
  have hD : (weightedLaw S h).D = S.N := funext (weightedLaw_D_eq h)
  rw [hD, weightedLaw_N_eq h] at hd
  exact hd

/-- Continuity of `second S` on `(S.cut, ∞)` via a second application of `weightedLaw`. -/
theorem second_continuousOn (h : S.Excited) : ContinuousOn (second S) (Ioi S.cut) := by
  let S2 := weightedLaw (weightedLaw S h) (weightedLaw_excited h)
  have hS2D : ∀ t, S2.D t = second S t := fun t => by
    rw [weightedLaw_D_eq (weightedLaw_excited h) t, weightedLaw_N_eq h t]
  have hEq : second S = S2.D := funext fun t => (hS2D t).symm
  rw [hEq]
  intro t ht
  exact (S2.deriv ht).continuousAt.continuousWithinAt

/-- Nonnegativity of spectral energy variance `Var_t(H) ≥ 0` (Cauchy–Schwarz on `S.μ`). -/
theorem spectralVar_nonneg (h : S.Excited) {t : ℝ} (ht : S.cut < t) :
    0 ≤ spectralVar S t := by
  have hD : 0 < S.D t := S.pos ht
  have hM : S.M t * S.D t = S.N t := S.mul_mean ht
  have hint0 : Integrable (fun E => exp (-t * E)) S.μ := S.finite t ht
  have hint1 : Integrable (fun E => E * exp (-t * E)) S.μ := S.moment ht
  have hint2 : Integrable (fun E => E * (E * exp (-t * E))) S.μ := by
    have hm := (weightedLaw S h).moment ht
    have hm' := (integrable_withDensity_iff_integrable_smul'
      ENNReal.continuous_ofReal.measurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hm
    refine hm'.congr ?_
    filter_upwards [h] with E hE
    rw [ENNReal.toReal_ofReal hE.le, smul_eq_mul]
  have hsq_nonneg : 0 ≤ ∫ E, (E - S.M t) ^ 2 * exp (-t * E) ∂S.μ :=
    integral_nonneg fun E => mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hexp : ∫ E, (E - S.M t) ^ 2 * exp (-t * E) ∂S.μ =
      second S t - 2 * S.M t * S.N t + (S.M t) ^ 2 * S.D t := by
    have hsplit : (fun E => (E - S.M t) ^ 2 * exp (-t * E)) =
        fun E => (E * (E * exp (-t * E)) - (2 * S.M t) * (E * exp (-t * E))) +
          ((S.M t) ^ 2 * exp (-t * E)) := by
      funext E; ring
    have h1 : Integrable (fun E => (2 * S.M t) * (E * exp (-t * E))) S.μ := hint1.const_mul _
    have h2 : Integrable (fun E => (S.M t) ^ 2 * exp (-t * E)) S.μ := hint0.const_mul _
    have h12 : Integrable (fun E => E * (E * exp (-t * E)) -
        (2 * S.M t) * (E * exp (-t * E))) S.μ := hint2.sub h1
    rw [hsplit, integral_add h12 h2, integral_sub hint2 h1,
      integral_const_mul, integral_const_mul]
    rfl
  rw [hexp, ← hM] at hsq_nonneg
  unfold spectralVar
  rw [sub_nonneg, le_div_iff₀ hD]
  linarith

/-- Exact mean-energy derivative: `M'(t) = -Var_t(H)`. -/
theorem M_hasDerivAt (h : S.Excited) {t : ℝ} (ht : S.cut < t) :
    HasDerivAt S.M (-spectralVar S t) t := by
  have hD : S.D t ≠ 0 := (S.pos ht).ne'
  have hd := (N_hasDerivAt h ht).div (S.deriv ht) hD
  change HasDerivAt (fun s => S.N s / S.D s) _ t
  convert hd using 1
  unfold spectralVar Spectrum.M
  field_simp [hD]
  ring

/-- Exact reciprocal derivative: `(1 / M(t))' = Var_t(H) / M(t)² = Φ(t)`. -/
theorem inv_M_hasDerivAt (h : S.Excited) {t : ℝ} (ht : S.cut < t) :
    HasDerivAt (fun s => 1 / S.M s) (relFlex S t) t := by
  have hM : S.M t ≠ 0 := (M_pos_of_excited h ht).ne'
  have hd := (hasDerivAt_const t (1 : ℝ)).div (M_hasDerivAt h ht) hM
  convert hd using 1
  unfold relFlex
  field_simp [hM]
  ring

/-- Exact duality between relative flexibility `Φ(t)` and infinitesimal angular rigidity
`c_inf(y_t)`: whenever `Var_t(H) > 0`, `Φ(t) = 1 / (4 * c_inf(y_t)²)`. -/
theorem relFlex_eq_inv_four_sq_infAngularRigidity (h : S.Excited) {t : ℝ} (ht : S.cut < t)
    (hv : 0 < spectralVar S t) :
    relFlex S t = 1 / (4 * (infAngularRigidity S t) ^ 2) := by
  have hM : 0 < S.M t := M_pos_of_excited h ht
  unfold relFlex infAngularRigidity
  rw [div_pow, mul_pow, Real.sq_sqrt hv.le]
  field_simp [hM.ne', hv.ne']
  ring

/-- Automatic continuity of `relFlex S` on `(S.cut, ∞)`. -/
theorem relFlex_continuousOn (h : S.Excited) : ContinuousOn (relFlex S) (Ioi S.cut) := by
  have hD_cont : ContinuousOn S.D (Ioi S.cut) := fun t ht => (S.deriv ht).continuousAt.continuousWithinAt
  have hM_cont : ContinuousOn S.M (Ioi S.cut) := fun t ht => (M_hasDerivAt h ht).continuousAt.continuousWithinAt
  have hvar_cont : ContinuousOn (spectralVar S) (Ioi S.cut) :=
    ((second_continuousOn h).div hD_cont fun t ht => (S.pos ht).ne').sub (hM_cont.pow 2)
  exact hvar_cont.div (hM_cont.pow 2) fun t ht => (sq_pos_of_pos (M_pos_of_excited h ht)).ne'

/-- **Exact Reciprocal Rigidity–Flexibility Conservation Law**:
for every `S.cut < T ≤ u`,
`1 / S.M u - 1 / S.M T = ∫ t in T..u, relFlex S t`. -/
theorem reciprocal_conservation_law (h : S.Excited) {T u : ℝ} (hT : S.cut < T) (hTu : T ≤ u) :
    1 / S.M u - 1 / S.M T = ∫ t in T..u, relFlex S t := by
  have hsub : Icc T u ⊆ Ioi S.cut := fun t ht => lt_of_lt_of_le hT ht.1
  have hcont_inv : ContinuousOn (fun s => 1 / S.M s) (Icc T u) :=
    fun t ht => (inv_M_hasDerivAt h (hsub ht)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (relFlex S) volume T u :=
    ((relFlex_continuousOn h).mono hsub).intervalIntegrable_of_Icc hTu
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTu hcont_inv
    (fun t ht => inv_M_hasDerivAt h (hsub (Ioo_subset_Icc_self ht))) hint).symm

/-- Quantitative mass-gap lower bound from a finite reciprocal flexibility integral:
if `∫ t in T..u, relFlex S t ≤ I` for all `u ≥ T`, then `(1 / S.M T + I)⁻¹ ≤ S.edge`. -/
theorem reciprocal_gap_lower (h : S.Excited) {T I : ℝ} (hT : S.cut < T) (hI : 0 ≤ I)
    (hbdd : ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) :
    0 < (1 / S.M T + I)⁻¹ ∧ (1 / S.M T + I)⁻¹ ≤ S.edge := by
  have hMT : 0 < S.M T := M_pos_of_excited h hT
  have hden : 0 < 1 / S.M T + I := by positivity
  refine ⟨inv_pos.mpr hden, ?_⟩
  refine ge_of_tendsto S.mean_limit ?_
  filter_upwards [eventually_ge_atTop T] with u hu
  have hMu : 0 < S.M u := M_pos_of_excited h (lt_of_lt_of_le hT hu)
  have hlaw := reciprocal_conservation_law h hT hu
  have hle : 1 / S.M u ≤ 1 / S.M T + I := by linarith [hbdd u hu]
  rw [one_div] at hle
  calc
    (1 / S.M T + I)⁻¹ ≤ (S.M u)⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr hMu) hle
    _ = S.M u := inv_inv (S.M u)

/-- Exact reciprocal integral limit when `0 < S.edge`:
`∫ t in T..u, relFlex S t → 1 / S.edge - 1 / S.M T` as `u → ∞`. -/
theorem reciprocal_integral_tendsto (h : S.Excited) {T : ℝ} (hT : S.cut < T)
    (hedge : 0 < S.edge) :
    Tendsto (fun u => ∫ t in T..u, relFlex S t) atTop (𝓝 (1 / S.edge - 1 / S.M T)) := by
  have hlim : Tendsto (fun u => 1 / S.M u - 1 / S.M T) atTop (𝓝 (1 / S.edge - 1 / S.M T)) :=
    (tendsto_const_nhds.div S.mean_limit hedge.ne').sub tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop T] with u hu
  exact reciprocal_conservation_law h hT hu

/-- **Exact Reciprocal Integrability Dichotomy**:
for any excited spectrum `S` and any `T > S.cut`,
`0 < S.edge ↔ ∃ I : ℝ, ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I`. -/
theorem reciprocal_gap_iff (h : S.Excited) {T : ℝ} (hT : S.cut < T) :
    0 < S.edge ↔ ∃ I : ℝ, ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I := by
  constructor
  · intro hedge
    refine ⟨1 / S.edge - 1 / S.M T, fun u hu => ?_⟩
    rw [← reciprocal_conservation_law h hT hu]
    have hle : S.edge ≤ S.M u := S.le_mean (lt_of_lt_of_le hT hu)
    have hinv : 1 / S.M u ≤ 1 / S.edge := one_div_le_one_div_of_le hedge hle
    linarith
  · rintro ⟨I, hI⟩
    have hI0 : 0 ≤ I := by
      have := hI T le_rfl
      simpa using this
    obtain ⟨hpos, hle⟩ := reciprocal_gap_lower h hT hI0 hI
    exact lt_of_lt_of_le hpos hle

/-- Bridge from reciprocal flexibility integrability to `GeneralExperiment.Survives`. -/
theorem reciprocal_implies_general_survives {cA : ℝ} (E : GeneralExperiment cA S)
    (h : S.Excited) {T I : ℝ} (hT : S.cut < T) (hI : 0 ≤ I)
    (hbdd : ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) :
    E.Survives ((1 / S.M T + I)⁻¹) :=
  (E.survives_iff h).mpr (reciprocal_gap_lower h hT hI hbdd).2

/-- Bridge from uniform reciprocal flexibility integrability across a total probe family
to `YMMassGap.Final.AtMass Q m` with `δ ≤ m`. -/
theorem reciprocal_family_mass_gap
    {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref)
    {cA : ℝ} (F : GeneralFamily cA Q.sector) {δ : ℝ} (hδ : 0 < δ)
    (hrec : ∀ x, ∀ _hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      let S := detector Q.sector h
      ∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
        (∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) ∧
        δ ≤ (1 / S.M T + I)⁻¹) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m := by
  refine YMMassGap.Final.from_vacuum Q F.toSU2Normalized hδ fun x hx h => ?_
  obtain ⟨T, I, hT, hI, hbdd, hδle⟩ := hrec x hx h
  have live := YMMassGap.Vacuum.excited Q.sector h
  have hedge := (reciprocal_gap_lower live hT hI hbdd).2
  exact ((F.toSU2Normalized.read x hx h).survives_iff live).mpr (hδle.trans hedge)

end SpectrumReciprocal

/-! ## 2. Positivity-Trapping Reciprocal ODE & 4D Mass-Shell / Trace-Anomaly Rigidity -/

/-- **General Positivity-Trapping Reciprocal ODE Theorem**:
Suppose `f` satisfies `f'(t) = (f(t) - R(t)) / t` on `[T, ∞)` (`T > 0`) with `f(T) > 0`.
If `∫ t in T..u, R(t) / f(t)² ≤ I` on every interval `[T, u]` where `f` stays positive
(with `0 ≤ I`), then:
1. `f` NEVER hits zero (`∀ t ≥ T, 0 < f t`), and
2. `∀ t ≥ T, t / (T / f T + I) ≤ f t` (exact linear growth with strictly positive slope
   `(f T / T) / (1 + (f T / T) * I) > 0`, even when `R(t)` has arbitrarily large transient peaks!). -/
theorem reciprocal_ode_trapping {f R : ℝ → ℝ} {T I : ℝ}
    (hT : 0 < T) (hfT : 0 < f T) (hI : 0 ≤ I)
    (hderiv : ∀ t ≥ T, HasDerivAt f ((f t - R t) / t) t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < f s) →
      IntervalIntegrable (fun t => R t / f t ^ 2) volume T u ∧
      ∫ t in T..u, R t / f t ^ 2 ≤ I) :
    (∀ t ≥ T, 0 < f t) ∧
    (∀ t ≥ T, t / (T / f T + I) ≤ f t) := by
  have hden_pos : 0 < T / f T + I := by positivity
  -- Helper: on any `[T, u]` where `f > 0`, `(s / f s)' = R s / f s ^ 2`, giving `u / (T/f T + I) ≤ f u`.
  have hstep : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < f s) → u / (T / f T + I) ≤ f u := by
    intro u hTu hpos
    have hq_deriv : ∀ s ∈ Icc T u, HasDerivAt (fun r => r / f r) (R s / f s ^ 2) s := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hT hs.1
      have hfs : f s ≠ 0 := (hpos s hs).ne'
      have hd := (hasDerivAt_id' s).div (hderiv s hs.1) hfs
      convert hd using 1
      field_simp [hs_pos.ne', hfs]
      ring
    have hcont : ContinuousOn (fun r => r / f r) (Icc T u) :=
      fun s hs => (hq_deriv s hs).continuousAt.continuousWithinAt
    obtain ⟨hint, hle⟩ := hInt u hTu hpos
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTu hcont
      (fun s hs => hq_deriv s (Ioo_subset_Icc_self hs)) hint
    have hbound : u / f u ≤ T / f T + I := by linarith
    have hfu_pos : 0 < f u := hpos u ⟨hTu, le_rfl⟩
    have hu_pos : 0 < u := lt_of_lt_of_le hT hTu
    rw [div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hbound hfu_pos.le
    rw [div_mul_cancel₀ _ hfu_pos.ne'] at hmul
    linarith
  -- Prove `∀ t ≥ T, 0 < f t` by contradiction via the supremum `t_*`.
  have hpos_all : ∀ t ≥ T, 0 < f t := by
    intro t₁ ht₁
    by_contra hle
    push Not at hle
    let Sset : Set ℝ := {s ∈ Icc T t₁ | ∀ u ∈ Icc T s, 0 < f u}
    have hT_mem : T ∈ Sset := ⟨⟨le_rfl, ht₁⟩, fun u hu => by
      have : u = T := le_antisymm hu.2 hu.1
      rw [this]; exact hfT⟩
    have hS_bdd : BddAbove Sset := ⟨t₁, fun s hs => hs.1.2⟩
    let t_star : ℝ := sSup Sset
    have hT_le_ts : T ≤ t_star := le_csSup hS_bdd hT_mem
    have hts_le_t1 : t_star ≤ t₁ := csSup_le ⟨T, hT_mem⟩ (fun s hs => hs.1.2)
    have hpos_lt : ∀ u, T ≤ u → u < t_star → 0 < f u := by
      intro u hTu huts
      obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup ⟨T, hT_mem⟩ huts
      exact hs.2 u ⟨hTu, hus.le⟩
    -- Uniform positive floor `c₀ = T / (T / f T + I) > 0` on `[T, t_star)`.
    let c₀ : ℝ := T / (T / f T + I)
    have hc₀_pos : 0 < c₀ := div_pos hT hden_pos
    have hfloor_lt : ∀ u, T ≤ u → u < t_star → c₀ ≤ f u := by
      intro u hTu huts
      have hfu := hstep u hTu fun s hs => hpos_lt s hs.1 (lt_of_le_of_lt hs.2 huts)
      have hTu_div : c₀ ≤ u / (T / f T + I) :=
        div_le_div_of_nonneg_right hTu hden_pos.le
      exact hTu_div.trans hfu
    -- By continuity of `f` at `t_star`, `f t_star ≥ c₀ > 0`!
    have hpos_ts : 0 < f t_star := by
      rcases eq_or_lt_of_le hT_le_ts with hEq | hLt
      · rw [← hEq]; exact hfT
      · have hlim : Tendsto f (𝓝[<] t_star) (𝓝 (f t_star)) :=
          (hderiv t_star hT_le_ts).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hge : c₀ ≤ f t_star := by
          refine ge_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hLt] with u hu
          exact hfloor_lt u hu.1.le hu.2
        exact lt_of_lt_of_le hc₀_pos hge
    have hts_lt_t1 : t_star < t₁ :=
      lt_of_le_of_ne hts_le_t1 fun hEq => by linarith [hEq ▸ hpos_ts]
    -- Since `f t_star > 0` and `f` is continuous at `t_star`, `f > 0` on `(t_star - δ, t_star + δ)`.
    have hcont_ts : ContinuousAt f t_star := (hderiv t_star hT_le_ts).continuousAt
    have hev : ∀ᶠ u in 𝓝 t_star, 0 < f u := hcont_ts.eventually (lt_mem_nhds hpos_ts)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let s₁ : ℝ := min t₁ (t_star + δ / 2)
    have hts_lt_s1 : t_star < s₁ := lt_min hts_lt_t1 (by linarith)
    have hs1_mem : s₁ ∈ Sset := by
      refine ⟨⟨hT_le_ts.trans hts_lt_s1.le, min_le_left _ _⟩, fun u hu => ?_⟩
      rcases lt_trichotomy u t_star with h1 | rfl | h3
      · exact hpos_lt u hu.1 h1
      · exact hpos_ts
      · have hdist : dist u t_star < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h3)]
          have hu_le : u ≤ t_star + δ / 2 := hu.2.trans (min_le_right _ _)
          linarith
        exact hδ hdist
    exact (not_le_of_gt hts_lt_s1) (le_csSup hS_bdd hs1_mem)
  exact ⟨hpos_all, fun t ht => hstep t ht fun s hs => hpos_all s hs.1⟩

/-- **4D Reciprocal Mass-Shell Fisher Rigidity Theorem** on `TotalStressData`:
Given `x(T) > 0` and any integrable upper majorant `F(t) ≥ V(t) - 6` (such as
`F(t) = max (V(t) - 6) 0` or the 4D mass-shell variance `Var_{q_t}(x_μ)`) with
`∫ t in T..u, F(t) / x(t)² ≤ I`, `x(t)` stays strictly positive forever and yields
the strictly positive spectral edge lower bound:
`(x T / T) / (1 + (x T / T) * I) ≤ Γ`. -/
theorem total_stress_reciprocal_rigidity {D D1 D2 K F : ℝ → ℝ} {T₀ T I : ℝ}
    (h : TotalStressData D D1 D2 K T₀) (hT₀ : T₀ < T)
    (hxT : 0 < TotalStressData.x D D1 T) (hI : 0 ≤ I)
    (hF_ge : ∀ t ≥ T, TotalStressData.V D D1 D2 t - 6 ≤ F t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TotalStressData.x D D1 s) →
      IntervalIntegrable (fun t => (TotalStressData.V D D1 D2 t - 6) /
        TotalStressData.x D D1 t ^ 2) volume T u ∧
      IntervalIntegrable (fun t => F t / TotalStressData.x D D1 t ^ 2) volume T u ∧
      ∫ t in T..u, F t / TotalStressData.x D D1 t ^ 2 ≤ I) :
    (∀ t ≥ T, 0 < TotalStressData.x D D1 t) ∧
    (∀ t ≥ T, t / (T / TotalStressData.x D D1 T + I) ≤ TotalStressData.x D D1 t) ∧
    (∀ Γ : ℝ,
      Tendsto (fun t => TotalStressData.x D D1 t / t) atTop (𝓝 Γ) →
      0 < (TotalStressData.x D D1 T / T) / (1 + (TotalStressData.x D D1 T / T) * I) ∧
      (TotalStressData.x D D1 T / T) / (1 + (TotalStressData.x D D1 T / T) * I) ≤ Γ) := by
  have hT_pos : 0 < T := h.t_pos hT₀
  have hderiv : ∀ t ≥ T, HasDerivAt (TotalStressData.x D D1)
      ((TotalStressData.x D D1 t - (TotalStressData.V D D1 D2 t - 6)) / t) t := by
    intro t ht
    convert h.x_feedback_ode (lt_of_lt_of_le hT₀ ht) using 1
    ring
  have hInt_R : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TotalStressData.x D D1 s) →
      IntervalIntegrable (fun t => (TotalStressData.V D D1 D2 t - 6) /
        TotalStressData.x D D1 t ^ 2) volume T u ∧
      ∫ t in T..u, (TotalStressData.V D D1 D2 t - 6) /
        TotalStressData.x D D1 t ^ 2 ≤ I := by
    intro u hTu hpos
    obtain ⟨h1, h2, hle⟩ := hInt u hTu hpos
    refine ⟨h1, le_trans ?_ hle⟩
    refine intervalIntegral.integral_mono_on hTu h1 h2 fun t ht => ?_
    exact div_le_div_of_nonneg_right (hF_ge t ht.1) (sq_nonneg _)
  obtain ⟨hpos, hlin⟩ := reciprocal_ode_trapping hT_pos hxT hI hderiv hInt_R
  refine ⟨hpos, hlin, fun Γ hlim => ?_⟩
  have hden : 0 < T / TotalStressData.x D D1 T + I := by positivity
  have hslope_eq : (TotalStressData.x D D1 T / T) /
      (1 + (TotalStressData.x D D1 T / T) * I) = (T / TotalStressData.x D D1 T + I)⁻¹ := by
    field_simp [hT_pos.ne', hxT.ne', hden.ne']
  rw [hslope_eq]
  refine ⟨inv_pos.mpr hden, ge_of_tendsto hlim ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  rw [le_div_iff₀ ht_pos]
  have := hlin t ht
  simpa [div_eq_mul_inv, mul_comm] using this

/-- **4D Reciprocal Trace-Anomaly Rigidity Theorem** on `TraceFeedbackData`:
Given `A(T) > 0` and any integrable upper majorant `F(t) ≥ L(t)` (e.g., `max (L t) 0` or `Q(t)`)
with `∫ t in T..u, F(t) / A(t)² ≤ I_A`, `A(t)` stays strictly positive forever, grows at least
linearly as `t / (T / A(T) + I_A) ≤ A(t)`, and under `(5/3) A(t) ≤ Y(t) - 6` yields:
`((5/3) * (A(T) / T)) / (1 + (A(T) / T) * I_A) ≤ Γ`. -/
theorem trace_feedback_reciprocal_rigidity {D C X J F : ℝ → ℝ} {T₀ T I_A : ℝ}
    (h : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hAT : 0 < TraceFeedbackData.A D C T) (hI : 0 ≤ I_A)
    (hF_ge : ∀ t ≥ T, TraceFeedbackData.L D C X J t ≤ F t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TraceFeedbackData.A D C s) →
      IntervalIntegrable (fun t => TraceFeedbackData.L D C X J t /
        TraceFeedbackData.A D C t ^ 2) volume T u ∧
      IntervalIntegrable (fun t => F t / TraceFeedbackData.A D C t ^ 2) volume T u ∧
      ∫ t in T..u, F t / TraceFeedbackData.A D C t ^ 2 ≤ I_A) :
    (∀ t ≥ T, 0 < TraceFeedbackData.A D C t) ∧
    (∀ t ≥ T, t / (T / TraceFeedbackData.A D C T + I_A) ≤ TraceFeedbackData.A D C t) ∧
    (∀ Γ : ℝ,
      (∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
        TraceFeedbackData.Y D C J t - 6) →
      Tendsto (fun t => (TraceFeedbackData.Y D C J t - 6) / t) atTop (𝓝 Γ) →
      0 < (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
            (1 + (TraceFeedbackData.A D C T / T) * I_A) ∧
      (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
            (1 + (TraceFeedbackData.A D C T / T) * I_A) ≤ Γ) := by
  have hT_pos : 0 < T := h.t_pos hT₀
  have hderiv : ∀ t ≥ T, HasDerivAt (TraceFeedbackData.A D C)
      ((TraceFeedbackData.A D C t - TraceFeedbackData.L D C X J t) / t) t := by
    intro t ht
    convert h.trace_feedback_ode (lt_of_lt_of_le hT₀ ht) using 1
    unfold TraceFeedbackData.L; ring
  have hInt_L : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TraceFeedbackData.A D C s) →
      IntervalIntegrable (fun t => TraceFeedbackData.L D C X J t /
        TraceFeedbackData.A D C t ^ 2) volume T u ∧
      ∫ t in T..u, TraceFeedbackData.L D C X J t /
        TraceFeedbackData.A D C t ^ 2 ≤ I_A := by
    intro u hTu hpos
    obtain ⟨h1, h2, hle⟩ := hInt u hTu hpos
    refine ⟨h1, le_trans ?_ hle⟩
    refine intervalIntegral.integral_mono_on hTu h1 h2 fun t ht => ?_
    exact div_le_div_of_nonneg_right (hF_ge t ht.1) (sq_nonneg _)
  obtain ⟨hpos, hlin⟩ := reciprocal_ode_trapping hT_pos hAT hI hderiv hInt_L
  refine ⟨hpos, hlin, fun Γ hrel hlim => ?_⟩
  have hden : 0 < T / TraceFeedbackData.A D C T + I_A := by positivity
  have hslope_eq : (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
      (1 + (TraceFeedbackData.A D C T / T) * I_A) =
      (5 / 3 : ℝ) * (T / TraceFeedbackData.A D C T + I_A)⁻¹ := by
    field_simp [hT_pos.ne', hAT.ne', hden.ne']
  rw [hslope_eq]
  refine ⟨by positivity, ge_of_tendsto hlim ?_⟩
  filter_upwards [hrel, eventually_ge_atTop T] with t hrt ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  rw [le_div_iff₀ ht_pos]
  have hA := hlin t ht
  have h53 : (5 / 3 : ℝ) * (t / (T / TraceFeedbackData.A D C T + I_A)) ≤
      (5 / 3 : ℝ) * TraceFeedbackData.A D C t :=
    mul_le_mul_of_nonneg_left hA (by norm_num)
  have heq : (5 / 3 : ℝ) * (T / TraceFeedbackData.A D C T + I_A)⁻¹ * t =
      (5 / 3 : ℝ) * (t / (T / TraceFeedbackData.A D C T + I_A)) := by ring
  linarith

/-- Bridge from 4D Reciprocal Trace-Anomaly Rigidity directly into
`GeneralExperiment.Survives` for any gauge group `cA`. -/
theorem trace_reciprocal_implies_general_survives {cA : ℝ} {S : Spectrum}
    (E : GeneralExperiment cA S) (live : S.Excited)
    {D C X J F : ℝ → ℝ} {T₀ T I_A : ℝ}
    (hcut : S.cut ≤ T₀) (hD_eq : ∀ t > T₀, D t = S.D t)
    (hTF : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hAT : 0 < TraceFeedbackData.A D C T) (hI : 0 ≤ I_A)
    (hF_ge : ∀ t ≥ T, TraceFeedbackData.L D C X J t ≤ F t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TraceFeedbackData.A D C s) →
      IntervalIntegrable (fun t => TraceFeedbackData.L D C X J t /
        TraceFeedbackData.A D C t ^ 2) volume T u ∧
      IntervalIntegrable (fun t => F t / TraceFeedbackData.A D C t ^ 2) volume T u ∧
      ∫ t in T..u, F t / TraceFeedbackData.A D C t ^ 2 ≤ I_A)
    (hrel : ∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
      TraceFeedbackData.Y D C J t - 6) :
    (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
        (1 + (TraceFeedbackData.A D C T / T) * I_A) ≤ S.edge ∧
    E.Survives ((5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
        (1 + (TraceFeedbackData.A D C T / T) * I_A)) := by
  have hM_eq : ∀ t > T₀, TraceFeedbackData.M D C J t = S.M t := by
    intro t ht
    have ht_cut : S.cut < t := lt_of_le_of_lt hcut ht
    have hSD : HasDerivAt S.D (-S.N t) t := S.deriv ht_cut
    have hD_at : HasDerivAt D (-S.N t) t :=
      hSD.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun s hs => hD_eq s hs)
    have hderiv_eq : (C t - 4 * D t - 2 * J t) / t = -S.N t :=
      (hTF.D_deriv t ht).unique hD_at
    have ht_pos : 0 < t := hTF.t_pos ht
    have hDt_pos : 0 < D t := hTF.D_pos t ht
    unfold TraceFeedbackData.M Spectrum.M
    rw [← hD_eq t ht]
    have hmul : C t - 4 * D t - 2 * J t = -t * S.N t := by
      have := congrArg (· * t) hderiv_eq
      rw [div_mul_cancel₀ _ ht_pos.ne'] at this
      linarith
    rw [hmul]
    field_simp [ht_pos.ne', hDt_pos.ne']
  have hYlim : Tendsto (fun t => (TraceFeedbackData.Y D C J t - 6) / t) atTop (𝓝 S.edge) := by
    have h6 : Tendsto (fun t : ℝ => 6 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsub := S.mean_limit.sub h6
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop T₀] with t ht
    have ht_pos : 0 < t := hTF.t_pos ht
    unfold TraceFeedbackData.Y
    rw [hM_eq t ht, sub_div, mul_div_cancel_left₀ _ ht_pos.ne']
  have hedge :=
    (trace_feedback_reciprocal_rigidity hTF hT₀ hAT hI hF_ge hInt).2.2 S.edge hrel hYlim
  exact ⟨hedge.2, (E.survives_iff live).mpr hedge.2⟩

/-! ## 3. Explicit Analytic Witnesses & Sharp Counterexamples -/

/-- **Two-Mass Crossover Dominance Witness**:
For `D(t) = e^{-μ₁ t} + w e^{-μ₂ t}` (`0 < μ₁ < μ₂`, `0 < w`):
1. At the exact crossover time `T_* = log w / (μ₂ - μ₁)`, the variance spikes to
   `Var(T_*) = (μ₂ - μ₁)² / 4` (which can exceed any fixed linear-escape ceiling `c`),
2. Yet the reciprocal flexibility integral converges to the EXACT value
   `∫ t in T..u, Var(t) / M(t)² → 1 / μ₁ - 1 / M(T) < ∞`, recovering the exact
   ground-state mass gap `μ₁` from ANY starting time `T` (even deep in the heavy `μ₂` regime)! -/
theorem two_mass_crossover_witness {μ₁ μ₂ w T : ℝ}
    (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) (hw : 0 < w) :
    let D : ℝ → ℝ := fun t => exp (-μ₁ * t) + w * exp (-μ₂ * t)
    let M : ℝ → ℝ := fun t => (μ₁ * exp (-μ₁ * t) + μ₂ * w * exp (-μ₂ * t)) / D t
    let Var : ℝ → ℝ := fun t =>
      w * exp (-(μ₁ + μ₂) * t) * (μ₂ - μ₁) ^ 2 / (D t) ^ 2
    let Tstar : ℝ := Real.log w / (μ₂ - μ₁)
    (∀ t, 0 < M t) ∧
    Var Tstar = (μ₂ - μ₁) ^ 2 / 4 ∧
    (∀ t, HasDerivAt (fun s => 1 / M s) (Var t / (M t) ^ 2) t) ∧
    Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop (𝓝 (1 / μ₁ - 1 / M T)) := by
  intro D M Var Tstar
  have hD_pos : ∀ t, 0 < D t := fun t => by dsimp [D]; positivity
  have hM_pos : ∀ t, 0 < M t := fun t => by
    dsimp [M]
    have hμ₂ : 0 < μ₂ := hμ₁.trans hμ
    have := hD_pos t
    positivity
  have hM_deriv : ∀ t, HasDerivAt M (-Var t) t := by
    intro t
    have hD_deriv : HasDerivAt D (-(μ₁ * exp (-μ₁ * t) + μ₂ * w * exp (-μ₂ * t))) t := by
      have h1 : HasDerivAt (fun s => exp (-μ₁ * s)) (exp (-μ₁ * t) * (-μ₁)) t := by
        simpa using ((hasDerivAt_id' t).const_mul (-μ₁)).exp
      have h2 : HasDerivAt (fun s => w * exp (-μ₂ * s)) (w * (exp (-μ₂ * t) * (-μ₂))) t := by
        simpa using (((hasDerivAt_id' t).const_mul (-μ₂)).exp).const_mul w
      convert h1.add h2 using 1; ring
    have hN_deriv : HasDerivAt (fun s => μ₁ * exp (-μ₁ * s) + μ₂ * w * exp (-μ₂ * s))
        (-(μ₁ ^ 2 * exp (-μ₁ * t) + μ₂ ^ 2 * w * exp (-μ₂ * t))) t := by
      have h1 : HasDerivAt (fun s => μ₁ * exp (-μ₁ * s)) (μ₁ * (exp (-μ₁ * t) * (-μ₁))) t := by
        simpa using (((hasDerivAt_id' t).const_mul (-μ₁)).exp).const_mul μ₁
      have h2 : HasDerivAt (fun s => μ₂ * w * exp (-μ₂ * s))
          (μ₂ * w * (exp (-μ₂ * t) * (-μ₂))) t := by
        simpa using (((hasDerivAt_id' t).const_mul (-μ₂)).exp).const_mul (μ₂ * w)
      convert h1.add h2 using 1; ring
    have hd := hN_deriv.div hD_deriv (hD_pos t).ne'
    convert hd using 1
    dsimp [Var, D]
    have hexp : exp (-(μ₁ + μ₂) * t) = exp (-μ₁ * t) * exp (-μ₂ * t) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp]
    have hDt : exp (-μ₁ * t) + w * exp (-μ₂ * t) ≠ 0 := (hD_pos t).ne'
    field_simp [hDt]
    ring
  have hinv_deriv : ∀ t, HasDerivAt (fun s => 1 / M s) (Var t / (M t) ^ 2) t := by
    intro t
    have hMt := (hM_pos t).ne'
    have hd := (hasDerivAt_const t (1 : ℝ)).div (hM_deriv t) hMt
    convert hd using 1
    field_simp [hMt]
    ring
  have hpeak : Var Tstar = (μ₂ - μ₁) ^ 2 / 4 := by
    dsimp [Var, D, Tstar]
    have hdiff : μ₂ - μ₁ ≠ 0 := (sub_pos.mpr hμ).ne'
    have heq_w : w * exp (-μ₂ * (Real.log w / (μ₂ - μ₁))) =
        exp (-μ₁ * (Real.log w / (μ₂ - μ₁))) := by
      rw [← Real.exp_log hw, ← exp_add, Real.log_exp]
      congr 1
      field_simp [hdiff]
      ring
    have hexp : exp (-(μ₁ + μ₂) * (Real.log w / (μ₂ - μ₁))) =
        exp (-μ₁ * (Real.log w / (μ₂ - μ₁))) * exp (-μ₂ * (Real.log w / (μ₂ - μ₁))) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp]
    have hmul : w * (exp (-μ₁ * (Real.log w / (μ₂ - μ₁))) *
        exp (-μ₂ * (Real.log w / (μ₂ - μ₁)))) =
        exp (-μ₁ * (Real.log w / (μ₂ - μ₁))) ^ 2 := by
      calc
        w * (exp (-μ₁ * (Real.log w / (μ₂ - μ₁))) * exp (-μ₂ * (Real.log w / (μ₂ - μ₁))))
            = exp (-μ₁ * (Real.log w / (μ₂ - μ₁))) *
                (w * exp (-μ₂ * (Real.log w / (μ₂ - μ₁)))) := by ring
        _ = exp (-μ₁ * (Real.log w / (μ₂ - μ₁))) ^ 2 := by rw [heq_w, sq]
    rw [hmul, heq_w]
    have hepos : exp (-μ₁ * (Real.log w / (μ₂ - μ₁))) ≠ 0 := (exp_pos _).ne'
    field_simp [hepos]
    ring
  have hM_lim : Tendsto M atTop (𝓝 μ₁) := by
    have hratio : Tendsto (fun t => w * exp (-(μ₂ - μ₁) * t)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t => -(μ₂ - μ₁) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hμ)) tendsto_id
      have hexp0 : Tendsto (fun t => exp (-(μ₂ - μ₁) * t)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp hneg
      simpa using hexp0.const_mul w
    have hnum : Tendsto (fun t => μ₁ + μ₂ * (w * exp (-(μ₂ - μ₁) * t))) atTop (𝓝 μ₁) := by
      simpa using tendsto_const_nhds.add (hratio.const_mul μ₂)
    have hden : Tendsto (fun t => 1 + w * exp (-(μ₂ - μ₁) * t)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hratio
    have hquot : Tendsto (fun t => (μ₁ + μ₂ * (w * exp (-(μ₂ - μ₁) * t))) /
        (1 + w * exp (-(μ₂ - μ₁) * t))) atTop (𝓝 (μ₁ / 1)) :=
      hnum.div hden one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr fun t => ?_
    dsimp [M, D]
    have he1 : exp (-μ₁ * t) ≠ 0 := (exp_pos _).ne'
    have hesplit : exp (-μ₂ * t) = exp (-μ₁ * t) * exp (-(μ₂ - μ₁) * t) := by
      rw [← exp_add]; congr 1; ring
    rw [hesplit]
    field_simp [he1]
  have hint_lim : Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop (𝓝 (1 / μ₁ - 1 / M T)) := by
    have hsub : Tendsto (fun u => 1 / M u - 1 / M T) atTop (𝓝 (1 / μ₁ - 1 / M T)) :=
      (tendsto_const_nhds.div hM_lim hμ₁.ne').sub tendsto_const_nhds
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop T] with u hu
    have hcont : Continuous (fun t => Var t / (M t) ^ 2) := by
      have hD_c : Continuous D := by unfold D; fun_prop
      have hM_c : Continuous M := by
        unfold M; exact Continuous.div (by fun_prop) hD_c fun t => (hD_pos t).ne'
      have hV_c : Continuous Var := by
        unfold Var
        exact Continuous.div (by fun_prop) (hD_c.pow 2) fun t => (sq_pos_of_pos (hD_pos t)).ne'
      exact hV_c.div (hM_c.pow 2) fun t => (sq_pos_of_pos (hM_pos t)).ne'
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hinv_deriv t)
      (hcont.intervalIntegrable T u)).symm
  exact ⟨hM_pos, hpeak, hinv_deriv, hint_lim⟩

/-- **4D Maxwell Counterexample (Resolving `vacuum-jet.md`)**:
For free 4D Maxwell fields (`D(t) ∝ t⁻⁸`, `M(t) = 8 / t`, `Var(t) = 8 / t²`):
1. The infinitesimal angular rigidity is CONSTANT AND STRICTLY POSITIVE: `c_inf(t) = √2 > 0`;
2. Yet `Φ(t) = Var(t) / M(t)² = 1 / 8` is non-integrable (`∫_T^u Φ = (u - T) / 8 → +∞`),
   forcing `M(t) → 0` (massless). -/
theorem maxwell_reciprocal_diverges {T : ℝ} (hT : 0 < T) :
    let M : ℝ → ℝ := fun t => 8 / t
    let Var : ℝ → ℝ := fun t => 8 / t ^ 2
    (∀ t > 0, HasDerivAt M (-Var t) t) ∧
    (∀ t > 0, M t / (2 * Real.sqrt (Var t)) = Real.sqrt 2) ∧
    (∀ t > 0, Var t / (M t) ^ 2 = 1 / 8) ∧
    (∀ u ≥ T, ∫ t in T..u, Var t / (M t) ^ 2 = (u - T) / 8) ∧
    Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop atTop ∧
    Tendsto M atTop (𝓝 0) := by
  intro M Var
  have hMd : ∀ t > 0, HasDerivAt M (-Var t) t := by
    intro t ht
    have hd := (hasDerivAt_const t (8 : ℝ)).div (hasDerivAt_id' t) ht.ne'
    convert hd using 1
    dsimp [Var]; ring
  have hcinf : ∀ t > 0, M t / (2 * Real.sqrt (Var t)) = Real.sqrt 2 := by
    intro t ht
    dsimp [M, Var]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_sq ht.le]
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h8]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [ht.ne', hs2]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hphi : ∀ t > 0, Var t / (M t) ^ 2 = 1 / 8 := by
    intro t ht
    dsimp [M, Var]
    field_simp [ht.ne']
  have hint : ∀ u ≥ T, ∫ t in T..u, Var t / (M t) ^ 2 = (u - T) / 8 := by
    intro u hu
    have hcongr : EqOn (fun t => Var t / (M t) ^ 2) (fun _ => (1 / 8 : ℝ)) (uIcc T u) := by
      intro t ht
      rw [Set.uIcc_of_le hu] at ht
      exact hphi t (lt_of_lt_of_le hT ht.1)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hdiv : Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop atTop := by
    have hlin : Tendsto (fun u : ℝ => (u - T) / 8) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop T] with u hu
    exact (hint u hu).symm
  have hM0 : Tendsto M atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  exact ⟨hMd, hcinf, hphi, hint, hdiv, hM0⟩

/-- **Gapless Unbounded-Trace Counterexample (Sharpness of `L¹` Integrability)**:
For `M(t) = √(a / t)` and `Var(t) = √(a / t) / (2 t)` (`a > 0`, realizing the saddle-point
asymptotics of `dν₀ = μ e^{-a/μ} dμ`):
1. `M'(t) = -Var(t)` and `M(t) → 0` (gapless!);
2. Pointwise relative flexibility VANISHES (`Φ(t) = 1 / (2 √(a t)) → 0`) and angular
   rigidity DIVERGES (`c_inf(t) → +∞`);
3. Yet `∫ t in T..u, Φ(t) = (√u - √T) / √a → +∞`, proving that `Φ(t) → 0` (even `c_inf → ∞`)
   is NOT sufficient for a mass gap: `L¹([T, ∞))` integrability of `Φ` is sharp! -/
theorem gapless_sqrt_reciprocal_diverges {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    let M : ℝ → ℝ := fun t => Real.sqrt (a / t)
    let Var : ℝ → ℝ := fun t => Real.sqrt (a / t) / (2 * t)
    (∀ t > 0, HasDerivAt M (-Var t) t) ∧
    (∀ t > 0, Var t / (M t) ^ 2 = 1 / (2 * Real.sqrt a * Real.sqrt t)) ∧
    Tendsto (fun t => Var t / (M t) ^ 2) atTop (𝓝 0) ∧
    (∀ u ≥ T, ∫ t in T..u, Var t / (M t) ^ 2 = (Real.sqrt u - Real.sqrt T) / Real.sqrt a) ∧
    Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop atTop ∧
    Tendsto M atTop (𝓝 0) := by
  intro M Var
  have hMd : ∀ t > 0, HasDerivAt M (-Var t) t := by
    intro t ht
    have hdiv : HasDerivAt (fun s => a / s) (-a / t ^ 2) t := by
      have hd := (hasDerivAt_const t a).div (hasDerivAt_id' t) ht.ne'
      convert hd using 1; ring
    have hat : 0 < a / t := div_pos ha ht
    have hsq := hdiv.sqrt hat.ne'
    convert hsq using 1
    dsimp [Var]
    have hsqa : Real.sqrt (a / t) ^ 2 = a / t := Real.sq_sqrt hat.le
    have hsq_pos : 0 < Real.sqrt (a / t) := Real.sqrt_pos.mpr hat
    field_simp [ht.ne', hsq_pos.ne']
    rw [hsqa, mul_div_cancel₀ _ ht.ne']
  have hphi : ∀ t > 0, Var t / (M t) ^ 2 = 1 / (2 * Real.sqrt a * Real.sqrt t) := by
    intro t ht
    dsimp [M, Var]
    have hat : 0 < a / t := div_pos ha ht
    rw [Real.sq_sqrt hat.le, Real.sqrt_div ha.le]
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [ha.ne', ht.ne', hsa, hst]
    rw [Real.sq_sqrt ha.le]
  have hphi0 : Tendsto (fun t => Var t / (M t) ^ 2) atTop (𝓝 0) := by
    have hrt : Tendsto (fun t : ℝ => 2 * Real.sqrt a * Real.sqrt t) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun t =>
          (Real.sqrt_eq_rpow t).symm)
    have h0 : Tendsto (fun t : ℝ => 1 / (2 * Real.sqrt a * Real.sqrt t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hrt
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hphi t ht).symm
  have hinv_deriv : ∀ t > 0, HasDerivAt (fun s => Real.sqrt s / Real.sqrt a)
      (Var t / (M t) ^ 2) t := by
    intro t ht
    have hd := (Real.hasDerivAt_sqrt ht.ne').div_const (Real.sqrt a)
    rw [hphi t ht]
    convert hd using 1
    ring
  have hint : ∀ u ≥ T, ∫ t in T..u, Var t / (M t) ^ 2 =
      (Real.sqrt u - Real.sqrt T) / Real.sqrt a := by
    intro u hu
    have hcont : ContinuousOn (fun t => Var t / (M t) ^ 2) (Icc T u) := by
      have hEq : EqOn (fun t => Var t / (M t) ^ 2)
          (fun t => 1 / (2 * Real.sqrt a * Real.sqrt t)) (Icc T u) :=
        fun t ht => hphi t (lt_of_lt_of_le hT ht.1)
      refine ContinuousOn.congr ?_ hEq
      refine continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_
      intro t ht
      have htp : 0 < t := lt_of_lt_of_le hT ht.1
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr htp
      positivity
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      (Real.continuous_sqrt.continuousOn.div_const _)
      (fun t ht => hinv_deriv t (lt_of_lt_of_le hT (Ioo_subset_Icc_self ht).1))
      (hcont.intervalIntegrable_of_Icc hu)
    rw [hftc, sub_div]
  have hdiv : Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop atTop := by
    have hrt : Tendsto Real.sqrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t =>
        (Real.sqrt_eq_rpow t).symm
    have hsub : Tendsto (fun u => (Real.sqrt u - Real.sqrt T) / Real.sqrt a) atTop atTop :=
      (hrt.atTop_add tendsto_const_nhds).atTop_div_const (Real.sqrt_pos.mpr ha)
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop T] with u hu
    exact (hint u hu).symm
  have hM0 : Tendsto M atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => a / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcomp : Tendsto (fun t : ℝ => Real.sqrt (a / t)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h0
    simpa [M] using hcomp
  exact ⟨hMd, hphi, hphi0, hint, hdiv, hM0⟩

end YMMassGap.QuantumRigidity.ReciprocalRigidity
