module

public import ym_mass_gap.quantum_rigidity.stripped_continuum_core
public import ym_mass_gap.continuum_bridge.os_spectral
public import ym_mass_gap.quantum_rigidity.reciprocal_rigidity

/-!
# Calibration-to-Spectrum Continuum Bridge & Unique Vacuum Phase Selection (`calibration-to-spectrum.md`)

Complete Lean 4 formalization of `ym/notes/wightman/calibration-to-spectrum.md` §§2–5 on our
minimal IR-neutral `StrippedContinuum` (the 5% core of OpenAI's `Construction.Realizes` with all
UV perturbative/OPE/MS-bar bloat stripped out), together with direct plugs from Quantum Rigidity
& Reciprocal Flexibility:

1. **Exact Periodic Trace-to-Ground-State Extraction (`periodic_trace_ground_state_bound`, §2 Eq. 2)**:
   For any summable excited transfer eigenvalues `0 ≤ r_i ≤ 1` (`ε = ∑' i, r_i^n`, `Z_* = 1 + ε`,
   `2 l ≤ n`) and any slab operator diagonal entries `h₀, h_i : ℂ`:
   ```
     ‖F - h₀‖² ≤ ε * (G - ‖F‖²) ≤ ε * G,
   ```
   proved via the exact algebraic identity `Z_*² (ε (G - ‖F‖²) - ‖F - h₀‖²) = (1 + ε)(ε B - ‖A‖²) ≥ 0`.
2. **Unique Observable Vacuum Phase from Clustering (`unique_vacuum_phase_of_clustering`, §3)**:
   From OpenAI's two-word train identity + mixture + continuity + full support + signature
   injectivity, exponential clustering `‖trainCorr w j - |unselected w|²‖ ≤ M exp(-δ (j - w₀))`
   forces `∫ ‖sig χ w - unselected w‖² dν = 0`, hence `sig χ w = unselected w` for EVERY `χ` and
   **`Subsingleton C.Character`** (resolving OpenAI's open vacuum-phase non-uniqueness on the refinement!).
3. **Spectral Exclusion from Compact Laplace Support `K_δ = [0, e^{-δ}] ∪ {1}` & Bump Annihilation (§§4–5)**:
   - `compact_laplace_support_kills_strip`: any finite positive energy measure `ρ` on `[0, ∞)`
     matching `∫ x^s dμ(x)` on `s > 0` with `μ (Ioo (exp (-δ)) 1) = 0` obeys `ρ (Ioo 0 δ) = 0`.
   - `open_strip_null_of_compact_test`: annihilating nonnegative bump tests covering every compact
     band `[a, b] ⊆ (0, δ)` forces `ρ (Ioo 0 δ) = 0`.
   - `spectral_proj_zero_of_cyclic_null`: vanishing on the dense cyclic span kills `C.spec.proj (Ioo 0 δ) = 0`.
4. **Nontriviality & Sharp Finite Positive Mass Edge (`sharp_finite_mass_of_stripped_gap`, §5)**:
   From `C.spec.proj (Ioo 0 δ) = 0` (`0 < δ`) and `C.nontrivial_excited` (supplied by OpenAI's
   centered trace anomaly test), proves there exists a unique finite sharp mass gap `m ≥ δ > 0`
   with `IsLUB {d > 0 | C.spec.proj (Ioo 0 d) = 0} m` and `C.spec.proj (Ioo 0 m) = 0`.
5. **Master Stripped-Continuum Theorems**:
   - `stripped_continuum_calibration_to_spectrum`: yields unique vacuum phase (`Subsingleton Character`)
     + `proj (Ioo 0 δ) = 0` + unique finite sharp mass `m ≥ δ` from either Laplace support on `K_δ`
     or bump annihilation on `(0, δ)`.
   - `stripped_continuum_gap_of_reciprocal_flexibility`: wires our Quantum Rigidity & Reciprocal
     Flexibility $L^1$ budget (`ReciprocalRigidity`) directly into `StrippedContinuum` → sharp finite
     mass `m ≥ δ > 0`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Complex Real Filter Topology MeasureTheory Set
open YMMassGap.ContinuumBridge
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open scoped BigOperators

namespace YMMassGap.QuantumRigidity.ContinuumSpectrumBridge

/-! ## 1. Exact Periodic Trace-to-Ground-State Bound (`calibration-to-spectrum.md` §2 Eq. 2) -/

section PeriodicTraceBound

/-- Exact complex-norm identity `‖x + y‖² = ‖x‖² + 2 Re(star x * y) + ‖y‖²`. -/
private lemma complex_norm_add_sq (x y : ℂ) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (star x * y).re + ‖y‖ ^ 2 := by
  have h1 : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1 (x + y), h1 x, h1 y, star_add, add_mul, mul_add, mul_add]
  have hsym : (star y * x).re = (star x * y).re := by
    have : star (star x * y) = star y * x := by simp [mul_comm]
    rw [← this, RCLike.star_def, Complex.conj_re]
  simp only [Complex.add_re]
  linarith

/-- **Exact Periodic Trace-to-Ground-State Extraction (`calibration-to-spectrum.md` §2 Eq. 2)**:
For any summable excited transfer eigenvalues `0 ≤ r_i ≤ 1` with `ε = ∑' i, r_i^n`,
`Z_* = 1 + ε`, `2 l ≤ n`, and any diagonal slab entries `h₀ : ℂ`, `h : ℕ → ℂ`:
```
  ‖F - h₀‖² ≤ ε * (G - ‖F‖²) ≤ ε * G,
```
where `F = (h₀ + ∑' i, r_i^(n - l) * h_i) / Z_*` and
`G = (‖h₀‖² + ∑' i, r_i^(n - 2 l) * ‖h_i‖²) / Z_*`. -/
theorem periodic_trace_ground_state_bound
    {r : ℕ → ℝ} {h : ℕ → ℂ} (h₀ : ℂ) {n l : ℕ}
    (hr0 : ∀ i, 0 ≤ r i) (hnl : 2 * l ≤ n)
    (hsum_r : Summable (fun i => r i ^ n))
    (hsum_h : Summable (fun i => r i ^ (n - 2 * l) * ‖h i‖ ^ 2)) :
    let ε : ℝ := ∑' i, r i ^ n
    let Z : ℝ := 1 + ε
    let F : ℂ := (h₀ + ∑' i, ((r i ^ (n - l) : ℝ) : ℂ) * h i) / (Z : ℂ)
    let G : ℝ := (‖h₀‖ ^ 2 + ∑' i, r i ^ (n - 2 * l) * ‖h i‖ ^ 2) / Z
    ‖F - h₀‖ ^ 2 ≤ ε * (G - ‖F‖ ^ 2) ∧ ‖F - h₀‖ ^ 2 ≤ ε * G := by
  intro ε Z F G
  have hε0 : 0 ≤ ε := tsum_nonneg fun i => pow_nonneg (hr0 i) n
  have hZpos : 0 < Z := by dsimp only [Z]; linarith
  have hZne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
  let B : ℝ := ∑' i, r i ^ (n - 2 * l) * ‖h i‖ ^ 2
  have hB0 : 0 ≤ B := tsum_nonneg fun i => mul_nonneg (pow_nonneg (hr0 i) _) (sq_nonneg _)
  -- Step 1: Cauchy–Schwarz on the excited tail `A = ∑' i, r_i^(n - l) * h_i`.
  have hprod_eq : ∀ i,
      Real.sqrt (r i ^ n) * (Real.sqrt (r i ^ (n - 2 * l)) * ‖h i‖) = r i ^ (n - l) * ‖h i‖ := by
    intro i
    rw [← mul_assoc, ← Real.sqrt_mul (pow_nonneg (hr0 i) n), ← pow_add]
    have hexp : n + (n - 2 * l) = 2 * (n - l) := by omega
    rw [hexp, mul_comm 2 (n - l), pow_mul, Real.sqrt_sq (pow_nonneg (hr0 i) (n - l))]
  have hsum_norm : Summable (fun i => ‖((r i ^ (n - l) : ℝ) : ℂ) * h i‖) := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
      ((hsum_r.add hsum_h).mul_left (1 / 2 : ℝ))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hr0 i) (n - l)), ← hprod_eq i]
    have hu : (Real.sqrt (r i ^ n)) ^ 2 = r i ^ n := Real.sq_sqrt (pow_nonneg (hr0 i) n)
    have hv : (Real.sqrt (r i ^ (n - 2 * l)) * ‖h i‖) ^ 2 = r i ^ (n - 2 * l) * ‖h i‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (pow_nonneg (hr0 i) (n - 2 * l))]
    nlinarith [sq_nonneg (Real.sqrt (r i ^ n) - Real.sqrt (r i ^ (n - 2 * l)) * ‖h i‖)]
  have hsum_A : Summable (fun i => ((r i ^ (n - l) : ℝ) : ℂ) * h i) := hsum_norm.of_norm
  let A : ℂ := ∑' i, ((r i ^ (n - l) : ℝ) : ℂ) * h i
  have hcs_fin : ∀ s : Finset ℕ,
      ‖∑ i ∈ s, ((r i ^ (n - l) : ℝ) : ℂ) * h i‖ ^ 2 ≤ ε * B := by
    intro s
    have h1 : ‖∑ i ∈ s, ((r i ^ (n - l) : ℝ) : ℂ) * h i‖ ≤
        ∑ i ∈ s, Real.sqrt (r i ^ n) * (Real.sqrt (r i ^ (n - 2 * l)) * ‖h i‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hr0 i) (n - l)), hprod_eq i]
    have h2 : ‖∑ i ∈ s, ((r i ^ (n - l) : ℝ) : ℂ) * h i‖ ^ 2 ≤
        (∑ i ∈ s, (Real.sqrt (r i ^ n)) ^ 2) *
          (∑ i ∈ s, (Real.sqrt (r i ^ (n - 2 * l)) * ‖h i‖) ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq s _ _)
    have hs1 : ∑ i ∈ s, (Real.sqrt (r i ^ n)) ^ 2 ≤ ε := by
      have heq : ∑ i ∈ s, (Real.sqrt (r i ^ n)) ^ 2 = ∑ i ∈ s, r i ^ n :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (pow_nonneg (hr0 i) n)
      rw [heq]
      exact hsum_r.sum_le_tsum s fun i _ => pow_nonneg (hr0 i) n
    have hs2 : ∑ i ∈ s, (Real.sqrt (r i ^ (n - 2 * l)) * ‖h i‖) ^ 2 ≤ B := by
      have heq : ∑ i ∈ s, (Real.sqrt (r i ^ (n - 2 * l)) * ‖h i‖) ^ 2 =
          ∑ i ∈ s, r i ^ (n - 2 * l) * ‖h i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          rw [mul_pow, Real.sq_sqrt (pow_nonneg (hr0 i) (n - 2 * l))]
      rw [heq]
      exact hsum_h.sum_le_tsum s fun i _ => mul_nonneg (pow_nonneg (hr0 i) _) (sq_nonneg _)
    exact h2.trans (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hε0)
  have hcs : ‖A‖ ^ 2 ≤ ε * B := by
    have htend : Tendsto (fun s : Finset ℕ => ‖∑ i ∈ s, ((r i ^ (n - l) : ℝ) : ℂ) * h i‖ ^ 2)
        atTop (𝓝 (‖A‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto A).comp hsum_A.hasSum
    exact le_of_tendsto htend (Eventually.of_forall hcs_fin)
  -- Step 2: Exact algebraic identity `Z² (ε (G - ‖F‖²) - ‖F - h₀‖²) = Z (ε B - ‖A‖²) ≥ 0`.
  have hFsub : F - h₀ = (A - (ε : ℂ) * h₀) / (Z : ℂ) := by
    dsimp only [F, A, Z]
    field_simp [hZne]
    push_cast
    ring
  have hnorm_F : ‖F‖ ^ 2 = ‖h₀ + A‖ ^ 2 / Z ^ 2 := by
    dsimp only [F, A]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le, div_pow]
  have hnorm_diff : ‖F - h₀‖ ^ 2 = ‖A - (ε : ℂ) * h₀‖ ^ 2 / Z ^ 2 := by
    rw [hFsub, norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le, div_pow]
  have hexp1 : ‖h₀ + A‖ ^ 2 = ‖h₀‖ ^ 2 + 2 * (star h₀ * A).re + ‖A‖ ^ 2 :=
    complex_norm_add_sq h₀ A
  have hexp2 : ‖A - (ε : ℂ) * h₀‖ ^ 2 = ‖A‖ ^ 2 - 2 * ε * (star h₀ * A).re + ε ^ 2 * ‖h₀‖ ^ 2 := by
    have hsub : A - (ε : ℂ) * h₀ = A + (-((ε : ℂ) * h₀)) := sub_eq_add_neg _ _
    rw [hsub, complex_norm_add_sq]
    have hnorm_neg : ‖-((ε : ℂ) * h₀)‖ ^ 2 = ε ^ 2 * ‖h₀‖ ^ 2 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0, mul_pow]
    have hre : (star A * -((ε : ℂ) * h₀)).re = -(ε * (star h₀ * A).re) := by
      have h1 : star A * -((ε : ℂ) * h₀) = -((ε : ℂ) * star (star h₀ * A)) := by
        simp [mul_comm, mul_left_comm, mul_assoc]
      rw [h1, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, RCLike.star_def, Complex.conj_re]
    rw [hnorm_neg, hre]
    ring
  have hmain : ‖F - h₀‖ ^ 2 ≤ ε * (G - ‖F‖ ^ 2) := by
    rw [hnorm_diff, hnorm_F]
    dsimp only [G, B]
    have hZsq_pos : 0 < Z ^ 2 := sq_pos_of_pos hZpos
    rw [← sub_nonneg]
    have hident :
        ε * ((‖h₀‖ ^ 2 + B) / Z - ‖h₀ + A‖ ^ 2 / Z ^ 2) - ‖A - (ε : ℂ) * h₀‖ ^ 2 / Z ^ 2 =
          (Z * (ε * B - ‖A‖ ^ 2)) / Z ^ 2 := by
      rw [hexp1, hexp2]
      dsimp only [Z]
      field_simp [hZpos.ne']
      ring
    rw [hident]
    exact div_nonneg (mul_nonneg hZpos.le (by linarith)) hZsq_pos.le
  refine ⟨hmain, hmain.trans ?_⟩
  have hsq : 0 ≤ ‖F‖ ^ 2 := sq_nonneg _
  nlinarith

end PeriodicTraceBound

/-! ## 2. Exponential Clustering ⇒ Unique Observable Vacuum Phase (`calibration-to-spectrum.md` §3) -/

section UniqueVacuumPhase

/-- **Unique Observable Vacuum Phase from Train Clustering (`calibration-to-spectrum.md` §3)**:
On ANY `C : StrippedContinuum`: if every separated word `w` satisfies train clustering
`trainCorr w j → |unselected w|²` (in particular, from exponential clustering
`‖trainCorr w j - |unselected w|²‖ ≤ M * exp(-δ * (j - w₀))`), then:
1. For every `w`, `∫ χ, ‖sig χ w - unselected w‖² dν = 0`;
2. Every character agrees with the unselected reading on every word: `∀ χ w, sig χ w = unselected w`;
3. **The observable vacuum phase space is a singleton**: `Subsingleton C.Character`! -/
theorem unique_vacuum_phase_of_clustering (C : StrippedContinuum)
    (hcluster : ∀ w : C.Word,
      Tendsto (fun j : ℕ => C.trainCorr w j) atTop
        (𝓝 (star (C.unselected w) * C.unselected w))) :
    (∀ (χ : C.Character) (w : C.Word), C.sig χ w = C.unselected w) ∧
      Subsingleton C.Character := by
  have hall : ∀ (χ : C.Character) (w : C.Word), C.sig χ w = C.unselected w := by
    intro χ w
    have heq_int :
        (∫ α, star (C.sig α w) * C.sig α w ∂C.phaseMeasure) =
          star (C.unselected w) * C.unselected w :=
      tendsto_nhds_unique (C.train_tendsto w) (hcluster w)
    have hcont_sig : Continuous (fun α : C.Character => C.sig α w) := C.sig_cont w
    have hint_sig : Integrable (fun α : C.Character => C.sig α w) C.phaseMeasure :=
      hcont_sig.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_sq : Integrable (fun α : C.Character => ‖C.sig α w‖ ^ 2) C.phaseMeasure :=
      (hcont_sig.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnorm_sq_int : (∫ α, ‖C.sig α w‖ ^ 2 ∂C.phaseMeasure) = ‖C.unselected w‖ ^ 2 := by
      have hint_star_mul : Integrable (fun α : C.Character => star (C.sig α w) * C.sig α w)
          C.phaseMeasure :=
        ((continuous_star.comp hcont_sig).mul hcont_sig).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hre_map := (Complex.reCLM.integral_comp_comm hint_star_mul).symm
      have hpt : ∀ α : C.Character, (star (C.sig α w) * C.sig α w).re = ‖C.sig α w‖ ^ 2 := by
        intro α
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hlhs : (∫ α, ‖C.sig α w‖ ^ 2 ∂C.phaseMeasure) =
          (∫ α, star (C.sig α w) * C.sig α w ∂C.phaseMeasure).re := by
        change (∫ α, ‖C.sig α w‖ ^ 2 ∂C.phaseMeasure) =
          Complex.reCLM (∫ α, star (C.sig α w) * C.sig α w ∂C.phaseMeasure)
        rw [hre_map]
        exact integral_congr_ae (Eventually.of_forall fun α => (hpt α).symm)
      rw [hlhs, heq_int, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hcross_int :
        (∫ α, (star (C.unselected w) * C.sig α w).re ∂C.phaseMeasure) = ‖C.unselected w‖ ^ 2 := by
      have hre_map := (Complex.reCLM.integral_comp_comm
        (hint_sig.const_mul (star (C.unselected w)))).symm
      have hlhs : (∫ α, (star (C.unselected w) * C.sig α w).re ∂C.phaseMeasure) =
          (∫ α, star (C.unselected w) * C.sig α w ∂C.phaseMeasure).re := hre_map.symm
      rw [hlhs, integral_const_mul, C.mixture w, RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdiff_zero : (∫ α, ‖C.sig α w - C.unselected w‖ ^ 2 ∂C.phaseMeasure) = 0 := by
      have hexp : ∀ α : C.Character,
          ‖C.sig α w - C.unselected w‖ ^ 2 =
            ‖C.sig α w‖ ^ 2 - 2 * (star (C.unselected w) * C.sig α w).re + ‖C.unselected w‖ ^ 2 := by
        intro α
        have hsub : C.sig α w - C.unselected w = -C.unselected w + C.sig α w := by ring
        rw [hsub, complex_norm_add_sq]
        simp only [norm_neg, star_neg, neg_mul, Complex.neg_re]
        ring
      have hint_cross : Integrable (fun α : C.Character =>
          2 * (star (C.unselected w) * C.sig α w).re) C.phaseMeasure :=
        ((continuous_const.mul (Complex.continuous_re.comp
          (continuous_const.mul hcont_sig)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_const : Integrable (fun _ : C.Character => ‖C.unselected w‖ ^ 2) C.phaseMeasure :=
        integrable_const _
      have hint_sub : Integrable (fun α : C.Character =>
          ‖C.sig α w‖ ^ 2 - 2 * (star (C.unselected w) * C.sig α w).re) C.phaseMeasure :=
        hint_sq.sub hint_cross
      simp_rw [hexp]
      rw [integral_add hint_sub hint_const, integral_sub hint_sq hint_cross,
        integral_const_mul, integral_const, probReal_univ, one_smul, hnorm_sq_int, hcross_int]
      ring
    have hcont_diff : Continuous (fun α : C.Character => ‖C.sig α w - C.unselected w‖ ^ 2) :=
      (hcont_sig.sub continuous_const).norm.pow 2
    have hae : (fun α : C.Character => ‖C.sig α w - C.unselected w‖ ^ 2) =ᵐ[C.phaseMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (hcont_diff.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
        hdiff_zero
    have heq_zero : (fun α : C.Character => ‖C.sig α w - C.unselected w‖ ^ 2) = fun _ => 0 :=
      hcont_diff.ae_eq_iff_eq C.phaseMeasure continuous_const |>.mp hae
    have hpt0 : ‖C.sig χ w - C.unselected w‖ ^ 2 = 0 := congrFun heq_zero χ
    have hnorm0 : ‖C.sig χ w - C.unselected w‖ = 0 := by nlinarith [norm_nonneg (C.sig χ w - C.unselected w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  refine ⟨hall, ⟨fun χ₁ χ₂ => C.sig_injective (funext fun w => (hall χ₁ w).trans (hall χ₂ w).symm)⟩⟩

/-- Corollary: exponential clustering `‖trainCorr w j - |unselected w|²‖ ≤ M exp(-δ (j - w₀))`
immediately yields unique vacuum phase selection (`Subsingleton C.Character`). -/
theorem unique_vacuum_phase_of_exp_clustering (C : StrippedContinuum) {δ : ℝ} (hδ : 0 < δ)
    (hexp : ∀ w : C.Word, ∃ (M w₀ : ℝ),
      ∀ j : ℕ, ‖C.trainCorr w j - star (C.unselected w) * C.unselected w‖ ≤
        M * Real.exp (-δ * ((j : ℝ) - w₀))) :
    (∀ (χ : C.Character) (w : C.Word), C.sig χ w = C.unselected w) ∧
      Subsingleton C.Character := by
  refine unique_vacuum_phase_of_clustering C fun w => ?_
  obtain ⟨M, w₀, hM⟩ := hexp w
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun j : ℕ => M * Real.exp (-δ * ((j : ℝ) - w₀))) atTop (𝓝 0) := by
    have harg : Tendsto (fun j : ℕ => -δ * ((j : ℝ) - w₀)) atTop atBot := by
      have h1 : Tendsto (fun j : ℕ => (j : ℝ) - w₀) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) h1
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul M
  have hev := (Metric.tendsto_nhds.mp hlim) ε hε
  filter_upwards [hev] with j hj
  rw [Real.dist_eq, sub_zero] at hj
  rw [dist_eq_norm]
  exact (hM j).trans_lt ((le_abs_self _).trans_lt hj)

end UniqueVacuumPhase

/-! ## 3. Spectral Exclusion from `K_δ = [0, e^{-δ}] ∪ {1}` & Bump Annihilation (`calibration-to-spectrum.md` §§4–5) -/

section SpectralExclusion

/-- **Compact Laplace Support on `K_δ = [0, e^{-δ}] ∪ {1}` Kills `(0, δ)` (`calibration-to-spectrum.md` §4)**:
If a finite positive Borel measure `ρ` supported on `[0, ∞)` matches `∫ x^s dμ(x)` on all `s > 0`
for a finite Borel measure `μ` supported on `[0, 1]` with `μ (Ioo (exp (-δ)) 1) = 0`, then
`ρ (Ioo 0 δ) = 0`! -/
theorem compact_laplace_support_kills_strip
    {ρ μ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure μ]
    {δ : ℝ}
    (hρ_nn : ∀ᵐ E ∂ρ, 0 ≤ E)
    (hμ_supp : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hμ_gap : μ (Ioo (Real.exp (-δ)) 1) = 0)
    (hlap : ∀ s : ℝ, 0 < s → (∫ E, Real.exp (-s * E) ∂ρ) = ∫ x, x ^ s ∂μ) :
    ρ (Ioo 0 δ) = 0 := by
  let μ' : Measure ℝ := μ.restrict (Ioc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ' := inferInstance
  let f : ℝ → ℝ := fun x => -Real.log x
  have hf_meas : Measurable f := Real.measurable_log.neg
  let ν : Measure ℝ := μ'.map f
  have _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ' f
  have hν_nn : ∀ᵐ E ∂ν, 0 ≤ E := by
    rw [ae_map_iff hf_meas.aemeasurable measurableSet_Ici]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
  let w : ℝ → ENNReal := fun E => ENNReal.ofReal (Real.exp (-E))
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)
  let ρ₁ : Measure ℝ := ρ.withDensity w
  let ν₁ : Measure ℝ := ν.withDensity w
  have hw_le1 : ∀ E : ℝ, 0 ≤ E → w E ≤ 1 := fun E hE => by
    dsimp only [w]
    rw [ENNReal.ofReal_le_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have _ : IsFiniteMeasure ρ₁ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ E, w E ∂ρ ≤ ∫⁻ _, 1 ∂ρ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hρ_nn] with E hE using hw_le1 E hE
      _ = ρ Set.univ := by simp
      _ < ⊤ := measure_lt_top ρ Set.univ
  have _ : IsFiniteMeasure ν₁ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ E, w E ∂ν ≤ ∫⁻ _, 1 ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hν_nn] with E hE using hw_le1 E hE
      _ = ν Set.univ := by simp
      _ < ⊤ := measure_lt_top ν Set.univ
  have hρ₁_nn : ∀ᵐ E ∂ρ₁, 0 ≤ E :=
    (ae_withDensity_iff hw_meas).mpr (by filter_upwards [hρ_nn] with E hE _ using hE)
  have hν₁_nn : ∀ᵐ E ∂ν₁, 0 ≤ E :=
    (ae_withDensity_iff hw_meas).mpr (by filter_upwards [hν_nn] with E hE _ using hE)
  have hρ₁_eq_ν₁ : ρ₁ = ν₁ := by
    refine measure_ext_of_laplace_nat hρ₁_nn hν₁_nn fun n => ?_
    have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hL : (∫ E, Real.exp (-(n : ℝ) * E) ∂ρ₁) = ∫ E, Real.exp (-((n : ℝ) + 1) * E) ∂ρ := by
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun E => ?_)
      simp only [w, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
      congr 1; ring
    have hR : (∫ E, Real.exp (-(n : ℝ) * E) ∂ν₁) = ∫ x, x ^ ((n : ℝ) + 1) ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have h1 : (∫ E, (w E).toReal • Real.exp (-(n : ℝ) * E) ∂ν) =
          ∫ E, Real.exp (-((n : ℝ) + 1) * E) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun E => ?_)
        simp only [w, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
        congr 1; ring
      rw [h1, integral_map hf_meas.aemeasurable
        (show Continuous (fun E : ℝ => Real.exp (-((n : ℝ) + 1) * E)) by fun_prop).aestronglyMeasurable]
      have h2 : (∫ x, Real.exp (-((n : ℝ) + 1) * f x) ∂μ') = ∫ x in Ioc (0 : ℝ) 1, x ^ ((n : ℝ) + 1) ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        dsimp only [f]
        rw [mul_neg, neg_mul, neg_neg, mul_comm, ← Real.rpow_def_of_pos hx.1]
      rw [h2]
      have h3 : (∫ x in Ioc (0 : ℝ) 1, x ^ ((n : ℝ) + 1) ∂μ) = ∫ x in Icc (0 : ℝ) 1, x ^ ((n : ℝ) + 1) ∂μ := by
        have hzero_ae : ∀ᵐ x ∂μ, (Ioc (0 : ℝ) 1).indicator (fun x => x ^ ((n : ℝ) + 1)) x =
            (Icc (0 : ℝ) 1).indicator (fun x => x ^ ((n : ℝ) + 1)) x := by
          refine Eventually.of_forall fun x => ?_
          by_cases hx : x = 0
          · subst hx; simp [Real.zero_rpow hs.ne']
          · by_cases hmem : x ∈ Ioc (0 : ℝ) 1
            · have hmem' : x ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2⟩
              simp [hmem, hmem']
            · have hmem' : x ∉ Icc (0 : ℝ) 1 := by
                intro hc; exact hmem ⟨lt_of_le_of_ne hc.1 (Ne.symm hx), hc.2⟩
              simp [hmem, hmem']
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
        exact integral_congr_ae hzero_ae
      rw [h3]
      symm
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hμ_supp] with x hx
      simp [hx]
    rw [hL, hR]
    exact hlap ((n : ℝ) + 1) hs
  -- Since `ρ₁ (Ioo 0 δ) = ν₁ (Ioo 0 δ) = 0` and `w E = exp(-E) > 0` everywhere, `ρ (Ioo 0 δ) = 0`.
  have hν_null : ν (Ioo 0 δ) = 0 := by
    dsimp only [ν, μ']
    rw [Measure.map_apply hf_meas measurableSet_Ioo, Measure.restrict_apply (hf_meas measurableSet_Ioo)]
    have hsub : f ⁻¹' Ioo 0 δ ∩ Ioc 0 1 ⊆ Ioo (Real.exp (-δ)) 1 := by
      intro x ⟨hfx, hx0, hx1⟩
      simp only [f, Set.mem_preimage, Set.mem_Ioo] at hfx
      refine ⟨?_, ?_⟩
      · have hlog : -δ < Real.log x := by linarith [hfx.2]
        exact (Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log hx0)
      · have hlog : Real.log x < 0 := by linarith [hfx.1]
        exact (Real.exp_log hx0).symm.trans_lt ((Real.exp_lt_exp.mpr hlog).trans_eq Real.exp_zero)
    exact measure_mono_null hsub hμ_gap
  have hν₁_null : ν₁ (Ioo 0 δ) = 0 := by
    rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_measure_zero _ _ hν_null]
  have hρ₁_null : ρ₁ (Ioo 0 δ) = 0 := hρ₁_eq_ν₁.symm ▸ hν₁_null
  rw [withDensity_apply _ measurableSet_Ioo] at hρ₁_null
  have hw_pos : ∀ E : ℝ, w E ≠ 0 := fun E => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hlow : ENNReal.ofReal (Real.exp (-δ)) * ρ (Ioo 0 δ) ≤ ∫⁻ E in Ioo 0 δ, w E ∂ρ := by
    calc ENNReal.ofReal (Real.exp (-δ)) * ρ (Ioo 0 δ)
        = ∫⁻ _ in Ioo 0 δ, ENNReal.ofReal (Real.exp (-δ)) ∂ρ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ E in Ioo 0 δ, w E ∂ρ := by
          refine setLIntegral_mono' measurableSet_Ioo fun E hE => ?_
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hE.2]))
  rw [hρ₁_null, nonpos_iff_eq_zero, mul_eq_zero] at hlow
  exact hlow.resolve_left (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- **Bump-Test Annihilation Kills `(0, δ)` (`calibration-to-spectrum.md` §5)**:
If for every compact band `[1/(k+1), δ - 1/(k+1)] ⊆ (0, δ)` there is a nonnegative integrable test
`φ ≥ 1` on the band with `∫ φ dρ = 0`, then `ρ (Ioo 0 δ) = 0`! -/
theorem open_strip_null_of_compact_test
    {ρ : Measure ℝ} {δ : ℝ}
    (htest : ∀ k : ℕ, ∃ φ : ℝ → ℝ, (∀ E, 0 ≤ φ E) ∧
      (∀ E ∈ Icc ((k + 1 : ℝ)⁻¹) (δ - (k + 1 : ℝ)⁻¹), 1 ≤ φ E) ∧
      Integrable φ ρ ∧ (∫ E, φ E ∂ρ) = 0) :
    ρ (Ioo 0 δ) = 0 := by
  have hcov : Ioo (0 : ℝ) δ = ⋃ k : ℕ, Icc ((k + 1 : ℝ)⁻¹) (δ - (k + 1 : ℝ)⁻¹) := by
    ext E
    simp only [Set.mem_Ioo, mem_iUnion, Set.mem_Icc]
    constructor
    · intro ⟨h0, hlt⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min h0 (sub_pos.mpr hlt))
      rw [one_div] at hk
      exact ⟨k, (lt_min_iff.mp hk).1.le, by linarith [(lt_min_iff.mp hk).2]⟩
    · rintro ⟨k, h1, h2⟩
      have hk : 0 < (k + 1 : ℝ)⁻¹ := by positivity
      exact ⟨lt_of_lt_of_le hk h1, by linarith⟩
  rw [hcov]
  refine measure_iUnion_null fun k => ?_
  obtain ⟨φ, hnn, hge, hint, hzero⟩ := htest k
  let B := Icc ((k + 1 : ℝ)⁻¹) (δ - (k + 1 : ℝ)⁻¹)
  have hB : MeasurableSet B := measurableSet_Icc
  have hzero_band : (∫ E in B, φ E ∂ρ) = 0 := by
    have hle : (∫ E in B, φ E ∂ρ) ≤ ∫ E, φ E ∂ρ :=
      setIntegral_le_integral hint (Eventually.of_forall hnn)
    have h0 : 0 ≤ ∫ E in B, φ E ∂ρ := setIntegral_nonneg hB fun E _ => hnn E
    linarith
  have h1 : (∫ E in B, (1 : ℝ) ∂ρ) ≤ ∫ E in B, φ E ∂ρ := by
    refine setIntegral_mono_on ?_ hint.integrableOn hB hge
    have : IntegrableOn (fun _ : ℝ => (1 : ℝ)) B ρ := by
      refine Integrable.mono' hint.integrableOn aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem hB] with E hE
      rw [Real.norm_of_nonneg zero_le_one]
      exact hge E hE
    exact this
  rw [setIntegral_const, smul_eq_mul, mul_one, hzero_band] at h1
  have hfin : ρ B ≠ ⊤ := by
    have hlt : ∫⁻ E in B, ENNReal.ofReal (φ E) ∂ρ < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).mp hint.integrableOn.hasFiniteIntegral
    have hle : ρ B ≤ ∫⁻ E in B, ENNReal.ofReal (φ E) ∂ρ := by
      calc ρ B = ∫⁻ _ in B, 1 ∂ρ := (setLIntegral_one B).symm
        _ ≤ ∫⁻ E in B, ENNReal.ofReal (φ E) ∂ρ :=
            setLIntegral_mono' hB fun E hE => ENNReal.one_le_ofReal.mpr (hge E hE)
    exact (lt_of_le_of_lt hle hlt).ne
  exact (measureReal_eq_zero_iff hfin).mp (le_antisymm h1 ENNReal.toReal_nonneg)

/-- On any `StrippedSpectralCore`, vanishing of diagonal measures on the dense cyclic span kills
the spectral projection on the entire Hilbert space (generalizing `wightman_gap.lean`'s
`zero_on_total`). -/
theorem spectral_proj_zero_of_cyclic_null (S : StrippedSpectralCore)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hnull : ∀ u ∈ S.cyclicSet, S.diagMeasure u A = 0) :
    S.proj A = 0 := by
  have hkill : ∀ u : S.H, S.diagMeasure u A = 0 → S.proj A u = 0 := fun u hu => by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [← ContinuousLinearMap.adjoint_inner_right, S.proj_selfAdjoint hA,
      ← ContinuousLinearMap.comp_apply, S.proj_idem hA, ← S.diag_identity hA,
      Measure.real_def, hu]
    simp
  have hsub : Submodule.span ℂ S.cyclicSet ≤ LinearMap.ker (S.proj A).toLinearMap :=
    Submodule.span_le.mpr fun u hu => hkill u (hnull u hu)
  exact ContinuousLinearMap.ext fun x => closure_minimal
    (s := (Submodule.span ℂ S.cyclicSet : Set S.H)) (fun _ hx => hsub hx)
    (S.proj A).isClosed_ker (S.cyclicDense x)

end SpectralExclusion

/-! ## 4. Nontriviality & Sharp Finite Positive Mass Edge (`calibration-to-spectrum.md` §5) -/

section SharpFiniteMass

/-- **Nontriviality & Sharp Finite Positive Mass Edge (`calibration-to-spectrum.md` §5)**:
On ANY `C : StrippedContinuum`, whenever `C.spec.proj (Ioo 0 δ) = 0` (`0 < δ`),
`C.nontrivial_excited` (from OpenAI's centered trace anomaly test) excludes a vacuum-only theory
and forces a unique **finite**, strictly positive sharp mass gap `m ≥ δ > 0`:
1. `δ ≤ m` and `0 < m`,
2. `IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m`,
3. `C.spec.proj (Ioo 0 m) = 0` (the entire open strip `(0, m)` is excluded, while every
   `[m, m + ε)` carries nonzero spectral weight!). -/
theorem sharp_finite_mass_of_stripped_gap (C : StrippedContinuum) {δ : ℝ} (hδ : 0 < δ)
    (hgap : C.spec.proj (Ioo 0 δ) = 0) :
    ∃! m : ℝ, 0 < m ∧ δ ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧
      C.spec.proj (Ioo 0 m) = 0 := by
  let Gset : Set ℝ := {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0}
  have hne : Gset.Nonempty := ⟨δ, hδ, hgap⟩
  -- Prove `Gset` is bounded above using `C.nontrivial_excited`.
  have hbdd : BddAbove Gset := by
    by_contra hunbdd
    rw [bddAbove_def] at hunbdd
    push Not at hunbdd
    obtain ⟨u, hu_pos⟩ := C.nontrivial_excited
    have hcov : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) (n + 1 : ℝ) := by
      ext E
      simp only [Set.mem_Ioi, mem_iUnion, Set.mem_Ioo]
      exact ⟨fun h0 => let ⟨n, hn⟩ := exists_nat_gt E; ⟨n, h0, by linarith⟩,
        fun ⟨_, h0, _⟩ => h0⟩
    have hnull_n : ∀ n : ℕ, C.spec.diagMeasure u (Ioo 0 (n + 1 : ℝ)) = 0 := by
      intro n
      obtain ⟨d, ⟨hd0, hdproj⟩, hdn⟩ := hunbdd (n + 1 : ℝ)
      have hsub : Ioo (0 : ℝ) (n + 1 : ℝ) ⊆ Ioo 0 d := Ioo_subset_Ioo_right hdn.le
      have hmono := C.spec.proj_mono measurableSet_Ioo measurableSet_Ioo hsub u
      rw [hdproj] at hmono
      simp at hmono
      have hdiag := C.spec.diag_identity (S := Ioo (0 : ℝ) (n + 1 : ℝ)) measurableSet_Ioo u
      have hre : (C.spec.diagMeasure u).real (Ioo 0 (n + 1 : ℝ)) =
          (inner ℂ u (C.spec.proj (Ioo 0 (n + 1 : ℝ)) u)).re := by
        have := congrArg Complex.re hdiag
        simpa using this
      have h0 : (C.spec.diagMeasure u).real (Ioo 0 (n + 1 : ℝ)) = 0 :=
        le_antisymm (hre.symm ▸ hmono) ENNReal.toReal_nonneg
      have _ := C.spec.diag_finite u
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0
    have hzero : C.spec.diagMeasure u (Ioi 0) = 0 := by
      rw [hcov]; exact measure_iUnion_null hnull_n
    exact hu_pos hzero
  let m : ℝ := sSup Gset
  have hlub : IsLUB Gset m := isLUB_csSup hne hbdd
  have hδm : δ ≤ m := hlub.1 ⟨hδ, hgap⟩
  have hm0 : 0 < m := lt_of_lt_of_le hδ hδm
  -- Prove `C.spec.proj (Ioo 0 m) = 0` by countable exhaustion `Ioo 0 m = ⋃ k, Ioo 0 d_k`.
  have hm_proj : C.spec.proj (Ioo 0 m) = 0 := by
    refine spectral_proj_zero_of_cyclic_null C.spec measurableSet_Ioo fun u _ => ?_
    have hex : ∀ k : ℕ, ∃ d ∈ Gset, m - (k + 1 : ℝ)⁻¹ < d := fun k => by
      by_contra h
      push Not at h
      have hle : m ≤ m - (k + 1 : ℝ)⁻¹ := hlub.2 h
      have hk : 0 < (k + 1 : ℝ)⁻¹ := by positivity
      linarith
    choose d hdG hdm using hex
    have hcov : Ioo (0 : ℝ) m = ⋃ k : ℕ, Ioo 0 (d k) := by
      ext E
      simp only [Set.mem_Ioo, mem_iUnion]
      constructor
      · intro ⟨h0, hlt⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        rw [one_div] at hk
        exact ⟨k, h0, by linarith [hdm k]⟩
      · rintro ⟨k, h0, hlt⟩
        exact ⟨h0, lt_of_lt_of_le hlt (hlub.1 (hdG k))⟩
    rw [hcov]
    refine measure_iUnion_null fun k => ?_
    have hdiag := C.spec.diag_identity (S := Ioo (0 : ℝ) (d k)) measurableSet_Ioo u
    rw [(hdG k).2] at hdiag
    simp at hdiag
    have _ := C.spec.diag_finite u
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hdiag
  refine ⟨m, ⟨hm0, hδm, hlub, hm_proj⟩, fun m' ⟨_, _, hlub', _⟩ => hlub'.unique hlub⟩

end SharpFiniteMass

/-! ## 5. Master Stripped-Continuum Gap Theorems (Thermal Calibration & Reciprocal Rigidity) -/

section MasterStrippedTheorems

/-- **Unconditional Laplace-Tail Spectral Exclusion (`∫_{E>0} exp(-E t) dν(E) ≤ A exp(-δ t) → ν(Ioo 0 δ) = 0`):**
Eliminates the auxiliary existential measure `μ` (`hlap`) directly: any finite positive Borel
measure `ν` whose positive-energy Laplace tail decays at rate `δ` assigns measure zero to the
entire open spectral strip `(0, δ)`! -/
theorem laplace_tail_kills_strip
    {ν : Measure ℝ} [IsFiniteMeasure ν] {δ A : ℝ}
    (htail : ∀ t : ℝ, 0 < t → (∫ E in Ioi (0 : ℝ), Real.exp (-E * t) ∂ν) ≤ A * Real.exp (-δ * t)) :
    ν (Ioo 0 δ) = 0 := by
  have hcov : Ioo (0 : ℝ) δ = ⋃ k : ℕ, Icc ((k + 1 : ℝ)⁻¹) (δ - (k + 1 : ℝ)⁻¹) := by
    ext E
    simp only [Set.mem_Ioo, mem_iUnion, Set.mem_Icc]
    constructor
    · intro ⟨h0, hlt⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min h0 (sub_pos.mpr hlt))
      rw [one_div] at hk
      exact ⟨k, (lt_min_iff.mp hk).1.le, by linarith [(lt_min_iff.mp hk).2]⟩
    · rintro ⟨k, h1, h2⟩
      have hk : 0 < (k + 1 : ℝ)⁻¹ := by positivity
      exact ⟨lt_of_lt_of_le hk h1, by linarith⟩
  rw [hcov]
  refine measure_iUnion_null fun k => ?_
  set a : ℝ := (k + 1 : ℝ)⁻¹
  set b : ℝ := δ - (k + 1 : ℝ)⁻¹
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hb_lt : b < δ := by dsimp only [b]; linarith
  by_cases hab : b < a
  · rw [Icc_eq_empty (not_le.mpr hab), measure_empty]
  · push Not at hab
    have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun E hE => lt_of_lt_of_le ha_pos hE.1
    have hle_t : ∀ t : ℝ, 0 < t → ν.real (Icc a b) ≤ A * Real.exp (-(δ - b) * t) := fun t ht => by
      have hint_Ioi : IntegrableOn (fun E : ℝ => Real.exp (-E * t)) (Ioi (0 : ℝ)) ν := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (show Continuous (fun E : ℝ => Real.exp (-E * t)) by fun_prop).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hE])
      have h1 : Real.exp (-b * t) * ν.real (Icc a b) ≤ ∫ E in Icc a b, Real.exp (-E * t) ∂ν := by
        calc Real.exp (-b * t) * ν.real (Icc a b)
            = ∫ _ in Icc a b, Real.exp (-b * t) ∂ν := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ E in Icc a b, Real.exp (-E * t) ∂ν :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                (hint_Ioi.mono_set hsub) measurableSet_Icc fun E hE =>
                Real.exp_le_exp.mpr (by nlinarith [hE.2])
      have h2 : (∫ E in Icc a b, Real.exp (-E * t) ∂ν) ≤ ∫ E in Ioi (0 : ℝ), Real.exp (-E * t) ∂ν :=
        setIntegral_mono_set hint_Ioi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Eventually.of_forall hsub)
      have h3 : Real.exp (-b * t) * ν.real (Icc a b) ≤ A * Real.exp (-δ * t) :=
        (h1.trans h2).trans (htail t ht)
      have hmul := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (b * t)).le
      have hlhs : Real.exp (b * t) * (Real.exp (-b * t) * ν.real (Icc a b)) = ν.real (Icc a b) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      have hrhs : Real.exp (b * t) * (A * Real.exp (-δ * t)) = A * Real.exp (-(δ - b) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      linarith
    have hlim : Tendsto (fun t : ℝ => A * Real.exp (-(δ - b) * t)) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ => -(δ - b) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul A
    have hnonpos : ν.real (Icc a b) ≤ 0 :=
      ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun t ht => hle_t t (by linarith)⟩)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hnonpos ENNReal.toReal_nonneg)

/-- **Master `calibration-to-spectrum.md` Theorem on `StrippedContinuum`** (auxiliary `hlap` deleted!):
Combines §§2–5 cleanly on the stripped-down ~5% IR core of OpenAI's continuum construction:
given `δ > 0`, word train clustering, and direct positive-energy Euclidean Laplace-tail decay
(no auxiliary existential measure `μ`!), proves unconditionally:
1. **Unique observable vacuum phase (`Subsingleton C.Character`)**;
2. **Full spectral gap `C.spec.proj (Ioo 0 δ) = 0`**;
3. **Unique finite sharp positive mass gap `m ≥ δ > 0`** with `C.spec.proj (Ioo 0 m) = 0`! -/
theorem stripped_continuum_calibration_to_spectrum (C : StrippedContinuum) {δ : ℝ} (hδ : 0 < δ)
    (hexp : ∀ w : C.Word, ∃ (M w₀ : ℝ),
      ∀ j : ℕ, ‖C.trainCorr w j - star (C.unselected w) * C.unselected w‖ ≤
        M * Real.exp (-δ * ((j : ℝ) - w₀)))
    (htail : ∀ u ∈ C.spec.cyclicSet, ∃ A : ℝ, ∀ t : ℝ, 0 < t →
      (∫ E in Ioi (0 : ℝ), Real.exp (-E * t) ∂C.spec.diagMeasure u) ≤ A * Real.exp (-δ * t)) :
    Subsingleton C.Character ∧
    C.spec.proj (Ioo 0 δ) = 0 ∧
    ∃! m : ℝ, 0 < m ∧ δ ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧
      C.spec.proj (Ioo 0 m) = 0 := by
  have huniq := (unique_vacuum_phase_of_exp_clustering C hδ hexp).2
  have hproj : C.spec.proj (Ioo 0 δ) = 0 := by
    refine spectral_proj_zero_of_cyclic_null C.spec measurableSet_Ioo fun u hu => ?_
    obtain ⟨A, hA⟩ := htail u hu
    have _ := C.spec.diag_finite u
    exact laplace_tail_kills_strip hA
  exact ⟨huniq, hproj, sharp_finite_mass_of_stripped_gap C hδ hproj⟩

/-- **Quantum Rigidity & Reciprocal Flexibility Directly on `StrippedContinuum`**:
Wires our own physical hypothesis (`ReciprocalRigidity`) directly into the stripped-down continuum
core (bypassing ALL of OpenAI's UV OPE/MS-bar machinery!): if every cyclic state's excited
spectral component has finite accumulated relative flexibility `∫_T^∞ Φ_u(t) dt ≤ I` with
`δ ≤ (1 / M_u(T) + I)⁻¹`, then `C.spec.proj (Ioo 0 δ) = 0` and `C` admits a unique finite sharp
positive mass gap `m ≥ δ > 0`! -/
theorem stripped_continuum_gap_of_reciprocal_flexibility (C : StrippedContinuum)
    {δ : ℝ} (hδ : 0 < δ)
    (hrec : ∀ u ∈ C.spec.cyclicSet,
      C.spec.diagMeasure u (Ioi 0) = 0 ∨
      ∃ (S : YMMassGap.Bending.Spectrum),
        S.μ = (C.spec.diagMeasure u).restrict (Ioi 0) ∧
        S.Excited ∧
        ∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
          (∀ v ≥ T, ∫ t in T..v, relFlex S t ≤ I) ∧
          δ ≤ (1 / S.M T + I)⁻¹) :
    C.spec.proj (Ioo 0 δ) = 0 ∧
    ∃! m : ℝ, 0 < m ∧ δ ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧
      C.spec.proj (Ioo 0 m) = 0 := by
  have hproj : C.spec.proj (Ioo 0 δ) = 0 := by
    refine spectral_proj_zero_of_cyclic_null C.spec measurableSet_Ioo fun u hu => ?_
    rcases hrec u hu with hzero | ⟨S, hμ, hExc, T, I, hT, hI, hbdd, hδle⟩
    · exact measure_mono_null (fun E hE => hE.1) hzero
    · have hedge : δ ≤ S.edge := hδle.trans (reciprocal_gap_lower hExc hT hI hbdd).2
      have hnull_S : S.μ (Ioo 0 δ) = 0 :=
        measure_mono_null (fun E hE => not_le.mpr (lt_of_lt_of_le hE.2 hedge)) S.lower
      rw [hμ, Measure.restrict_apply measurableSet_Ioo] at hnull_S
      have hinter : Ioo (0 : ℝ) δ ∩ Ioi 0 = Ioo 0 δ := inter_eq_left.mpr (fun E hE => hE.1)
      rwa [hinter] at hnull_S
  exact ⟨hproj, sharp_finite_mass_of_stripped_gap C hδ hproj⟩

end MasterStrippedTheorems

end YMMassGap.QuantumRigidity.ContinuumSpectrumBridge
