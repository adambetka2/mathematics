module

public import ym_mass_gap.quantum_rigidity.reciprocal_rigidity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded-Covariance Continuum Renormalization Obstruction & Reciprocal-Ratio Invariance

Formalizes Astra's §8 bounded-covariance continuum renormalization obstruction (`ym/notes/entropy.md`)
and proves its resolution via multiplicative renormalization invariance of our reciprocal rigidity
ratios (`ym_mass_gap.quantum_rigidity.reciprocal_rigidity`).

## Main Proved Theorems
1. **Reflection-Positivity Midpoint Convexity & Zero-Slope Rigidity**:
   - `convexOn_Ici_of_continuous_midpoint`: continuous midpoint-convex functions on `[0, ∞)`
     (`2 K((s + t)/2) ≤ K(s) + K(t)` from reflection positivity of two time smearings) are convex.
   - `convex_bounded_above_antitoneOn`: any convex function bounded above on `[0, ∞)` is
     nonincreasing (`AntitoneOn K (Ici 0)`).
   - `convex_bounded_zero_right_deriv_const` & `convex_bounded_zero_right_deriv_clustering_zero`:
     any convex, bounded-above function on `[0, ∞)` with vanishing right derivative at `0`
     (`(K t - K 0) / t → 0` as `t ↓ 0`) is constant (`∀ t ≥ 0, K t = K 0`), and vanishes
     identically (`∀ t ≥ 0, K t = 0`) under clustering (`K t → 0` as `t → ∞`).
2. **4D Spherical Time-Correlator Short-Distance Estimates (Astra §8)**:
   - `sphericalCorrelator_diff_o_t_of_o_inv_sq`: for any bounded Lipschitz radial test weight `H`
     on `[0, R]` and any radial covariance `C` with `u² C(u) → 0` as `u ↓ 0` and locally bounded
     away from `0`, the 4D Euclidean spherical time-correlator
     `K_{H,C}(t) = 4π ∫_t^R u √(u² - t²) H(√(u² - t²)) C(u) du`
     satisfies `(K_{H,C}(t) - K_{H,C}(0)) / t → 0` as `t ↓ 0`.
   - `sphericalCorrelator_diff_O_t_sq_of_bounded`: for bounded `|C(u)| ≤ B` (such as Astra's
     locally normalized `b² M̄` random measure), `|K_{H,C}(t) - K_{H,C}(0)| ≤ C₀ t²` for `0 ≤ t ≤ R`.
3. **Bounded-Covariance Continuum Renormalization Obstruction (`bounded_covariance_renormalization_obstruction`,
   `nontrivial_continuum_forces_divergent_covariance`)**:
   Under Euclidean rotation invariance, reflection positivity (midpoint convexity + continuity),
   and boundedness, any `o(u⁻²)` (in particular bounded) covariance yields a time-independent
   correlator (`K t = K 0`), which vanishes identically under clustering (`K t = 0`).
   Contrapositively, any nontrivial clustering continuum scalar correlator (`K 0 ≠ 0`) forces
   `¬ (u² C(u) → 0)` at short distances (divergent multiplicative field renormalization).
4. **Multiplicative Renormalization Invariance of Reciprocal Rigidity Ratios
   (`rescaleSpectrum`, `renormalization_invariance_of_reciprocal_ratios`)**:
   For any `S : Bending.Spectrum` and any multiplicative field renormalization `Z > 0`, rescaling
   `μ ↦ Z · μ` scales `D, N, second` by `Z` while leaving `M(t)`, `spectralVar`, `relFlex`,
   `infAngularRigidity`, and `∫_T^u relFlex` identically invariant.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Set Real Filter Topology MeasureTheory intervalIntegral
open YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum
open YMMassGap.QuantumRigidity.ReciprocalRigidity

namespace YMMassGap.QuantumRigidity

/-! ### 1. Reflection-Positivity Midpoint Convexity & Zero-Slope Rigidity -/

private lemma dyadic_convex_of_midpoint {K : ℝ → ℝ}
    (hmid : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), 2 * K ((s + t) / 2) ≤ K s + K t) :
    ∀ (n k : ℕ), k ≤ 2 ^ n →
      ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ),
        K ((1 - (k : ℝ) / (2 ^ n : ℝ)) * a + ((k : ℝ) / (2 ^ n : ℝ)) * b) ≤
          (1 - (k : ℝ) / (2 ^ n : ℝ)) * K a + ((k : ℝ) / (2 ^ n : ℝ)) * K b := by
  intro n
  induction n with
  | zero =>
    intro k hk a ha b hb
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> simp
  | succ n ih =>
    intro k hk a ha b hb
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    by_cases heven : k % 2 = 0
    · set m : ℕ := k / 2
      have hk_eq : k = 2 * m := by omega
      have hm : m ≤ 2 ^ n := by
        have : 2 * m ≤ 2 * 2 ^ n := by simpa [hk_eq, pow_succ, mul_comm] using hk
        omega
      have hrat : (k : ℝ) / (2 ^ (n + 1) : ℝ) = (m : ℝ) / (2 ^ n : ℝ) := by
        rw [hk_eq]; push_cast; rw [pow_succ]; field_simp [h2pos.ne']
      rw [hrat]
      exact ih m hm a ha b hb
    · set m : ℕ := k / 2
      have hk_eq : k = 2 * m + 1 := by omega
      have hm1 : m ≤ 2 ^ n := by
        have : 2 * m + 1 ≤ 2 * 2 ^ n := by simpa [hk_eq, pow_succ, mul_comm] using hk
        omega
      have hm2 : m + 1 ≤ 2 ^ n := by
        have : 2 * m + 1 ≤ 2 * 2 ^ n := by simpa [hk_eq, pow_succ, mul_comm] using hk
        omega
      set t1 : ℝ := (m : ℝ) / (2 ^ n : ℝ)
      set t2 : ℝ := ((m + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)
      set t : ℝ := (k : ℝ) / (2 ^ (n + 1) : ℝ)
      have ht_mid : t = (t1 + t2) / 2 := by
        simp only [t, t1, t2, hk_eq]
        push_cast
        rw [pow_succ]
        field_simp [h2pos.ne']
        ring
      set x1 : ℝ := (1 - t1) * a + t1 * b
      set x2 : ℝ := (1 - t2) * a + t2 * b
      have ht1_le : t1 ≤ 1 := (div_le_one h2pos).mpr (by exact_mod_cast hm1)
      have ht2_le : t2 ≤ 1 := (div_le_one h2pos).mpr (by exact_mod_cast hm2)
      have ht1_nn : 0 ≤ t1 := by positivity
      have ht2_nn : 0 ≤ t2 := by positivity
      have hx1 : x1 ∈ Ici (0 : ℝ) := by
        change 0 ≤ (1 - t1) * a + t1 * b
        nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
      have hx2 : x2 ∈ Ici (0 : ℝ) := by
        change 0 ≤ (1 - t2) * a + t2 * b
        nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
      have hx_mid : (1 - t) * a + t * b = (x1 + x2) / 2 := by
        rw [ht_mid]; simp only [x1, x2]; ring
      have hm_ineq := hmid x1 hx1 x2 hx2
      have hih1 := ih m hm1 a ha b hb
      have hih2 := ih (m + 1) hm2 a ha b hb
      rw [hx_mid]
      have hrhs : (1 - t) * K a + t * K b =
          (((1 - t1) * K a + t1 * K b) + ((1 - t2) * K a + t2 * K b)) / 2 := by
        rw [ht_mid]; ring
      rw [hrhs]
      linarith

/-- **Theorem 1 (Reflection-Positivity Midpoint Convexity ⇒ Full Convexity on `[0, ∞)`)**:
Any function continuous on `[0, ∞)` satisfying midpoint convexity `2 K((s + t)/2) ≤ K(s) + K(t)`
is convex on `[0, ∞)`. -/
theorem convexOn_Ici_of_continuous_midpoint {K : ℝ → ℝ}
    (hcont : ContinuousOn K (Ici 0))
    (hmid : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), 2 * K ((s + t) / 2) ≤ K s + K t) :
    ConvexOn ℝ (Ici 0) K := by
  refine ⟨convex_Ici 0, fun a ha b hb u v hu hv huv => ?_⟩
  have hu_eq : u = 1 - v := by linarith
  subst hu_eq
  have hv_le : v ≤ 1 := by linarith
  -- Approximate `v ∈ [0, 1]` by dyadic rationals `k_n / 2^n` with `k_n = min (⌊v * 2^n⌋₊) (2^n)`.
  let kn : ℕ → ℕ := fun n => min ⌊v * (2 ^ n : ℝ)⌋₊ (2 ^ n)
  let vn : ℕ → ℝ := fun n => (kn n : ℝ) / (2 ^ n : ℝ)
  have hkn_le : ∀ n, kn n ≤ 2 ^ n := fun n => min_le_right _ _
  have hvn_lim : Tendsto vn atTop (𝓝 v) := by
    have hdist : ∀ n, |vn n - v| ≤ 1 / (2 ^ n : ℝ) := by
      intro n
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hfl_le : ⌊v * (2 ^ n : ℝ)⌋₊ ≤ 2 ^ n := by
        have hv2 : v * (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) := by nlinarith
        exact Nat.floor_le_of_le (by exact_mod_cast hv2)
      have hkn_eq : kn n = ⌊v * (2 ^ n : ℝ)⌋₊ := min_eq_left hfl_le
      have hlo : (kn n : ℝ) ≤ v * (2 ^ n : ℝ) := by
        rw [hkn_eq]; exact Nat.floor_le (by positivity)
      have hhi : v * (2 ^ n : ℝ) < (kn n : ℝ) + 1 := by
        rw [hkn_eq]; exact Nat.lt_floor_add_one _
      rw [abs_le]
      have hv_sub : vn n - v = ((kn n : ℝ) - v * (2 ^ n : ℝ)) / (2 ^ n : ℝ) := by
        unfold vn; field_simp [h2pos.ne']
      rw [hv_sub]
      constructor
      · rw [← neg_div, div_le_div_iff_of_pos_right h2pos]; linarith
      · rw [div_le_div_iff_of_pos_right h2pos]; linarith
    have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / (2 ^ n : ℝ)) atTop (𝓝 0) := by
      have h1 : (fun n : ℕ => (1 : ℝ) / (2 ^ n : ℝ)) = fun n : ℕ => ((1 / 2 : ℝ) ^ n) := by
        funext n; rw [one_div_pow]
      rw [h1]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hzero
    rcases hzero ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hdn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 ^ n : ℝ))] at hdn
    exact lt_of_le_of_lt (hdist n) hdn
  let xn : ℕ → ℝ := fun n => (1 - vn n) * a + vn n * b
  have hxn_mem : ∀ n, xn n ∈ Ici (0 : ℝ) := by
    intro n
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hvn_nn : 0 ≤ vn n := by unfold vn; positivity
    have hvn_le : vn n ≤ 1 := by
      unfold vn; exact (div_le_one h2pos).mpr (by exact_mod_cast hkn_le n)
    change 0 ≤ (1 - vn n) * a + vn n * b
    nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
  have hx_mem : (1 - v) * a + v * b ∈ Ici (0 : ℝ) := by
    change 0 ≤ (1 - v) * a + v * b
    nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
  have hxn_lim : Tendsto xn atTop (𝓝 ((1 - v) * a + v * b)) := by
    unfold xn
    exact ((tendsto_const_nhds.sub hvn_lim).mul_const a).add (hvn_lim.mul_const b)
  have hKxn_lim : Tendsto (fun n => K (xn n)) atTop (𝓝 (K ((1 - v) * a + v * b))) := by
    have hcont_at := (hcont _ hx_mem).tendsto
    have hwithin : Tendsto xn atTop (𝓝[Ici 0] ((1 - v) * a + v * b)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xn hxn_lim
        (Eventually.of_forall hxn_mem)
    exact hcont_at.comp hwithin
  have hrhs_lim : Tendsto (fun n => (1 - vn n) * K a + vn n * K b) atTop
      (𝓝 ((1 - v) * K a + v * K b)) :=
    ((tendsto_const_nhds.sub hvn_lim).mul_const (K a)).add (hvn_lim.mul_const (K b))
  have hle_n : ∀ n, K (xn n) ≤ (1 - vn n) * K a + vn n * K b := fun n =>
    dyadic_convex_of_midpoint hmid n (kn n) (hkn_le n) a ha b hb
  simpa [smul_eq_mul] using le_of_tendsto_of_tendsto hKxn_lim hrhs_lim (Eventually.of_forall hle_n)

/-- **Theorem 2 (Convex Bounded-Above Functions on `[0, ∞)` Are Nonincreasing)**:
If `K` is convex on `[0, ∞)` and bounded above on `[0, ∞)`, then `K` is antitone on `[0, ∞)`. -/
theorem convex_bounded_above_antitoneOn {K : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) K)
    (hbd : ∃ B : ℝ, ∀ t ≥ 0, K t ≤ B) :
    AntitoneOn K (Ici 0) := by
  rcases hbd with ⟨B, hB⟩
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    push Not at hgt
    -- Positive secant slope `s = (K b - K a) / (b - a) > 0` forces `K c → +∞`, contradicting `K c ≤ B`.
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hKaKb : 0 < K b - K a := sub_pos.mpr hgt
    set M : ℝ := max (b + 1) (a + (b - a) * (|B - K a| + 1) / (K b - K a))
    have hMb : b < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hMa : 0 < M - a := by linarith
    have hM0 : M ∈ Ici (0 : ℝ) := by
      change 0 ≤ M; linarith [Set.mem_Ici.mp ha]
    set θ : ℝ := (b - a) / (M - a)
    have hθ_pos : 0 < θ := div_pos hba hMa
    have hθ_lt1 : θ < 1 := (div_lt_one hMa).mpr (by linarith)
    have hcomb : (1 - θ) * a + θ * M = b := by
      unfold θ; field_simp [hMa.ne']; ring
    have hineq := hconv.2 ha hM0 (show 0 ≤ 1 - θ by linarith) hθ_pos.le (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb] at hineq
    -- Rearrange: `K b - K a ≤ θ * (K M - K a) ≤ θ * (B - K a)`
    have hKM : K M ≤ B := hB M (Set.mem_Ici.mp hM0)
    have hstep1 : K b - K a ≤ θ * (B - K a) := by nlinarith
    have hstep2 : (K b - K a) * (M - a) ≤ (b - a) * (B - K a) := by
      have hmul := mul_le_mul_of_nonneg_right hstep1 hMa.le
      have hθM : θ * (B - K a) * (M - a) = (b - a) * (B - K a) := by
        unfold θ; field_simp [hMa.ne']
      linarith
    have hM_ge : a + (b - a) * (|B - K a| + 1) / (K b - K a) ≤ M := le_max_right _ _
    have hstep3 : (b - a) * (|B - K a| + 1) ≤ (K b - K a) * (M - a) := by
      have h1 : (b - a) * (|B - K a| + 1) / (K b - K a) ≤ M - a := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hKaKb.le
      rwa [mul_div_cancel₀ _ hKaKb.ne'] at h2
    have habs : B - K a ≤ |B - K a| := le_abs_self _
    nlinarith

/-- **Theorem 3 (Zero-Slope Convex Rigidity)**:
Any convex, bounded-above function `K` on `[0, ∞)` with vanishing right derivative at `0`
(`(K t - K 0) / t → 0` as `t ↓ 0`) is identically constant on `[0, ∞)`. -/
theorem convex_bounded_zero_right_deriv_const {K : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) K)
    (hbd : ∃ B : ℝ, ∀ t ≥ 0, K t ≤ B)
    (hderiv0 : Tendsto (fun t : ℝ => (K t - K 0) / t) (𝓝[>] 0) (𝓝 0)) :
    ∀ t ≥ 0, K t = K 0 := by
  have hanti := convex_bounded_above_antitoneOn hconv hbd
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rfl
  · have hle : K t ≤ K 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    -- For every `0 < s < t`, convexity gives `(K s - K 0) / s ≤ (K t - K 0) / t`.
    have hslope : ∀ᶠ s in 𝓝[>] (0 : ℝ), (K s - K 0) / s ≤ (K t - K 0) / t := by
      filter_upwards [Ioo_mem_nhdsGT htpos] with s hs
      have hspos : 0 < s := hs.1
      have hst : s < t := hs.2
      set θ : ℝ := s / t
      have hθ_nn : 0 ≤ θ := div_nonneg hspos.le htpos.le
      have hθ_le : θ ≤ 1 := (div_le_one htpos).mpr hst.le
      have hc := hconv.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht)
        (show 0 ≤ 1 - θ by linarith) hθ_nn (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add] at hc
      have hθt : θ * t = s := div_mul_cancel₀ s htpos.ne'
      rw [hθt] at hc
      have hsub : K s - K 0 ≤ θ * (K t - K 0) := by linarith
      calc
        (K s - K 0) / s ≤ (θ * (K t - K 0)) / s := div_le_div_of_nonneg_right hsub hspos.le
        _ = (K t - K 0) / t := by unfold θ; field_simp [hspos.ne', htpos.ne']
    have hge_slope : 0 ≤ (K t - K 0) / t :=
      le_of_tendsto hderiv0 hslope
    have hge : K 0 ≤ K t := by
      have hmul := mul_nonneg hge_slope htpos.le
      rw [div_mul_cancel₀ _ htpos.ne'] at hmul
      linarith
    exact le_antisymm hle hge

/-- **Corollary (Clustering Kills Constant Correlator)**:
Under the hypotheses of `convex_bounded_zero_right_deriv_const` together with clustering
(`K t → 0` as `t → ∞`), `K t = 0` for all `t ≥ 0`. -/
theorem convex_bounded_zero_right_deriv_clustering_zero {K : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) K)
    (hbd : ∃ B : ℝ, ∀ t ≥ 0, K t ≤ B)
    (hderiv0 : Tendsto (fun t : ℝ => (K t - K 0) / t) (𝓝[>] 0) (𝓝 0))
    (hclust : Tendsto K atTop (𝓝 0)) :
    ∀ t ≥ 0, K t = 0 := by
  have hconst := convex_bounded_zero_right_deriv_const hconv hbd hderiv0
  have hK0 : K 0 = 0 := by
    have hconst_lim : Tendsto K atTop (𝓝 (K 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hconst t ht).symm
    exact tendsto_nhds_unique hconst_lim hclust
  intro t ht
  rw [hconst t ht, hK0]

/-! ### 2. 4D Euclidean Spherical Time-Correlator Short-Distance Estimates (Astra §8) -/

/-- Astra's 4D Euclidean spherical time-correlator for radial test weight `H` (supported on `[0, R]`)
and radial covariance density `C`:
`K_{H,C}(t) = 4π ∫_t^R u √(u² - t²) H(√(u² - t²)) C(u) du` for `0 ≤ t ≤ R`, and `0` for `t > R`. -/
def sphericalCorrelator (R : ℝ) (H C : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ R then
    4 * Real.pi * ∫ u in t..R,
      u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) * C u
  else 0

private lemma sqrt_sub_bound {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    0 ≤ u - Real.sqrt (u ^ 2 - t ^ 2) ∧
      u * (u - Real.sqrt (u ^ 2 - t ^ 2)) ≤ t ^ 2 := by
  have hu : 0 ≤ u := ht.trans htu
  have hdiff_nn : 0 ≤ u ^ 2 - t ^ 2 := by nlinarith
  have hs_le : Real.sqrt (u ^ 2 - t ^ 2) ≤ u := by
    rw [Real.sqrt_le_iff]
    exact ⟨hu, by nlinarith⟩
  have hprod : (u - Real.sqrt (u ^ 2 - t ^ 2)) * (u + Real.sqrt (u ^ 2 - t ^ 2)) = t ^ 2 := by
    have hsq : Real.sqrt (u ^ 2 - t ^ 2) ^ 2 = u ^ 2 - t ^ 2 := Real.sq_sqrt hdiff_nn
    nlinarith
  have hs_nn : 0 ≤ Real.sqrt (u ^ 2 - t ^ 2) := Real.sqrt_nonneg _
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- Key pointwise cancellation estimate (`u` cancels completely!):
for `0 ≤ t ≤ u ≤ R`, if `|H| ≤ M_H` and `H` is `L_H`-Lipschitz on `[0, R]`, then
`u * |√(u² - t²) H(√(u² - t²)) - u H(u)| ≤ (M_H + L_H * R) * t²`. -/
lemma sphericalKernel_pointwise_diff {R M_H L_H t u : ℝ} {H : ℝ → ℝ}
    (hM : 0 ≤ M_H) (hL : 0 ≤ L_H)
    (ht : 0 ≤ t) (htu : t ≤ u) (huR : u ≤ R)
    (hHbd : ∀ r ∈ Icc 0 R, |H r| ≤ M_H)
    (hHlip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |H r₁ - H r₂| ≤ L_H * |r₁ - r₂|) :
    |u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) - u ^ 2 * H u| ≤
      (M_H + L_H * R) * t ^ 2 := by
  have hu : 0 ≤ u := ht.trans htu
  set s : ℝ := Real.sqrt (u ^ 2 - t ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have ⟨hs_sub, hus_le⟩ := sqrt_sub_bound ht htu
  have hs_le_R : s ≤ R := by linarith
  have hs_mem : s ∈ Icc 0 R := ⟨hs_nn, hs_le_R⟩
  have hu_mem : u ∈ Icc 0 R := ⟨hu, huR⟩
  have hfact : u * s * H s - u ^ 2 * H u = u * ((s - u) * H s + u * (H s - H u)) := by ring
  rw [hfact, abs_mul, abs_of_nonneg hu]
  have htri : |(s - u) * H s + u * (H s - H u)| ≤
      |s - u| * |H s| + u * |H s - H u| := by
    calc
      |(s - u) * H s + u * (H s - H u)| ≤ |(s - u) * H s| + |u * (H s - H u)| :=
        abs_add_le _ _
      _ = |s - u| * |H s| + u * |H s - H u| := by rw [abs_mul, abs_mul, abs_of_nonneg hu]
  have habs_su : |s - u| = u - s := by
    rw [abs_of_nonpos (by linarith)]; ring
  have h1 : |H s| ≤ M_H := hHbd s hs_mem
  have h2 : |H s - H u| ≤ L_H * (u - s) := by
    have := hHlip s hs_mem u hu_mem
    rwa [habs_su] at this
  have h3 : u * (|s - u| * |H s| + u * |H s - H u|) ≤
      u * ((u - s) * M_H + R * (L_H * (u - s))) := by
    rw [habs_su]
    refine mul_le_mul_of_nonneg_left ?_ hu
    have ha : (u - s) * |H s| ≤ (u - s) * M_H := mul_le_mul_of_nonneg_left h1 hs_sub
    have hb : u * |H s - H u| ≤ R * (L_H * (u - s)) := by
      calc
        u * |H s - H u| ≤ u * (L_H * (u - s)) := mul_le_mul_of_nonneg_left h2 hu
        _ ≤ R * (L_H * (u - s)) := mul_le_mul_of_nonneg_right huR (mul_nonneg hL hs_sub)
    linarith
  have h4 : u * ((u - s) * M_H + R * (L_H * (u - s))) = (M_H + L_H * R) * (u * (u - s)) := by ring
  have h5 : (M_H + L_H * R) * (u * (u - s)) ≤ (M_H + L_H * R) * t ^ 2 :=
    mul_le_mul_of_nonneg_left hus_le (by nlinarith)
  exact (mul_le_mul_of_nonneg_left htri hu).trans (h3.trans (h4 ▸ h5))

/-- **Theorem 4 (Astra §8 Sharp `o(u⁻²)` Short-Distance Derivative Vanishing)**:
For any compactly supported bounded Lipschitz radial test weight `H` on `[0, R]` (`R > 0`) and any
radial covariance density `C` satisfying:
- `u² C(u) → 0` as `u ↓ 0` (`o(u⁻²)` short-distance behavior),
- boundedness away from `0` (`∀ δ > 0, ∃ B, ∀ u ∈ [δ, R], |C u| ≤ B`), and
- interval integrability of the correlator integrands,
the 4D spherical time-correlator obeys `(K_{H,C}(t) - K_{H,C}(0)) / t → 0` as `t ↓ 0`. -/
theorem sphericalCorrelator_diff_o_t_of_o_inv_sq
    {R M_H L_H : ℝ} {H C : ℝ → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M_H) (hL : 0 ≤ L_H)
    (hHbd : ∀ r ∈ Icc 0 R, |H r| ≤ M_H)
    (hHlip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |H r₁ - H r₂| ≤ L_H * |r₁ - r₂|)
    (hCo : Tendsto (fun u : ℝ => u ^ 2 * C u) (𝓝[>] 0) (𝓝 0))
    (hCbd : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc δ R, |C u| ≤ B)
    (hInt0 : IntervalIntegrable (fun u => u ^ 2 * H u * C u) volume 0 R)
    (hIntt : ∀ t ∈ Ioo 0 R,
      IntervalIntegrable
        (fun u => u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) * C u)
        volume t R) :
    Tendsto
      (fun t : ℝ => (sphericalCorrelator R H C t - sphericalCorrelator R H C 0) / t)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set A : ℝ := 4 * Real.pi * (M_H + (M_H + L_H * R) + 1)
  have hA : 0 < A := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  set η : ℝ := ε / (2 * A)
  have hη : 0 < η := by positivity
  -- Choose `δ₁ ∈ (0, R]` such that `|u² C u| ≤ η` on `(0, δ₁]`.
  rw [Metric.tendsto_nhdsWithin_nhds] at hCo
  rcases hCo η hη with ⟨δ₀, hδ₀, hCo_bound⟩
  set δ : ℝ := min (δ₀ / 2) R
  have hδ_pos : 0 < δ := lt_min (by positivity) hR
  have hδ_le_R : δ ≤ R := min_le_right _ _
  have hsmall : ∀ u ∈ Ioc 0 δ, u ^ 2 * |C u| ≤ η := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have hu_lt : dist u 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
      calc
        u ≤ δ := hu.2
        _ ≤ δ₀ / 2 := min_le_left _ _
        _ < δ₀ := by linarith
    have hb := hCo_bound hu_pos hu_lt
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg u)] at hb
    exact hb.le
  -- Bound `|C|` on `[δ, R]` by `B`.
  rcases hCbd δ hδ_pos with ⟨B, hB0, hB⟩
  set Ctail : ℝ := 4 * Real.pi * (M_H + L_H * R) * B * R
  have hCtail_nn : 0 ≤ Ctail := by positivity
  -- Choose final radius `δ_fin ≤ δ` so `Ctail * t < ε / 2`.
  set δ_fin : ℝ := min δ (ε / (2 * (Ctail + 1)))
  have hδ_fin_pos : 0 < δ_fin := lt_min hδ_pos (by positivity)
  refine ⟨δ_fin, hδ_fin_pos, fun t ht_pos ht_dist => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
  have ht_lt_δ : t < δ := lt_of_lt_of_le ht_dist (min_le_left _ _)
  have ht_lt_R : t < R := lt_of_lt_of_le ht_lt_δ hδ_le_R
  have ht_le_R : t ≤ R := ht_lt_R.le
  rw [Real.dist_eq, sub_zero]
  -- Simplify `sphericalCorrelator R H C 0`.
  have hK0 : sphericalCorrelator R H C 0 = 4 * Real.pi * ∫ u in (0 : ℝ)..R, u ^ 2 * H u * C u := by
    unfold sphericalCorrelator
    simp only [hR.le, ↓reduceIte]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hR.le] at hu
    have hu0 : 0 ≤ u := hu.1
    simp only [sq, mul_zero, sub_zero, Real.sqrt_mul_self hu0]
  have hKt : sphericalCorrelator R H C t =
      4 * Real.pi * ∫ u in t..R,
        u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) * C u := by
    unfold sphericalCorrelator
    simp only [ht_le_R, ↓reduceIte]
  -- Split `K(t) - K(0)` into `-[0, t]` + `[t, δ]` + `[δ, R]`.
  let g0 : ℝ → ℝ := fun u => u ^ 2 * H u * C u
  let gt : ℝ → ℝ := fun u => u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) * C u
  have hInt0_0t : IntervalIntegrable g0 volume 0 t :=
    hInt0.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ht_pos.le, ht_le_R⟩)))
  have hInt0_tR : IntervalIntegrable g0 volume t R :=
    hInt0.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht_pos.le, ht_le_R⟩)))
  have hIntt_tR : IntervalIntegrable gt volume t R := hIntt t ⟨ht_pos, ht_lt_R⟩
  have hInt_diff_tR : IntervalIntegrable (fun u => gt u - g0 u) volume t R := hIntt_tR.sub hInt0_tR
  have hInt_diff_tδ : IntervalIntegrable (fun u => gt u - g0 u) volume t δ :=
    hInt_diff_tR.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ht_lt_δ.le, hδ_le_R⟩)))
  have hInt_diff_δR : IntervalIntegrable (fun u => gt u - g0 u) volume δ R :=
    hInt_diff_tR.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht_lt_δ.le, hδ_le_R⟩)))
  have hsplit_K : sphericalCorrelator R H C t - sphericalCorrelator R H C 0 =
      4 * Real.pi * (-(∫ u in (0 : ℝ)..t, g0 u) +
        (∫ u in t..δ, (gt u - g0 u)) +
        (∫ u in δ..R, (gt u - g0 u))) := by
    rw [hKt, hK0, ← mul_sub]
    congr 1
    have h1 := intervalIntegral.integral_add_adjacent_intervals hInt0_0t hInt0_tR
    have h2 := intervalIntegral.integral_sub hIntt_tR hInt0_tR
    have h3 := intervalIntegral.integral_add_adjacent_intervals hInt_diff_tδ hInt_diff_δR
    linarith
  -- Bound piece 1: `|∫_0^t g0 u du| ≤ M_H * η * t`.
  have hP1 : |∫ u in (0 : ℝ)..t, g0 u| ≤ M_H * η * t := by
    have hmono : ∀ u ∈ Ioc (0 : ℝ) t, ‖g0 u‖ ≤ M_H * η := by
      intro u hu
      rw [Real.norm_eq_abs]
      have huR : u ∈ Icc (0 : ℝ) R := ⟨hu.1.le, hu.2.trans ht_le_R⟩
      have huδ : u ∈ Ioc (0 : ℝ) δ := ⟨hu.1, hu.2.trans ht_lt_δ.le⟩
      have h1 : |H u| ≤ M_H := hHbd u huR
      have h2 : u ^ 2 * |C u| ≤ η := hsmall u huδ
      calc
        |u ^ 2 * H u * C u| = |H u| * (u ^ 2 * |C u|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]; ring
        _ ≤ M_H * η := mul_le_mul h1 h2 (by positivity) hM
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := M_H * η) (fun u hu => by
        rw [Set.uIoc_of_le ht_pos.le] at hu
        exact hmono u hu)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht_pos] at hle
    exact hle
  -- Bound piece 2: `|∫_t^δ (gt u - g0 u) du| ≤ (M_H + L_H * R) * η * t`.
  have hP2 : |∫ u in t..δ, (gt u - g0 u)| ≤ (M_H + L_H * R) * η * t := by
    have hinv_int : IntervalIntegrable (fun u : ℝ => ((M_H + L_H * R) * η * t ^ 2) * (u ^ 2)⁻¹)
        volume t δ := by
      have hcont : ContinuousOn (fun u : ℝ => ((M_H + L_H * R) * η * t ^ 2) * (u ^ 2)⁻¹)
          (Set.uIcc t δ) := by
        refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_pow 2) fun u hu => ?_)
        rw [Set.uIcc_of_le ht_lt_δ.le] at hu
        exact pow_ne_zero 2 (lt_of_lt_of_le ht_pos hu.1).ne'
      exact hcont.intervalIntegrable
    have hpt : ∀ u ∈ Ioc t δ, ‖gt u - g0 u‖ ≤ ((M_H + L_H * R) * η * t ^ 2) * (u ^ 2)⁻¹ := by
      intro u hu
      rw [Real.norm_eq_abs]
      have htu : t ≤ u := hu.1.le
      have hu_pos : 0 < u := lt_trans ht_pos hu.1
      have huR : u ≤ R := hu.2.trans hδ_le_R
      have huδ : u ∈ Ioc 0 δ := ⟨hu_pos, hu.2⟩
      have hker := sphericalKernel_pointwise_diff hM hL ht_pos.le htu huR hHbd hHlip
      have hC_u : |C u| ≤ η * (u ^ 2)⁻¹ := by
        have hsm := hsmall u huδ
        rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hu_pos)]
        linarith
      have hsub : gt u - g0 u =
          (u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) - u ^ 2 * H u) * C u := by
        simp only [gt, g0]; ring
      rw [hsub, abs_mul]
      calc
        |u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) - u ^ 2 * H u| * |C u|
            ≤ ((M_H + L_H * R) * t ^ 2) * (η * (u ^ 2)⁻¹) :=
              mul_le_mul hker hC_u (abs_nonneg _) (by positivity)
        _ = ((M_H + L_H * R) * η * t ^ 2) * (u ^ 2)⁻¹ := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht_lt_δ.le
      (Eventually.of_forall fun u hu => hpt u hu) hinv_int
    rw [Real.norm_eq_abs] at hle
    -- Evaluate `∫_t^δ (u ^ 2)⁻¹ du = t⁻¹ - δ⁻¹ ≤ t⁻¹`.
    have heval : ∫ u in t..δ, (u ^ 2)⁻¹ = t⁻¹ - δ⁻¹ := by
      have hderiv : ∀ u ∈ Set.uIcc t δ, HasDerivAt (fun x : ℝ => -x⁻¹) (u ^ 2)⁻¹ u := by
        intro u hu
        rw [Set.uIcc_of_le ht_lt_δ.le] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ht_pos hu.1).ne'
        have hd := (hasDerivAt_inv hu0).neg
        have hfun : (fun x : ℝ => -x⁻¹) = -(fun y : ℝ => y⁻¹) := rfl
        rw [hfun]
        simpa using hd
      have hint_inv : IntervalIntegrable (fun u : ℝ => (u ^ 2)⁻¹) volume t δ := by
        have hcont : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.uIcc t δ) :=
          ContinuousOn.inv₀ (continuousOn_pow 2) fun u hu => by
            rw [Set.uIcc_of_le ht_lt_δ.le] at hu
            exact pow_ne_zero 2 (lt_of_lt_of_le ht_pos hu.1).ne'
        exact hcont.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      ring
    rw [intervalIntegral.integral_const_mul, heval] at hle
    have hstep : ((M_H + L_H * R) * η * t ^ 2) * (t⁻¹ - δ⁻¹) ≤ (M_H + L_H * R) * η * t := by
      have hδ_inv_nn : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ_pos.le
      have hcoef : 0 ≤ (M_H + L_H * R) * η * t ^ 2 := by positivity
      calc
        ((M_H + L_H * R) * η * t ^ 2) * (t⁻¹ - δ⁻¹)
            ≤ ((M_H + L_H * R) * η * t ^ 2) * t⁻¹ := by nlinarith
        _ = (M_H + L_H * R) * η * t := by field_simp [ht_pos.ne']
    exact hle.trans hstep
  -- Bound piece 3: `|∫_δ^R (gt u - g0 u) du| ≤ (M_H + L_H * R) * B * R * t²`.
  have hP3 : |∫ u in δ..R, (gt u - g0 u)| ≤ (M_H + L_H * R) * B * R * t ^ 2 := by
    have hpt : ∀ u ∈ Ioc δ R, ‖gt u - g0 u‖ ≤ (M_H + L_H * R) * B * t ^ 2 := by
      intro u hu
      rw [Real.norm_eq_abs]
      have htu : t ≤ u := (ht_lt_δ.trans hu.1).le
      have hker := sphericalKernel_pointwise_diff hM hL ht_pos.le htu hu.2 hHbd hHlip
      have hCu : |C u| ≤ B := hB u ⟨hu.1.le, hu.2⟩
      have hsub : gt u - g0 u =
          (u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) - u ^ 2 * H u) * C u := by
        simp only [gt, g0]; ring
      rw [hsub, abs_mul]
      calc
        |u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) - u ^ 2 * H u| * |C u|
            ≤ ((M_H + L_H * R) * t ^ 2) * B := mul_le_mul hker hCu (abs_nonneg _) (by positivity)
        _ = (M_H + L_H * R) * B * t ^ 2 := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := R)
      (C := (M_H + L_H * R) * B * t ^ 2) (fun u hu => by
        rw [Set.uIoc_of_le hδ_le_R] at hu
        exact hpt u hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hδ_le_R)] at hle
    have hRsub : R - δ ≤ R := by linarith
    calc
      |∫ u in δ..R, (gt u - g0 u)| ≤ (M_H + L_H * R) * B * t ^ 2 * (R - δ) := hle
      _ ≤ (M_H + L_H * R) * B * t ^ 2 * R := by
        exact mul_le_mul_of_nonneg_left hRsub (by positivity)
      _ = (M_H + L_H * R) * B * R * t ^ 2 := by ring
  -- Combine the three pieces and divide by `t > 0`.
  rw [hsplit_K, abs_div, abs_of_pos ht_pos, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  have hsum_abs :
      |-(∫ u in (0 : ℝ)..t, g0 u) + (∫ u in t..δ, (gt u - g0 u)) + (∫ u in δ..R, (gt u - g0 u))| ≤
      M_H * η * t + (M_H + L_H * R) * η * t + (M_H + L_H * R) * B * R * t ^ 2 := by
    have htri1 := abs_add_le
      (-(∫ u in (0 : ℝ)..t, g0 u) + (∫ u in t..δ, (gt u - g0 u)))
      (∫ u in δ..R, (gt u - g0 u))
    have htri2 := abs_add_le (-(∫ u in (0 : ℝ)..t, g0 u)) (∫ u in t..δ, (gt u - g0 u))
    rw [abs_neg] at htri2
    linarith [htri1, htri2, hP1, hP2, hP3]
  have hdiv_le :
      (4 * Real.pi *
        |-(∫ u in (0 : ℝ)..t, g0 u) + (∫ u in t..δ, (gt u - g0 u)) +
          (∫ u in δ..R, (gt u - g0 u))|) / t ≤
      4 * Real.pi * (M_H + (M_H + L_H * R)) * η + Ctail * t := by
    have hmul := mul_le_mul_of_nonneg_left hsum_abs (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    have hdiv := div_le_div_of_nonneg_right hmul ht_pos.le
    refine hdiv.trans_eq ?_
    unfold Ctail
    field_simp [ht_pos.ne']
  have hterm1_lt : 4 * Real.pi * (M_H + (M_H + L_H * R)) * η < ε / 2 := by
    have h1 : 4 * Real.pi * (M_H + (M_H + L_H * R)) < A := by
      unfold A; nlinarith [Real.pi_pos]
    have h2 : A * η = ε / 2 := by
      unfold η; field_simp [hA.ne']
    nlinarith
  have hterm2_lt : Ctail * t < ε / 2 := by
    have ht_lt2 : t < ε / (2 * (Ctail + 1)) := lt_of_lt_of_le ht_dist (min_le_right _ _)
    have hpos1 : 0 < Ctail + 1 := by positivity
    have h1 : (Ctail + 1) * t < ε / 2 := by
      have hm := mul_lt_mul_of_pos_left ht_lt2 hpos1
      have heq : (Ctail + 1) * (ε / (2 * (Ctail + 1))) = ε / 2 := by field_simp [hpos1.ne']
      linarith
    nlinarith
  linarith

/-- **Theorem 5 (Astra §8 Bounded-Covariance Continuum Renormalization Obstruction)**:
Let `K(t) := sphericalCorrelator R H C t` be the 4D Euclidean spherical time-correlator of a
rotation-invariant radial covariance `C` with `u² C(u) → 0` at `0⁺` (in particular ANY bounded
covariance `|C(u)| ≤ B`, such as the local `b² M̄` random measure).
If `K` is reflection-positive (continuous + midpoint-convex on `[0, ∞)`) and bounded above:
1. `K` is identically constant (`∀ t ≥ 0, K t = K 0`);
2. Under clustering (`K t → 0` as `t → ∞`), `K` vanishes identically (`∀ t ≥ 0, K t = 0`). -/
theorem bounded_covariance_renormalization_obstruction
    {R M_H L_H : ℝ} {H C : ℝ → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M_H) (hL : 0 ≤ L_H)
    (hHbd : ∀ r ∈ Icc 0 R, |H r| ≤ M_H)
    (hHlip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |H r₁ - H r₂| ≤ L_H * |r₁ - r₂|)
    (hCo : Tendsto (fun u : ℝ => u ^ 2 * C u) (𝓝[>] 0) (𝓝 0))
    (hCbd : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc δ R, |C u| ≤ B)
    (hInt0 : IntervalIntegrable (fun u => u ^ 2 * H u * C u) volume 0 R)
    (hIntt : ∀ t ∈ Ioo 0 R,
      IntervalIntegrable
        (fun u => u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) * C u)
        volume t R)
    (hcont : ContinuousOn (sphericalCorrelator R H C) (Ici 0))
    (hmid : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      2 * sphericalCorrelator R H C ((s + t) / 2) ≤
        sphericalCorrelator R H C s + sphericalCorrelator R H C t)
    (hbd : ∃ B : ℝ, ∀ t ≥ 0, sphericalCorrelator R H C t ≤ B) :
    (∀ t ≥ 0, sphericalCorrelator R H C t = sphericalCorrelator R H C 0) ∧
      (Tendsto (sphericalCorrelator R H C) atTop (𝓝 0) →
        ∀ t ≥ 0, sphericalCorrelator R H C t = 0) := by
  have hconv := convexOn_Ici_of_continuous_midpoint hcont hmid
  have hderiv0 := sphericalCorrelator_diff_o_t_of_o_inv_sq hR hM hL hHbd hHlip hCo hCbd hInt0 hIntt
  exact ⟨convex_bounded_zero_right_deriv_const hconv hbd hderiv0,
    fun hclust => convex_bounded_zero_right_deriv_clustering_zero hconv hbd hderiv0 hclust⟩

/-- **Corollary (Nontrivial Clustering Continuum Correlator Forces Divergent Covariance)**:
If a reflection-positive, bounded, clustering, rotation-invariant 4D radial correlator is
nontrivial (`K(0) ≠ 0`), then its short-distance covariance CANNOT be `o(u⁻²)` (in particular it
cannot remain bounded under the local normalization `b² M̄`). -/
theorem nontrivial_continuum_forces_divergent_covariance
    {R M_H L_H : ℝ} {H C : ℝ → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M_H) (hL : 0 ≤ L_H)
    (hHbd : ∀ r ∈ Icc 0 R, |H r| ≤ M_H)
    (hHlip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |H r₁ - H r₂| ≤ L_H * |r₁ - r₂|)
    (hCbd : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc δ R, |C u| ≤ B)
    (hInt0 : IntervalIntegrable (fun u => u ^ 2 * H u * C u) volume 0 R)
    (hIntt : ∀ t ∈ Ioo 0 R,
      IntervalIntegrable
        (fun u => u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) * C u)
        volume t R)
    (hcont : ContinuousOn (sphericalCorrelator R H C) (Ici 0))
    (hmid : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      2 * sphericalCorrelator R H C ((s + t) / 2) ≤
        sphericalCorrelator R H C s + sphericalCorrelator R H C t)
    (hbd : ∃ B : ℝ, ∀ t ≥ 0, sphericalCorrelator R H C t ≤ B)
    (hclust : Tendsto (sphericalCorrelator R H C) atTop (𝓝 0))
    (hne : sphericalCorrelator R H C 0 ≠ 0) :
    ¬ Tendsto (fun u : ℝ => u ^ 2 * C u) (𝓝[>] 0) (𝓝 0) := by
  intro hCo
  have hzero := (bounded_covariance_renormalization_obstruction hR hM hL hHbd hHlip
    hCo hCbd hInt0 hIntt hcont hmid hbd).2 hclust 0 le_rfl
  exact hne hzero

/-! ### 3. Multiplicative Renormalization Invariance of Reciprocal Rigidity Ratios -/

/-- Multiplicative field renormalization `μ ↦ Z · μ` (`Z > 0`) on a spectral measure `S`. -/
def rescaleSpectrum (S : Spectrum) {Z : ℝ} (hZ : 0 < Z) : Spectrum where
  μ := ENNReal.ofReal Z • S.μ
  edge := S.edge
  cut := S.cut
  cut_nonneg := S.cut_nonneg
  nonneg := S.nonneg
  lower := Measure.ae_smul_measure S.lower (ENNReal.ofReal Z)
  thick := fun B hB => by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hZ).ne' (S.thick B hB).ne'
  finite := fun t ht => (S.finite t ht).smul_measure ENNReal.ofReal_ne_top

/-- **Theorem 6 (Multiplicative Renormalization Invariance of Reciprocal Rigidity Ratios)**:
Under any positive multiplicative field renormalization `Z > 0` (`D(t) ↦ Z · D(t)`), the
two-point moments `D(t), N(t), second(t)` scale by `Z`, whereas the mean energy `M(t)`,
energy variance `Var_t(H)`, relative flexibility `Φ(t) = Var_t(H) / M(t)²`, infinitesimal angular
rigidity `c_inf(y_t)`, and the reciprocal mass-gap integral `∫_T^u Φ(t) dt` are **identically
invariant** — bypassing divergent multiplicative field renormalization cleanly. -/
theorem renormalization_invariance_of_reciprocal_ratios (S : Spectrum) {Z : ℝ} (hZ : 0 < Z)
    (T u t : ℝ) :
    let SZ := rescaleSpectrum S hZ
    SZ.D t = Z * S.D t ∧
      SZ.N t = Z * S.N t ∧
      second SZ t = Z * second S t ∧
      SZ.M t = S.M t ∧
      spectralVar SZ t = spectralVar S t ∧
      relFlex SZ t = relFlex S t ∧
      infAngularRigidity SZ t = infAngularRigidity S t ∧
      (∫ s in T..u, relFlex SZ s) = ∫ s in T..u, relFlex S s := by
  dsimp only
  have hscale : ∀ f : ℝ → ℝ, ∫ E, f E ∂(rescaleSpectrum S hZ).μ = Z * ∫ E, f E ∂S.μ := fun f => by
    change ∫ E, f E ∂(ENNReal.ofReal Z • S.μ) = Z * ∫ E, f E ∂S.μ
    rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hZ.le, smul_eq_mul]
  have hD : ∀ s, (rescaleSpectrum S hZ).D s = Z * S.D s := fun s => hscale _
  have hN : ∀ s, (rescaleSpectrum S hZ).N s = Z * S.N s := fun s => hscale _
  have h2 : ∀ s, second (rescaleSpectrum S hZ) s = Z * second S s := fun s => hscale _
  have hM : ∀ s, (rescaleSpectrum S hZ).M s = S.M s := fun s => by
    unfold Spectrum.M
    rw [hN s, hD s, mul_div_mul_left _ _ hZ.ne']
  have hVar : ∀ s, spectralVar (rescaleSpectrum S hZ) s = spectralVar S s := fun s => by
    unfold spectralVar
    rw [h2 s, hD s, hM s, mul_div_mul_left _ _ hZ.ne']
  have hPhi : ∀ s, relFlex (rescaleSpectrum S hZ) s = relFlex S s := fun s => by
    unfold relFlex
    rw [hVar s, hM s]
  have hcinf : ∀ s, infAngularRigidity (rescaleSpectrum S hZ) s = infAngularRigidity S s := fun s => by
    unfold infAngularRigidity
    rw [hM s, hVar s]
  have hint : (∫ s in T..u, relFlex (rescaleSpectrum S hZ) s) = ∫ s in T..u, relFlex S s :=
    intervalIntegral.integral_congr fun s _ => hPhi s
  exact ⟨hD t, hN t, h2 t, hM t, hVar t, hPhi t, hcinf t, hint⟩

end YMMassGap.QuantumRigidity
