module

public import gromov.equal_metrics.statement
public import gromov.equal_metrics.hprinciple
public import gromov.density
public import gromov.mollify
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
Objective 3D: Positive `Gromov 78` (`C^0`-approximation by equal-metric smooth pairs) across
three regimes:
1. `gromov78_dim1_non_immersion`: `(n, q) = (1, 1)` without immersion on both open `ℝ` and compact `S¹`,
   via disjointly supported normalized smooth bumps on each subinterval.
2. `gromov78_above_sn`: `q > s_n` on BOTH open `ℝ^n` (every compact `K ⊂ ℝ^n`) AND compact `T^n = (ℝ/ℤ)^n`
   with joint immersions, via:
   - a flat translation-chart manifold structure on `T^n = Fin n → AddCircle (1 : ℝ)` + `Cover.goodSet`,
     producing a smooth `1`-periodic fitting map `ψ : R n → R q` with `Fits univ ψ b k`;
   - periodic bump-convolution mollification `ũ, ṽ`;
   - high-frequency perturbation `u_N(x) = ũ(x) + N⁻¹ • ψ(N^p • x)` and exact solution of
     `variation u_N w_N = variation u_N ṽ` via `recipe A b k` with polynomial jet bounds and `p = D + 2`.
3. `gromov78_via_microextension`: `q > s_{n+1}` on `[0, 1]^n ⊂ ℝ^n`, immediate corollary of `gromov78_above_sn`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Convolution
open Filter Topology Set Metric MeasureTheory Gromov.Targets Gromov.Nash
  Gromov.Lifting Gromov.Universal Gromov.Lorentz Gromov.Jets

namespace Gromov.EqualMetrics

/-! ### 1. Objective 3, Part 4: Non-immersion `C^0`-density at `(n, q) = (1, 1)` on `ℝ` and `S¹` -/

section Dim1NonImmersion

/-- Antiderivative of a smooth 1D function is smooth with exact derivative. -/
lemma contDiff_intervalIntegral {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun t => ∫ u in (0 : ℝ)..t, b u) ∧
    ∀ t, deriv (fun s => ∫ u in (0 : ℝ)..s, b u) t = b t := by
  let B : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, b u
  have hhas : ∀ t : ℝ, HasDerivAt B (b t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hb.continuous.intervalIntegrable 0 t)
      (hb.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hb.continuous.continuousAt
  have hdiff : Differentiable ℝ B := fun t => (hhas t).differentiableAt
  have hderiv : deriv B = b := funext fun t => (hhas t).deriv
  have hcd : ∀ k : ℕ, ContDiff ℝ k B := by
    intro k
    induction k with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ k _ =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨hdiff, fun h => by simp at h, by rw [hderiv]; exact hb.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  exact ⟨contDiff_infty.mpr hcd, fun t => congrFun hderiv t⟩

/-- Pair of disjointly supported normalized smooth step functions `B₁, B₂ : ℝ → ℝ` on `[0, 1]`. -/
lemma exists_disjoint_step_pair :
    ∃ B₁ B₂ : ℝ → ℝ,
      ContDiff ℝ ∞ B₁ ∧ ContDiff ℝ ∞ B₂ ∧
      (∀ t, deriv B₁ t * deriv B₂ t = 0) ∧
      (∀ t ≤ (1 : ℝ) / 8, B₁ t = 0 ∧ B₂ t = 0) ∧
      (∀ t ≥ (7 : ℝ) / 8, B₁ t = 1 ∧ B₂ t = 1) ∧
      (∀ t, 0 ≤ B₁ t ∧ B₁ t ≤ 1 ∧ 0 ≤ B₂ t ∧ B₂ t ≤ 1) := by
  let β₁ : ContDiffBump ((1 : ℝ) / 4) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let β₂ : ContDiffBump ((3 : ℝ) / 4) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  -- Helper: positive integral of a bump supported in `(a - 1/8, a + 1/8) ⊂ (0, 1)`
  have hpos_int : ∀ (c : ℝ) (hc1 : (3 : ℝ) / 16 ≤ c) (hc2 : c ≤ 13 / 16),
      let β : ContDiffBump c := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
      0 < ∫ u in (0 : ℝ)..1, β u := by
    intro c hc1 hc2 β
    have hci (a d : ℝ) : IntervalIntegrable β volume a d := β.continuous.intervalIntegrable a d
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (c - 1 / 16)) (hci (c - 1 / 16) (c + 1 / 16))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (c + 1 / 16)) (hci (c + 1 / 16) 1)
    have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..(c - 1 / 16), β u :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => β.nonneg
    have hnn3 : 0 ≤ ∫ u in (c + 1 / 16 : ℝ)..1, β u :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => β.nonneg
    have hmid : ∫ u in (c - 1 / 16 : ℝ)..(c + 1 / 16), β u = 1 / 8 := by
      have heq : EqOn (β : ℝ → ℝ) (fun _ => (1 : ℝ)) (uIcc (c - 1 / 16) (c + 1 / 16)) := by
        intro u hu
        rw [uIcc_of_le (by linarith)] at hu
        apply β.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp only [β]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    linarith
  let I₁ : ℝ := ∫ u in (0 : ℝ)..1, β₁ u
  let I₂ : ℝ := ∫ u in (0 : ℝ)..1, β₂ u
  have hI₁ : 0 < I₁ := hpos_int (1 / 4) (by norm_num) (by norm_num)
  have hI₂ : 0 < I₂ := hpos_int (3 / 4) (by norm_num) (by norm_num)
  let b₁ : ℝ → ℝ := fun u => β₁ u / I₁
  let b₂ : ℝ → ℝ := fun u => β₂ u / I₂
  have hb₁_cd : ContDiff ℝ ∞ b₁ := β₁.contDiff.div_const I₁
  have hb₂_cd : ContDiff ℝ ∞ b₂ := β₂.contDiff.div_const I₂
  have hb₁_nn : ∀ u, 0 ≤ b₁ u := fun u => div_nonneg β₁.nonneg (le_of_lt hI₁)
  have hb₂_nn : ∀ u, 0 ≤ b₂ u := fun u => div_nonneg β₂.nonneg (le_of_lt hI₂)
  have hb₁_supp : ∀ u, (u ≤ 1 / 8 ∨ 3 / 8 ≤ u) → b₁ u = 0 := by
    intro u hu
    have h0 : β₁ u = 0 := by
      apply β₁.zero_of_le_dist
      rw [Real.dist_eq]
      dsimp only [β₁]
      rcases hu with hlo | hhi
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [b₁, h0]
  have hb₂_supp : ∀ u, (u ≤ 5 / 8 ∨ 7 / 8 ≤ u) → b₂ u = 0 := by
    intro u hu
    have h0 : β₂ u = 0 := by
      apply β₂.zero_of_le_dist
      rw [Real.dist_eq]
      dsimp only [β₂]
      rcases hu with hlo | hhi
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [b₂, h0]
  let B₁ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, b₁ u
  let B₂ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, b₂ u
  have hB₁_int1 : B₁ 1 = 1 := by
    simp only [B₁, b₁, intervalIntegral.integral_div]
    exact div_self (ne_of_gt hI₁)
  have hB₂_int1 : B₂ 1 = 1 := by
    simp only [B₂, b₂, intervalIntegral.integral_div]
    exact div_self (ne_of_gt hI₂)
  -- Helper: general step properties for any smooth nonnegative `b` supported in `(1/8, 7/8)` with `∫ 0..1 b = 1`
  have hstep : ∀ (b : ℝ → ℝ), ContDiff ℝ ∞ b → (∀ u, 0 ≤ b u) →
      (∀ u, (u ≤ 1 / 8 ∨ 7 / 8 ≤ u) → b u = 0) → (∫ u in (0 : ℝ)..1, b u) = 1 →
      let B := fun t => ∫ u in (0 : ℝ)..t, b u
      (∀ t ≤ (1 : ℝ) / 8, B t = 0) ∧ (∀ t ≥ (7 : ℝ) / 8, B t = 1) ∧ (∀ t, 0 ≤ B t ∧ B t ≤ 1) := by
    intro b hb hnn hsupp hint1 B
    have hlo : ∀ t ≤ (1 : ℝ) / 8, B t = 0 := by
      intro t ht
      have hzero : EqOn b (fun _ => 0) (uIcc 0 t) := by
        intro u hu
        apply hsupp u
        left
        rcases le_total 0 t with h0t | ht0
        · rw [uIcc_of_le h0t] at hu; linarith [hu.2]
        · rw [uIcc_of_ge ht0] at hu; linarith [hu.2]
      change ∫ u in (0 : ℝ)..t, b u = 0
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    have hhi : ∀ t ≥ (7 : ℝ) / 8, B t = 1 := by
      intro t ht
      have hzero : EqOn b (fun _ => 0) (uIcc t 1) := by
        intro u hu
        apply hsupp u
        right
        rcases le_total t 1 with ht1 | h1t
        · rw [uIcc_of_le ht1] at hu; linarith [hu.1]
        · rw [uIcc_of_ge h1t] at hu; linarith [hu.1]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hb.continuous.intervalIntegrable (μ := volume) 0 t)
        (hb.continuous.intervalIntegrable (μ := volume) t 1)
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, add_zero] at hadd
      exact hadd.trans hint1
    refine ⟨hlo, hhi, fun t => ?_⟩
    by_cases h1 : t ≤ 1 / 8
    · rw [hlo t h1]; exact ⟨le_rfl, zero_le_one⟩
    · by_cases h2 : 7 / 8 ≤ t
      · rw [hhi t h2]; exact ⟨zero_le_one, le_rfl⟩
      · push Not at h1 h2
        have hnn_B : 0 ≤ B t := intervalIntegral.integral_nonneg (by linarith) fun _ _ => hnn _
        have hrem : 0 ≤ ∫ u in t..1, b u := intervalIntegral.integral_nonneg (by linarith) fun _ _ => hnn _
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hb.continuous.intervalIntegrable (μ := volume) 0 t)
          (hb.continuous.intervalIntegrable (μ := volume) t 1)
        exact ⟨hnn_B, by linarith⟩
  have hs1 := hstep b₁ hb₁_cd hb₁_nn (fun u hu => hb₁_supp u (hu.imp id (by intro h; linarith))) hB₁_int1
  have hs2 := hstep b₂ hb₂_cd hb₂_nn (fun u hu => hb₂_supp u (hu.imp (by intro h; linarith) id)) hB₂_int1
  refine ⟨B₁, B₂, (contDiff_intervalIntegral hb₁_cd).1, (contDiff_intervalIntegral hb₂_cd).1, ?_,
    fun t ht => ⟨hs1.1 t ht, hs2.1 t ht⟩,
    fun t ht => ⟨hs1.2.1 t ht, hs2.2.1 t ht⟩,
    fun t => ⟨(hs1.2.2 t).1, (hs1.2.2 t).2, (hs2.2.2 t).1, (hs2.2.2 t).2⟩⟩
  intro t
  rw [(contDiff_intervalIntegral hb₁_cd).2 t, (contDiff_intervalIntegral hb₂_cd).2 t]
  by_cases ht : t ≤ 1 / 2
  · rw [hb₂_supp t (Or.inl (by linarith)), mul_zero]
  · rw [hb₁_supp t (Or.inr (by linarith)), zero_mul]

/-- Objective 3, Part 4 (compact `S¹` part): `1`-periodic equal-metric `C^0`-density at `(1, 1)`. -/
lemma gromov78_dim1_circle (f₁₀ f₂₀ : ℝ → ℝ) (ε : ℝ)
    (hf₁₀ : Continuous f₁₀) (hf₂₀ : Continuous f₂₀)
    (hp₁₀ : Function.Periodic f₁₀ 1) (hp₂₀ : Function.Periodic f₂₀ 1) (hε : 0 < ε) :
    ∃ f₁ f₂ : ℝ → ℝ, ContDiff ℝ ∞ f₁ ∧ ContDiff ℝ ∞ f₂ ∧
      Function.Periodic f₁ 1 ∧ Function.Periodic f₂ 1 ∧
      (∀ t, (deriv f₁ t)^2 = (deriv f₂ t)^2) ∧
      (∀ t, |f₁ t - f₁₀ t| < ε ∧ |f₂ t - f₂₀ t| < ε) := by
  obtain ⟨B₁, B₂, hB₁_cd, hB₂_cd, hdisj, hB_lo, hB_hi, hB_bnd⟩ := exists_disjoint_step_pair
  -- Uniform continuity of `f₁₀, f₂₀` on compact `[0, 2]` gives global `δ > 0` by `1`-periodicity!
  have huc₁ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hf₁₀.continuousOn
  have huc₂ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hf₂₀.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc₁ huc₂
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := huc₁ (ε / 4) (by linarith)
  obtain ⟨δ₂, hδ₂, hbd₂⟩ := huc₂ (ε / 4) (by linarith)
  let δ : ℝ := min 1 (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁ hδ₂)
  -- Pick `N ≥ 1` with `h := 1 / N < δ`!
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max 1 N₀
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hN_pos_R
  have hh_lt_δ : h < δ := by
    have hgt : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right _ _))
    rw [show h = 1 / (N : ℝ) from rfl, div_lt_iff₀ hN_pos_R]
    have := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  have hh_le1 : h ≤ 1 := le_of_lt (lt_of_lt_of_le hh_lt_δ (min_le_left _ _))
  -- Global oscillation bound for `|t - s| ≤ h`:
  have hosc : ∀ {f₀ : ℝ → ℝ}, Function.Periodic f₀ 1 →
      (∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2, |x - y| < δ → |f₀ x - f₀ y| < ε / 4) →
      ∀ s t : ℝ, 0 ≤ t - s → t - s ≤ h → |f₀ t - f₀ s| < ε / 4 := by
    intro f₀ hp hbd s t hlo hhi
    let m : ℤ := ⌊s⌋
    let s' : ℝ := s - (m : ℝ)
    let t' : ℝ := t - (m : ℝ)
    have hs'_mem : s' ∈ Icc (0 : ℝ) 2 := ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
    have ht'_mem : t' ∈ Icc (0 : ℝ) 2 := ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
    have hdiff : |t' - s'| < δ := by
      have : t' - s' = t - s := by dsimp [s', t']; ring
      rw [this, abs_of_nonneg hlo]
      exact lt_of_le_of_lt hhi hh_lt_δ
    have hf_s : f₀ s' = f₀ s := by
      have h1 := hp.int_mul (-m) s
      have heq : s + (-m : ℤ) * 1 = s' := by dsimp [s']; push_cast; ring
      rwa [heq] at h1
    have hf_t : f₀ t' = f₀ t := by
      have h1 := hp.int_mul (-m) t
      have heq : t + (-m : ℤ) * 1 = t' := by dsimp [t']; push_cast; ring
      rwa [heq] at h1
    rw [← hf_t, ← hf_s]
    exact hbd t' ht'_mem s' hs'_mem hdiff
  have hosc₁ : ∀ s t : ℝ, 0 ≤ t - s → t - s ≤ h → |f₁₀ t - f₁₀ s| < ε / 4 :=
    hosc hp₁₀ fun x hx y hy hd => by
      have hd1 : dist x y < δ₁ :=
        lt_of_lt_of_le (by rwa [Real.dist_eq]) (le_trans (min_le_right 1 (min δ₁ δ₂)) (min_le_left δ₁ δ₂))
      simpa [Real.dist_eq] using hbd₁ x hx y hy hd1
  have hosc₂ : ∀ s t : ℝ, 0 ≤ t - s → t - s ≤ h → |f₂₀ t - f₂₀ s| < ε / 4 :=
    hosc hp₂₀ fun x hx y hy hd => by
      have hd2 : dist x y < δ₂ :=
        lt_of_lt_of_le (by rwa [Real.dist_eq]) (le_trans (min_le_right 1 (min δ₁ δ₂)) (min_le_right δ₁ δ₂))
      simpa [Real.dist_eq] using hbd₂ x hx y hy hd2
  -- Define piecewise cell formulas `g₁ k t` and `g₂ k t` and global `f₁, f₂`!
  let Δ₁ : ℤ → ℝ := fun k => f₁₀ (((k + 1 : ℤ) : ℝ) * h) - f₁₀ ((k : ℝ) * h)
  let Δ₂ : ℤ → ℝ := fun k => f₂₀ (((k + 1 : ℤ) : ℝ) * h) - f₂₀ ((k : ℝ) * h)
  let g₁ : ℤ → ℝ → ℝ := fun k t =>
    f₁₀ ((k : ℝ) * h) + ((Δ₁ k + Δ₂ k) / 2) * B₁ ((t - (k : ℝ) * h) / h) +
      ((Δ₁ k - Δ₂ k) / 2) * B₂ ((t - (k : ℝ) * h) / h)
  let g₂ : ℤ → ℝ → ℝ := fun k t =>
    f₂₀ ((k : ℝ) * h) + ((Δ₁ k + Δ₂ k) / 2) * B₁ ((t - (k : ℝ) * h) / h) -
      ((Δ₁ k - Δ₂ k) / 2) * B₂ ((t - (k : ℝ) * h) / h)
  let f₁ : ℝ → ℝ := fun t => g₁ ⌊t / h⌋ t
  let f₂ : ℝ → ℝ := fun t => g₂ ⌊t / h⌋ t
  -- Local representation at every `t : ℝ`: either locally constant near grid point `k * h` or `= g_m k` on `(k*h, (k+1)*h)`!
  have hloc_rep : ∀ t : ℝ,
      (∃ c₁ c₂ : ℝ, f₁ =ᶠ[𝓝 t] (fun _ => c₁) ∧ f₂ =ᶠ[𝓝 t] (fun _ => c₂)) ∨
      (∃ k : ℤ, f₁ =ᶠ[𝓝 t] g₁ k ∧ f₂ =ᶠ[𝓝 t] g₂ k) := by
    intro t
    let k : ℤ := ⌊t / h⌋
    have hlo : (k : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp (Int.floor_le (t / h))
    have hhi : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / h))
    by_cases hgrid : t = (k : ℝ) * h
    · left
      refine ⟨f₁₀ ((k : ℝ) * h), f₂₀ ((k : ℝ) * h), ?_, ?_⟩
      · have hopen : IsOpen (Ioo ((k : ℝ) * h - h / 8) ((k : ℝ) * h + h / 8)) := isOpen_Ioo
        have htmem : t ∈ Ioo ((k : ℝ) * h - h / 8) ((k : ℝ) * h + h / 8) := by
          rw [hgrid]; exact ⟨by linarith, by linarith⟩
        filter_upwards [hopen.mem_nhds htmem] with s hs
        by_cases hge : (k : ℝ) * h ≤ s
        · have hfl : ⌊s / h⌋ = k := Int.floor_eq_iff.mpr
            ⟨(le_div_iff₀ hh_pos).mpr hge, (div_lt_iff₀ hh_pos).mpr (by linarith [hs.2])⟩
          have hu : (s - (k : ℝ) * h) / h ≤ 1 / 8 := (div_le_iff₀ hh_pos).mpr (by linarith [hs.2])
          simp [f₁, g₁, hfl, (hB_lo _ hu).1, (hB_lo _ hu).2]
        · push Not at hge
          have hfl : ⌊s / h⌋ = k - 1 := Int.floor_eq_iff.mpr
            ⟨(le_div_iff₀ hh_pos).mpr (by push_cast; linarith [hs.1]),
             (div_lt_iff₀ hh_pos).mpr (by push_cast; linarith)⟩
          have hu : (7 : ℝ) / 8 ≤ (s - ((k - 1 : ℤ) : ℝ) * h) / h :=
            (le_div_iff₀ hh_pos).mpr (by push_cast; linarith [hs.1])
          simp only [f₁, g₁, hfl, (hB_hi _ hu).1, (hB_hi _ hu).2, mul_one, Δ₁, Δ₂]
          have hkp : ((k - 1 + 1 : ℤ) : ℝ) = (k : ℝ) := by push_cast; ring
          rw [hkp]; ring
      · have hopen : IsOpen (Ioo ((k : ℝ) * h - h / 8) ((k : ℝ) * h + h / 8)) := isOpen_Ioo
        have htmem : t ∈ Ioo ((k : ℝ) * h - h / 8) ((k : ℝ) * h + h / 8) := by
          rw [hgrid]; exact ⟨by linarith, by linarith⟩
        filter_upwards [hopen.mem_nhds htmem] with s hs
        by_cases hge : (k : ℝ) * h ≤ s
        · have hfl : ⌊s / h⌋ = k := Int.floor_eq_iff.mpr
            ⟨(le_div_iff₀ hh_pos).mpr hge, (div_lt_iff₀ hh_pos).mpr (by linarith [hs.2])⟩
          have hu : (s - (k : ℝ) * h) / h ≤ 1 / 8 := (div_le_iff₀ hh_pos).mpr (by linarith [hs.2])
          simp [f₂, g₂, hfl, (hB_lo _ hu).1, (hB_lo _ hu).2]
        · push Not at hge
          have hfl : ⌊s / h⌋ = k - 1 := Int.floor_eq_iff.mpr
            ⟨(le_div_iff₀ hh_pos).mpr (by push_cast; linarith [hs.1]),
             (div_lt_iff₀ hh_pos).mpr (by push_cast; linarith)⟩
          have hu : (7 : ℝ) / 8 ≤ (s - ((k - 1 : ℤ) : ℝ) * h) / h :=
            (le_div_iff₀ hh_pos).mpr (by push_cast; linarith [hs.1])
          simp only [f₂, g₂, hfl, (hB_hi _ hu).1, (hB_hi _ hu).2, mul_one, Δ₁, Δ₂]
          have hkp : ((k - 1 + 1 : ℤ) : ℝ) = (k : ℝ) := by push_cast; ring
          rw [hkp]; ring
    · right
      have hgt : (k : ℝ) * h < t := lt_of_le_of_ne hlo (Ne.symm hgrid)
      have hopen : IsOpen (Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h)) := isOpen_Ioo
      have hfl_on : ∀ s ∈ Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h), ⌊s / h⌋ = k := fun s hs =>
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hh_pos).mpr (le_of_lt hs.1), (div_lt_iff₀ hh_pos).mpr hs.2⟩
      refine ⟨k, ?_, ?_⟩
      · filter_upwards [hopen.mem_nhds ⟨hgt, hhi⟩] with s hs
        simp [f₁, hfl_on s hs]
      · filter_upwards [hopen.mem_nhds ⟨hgt, hhi⟩] with s hs
        simp [f₂, hfl_on s hs]
  have hg₁_cd (k : ℤ) : ContDiff ℝ ∞ (g₁ k) := by
    have haff : ContDiff ℝ ∞ (fun t : ℝ => (t - (k : ℝ) * h) / h) :=
      (contDiff_id.sub contDiff_const).div_const h
    exact (contDiff_const.add (contDiff_const.mul (hB₁_cd.comp haff))).add
      (contDiff_const.mul (hB₂_cd.comp haff))
  have hg₂_cd (k : ℤ) : ContDiff ℝ ∞ (g₂ k) := by
    have haff : ContDiff ℝ ∞ (fun t : ℝ => (t - (k : ℝ) * h) / h) :=
      (contDiff_id.sub contDiff_const).div_const h
    exact (contDiff_const.add (contDiff_const.mul (hB₁_cd.comp haff))).sub
      (contDiff_const.mul (hB₂_cd.comp haff))
  -- Verify `ContDiff ℝ ∞ f₁`, `ContDiff ℝ ∞ f₂`, periodicity, equal metric, and `C^0` proximity!
  refine ⟨f₁, f₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    rcases hloc_rep t with ⟨c₁, _, h1, _⟩ | ⟨k, h1, _⟩
    · exact contDiffAt_const.congr_of_eventuallyEq h1
    · exact (hg₁_cd k).contDiffAt.congr_of_eventuallyEq h1
  · rw [contDiff_iff_contDiffAt]
    intro t
    rcases hloc_rep t with ⟨_, c₂, _, h2⟩ | ⟨k, _, h2⟩
    · exact contDiffAt_const.congr_of_eventuallyEq h2
    · exact (hg₂_cd k).contDiffAt.congr_of_eventuallyEq h2
  · intro t
    have hdiv : (t + 1) / h = t / h + (N : ℤ) := by
      simp only [h, Int.cast_natCast]; field_simp [ne_of_gt hN_pos_R]
    have hfl : ⌊(t + 1) / h⌋ = ⌊t / h⌋ + (N : ℤ) := by
      rw [hdiv, Int.floor_add_intCast]
    have hshift (m : ℤ) : ((m + (N : ℤ) : ℤ) : ℝ) * h = (m : ℝ) * h + 1 := by
      simp only [h, Int.cast_add, Int.cast_natCast]
      field_simp [ne_of_gt hN_pos_R]
    have hΔ₁ : Δ₁ (⌊t / h⌋ + (N : ℤ)) = Δ₁ ⌊t / h⌋ := by
      simp only [Δ₁]
      have h1 : (⌊t / h⌋ + (N : ℤ) + 1 : ℤ) = (⌊t / h⌋ + 1) + (N : ℤ) := by ring
      rw [h1, hshift, hshift, hp₁₀, hp₁₀]
    have hΔ₂ : Δ₂ (⌊t / h⌋ + (N : ℤ)) = Δ₂ ⌊t / h⌋ := by
      simp only [Δ₂]
      have h1 : (⌊t / h⌋ + (N : ℤ) + 1 : ℤ) = (⌊t / h⌋ + 1) + (N : ℤ) := by ring
      rw [h1, hshift, hshift, hp₂₀, hp₂₀]
    have harg : (t + 1 - ((⌊t / h⌋ + (N : ℤ) : ℤ) : ℝ) * h) / h = (t - (⌊t / h⌋ : ℝ) * h) / h := by
      rw [hshift]; ring
    simp only [f₁, g₁, hfl, hΔ₁, hΔ₂, harg]
    rw [hshift, hp₁₀]
  · intro t
    have hdiv : (t + 1) / h = t / h + (N : ℤ) := by
      simp only [h, Int.cast_natCast]; field_simp [ne_of_gt hN_pos_R]
    have hfl : ⌊(t + 1) / h⌋ = ⌊t / h⌋ + (N : ℤ) := by
      rw [hdiv, Int.floor_add_intCast]
    have hshift (m : ℤ) : ((m + (N : ℤ) : ℤ) : ℝ) * h = (m : ℝ) * h + 1 := by
      simp only [h, Int.cast_add, Int.cast_natCast]
      field_simp [ne_of_gt hN_pos_R]
    have hΔ₁ : Δ₁ (⌊t / h⌋ + (N : ℤ)) = Δ₁ ⌊t / h⌋ := by
      simp only [Δ₁]
      have h1 : (⌊t / h⌋ + (N : ℤ) + 1 : ℤ) = (⌊t / h⌋ + 1) + (N : ℤ) := by ring
      rw [h1, hshift, hshift, hp₁₀, hp₁₀]
    have hΔ₂ : Δ₂ (⌊t / h⌋ + (N : ℤ)) = Δ₂ ⌊t / h⌋ := by
      simp only [Δ₂]
      have h1 : (⌊t / h⌋ + (N : ℤ) + 1 : ℤ) = (⌊t / h⌋ + 1) + (N : ℤ) := by ring
      rw [h1, hshift, hshift, hp₂₀, hp₂₀]
    have harg : (t + 1 - ((⌊t / h⌋ + (N : ℤ) : ℤ) : ℝ) * h) / h = (t - (⌊t / h⌋ : ℝ) * h) / h := by
      rw [hshift]; ring
    simp only [f₂, g₂, hfl, hΔ₁, hΔ₂, harg]
    rw [hshift, hp₂₀]
  · intro t
    rcases hloc_rep t with ⟨c₁, c₂, h1, h2⟩ | ⟨k, h1, h2⟩
    · rw [h1.deriv_eq, h2.deriv_eq, deriv_const, deriv_const]
    · rw [h1.deriv_eq, h2.deriv_eq]
      let u : ℝ := (t - (k : ℝ) * h) / h
      have haff_d : HasDerivAt (fun s : ℝ => (s - (k : ℝ) * h) / h) (1 / h) t :=
        ((hasDerivAt_id t).sub_const _).div_const h
      have hdB₁ : HasDerivAt (fun s => B₁ ((s - (k : ℝ) * h) / h)) (deriv B₁ u * (1 / h)) t :=
        ((hB₁_cd.differentiable (by simp) u).hasDerivAt).comp t haff_d
      have hdB₂ : HasDerivAt (fun s => B₂ ((s - (k : ℝ) * h) / h)) (deriv B₂ u * (1 / h)) t :=
        ((hB₂_cd.differentiable (by simp) u).hasDerivAt).comp t haff_d
      have hdg₁ : deriv (g₁ k) t =
          ((Δ₁ k + Δ₂ k) / 2) * (deriv B₁ u * (1 / h)) +
          ((Δ₁ k - Δ₂ k) / 2) * (deriv B₂ u * (1 / h)) := by
        have hhd : HasDerivAt (g₁ k) (0 + ((Δ₁ k + Δ₂ k) / 2) * (deriv B₁ u * (1 / h)) +
            ((Δ₁ k - Δ₂ k) / 2) * (deriv B₂ u * (1 / h))) t :=
          ((hasDerivAt_const t (f₁₀ ((k : ℝ) * h))).add (hdB₁.const_mul ((Δ₁ k + Δ₂ k) / 2))).add
            (hdB₂.const_mul ((Δ₁ k - Δ₂ k) / 2))
        simpa using hhd.deriv
      have hdg₂ : deriv (g₂ k) t =
          ((Δ₁ k + Δ₂ k) / 2) * (deriv B₁ u * (1 / h)) -
          ((Δ₁ k - Δ₂ k) / 2) * (deriv B₂ u * (1 / h)) := by
        have hhd : HasDerivAt (g₂ k) (0 + ((Δ₁ k + Δ₂ k) / 2) * (deriv B₁ u * (1 / h)) -
            ((Δ₁ k - Δ₂ k) / 2) * (deriv B₂ u * (1 / h))) t :=
          ((hasDerivAt_const t (f₂₀ ((k : ℝ) * h))).add (hdB₁.const_mul ((Δ₁ k + Δ₂ k) / 2))).sub
            (hdB₂.const_mul ((Δ₁ k - Δ₂ k) / 2))
        simpa using hhd.deriv
      rw [hdg₁, hdg₂]
      have hzero : deriv B₁ u * deriv B₂ u = 0 := hdisj u
      calc (((Δ₁ k + Δ₂ k) / 2) * (deriv B₁ u * (1 / h)) + ((Δ₁ k - Δ₂ k) / 2) * (deriv B₂ u * (1 / h))) ^ 2
        _ = (((Δ₁ k + Δ₂ k) / 2) * (deriv B₁ u * (1 / h)) - ((Δ₁ k - Δ₂ k) / 2) * (deriv B₂ u * (1 / h))) ^ 2 +
            4 * ((Δ₁ k + Δ₂ k) / 2) * ((Δ₁ k - Δ₂ k) / 2) * (1 / h) ^ 2 * (deriv B₁ u * deriv B₂ u) := by ring
        _ = _ := by rw [hzero, mul_zero, add_zero]
  · intro t
    let k : ℤ := ⌊t / h⌋
    let u : ℝ := (t - (k : ℝ) * h) / h
    have hlo : (k : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp (Int.floor_le (t / h))
    have hhi : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / h))
    have hΔ₁_bd : |Δ₁ k| < ε / 4 := by
      have h1 := hosc₁ ((k : ℝ) * h) (((k + 1 : ℤ) : ℝ) * h)
        (by push_cast; linarith) (by push_cast; linarith)
      simpa [Δ₁] using h1
    have hΔ₂_bd : |Δ₂ k| < ε / 4 := by
      have h2 := hosc₂ ((k : ℝ) * h) (((k + 1 : ℤ) : ℝ) * h)
        (by push_cast; linarith) (by push_cast; linarith)
      simpa [Δ₂] using h2
    have hcur₁ : |f₁₀ t - f₁₀ ((k : ℝ) * h)| < ε / 4 :=
      hosc₁ ((k : ℝ) * h) t (by linarith) (by linarith)
    have hcur₂ : |f₂₀ t - f₂₀ ((k : ℝ) * h)| < ε / 4 :=
      hosc₂ ((k : ℝ) * h) t (by linarith) (by linarith)
    rcases hB_bnd u with ⟨hB₁0, hB₁1, hB₂0, hB₂1⟩
    have hcomb_bd (s : ℝ) (hs : |s| = 1) :
        |((Δ₁ k + Δ₂ k) / 2) * B₁ u + s * (((Δ₁ k - Δ₂ k) / 2) * B₂ u)| < ε / 2 := by
      have h1 : |((Δ₁ k + Δ₂ k) / 2) * B₁ u + s * (((Δ₁ k - Δ₂ k) / 2) * B₂ u)| ≤
          |((Δ₁ k + Δ₂ k) / 2)| * |B₁ u| + |s| * (|((Δ₁ k - Δ₂ k) / 2)| * |B₂ u|) :=
        (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul, abs_mul]))
      rw [hs, one_mul, abs_of_nonneg hB₁0, abs_of_nonneg hB₂0] at h1
      have ha1 : |(Δ₁ k + Δ₂ k) / 2| ≤ (|Δ₁ k| + |Δ₂ k|) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      have ha2 : |(Δ₁ k - Δ₂ k) / 2| ≤ (|Δ₁ k| + |Δ₂ k|) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      have h2 : |(Δ₁ k + Δ₂ k) / 2| * B₁ u ≤ (|Δ₁ k| + |Δ₂ k|) / 2 :=
        (mul_le_mul_of_nonneg_left hB₁1 (abs_nonneg _)).trans (by linarith)
      have h3 : |(Δ₁ k - Δ₂ k) / 2| * B₂ u ≤ (|Δ₁ k| + |Δ₂ k|) / 2 :=
        (mul_le_mul_of_nonneg_left hB₂1 (abs_nonneg _)).trans (by linarith)
      linarith
    constructor
    · have hdiff : f₁ t - f₁₀ t =
          (((Δ₁ k + Δ₂ k) / 2) * B₁ u + 1 * (((Δ₁ k - Δ₂ k) / 2) * B₂ u)) - (f₁₀ t - f₁₀ ((k : ℝ) * h)) := by
        simp only [f₁, g₁, k, u]; ring
      rw [hdiff]
      have htri := abs_sub (((Δ₁ k + Δ₂ k) / 2) * B₁ u + 1 * (((Δ₁ k - Δ₂ k) / 2) * B₂ u)) (f₁₀ t - f₁₀ ((k : ℝ) * h))
      have hb := hcomb_bd 1 (by norm_num)
      linarith
    · have hdiff : f₂ t - f₂₀ t =
          (((Δ₁ k + Δ₂ k) / 2) * B₁ u + (-1) * (((Δ₁ k - Δ₂ k) / 2) * B₂ u)) - (f₂₀ t - f₂₀ ((k : ℝ) * h)) := by
        simp only [f₂, g₂, k, u]; ring
      rw [hdiff]
      have htri := abs_sub (((Δ₁ k + Δ₂ k) / 2) * B₁ u + (-1) * (((Δ₁ k - Δ₂ k) / 2) * B₂ u)) (f₂₀ t - f₂₀ ((k : ℝ) * h))
      have hb := hcomb_bd (-1) (by norm_num)
      linarith

/-- Main Theorem 3D-1 (`Gromov78Dim1NonImmersion`): `(n, q) = (1, 1)` non-immersion `C^0`-density
on BOTH open `ℝ` and compact `S¹`. -/
theorem gromov78_dim1_non_immersion : Gromov78Dim1NonImmersion := by
  refine ⟨?_, gromov78_dim1_circle⟩
  intro f₁₀ f₂₀ K ε hf₁₀ hf₂₀ hK hε
  -- Enclose compact `K ⊂ R 1` in `[-M, M]` with `M ≥ 1`!
  obtain ⟨Rad, hR⟩ := hK.isBounded.subset_closedBall (0 : R 1)
  let M : ℝ := max 1 Rad
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKM : ∀ x ∈ K, |x 0| ≤ M := fun x hx => by
    have h1 := mem_closedBall_zero_iff.mp (hR hx)
    have h2 : |x 0| ≤ ‖x‖ := by simpa using norm_le_pi_norm x 0
    exact h2.trans (h1.trans (le_max_right _ _))
  -- Build continuous `1`-periodic `h₁, h₂ : ℝ → ℝ` matching `f₁₀, f₂₀` on `[-M, M]`!
  let χ : ContDiffBump (0 : ℝ) := ⟨M, 3 * M / 2, hM_pos, by linarith⟩
  let wrap : ℝ → ℝ := fun s => (s - (⌊s⌋ : ℝ)) * (4 * M) - 2 * M
  let h₁ : ℝ → ℝ := fun s => χ (wrap s) * f₁₀ (fun _ => wrap s) 0
  let h₂ : ℝ → ℝ := fun s => χ (wrap s) * f₂₀ (fun _ => wrap s) 0
  have hcont_per : ∀ (f₀ : R 1 → R 1), Continuous f₀ →
      Continuous (fun s => χ (wrap s) * f₀ (fun _ => wrap s) 0) ∧
      Function.Periodic (fun s => χ (wrap s) * f₀ (fun _ => wrap s) 0) 1 := by
    intro f₀ hf₀
    have hper : Function.Periodic (fun s => χ (wrap s) * f₀ (fun _ => wrap s) 0) 1 := by
      intro s
      have hw : wrap (s + 1) = wrap s := by
        simp only [wrap, Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
      simp [hw]
    refine ⟨continuous_iff_continuousAt.mpr fun s => ?_, hper⟩
    by_cases hs : s = (⌊s⌋ : ℝ)
    · -- Near an integer `s = ⌊s⌋`, `|wrap u| ≥ 3M/2`, so `χ (wrap u) = 0` on a neighborhood!
      have hev : (fun u => χ (wrap u) * f₀ (fun _ => wrap u) 0) =ᶠ[𝓝 s] fun _ => 0 := by
        have hopen : IsOpen (Ioo (s - 1 / 8) (s + 1 / 8)) := isOpen_Ioo
        filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with u hu
        have hχ0 : χ (wrap u) = 0 := by
          apply χ.zero_of_le_dist
          rw [Real.dist_eq, sub_zero]
          dsimp only [χ]
          by_cases hge : s ≤ u
          · have hfl : ⌊u⌋ = ⌊s⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hu.2]⟩
            have hw : wrap u < -(3 * M / 2) := by
              simp only [wrap, hfl]; nlinarith [hu.2]
            rw [abs_of_nonpos (by linarith)]; linarith
          · push Not at hge
            have hfl : ⌊u⌋ = ⌊s⌋ - 1 := Int.floor_eq_iff.mpr
              ⟨by push_cast; linarith [hu.1], by push_cast; linarith⟩
            have hw : 3 * M / 2 < wrap u := by
              simp only [wrap, hfl]; push_cast; nlinarith [hu.1]
            rw [abs_of_nonneg (by linarith)]; linarith
        simp [hχ0]
      exact continuousAt_const.congr hev.symm
    · -- Away from integers, `⌊u⌋` is locally constant on `(⌊s⌋, ⌊s⌋ + 1)`!
      have hgt : (⌊s⌋ : ℝ) < s := lt_of_le_of_ne (Int.floor_le s) (Ne.symm hs)
      have hlt : s < (⌊s⌋ : ℝ) + 1 := Int.lt_floor_add_one s
      let g_loc : ℝ → ℝ := fun u =>
        χ ((u - (⌊s⌋ : ℝ)) * (4 * M) - 2 * M) * f₀ (fun _ => (u - (⌊s⌋ : ℝ)) * (4 * M) - 2 * M) 0
      have hg_cont : Continuous g_loc := by
        have hw_c : Continuous (fun u : ℝ => (u - (⌊s⌋ : ℝ)) * (4 * M) - 2 * M) :=
          ((continuous_id.sub continuous_const).mul continuous_const).sub continuous_const
        exact (χ.continuous.comp hw_c).mul
          ((continuous_apply 0).comp (hf₀.comp (continuous_pi fun _ => hw_c)))
      have hev : (fun u => χ (wrap u) * f₀ (fun _ => wrap u) 0) =ᶠ[𝓝 s] g_loc := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩] with u hu
        have hfl : ⌊u⌋ = ⌊s⌋ := Int.floor_eq_iff.mpr ⟨le_of_lt hu.1, hu.2⟩
        simp only [wrap, g_loc]
        rw [hfl]
      exact hg_cont.continuousAt.congr hev.symm
  obtain ⟨hh₁_c, hh₁_p⟩ := hcont_per f₁₀ hf₁₀
  obtain ⟨hh₂_c, hh₂_p⟩ := hcont_per f₂₀ hf₂₀
  obtain ⟨F₁, F₂, hF₁_cd, hF₂_cd, _, _, hF_eq, hF_close⟩ :=
    gromov78_dim1_circle h₁ h₂ ε hh₁_c hh₂_c hh₁_p hh₂_p hε
  let f₁ : R 1 → R 1 := fun x _ => F₁ ((x 0 + 2 * M) / (4 * M))
  let f₂ : R 1 → R 1 := fun x _ => F₂ ((x 0 + 2 * M) / (4 * M))
  have haff_cd : ContDiff ℝ ∞ (fun x : R 1 => (x 0 + 2 * M) / (4 * M)) :=
    ((coordProj (0 : Fin 1)).contDiff.add contDiff_const).div_const (4 * M)
  have hf₁_cd : ContDiff ℝ ∞ f₁ := contDiff_pi.mpr fun _ => hF₁_cd.comp haff_cd
  have hf₂_cd : ContDiff ℝ ∞ f₂ := contDiff_pi.mpr fun _ => hF₂_cd.comp haff_cd
  refine ⟨f₁, f₂, smoothMap_rn_iff.mpr hf₁_cd, smoothMap_rn_iff.mpr hf₂_cd, ?_, ?_⟩
  · intro c x _
    rw [chart_rn_eq_refl c]
    change phi f₁ x = phi f₂ x
    funext i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    -- Compute `fderiv ℝ f_m x (basisVector 0) 0 = deriv F_m ((x 0 + 2M)/(4M)) / (4M)`!
    have hfd_val : ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F →
        fderiv ℝ (fun y : R 1 => (fun _ : Fin 1 => F ((y 0 + 2 * M) / (4 * M)))) x (basisVector 0) 0 =
          deriv F ((x 0 + 2 * M) / (4 * M)) * (1 / (4 * M)) := by
      intro F hF
      let L : R 1 →L[ℝ] ℝ := (1 / (4 * M)) • coordProj (0 : Fin 1)
      have haff_fd : HasFDerivAt (fun y : R 1 => (y 0 + 2 * M) / (4 * M)) L x := by
        have h1 : HasFDerivAt (fun y : R 1 => y 0 + 2 * M) (coordProj (0 : Fin 1)) x :=
          ((coordProj (0 : Fin 1)).hasFDerivAt).add_const (2 * M)
        have h2 := h1.const_mul (1 / (4 * M))
        have hfn : (fun y : R 1 => (1 / (4 * M)) * (y 0 + 2 * M)) = fun y => (y 0 + 2 * M) / (4 * M) :=
          funext fun y => by ring
        rw [hfn] at h2
        exact h2
      have hF_fd := ((hF.differentiable (by simp) ((x 0 + 2 * M) / (4 * M))).hasDerivAt).hasFDerivAt
      have hcomp := hF_fd.comp x haff_fd
      have hpi_fd : HasFDerivAt (fun y : R 1 => (fun _ : Fin 1 => F ((y 0 + 2 * M) / (4 * M))))
          (ContinuousLinearMap.pi fun _ : Fin 1 =>
            (ContinuousLinearMap.toSpanSingleton ℝ (deriv F ((x 0 + 2 * M) / (4 * M)))).comp L) x :=
        hasFDerivAt_pi.mpr fun _ => hcomp
      rw [hpi_fd.fderiv]
      simp [L, coordProj, basisVector]
      ring
    change (∑ r : Fin 1, fderiv ℝ f₁ x (basisVector 0) r * fderiv ℝ f₁ x (basisVector 0) r) =
      (∑ r : Fin 1, fderiv ℝ f₂ x (basisVector 0) r * fderiv ℝ f₂ x (basisVector 0) r)
    simp only [Fin.sum_univ_one]
    rw [hfd_val F₁ hF₁_cd, hfd_val F₂ hF₂_cd]
    have hsq := hF_eq ((x 0 + 2 * M) / (4 * M))
    calc (deriv F₁ ((x 0 + 2 * M) / (4 * M)) * (1 / (4 * M))) *
          (deriv F₁ ((x 0 + 2 * M) / (4 * M)) * (1 / (4 * M)))
      _ = (deriv F₁ ((x 0 + 2 * M) / (4 * M))) ^ 2 * (1 / (4 * M)) ^ 2 := by ring
      _ = (deriv F₂ ((x 0 + 2 * M) / (4 * M))) ^ 2 * (1 / (4 * M)) ^ 2 := by rw [hsq]
      _ = _ := by ring
  · intro x hx
    have hxM : |x 0| ≤ M := hKM x hx
    let s : ℝ := (x 0 + 2 * M) / (4 * M)
    have hs0 : 0 ≤ s := div_nonneg (by linarith [(abs_le.mp hxM).1]) (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith [(abs_le.mp hxM).2])
    have hfl : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hs0, by simpa using hs1⟩
    have hws : wrap s = x 0 := by
      simp only [wrap, hfl, Int.cast_zero, sub_zero, s]
      field_simp [ne_of_gt hM_pos]; ring
    have hχ1 : χ (wrap s) = 1 := by
      rw [hws]
      apply χ.one_of_mem_closedBall
      simpa [χ, Metric.mem_closedBall, Real.dist_eq] using hxM
    have hx_eq : (fun _ : Fin 1 => wrap s) = x := funext fun i => by rw [Fin.eq_zero i, hws]
    have hh₁s : h₁ s = f₁₀ x 0 := by simp [h₁, hχ1, hx_eq]
    have hh₂s : h₂ s = f₂₀ x 0 := by simp [h₂, hχ1, hx_eq]
    have hcl := hF_close s
    rw [hh₁s, hh₂s] at hcl
    have hnorm1 : ∀ (v : R 1), ‖v‖ = |v 0| := fun v =>
      le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg (v 0))).mpr fun i => by rw [Fin.eq_zero i]; rfl)
        (by simpa using norm_le_pi_norm v 0)
    constructor
    · rw [hnorm1]; simpa [f₁, s] using hcl.1
    · rw [hnorm1]; simpa [f₂, s] using hcl.2

end Dim1NonImmersion

/-! ### 2. Flat translation-chart `n`-torus `Torus n` and smooth `1`-periodic fitting map `ψ` -/

section TorusFitting

/-- Standard unit circle `ℝ / ℤ`. -/
abbrev S1 := AddCircle (1 : ℝ)

instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Standard `n`-torus `T^n = (ℝ / ℤ)^n`. -/
abbrev Torus (n : ℕ) := Fin n → S1

/-- Quotient projection `π : ℝ^n → T^n`. -/
def torusProj {n : ℕ} (x : R n) : Torus n := fun i => (x i : S1)

lemma torusProj_continuous (n : ℕ) : Continuous (torusProj (n := n)) :=
  continuous_pi fun i => continuous_quot_mk.comp (continuous_apply i)

lemma torusProj_periodic {n : ℕ} (x : R n) (i : Fin n) :
    torusProj (x + basisVector i) = torusProj x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [torusProj, Pi.add_apply, basisVector, Pi.single_eq_same]
    refine QuotientAddGroup.eq.mpr ?_
    have heq : -(x j + 1) + x j = (-1 : ℤ) • (1 : ℝ) := by norm_num
    rw [heq]
    exact ⟨-1, rfl⟩
  · simp [torusProj, basisVector, Pi.single_eq_of_ne hj]

/-- Local coordinate arc chart `S1 → ℝ` centered at `a : ℝ` with target `(a - 1/4, a + 1/4)`. -/
def arcChart (a : ℝ) : OpenPartialHomeomorph S1 ℝ where
  toFun y := (AddCircle.equivIco (1 : ℝ) (a - 1 / 2) y).val
  invFun x := (x : S1)
  source := ((↑) : ℝ → S1) '' Ioo (a - 1 / 4) (a + 1 / 4)
  target := Ioo (a - 1 / 4) (a + 1 / 4)
  map_source' := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_ico : x ∈ Ico (a - 1 / 2) (a - 1 / 2 + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa [AddCircle.equivIco_coe_eq hx_ico] using hx
  map_target' := fun x hx => ⟨x, hx, rfl⟩
  left_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_ico : x ∈ Ico (a - 1 / 2) (a - 1 / 2 + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [AddCircle.equivIco_coe_eq hx_ico]
  right_inv' := fun x hx => by
    have hx_ico : x ∈ Ico (a - 1 / 2) (a - 1 / 2 + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [AddCircle.equivIco_coe_eq hx_ico]
  open_source := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    rw [continuousOn_open_iff (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)]
    intro U hU
    have heq : (((↑) : ℝ → S1) '' Ioo (a - 1 / 4) (a + 1 / 4)) ∩
        (fun y : S1 => (AddCircle.equivIco (1 : ℝ) (a - 1 / 2) y).val) ⁻¹' U =
        ((↑) : ℝ → S1) '' (Ioo (a - 1 / 4) (a + 1 / 4) ∩ U) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hyU⟩
        have hx_ico : x ∈ Ico (a - 1 / 2) (a - 1 / 2 + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        simp only [mem_preimage, AddCircle.equivIco_coe_eq hx_ico] at hyU
        exact ⟨x, ⟨hx, hyU⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxU⟩, rfl⟩
        have hx_ico : x ∈ Ico (a - 1 / 2) (a - 1 / 2 + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact ⟨⟨x, hx, rfl⟩, by simpa [AddCircle.equivIco_coe_eq hx_ico] using hxU⟩
    rw [heq]
    exact QuotientAddGroup.isOpenMap_coe _ (isOpen_Ioo.inter hU)
  continuousOn_invFun := continuous_quot_mk.continuousOn

/-- Product coordinate chart on `Torus n` centered at `a : R n`. -/
def torusChart {n : ℕ} (a : R n) : OpenPartialHomeomorph (Torus n) (R n) where
  toFun p i := arcChart (a i) (p i)
  invFun := torusProj
  source := Set.pi Set.univ fun i => (arcChart (a i)).source
  target := Set.pi Set.univ fun i => (arcChart (a i)).target
  map_source' := fun _ hp i hi => (arcChart (a i)).map_source (hp i hi)
  map_target' := fun _ hx i hi => (arcChart (a i)).map_target (hx i hi)
  left_inv' := fun _ hp => funext fun i => (arcChart (a i)).left_inv (hp i trivial)
  right_inv' := fun _ hx => funext fun i => (arcChart (a i)).right_inv (hx i trivial)
  open_source := isOpen_set_pi finite_univ fun i _ => (arcChart (a i)).open_source
  open_target := isOpen_set_pi finite_univ fun i _ => (arcChart (a i)).open_target
  continuousOn_toFun := continuousOn_pi.mpr fun i =>
    (arcChart (a i)).continuousOn.comp (continuous_apply i).continuousOn fun _ hp => hp i trivial
  continuousOn_invFun := (torusProj_continuous n).continuousOn

instance torusChartedSpace (n : ℕ) : ChartedSpace (R n) (Torus n) where
  atlas := Set.range (torusChart (n := n))
  chartAt p := torusChart (fun i => (AddCircle.equivIco (1 : ℝ) 0 (p i)).val)
  mem_chart_source p := fun i _ => by
    refine ⟨(AddCircle.equivIco (1 : ℝ) 0 (p i)).val, ?_, AddCircle.coe_equivIco⟩
    exact ⟨by linarith, by linarith⟩
  chart_mem_atlas p := ⟨_, rfl⟩

/-- Every chart transition on `Torus n` is locally a constant integer translation, hence `C^∞`. -/
lemma torusChart_trans_smooth {n : ℕ} (a b : R n) :
    ContDiffOn ℝ ∞ ((torusChart a).symm.trans (torusChart b)) ((torusChart a).symm.trans (torusChart b)).source := by
  intro x hx
  have hmem : torusProj x ∈ (torusChart b).source := hx.2
  -- For each `i`, there is `y i ∈ Ioo (b i - 1/4) (b i + 1/4)` with `(y i : S1) = (x i : S1)`, so `y i - x i = k i : ℤ`!
  have hk_ex : ∀ i : Fin n, ∃ k : ℤ, x i + (k : ℝ) ∈ Ioo (b i - 1 / 4) (b i + 1 / 4) := by
    intro i
    rcases hmem i trivial with ⟨yi, hyi, hyi_eq⟩
    have hdiff : yi - x i ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have := QuotientAddGroup.eq.mp hyi_eq
      rw [neg_add_eq_sub] at this
      have hneg := (AddSubgroup.zmultiples (1 : ℝ)).neg_mem this
      simpa [neg_sub] using hneg
    rcases hdiff with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have heq : x i + (k : ℝ) = yi := by
      have : (k : ℝ) = yi - x i := by simpa using hk
      linarith
    rwa [heq]
  choose k hk using hk_ex
  let shift : R n := fun i => (k i : ℝ)
  have hev : ((torusChart a).symm.trans (torusChart b) : R n → R n) =ᶠ[𝓝 x] (fun w => w + shift) := by
    let U : Set (R n) := Set.pi Set.univ fun i => Ioo (b i - 1 / 4 - (k i : ℝ)) (b i + 1 / 4 - (k i : ℝ))
    have hU_open : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have hxU : x ∈ U := fun i _ => ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
    filter_upwards [hU_open.mem_nhds hxU] with w hw
    funext i
    have hwi : w i + (k i : ℝ) ∈ Ico (b i - 1 / 2) (b i - 1 / 2 + 1) :=
      ⟨by linarith [(hw i trivial).1], by linarith [(hw i trivial).2]⟩
    have hcoe : ((w i + (k i : ℝ) : ℝ) : S1) = (w i : S1) := by
      exact QuotientAddGroup.eq.mpr (by
        rw [neg_add_eq_sub]
        have : w i - (w i + (k i : ℝ)) = (-k i : ℤ) • (1 : ℝ) := by simp
        rw [this]; exact ⟨-k i, rfl⟩)
    change (AddCircle.equivIco (1 : ℝ) (b i - 1 / 2) (w i : S1)).val = w i + (k i : ℝ)
    rw [← hcoe, AddCircle.equivIco_coe_eq hwi]
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

instance torusIsManifold (n : ℕ) : IsManifold 𝓘(ℝ, R n) ∞ (Torus n) :=
  @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ ⟨by
    rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid] using torusChart_trans_smooth a b
    · have htarget : ((torusChart a).symm.trans (torusChart b)).target =
          ((torusChart b).symm.trans (torusChart a)).source := rfl
      have hsymm : (((torusChart a).symm.trans (torusChart b)).symm : R n → R n) =
          ((torusChart b).symm.trans (torusChart a) : R n → R n) := rfl
      simpa [contDiffPregroupoid, htarget, hsymm] using torusChart_trans_smooth b a⟩

/-- `ℤ^n`-periodicity predicate on `ℝ^n`. -/
def IsPeriodicZ {n : ℕ} {α : Type*} (f : R n → α) : Prop :=
  ∀ x (i : Fin n), f (x + basisVector i) = f x

lemma IsPeriodicZ.add_int_single {n : ℕ} {α : Type*} {f : R n → α} (hf : IsPeriodicZ f)
    (i : Fin n) (m : ℤ) : ∀ x : R n, f (x + (m : ℝ) • basisVector i) = f x := by
  induction m using Int.induction_on with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have heq : x + (((k : ℤ) + 1 : ℤ) : ℝ) • basisVector i =
        (x + ((k : ℤ) : ℝ) • basisVector i) + basisVector i := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [heq, hf, ih]
  | pred k ih =>
    intro x
    have hstep : f (x + ((-(k : ℤ) - 1 : ℤ) : ℝ) • basisVector i) =
        f ((x + ((-(k : ℤ) - 1 : ℤ) : ℝ) • basisVector i) + basisVector i) := (hf _ i).symm
    rw [hstep]
    have heq : (x + ((-(k : ℤ) - 1 : ℤ) : ℝ) • basisVector i) + basisVector i =
        x + ((-(k : ℤ) : ℤ) : ℝ) • basisVector i := by
      push_cast; rw [sub_smul, one_smul, add_assoc, sub_add_cancel]
    rw [heq]; exact ih x

lemma IsPeriodicZ.add_int {n : ℕ} {α : Type*} {f : R n → α} (hf : IsPeriodicZ f)
    (x : R n) (m : Fin n → ℤ) : f (x + fun i => (m i : ℝ)) = f x := by
  have hsum : (fun i : Fin n => (m i : ℝ)) = ∑ i : Fin n, (m i : ℝ) • basisVector i := by
    funext j; simp [basisVector, Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  have hgen : ∀ (s : Finset (Fin n)) (y : R n),
      f (y + ∑ i ∈ s, (m i : ℝ) • basisVector i) = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro y; simp
    | insert a s ha ih =>
      intro y
      rw [Finset.sum_insert ha, ← add_assoc, ih, hf.add_int_single a (m a)]
  exact hgen Finset.univ x

lemma IsPeriodicZ.exists_in_unitCube {n : ℕ} {α : Type*} {f : R n → α} (hf : IsPeriodicZ f)
    (x : R n) : ∃ y ∈ Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) 1), f x = f y := by
  let y : R n := fun i => x i - (⌊x i⌋ : ℝ)
  let m : Fin n → ℤ := fun i => ⌊x i⌋
  refine ⟨y, fun i _ => ⟨sub_nonneg.mpr (Int.floor_le (x i)),
      le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i)))⟩, ?_⟩
  have hx : x = y + fun i => (m i : ℝ) := by funext i; simp [y, m]
  conv_lhs => rw [hx]
  exact hf.add_int y m

lemma unitCube_isCompact (n : ℕ) :
    IsCompact (Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) 1)) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma IsPeriodicZ.bounded {n : ℕ} {F : Type} [NormedAddCommGroup F] {f : R n → F}
    (hc : Continuous f) (hp : IsPeriodicZ f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : R n, ‖f x‖ ≤ B := by
  have hne : (Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) 1)).Nonempty :=
    ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨y₀, _, hy₀⟩ := (unitCube_isCompact n).exists_isMaxOn hne hc.norm.continuousOn
  refine ⟨‖f y₀‖, norm_nonneg _, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hp.exists_in_unitCube x
  rw [hxy]
  exact hy₀ hy

lemma IsPeriodicZ.pos_min {n : ℕ} {f : R n → ℝ}
    (hc : Continuous f) (hp : IsPeriodicZ f) (hpos : ∀ x, 0 < f x) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : R n, c₀ ≤ f x := by
  have hne : (Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) 1)).Nonempty :=
    ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨y₀, _, hy₀⟩ := (unitCube_isCompact n).exists_isMinOn hne hc.continuousOn
  refine ⟨f y₀, hpos y₀, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hp.exists_in_unitCube x
  rw [hxy]
  exact hy₀ hy

lemma IsPeriodicZ.iteratedFDeriv_periodic {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} (hp : IsPeriodicZ f) (m : ℕ) :
    IsPeriodicZ (iteratedFDeriv ℝ m f) := by
  intro x i
  have h : f = fun y => f (y + basisVector i) := funext fun y => (hp y i).symm
  conv_rhs => rw [h]
  exact (iteratedFDeriv_comp_add_right (f := f) m (basisVector i) x).symm

lemma IsPeriodicZ.iteratedFDeriv_bounded {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} (hf : ContDiff ℝ ∞ f) (hp : IsPeriodicZ f) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : R n, ‖iteratedFDeriv ℝ m f x‖ ≤ B :=
  (hp.iteratedFDeriv_periodic m).bounded (hf.continuous_iteratedFDeriv (by simp))

lemma IsPeriodicZ.uniformContinuous {n : ℕ} {F : Type} [NormedAddCommGroup F]
    {f : R n → F} (hc : Continuous f) (hp : IsPeriodicZ f) :
    UniformContinuous f := by
  let box : Set (R n) := Set.pi Set.univ fun _ : Fin n => Icc (-1 : ℝ) 2
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have huc := hbox.uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbd⟩ := huc ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun x x' hxx' => ?_⟩
  let m : Fin n → ℤ := fun i => ⌊x i⌋
  let y : R n := fun i => x i - (m i : ℝ)
  let y' : R n := fun i => x' i - (m i : ℝ)
  have hx : x = y + fun i => (m i : ℝ) := by funext i; simp [y]
  have hx' : x' = y' + fun i => (m i : ℝ) := by funext i; simp [y']
  have hy_box : y ∈ box := fun i _ =>
    ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
  have hdist_yy' : dist y y' = dist x x' := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1; funext i; simp [y, y']
  have hy'_box : y' ∈ box := fun i _ => by
    have h1 : |y' i - y i| < 1 := by
      have hd : dist y' y < 1 := by
        rw [dist_comm, hdist_yy']; exact lt_of_lt_of_le hxx' (min_le_left _ _)
      have hcoord : dist (y' i) (y i) ≤ dist y' y := dist_le_pi_dist y' y i
      simpa [Real.dist_eq] using lt_of_le_of_lt hcoord hd
    have hyi0 : 0 ≤ y i := sub_nonneg.mpr (Int.floor_le (x i))
    have hyi1 : y i < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
  have hfx : f x = f y := by conv_lhs => rw [hx]; exact hp.add_int y m
  have hfx' : f x' = f y' := by conv_lhs => rw [hx']; exact hp.add_int y' m
  rw [hfx, hfx']
  exact hbd y hy_box y' hy'_box (by rw [hdist_yy']; exact lt_of_lt_of_le hxx' (min_le_right _ _))

/-- Smooth `ℤ^n`-periodic fitting map `ψ : ℝ^n → ℝ^q` with `Fits univ ψ b (Expr.budget A b)`
and uniform denominator lower bound `c₀ ≤ |denom b k (jet k ψ y)|`. -/
theorem exists_periodic_fitting_map {n q : ℕ} (hn : 0 < n) (hq : slots n < q) :
    ∃ (b : RingX n q) (A : Plan.System n q) (ψ : R n → R q) (c₀ : ℝ),
      b ∈ coeffs n q (limit n) ∧ Plan.Inverts A b ∧
      ContDiff ℝ ∞ ψ ∧ IsPeriodicZ ψ ∧
      Fits univ ψ b (Expr.budget A b) ∧ 0 < c₀ ∧
      ∀ y : R n, c₀ ≤ |denom b (Expr.budget A b) (jet (Expr.budget A b) ψ y)| := by
  obtain ⟨b, hb_coeff, A, hA, G, hG⟩ := Plan.uniform hn hq
  have hcov : Gromov.Jets.RealChart.Covered (limit n) b := ⟨G, hG⟩
  let k : ℕ := Expr.budget A b
  obtain ⟨C⟩ := Cover.exists_cover n (Torus n)
  let w : Window n (Torus n) := C.window 0 (fun _ => 1) (fun _ => zero_lt_one)
  have hZ : SmoothMap n (fun _ : Torus n => (0 : R q)) := fun _ => contDiffOn_const
  obtain ⟨X, hX_adm, _⟩ := C.strong_dense hn hq hcov (le_max_left _ _) (fun _ => 0) hZ w
  let ψ : R n → R q := fun x => X (torusProj x)
  have hψ_per : IsPeriodicZ ψ := fun x i => by simp [ψ, torusProj_periodic]
  have hlocal_eq : ∀ i : ℕ, localMap X (C.chart i) = ψ := by
    intro i
    rcases (C.chart i).property with ⟨a, ha⟩
    funext u
    change X ((C.chart i).val.symm u) = X (torusProj u)
    rw [← ha]
    rfl
  have hshift_at : ∀ x : R n, ∃ (i : ℕ) (y : R n) (m : Fin n → ℤ),
      y ∈ (C.chart i).val '' C.K i ∧ y ∈ (C.chart i).val.target ∧ y = x + fun j => (m j : ℝ) := by
    intro x
    obtain ⟨i, hi⟩ := C.covers (torusProj x)
    have hK : torusProj x ∈ C.K i := interior_subset hi
    have hsrc : torusProj x ∈ (C.chart i).val.source := C.small_inside i hK
    let y : R n := (C.chart i).val (torusProj x)
    have hy_im : y ∈ (C.chart i).val '' C.K i := ⟨torusProj x, hK, rfl⟩
    have hy_tgt : y ∈ (C.chart i).val.target := (C.chart i).val.map_source hsrc
    have hproj_eq : torusProj y = torusProj x := by
      rcases (C.chart i).property with ⟨a, ha⟩
      have hli := (C.chart i).val.left_inv hsrc
      change (C.chart i).val.symm y = torusProj x at hli
      rw [← ha] at hli
      exact hli
    have hm_ex : ∀ j : Fin n, ∃ m : ℤ, y j = x j + (m : ℝ) := by
      intro j
      have hj : (y j : S1) = (x j : S1) := congrFun hproj_eq j
      have hdiff := QuotientAddGroup.eq.mp hj
      rw [neg_add_eq_sub] at hdiff
      have hneg := (AddSubgroup.zmultiples (1 : ℝ)).neg_mem hdiff
      rw [neg_sub] at hneg
      rcases hneg with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hmr : (m : ℝ) = y j - x j := by simpa using hm
      linarith
    choose m hm using hm_ex
    exact ⟨i, y, m, hy_im, hy_tgt, funext hm⟩
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨i, y, m, _, hy_tgt, hy_eq⟩ := hshift_at x
    have hcd_y : ContDiffAt ℝ ∞ ψ y := by
      rw [← hlocal_eq i]
      exact (hX_adm.1 (C.chart i)).contDiffAt ((C.chart i).val.open_target.mem_nhds hy_tgt)
    have hshift_cd : ContDiffAt ℝ ∞ (fun u : R n => u + fun j => (m j : ℝ)) x :=
      contDiffAt_id.add contDiffAt_const
    have hcd_y' : ContDiffAt ℝ ∞ ψ ((fun u : R n => u + fun j => (m j : ℝ)) x) := by
      simpa [hy_eq] using hcd_y
    have hcomp : ContDiffAt ℝ ∞ (fun u : R n => ψ (u + fun j => (m j : ℝ))) x :=
      ContDiffAt.comp (g := ψ) (f := fun u : R n => u + fun j => (m j : ℝ)) x hcd_y' hshift_cd
    have hfn : (fun u : R n => ψ (u + fun j => (m j : ℝ))) = ψ := funext fun u => hψ_per.add_int u m
    rwa [hfn] at hcomp
  have hψ_fits : Fits univ ψ b k := by
    intro x _
    obtain ⟨i, y, m, hy_im, _, hy_eq⟩ := hshift_at x
    have hgood : (y, jet k ψ y) ∈ domain b k := by
      rw [← hlocal_eq i]
      exact hX_adm.2 i y hy_im
    have hjet_eq : jet k ψ x = jet k ψ y := by
      funext j
      have hfn : ψ = fun u => ψ (u + fun r => (m r : ℝ)) := funext fun u => (hψ_per.add_int u m).symm
      rw [hy_eq]
      conv_lhs => rw [hfn]
      exact iteratedFDeriv_comp_add_right (f := ψ) j.val (fun r => (m r : ℝ)) x
    show denom b k (jet k ψ x) ≠ 0
    rw [hjet_eq]
    exact hgood
  have hdenom_cont : Continuous (fun y : R n => |denom b k (jet k ψ y)|) :=
    ((denom_smooth b k).continuous.comp
      (continuous_pi fun j => hψ_cd.continuous_iteratedFDeriv (by simp))).abs
  have hdenom_per : IsPeriodicZ (fun y : R n => |denom b k (jet k ψ y)|) := by
    intro y i
    have hjeq : jet k ψ (y + basisVector i) = jet k ψ y := funext fun j => hψ_per.iteratedFDeriv_periodic j.val y i
    simp [hjeq]
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := hdenom_per.pos_min hdenom_cont fun y => abs_pos.mpr (hψ_fits y trivial)
  exact ⟨b, A, ψ, c₀, hb_coeff, hA, hψ_cd, hψ_per, hψ_fits, hc₀_pos, hc₀_le⟩

end TorusFitting

/-! ### 3. Periodic mollification -/

section PeriodicMollify

/-- Smooth `ℤ^n`-periodic `C^0`-mollification of any continuous `ℤ^n`-periodic map `f : ℝ^n → ℝ^q`. -/
lemma periodic_mollify {n q : ℕ} {f : R n → R q} (hf : Continuous f) (hper : IsPeriodicZ f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : R n → R q, ContDiff ℝ ∞ g ∧ IsPeriodicZ g ∧ ∀ x : R n, ‖g x - f x‖ < ε := by
  have huc := hper.uniformContinuous hf
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hbd⟩ := huc (ε / 2) (by linarith)
  let b : ContDiffBump (0 : R n) := ⟨δ / 2, δ, by linarith, by linarith⟩
  let g : R n → R q := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hg_cd : ContDiff ℝ ∞ g :=
    b.hasCompactSupport_normed.contDiff_convolution_left _ (n := ⊤)
      b.contDiff_normed hf.locallyIntegrable
  have hg_per : IsPeriodicZ g := by
    intro x i
    simp only [g, convolution_def, ContinuousLinearMap.lsmul_apply]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    have heq : x + basisVector i - t = (x - t) + basisVector i := by abel
    rw [heq, hper (x - t) i]
  have hg_close : ∀ x : R n, ‖g x - f x‖ < ε := by
    intro x
    have hle : dist (g x) (f x) ≤ ε / 2 := by
      apply b.dist_normed_convolution_le hf.aestronglyMeasurable
      intro y hy
      exact le_of_lt (hbd (by simpa [b, Metric.mem_ball] using hy))
    rw [dist_eq_norm] at hle
    linarith
  exact ⟨g, hg_cd, hg_per, hg_close⟩

end PeriodicMollify

/-! ### 4. Denominator positive-order dependence and polynomial jet bounds for `recipe` -/

section RecipeBounds

lemma norm_basisVector {n : ℕ} (i : Fin n) : ‖basisVector i‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    by_cases h : j = i
    · subst h; simp [basisVector]
    · simp [basisVector, Pi.single_eq_of_ne h]
  · simpa [basisVector] using norm_le_pi_norm (basisVector i) i

lemma norm_axes {n : ℕ} (l : List (Fin n)) (j : Fin l.length) : ‖axes l j‖ = 1 := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons i l ih =>
    refine Fin.cases ?_ ?_ j
    · simpa [axes] using norm_basisVector i
    · intro j'; simpa [axes] using ih j'

lemma norm_probe_le {n k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin n)) (z : Tower n k F) :
    ‖probe k l z‖ ≤ ‖z‖ := by
  unfold probe
  split_ifs with hl
  · change ‖z ⟨l.length, Nat.lt_succ_of_le hl⟩ (axes l)‖ ≤ ‖z‖
    have h1 := (z ⟨l.length, Nat.lt_succ_of_le hl⟩).le_opNorm (axes l)
    have hprod : ∏ j : Fin l.length, ‖axes l j‖ = 1 :=
      Finset.prod_eq_one fun j _ => norm_axes l j
    rw [hprod, mul_one] at h1
    exact h1.trans (norm_le_pi_norm z ⟨l.length, Nat.lt_succ_of_le hl⟩)
  · simp

lemma norm_probe_le_of_forall {n k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin n)) (z : Tower n k F) {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ i : Fin (k + 1), ‖z i‖ ≤ M) :
    ‖probe k l z‖ ≤ M :=
  (norm_probe_le l z).trans ((pi_norm_le_iff_of_nonneg hM).mpr hz)

lemma abs_gather_le {n q k : ℕ} (z : Tower n k (R q)) {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ i : Fin (k + 1), ‖z i‖ ≤ M) (t : Index n q) :
    |gather k z t| ≤ M := by
  have h1 : |gather k z t| ≤ ‖probe k (word_exists t.2).choose z‖ := by
    simpa [gather] using norm_le_pi_norm (probe k (word_exists t.2).choose z) t.1
  exact h1.trans (norm_probe_le_of_forall _ z hM hz)

lemma abs_tensorData_le {n k : ℕ} (t : SymSlot n) (l : List (Fin n)) (v : Tower n k (Mat n)) :
    |tensorData k t l v| ≤ ‖v‖ := by
  have h1 : |tensorData k t l v| ≤ ‖probe k l v t.out.1‖ := by
    simpa [tensorData, slot] using norm_le_pi_norm (probe k l v t.out.1) t.out.2
  have h2 : ‖probe k l v t.out.1‖ ≤ ‖probe k l v‖ := norm_le_pi_norm (probe k l v) t.out.1
  exact h1.trans (h2.trans (norm_probe_le l v))

/-- Every denominator `b ∈ coeffs n q kc` depends ONLY on derivatives of order `≥ 1` (`0 < i.val`),
never on the 0-th order value slot `z 0`. -/
lemma denom_depends_on_pos_orders {n q k kc : ℕ} {b : RingX n q}
    (hb : b ∈ coeffs n q kc) {z₁ z₂ : Tower n k (R q)}
    (h : ∀ i : Fin (k + 1), 0 < i.val → z₁ i = z₂ i) :
    denom b k z₁ = denom b k z₂ := by
  unfold denom
  unfold coeffs at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨t, ⟨ht_ne, _⟩, rfl⟩
    simp only [MvPolynomial.aeval_X, gather, probe]
    split_ifs with hl
    · have hl_pos : 0 < (word_exists t.2).choose.length := by
        by_contra h0
        have hlen0 : (word_exists t.2).choose.length = 0 := by omega
        have hnil : (word_exists t.2).choose = [] := List.eq_nil_of_length_eq_zero hlen0
        apply ht_ne
        funext i
        have hc := (word_exists t.2).choose_spec i
        rw [hnil] at hc
        simpa using hc.symm
      have heq := h ⟨(word_exists t.2).choose.length, Nat.lt_succ_of_le hl⟩ hl_pos
      simp [heq]
    · rfl
  | algebraMap r => simp
  | add x y _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul x y _ _ ihx ihy => simp only [map_mul, ihx, ihy]

/-- Polynomial bound for evaluating any `f : RingX n q` at bounded jets `|z t| ≤ M` (`M ≥ 1`). -/
lemma poly_bound {n q : ℕ} (f : RingX n q) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧
      ∀ (M : ℝ), 1 ≤ M → ∀ (z : Index n q → ℝ), (∀ t, |z t| ≤ M) →
        |MvPolynomial.aeval z f| ≤ C * M ^ D := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|a|, 0, abs_nonneg a, fun M _ z _ => ?_⟩
    simp
  | add f g ihf ihg =>
    rcases ihf with ⟨C₁, D₁, hC₁, hf⟩
    rcases ihg with ⟨C₂, D₂, hC₂, hg⟩
    refine ⟨C₁ + C₂, max D₁ D₂, add_nonneg hC₁ hC₂, fun M hM z hz => ?_⟩
    rw [map_add]
    have h1 := (hf M hM z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (le_max_left D₁ D₂)) hC₁)
    have h2 := (hg M hM z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (le_max_right D₁ D₂)) hC₂)
    calc |MvPolynomial.aeval z f + MvPolynomial.aeval z g|
      _ ≤ |MvPolynomial.aeval z f| + |MvPolynomial.aeval z g| := abs_add_le _ _
      _ ≤ C₁ * M ^ max D₁ D₂ + C₂ * M ^ max D₁ D₂ := add_le_add h1 h2
      _ = (C₁ + C₂) * M ^ max D₁ D₂ := by ring
  | mul_X f t ihf =>
    rcases ihf with ⟨C₁, D₁, hC₁, hf⟩
    refine ⟨C₁, D₁ + 1, hC₁, fun M hM z hz => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, abs_mul]
    have hM0 : 0 ≤ M := by linarith
    calc |MvPolynomial.aeval z f| * |z t|
      _ ≤ (C₁ * M ^ D₁) * M := mul_le_mul (hf M hM z hz) (hz t) (abs_nonneg _) (mul_nonneg hC₁ (pow_nonneg hM0 D₁))
      _ = C₁ * M ^ (D₁ + 1) := by rw [pow_succ]; ring

/-- Polynomial bound for evaluating any `Expr n q` via `Expr.rule` at bounded jets `|z t| ≤ M`
and bounded reciprocal denominator `|c| ≤ c₀⁻¹`. -/
lemma rule_poly_bound {n q k : ℕ} (e : Expr n q) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧
      ∀ (M : ℝ), 1 ≤ M → ∀ (z : Index n q → ℝ) (c : ℝ) (v : Tower n k (Mat n)),
        (∀ t, |z t| ≤ M) → |c| ≤ c₀⁻¹ →
        |Expr.rule z (tensorData k) c e v| ≤ C * M ^ D * ‖v‖ := by
  induction e with
  | zero =>
    refine ⟨0, 0, le_rfl, fun M _ z c v _ _ => ?_⟩
    simp [Expr.rule]
  | entry t l =>
    refine ⟨1, 0, zero_le_one, fun M _ z c v _ _ => ?_⟩
    simpa [Expr.rule] using abs_tensorData_le t l v
  | add a d iha ihd =>
    rcases iha with ⟨C₁, D₁, hC₁, ha⟩
    rcases ihd with ⟨C₂, D₂, hC₂, hd⟩
    refine ⟨C₁ + C₂, max D₁ D₂, add_nonneg hC₁ hC₂, fun M hM z c v hz hc => ?_⟩
    have h1 := (ha M hM z c v hz hc).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (le_max_left D₁ D₂)) hC₁) (norm_nonneg v))
    have h2 := (hd M hM z c v hz hc).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (le_max_right D₁ D₂)) hC₂) (norm_nonneg v))
    change |Expr.rule z (tensorData k) c a v + Expr.rule z (tensorData k) c d v| ≤ _
    calc |Expr.rule z (tensorData k) c a v + Expr.rule z (tensorData k) c d v|
      _ ≤ |Expr.rule z (tensorData k) c a v| + |Expr.rule z (tensorData k) c d v| := abs_add_le _ _
      _ ≤ C₁ * M ^ max D₁ D₂ * ‖v‖ + C₂ * M ^ max D₁ D₂ * ‖v‖ := add_le_add h1 h2
      _ = (C₁ + C₂) * M ^ max D₁ D₂ * ‖v‖ := by ring
  | neg a iha =>
    rcases iha with ⟨C₁, D₁, hC₁, ha⟩
    refine ⟨C₁, D₁, hC₁, fun M hM z c v hz hc => ?_⟩
    change |-(Expr.rule z (tensorData k) c a v)| ≤ _
    rw [abs_neg]
    exact ha M hM z c v hz hc
  | scale f a iha =>
    rcases poly_bound f with ⟨Cf, Df, hCf, hf⟩
    rcases iha with ⟨Ca, Da, hCa, ha⟩
    refine ⟨Cf * Ca, Df + Da, mul_nonneg hCf hCa, fun M hM z c v hz hc => ?_⟩
    have hM0 : 0 ≤ M := by linarith
    change |MvPolynomial.aeval z f * Expr.rule z (tensorData k) c a v| ≤ _
    rw [abs_mul]
    calc |MvPolynomial.aeval z f| * |Expr.rule z (tensorData k) c a v|
      _ ≤ (Cf * M ^ Df) * (Ca * M ^ Da * ‖v‖) :=
        mul_le_mul (hf M hM z hz) (ha M hM z c v hz hc) (abs_nonneg _) (mul_nonneg hCf (pow_nonneg hM0 Df))
      _ = (Cf * Ca) * M ^ (Df + Da) * ‖v‖ := by rw [pow_add]; ring
  | divide a iha =>
    rcases iha with ⟨Ca, Da, hCa, ha⟩
    have hc₀_inv : 0 ≤ c₀⁻¹ := inv_nonneg.mpr (le_of_lt hc₀)
    refine ⟨c₀⁻¹ * Ca, Da, mul_nonneg hc₀_inv hCa, fun M hM z c v hz hc => ?_⟩
    change |c * Expr.rule z (tensorData k) c a v| ≤ _
    rw [abs_mul]
    calc |c| * |Expr.rule z (tensorData k) c a v|
      _ ≤ c₀⁻¹ * (Ca * M ^ Da * ‖v‖) :=
        mul_le_mul hc (ha M hM z c v hz hc) (abs_nonneg _) hc₀_inv
      _ = (c₀⁻¹ * Ca) * M ^ Da * ‖v‖ := by ring

/-- Global polynomial jet bound for `recipe A b k (y, z) v` whenever `‖z i‖ ≤ M` (`M ≥ 1`)
and `|denom b k z| ≥ c₀ > 0`. -/
lemma recipe_poly_bound {n q k : ℕ} (A : Plan.System n q) (b : RingX n q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧
      ∀ (M : ℝ), 1 ≤ M → ∀ (y : R n) (z : Tower n k (R q)) (v : Tower n k (Mat n)),
        (∀ i : Fin (k + 1), ‖z i‖ ≤ M) → c₀ ≤ |denom b k z| →
        ‖recipe A b k (y, z) v‖ ≤ C * M ^ D * ‖v‖ := by
  choose Cr Dr hCr hbd using fun (r : Fin q) (t : SymSlot n) =>
    rule_poly_bound (k := k) (Expr.compile A b r t) hc₀
  let D : ℕ := Finset.univ.sup fun r : Fin q => Finset.univ.sup fun t : SymSlot n => Dr r t
  let C : ℝ := ∑ r : Fin q, ∑ t : SymSlot n, Cr r t
  have hC : 0 ≤ C := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => hCr r t
  refine ⟨C, D, hC, fun M hM y z v hz hden => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hgz : ∀ t : Index n q, |gather k z t| ≤ M := abs_gather_le z hM0 hz
  have hcinv : |(denom b k z)⁻¹| ≤ c₀⁻¹ := by
    rw [abs_inv]
    exact (inv_le_inv₀ (lt_of_lt_of_le hc₀ hden) hc₀).mpr hden
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg hM0 D)) (norm_nonneg v))]
  intro r
  change |Expr.component A b r (gather k z) (tensorData k) v| ≤ C * M ^ D * ‖v‖
  unfold Expr.component
  have hsum_apply : (∑ t : SymSlot n, Expr.rule (gather k z) (tensorData k) (MvPolynomial.aeval (gather k z) b)⁻¹
      (Expr.compile A b r t)) v =
      ∑ t : SymSlot n, Expr.rule (gather k z) (tensorData k) (denom b k z)⁻¹ (Expr.compile A b r t) v := by
    change ContinuousLinearMap.apply ℝ ℝ v _ = _
    rw [map_sum]
    rfl
  rw [hsum_apply]
  have hsum_le : |∑ t : SymSlot n, Expr.rule (gather k z) (tensorData k) (denom b k z)⁻¹
      (Expr.compile A b r t) v| ≤
      ∑ t : SymSlot n, Cr r t * M ^ D * ‖v‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    have hD_le : Dr r t ≤ D :=
      (Finset.le_sup (f := fun s => Dr r s) (Finset.mem_univ t)).trans
        (Finset.le_sup (f := fun j => Finset.univ.sup fun s => Dr j s) (Finset.mem_univ r))
    exact (hbd r t M hM (gather k z) (denom b k z)⁻¹ v hgz hcinv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hD_le) (hCr r t)) (norm_nonneg v))
  have hCr_le : ∑ t : SymSlot n, Cr r t ≤ C :=
    Finset.single_le_sum (f := fun j => ∑ t : SymSlot n, Cr j t)
      (fun j _ => Finset.sum_nonneg fun t _ => hCr j t) (Finset.mem_univ r)
  calc |∑ t : SymSlot n, Expr.rule (gather k z) (tensorData k) (denom b k z)⁻¹ (Expr.compile A b r t) v|
    _ ≤ ∑ t : SymSlot n, Cr r t * M ^ D * ‖v‖ := hsum_le
    _ = (∑ t : SymSlot n, Cr r t) * M ^ D * ‖v‖ := by
      simp only [← Finset.sum_mul]
    _ ≤ C * M ^ D * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCr_le (pow_nonneg hM0 D)) (norm_nonneg v)

end RecipeBounds

/-! ### 5. Objective 3, Parts 5 & 6: `gromov78_above_sn` (on `T^n` and `ℝ^n`) & `gromov78_via_microextension` -/

section Gromov78AboveSnProof

/-- Scaling continuous linear map `x ↦ α • x` on `ℝ^n`. -/
def scaleCLM (n : ℕ) (α : ℝ) : R n →L[ℝ] R n :=
  α • ContinuousLinearMap.id ℝ (R n)

lemma norm_scaleCLM_le (n : ℕ) (α : ℝ) : ‖scaleCLM n α‖ ≤ |α| := by
  calc ‖α • ContinuousLinearMap.id ℝ (R n)‖
    _ = |α| * ‖ContinuousLinearMap.id ℝ (R n)‖ := norm_smul α _
    _ ≤ |α| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg α)
    _ = |α| := mul_one _

lemma norm_iteratedFDeriv_comp_smul_le {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} (hf : ContDiff ℝ ∞ f) (α : ℝ) (m : ℕ) (y : R n) :
    ‖iteratedFDeriv ℝ m (fun w : R n => f (α • w)) y‖ ≤
      ‖iteratedFDeriv ℝ m f (α • y)‖ * |α| ^ m := by
  have heq : (fun w : R n => f (α • w)) = f ∘ (scaleCLM n α) := rfl
  rw [heq, (scaleCLM n α).iteratedFDeriv_comp_right hf y (by simp)]
  refine ((iteratedFDeriv ℝ m f (α • y)).norm_compContinuousLinearMap_le (fun _ => scaleCLM n α)).trans ?_
  have hprod : ∏ _ : Fin m, ‖scaleCLM n α‖ ≤ |α| ^ m := by
    calc ∏ _ : Fin m, ‖scaleCLM n α‖
      _ = ‖scaleCLM n α‖ ^ m := by simp
      _ ≤ |α| ^ m := pow_le_pow_left₀ (norm_nonneg _) (norm_scaleCLM_le n α) m
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

lemma fderiv_comp_smul {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} (hf : ContDiff ℝ ∞ f) (α : ℝ) (y v : R n) :
    fderiv ℝ (fun w : R n => f (α • w)) y v = α • fderiv ℝ f (α • y) v := by
  have h1 : HasFDerivAt (fun w : R n => α • w) (scaleCLM n α) y := (scaleCLM n α).hasFDerivAt
  have h2 : HasFDerivAt f (fderiv ℝ f (α • y)) (α • y) := (hf.differentiable (by simp) _).hasFDerivAt
  have hcomp := h2.comp y h1
  change fderiv ℝ (f ∘ fun w : R n => α • w) y v = _
  rw [hcomp.fderiv]
  simp [scaleCLM]

/-- Norm of `iteratedFDeriv ℝ m f y` for a `Mat n`-valued map `f` is bounded by the sup of the
entrywise derivative norms `‖iteratedFDeriv ℝ m (fun w => f w i j) y‖`. -/
lemma norm_iteratedFDeriv_mat_le {n : ℕ} {f : R n → Mat n} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (y : R n) {B : ℝ} (hB : 0 ≤ B)
    (hent : ∀ i j : Fin n, ‖iteratedFDeriv ℝ m (fun w => f w i j) y‖ ≤ B) :
    ‖iteratedFDeriv ℝ m f y‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun v => ?_
  have hprod0 : 0 ≤ ∏ s : Fin m, ‖v s‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB hprod0)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB hprod0)]
  intro j
  let proj_ij : Mat n →L[ℝ] ℝ := (coordProj j).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => R n) i)
  have hleft := proj_ij.iteratedFDeriv_comp_left (hf.contDiffAt : ContDiffAt ℝ ∞ f y) (i := m) (by simp)
  have hval : (iteratedFDeriv ℝ m f y v) i j = iteratedFDeriv ℝ m (fun w => f w i j) y v := by
    have hcomp : proj_ij ∘ f = fun w => f w i j := rfl
    rw [hcomp] at hleft
    have h1 := congrArg (fun M : R n [×m]→L[ℝ] ℝ => M v) hleft
    simpa [proj_ij, coordProj] using h1.symm
  change |(iteratedFDeriv ℝ m f y v) i j| ≤ B * ∏ s : Fin m, ‖v s‖
  rw [hval]
  exact ((iteratedFDeriv ℝ m (fun w => f w i j) y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hent i j) hprod0)

/-- Algebraic identity: `phi (u + v) x = phi (u - v) x` whenever `variation u v x = 0`. -/
lemma phi_add_eq_phi_sub_of_variation_eq_zero {n q : ℕ} {u v : R n → R q}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : R n)
    (hvar : ∀ i j : Fin n, Targets.variation u v x i j = 0) :
    phi (u + v) x = phi (u - v) x := by
  funext i j
  have hdu := hu.differentiable (by simp) x
  have hdv := hv.differentiable (by simp) x
  have hadd : fderiv ℝ (u + v) x = fderiv ℝ u x + fderiv ℝ v x := fderiv_add hdu hdv
  have hsub : fderiv ℝ (u - v) x = fderiv ℝ u x - fderiv ℝ v x := fderiv_sub hdu hdv
  have hdiff : phi (u + v) x i j - phi (u - v) x i j = 2 * Targets.variation u v x i j := by
    change (∑ r : Fin q, fderiv ℝ (u + v) x (basisVector i) r * fderiv ℝ (u + v) x (basisVector j) r) -
      (∑ r : Fin q, fderiv ℝ (u - v) x (basisVector i) r * fderiv ℝ (u - v) x (basisVector j) r) =
      2 * ∑ r : Fin q, (fderiv ℝ u x (basisVector i) r * fderiv ℝ v x (basisVector j) r +
        fderiv ℝ u x (basisVector j) r * fderiv ℝ v x (basisVector i) r)
    rw [hadd, hsub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (fderiv ℝ u x (basisVector i) r + fderiv ℝ v x (basisVector i) r) *
        (fderiv ℝ u x (basisVector j) r + fderiv ℝ v x (basisVector j) r) -
      (fderiv ℝ u x (basisVector i) r - fderiv ℝ v x (basisVector i) r) *
        (fderiv ℝ u x (basisVector j) r - fderiv ℝ v x (basisVector j) r) = _
    ring
  have := hvar i j
  linarith

/-- Objective 3, Part 5 (Torus case): global `C^0`-approximation of continuous `ℤ^n`-periodic pairs
by smooth `ℤ^n`-periodic equal-metric joint immersions whenever `q > s_n`. -/
theorem gromov78_torus {n q : ℕ} (hn : 0 < n) (hq : slots n < q)
    (f₁₀ f₂₀ : R n → R q) (hf₁₀ : Continuous f₁₀) (hf₂₀ : Continuous f₂₀)
    (hp₁₀ : IsPeriodicZ f₁₀) (hp₂₀ : IsPeriodicZ f₂₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ f₁ f₂ : R n → R q, SmoothMap n f₁ ∧ SmoothMap n f₂ ∧
      IsPeriodicZ f₁ ∧ IsPeriodicZ f₂ ∧
      Immersion n (pairMap f₁ f₂) ∧
      EqualMetric (n := n) f₁ f₂ ∧
      (∀ x, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε) := by
  -- Step 1: Extract smooth `ℤ^n`-periodic fitting map `ψ` and denominator lower bound `c₀ > 0`!
  obtain ⟨b, A, ψ, c₀, hb_coeff, hA, hψ_cd, hψ_per, hψ_fits, hc₀_pos, hc₀_le⟩ :=
    exists_periodic_fitting_map hn hq
  let k : ℕ := Expr.budget A b
  -- Step 2: Mollify `u₀ = (f₁₀ + f₂₀)/2` and `v₀ = (f₁₀ - f₂₀)/2` to smooth `ℤ^n`-periodic `u_sm, v_sm`!
  let u₀ : R n → R q := fun x => (1 / 2 : ℝ) • (f₁₀ x + f₂₀ x)
  let v₀ : R n → R q := fun x => (1 / 2 : ℝ) • (f₁₀ x - f₂₀ x)
  have hu₀_c : Continuous u₀ := Continuous.const_smul (hf₁₀.add hf₂₀) (1 / 2 : ℝ)
  have hv₀_c : Continuous v₀ := Continuous.const_smul (hf₁₀.sub hf₂₀) (1 / 2 : ℝ)
  have hu₀_p : IsPeriodicZ u₀ := fun x i => by simp [u₀, hp₁₀ x i, hp₂₀ x i]
  have hv₀_p : IsPeriodicZ v₀ := fun x i => by simp [v₀, hp₁₀ x i, hp₂₀ x i]
  obtain ⟨u_sm, hu_sm_cd, hu_sm_per, hu_sm_close⟩ := periodic_mollify hu₀_c hu₀_p (by linarith : 0 < ε / 4)
  obtain ⟨v_sm, hv_sm_cd, hv_sm_per, hv_sm_close⟩ := periodic_mollify hv₀_c hv₀_p (by linarith : 0 < ε / 4)
  -- Step 3: Polynomial bound for `recipe A b k` at denominator floor `c₀ / 2`, and uniform jet bounds for `ψ, u_sm, v_sm`!
  obtain ⟨C_rec, D_rec, hC_rec, hrec_bd⟩ := recipe_poly_bound (k := k) A b (c₀ := c₀ / 2) (by linarith)
  let p : ℕ := D_rec + 2
  have hp_ge2 : 2 ≤ p := by omega
  -- Uniform `C^k` bounds on `ψ` and `u_sm`:
  choose Bψ hBψ0 hBψ using fun j : Fin (k + 1) => hψ_per.iteratedFDeriv_bounded hψ_cd j.val
  choose Bu hBu0 hBu using fun j : Fin (k + 1) => hu_sm_per.iteratedFDeriv_bounded hu_sm_cd j.val
  let B_ψ_all : ℝ := max 1 (∑ j : Fin (k + 1), Bψ j)
  let B_u_all : ℝ := max 1 (∑ j : Fin (k + 1), Bu j)
  have hB_ψ_pos : 0 < B_ψ_all := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_u_pos : 0 < B_u_all := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBψ_le (j : Fin (k + 1)) (y : R n) : ‖iteratedFDeriv ℝ j.val ψ y‖ ≤ B_ψ_all :=
    (hBψ j y).trans ((Finset.single_le_sum (fun s _ => hBψ0 s) (Finset.mem_univ j)).trans (le_max_right _ _))
  have hBu_le (j : Fin (k + 1)) (x : R n) : ‖iteratedFDeriv ℝ j.val u_sm x‖ ≤ B_u_all :=
    (hBu j x).trans ((Finset.single_le_sum (fun s _ => hBu0 s) (Finset.mem_univ j)).trans (le_max_right _ _))
  have hψ_val_le (y : R n) : ‖ψ y‖ ≤ B_ψ_all := by
    have h0 := hBψ_le 0 y
    rwa [Fin.val_zero, norm_iteratedFDeriv_zero] at h0
  have hu_sm_val_le (x : R n) : ‖u_sm x‖ ≤ B_u_all := by
    have h0 := hBu_le 0 x
    rwa [Fin.val_zero, norm_iteratedFDeriv_zero] at h0
  -- Uniform `C^k` bounds on scalar partial derivatives `du i r, dv i r, dψ i r`:
  let du : Fin n → Fin q → R n → ℝ := fun i r x => fderiv ℝ u_sm x (basisVector i) r
  let dv : Fin n → Fin q → R n → ℝ := fun i r x => fderiv ℝ v_sm x (basisVector i) r
  let dψ : Fin n → Fin q → R n → ℝ := fun i r y => fderiv ℝ ψ y (basisVector i) r
  have hpart_cd : ∀ {f : R n → R q}, ContDiff ℝ ∞ f → ∀ (i : Fin n) (r : Fin q),
      ContDiff ℝ ∞ (fun x => fderiv ℝ f x (basisVector i) r) := fun hf i r =>
    ((coordProj r).comp (ContinuousLinearMap.apply ℝ (R q) (basisVector i))).contDiff.comp
      (hf.fderiv_right (by simp))
  have hpart_per : ∀ {f : R n → R q}, IsPeriodicZ f → ∀ (i : Fin n) (r : Fin q),
      IsPeriodicZ (fun x => fderiv ℝ f x (basisVector i) r) := by
    intro f hpf i r x j
    have hfd : fderiv ℝ f (x + basisVector j) = fderiv ℝ f x := by
      have h : f = fun y => f (y + basisVector j) := funext fun y => (hpf y j).symm
      conv_rhs => rw [h]
      exact (fderiv_comp_add_right (f := f) (basisVector j)).symm
    simp [hfd]
  have hdu_cd (i : Fin n) (r : Fin q) : ContDiff ℝ ∞ (du i r) := hpart_cd hu_sm_cd i r
  have hdv_cd (i : Fin n) (r : Fin q) : ContDiff ℝ ∞ (dv i r) := hpart_cd hv_sm_cd i r
  have hdψ_cd (i : Fin n) (r : Fin q) : ContDiff ℝ ∞ (dψ i r) := hpart_cd hψ_cd i r
  choose Bdu hBdu0 hBdu using fun (i : Fin n) (r : Fin q) (m : Fin (k + 1)) =>
    (hpart_per hu_sm_per i r).iteratedFDeriv_bounded (hdu_cd i r) m.val
  choose Bdv hBdv0 hBdv using fun (i : Fin n) (r : Fin q) (m : Fin (k + 1)) =>
    (hpart_per hv_sm_per i r).iteratedFDeriv_bounded (hdv_cd i r) m.val
  choose Bdψ hBdψ0 hBdψ using fun (i : Fin n) (r : Fin q) (m : Fin (k + 1)) =>
    (hpart_per hψ_per i r).iteratedFDeriv_bounded (hdψ_cd i r) m.val
  let B_d : ℝ := max 1 ((∑ i : Fin n, ∑ r : Fin q, ∑ m : Fin (k + 1), Bdu i r m) +
    (∑ i : Fin n, ∑ r : Fin q, ∑ m : Fin (k + 1), Bdv i r m) +
    (∑ i : Fin n, ∑ r : Fin q, ∑ m : Fin (k + 1), Bdψ i r m))
  have hBd_ge1 : 1 ≤ B_d := le_max_left _ _
  have hBd_pos : 0 < B_d := lt_of_lt_of_le zero_lt_one hBd_ge1
  have hsum_nonneg_triple : ∀ (F : Fin n → Fin q → Fin (k + 1) → ℝ),
      (∀ i r m, 0 ≤ F i r m) → 0 ≤ ∑ i : Fin n, ∑ r : Fin q, ∑ m : Fin (k + 1), F i r m :=
    fun _ hF => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun m _ => hF i r m
  have htriple_le : ∀ (F : Fin n → Fin q → Fin (k + 1) → ℝ),
      (∀ i r m, 0 ≤ F i r m) → ∀ i r m, F i r m ≤ ∑ i' : Fin n, ∑ r' : Fin q, ∑ m' : Fin (k + 1), F i' r' m' := by
    intro F hF i r m
    have h1 := Finset.single_le_sum (f := fun m' => F i r m') (fun m' _ => hF i r m') (Finset.mem_univ m)
    have h2 := Finset.single_le_sum (f := fun r' => ∑ m', F i r' m')
      (fun r' _ => Finset.sum_nonneg fun m' _ => hF i r' m') (Finset.mem_univ r)
    have h3 := Finset.single_le_sum (f := fun i' => ∑ r', ∑ m', F i' r' m')
      (fun i' _ => Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun m' _ => hF i' r' m') (Finset.mem_univ i)
    exact h1.trans (h2.trans h3)
  have hBdu_le (i : Fin n) (r : Fin q) (m : Fin (k + 1)) (x : R n) :
      ‖iteratedFDeriv ℝ m.val (du i r) x‖ ≤ B_d := by
    have h1 := htriple_le Bdu hBdu0 i r m
    have h2 := hsum_nonneg_triple Bdv hBdv0
    have h3 := hsum_nonneg_triple Bdψ hBdψ0
    exact (hBdu i r m x).trans ((by linarith : Bdu i r m ≤ _).trans (le_max_right _ _))
  have hBdv_le (i : Fin n) (r : Fin q) (m : Fin (k + 1)) (x : R n) :
      ‖iteratedFDeriv ℝ m.val (dv i r) x‖ ≤ B_d := by
    have h1 := htriple_le Bdv hBdv0 i r m
    have h2 := hsum_nonneg_triple Bdu hBdu0
    have h3 := hsum_nonneg_triple Bdψ hBdψ0
    exact (hBdv i r m x).trans ((by linarith : Bdv i r m ≤ _).trans (le_max_right _ _))
  have hBdψ_le (i : Fin n) (r : Fin q) (m : Fin (k + 1)) (x : R n) :
      ‖iteratedFDeriv ℝ m.val (dψ i r) x‖ ≤ B_d := by
    have h1 := htriple_le Bdψ hBdψ0 i r m
    have h2 := hsum_nonneg_triple Bdu hBdu0
    have h3 := hsum_nonneg_triple Bdv hBdv0
    exact (hBdψ i r m x).trans ((by linarith : Bdψ i r m ≤ _).trans (le_max_right _ _))
  -- Step 4: Uniform continuity of `denom b k` on the compact ball `closedBall 0 (B_ψ_all + 1)`!
  have hball_comp : IsCompact (closedBall (0 : Tower n k (R q)) (B_ψ_all + 1)) :=
    isCompact_closedBall 0 (B_ψ_all + 1)
  have hden_uc := hball_comp.uniformContinuousOn_of_continuous (denom_smooth b k).continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hden_uc
  obtain ⟨δ_d, hδ_d_pos, hden_bd⟩ := hden_uc (c₀ / 2) (by linarith)
  -- Step 5: Pick large integer `N ≥ 1`!
  let C_U : ℝ := max 1 (B_ψ_all + B_u_all + 1)
  have hCU_ge1 : 1 ≤ C_U := le_max_left _ _
  let C_T : ℝ := 4 * (q : ℝ) * (2 : ℝ) ^ k * B_d ^ 2
  have hCT_nonneg : 0 ≤ C_T := by positivity
  let C_W : ℝ := C_rec * C_U ^ D_rec * C_T
  have hCW_nonneg : 0 ≤ C_W := mul_nonneg (mul_nonneg hC_rec (pow_nonneg (by linarith) D_rec)) hCT_nonneg
  let bound_N : ℝ := max (B_u_all / min 1 δ_d) (max (4 * B_ψ_all / ε) (4 * C_W / ε))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt bound_N
  let N : ℕ := max 1 N₀
  have hN_ge1 : 1 ≤ N := le_max_left _ _
  have hN_ge1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_gt : bound_N < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_right 1 N₀)
  let Λ : ℝ := (N : ℝ) ^ p
  have hΛ_ge1 : 1 ≤ Λ := one_le_pow₀ hN_ge1_R
  have hΛ_pos : 0 < Λ := by linarith
  have hΛ_inv_pos : 0 < Λ⁻¹ := inv_pos.mpr hΛ_pos
  have hΛ_inv_le1 : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ_ge1
  have hΛ_int : Λ = ((N ^ p : ℕ) : ℝ) := by simp [Λ]
  -- Step 6: Define `u_N`, `U_N`, `T_N`, `W_N`, `w_N`!
  let u_N : R n → R q := fun x => u_sm x + (N : ℝ)⁻¹ • ψ (Λ • x)
  let U_N : R n → R q := fun y => (N : ℝ) • u_N (Λ⁻¹ • y)
  have hU_eq (y : R n) : U_N y = ψ y + (N : ℝ) • u_sm (Λ⁻¹ • y) := by
    simp only [U_N, u_N, smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hN_pos),
      mul_inv_cancel₀ (ne_of_gt hΛ_pos), one_smul]
    rw [add_comm]
  have hU_fun : U_N = fun y => ψ y + (N : ℝ) • u_sm (Λ⁻¹ • y) := funext hU_eq
  have hu_N_cd : ContDiff ℝ ∞ u_N :=
    hu_sm_cd.add ((hψ_cd.comp (contDiff_id.const_smul Λ)).const_smul (N : ℝ)⁻¹)
  have hU_N_cd : ContDiff ℝ ∞ U_N :=
    (hu_N_cd.comp (contDiff_id.const_smul Λ⁻¹)).const_smul (N : ℝ)
  have hψ_Λper (y : R n) (i : Fin n) : ψ (y + Λ • basisVector i) = ψ y := by
    rw [hΛ_int]
    exact_mod_cast hψ_per.add_int_single i (N ^ p : ℤ) y
  have hu_N_per : IsPeriodicZ u_N := by
    intro x i
    simp only [u_N, hu_sm_per x i, smul_add, hψ_Λper (Λ • x) i]
  have hU_Λper (y : R n) (i : Fin n) : U_N (y + Λ • basisVector i) = U_N y := by
    rw [hU_eq, hU_eq, hψ_Λper y i, smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hΛ_pos),
      one_smul, hu_sm_per _ i]
  -- Step 7: Show `∀ i, ‖jet k U_N y i‖ ≤ C_U * N` and `c₀ / 2 ≤ |denom b k (jet k U_N y)|`!
  have hU_pos_diff (j : Fin (k + 1)) (hj : 0 < j.val) (y : R n) :
      ‖iteratedFDeriv ℝ j.val U_N y - iteratedFDeriv ℝ j.val ψ y‖ ≤ B_u_all / (N : ℝ) := by
    rw [hU_fun]
    have hsub : iteratedFDeriv ℝ j.val (fun w => ψ w + (N : ℝ) • u_sm (Λ⁻¹ • w)) y -
        iteratedFDeriv ℝ j.val ψ y =
        (N : ℝ) • iteratedFDeriv ℝ j.val (fun w => u_sm (Λ⁻¹ • w)) y := by
      have hcd2 : ContDiffAt ℝ ∞ ((N : ℝ) • fun w : R n => u_sm (Λ⁻¹ • w)) y :=
        ((hu_sm_cd.comp (contDiff_id.const_smul Λ⁻¹)).const_smul (N : ℝ)).contDiffAt
      change iteratedFDeriv ℝ j.val (ψ + (N : ℝ) • fun w : R n => u_sm (Λ⁻¹ • w)) y -
        iteratedFDeriv ℝ j.val ψ y = _
      rw [iteratedFDeriv_add_apply (hψ_cd.contDiffAt.of_le (by simp)) (hcd2.of_le (by simp)),
        add_sub_cancel_left]
      exact iteratedFDeriv_const_smul_apply
        ((hu_sm_cd.comp (contDiff_id.const_smul Λ⁻¹)).contDiffAt.of_le (by simp))
    rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hN_pos)]
    have hcomp := norm_iteratedFDeriv_comp_smul_le hu_sm_cd Λ⁻¹ j.val y
    rw [abs_of_pos hΛ_inv_pos] at hcomp
    have hpow : (Λ⁻¹) ^ j.val ≤ Λ⁻¹ := by
      have h1 : (Λ⁻¹) ^ j.val ≤ (Λ⁻¹) ^ (1 : ℕ) := pow_le_pow_of_le_one (le_of_lt hΛ_inv_pos) hΛ_inv_le1 hj
      simpa using h1
    have hNΛ : (N : ℝ) * Λ⁻¹ ≤ (N : ℝ)⁻¹ := by
      rw [show Λ = (N : ℝ) ^ p from rfl, ← div_eq_mul_inv, div_le_iff₀ hΛ_pos]
      have hpow2 : (N : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) ^ p := pow_le_pow_right₀ hN_ge1_R hp_ge2
      calc (N : ℝ) = (N : ℝ)⁻¹ * (N : ℝ) ^ (2 : ℕ) := by field_simp [ne_of_gt hN_pos]
        _ ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ p := mul_le_mul_of_nonneg_left hpow2 (inv_nonneg.mpr (le_of_lt hN_pos))
    calc (N : ℝ) * ‖iteratedFDeriv ℝ j.val (fun w => u_sm (Λ⁻¹ • w)) y‖
      _ ≤ (N : ℝ) * (‖iteratedFDeriv ℝ j.val u_sm (Λ⁻¹ • y)‖ * (Λ⁻¹) ^ j.val) :=
        mul_le_mul_of_nonneg_left hcomp (le_of_lt hN_pos)
      _ ≤ (N : ℝ) * (B_u_all * Λ⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hBu_le j _) hpow (pow_nonneg (le_of_lt hΛ_inv_pos) _) (le_of_lt hB_u_pos)) (le_of_lt hN_pos)
      _ = B_u_all * ((N : ℝ) * Λ⁻¹) := by ring
      _ ≤ B_u_all * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hNΛ (le_of_lt hB_u_pos)
      _ = B_u_all / (N : ℝ) := by rw [div_eq_mul_inv]
  have hBu_over_N : B_u_all / (N : ℝ) < min 1 δ_d := by
    have hmin_pos : 0 < min 1 δ_d := lt_min zero_lt_one hδ_d_pos
    have h1 : B_u_all / min 1 δ_d < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    rw [div_lt_iff₀ hN_pos]
    have h2 := (div_lt_iff₀ hmin_pos).mp h1
    linarith
  have hU_denom_ge (y : R n) : c₀ / 2 ≤ |denom b k (jet k U_N y)| := by
    let zU : Tower n k (R q) := fun j => if j = 0 then 0 else jet k U_N y j
    let zψ : Tower n k (R q) := fun j => if j = 0 then 0 else jet k ψ y j
    have hdU : denom b k (jet k U_N y) = denom b k zU :=
      denom_depends_on_pos_orders hb_coeff fun j hj => by
        have hne : j ≠ 0 := fun h => by rw [h] at hj; exact Nat.lt_irrefl 0 hj
        simp only [zU, hne, ↓reduceIte]
    have hdψ : denom b k (jet k ψ y) = denom b k zψ :=
      denom_depends_on_pos_orders hb_coeff fun j hj => by
        have hne : j ≠ 0 := fun h => by rw [h] at hj; exact Nat.lt_irrefl 0 hj
        simp only [zψ, hne, ↓reduceIte]
    have hzψ_ball : zψ ∈ closedBall (0 : Tower n k (R q)) (B_ψ_all + 1) := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
      intro j
      by_cases hj : j = 0
      · simp only [zψ, hj, ↓reduceIte, norm_zero]; linarith
      · simp only [zψ, hj, ↓reduceIte]
        exact (hBψ_le j y).trans (by linarith)
    have hdist_z : dist zU zψ < min 1 δ_d := by
      rw [dist_pi_lt_iff (lt_min zero_lt_one hδ_d_pos)]
      intro j
      by_cases hj : j = 0
      · simp only [zU, zψ, hj, ↓reduceIte, dist_self]
        exact lt_min zero_lt_one hδ_d_pos
      · simp only [zU, zψ, hj, ↓reduceIte, dist_eq_norm]
        have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        exact lt_of_le_of_lt (hU_pos_diff j hj_pos y) hBu_over_N
    have hzU_ball : zU ∈ closedBall (0 : Tower n k (R q)) (B_ψ_all + 1) := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
      intro j
      by_cases hj : j = 0
      · simp only [zU, hj, ↓reduceIte, norm_zero]; linarith
      · simp only [zU, hj, ↓reduceIte]
        have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        change ‖iteratedFDeriv ℝ j.val U_N y‖ ≤ B_ψ_all + 1
        have htri := norm_le_norm_add_norm_sub' (iteratedFDeriv ℝ j.val U_N y) (iteratedFDeriv ℝ j.val ψ y)
        have hdiff := lt_of_le_of_lt (hU_pos_diff j hj_pos y) (lt_of_lt_of_le hBu_over_N (min_le_left _ _))
        linarith [hBψ_le j y]
    have hclose := hden_bd zU hzU_ball zψ hzψ_ball (lt_of_lt_of_le hdist_z (min_le_right _ _))
    rw [Real.dist_eq, ← hdU, ← hdψ] at hclose
    have h1 := hc₀_le y
    have h2 := abs_sub_abs_le_abs_sub (denom b k (jet k ψ y)) (denom b k (jet k U_N y))
    rw [abs_sub_comm] at h2
    linarith
  have hU_fits : Fits univ U_N b k := fun y _ => by
    show denom b k (jet k U_N y) ≠ 0
    intro h0
    have := hU_denom_ge y
    rw [h0, abs_zero] at this
    linarith
  have hU_jet_le (y : R n) (j : Fin (k + 1)) : ‖jet k U_N y j‖ ≤ C_U * (N : ℝ) := by
    by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext hj
      subst hj0
      change ‖iteratedFDeriv ℝ 0 U_N y‖ ≤ C_U * (N : ℝ)
      rw [norm_iteratedFDeriv_zero, hU_eq y]
      have h1 : ‖ψ y + (N : ℝ) • u_sm (Λ⁻¹ • y)‖ ≤ B_ψ_all + (N : ℝ) * B_u_all := by
        refine (norm_add_le _ _).trans (add_le_add (hψ_val_le y) ?_)
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hN_pos)]
        exact mul_le_mul_of_nonneg_left (hu_sm_val_le _) (le_of_lt hN_pos)
      have hCU : B_ψ_all + B_u_all + 1 ≤ C_U := le_max_right _ _
      nlinarith
    · have htri := norm_le_norm_add_norm_sub' (iteratedFDeriv ℝ j.val U_N y) (iteratedFDeriv ℝ j.val ψ y)
      have hdiff := (hU_pos_diff j (Nat.pos_of_ne_zero hj) y).trans
        (div_le_self (le_of_lt hB_u_pos) hN_ge1_R)
      have hCU : B_ψ_all + B_u_all + 1 ≤ C_U := le_max_right _ _
      change ‖iteratedFDeriv ℝ j.val U_N y‖ ≤ C_U * (N : ℝ)
      nlinarith [hBψ_le j y]
  -- Step 8: Define `T_N` and prove `‖jet k T_N y‖ ≤ C_T * ((N : ℝ) ^ p)⁻¹`!
  let T_N : R n → Mat n := fun y => ((N : ℝ) ^ (2 * p - 1))⁻¹ • variation u_N v_sm (Λ⁻¹ • y)
  -- Explicit entrywise expansion of `T_N y i j`:
  have hT_entry (y : R n) (i j : Fin n) :
      T_N y i j =
        ((N : ℝ) ^ (2 * p - 1))⁻¹ * (∑ r : Fin q,
          (du i r (Λ⁻¹ • y) * dv j r (Λ⁻¹ • y) + du j r (Λ⁻¹ • y) * dv i r (Λ⁻¹ • y))) +
        ((N : ℝ) ^ p)⁻¹ * (∑ r : Fin q,
          (dψ i r y * dv j r (Λ⁻¹ • y) + dψ j r y * dv i r (Λ⁻¹ • y))) := by
    have hfd_uN (a : Fin n) (r : Fin q) :
        fderiv ℝ u_N (Λ⁻¹ • y) (basisVector a) r =
          du a r (Λ⁻¹ • y) + ((N : ℝ)⁻¹ * Λ) * dψ a r y := by
      have h1 : ContDiff ℝ ∞ (fun w : R n => (N : ℝ)⁻¹ • ψ (Λ • w)) :=
        (hψ_cd.comp (contDiff_id.const_smul Λ)).const_smul (N : ℝ)⁻¹
      have hadd := fderiv_add (hu_sm_cd.differentiable (by simp) (Λ⁻¹ • y)) (h1.differentiable (by simp) (Λ⁻¹ • y))
      have hsm : fderiv ℝ (fun w : R n => (N : ℝ)⁻¹ • ψ (Λ • w)) (Λ⁻¹ • y) =
          (N : ℝ)⁻¹ • fderiv ℝ (fun w : R n => ψ (Λ • w)) (Λ⁻¹ • y) :=
        (((hψ_cd.comp (contDiff_id.const_smul Λ)).differentiable (by simp) _).hasFDerivAt.const_smul (N : ℝ)⁻¹).fderiv
      have hsc := fderiv_comp_smul hψ_cd Λ (Λ⁻¹ • y) (basisVector a)
      have hcancel : Λ • (Λ⁻¹ • y) = y := by
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hΛ_pos), one_smul]
      rw [hcancel] at hsc
      change fderiv ℝ (u_sm + fun w => (N : ℝ)⁻¹ • ψ (Λ • w)) (Λ⁻¹ • y) (basisVector a) r = _
      rw [hadd]
      change fderiv ℝ u_sm (Λ⁻¹ • y) (basisVector a) r +
        fderiv ℝ (fun w : R n => (N : ℝ)⁻¹ • ψ (Λ • w)) (Λ⁻¹ • y) (basisVector a) r = _
      rw [hsm]
      change fderiv ℝ u_sm (Λ⁻¹ • y) (basisVector a) r +
        (N : ℝ)⁻¹ * (fderiv ℝ (fun w : R n => ψ (Λ • w)) (Λ⁻¹ • y) (basisVector a) r) = _
      rw [hsc]
      simp only [Pi.smul_apply, smul_eq_mul, du, dψ]
      ring
    have hcoeff : ((N : ℝ) ^ (2 * p - 1))⁻¹ * ((N : ℝ)⁻¹ * Λ) = ((N : ℝ) ^ p)⁻¹ := by
      have hexp : (2 * p - 1) + 1 = p + p := by omega
      have hNpow : (N : ℝ) ^ (2 * p - 1) * (N : ℝ) = (N : ℝ) ^ p * (N : ℝ) ^ p := by
        rw [← pow_succ, hexp, pow_add]
      have hne1 : (N : ℝ) ^ (2 * p - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hN_pos)
      have hne2 : (N : ℝ) ^ p ≠ 0 := pow_ne_zero _ (ne_of_gt hN_pos)
      rw [show Λ = (N : ℝ) ^ p from rfl]
      field_simp [hne1, hne2, ne_of_gt hN_pos]
      linarith [hNpow]
    change ((N : ℝ) ^ (2 * p - 1))⁻¹ * (∑ r : Fin q,
      (fderiv ℝ u_N (Λ⁻¹ • y) (basisVector i) r * fderiv ℝ v_sm (Λ⁻¹ • y) (basisVector j) r +
       fderiv ℝ u_N (Λ⁻¹ • y) (basisVector j) r * fderiv ℝ v_sm (Λ⁻¹ • y) (basisVector i) r)) = _
    simp_rw [hfd_uN]
    have hsplit : (∑ r : Fin q,
        ((du i r (Λ⁻¹ • y) + ((N : ℝ)⁻¹ * Λ) * dψ i r y) * dv j r (Λ⁻¹ • y) +
         (du j r (Λ⁻¹ • y) + ((N : ℝ)⁻¹ * Λ) * dψ j r y) * dv i r (Λ⁻¹ • y))) =
        (∑ r : Fin q, (du i r (Λ⁻¹ • y) * dv j r (Λ⁻¹ • y) + du j r (Λ⁻¹ • y) * dv i r (Λ⁻¹ • y))) +
        ((N : ℝ)⁻¹ * Λ) * (∑ r : Fin q, (dψ i r y * dv j r (Λ⁻¹ • y) + dψ j r y * dv i r (Λ⁻¹ • y))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    change ((N : ℝ) ^ (2 * p - 1))⁻¹ * (∑ r : Fin q,
        ((du i r (Λ⁻¹ • y) + ((N : ℝ)⁻¹ * Λ) * dψ i r y) * dv j r (Λ⁻¹ • y) +
         (du j r (Λ⁻¹ • y) + ((N : ℝ)⁻¹ * Λ) * dψ j r y) * dv i r (Λ⁻¹ • y))) = _
    rw [hsplit, mul_add, ← mul_assoc, hcoeff]
  have hT_cd : ContDiff ℝ ∞ T_N := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    have hfn : (fun y => T_N y i j) = fun y =>
        ((N : ℝ) ^ (2 * p - 1))⁻¹ * (∑ r : Fin q,
          (du i r (Λ⁻¹ • y) * dv j r (Λ⁻¹ • y) + du j r (Λ⁻¹ • y) * dv i r (Λ⁻¹ • y))) +
        ((N : ℝ) ^ p)⁻¹ * (∑ r : Fin q,
          (dψ i r y * dv j r (Λ⁻¹ • y) + dψ j r y * dv i r (Λ⁻¹ • y))) := funext fun y => hT_entry y i j
    rw [hfn]
    have hsc : ContDiff ℝ ∞ (fun y : R n => Λ⁻¹ • y) := contDiff_id.const_smul Λ⁻¹
    exact (contDiff_const.mul (ContDiff.sum fun r _ =>
      ((hdu_cd i r).comp hsc).mul ((hdv_cd j r).comp hsc) |>.add
      (((hdu_cd j r).comp hsc).mul ((hdv_cd i r).comp hsc)))).add
      (contDiff_const.mul (ContDiff.sum fun r _ =>
        ((hdψ_cd i r).mul ((hdv_cd j r).comp hsc)).add
        ((hdψ_cd j r).mul ((hdv_cd i r).comp hsc))))
  have hT_Λper (y : R n) (a : Fin n) : T_N (y + Λ • basisVector a) = T_N y := by
    funext i j
    simp only [T_N, Pi.smul_apply, smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hΛ_pos), one_smul]
    have hv_per : Targets.variation u_N v_sm (Λ⁻¹ • y + basisVector a) i j =
        Targets.variation u_N v_sm (Λ⁻¹ • y) i j := by
      dsimp only [Targets.variation]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : fderiv ℝ u_N (Λ⁻¹ • y + basisVector a) (basisVector i) r = fderiv ℝ u_N (Λ⁻¹ • y) (basisVector i) r :=
        hpart_per hu_N_per i r (Λ⁻¹ • y) a
      have h2 : fderiv ℝ v_sm (Λ⁻¹ • y + basisVector a) (basisVector j) r = fderiv ℝ v_sm (Λ⁻¹ • y) (basisVector j) r :=
        hpart_per hv_sm_per j r (Λ⁻¹ • y) a
      have h3 : fderiv ℝ u_N (Λ⁻¹ • y + basisVector a) (basisVector j) r = fderiv ℝ u_N (Λ⁻¹ • y) (basisVector j) r :=
        hpart_per hu_N_per j r (Λ⁻¹ • y) a
      have h4 : fderiv ℝ v_sm (Λ⁻¹ • y + basisVector a) (basisVector i) r = fderiv ℝ v_sm (Λ⁻¹ • y) (basisVector i) r :=
        hpart_per hv_sm_per i r (Λ⁻¹ • y) a
      rw [h1, h2, h3, h4]
    rw [hv_per]
  have hT_symm : SymmetricOn univ T_N := by
    intro y _ i j
    change ((N : ℝ) ^ (2 * p - 1))⁻¹ * Targets.variation u_N v_sm (Λ⁻¹ • y) i j =
      ((N : ℝ) ^ (2 * p - 1))⁻¹ * Targets.variation u_N v_sm (Λ⁻¹ • y) j i
    congr 1
    dsimp only [Targets.variation]
    refine Finset.sum_congr rfl fun r _ => by ring
  -- Bound `‖jet k T_N y‖ ≤ C_T * ((N : ℝ) ^ p)⁻¹` via entrywise Leibniz rule!
  have hprod_le : ∀ {f₁ f₂ : R n → ℝ}, ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
      ∀ (m : ℕ), m ≤ k →
      (∀ s : ℕ, s ≤ k → ∀ w, ‖iteratedFDeriv ℝ s f₁ w‖ ≤ B_d) →
      (∀ s : ℕ, s ≤ k → ∀ w, ‖iteratedFDeriv ℝ s f₂ w‖ ≤ B_d) →
      ∀ y, ‖iteratedFDeriv ℝ m (fun w => f₁ w * f₂ w) y‖ ≤ (2 : ℝ) ^ k * B_d ^ 2 := by
    intro f₁ f₂ hf₁ hf₂ m hm h₁ h₂ y
    have hleib := norm_iteratedFDeriv_mul_le hf₁ hf₂ y (n := m) (by simp)
    have hsum_bd : ∑ s ∈ Finset.range (m + 1), ↑(m.choose s) * ‖iteratedFDeriv ℝ s f₁ y‖ *
        ‖iteratedFDeriv ℝ (m - s) f₂ y‖ ≤
        ∑ s ∈ Finset.range (m + 1), ↑(m.choose s) * B_d ^ 2 := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hb1 := h₁ s (hsm.trans hm) y
      have hb2 := h₂ (m - s) ((Nat.sub_le m s).trans hm) y
      have hch0 : (0 : ℝ) ≤ (m.choose s : ℝ) := Nat.cast_nonneg _
      calc (m.choose s : ℝ) * ‖iteratedFDeriv ℝ s f₁ y‖ * ‖iteratedFDeriv ℝ (m - s) f₂ y‖
        _ ≤ (m.choose s : ℝ) * B_d * B_d :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb1 hch0) hb2 (norm_nonneg _) (mul_nonneg hch0 (le_of_lt hBd_pos))
        _ = (m.choose s : ℝ) * B_d ^ 2 := by ring
    have hchoose : (∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ)) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    have hpow2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hm
    calc ‖iteratedFDeriv ℝ m (fun w => f₁ w * f₂ w) y‖
      _ ≤ ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) * B_d ^ 2 := hleib.trans hsum_bd
      _ = (∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ)) * B_d ^ 2 := by rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ m * B_d ^ 2 := by rw [hchoose]
      _ ≤ (2 : ℝ) ^ k * B_d ^ 2 := mul_le_mul_of_nonneg_right hpow2 (sq_nonneg B_d)
  have hT_jet_le (y : R n) : ‖jet k T_N y‖ ≤ C_T * ((N : ℝ) ^ p)⁻¹ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCT_nonneg (inv_nonneg.mpr (le_of_lt hΛ_pos)))]
    intro m
    change ‖iteratedFDeriv ℝ m.val T_N y‖ ≤ C_T * ((N : ℝ) ^ p)⁻¹
    refine norm_iteratedFDeriv_mat_le hT_cd m.val y
      (mul_nonneg hCT_nonneg (inv_nonneg.mpr (le_of_lt hΛ_pos))) fun i j => ?_
    have hfn : (fun w => T_N w i j) = fun w =>
        ((N : ℝ) ^ (2 * p - 1))⁻¹ * (∑ r : Fin q,
          (du i r (Λ⁻¹ • w) * dv j r (Λ⁻¹ • w) + du j r (Λ⁻¹ • w) * dv i r (Λ⁻¹ • w))) +
        ((N : ℝ) ^ p)⁻¹ * (∑ r : Fin q,
          (dψ i r w * dv j r (Λ⁻¹ • w) + dψ j r w * dv i r (Λ⁻¹ • w))) := funext fun w => hT_entry w i j
    rw [hfn]
    have hsc : ContDiff ℝ ∞ (fun w : R n => Λ⁻¹ • w) := contDiff_id.const_smul Λ⁻¹
    have hscaled_bd : ∀ {f : R n → ℝ}, ContDiff ℝ ∞ f →
        (∀ s : ℕ, s ≤ k → ∀ w, ‖iteratedFDeriv ℝ s f w‖ ≤ B_d) →
        ∀ s : ℕ, s ≤ k → ∀ w, ‖iteratedFDeriv ℝ s (fun z => f (Λ⁻¹ • z)) w‖ ≤ B_d := by
      intro f hf hbd s hs w
      have hc := norm_iteratedFDeriv_comp_smul_le hf Λ⁻¹ s w
      rw [abs_of_pos hΛ_inv_pos] at hc
      exact hc.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (le_of_lt hΛ_inv_pos) hΛ_inv_le1) |>.trans (hbd s hs _))
    have hdu_bd (a : Fin n) (r : Fin q) : ∀ s ≤ k, ∀ w, ‖iteratedFDeriv ℝ s (fun z => du a r (Λ⁻¹ • z)) w‖ ≤ B_d :=
      hscaled_bd (hdu_cd a r) fun s hs w => hBdu_le a r ⟨s, Nat.lt_succ_of_le hs⟩ w
    have hdv_bd (a : Fin n) (r : Fin q) : ∀ s ≤ k, ∀ w, ‖iteratedFDeriv ℝ s (fun z => dv a r (Λ⁻¹ • z)) w‖ ≤ B_d :=
      hscaled_bd (hdv_cd a r) fun s hs w => hBdv_le a r ⟨s, Nat.lt_succ_of_le hs⟩ w
    have hdψ_bd (a : Fin n) (r : Fin q) : ∀ s ≤ k, ∀ w, ‖iteratedFDeriv ℝ s (dψ a r) w‖ ≤ B_d :=
      fun s hs w => hBdψ_le a r ⟨s, Nat.lt_succ_of_le hs⟩ w
    let S₁ : R n → ℝ := fun w => ∑ r : Fin q, (du i r (Λ⁻¹ • w) * dv j r (Λ⁻¹ • w) + du j r (Λ⁻¹ • w) * dv i r (Λ⁻¹ • w))
    let S₂ : R n → ℝ := fun w => ∑ r : Fin q, (dψ i r w * dv j r (Λ⁻¹ • w) + dψ j r w * dv i r (Λ⁻¹ • w))
    have hS₁_cd : ContDiff ℝ ∞ S₁ := ContDiff.sum fun r _ =>
      (((hdu_cd i r).comp hsc).mul ((hdv_cd j r).comp hsc)).add (((hdu_cd j r).comp hsc).mul ((hdv_cd i r).comp hsc))
    have hS₂_cd : ContDiff ℝ ∞ S₂ := ContDiff.sum fun r _ =>
      ((hdψ_cd i r).mul ((hdv_cd j r).comp hsc)).add ((hdψ_cd j r).mul ((hdv_cd i r).comp hsc))
    have hS₁_bd : ‖iteratedFDeriv ℝ m.val S₁ y‖ ≤ 2 * (q : ℝ) * (2 : ℝ) ^ k * B_d ^ 2 := by
      let g₁ : Fin q → R n → ℝ := fun r =>
        (fun w => du i r (Λ⁻¹ • w) * dv j r (Λ⁻¹ • w)) + (fun w => du j r (Λ⁻¹ • w) * dv i r (Λ⁻¹ • w))
      have hg₁_cd : ∀ r ∈ (Finset.univ : Finset (Fin q)), ContDiff ℝ (m.val : WithTop ℕ∞) (g₁ r) := fun r _ =>
        ((((hdu_cd i r).comp hsc).mul ((hdv_cd j r).comp hsc)).add
          (((hdu_cd j r).comp hsc).mul ((hdv_cd i r).comp hsc))).of_le (WithTop.coe_le_coe.mpr le_top)
      have hsum_eq : S₁ = fun w => ∑ r : Fin q, g₁ r w := by funext w; simp [S₁, g₁]
      rw [hsum_eq, iteratedFDeriv_sum hg₁_cd, Finset.sum_apply]
      refine (norm_sum_le Finset.univ _).trans ?_
      calc ∑ r : Fin q, ‖iteratedFDeriv ℝ m.val (g₁ r) y‖
        _ ≤ ∑ _r : Fin q, (2 * ((2 : ℝ) ^ k * B_d ^ 2)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          dsimp only [g₁]
          have hf1 : ContDiff ℝ ∞ (fun w => du i r (Λ⁻¹ • w) * dv j r (Λ⁻¹ • w)) :=
            ((hdu_cd i r).comp hsc).mul ((hdv_cd j r).comp hsc)
          have hf2 : ContDiff ℝ ∞ (fun w => du j r (Λ⁻¹ • w) * dv i r (Λ⁻¹ • w)) :=
            ((hdu_cd j r).comp hsc).mul ((hdv_cd i r).comp hsc)
          rw [iteratedFDeriv_add_apply
            (hf1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
            (hf2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
          have b1 := hprod_le ((hdu_cd i r).comp hsc) ((hdv_cd j r).comp hsc) m.val (Nat.lt_succ_iff.mp m.isLt)
            (hdu_bd i r) (hdv_bd j r) y
          have b2 := hprod_le ((hdu_cd j r).comp hsc) ((hdv_cd i r).comp hsc) m.val (Nat.lt_succ_iff.mp m.isLt)
            (hdu_bd j r) (hdv_bd i r) y
          dsimp only [Function.comp_apply] at b1 b2
          linarith [norm_add_le (iteratedFDeriv ℝ m.val (fun w => du i r (Λ⁻¹ • w) * dv j r (Λ⁻¹ • w)) y)
            (iteratedFDeriv ℝ m.val (fun w => du j r (Λ⁻¹ • w) * dv i r (Λ⁻¹ • w)) y)]
        _ = 2 * (q : ℝ) * (2 : ℝ) ^ k * B_d ^ 2 := by simp; ring
    have hS₂_bd : ‖iteratedFDeriv ℝ m.val S₂ y‖ ≤ 2 * (q : ℝ) * (2 : ℝ) ^ k * B_d ^ 2 := by
      let g₂ : Fin q → R n → ℝ := fun r =>
        (fun w => dψ i r w * dv j r (Λ⁻¹ • w)) + (fun w => dψ j r w * dv i r (Λ⁻¹ • w))
      have hg₂_cd : ∀ r ∈ (Finset.univ : Finset (Fin q)), ContDiff ℝ (m.val : WithTop ℕ∞) (g₂ r) := fun r _ =>
        (((hdψ_cd i r).mul ((hdv_cd j r).comp hsc)).add
          ((hdψ_cd j r).mul ((hdv_cd i r).comp hsc))).of_le (WithTop.coe_le_coe.mpr le_top)
      have hsum_eq : S₂ = fun w => ∑ r : Fin q, g₂ r w := by funext w; simp [S₂, g₂]
      rw [hsum_eq, iteratedFDeriv_sum hg₂_cd, Finset.sum_apply]
      refine (norm_sum_le Finset.univ _).trans ?_
      calc ∑ r : Fin q, ‖iteratedFDeriv ℝ m.val (g₂ r) y‖
        _ ≤ ∑ _r : Fin q, (2 * ((2 : ℝ) ^ k * B_d ^ 2)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          dsimp only [g₂]
          have hf1 : ContDiff ℝ ∞ (fun w => dψ i r w * dv j r (Λ⁻¹ • w)) :=
            (hdψ_cd i r).mul ((hdv_cd j r).comp hsc)
          have hf2 : ContDiff ℝ ∞ (fun w => dψ j r w * dv i r (Λ⁻¹ • w)) :=
            (hdψ_cd j r).mul ((hdv_cd i r).comp hsc)
          rw [iteratedFDeriv_add_apply
            (hf1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
            (hf2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
          have b1 := hprod_le (hdψ_cd i r) ((hdv_cd j r).comp hsc) m.val (Nat.lt_succ_iff.mp m.isLt)
            (hdψ_bd i r) (hdv_bd j r) y
          have b2 := hprod_le (hdψ_cd j r) ((hdv_cd i r).comp hsc) m.val (Nat.lt_succ_iff.mp m.isLt)
            (hdψ_bd j r) (hdv_bd i r) y
          dsimp only [Function.comp_apply] at b1 b2
          linarith [norm_add_le (iteratedFDeriv ℝ m.val (fun w => dψ i r w * dv j r (Λ⁻¹ • w)) y)
            (iteratedFDeriv ℝ m.val (fun w => dψ j r w * dv i r (Λ⁻¹ • w)) y)]
        _ = 2 * (q : ℝ) * (2 : ℝ) ^ k * B_d ^ 2 := by simp; ring
    have hpow_le : ((N : ℝ) ^ (2 * p - 1))⁻¹ ≤ ((N : ℝ) ^ p)⁻¹ :=
      (inv_le_inv₀ (pow_pos hN_pos _) (pow_pos hN_pos _)).mpr (pow_le_pow_right₀ hN_ge1_R (by omega))
    have hsm1 : iteratedFDeriv ℝ m.val (((N : ℝ) ^ (2 * p - 1))⁻¹ • S₁) y =
        ((N : ℝ) ^ (2 * p - 1))⁻¹ • iteratedFDeriv ℝ m.val S₁ y :=
      iteratedFDeriv_const_smul_apply (a := ((N : ℝ) ^ (2 * p - 1))⁻¹)
        (hS₁_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    have hsm2 : iteratedFDeriv ℝ m.val (((N : ℝ) ^ p)⁻¹ • S₂) y =
        ((N : ℝ) ^ p)⁻¹ • iteratedFDeriv ℝ m.val S₂ y :=
      iteratedFDeriv_const_smul_apply (a := ((N : ℝ) ^ p)⁻¹)
        (hS₂_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    have hsm1_cd : ContDiff ℝ ∞ (((N : ℝ) ^ (2 * p - 1))⁻¹ • S₁) := by
      rw [Pi.smul_def]; exact hS₁_cd.const_smul _
    have hsm2_cd : ContDiff ℝ ∞ (((N : ℝ) ^ p)⁻¹ • S₂) := by
      rw [Pi.smul_def]; exact hS₂_cd.const_smul _
    change ‖iteratedFDeriv ℝ m.val (((N : ℝ) ^ (2 * p - 1))⁻¹ • S₁ + ((N : ℝ) ^ p)⁻¹ • S₂) y‖ ≤ _
    rw [iteratedFDeriv_add_apply (hsm1_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hsm2_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    refine (norm_add_le _ _).trans ?_
    rw [hsm1, hsm2, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hN_pos) _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hN_pos) _))]
    have h1 : ((N : ℝ) ^ (2 * p - 1))⁻¹ * ‖iteratedFDeriv ℝ m.val S₁ y‖ ≤
        ((N : ℝ) ^ p)⁻¹ * (2 * (q : ℝ) * (2 : ℝ) ^ k * B_d ^ 2) :=
      mul_le_mul hpow_le hS₁_bd (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg (le_of_lt hN_pos) _))
    have h2 : ((N : ℝ) ^ p)⁻¹ * ‖iteratedFDeriv ℝ m.val S₂ y‖ ≤
        ((N : ℝ) ^ p)⁻¹ * (2 * (q : ℝ) * (2 : ℝ) ^ k * B_d ^ 2) :=
      mul_le_mul_of_nonneg_left hS₂_bd (inv_nonneg.mpr (pow_nonneg (le_of_lt hN_pos) _))
    calc ((N : ℝ) ^ (2 * p - 1))⁻¹ * ‖iteratedFDeriv ℝ m.val S₁ y‖ +
          ((N : ℝ) ^ p)⁻¹ * ‖iteratedFDeriv ℝ m.val S₂ y‖
      _ ≤ ((N : ℝ) ^ p)⁻¹ * (2 * (q : ℝ) * (2 : ℝ) ^ k * B_d ^ 2) +
          ((N : ℝ) ^ p)⁻¹ * (2 * (q : ℝ) * (2 : ℝ) ^ k * B_d ^ 2) := add_le_add h1 h2
      _ = C_T * ((N : ℝ) ^ p)⁻¹ := by dsimp [C_T]; ring
  -- Step 9: Solve `variation U_N W_N = T_N` via `displacement A b k U_N T_N` and pull back `w_N x := W_N (Λ • x)`!
  let W_N : R n → R q := displacement A b k U_N T_N
  have hW_cd : ContDiff ℝ ∞ W_N := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact displacement_smooth A b k (fun z => hU_N_cd.contDiffAt) hU_fits (fun z => hT_cd.contDiffAt) ⟨y, trivial⟩
  have hW_sol (y : R n) (i j : Fin n) : variation U_N W_N y i j = T_N y i j :=
    recipe_inverse hA isOpen_univ (fun z => hU_N_cd.contDiffAt) hU_fits
      (fun z => hT_cd.contDiffAt) hT_symm y trivial i j
  have hW_Λper (y : R n) (a : Fin n) : W_N (y + Λ • basisVector a) = W_N y := by
    have hjeU : jet k U_N (y + Λ • basisVector a) = jet k U_N y := by
      funext m
      have hfn : U_N = fun z => U_N (z + Λ • basisVector a) := funext fun z => (hU_Λper z a).symm
      conv_rhs => rw [hfn]
      exact (iteratedFDeriv_comp_add_right (f := U_N) m.val (Λ • basisVector a) y).symm
    have hjeT : jet k T_N (y + Λ • basisVector a) = jet k T_N y := by
      funext m
      have hfn : T_N = fun z => T_N (z + Λ • basisVector a) := funext fun z => (hT_Λper z a).symm
      conv_rhs => rw [hfn]
      exact (iteratedFDeriv_comp_add_right (f := T_N) m.val (Λ • basisVector a) y).symm
    simp only [W_N, displacement, recipe, hjeU, hjeT]
  have hW_norm (y : R n) : ‖W_N y‖ < ε / 4 := by
    have hMN : 1 ≤ C_U * (N : ℝ) := by nlinarith
    have hrec := hrec_bd (C_U * (N : ℝ)) hMN y (jet k U_N y) (jet k T_N y) (hU_jet_le y) (hU_denom_ge y)
    have hbound : ‖W_N y‖ ≤ C_W / (N : ℝ) := by
      calc ‖W_N y‖
        _ ≤ C_rec * (C_U * (N : ℝ)) ^ D_rec * ‖jet k T_N y‖ := hrec
        _ ≤ C_rec * (C_U * (N : ℝ)) ^ D_rec * (C_T * ((N : ℝ) ^ p)⁻¹) :=
          mul_le_mul_of_nonneg_left (hT_jet_le y) (mul_nonneg hC_rec (pow_nonneg (by linarith) D_rec))
        _ = C_W * ((N : ℝ) ^ D_rec * ((N : ℝ) ^ (D_rec + 2))⁻¹) := by
          dsimp [C_W, p]; rw [mul_pow]; ring
        _ = C_W / ((N : ℝ) ^ (2 : ℕ)) := by
          rw [pow_add]
          field_simp [pow_ne_zero D_rec (ne_of_gt hN_pos), ne_of_gt hN_pos]
        _ ≤ C_W / (N : ℝ) := by
          refine div_le_div_of_nonneg_left hCW_nonneg hN_pos ?_
          nlinarith [sq_nonneg (N : ℝ)]
    have hN_CW : 4 * C_W / ε < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN_gt
    have hlt : C_W / (N : ℝ) < ε / 4 := by
      rw [div_lt_iff₀ hN_pos]
      have h1 := (div_lt_iff₀ hε).mp hN_CW
      linarith
    exact lt_of_le_of_lt hbound hlt
  let w_N : R n → R q := fun x => W_N (Λ • x)
  have hw_N_cd : ContDiff ℝ ∞ w_N := hW_cd.comp (contDiff_id.const_smul Λ)
  have hw_N_per : IsPeriodicZ w_N := fun x a => by
    simp only [w_N, smul_add, hW_Λper (Λ • x) a]
  have hw_N_sol (x : R n) (i j : Fin n) : variation u_N w_N x i j = variation u_N v_sm x i j := by
    let y : R n := Λ • x
    have hyx : Λ⁻¹ • y = x := by simp [y, smul_smul, inv_mul_cancel₀ (ne_of_gt hΛ_pos)]
    have hfd_U (a : Fin n) : fderiv ℝ U_N y (basisVector a) = ((N : ℝ) * Λ⁻¹) • fderiv ℝ u_N x (basisVector a) := by
      have hsm : fderiv ℝ U_N y = (N : ℝ) • fderiv ℝ (fun z => u_N (Λ⁻¹ • z)) y :=
        (((hu_N_cd.comp (contDiff_id.const_smul Λ⁻¹)).differentiable (by simp) y).hasFDerivAt.const_smul (N : ℝ)).fderiv
      rw [hsm]
      change (N : ℝ) • fderiv ℝ (fun z => u_N (Λ⁻¹ • z)) y (basisVector a) = _
      rw [fderiv_comp_smul hu_N_cd Λ⁻¹ y (basisVector a), hyx, smul_smul]
    have hfd_W (a : Fin n) : fderiv ℝ W_N y (basisVector a) = Λ⁻¹ • fderiv ℝ w_N x (basisVector a) := by
      have hW_eq : W_N = fun z => w_N (Λ⁻¹ • z) := funext fun z => by
        simp [w_N, smul_smul, mul_inv_cancel₀ (ne_of_gt hΛ_pos)]
      conv_lhs => rw [hW_eq]
      rw [fderiv_comp_smul hw_N_cd Λ⁻¹ y (basisVector a), hyx]
    have hscale : Targets.variation U_N W_N y i j = ((N : ℝ) ^ (2 * p - 1))⁻¹ * Targets.variation u_N w_N x i j := by
      have hc : (N : ℝ) * Λ⁻¹ * Λ⁻¹ = ((N : ℝ) ^ (2 * p - 1))⁻¹ := by
        have hexp : 2 * p = (2 * p - 1) + 1 := by omega
        have hNpow : (N : ℝ) ^ (2 * p - 1) * (N : ℝ) = Λ * Λ := by
          rw [← pow_succ, ← hexp, show Λ = (N : ℝ) ^ p from rfl, ← pow_add, two_mul]
        have hne1 : (N : ℝ) ^ (2 * p - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hN_pos)
        field_simp [hne1, ne_of_gt hΛ_pos]
        linarith [hNpow]
      dsimp only [Targets.variation]
      simp only [hfd_U, hfd_W, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hc]; ring
    have heq := hW_sol y i j
    rw [hscale] at heq
    change ((N : ℝ) ^ (2 * p - 1))⁻¹ * Targets.variation u_N w_N x i j =
      ((N : ℝ) ^ (2 * p - 1))⁻¹ * Targets.variation u_N v_sm (Λ⁻¹ • y) i j at heq
    rw [hyx] at heq
    exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ (ne_of_gt hN_pos))) heq
  -- Step 10: Assemble `f₁ = u_N + (v_sm - w_N)` and `f₂ = u_N - (v_sm - w_N)`!
  let v_N : R n → R q := v_sm - w_N
  let f₁ : R n → R q := u_N + v_N
  let f₂ : R n → R q := u_N - v_N
  have hv_N_cd : ContDiff ℝ ∞ v_N := hv_sm_cd.sub hw_N_cd
  have hf₁_cd : ContDiff ℝ ∞ f₁ := hu_N_cd.add hv_N_cd
  have hf₂_cd : ContDiff ℝ ∞ f₂ := hu_N_cd.sub hv_N_cd
  have hv_N_per : IsPeriodicZ v_N := fun x a => by
    simp only [v_N, Pi.sub_apply, hv_sm_per x a, hw_N_per x a]
  have hf₁_per : IsPeriodicZ f₁ := fun x a => by
    simp only [f₁, Pi.add_apply, hu_N_per x a, hv_N_per x a]
  have hf₂_per : IsPeriodicZ f₂ := fun x a => by
    simp only [f₂, Pi.sub_apply, hu_N_per x a, hv_N_per x a]
  refine ⟨f₁, f₂, smoothMap_rn_iff.mpr hf₁_cd, smoothMap_rn_iff.mpr hf₂_cd, hf₁_per, hf₂_per, ?_, ?_, ?_⟩
  · -- `Immersion n (pairMap f₁ f₂)`!
    have hpair_cd : ContDiff ℝ ∞ (pairMap f₁ f₂) := by
      refine contDiff_pi.mpr fun r => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simpa [pairMap, Fin.append_left] using (contDiff_pi.mp hf₁_cd i)
      · simpa [pairMap, Fin.append_right] using (contDiff_pi.mp hf₂_cd i)
    refine ⟨smoothMap_rn_iff.mpr hpair_cd, fun c x _ => ?_⟩
    rw [chart_rn_eq_refl c]
    change Function.Injective (fderiv ℝ (pairMap f₁ f₂) x)
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hf₁_v : fderiv ℝ f₁ x v = 0 := by
      funext r
      have hpr : fderiv ℝ (fun y => pairMap f₁ f₂ y (Fin.castAdd q r)) x v = 0 := by
        have h1 : fderiv ℝ (fun y => pairMap f₁ f₂ y (Fin.castAdd q r)) x =
            (coordProj (Fin.castAdd q r)).comp (fderiv ℝ (pairMap f₁ f₂) x) :=
          ((coordProj (Fin.castAdd q r)).hasFDerivAt.comp x
            (hpair_cd.differentiable (by simp) x).hasFDerivAt).fderiv
        rw [h1]; simp [coordProj, hv]
      have hfn : (fun y => pairMap f₁ f₂ y (Fin.castAdd q r)) = fun y => f₁ y r := by
        funext y; simp [pairMap]
      rw [hfn] at hpr
      have h2 : fderiv ℝ (fun y => f₁ y r) x = (coordProj r).comp (fderiv ℝ f₁ x) :=
        ((coordProj r).hasFDerivAt.comp x (hf₁_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      have h3 := congrArg (fun L : R n →L[ℝ] ℝ => L v) h2
      simpa [coordProj, hpr] using h3.symm
    have hf₂_v : fderiv ℝ f₂ x v = 0 := by
      funext r
      have hpr : fderiv ℝ (fun y => pairMap f₁ f₂ y (Fin.natAdd q r)) x v = 0 := by
        have h1 : fderiv ℝ (fun y => pairMap f₁ f₂ y (Fin.natAdd q r)) x =
            (coordProj (Fin.natAdd q r)).comp (fderiv ℝ (pairMap f₁ f₂) x) :=
          ((coordProj (Fin.natAdd q r)).hasFDerivAt.comp x
            (hpair_cd.differentiable (by simp) x).hasFDerivAt).fderiv
        rw [h1]; simp [coordProj, hv]
      have hfn : (fun y => pairMap f₁ f₂ y (Fin.natAdd q r)) = fun y => f₂ y r := by
        funext y; simp [pairMap]
      rw [hfn] at hpr
      have h2 : fderiv ℝ (fun y => f₂ y r) x = (coordProj r).comp (fderiv ℝ f₂ x) :=
        ((coordProj r).hasFDerivAt.comp x (hf₂_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      have h3 := congrArg (fun L : R n →L[ℝ] ℝ => L v) h2
      simpa [coordProj, hpr] using h3.symm
    have hu_v : fderiv ℝ u_N x v = 0 := by
      have hsum : f₁ + f₂ = (2 : ℝ) • u_N := by
        funext y r; simp only [f₁, f₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hfd_sum : fderiv ℝ (f₁ + f₂) x v = 0 := by
        rw [fderiv_add (hf₁_cd.differentiable (by simp) x) (hf₂_cd.differentiable (by simp) x)]
        change fderiv ℝ f₁ x v + fderiv ℝ f₂ x v = 0
        rw [hf₁_v, hf₂_v, add_zero]
      rw [hsum, fderiv_const_smul (hu_N_cd.differentiable (by simp) x) (2 : ℝ)] at hfd_sum
      change (2 : ℝ) • fderiv ℝ u_N x v = 0 at hfd_sum
      exact (smul_eq_zero.mp hfd_sum).resolve_left (by norm_num)
    have hU_v : fderiv ℝ U_N (Λ • x) v = 0 := by
      have hsm : fderiv ℝ U_N (Λ • x) = (N : ℝ) • fderiv ℝ (fun z => u_N (Λ⁻¹ • z)) (Λ • x) :=
        (((hu_N_cd.comp (contDiff_id.const_smul Λ⁻¹)).differentiable (by simp) _).hasFDerivAt.const_smul (N : ℝ)).fderiv
      have hyx : Λ⁻¹ • (Λ • x) = x := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hΛ_pos), one_smul]
      rw [hsm]
      change (N : ℝ) • fderiv ℝ (fun z => u_N (Λ⁻¹ • z)) (Λ • x) v = 0
      rw [fderiv_comp_smul hu_N_cd Λ⁻¹ (Λ • x) v, hyx, hu_v, smul_zero, smul_zero]
    have hinj := fits_immersion hA isOpen_univ (fun z => hU_N_cd.contDiffAt) hU_fits (Λ • x) trivial
    exact hinj (by simpa using hU_v)
  · -- `EqualMetric f₁ f₂`!
    intro c x _
    rw [chart_rn_eq_refl c]
    change phi f₁ x = phi f₂ x
    refine phi_add_eq_phi_sub_of_variation_eq_zero hu_N_cd hv_N_cd x fun i j => ?_
    have hsub : Targets.variation u_N v_N x i j =
        Targets.variation u_N v_sm x i j - Targets.variation u_N w_N x i j := by
      have hfd := fderiv_sub (hv_sm_cd.differentiable (by simp) x) (hw_N_cd.differentiable (by simp) x)
      dsimp only [Targets.variation, v_N]
      rw [hfd, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      change fderiv ℝ u_N x (basisVector i) r * (fderiv ℝ v_sm x (basisVector j) r - fderiv ℝ w_N x (basisVector j) r) +
        fderiv ℝ u_N x (basisVector j) r * (fderiv ℝ v_sm x (basisVector i) r - fderiv ℝ w_N x (basisVector i) r) = _
      ring
    rw [hsub, hw_N_sol x i j, sub_self]
  · -- `C^0`-closeness `< ε`!
    intro x
    have hψ_small : ‖(N : ℝ)⁻¹ • ψ (Λ • x)‖ < ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hN_pos))]
      have hN_ψ : 4 * B_ψ_all / ε < (N : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN_gt
      have h1 := (div_lt_iff₀ hε).mp hN_ψ
      have h2 : (N : ℝ)⁻¹ * B_ψ_all < ε / 4 := by
        rw [← div_eq_inv_mul, div_lt_iff₀ hN_pos]; linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hψ_val_le _) (inv_nonneg.mpr (le_of_lt hN_pos))) h2
    have hw_small : ‖w_N x‖ < ε / 4 := hW_norm (Λ • x)
    have h1_eq : f₁ x - f₁₀ x = (u_sm x - u₀ x) + (v_sm x - v₀ x) + (N : ℝ)⁻¹ • ψ (Λ • x) - w_N x := by
      funext r
      simp only [f₁, u_N, v_N, u₀, v₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2_eq : f₂ x - f₂₀ x = (u_sm x - u₀ x) - (v_sm x - v₀ x) + (N : ℝ)⁻¹ • ψ (Λ • x) + w_N x := by
      funext r
      simp only [f₂, u_N, v_N, u₀, v₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    constructor
    · rw [h1_eq]
      linarith [norm_sub_le ((u_sm x - u₀ x) + (v_sm x - v₀ x) + (N : ℝ)⁻¹ • ψ (Λ • x)) (w_N x),
        norm_add_le ((u_sm x - u₀ x) + (v_sm x - v₀ x)) ((N : ℝ)⁻¹ • ψ (Λ • x)),
        norm_add_le (u_sm x - u₀ x) (v_sm x - v₀ x),
        hu_sm_close x, hv_sm_close x, hψ_small, hw_small]
    · rw [h2_eq]
      linarith [norm_add_le ((u_sm x - u₀ x) - (v_sm x - v₀ x) + (N : ℝ)⁻¹ • ψ (Λ • x)) (w_N x),
        norm_add_le ((u_sm x - u₀ x) - (v_sm x - v₀ x)) ((N : ℝ)⁻¹ • ψ (Λ • x)),
        norm_sub_le (u_sm x - u₀ x) (v_sm x - v₀ x),
        hu_sm_close x, hv_sm_close x, hψ_small, hw_small]

/-- Main Theorem 3D-2 (`Gromov78AboveSn`): `C^0`-density of equal-metric smooth joint immersions
for `q > s_n` on BOTH open `ℝ^n` (every compact `K`) AND compact `T^n = (ℝ/ℤ)^n`. -/
theorem gromov78_above_sn : Gromov78AboveSn := by
  intro n q hn hq
  refine ⟨?_, fun f₁₀ f₂₀ ε hf₁₀ hf₂₀ hp₁₀ hp₂₀ hε =>
    gromov78_torus hn hq f₁₀ f₂₀ hf₁₀ hf₂₀ hp₁₀ hp₂₀ hε⟩
  intro f₁₀ f₂₀ K ε hf₁₀ hf₂₀ hK hε
  obtain ⟨Rad, hR⟩ := hK.isBounded.subset_closedBall (0 : R n)
  let M : ℝ := max 1 Rad
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKM : ∀ x ∈ K, ‖x‖ ≤ M := fun x hx =>
    (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_right _ _)
  let χ : ContDiffBump (0 : R n) := ⟨M, 3 * M / 2, hM_pos, by linarith⟩
  let wrap : R n → R n := fun s i => (s i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M
  let h₁ : R n → R q := fun s => χ (wrap s) • f₁₀ (wrap s)
  let h₂ : R n → R q := fun s => χ (wrap s) • f₂₀ (wrap s)
  have hcont_per : ∀ (f₀ : R n → R q), Continuous f₀ →
      Continuous (fun s => χ (wrap s) • f₀ (wrap s)) ∧
      IsPeriodicZ (fun s => χ (wrap s) • f₀ (wrap s)) := by
    intro f₀ hf₀
    have hper : IsPeriodicZ (fun s => χ (wrap s) • f₀ (wrap s)) := by
      intro s i
      have hw : wrap (s + basisVector i) = wrap s := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [wrap, Pi.add_apply, basisVector, Pi.single_eq_same,
            Int.floor_add_one, Int.cast_add, Int.cast_one]
          ring
        · simp [wrap, basisVector, Pi.single_eq_of_ne hj]
      simp [hw]
    refine ⟨continuous_iff_continuousAt.mpr fun s => ?_, hper⟩
    by_cases hint : ∃ i : Fin n, s i = (⌊s i⌋ : ℝ)
    · rcases hint with ⟨i, hi⟩
      have hev : (fun u => χ (wrap u) • f₀ (wrap u)) =ᶠ[𝓝 s] fun _ => 0 := by
        have hopen : IsOpen {u : R n | u i ∈ Ioo (s i - 1 / 8) (s i + 1 / 8)} :=
          isOpen_Ioo.preimage (continuous_apply i)
        filter_upwards [hopen.mem_nhds (⟨by linarith, by linarith⟩ : s i ∈ Ioo (s i - 1 / 8) (s i + 1 / 8))] with u hu
        have hχ0 : χ (wrap u) = 0 := by
          apply χ.zero_of_le_dist
          rw [dist_zero_right]
          dsimp only [χ]
          have hcoord : |wrap u i| ≤ ‖wrap u‖ := by simpa using norm_le_pi_norm (wrap u) i
          refine le_trans ?_ hcoord
          by_cases hge : s i ≤ u i
          · have hfl : ⌊u i⌋ = ⌊s i⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hu.2]⟩
            have hw : wrap u i < -(3 * M / 2) := by
              simp only [wrap, hfl]; nlinarith [hu.2]
            rw [abs_of_nonpos (by linarith)]; linarith
          · push Not at hge
            have hfl : ⌊u i⌋ = ⌊s i⌋ - 1 := Int.floor_eq_iff.mpr
              ⟨by push_cast; linarith [hu.1], by push_cast; linarith⟩
            have hw : 3 * M / 2 < wrap u i := by
              simp only [wrap, hfl]; push_cast; nlinarith [hu.1]
            rw [abs_of_nonneg (by linarith)]; linarith
        simp [hχ0]
      exact continuousAt_const.congr hev.symm
    · push Not at hint
      let g_loc : R n → R q := fun u =>
        χ (fun i => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M) •
          f₀ (fun i => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M)
      have hw_c : Continuous (fun u : R n => fun i : Fin n => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M) :=
        continuous_pi fun i => (((continuous_apply i).sub continuous_const).mul continuous_const).sub continuous_const
      have hg_cont : Continuous g_loc := (χ.continuous.comp hw_c).smul (hf₀.comp hw_c)
      have hopen : IsOpen (Set.pi Set.univ fun i : Fin n => Ioo ((⌊s i⌋ : ℝ)) ((⌊s i⌋ : ℝ) + 1)) :=
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
      have hs_in : s ∈ Set.pi Set.univ fun i : Fin n => Ioo ((⌊s i⌋ : ℝ)) ((⌊s i⌋ : ℝ) + 1) :=
        fun i _ => ⟨lt_of_le_of_ne (Int.floor_le (s i)) (Ne.symm (hint i)), Int.lt_floor_add_one (s i)⟩
      have hev : (fun u => χ (wrap u) • f₀ (wrap u)) =ᶠ[𝓝 s] g_loc := by
        filter_upwards [hopen.mem_nhds hs_in] with u hu
        have hfl : ∀ i : Fin n, ⌊u i⌋ = ⌊s i⌋ := fun i =>
          Int.floor_eq_iff.mpr ⟨le_of_lt (hu i trivial).1, (hu i trivial).2⟩
        have hweq : wrap u = fun i => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M := funext fun i => by
          simp only [wrap]
          rw [hfl i]
        simp [g_loc, hweq]
      exact hg_cont.continuousAt.congr hev.symm
  obtain ⟨hh₁_c, hh₁_p⟩ := hcont_per f₁₀ hf₁₀
  obtain ⟨hh₂_c, hh₂_p⟩ := hcont_per f₂₀ hf₂₀
  obtain ⟨F₁, F₂, hF₁_sm, hF₂_sm, _, _, hF_imm, hF_eq, hF_close⟩ :=
    gromov78_torus hn hq h₁ h₂ hh₁_c hh₂_c hh₁_p hh₂_p hε
  have hF₁_cd : ContDiff ℝ ∞ F₁ := smoothMap_rn_iff.mp hF₁_sm
  have hF₂_cd : ContDiff ℝ ∞ F₂ := smoothMap_rn_iff.mp hF₂_sm
  let aff : R n → R n := fun x i => (x i + 2 * M) / (4 * M)
  have haff_cd : ContDiff ℝ ∞ aff :=
    contDiff_pi.mpr fun i => ((coordProj i).contDiff.add contDiff_const).div_const (4 * M)
  let f₁ : R n → R q := fun x => F₁ (aff x)
  let f₂ : R n → R q := fun x => F₂ (aff x)
  have hf₁_cd : ContDiff ℝ ∞ f₁ := hF₁_cd.comp haff_cd
  have hf₂_cd : ContDiff ℝ ∞ f₂ := hF₂_cd.comp haff_cd
  have haff_fd : ∀ x : R n, HasFDerivAt aff (scaleCLM n (1 / (4 * M))) x := fun x => by
    have hpi : HasFDerivAt aff (ContinuousLinearMap.pi fun i : Fin n => (1 / (4 * M)) • coordProj i) x := by
      refine hasFDerivAt_pi.mpr fun i => ?_
      have h1 : HasFDerivAt (fun y : R n => y i + 2 * M) (coordProj i) x :=
        (coordProj i).hasFDerivAt.add_const (2 * M)
      have h2 := h1.const_mul (1 / (4 * M))
      have hfn : (fun y : R n => (1 / (4 * M)) * (y i + 2 * M)) = fun y => aff y i :=
        funext fun y => by simp [aff]; ring
      rwa [hfn] at h2
    have hL : (ContinuousLinearMap.pi fun i : Fin n => (1 / (4 * M)) • coordProj i) =
        scaleCLM n (1 / (4 * M)) := by
      ext v i; simp [scaleCLM, coordProj]
    rwa [hL] at hpi
  have hcomp_fd : ∀ {G : R n → R q}, ContDiff ℝ ∞ G → ∀ x v : R n,
      fderiv ℝ (fun y => G (aff y)) x v = (1 / (4 * M)) • fderiv ℝ G (aff x) v := by
    intro G hG x v
    have hcomp := ((hG.differentiable (by simp) (aff x)).hasFDerivAt).comp x (haff_fd x)
    change fderiv ℝ (G ∘ aff) x v = _
    rw [hcomp.fderiv]
    simp [scaleCLM]
  refine ⟨f₁, f₂, smoothMap_rn_iff.mpr hf₁_cd, smoothMap_rn_iff.mpr hf₂_cd, ?_, ?_, ?_⟩
  · -- `Immersion n (pairMap f₁ f₂)`!
    have hpair_cd : ContDiff ℝ ∞ (pairMap f₁ f₂) := by
      refine contDiff_pi.mpr fun r => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simpa [pairMap, Fin.append_left] using (contDiff_pi.mp hf₁_cd i)
      · simpa [pairMap, Fin.append_right] using (contDiff_pi.mp hf₂_cd i)
    have hFpair_cd : ContDiff ℝ ∞ (pairMap F₁ F₂) := smoothMap_rn_iff.mp hF_imm.1
    refine ⟨smoothMap_rn_iff.mpr hpair_cd, fun c x _ => ?_⟩
    rw [chart_rn_eq_refl c]
    change Function.Injective (fderiv ℝ (pairMap f₁ f₂) x)
    have hpair_eq : pairMap f₁ f₂ = pairMap F₁ F₂ ∘ aff := by
      funext y r
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simp [pairMap, f₁]
      · simp [pairMap, f₂]
    rw [hpair_eq]
    have hfd := ((hFpair_cd.differentiable (by simp) (aff x)).hasFDerivAt).comp x (haff_fd x)
    rw [hfd.fderiv]
    have hinjF : Function.Injective (fderiv ℝ (pairMap F₁ F₂) (aff x)) := by
      have h := hF_imm.2 (reflChart n) (aff x) trivial
      simpa [localMap, reflChart] using h
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h1 : (1 / (4 * M)) • fderiv ℝ (pairMap F₁ F₂) (aff x) v = 0 := by
      simpa [scaleCLM] using hv
    have h2 : fderiv ℝ (pairMap F₁ F₂) (aff x) v = 0 :=
      (smul_eq_zero.mp h1).resolve_left (one_div_ne_zero (by linarith))
    exact (injective_iff_map_eq_zero _).mp hinjF v h2
  · -- `EqualMetric f₁ f₂`!
    intro c x _
    rw [chart_rn_eq_refl c]
    change phi f₁ x = phi f₂ x
    have hFeq_x : phi F₁ (aff x) = phi F₂ (aff x) :=
      hF_eq (reflChart n) (x := aff x) trivial
    funext i j
    change (∑ r : Fin q, fderiv ℝ (fun y => F₁ (aff y)) x (basisVector i) r *
        fderiv ℝ (fun y => F₁ (aff y)) x (basisVector j) r) =
      (∑ r : Fin q, fderiv ℝ (fun y => F₂ (aff y)) x (basisVector i) r *
        fderiv ℝ (fun y => F₂ (aff y)) x (basisVector j) r)
    simp only [hcomp_fd hF₁_cd, hcomp_fd hF₂_cd, Pi.smul_apply, smul_eq_mul]
    have hpull : ∀ (G : R n → R q),
        ∑ r : Fin q, ((1 / (4 * M)) * fderiv ℝ G (aff x) (basisVector i) r) *
          ((1 / (4 * M)) * fderiv ℝ G (aff x) (basisVector j) r) =
        (1 / (4 * M)) ^ 2 * phi G (aff x) i j := fun G => by
      change _ = (1 / (4 * M)) ^ 2 * ∑ r : Fin q, fderiv ℝ G (aff x) (basisVector i) r *
        fderiv ℝ G (aff x) (basisVector j) r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpull F₁, hpull F₂, hFeq_x]
  · -- `C^0`-closeness on `K`!
    intro x hx
    have hxM : ‖x‖ ≤ M := hKM x hx
    have hfl : ∀ i : Fin n, ⌊aff x i⌋ = 0 := fun i => by
      have hxi : |x i| ≤ M := (by simpa using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hxM
      have h0 : 0 ≤ aff x i := div_nonneg (by linarith [(abs_le.mp hxi).1]) (by linarith)
      have h1 : aff x i < 1 := (div_lt_one (by linarith)).mpr (by linarith [(abs_le.mp hxi).2])
      exact Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    have hwx : wrap (aff x) = x := funext fun i => by
      simp only [wrap, hfl i, Int.cast_zero, sub_zero, aff]
      field_simp [ne_of_gt hM_pos]; ring
    have hχ1 : χ x = 1 :=
      χ.one_of_mem_closedBall (by simpa [χ, mem_closedBall_zero_iff] using hxM)
    have hh₁x : h₁ (aff x) = f₁₀ x := by simp [h₁, hwx, hχ1]
    have hh₂x : h₂ (aff x) = f₂₀ x := by simp [h₂, hwx, hχ1]
    have hcl := hF_close (aff x)
    rwa [hh₁x, hh₂x] at hcl

/-- Main Theorem 3D-3 (`Gromov78ViaMicroextension`): for `q > s_{n+1}` (where `(n + 1)`-dimensional
`Ω_inv`-regular isotropic germs exist), `C^0`-density of equal-metric smooth joint immersions holds
on `[0, 1]^n ⊂ ℝ^n`. -/
theorem gromov78_via_microextension : Gromov78ViaMicroextension := by
  intro n q hn hq f₁₀ f₂₀ ε hf₁₀ hf₂₀ hε
  have hsn : slots n < q := by
    have hlt : slots n < slots (n + 1) := by
      simp only [slots]
      have h1 : n * (n + 1) + 2 ≤ (n + 1) * (n + 1 + 1) := by nlinarith
      omega
    exact lt_trans hlt hq
  have hcube : IsCompact {x : R n | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
    simpa [Set.pi, Set.mem_univ] using unitCube_isCompact n
  exact (gromov78_above_sn n q hn hsn).1 f₁₀ f₂₀ _ ε hf₁₀ hf₂₀ hcube hε

end Gromov78AboveSnProof

end Gromov.EqualMetrics
end
