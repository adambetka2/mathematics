module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Charged-shell bounds for the vacuum estimate

Formalizes all paper deductions in `docs/ym/analysis/charged-shells.md`,
complementing `ym/analysis/tail.lean`:

* Optimizing `a E + Q / a` over `a > 0` to `2 √(E Q)` (`shell_optimize_a`).
* Quartic Hölder / Cauchy–Schwarz bound `Q_{i J} = ∑_{j ∈ J} ∫ v_i² v_j² ≤ b_i ∑_{j ∈ J} b_j`
  where `b_i = √(∫ v_i⁴)` (`quartic_holder_bound`).
* Shell-cover bound `∑_i 2 √(E_i Q_{i J_i}) ≤ 2 √e ∑_i √(b_i ∑_{j ∈ J_i} b_j) ≤ 2 √(e d) ∑_i b_i`
  when each `j` is covered at most `d` times and `E_i ≤ e` (`shell_cover_bound`).
* Dyadic shell summability for `d_R = O(R³)` and `e_R = O(R^{-3 - η})` (`η > 0`)
  (`dyadic_shell_summable`).
* Physical hurdle sufficiency `κ [(K - A) / M - 2 B ∑_R √(e_R d_R)] ≥ r`
  (`physical_hurdle_lower`).
* Basis Gram nullspace annihilation and fitted residual `C_i - dᵀ c = ‖D(g_i - ∑ c_l u_l)‖²`
  (`gram_nullspace_annihilation`, `gram_fitted_residual`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Real Set Finset

namespace YMMassGap.ChargedShells

/-- Optimizing `a E + Q / a` over `a > 0` yields `2 √(E Q)` (including zero limits)
(`docs/ym/analysis/charged-shells.md` § "Different approximations at different distances"). -/
theorem shell_optimize_a {E Q X : ℝ} (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hbound : ∀ a : ℝ, 0 < a → X ≤ a * E + Q / a) :
    X ≤ 2 * Real.sqrt (E * Q) := by
  by_cases hE0 : E = 0
  · subst hE0
    rw [zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hgt
    push Not at hgt
    have ha : 0 < (Q + 1) / X := div_pos (by linarith) hgt
    have h := hbound ((Q + 1) / X) ha
    rw [mul_zero, zero_add] at h
    have h1 : Q / ((Q + 1) / X) = Q * X / (Q + 1) := by field_simp [hgt.ne', (by linarith : Q + 1 ≠ 0)]
    rw [h1, le_div_iff₀ (by linarith : 0 < Q + 1)] at h
    nlinarith
  by_cases hQ0 : Q = 0
  · subst hQ0
    rw [mul_zero, Real.sqrt_zero, mul_zero]
    by_contra hgt
    push Not at hgt
    have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hE0)
    have ha : 0 < X / (2 * E) := div_pos hgt (by positivity)
    have h := hbound (X / (2 * E)) ha
    rw [zero_div, add_zero] at h
    have h1 : X / (2 * E) * E = X / 2 := by field_simp [hEpos.ne']
    linarith
  have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hE0)
  have hQpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hQ0)
  have ha : 0 < Real.sqrt (Q / E) := Real.sqrt_pos.mpr (div_pos hQpos hEpos)
  have h := hbound (Real.sqrt (Q / E)) ha
  refine h.trans_eq ?_
  rw [Real.sqrt_div hQ, Real.sqrt_mul hE]
  set sE := Real.sqrt E
  set sQ := Real.sqrt Q
  have hsE : sE ≠ 0 := (Real.sqrt_pos.mpr hEpos).ne'
  have hsQ : sQ ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  have h1 : sE ^ 2 = E := Real.sq_sqrt hE
  have h2 : sQ ^ 2 = Q := Real.sq_sqrt hQ
  rw [← h1, ← h2]
  field_simp [hsE, hsQ]
  ring

/-- Quartic Cauchy–Schwarz bound `∫ v_i² v_j² dμ ≤ √(∫ v_i⁴ dμ) √(∫ v_j⁴ dμ)` and shell sum
`Q_{i J} ≤ b_i ∑_{j ∈ J} b_j` where `b_i = √(∫ v_i⁴ dμ)`
(`docs/ym/analysis/charged-shells.md`). -/
theorem quartic_holder_bound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : Finset ι) {v : ι → Ω → ℝ} (i : ι)
    (hv4_int : ∀ k, Integrable (fun ω => (v k ω) ^ 4) μ)
    (hv22_int : ∀ j ∈ J, Integrable (fun ω => (v i ω) ^ 2 * (v j ω) ^ 2) μ) :
    ∑ j ∈ J, ∫ ω, (v i ω) ^ 2 * (v j ω) ^ 2 ∂μ ≤
      Real.sqrt (∫ ω, (v i ω) ^ 4 ∂μ) * ∑ j ∈ J, Real.sqrt (∫ ω, (v j ω) ^ 4 ∂μ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  set A := ∫ ω, (v i ω) ^ 4 ∂μ
  set C := ∫ ω, (v j ω) ^ 4 ∂μ
  set B := ∫ ω, (v i ω) ^ 2 * (v j ω) ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun ω => by positivity
  have hC_nn : 0 ≤ C := integral_nonneg fun ω => by positivity
  have hB_nn : 0 ≤ B := integral_nonneg fun ω => by positivity
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t => by
    have h0 : 0 ≤ ∫ ω, (t * (v i ω) ^ 2 + (v j ω) ^ 2) ^ 2 ∂μ :=
      integral_nonneg fun ω => sq_nonneg _
    have hexp : (fun ω => (t * (v i ω) ^ 2 + (v j ω) ^ 2) ^ 2) =
        fun ω => (t ^ 2 * (v i ω) ^ 4 + (2 * t) * ((v i ω) ^ 2 * (v j ω) ^ 2)) + (v j ω) ^ 4 := by
      ext ω; ring
    have h12 : Integrable (fun ω => t ^ 2 * (v i ω) ^ 4 + (2 * t) * ((v i ω) ^ 2 * (v j ω) ^ 2)) μ :=
      ((hv4_int i).const_mul (t ^ 2)).add ((hv22_int j hj).const_mul (2 * t))
    rw [hexp, integral_add h12 (hv4_int j),
      integral_add ((hv4_int i).const_mul (t ^ 2)) ((hv22_int j hj).const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    linarith
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hne)
        have hq := hquad (-(C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_add] at hq
        have hc : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hBpos.ne']
        linarith
      rw [hB0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hq := hquad (-B / A)
      have hc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [hc] at hq
      have : B ^ 2 / A ≤ C := by linarith
      rwa [div_le_iff₀ hApos, mul_comm] at this
  calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_nn).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA_nn C

/-- Shell-cover bound (`docs/ym/analysis/charged-shells.md`):
for a finite index set `s`, shells `J : ι → Finset ι` with `J i ⊆ s`, nonnegative weights `b`,
energies `0 ≤ E i ≤ e`, quartic sums `0 ≤ Q i ≤ b i * ∑ j ∈ J i, b j`, and overlap bound
`(s.filter (fun i => j ∈ J i)).card ≤ d` for every `j ∈ s`:
`∑ i ∈ s, 2 √(E i * Q i) ≤ 2 √e ∑ i ∈ s, √(b i * ∑ j ∈ J i, b j) ≤ 2 √(e * d) ∑ i ∈ s, b i`. -/
theorem shell_cover_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (J : ι → Finset ι) {E Q b : ι → ℝ} {e : ℝ} {d : ℕ}
    (he : 0 ≤ e)
    (hJ_sub : ∀ i ∈ s, J i ⊆ s)
    (_hE_nn : ∀ i ∈ s, 0 ≤ E i)
    (hE_le : ∀ i ∈ s, E i ≤ e)
    (hQ_nn : ∀ i ∈ s, 0 ≤ Q i)
    (hb_nn : ∀ i ∈ s, 0 ≤ b i)
    (hQ_le : ∀ i ∈ s, Q i ≤ b i * ∑ j ∈ J i, b j)
    (hcov : ∀ j ∈ s, (s.filter (fun i => j ∈ J i)).card ≤ d) :
    (∑ i ∈ s, 2 * Real.sqrt (E i * Q i) ≤
        2 * Real.sqrt e * ∑ i ∈ s, Real.sqrt (b i * ∑ j ∈ J i, b j)) ∧
    (2 * Real.sqrt e * ∑ i ∈ s, Real.sqrt (b i * ∑ j ∈ J i, b j) ≤
        2 * Real.sqrt (e * (d : ℝ)) * ∑ i ∈ s, b i) := by
  have hpart1 : ∑ i ∈ s, 2 * Real.sqrt (E i * Q i) ≤
      2 * Real.sqrt e * ∑ i ∈ s, Real.sqrt (b i * ∑ j ∈ J i, b j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hmul : E i * Q i ≤ e * (b i * ∑ j ∈ J i, b j) :=
      mul_le_mul (hE_le i hi) (hQ_le i hi) (hQ_nn i hi) he
    have hrt := Real.sqrt_le_sqrt hmul
    rw [Real.sqrt_mul he] at hrt
    linarith
  refine ⟨hpart1, ?_⟩
  -- Swap sums to get `∑ i ∈ s, ∑ j ∈ J i, b j ≤ d * ∑ j ∈ s, b j`
  have hswap : ∑ i ∈ s, ∑ j ∈ J i, b j ≤ (d : ℝ) * ∑ j ∈ s, b j := by
    have h1 : ∑ i ∈ s, ∑ j ∈ J i, b j = ∑ i ∈ s, ∑ j ∈ s, if j ∈ J i then b j else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun hj => ⟨hJ_sub i hi hj, hj⟩, fun h => h.2⟩
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcov j hj)) (hb_nn j hj)
  -- Cauchy–Schwarz on `∑ i ∈ s, √(b i) * √(∑ j ∈ J i, b j)`
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (b i)) (fun i => Real.sqrt (∑ j ∈ J i, b j))
  have hL : ∑ i ∈ s, Real.sqrt (b i) * Real.sqrt (∑ j ∈ J i, b j) =
      ∑ i ∈ s, Real.sqrt (b i * ∑ j ∈ J i, b j) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (Real.sqrt_mul (hb_nn i hi) _).symm
  have hR1 : ∑ i ∈ s, Real.sqrt (b i) ^ 2 = ∑ i ∈ s, b i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb_nn i hi)
  have hR2 : ∑ i ∈ s, Real.sqrt (∑ j ∈ J i, b j) ^ 2 = ∑ i ∈ s, ∑ j ∈ J i, b j :=
    Finset.sum_congr rfl fun i hi =>
      Real.sq_sqrt (Finset.sum_nonneg fun j hj => hb_nn j (hJ_sub i hi hj))
  rw [hL, hR1, hR2] at hcs
  have hS_nn : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg hb_nn
  have hLHS_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (b i * ∑ j ∈ J i, b j) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsq_le : (∑ i ∈ s, Real.sqrt (b i * ∑ j ∈ J i, b j)) ^ 2 ≤
      ((d : ℝ) * (∑ i ∈ s, b i) ^ 2) := by
    calc (∑ i ∈ s, Real.sqrt (b i * ∑ j ∈ J i, b j)) ^ 2
        ≤ (∑ i ∈ s, b i) * ∑ i ∈ s, ∑ j ∈ J i, b j := hcs
      _ ≤ (∑ i ∈ s, b i) * ((d : ℝ) * ∑ j ∈ s, b j) :=
          mul_le_mul_of_nonneg_left hswap hS_nn
      _ = (d : ℝ) * (∑ i ∈ s, b i) ^ 2 := by ring
  have hrt_le : ∑ i ∈ s, Real.sqrt (b i * ∑ j ∈ J i, b j) ≤ Real.sqrt (d : ℝ) * ∑ i ∈ s, b i := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq hLHS_nn, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hS_nn] at h1
    exact h1
  rw [Real.sqrt_mul he]
  calc 2 * Real.sqrt e * ∑ i ∈ s, Real.sqrt (b i * ∑ j ∈ J i, b j)
      ≤ 2 * Real.sqrt e * (Real.sqrt (d : ℝ) * ∑ i ∈ s, b i) :=
        mul_le_mul_of_nonneg_left hrt_le (by positivity)
    _ = 2 * (Real.sqrt e * Real.sqrt (d : ℝ)) * ∑ i ∈ s, b i := by ring

/-- Dyadic shell summability (`docs/ym/analysis/charged-shells.md`):
if shell radii are `R_k = 2^k` with `0 ≤ d_k ≤ C_d R_k³` and `0 ≤ e_k ≤ C_e R_k^{-(3 + η)}`
(`η > 0`), then `k ↦ √(e_k d_k)` is summable with sum at most `√(C_e C_d) / (1 - 2^{-η/2})`. -/
theorem dyadic_shell_summable {e d : ℕ → ℝ} {C_e C_d η : ℝ}
    (hCe : 0 ≤ C_e) (hCd : 0 ≤ C_d) (hη : 0 < η)
    (_he_nn : ∀ k, 0 ≤ e k) (hd_nn : ∀ k, 0 ≤ d k)
    (hd_le : ∀ k, d k ≤ C_d * ((2 : ℝ) ^ k) ^ 3)
    (he_le : ∀ k, e k ≤ C_e * ((2 : ℝ) ^ k) ^ (-(3 + η))) :
    Summable (fun k => Real.sqrt (e k * d k)) ∧
    ∑' k, Real.sqrt (e k * d k) ≤ Real.sqrt (C_e * C_d) / (1 - (2 : ℝ) ^ (-(η / 2))) := by
  set r := (2 : ℝ) ^ (-(η / 2))
  have hr_nn : 0 ≤ r := rpow_nonneg (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun k : ℕ => Real.sqrt (C_e * C_d) * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hpt : ∀ k : ℕ, Real.sqrt (e k * d k) ≤ Real.sqrt (C_e * C_d) * r ^ k := fun k => by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hprod : e k * d k ≤ (C_e * C_d) * (r ^ k) ^ 2 := by
      have h1 : e k * d k ≤ (C_e * ((2 : ℝ) ^ k) ^ (-(3 + η))) * (C_d * ((2 : ℝ) ^ k) ^ 3) :=
        mul_le_mul (he_le k) (hd_le k) (hd_nn k) (by positivity)
      refine h1.trans_eq ?_
      have hpow : ((2 : ℝ) ^ k) ^ (-(3 + η)) * ((2 : ℝ) ^ k) ^ 3 = (r ^ k) ^ 2 := by
        rw [show ((2 : ℝ) ^ k) ^ (3 : ℕ) = ((2 : ℝ) ^ k) ^ (3 : ℝ) by norm_cast,
          ← Real.rpow_add h2k_pos, show -(3 + η) + 3 = -η by ring]
        dsimp only [r]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(η / 2))) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      calc C_e * ((2 : ℝ) ^ k) ^ (-(3 + η)) * (C_d * ((2 : ℝ) ^ k) ^ 3)
          = (C_e * C_d) * (((2 : ℝ) ^ k) ^ (-(3 + η)) * ((2 : ℝ) ^ k) ^ 3) := by ring
        _ = (C_e * C_d) * (r ^ k) ^ 2 := by rw [hpow]
    calc Real.sqrt (e k * d k)
        ≤ Real.sqrt ((C_e * C_d) * (r ^ k) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (C_e * C_d) * Real.sqrt ((r ^ k) ^ 2) := Real.sqrt_mul (mul_nonneg hCe hCd) _
      _ = Real.sqrt (C_e * C_d) * r ^ k := by rw [Real.sqrt_sq (pow_nonneg hr_nn k)]
  have hsum : Summable (fun k => Real.sqrt (e k * d k)) :=
    Summable.of_nonneg_of_le (fun k => Real.sqrt_nonneg _) hpt hgeom
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hpt hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, ← div_eq_mul_inv] at hle
  exact hle

/-- Physical hurdle sufficiency (`docs/ym/analysis/charged-shells.md`):
given `M > 0`, `B = S_b / M`, `κ ≥ 0`, and shell-bound inequality
`totalMixed ≤ A + 2 S_b · sumShell`, the hurdle
`κ * ((K - A) / M - 2 * B * sumShell) ≥ r` implies `κ * ((K - totalMixed) / M) ≥ r`. -/
theorem physical_hurdle_lower {K A M S_b sumShell totalMixed κ r : ℝ}
    (hM : 0 < M) (hκ : 0 ≤ κ)
    (hmixed : totalMixed ≤ A + 2 * S_b * sumShell)
    (hhurdle : r ≤ κ * ((K - A) / M - 2 * (S_b / M) * sumShell)) :
    r ≤ κ * ((K - totalMixed) / M) := by
  refine hhurdle.trans (mul_le_mul_of_nonneg_left ?_ hκ)
  have hrew : (K - A) / M - 2 * (S_b / M) * sumShell = (K - (A + 2 * S_b * sumShell)) / M := by
    field_simp [hM.ne']; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) hM.le

/-- Gram nullspace annihilation and fitted residual (`docs/ym/analysis/charged-shells.md` item 2):
in a real inner product space `H` (representing `L²` gradients `D u`), for basis vectors `u : ι → H`,
score `g : H`, Gram matrix `G l m = ⟨u l, u m⟩`, and forcing vector `d l = ⟨g, u l⟩`:
1. If `G c = 0` (i.e. `∑ l, c l • u l = 0`), then `∑ l, c l * d l = 0`;
2. If `G c = d`, then `‖g - ∑ l, c l • u l‖² = ‖g‖² - ∑ l, c l * d l`. -/
theorem gram_fitted_residual {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset ι) (u : ι → H) (g : H) :
    (∀ c : ι → ℝ, (∀ l ∈ s, ∑ m ∈ s, inner ℝ (u l) (u m) * c m = 0) →
      ∑ l ∈ s, c l * inner ℝ g (u l) = 0) ∧
    (∀ c : ι → ℝ, (∀ l ∈ s, ∑ m ∈ s, inner ℝ (u l) (u m) * c m = inner ℝ g (u l)) →
      ‖g - ∑ l ∈ s, c l • u l‖ ^ 2 = ‖g‖ ^ 2 - ∑ l ∈ s, c l * inner ℝ g (u l)) := by
  have hquad : ∀ c : ι → ℝ,
      ‖∑ l ∈ s, c l • u l‖ ^ 2 = ∑ l ∈ s, c l * (∑ m ∈ s, inner ℝ (u l) (u m) * c m) := fun c => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  constructor
  · intro c hGc
    have hnorm0 : ‖∑ l ∈ s, c l • u l‖ ^ 2 = 0 := by
      rw [hquad c]
      exact Finset.sum_eq_zero fun l hl => by rw [hGc l hl, mul_zero]
    have hvec0 : ∑ l ∈ s, c l • u l = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hpair : inner ℝ g (∑ l ∈ s, c l • u l) = 0 := by rw [hvec0, inner_zero_right]
    rw [inner_sum] at hpair
    refine Eq.trans ?_ hpair
    refine Finset.sum_congr rfl fun l _ => (real_inner_smul_right g (u l) (c l)).symm
  · intro c hGc
    have hcross : inner ℝ g (∑ l ∈ s, c l • u l) = ∑ l ∈ s, c l * inner ℝ g (u l) := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun l _ => real_inner_smul_right g (u l) (c l)
    have hself : ‖∑ l ∈ s, c l • u l‖ ^ 2 = ∑ l ∈ s, c l * inner ℝ g (u l) := by
      rw [hquad c]
      exact Finset.sum_congr rfl fun l hl => by rw [hGc l hl]
    rw [norm_sub_sq_real, hcross, hself]
    ring

end YMMassGap.ChargedShells
