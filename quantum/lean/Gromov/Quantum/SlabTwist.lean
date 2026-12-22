import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Gromov.Quantum.SlabAngleInteriorStarTransportTwistZero

open BigOperators

theorem slab_angle_and_slab_interior_bounds :
    (((1 - 4 + 6 - 4 + 1 : ℝ) / 6 = 0) ∧ ((1 + 4 + 6 + 4 + 1 : ℝ) / 6 = 8 / 3)) ∧
    (∀ (b l : ℕ) {u : ℝ}, 1 ≤ l → 5 * l < b → 0 ≤ u → u ≤ 1 →
      u ^ (((b : ℝ) - 5 * (l : ℝ) + 1) / 2) * (1 - u ^ l) ^ 4 ≤
        (8 * (l : ℝ) / ((b : ℝ) + 3 * (l : ℝ) + 1)) ^ 4) ∧
    ((∀ {x : ℝ}, 0 ≤ x → x ^ 4 * Real.exp (-x / 2) ≤ (8 / Real.exp 1) ^ 4) ∧
     (4 * (8 / Real.exp 1) ^ 4 < 18 ^ 2)) ∧
    (∀ β : ℝ, (1 - Real.tanh ((3 * β + 2 + Real.log 4) / 4))⁻¹ =
      1 / 2 + Real.exp 1 * Real.exp (3 * β / 2)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro b l u hl hbl hu0 hu1
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hnum_pos : (0 : ℝ) < (b : ℝ) - 5 * (l : ℝ) + 1 := by
      have : (5 * l : ℝ) < (b : ℝ) := by exact_mod_cast hbl
      linarith
    set A : ℝ := ((b : ℝ) - 5 * (l : ℝ) + 1) / (8 * (l : ℝ))
    have hA_pos : 0 < A := div_pos hnum_pos (by positivity)
    set x : ℝ := u ^ l
    have hx0 : 0 ≤ x := pow_nonneg hu0 l
    have hx1 : x ≤ 1 := pow_le_one₀ hu0 hu1

    have hpeak : x ^ A * (1 - x) ≤ 1 / (A + 1) := by
      rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
      · rw [← hx_eq, Real.zero_rpow hA_pos.ne', zero_mul]; positivity
      · rcases eq_or_lt_of_le hx1 with hx_eq1 | hx_lt1
        · rw [hx_eq1, sub_self, mul_zero]; positivity
        ·
          have h1 := Real.log_le_sub_one_of_pos (show 0 < (A + 1) / A * x by positivity)
          have h2 := Real.log_le_sub_one_of_pos (show 0 < (A + 1) * (1 - x) by nlinarith)
          rw [Real.log_mul (by positivity) hx_pos.ne', Real.log_div (by positivity) hA_pos.ne'] at h1
          rw [Real.log_mul (by positivity) (sub_pos.mpr hx_lt1).ne'] at h2
          have hcomb : A * Real.log x + Real.log (1 - x) ≤ -Real.log (A + 1) := by
            have hA1 := mul_le_mul_of_nonneg_left h1 hA_pos.le
            have hlogA : A * Real.log (A / (A + 1)) ≤ 0 := by
              have : Real.log (A / (A + 1)) ≤ 0 :=
                Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
              exact mul_nonpos_of_nonneg_of_nonpos hA_pos.le this
            rw [Real.log_div hA_pos.ne' (by positivity)] at hlogA
            have hcancel : A * ((A + 1) / A * x - 1) + ((A + 1) * (1 - x) - 1) = 0 := by
              field_simp [hA_pos.ne']; ring
            linarith
          have hexp := Real.exp_le_exp.mpr hcomb
          rw [Real.exp_add, Real.exp_neg, Real.exp_log (sub_pos.mpr hx_lt1),
            Real.exp_log (by linarith), mul_comm A (Real.log x),
            ← Real.rpow_def_of_pos hx_pos, ← one_div] at hexp
          exact hexp
    have hpow4 := pow_le_pow_left₀ (by positivity) hpeak 4
    have hrew1 : (x ^ A * (1 - x)) ^ 4 = u ^ (((b : ℝ) - 5 * (l : ℝ) + 1) / 2) * (1 - u ^ l) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ A) 4, ← Real.rpow_mul hx0]
      congr 1
      dsimp [x]
      rw [← Real.rpow_natCast u l, ← Real.rpow_mul hu0]
      congr 1; dsimp [A]; field_simp [hl_pos.ne']; ring
    have hrew2 : 1 / (A + 1) = 8 * (l : ℝ) / ((b : ℝ) + 3 * (l : ℝ) + 1) := by
      dsimp [A]
      have hden : (b : ℝ) + 3 * (l : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hl_pos.ne', hden]; ring
    rw [hrew1, hrew2] at hpow4
    exact hpow4
  · intro x hx
    have h1 : x / 8 ≤ Real.exp (x / 8 - 1) := by linarith [Real.add_one_le_exp (x / 8 - 1)]
    have h2 : x * Real.exp (-x / 8) ≤ 8 / Real.exp 1 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x / 8)).le
      rw [← Real.exp_add, show x / 8 - 1 + -x / 8 = -1 by ring, Real.exp_neg] at hmul
      have hrew : 8 / Real.exp 1 = 8 * (Real.exp 1)⁻¹ := div_eq_mul_inv _ _
      linarith
    have h4 := pow_le_pow_left₀ (by positivity) h2 4
    rw [mul_pow, ← Real.exp_natCast_mul] at h4
    convert h4 using 2; norm_num; ring
  · have he_lb : (2.71 : ℝ) < Real.exp 1 := by
      have hb := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : 0 < 6)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hb
      have h1 := (abs_sub_le_iff.mp hb).2
      norm_num at h1; linarith
    have hdiv : 8 / Real.exp 1 < 8 / 2.71 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) he_lb
    have hpow := pow_lt_pow_left₀ hdiv (by positivity) (by norm_num : 4 ≠ 0)
    linarith [show 4 * (8 / 2.71 : ℝ) ^ 4 < 18 ^ 2 by norm_num]
  · intro β
    set y := (3 * β + 2 + Real.log 4) / 4
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hprod : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1m : 1 - (Real.exp y - Real.exp (-y)) / 2 / ((Real.exp y + Real.exp (-y)) / 2) =
        2 * Real.exp (-y) / (Real.exp y + Real.exp (-y)) := by
      have hden : Real.exp y + Real.exp (-y) ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [h1m, inv_div]
    have hsimp : (Real.exp y + Real.exp (-y)) / (2 * Real.exp (-y)) =
        1 / 2 + Real.exp (2 * y) / 2 := by
      have h3 : Real.exp (-y) * Real.exp (2 * y) = Real.exp y := by
        rw [← Real.exp_add]; congr 1; ring
      rw [div_eq_iff (by positivity)]
      linarith [h3]
    rw [hsimp]
    have hexp2y : Real.exp (2 * y) = 2 * Real.exp 1 * Real.exp (3 * β / 2) := by
      have hy2 : 2 * y = Real.log 2 + 1 + 3 * β / 2 := by
        dsimp [y]
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      rw [hy2, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
    rw [hexp2y]; ring

theorem star_response_and_zero_response_bounds :
    (∀ {s t : ℝ} (p : ℕ), 0 ≤ s → 0 < t → 1 ≤ p →
      let ρ := 1 / (8 * (1 + t))
      let K := (1 + t) * (1 + 4 * s + 3 * t)
      2 * ((p : ℝ) / ρ) ^ 2 + 2 * (4 * s + 2 * t) * ((p : ℝ) / ρ) ≤ 144 * (p : ℝ) ^ 2 * K) ∧
    ((∀ {R lam : ℝ} (p : ℕ), 0 < R → R < lam → 1 ≤ p → lam ≤ R * (lam / R) ^ (2 * p)) ∧
     (∀ {K : ℝ} (p : ℕ), 0 < K → 1 ≤ p →
        let R := 576 * (p : ℝ) ^ 2 * K
        (144 * (p : ℝ) ^ 2 * K / R) ^ (2 * p) = (16 : ℝ)⁻¹ ^ p)) ∧
    (∀ {r : ℝ} (m : ℕ), 0 < r → r ≤ 1 → 1 ≤ m →
      1 - r ^ (2 / (m : ℝ)) ≤ 2 * Real.log (1 / r) / (m : ℝ)) ∧
    (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      (1 / 2) * (1 - p ^ 2) ≤ (1 - p ^ 2) / (1 + p ^ 2) ∧
      (1 - p ^ 2) / (1 + p ^ 2) ≤ 1 - p ^ 2) ∧
    (∀ {h t E_z2 : ℝ}, 0 ≤ h → 0 < t → h ≤ 6 * t → 4 * E_z2 - 1 ≤ h * (1 - E_z2) →
      (4 * E_z2 - 1) / 3 ≤ h / (h + 4) ∧ h / (h + 4) ≤ 6 * t / (6 * t + 4)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro s t p hs ht hp ρ K
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hdiv : (p : ℝ) / ρ = 8 * (p : ℝ) * (1 + t) := by
      dsimp [ρ]; field_simp [(by positivity : 1 + t ≠ 0)]
    rw [hdiv]; dsimp [K]
    have h1 : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have h2 : 2 * (8 * (p : ℝ) * (1 + t)) ^ 2 + 2 * (4 * s + 2 * t) * (8 * (p : ℝ) * (1 + t)) ≤
        16 * (p : ℝ) ^ 2 * (1 + t) * (8 * (1 + t) + (4 * s + 2 * t)) := by
      have hfac : 2 * (8 * (p : ℝ) * (1 + t)) ^ 2 + 2 * (4 * s + 2 * t) * (8 * (p : ℝ) * (1 + t)) =
          16 * (p : ℝ) ^ 2 * (1 + t) * (8 * (1 + t)) + 16 * (p : ℝ) * (1 + t) * (4 * s + 2 * t) := by
        ring
      rw [hfac]
      have hnn : 0 ≤ 16 * (1 + t) * (4 * s + 2 * t) := by positivity
      nlinarith
    have h3 : 8 * (1 + t) + (4 * s + 2 * t) ≤ 9 * (1 + 4 * s + 3 * t) := by linarith
    have h4 : 0 ≤ 16 * (p : ℝ) ^ 2 * (1 + t) := by positivity
    nlinarith
  · intro R lam p hR hlt hp
    have hgt1 : 1 ≤ lam / R := (one_le_div hR).mpr hlt.le
    have hpow : lam / R ≤ (lam / R) ^ (2 * p) := by
      have h2p : 1 ≤ 2 * p := by omega
      calc lam / R = (lam / R) ^ 1 := (pow_one _).symm
        _ ≤ (lam / R) ^ (2 * p) := pow_le_pow_right₀ hgt1 h2p
    have hmul := mul_le_mul_of_nonneg_left hpow hR.le
    rwa [mul_div_cancel₀ _ hR.ne'] at hmul
  · intro K p hK hp R
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hfrac : 144 * (p : ℝ) ^ 2 * K / R = 1 / 4 := by
      dsimp [R]; field_simp [hp_pos.ne', hK.ne']; ring
    rw [hfrac, pow_mul]
    congr 1; norm_num
  · intro r m hr0 hr1 hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [Real.rpow_def_of_pos hr0]
    have h1 := Real.add_one_le_exp (Real.log r * (2 / (m : ℝ)))
    have hlog : -Real.log r = Real.log (1 / r) := by rw [one_div, Real.log_inv]
    have hrew : -(Real.log r * (2 / (m : ℝ))) = 2 * Real.log (1 / r) / (m : ℝ) := by
      rw [← hlog]; ring
    linarith
  · intro p hp0 hp1
    have h1mp2 : 0 ≤ 1 - p ^ 2 := by nlinarith
    have h1pp2 : 1 ≤ 1 + p ^ 2 := by nlinarith
    have h2 : 1 + p ^ 2 ≤ 2 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · exact div_le_self h1mp2 h1pp2
  · intro h t E_z2 hh ht h6t hle
    have h4 : 0 < h + 4 := by linarith
    have h64 : 0 < 6 * t + 4 := by linarith
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) h4]
      nlinarith
    · rw [div_le_div_iff₀ h4 h64]
      nlinarith

theorem transport_and_twist_limit_identities :
    (∀ {q m : ℝ}, 0 ≤ q → q ≤ 1 → 0 ≤ m → m ≤ 1 →
      1 - q ≤ 3 * (1 - (m * q + (1 - m) * (1 - q) / 3))) ∧
    ((∀ {J H L : ℝ}, 0 ≤ J → 0 ≤ H → 0 < L → 2 * L < 2 * J + H →
        (0 ≤ (√((2 * J + H) ^ 2 - 4 * L ^ 2) - H) / 2 ↔ L ^ 2 ≤ J * (J + H))) ∧
     (∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
        let L := ρ / (1 - ρ ^ 2)
        let J := ρ ^ 2 / (1 - ρ ^ 2)
        let A := 1 + 2 * J
        A ^ 2 - 4 * L ^ 2 = 1 ∧ J - L ^ 2 / A = ρ ^ 4 / (1 - ρ ^ 4))) ∧
    (∀ {t x y : ℝ}, 0 < t → x ≤ 2 * t * (y - x) → x ≤ (2 * t / (1 + 2 * t)) * y) ∧
    (∀ (M : ℕ) {m_u D C : ℝ}, 1 ≤ M → 0 < m_u → 0 ≤ D → 0 ≤ C →
      D / (M : ℝ) +
        (2 / (M : ℝ) ^ 2) * ∑ l ∈ Finset.Ico 1 M, ((M : ℝ) - (l : ℝ)) * (C * Real.exp (-(m_u * (l : ℝ)))) ≤
      (D + 2 * C / (Real.exp m_u - 1)) / (M : ℝ)) ∧
    ((∀ V : ℕ, (2 : ℝ) ^ (-(4 * (V : ℤ))) * (2 : ℝ) ^ (3 * (V : ℤ)) *
        (2 : ℝ) ^ ((V : ℤ) - 1 + 4) = 8) ∧
     ((8 : ℝ) / (8 + 1) = 8 / 9 ∧ ((8 : ℝ) / 8) / (1 + (8 : ℝ) / 8) = 1 / 2)) := by
  refine ⟨fun hq0 hq1 hm0 hm1 => by nlinarith, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ⟨by norm_num, by norm_num⟩⟩⟩
  · intro J H L hJ hH hL h2L
    have hdisc : 0 ≤ (2 * J + H) ^ 2 - 4 * L ^ 2 := by nlinarith
    have hdiff : (2 * J + H) ^ 2 - 4 * L ^ 2 - H ^ 2 = 4 * (J * (J + H) - L ^ 2) := by ring
    constructor
    · intro h0
      have hH_le : H ≤ √((2 * J + H) ^ 2 - 4 * L ^ 2) := by linarith
      have hsq := pow_le_pow_left₀ hH hH_le 2
      rw [Real.sq_sqrt hdisc] at hsq
      linarith
    · intro hL2
      have hsq : H ^ 2 ≤ (2 * J + H) ^ 2 - 4 * L ^ 2 := by linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hH] at hrt
      linarith
  · intro ρ hρ0 hρ1 L J A
    have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith
    have h1p2 : 0 < 1 + ρ ^ 2 := by positivity
    have h1m4 : 0 < 1 - ρ ^ 4 := by nlinarith [sq_nonneg ρ]
    have hA_eq : A = (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
      dsimp [A, J]; field_simp [h1m2.ne']; ring
    have hA_pos : 0 < A := by rw [hA_eq]; positivity
    refine ⟨?_, ?_⟩
    · rw [hA_eq]; dsimp [L]; field_simp [h1m2.ne']; ring
    · rw [hA_eq]; dsimp [L, J]; field_simp [h1m2.ne', h1p2.ne', h1m4.ne']; ring
  · intro t x y ht hle
    have hpos : 0 < 1 + 2 * t := by linarith
    have h1 : (1 + 2 * t) * x ≤ 2 * t * y := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
  · intro M m_u D C hM hmu hD hC
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    set q := Real.exp (-m_u)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsum_le : ∑ l ∈ Finset.Ico 1 M, ((M : ℝ) - (l : ℝ)) * (C * Real.exp (-(m_u * (l : ℝ)))) ≤
        (M : ℝ) * C * (q / (1 - q)) := by
      have hstep1 : ∑ l ∈ Finset.Ico 1 M, ((M : ℝ) - (l : ℝ)) * (C * Real.exp (-(m_u * (l : ℝ)))) ≤
          ∑ l ∈ Finset.Ico 1 M, (M : ℝ) * C * q ^ l := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
        have hexp : Real.exp (-(m_u * (l : ℝ))) = q ^ l := by
          dsimp [q]; rw [← Real.exp_natCast_mul]; congr 1; ring
        rw [hexp]
        have hMl : (M : ℝ) - (l : ℝ) ≤ (M : ℝ) := by linarith
        have hCq : 0 ≤ C * q ^ l := by positivity
        nlinarith
      have hgeo : ∑ l ∈ Finset.Ico 1 M, q ^ l ≤ q / (1 - q) := by
        have hIco : ∑ l ∈ Finset.Ico 1 M, q ^ l = (∑ l ∈ Finset.range M, q ^ l) - 1 := by
          have h1 : Finset.range M = insert 0 (Finset.Ico 1 M) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [h1, Finset.sum_insert (by simp), pow_zero]; ring
        rw [hIco, geom_sum_eq hq_lt1.ne]
        have hrew : (q ^ M - 1) / (q - 1) - 1 = (q - q ^ M) / (1 - q) := by
          have h1 : q - 1 ≠ 0 := by linarith
          have h2 : 1 - q ≠ 0 := by linarith
          field_simp [h1, h2]; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le M]) (by linarith)
      calc ∑ l ∈ Finset.Ico 1 M, ((M : ℝ) - (l : ℝ)) * (C * Real.exp (-(m_u * (l : ℝ))))
          ≤ ∑ l ∈ Finset.Ico 1 M, (M : ℝ) * C * q ^ l := hstep1
        _ = (M : ℝ) * C * ∑ l ∈ Finset.Ico 1 M, q ^ l := by rw [← Finset.mul_sum]
        _ ≤ (M : ℝ) * C * (q / (1 - q)) := mul_le_mul_of_nonneg_left hgeo (by positivity)
    have hq_eq : q / (1 - q) = 1 / (Real.exp m_u - 1) := by
      dsimp [q]
      have hprod : Real.exp m_u * Real.exp (-m_u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h1 : 1 - Real.exp (-m_u) ≠ 0 := by linarith
      have h2 : Real.exp m_u - 1 ≠ 0 := by
        have : 1 < Real.exp m_u := Real.one_lt_exp_iff.mpr hmu
        linarith
      field_simp [h1, h2]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 / (M : ℝ) ^ 2 by positivity)
    rw [hq_eq] at hmul
    have hrew : 2 / (M : ℝ) ^ 2 * ((M : ℝ) * C * (1 / (Real.exp m_u - 1))) =
        (2 * C / (Real.exp m_u - 1)) / (M : ℝ) := by
      field_simp [hM_pos.ne']
    have hrew2 : (D + 2 * C / (Real.exp m_u - 1)) / (M : ℝ) =
        D / (M : ℝ) + (2 * C / (Real.exp m_u - 1)) / (M : ℝ) := by ring
    linarith
  · intro V
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : -(4 * (V : ℤ)) + 3 * (V : ℤ) + ((V : ℤ) - 1 + 4) = (3 : ℤ) := by ring
    rw [hexp]; norm_num

end Gromov.Quantum.SlabAngleInteriorStarTransportTwistZero
