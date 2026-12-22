import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace YMMassGap.ShiftAnisotropicThermalToron

open Filter Topology BigOperators

theorem anisotropic_cluster_weights_and_bessel {ι : Type*} [Fintype ι] :
    (((1 + (1 / 23 : ℝ)) / (1 - (1 / 23 : ℝ)) - 1 = 1 / 11) ∧
     (∀ {z : ℝ}, 0 ≤ z → z ≤ 1 →
       z * (1 / 11 : ℝ) / (1 + z * (1 / 11 : ℝ)) ≤ 1 / 12 ∧
       z * (Real.exp (1 / 64 : ℝ) - 1) / (1 + z * (Real.exp (1 / 64 : ℝ) - 1)) ≤ 1 / 64)) ∧
    (((2 : ℝ) / 12 + 48 / 64 = 11 / 12) ∧
     ((12 : ℝ) / 12 + 152 / 64 ≤ 4 * (11 / 12 : ℝ)) ∧
     3 * (Real.log (12 / 11 : ℝ) + 4 / 64) ≤ 1 / 2) ∧
    (∀ (r : ι → ℝ) (N : ℕ), (∀ i, 0 ≤ r i) → (∀ i, r i ≤ 1) →
      let Y_N := ∑ i : ι, (r i) ^ N
      let Y_2N := ∑ i : ι, (r i) ^ (2 * N)
      0 ≤ Real.log (1 + Y_N) ∧ Real.log (1 + Y_N) ≤ 2 * Real.log (1 + Y_N) - Real.log (1 + Y_2N)) ∧
    (∀ K : ℕ, ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) + 1) ^ 2 / (100 : ℝ) ^ n < 1 / 23) ∧
    (∀ {β m : ℝ} {ν : ℕ}, 0 < β → 1 ≤ ν → 0 < m →
      0 < 1 - m ^ 2 - (2 * (ν : ℝ) + 1) * m / β →
      m < (3 / (2 * β) + √((3 / (2 * β)) ^ 2 + 1))⁻¹) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz0 hz1
    have hmono : ∀ {w : ℝ}, 0 ≤ w → z * w / (1 + z * w) ≤ w / (1 + w) := fun {w} hw => by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨?_, ?_⟩
    · exact (hmono (by norm_num : (0 : ℝ) ≤ 1 / 11)).trans (by norm_num)
    · have hw_nn : 0 ≤ Real.exp (1 / 64 : ℝ) - 1 := by
        linarith [Real.add_one_le_exp (1 / 64 : ℝ)]
      refine (hmono hw_nn).trans ?_
      have h1 : (Real.exp (1 / 64 : ℝ) - 1) / (1 + (Real.exp (1 / 64 : ℝ) - 1)) =
          1 - Real.exp (-(1 / 64 : ℝ)) := by
        have hpos : 0 < Real.exp (1 / 64 : ℝ) := Real.exp_pos _
        rw [add_sub_cancel, Real.exp_neg]
        field_simp [hpos.ne']
      rw [h1]
      have h2 := Real.add_one_le_exp (-(1 / 64 : ℝ))
      linarith
  · have hlog : Real.log (12 / 11 : ℝ) ≤ 1 / 11 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12 / 11)
      linarith
    linarith
  · intro r N hr0 hr1 Y_N Y_2N
    have hYN_nn : 0 ≤ Y_N := Finset.sum_nonneg fun i _ => pow_nonneg (hr0 i) N
    have hY2N_nn : 0 ≤ Y_2N := Finset.sum_nonneg fun i _ => pow_nonneg (hr0 i) (2 * N)
    have hle : Y_2N ≤ Y_N := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [two_mul, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (hr0 i) N) (pow_le_one₀ (hr0 i) (hr1 i))
    have hlog_le : Real.log (1 + Y_2N) ≤ Real.log (1 + Y_N) :=
      Real.log_le_log (by linarith) (by linarith)
    exact ⟨Real.log_nonneg (by linarith), by linarith⟩
  · intro K

    set x : ℝ := 1 / 100
    have hx0 : 0 ≤ x := by positivity
    have hclosed : ∀ M : ℕ,
        (1 - x) ^ 3 * ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) ^ 2 * x ^ n =
          (1 + x) - x ^ (M + 1) * (((M : ℝ) + 2) ^ 2 - (2 * ((M : ℝ) + 2) ^ 2 - 2 * ((M : ℝ) + 2) - 1) * x +
            ((M : ℝ) + 1) ^ 2 * x ^ 2) := by
      intro M
      induction M with
      | zero => simp; ring
      | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, pow_succ]
        ring
    have hrem_nn : ∀ M : ℕ,
        0 ≤ ((M : ℝ) + 2) ^ 2 - (2 * ((M : ℝ) + 2) ^ 2 - 2 * ((M : ℝ) + 2) - 1) * x +
          ((M : ℝ) + 1) ^ 2 * x ^ 2 := fun M => by
      dsimp [x]
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    have hsum_all : ∑ n ∈ Finset.range (K + 1), ((n : ℝ) + 1) ^ 2 * x ^ n ≤ (1 + x) / (1 - x) ^ 3 := by
      rw [le_div_iff₀ (by dsimp [x]; positivity)]
      rw [mul_comm, hclosed K]
      have := mul_nonneg (pow_nonneg hx0 (K + 1)) (hrem_nn K)
      linarith
    have hsplit : ∑ n ∈ Finset.range (K + 1), ((n : ℝ) + 1) ^ 2 * x ^ n =
        1 + ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) + 1) ^ 2 / (100 : ℝ) ^ n := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K)]
      simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
      congr 1
      have hset : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := rfl
      rw [hset]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [x]; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hsplit] at hsum_all
    have hnum : (1 + x) / (1 - x) ^ 3 - 1 < 1 / 23 := by dsimp [x]; norm_num
    linarith
  · intro β m ν hβ hν hm hquad
    have hν3 : (3 : ℝ) ≤ 2 * (ν : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
      linarith
    have h1 : m ^ 2 + (3 / β) * m < 1 := by
      have hdiv : 3 * m / β ≤ (2 * (ν : ℝ) + 1) * m / β :=
        div_le_div_of_nonneg_right (by nlinarith) hβ.le
      have hrew : (3 / β) * m = 3 * m / β := by ring
      linarith
    have hsq : (m + 3 / (2 * β)) ^ 2 < (3 / (2 * β)) ^ 2 + 1 := by
      have hid : (m + 3 / (2 * β)) ^ 2 = m ^ 2 + (3 / β) * m + (3 / (2 * β)) ^ 2 := by
        field_simp [hβ.ne']; ring
      linarith
    have hlt : m + 3 / (2 * β) < √((3 / (2 * β)) ^ 2 + 1) := by
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hinv : (3 / (2 * β) + √((3 / (2 * β)) ^ 2 + 1))⁻¹ =
        √((3 / (2 * β)) ^ 2 + 1) - 3 / (2 * β) := by
      have hpos : 0 < 3 / (2 * β) + √((3 / (2 * β)) ^ 2 + 1) := by positivity
      have hmul : (3 / (2 * β) + √((3 / (2 * β)) ^ 2 + 1)) *
          (√((3 / (2 * β)) ^ 2 + 1) - 3 / (2 * β)) = 1 := by
        have hs := Real.sq_sqrt (by positivity : 0 ≤ (3 / (2 * β)) ^ 2 + 1)
        nlinarith
      exact inv_eq_of_mul_eq_one_right hmul
    rw [hinv]; linarith

theorem thermal_pressure_and_sheared_determinant :
    (∀ {a_β C₀ β d ι D_L D_3L L : ℝ},
      0 < a_β → 0 < C₀ → 1 < β → 0 < D_L → 0 < D_3L →
      let Z : ℝ → ℝ → ℝ := fun r Dr =>
        a_β ^ (r ^ 4) * C₀ * β ^ (d / 2) * (Real.log β) ^ ι * Dr ^ (-d)
      81 * Real.log (Z L D_L) - Real.log (Z (3 * L) D_3L) =
        40 * d * Real.log β + 80 * ι * Real.log (Real.log β) + 80 * Real.log C₀ -
          d * (81 * Real.log D_L - Real.log D_3L)) ∧
    (∀ (w q : ℝ),
      2 * (Real.cosh w - Real.cos q) =
        Real.exp w * ‖(1 : ℂ) - Complex.exp ((-w : ℂ) + (q : ℂ) * Complex.I)‖ ^ 2) ∧
    (∀ {u α : ℝ}, 0 < u →
      1 + (1 - Real.cos α) / (Real.cosh u - 1) = (Real.cosh u - Real.cos α) / (Real.cosh u - 1) ∧
      0 ≤ Real.log (1 + (1 - Real.cos α) / (Real.cosh u - 1))) ∧
    (∀ {u α : ℝ}, 0 < u →
      1 / (Real.cosh u - 1) - 1 / (Real.cosh u - Real.cos α) =
        (1 - Real.cos α) / ((Real.cosh u - 1) * (Real.cosh u - Real.cos α)) ∧
      0 ≤ (2 * Real.sinh u / u) * (1 / (Real.cosh u - 1) - 1 / (Real.cosh u - Real.cos α)) ∧
      (Real.cos α < 1 →
        0 < (2 * Real.sinh u / u) * (1 / (Real.cosh u - 1) - 1 / (Real.cosh u - Real.cos α)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a_β C₀ β d ι D_L D_3L L ha hC hβ hDL hD3L Z
    have hβ_pos : 0 < β := by linarith
    have hlogβ : 0 < Real.log β := Real.log_pos hβ
    have hlogZ : ∀ {r Dr : ℝ}, 0 < Dr →
        Real.log (Z r Dr) = r ^ 4 * Real.log a_β + Real.log C₀ + (d / 2) * Real.log β +
          ι * Real.log (Real.log β) - d * Real.log Dr := fun {r Dr} hDr => by
      dsimp [Z]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hC.ne',
        Real.log_rpow ha, Real.log_rpow hβ_pos, Real.log_rpow hlogβ, Real.log_rpow hDr]
      ring
    rw [hlogZ hDL, hlogZ hD3L]
    ring
  · intro w q
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hexp_neg : Complex.exp (-(w : ℂ)) = ((Real.exp (-w) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_exp]
    rw [hexp_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_mul, zero_add]
    have hsc := Real.cos_sq_add_sin_sq q
    have hprod : Real.exp w * Real.exp (-w) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hprod2 : Real.exp w * (Real.exp (-w) * Real.exp (-w)) = Real.exp (-w) := by
      rw [← mul_assoc, hprod, one_mul]
    have hid : Real.exp w *
        ((1 - Real.exp (-w) * Real.cos q) * (1 - Real.exp (-w) * Real.cos q) +
          (0 - Real.exp (-w) * Real.sin q) * (0 - Real.exp (-w) * Real.sin q)) =
        Real.exp w - 2 * (Real.exp w * Real.exp (-w)) * Real.cos q +
          (Real.exp w * (Real.exp (-w) * Real.exp (-w))) * (Real.cos q ^ 2 + Real.sin q ^ 2) := by
      ring
    rw [hid, hprod, hprod2, hsc, Real.cosh_eq]
    ring
  · intro u α hu
    have hcosh_gt1 : 1 < Real.cosh u := by
      rw [Real.cosh_eq]
      have h1 : Real.exp u + Real.exp (-u) - 2 = (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 := by
        have ha : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
          rw [← Real.exp_add]; congr 1; ring
        have hb : Real.exp (-u / 2) * Real.exp (-u / 2) = Real.exp (-u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hc : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
          rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
        nlinarith
      have hne : Real.exp (u / 2) ≠ Real.exp (-u / 2) := by
        intro heq; have := Real.exp_injective heq; linarith
      have hpos : 0 < (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      linarith
    have hden : 0 < Real.cosh u - 1 := by linarith
    have h1mc : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
    refine ⟨by field_simp [hden.ne']; ring, ?_⟩
    exact Real.log_nonneg (by linarith [div_nonneg h1mc hden.le])
  · intro u α hu
    have hcosh_gt1 : 1 < Real.cosh u := by
      rw [Real.cosh_eq]
      have h1 : Real.exp u + Real.exp (-u) - 2 = (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 := by
        have ha : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
          rw [← Real.exp_add]; congr 1; ring
        have hb : Real.exp (-u / 2) * Real.exp (-u / 2) = Real.exp (-u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hc : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
          rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
        nlinarith
      have hne : Real.exp (u / 2) ≠ Real.exp (-u / 2) := by
        intro heq; have := Real.exp_injective heq; linarith
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    have hden1 : 0 < Real.cosh u - 1 := by linarith
    have hden2 : 0 < Real.cosh u - Real.cos α := by linarith [Real.cos_le_one α]
    have hsinh : 0 < Real.sinh u := by
      rw [Real.sinh_eq]
      linarith [Real.exp_lt_exp.mpr (by linarith : -u < u)]
    have hid : 1 / (Real.cosh u - 1) - 1 / (Real.cosh u - Real.cos α) =
        (1 - Real.cos α) / ((Real.cosh u - 1) * (Real.cosh u - Real.cos α)) := by
      field_simp [hden1.ne', hden2.ne']; ring
    refine ⟨hid, ?_, ?_⟩
    · rw [hid]
      have : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
      positivity
    · intro hlt
      rw [hid]
      have : 0 < 1 - Real.cos α := by linarith
      positivity

theorem torus_prefactor_and_zero_mode_exponents :
    (∀ {v_G vol_K detΔ L : ℝ} (k : ℕ), 0 < v_G → 0 < vol_K → 0 < detΔ → 0 < L →
      let V := L ^ 4
      (v_G ^ V / (V ^ ((k : ℝ) / 2) * vol_K)) * v_G ^ (-(4 * V)) *
          (√V / L) ^ (4 * k) * detΔ ^ (1 / 2 : ℝ) * detΔ ^ (-(3 / 2 : ℝ)) =
        (v_G ^ (-(3 * V)) / vol_K) * (L ^ (2 * k) / detΔ)) ∧
    ((∀ d k z V : ℝ,
        3 * (d - k) / 2 + (k - z) = d + (d - k - 2 * z) / 2 ∧
        -(3 * (d * V - k) / 2) - (k - z) = -(3 * d * V / 2) + (k / 2 + z)) ∧
     (∀ {d k z : ℝ}, 2 * z + 2 ≤ d - k → k / 2 + z ≤ d / 2 - 1)) ∧
    (∀ {C_L β y : ℝ}, 0 ≤ C_L → 0 < β → 0 ≤ y →
      C_L * y ^ (1 / 4 : ℝ) ≤ β * y / 4 + (3 / 4 : ℝ) * C_L ^ (4 / 3 : ℝ) * β ^ (-(1 / 3 : ℝ))) := by
  refine ⟨?_, ⟨fun _ _ _ _ => ⟨by ring, by ring⟩, fun h => by linarith⟩, ?_⟩
  · intro v_G vol_K detΔ L k hvG hvolK hdet hL V
    have hV_pos : 0 < V := by dsimp [V]; positivity
    have hsqrtV : √V = L ^ 2 := by
      dsimp [V]
      rw [show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg L)]
    have hVk : V ^ ((k : ℝ) / 2) = L ^ (2 * k) := by
      dsimp [V]
      rw [← Real.rpow_natCast L 4, ← Real.rpow_mul hL.le,
        show (4 : ℕ) * ((k : ℝ) / 2) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hratio : (√V / L) ^ (4 * k) = L ^ (4 * k) := by
      rw [hsqrtV, show L ^ 2 / L = L by field_simp [hL.ne']]
    have hvG_mul : v_G ^ V * v_G ^ (-(4 * V)) = v_G ^ (-(3 * V)) := by
      rw [← Real.rpow_add hvG]; congr 1; ring
    have hdet_mul : detΔ ^ (1 / 2 : ℝ) * detΔ ^ (-(3 / 2 : ℝ)) = detΔ⁻¹ := by
      rw [← Real.rpow_add hdet, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    have hL4 : L ^ (4 * k) = L ^ (2 * k) * L ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hVk, hratio, hL4]
    calc (v_G ^ V / (L ^ (2 * k) * vol_K)) * v_G ^ (-(4 * V)) *
            (L ^ (2 * k) * L ^ (2 * k)) * detΔ ^ (1 / 2 : ℝ) * detΔ ^ (-(3 / 2 : ℝ))
        = (v_G ^ V * v_G ^ (-(4 * V))) / vol_K * (L ^ (2 * k) * L ^ (2 * k) / L ^ (2 * k)) *
            (detΔ ^ (1 / 2 : ℝ) * detΔ ^ (-(3 / 2 : ℝ))) := by ring
      _ = (v_G ^ (-(3 * V)) / vol_K) * (L ^ (2 * k) / detΔ) := by
            rw [hvG_mul, hdet_mul, mul_div_cancel_right₀ _ (pow_ne_zero _ hL.ne'), div_eq_mul_inv]
            ring
  · intro C_L β y hCL hβ hy

    set a := (β * y) ^ (1 / 4 : ℝ)
    set b := C_L * β ^ (-(1 / 4 : ℝ))
    have ha : 0 ≤ a := Real.rpow_nonneg (mul_nonneg hβ.le hy) _
    have hb : 0 ≤ b := mul_nonneg hCL (Real.rpow_nonneg hβ.le _)

    set v := b ^ (1 / 3 : ℝ)
    have hv : 0 ≤ v := Real.rpow_nonneg hb _
    have hv3 : v ^ 3 = b := by
      dsimp [v]; rw [← Real.rpow_natCast (b ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hb]
      norm_num
    have hv4 : v ^ 4 = C_L ^ (4 / 3 : ℝ) * β ^ (-(1 / 3 : ℝ)) := by
      dsimp [v, b]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hb,
        show (1 / 3 : ℝ) * ((4 : ℕ) : ℝ) = 4 / 3 by norm_num,
        Real.mul_rpow hCL (Real.rpow_nonneg hβ.le _), ← Real.rpow_mul hβ.le]
      congr 2; ring
    have ha4 : a ^ 4 = β * y := by
      dsimp [a]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (mul_nonneg hβ.le hy)]
      norm_num
    have hab : a * b = C_L * y ^ (1 / 4 : ℝ) := by
      dsimp [a, b]
      rw [Real.mul_rpow hβ.le hy]
      have hβ_can : β ^ (1 / 4 : ℝ) * β ^ (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
      calc β ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) * (C_L * β ^ (-(1 / 4 : ℝ)))
          = C_L * y ^ (1 / 4 : ℝ) * (β ^ (1 / 4 : ℝ) * β ^ (-(1 / 4 : ℝ))) := by ring
        _ = C_L * y ^ (1 / 4 : ℝ) := by rw [hβ_can, mul_one]
    have hpoly : 4 * (a * v ^ 3) ≤ a ^ 4 + 3 * v ^ 4 := by
      have hid : a ^ 4 + 3 * v ^ 4 - 4 * (a * v ^ 3) = (a - v) ^ 2 * (a ^ 2 + 2 * a * v + 3 * v ^ 2) := by
        ring
      have hnn : 0 ≤ (a - v) ^ 2 * (a ^ 2 + 2 * a * v + 3 * v ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg a, sq_nonneg v, mul_nonneg ha hv])
      linarith
    rw [hv3, hab, ha4, hv4] at hpoly
    linarith

private lemma one_le_cosh_aux (w : ℝ) : 1 ≤ Real.cosh w := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp w, Real.add_one_le_exp (-w)]

private lemma hasDerivAt_sinh_aux (w : ℝ) : HasDerivAt Real.sinh (Real.cosh w) w := by
  have h := ((Real.hasDerivAt_exp w).sub
    ((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w))).div_const 2
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => Real.sinh_eq z)).congr_deriv ?_
  rw [Real.cosh_eq]; ring

private lemma hasDerivAt_cosh_aux (w : ℝ) : HasDerivAt Real.cosh (Real.sinh w) w := by
  have h := ((Real.hasDerivAt_exp w).add
    ((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w))).div_const 2
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => Real.cosh_eq z)).congr_deriv ?_
  rw [Real.sinh_eq]; ring

theorem toron_sign_ratio_and_certificate :
    (∀ {c v_T Z_G : ℝ}, 0 < c → 0 < v_T → 0 < Z_G →
      let v_G := (4 * Real.pi / c ^ 2) * v_T
      let I_star := 8 * Real.pi ^ 6 / c ^ 6
      let C₀ := Z_G ^ 4 * I_star / (v_G * (2 * Real.pi) ^ (9 / 2 : ℝ))
      let C_T := Z_G ^ 4 / (2 * c ^ 4 * v_T * (2 * Real.pi) ^ (3 / 2 : ℝ))
      C_T / C₀ = 2 / Real.pi ^ 2) ∧
    (∀ {b K m E : ℝ}, 0 ≤ K → m ≤ b + K * E → E ≤ 1 / 2 → E ≤ 2 * (1 - m) →
      m ≤ min (b + K / 2) (1 - (1 - b) / (1 + 2 * K))) ∧
    ((∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
        r ^ 2 / 3 ≤ r ^ 2 / (2 + r ^ 2) ∧ r ^ 2 / (2 + r ^ 2) ≤ 1 - (Real.cosh r)⁻¹) ∧
     (∀ {y : ℝ}, |y| ≤ 1 → Real.cosh y - 1 ≤ (3 / 5 : ℝ) * y ^ 2) ∧
     (∀ {r K m : ℝ} (x : Fin 3 → ℝ), 0 < r → r ≤ 1 → 0 ≤ K → K ≤ 1 / 5 →
        (∑ i : Fin 3, (x i) ^ 2 = r ^ 2) →
        0 ≤ m → m ≤ 1 - (1 - (Real.cosh r)⁻¹) / (1 + 2 * K) →
        m * (1 + (11 / 30 : ℝ) * ∑ i : Fin 3, (Real.cosh (x i) - 1)) < 1)) ∧
    ((5 / 4 : ℝ) ^ 4 * Real.exp (-2 * Real.pi) < 1 / 200) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c v_T Z_G hc hvT hZG v_G I_star C₀ C_T
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hpow : (2 * Real.pi) ^ (9 / 2 : ℝ) = (2 * Real.pi) ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ 3 := by
      rw [← Real.rpow_natCast (2 * Real.pi) 3, ← Real.rpow_add h2pi]
      congr 1; norm_num
    dsimp [C_T, C₀, v_G, I_star]
    rw [hpow]
    have hp32 : (2 * Real.pi) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
    field_simp [hc.ne', hvT.ne', hZG.ne', Real.pi_ne_zero, hp32]
    ring
  · intro b K m E hK hm hE1 hE2
    refine le_min (by nlinarith) ?_
    have hden : 0 < 1 + 2 * K := by linarith
    have h1 : (1 + 2 * K) * m ≤ (1 + 2 * K) - (1 - b) := by nlinarith
    have h2 : 1 - (1 - b) / (1 + 2 * K) = ((1 + 2 * K) - (1 - b)) / (1 + 2 * K) := by
      field_simp [hden.ne']
    rw [h2, le_div_iff₀ hden]; linarith
  · intro r hr0 hr1
    have hcosh_lb : 1 + r ^ 2 / 2 ≤ Real.cosh r := by
      let g : ℝ → ℝ := fun t => Real.cosh t - 1 - t ^ 2 / 2
      have hsinh_ge : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht => by
        let s : ℝ → ℝ := fun w => Real.sinh w - w
        have hs : ∀ w : ℝ, HasDerivAt s (Real.cosh w - 1) w := fun w =>
          (hasDerivAt_sinh_aux w).sub (hasDerivAt_id' w)
        have hmono : Monotone s := monotone_of_deriv_nonneg (fun w => (hs w).differentiableAt)
          (fun w => by rw [(hs w).deriv]; linarith [one_le_cosh_aux w])
        have := hmono ht; simp [s] at this; linarith
      have hg : ∀ t : ℝ, HasDerivAt g (Real.sinh t - t) t := fun t => by
        have h1 := ((hasDerivAt_cosh_aux t).sub_const 1).sub ((hasDerivAt_pow 2 t).div_const 2)
        refine h1.congr_deriv ?_; ring
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hg t).continuousAt.continuousWithinAt)
          (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hg t).deriv]; linarith [hsinh_ge t (Set.mem_Ici.mp (interior_subset ht))])
      have h0 := hmono (le_refl (0 : ℝ)) hr0 hr0
      simp [g] at h0; linarith
    refine ⟨?_, ?_⟩
    · have hr2 : r ^ 2 ≤ 1 := by nlinarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [sq_nonneg r]
    · have hinv : (Real.cosh r)⁻¹ ≤ (1 + r ^ 2 / 2)⁻¹ :=
        inv_anti₀ (by positivity) hcosh_lb
      have hid : 1 - (1 + r ^ 2 / 2)⁻¹ = r ^ 2 / (2 + r ^ 2) := by
        field_simp [(by positivity : (0 : ℝ) < 1 + r ^ 2 / 2).ne', (by positivity : (0 : ℝ) < 2 + r ^ 2).ne']
        ring
      linarith
  · intro y hy
    have hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.cosh t - 1 ≤ (3 / 5 : ℝ) * t ^ 2 := by
      intro t ht0 ht1

      have hsinh1 : Real.sinh 1 ≤ 6 / 5 := by
        rw [Real.sinh_eq]
        have he_hi : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        have he_lo : (100 / 272 : ℝ) < Real.exp (-1) := by
          rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
          linarith
        linarith
      have hsinh_le : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → Real.sinh w ≤ (6 / 5 : ℝ) * w := by
        intro w hw0 hw1

        let f : ℝ → ℝ := fun u => (6 / 5 : ℝ) * u - Real.sinh u
        let f' : ℝ → ℝ := fun u => (6 / 5 : ℝ) - Real.cosh u
        have hf : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u => by
          have h1 : HasDerivAt (fun z : ℝ => (6 / 5 : ℝ) * z) (6 / 5) u := by
            simpa using (hasDerivAt_id' u).const_mul (6 / 5 : ℝ)
          exact h1.sub (hasDerivAt_sinh_aux u)
        have hf'_anti : AntitoneOn f' (Set.Icc 0 1) := by
          intro a ha b hb hab
          dsimp [f']

          have hcosh_mono : MonotoneOn Real.cosh (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (fun u _ => (hasDerivAt_cosh_aux u).continuousAt.continuousWithinAt)
              (fun u _ => (hasDerivAt_cosh_aux u).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                rw [(hasDerivAt_cosh_aux u).deriv]
                rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith [Set.mem_Ici.mp (interior_subset hu)] : -u ≤ u)])
          linarith [hcosh_mono ha.1 hb.1 hab]
        rcases eq_or_lt_of_le hw0 with rfl | hw_pos
        · simp
        rcases eq_or_lt_of_le hw1 with rfl | hw_lt
        · linarith
        obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope f f' hw_pos
          (fun u _ => (hf u).continuousAt.continuousWithinAt) (fun u _ => hf u)
        obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope f f' hw_lt
          (fun u _ => (hf u).continuousAt.continuousWithinAt) (fun u _ => hf u)
        have hanti : f' c2 ≤ f' c1 :=
          hf'_anti ⟨hc1.1.le, hc1.2.le.trans hw1⟩ ⟨hw0.trans hc2.1.le, hc2.2.le⟩ (hc1.2.trans hc2.1).le
        rw [hs1, hs2] at hanti
        have hf0 : f 0 = 0 := by simp [f]
        have hf1 : 0 ≤ f 1 := by dsimp [f]; linarith
        rw [hf0, sub_zero, sub_zero, div_le_div_iff₀ (sub_pos.mpr hw_lt) hw_pos] at hanti
        have hfw : 0 ≤ f w := by nlinarith
        dsimp [f] at hfw; linarith
      let g : ℝ → ℝ := fun w => (3 / 5 : ℝ) * w ^ 2 - (Real.cosh w - 1)
      have hg : ∀ w : ℝ, HasDerivAt g ((6 / 5 : ℝ) * w - Real.sinh w) w := fun w => by
        have h1 : HasDerivAt (fun z : ℝ => (3 / 5 : ℝ) * z ^ 2) ((3 / 5 : ℝ) * (2 * w)) w := by
          simpa using (hasDerivAt_pow 2 w).const_mul (3 / 5 : ℝ)
        refine (h1.sub ((hasDerivAt_cosh_aux w).sub_const 1)).congr_deriv ?_; ring
      have hmono : MonotoneOn g (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun w _ => (hg w).continuousAt.continuousWithinAt)
          (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [interior_Icc] at hw; rw [(hg w).deriv]
            linarith [hsinh_le w hw.1.le hw.2.le])
      have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
      simp [g] at h0; linarith
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy; exact hnonneg y hy0 hy
    · have hny1 : -y ≤ 1 := by rwa [abs_of_nonpos hy0] at hy
      have h := hnonneg (-y) (by linarith) hny1
      rwa [Real.cosh_neg, neg_sq] at h
  · intro r K m x hr0 hr1 hK0 hK1 hxsum hm0 hm_ub

    have hcosh_r : r ^ 2 / 3 ≤ 1 - (Real.cosh r)⁻¹ := by
      have hcosh_lb : 1 + r ^ 2 / 2 ≤ Real.cosh r := by
        let g : ℝ → ℝ := fun t => Real.cosh t - 1 - t ^ 2 / 2
        have hsinh_ge : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht => by
          let s : ℝ → ℝ := fun w => Real.sinh w - w
          have hs : ∀ w : ℝ, HasDerivAt s (Real.cosh w - 1) w := fun w =>
            (hasDerivAt_sinh_aux w).sub (hasDerivAt_id' w)
          have hmono : Monotone s := monotone_of_deriv_nonneg (fun w => (hs w).differentiableAt)
            (fun w => by rw [(hs w).deriv]; linarith [one_le_cosh_aux w])
          have := hmono ht; simp [s] at this; linarith
        have hg : ∀ t : ℝ, HasDerivAt g (Real.sinh t - t) t := fun t => by
          refine (((hasDerivAt_cosh_aux t).sub_const 1).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
          ring
        have hmono : MonotoneOn g (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun t _ => (hg t).continuousAt.continuousWithinAt)
            (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
            (fun t ht => by rw [(hg t).deriv]; linarith [hsinh_ge t (Set.mem_Ici.mp (interior_subset ht))])
        have h0 := hmono (le_refl (0 : ℝ)) hr0.le hr0.le
        simp [g] at h0; linarith
      have hinv : (Real.cosh r)⁻¹ ≤ (1 + r ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hcosh_lb
      have hid : 1 - (1 + r ^ 2 / 2)⁻¹ = r ^ 2 / (2 + r ^ 2) := by
        field_simp [(by positivity : (0 : ℝ) < 1 + r ^ 2 / 2).ne', (by positivity : (0 : ℝ) < 2 + r ^ 2).ne']
        ring
      have h3 : r ^ 2 / 3 ≤ r ^ 2 / (2 + r ^ 2) := by
        have hr2 : r ^ 2 ≤ 1 := by nlinarith
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [sq_nonneg r]
      linarith
    have hm_le : m ≤ 1 - 5 * r ^ 2 / 21 := by
      have h1 : (5 * r ^ 2 / 21) ≤ (1 - (Real.cosh r)⁻¹) / (1 + 2 * K) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      linarith
    have hxi_le1 : ∀ i : Fin 3, |x i| ≤ 1 := fun i => by
      have hsq : (x i) ^ 2 ≤ r ^ 2 := by
        rw [← hxsum]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have hsq1 : (x i) ^ 2 ≤ 1 ^ 2 := by nlinarith
      rwa [sq_le_sq, abs_of_pos zero_lt_one] at hsq1
    have hcosh_pt : ∀ i : Fin 3, Real.cosh (x i) - 1 ≤ (3 / 5 : ℝ) * (x i) ^ 2 := fun i => by
      have hxi := hxi_le1 i

      have hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.cosh t - 1 ≤ (3 / 5 : ℝ) * t ^ 2 := by
        intro t ht0 ht1
        have hsinh1 : Real.sinh 1 ≤ 6 / 5 := by
          rw [Real.sinh_eq]
          have he_hi : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
          have he_lo : (100 / 272 : ℝ) < Real.exp (-1) := by
            rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]; linarith
          linarith
        have hsinh_le : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → Real.sinh w ≤ (6 / 5 : ℝ) * w := fun w hw0 hw1 => by
          let f : ℝ → ℝ := fun u => (6 / 5 : ℝ) * u - Real.sinh u
          let f' : ℝ → ℝ := fun u => (6 / 5 : ℝ) - Real.cosh u
          have hf : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u => by
            have h1 : HasDerivAt (fun z : ℝ => (6 / 5 : ℝ) * z) (6 / 5) u := by
              simpa using (hasDerivAt_id' u).const_mul (6 / 5 : ℝ)
            exact h1.sub (hasDerivAt_sinh_aux u)
          have hf'_anti : AntitoneOn f' (Set.Icc 0 1) := fun a ha b hb hab => by
            dsimp [f']
            have hcm : MonotoneOn Real.cosh (Set.Ici 0) :=
              monotoneOn_of_deriv_nonneg (convex_Ici 0)
                (fun u _ => (hasDerivAt_cosh_aux u).continuousAt.continuousWithinAt)
                (fun u _ => (hasDerivAt_cosh_aux u).differentiableAt.differentiableWithinAt)
                (fun u hu => by
                  rw [(hasDerivAt_cosh_aux u).deriv]
                  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith [Set.mem_Ici.mp (interior_subset hu)] : -u ≤ u)])
            linarith [hcm ha.1 hb.1 hab]
          rcases eq_or_lt_of_le hw0 with rfl | hw_pos; · simp
          rcases eq_or_lt_of_le hw1 with rfl | hw_lt; · linarith
          obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope f f' hw_pos
            (fun u _ => (hf u).continuousAt.continuousWithinAt) (fun u _ => hf u)
          obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope f f' hw_lt
            (fun u _ => (hf u).continuousAt.continuousWithinAt) (fun u _ => hf u)
          have hanti := hf'_anti ⟨hc1.1.le, hc1.2.le.trans hw1⟩ ⟨hw0.trans hc2.1.le, hc2.2.le⟩
            (hc1.2.trans hc2.1).le
          rw [hs1, hs2] at hanti
          have hf0 : f 0 = 0 := by simp [f]
          have hf1 : 0 ≤ f 1 := by dsimp [f]; linarith
          rw [hf0, sub_zero, sub_zero, div_le_div_iff₀ (sub_pos.mpr hw_lt) hw_pos] at hanti
          have hfw : 0 ≤ f w := by nlinarith
          dsimp [f] at hfw; linarith
        let g : ℝ → ℝ := fun w => (3 / 5 : ℝ) * w ^ 2 - (Real.cosh w - 1)
        have hg : ∀ w : ℝ, HasDerivAt g ((6 / 5 : ℝ) * w - Real.sinh w) w := fun w => by
          have h1 : HasDerivAt (fun z : ℝ => (3 / 5 : ℝ) * z ^ 2) ((3 / 5 : ℝ) * (2 * w)) w := by
            simpa using (hasDerivAt_pow 2 w).const_mul (3 / 5 : ℝ)
          refine (h1.sub ((hasDerivAt_cosh_aux w).sub_const 1)).congr_deriv ?_; ring
        have hmono : MonotoneOn g (Set.Icc 0 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun w _ => (hg w).continuousAt.continuousWithinAt)
            (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
            (fun w hw => by
              rw [interior_Icc] at hw; rw [(hg w).deriv]; linarith [hsinh_le w hw.1.le hw.2.le])
        have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
        simp [g] at h0; linarith
      rcases le_total 0 (x i) with h0 | h0
      · rw [abs_of_nonneg h0] at hxi; exact hnonneg (x i) h0 hxi
      · have h1 : -x i ≤ 1 := by rwa [abs_of_nonpos h0] at hxi
        have h := hnonneg (-x i) (by linarith) h1
        rwa [Real.cosh_neg, neg_sq] at h
    have hsum_le : ∑ i : Fin 3, (Real.cosh (x i) - 1) ≤ (3 / 5 : ℝ) * r ^ 2 := by
      calc ∑ i : Fin 3, (Real.cosh (x i) - 1)
          ≤ ∑ i : Fin 3, (3 / 5 : ℝ) * (x i) ^ 2 := Finset.sum_le_sum fun i _ => hcosh_pt i
        _ = (3 / 5 : ℝ) * ∑ i : Fin 3, (x i) ^ 2 := (Finset.mul_sum ..).symm
        _ = (3 / 5 : ℝ) * r ^ 2 := by rw [hxsum]
    have hfac_nn : 0 ≤ 1 + (11 / 30 : ℝ) * ∑ i : Fin 3, (Real.cosh (x i) - 1) := by
      have : 0 ≤ ∑ i : Fin 3, (Real.cosh (x i) - 1) :=
        Finset.sum_nonneg fun i _ => by linarith [one_le_cosh_aux (x i)]
      linarith
    have hprod_le : m * (1 + (11 / 30 : ℝ) * ∑ i : Fin 3, (Real.cosh (x i) - 1)) ≤
        (1 - 5 * r ^ 2 / 21) * (1 + 11 * r ^ 2 / 50) := by
      exact mul_le_mul hm_le (by linarith) hfac_nn (by nlinarith)
    have hstrict : (1 - 5 * r ^ 2 / 21) * (1 + 11 * r ^ 2 / 50) < 1 := by
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
      nlinarith
    linarith
  ·
    have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2pi_gt : (6 : ℝ) + 28 / 100 < 2 * Real.pi := by linarith
    have hexp_gt : (516 : ℝ) < Real.exp (2 * Real.pi) := by
      have h1 : Real.exp ((6 : ℕ) : ℝ) * Real.exp (28 / 100 : ℝ) < Real.exp (2 * Real.pi) := by
        rw [← Real.exp_add]
        exact Real.exp_lt_exp.mpr (by push_cast; linarith)
      have h6 : (271828 / 100000 : ℝ) ^ 6 < Real.exp ((6 : ℕ) : ℝ) := by
        rw [show ((6 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) * 1 by ring, Real.exp_natCast_mul]
        exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have h28 : (128 / 100 : ℝ) ≤ Real.exp (28 / 100 : ℝ) := by
        linarith [Real.add_one_le_exp (28 / 100 : ℝ)]
      have hmul : (271828 / 100000 : ℝ) ^ 6 * (128 / 100 : ℝ) < Real.exp ((6 : ℕ) : ℝ) * Real.exp (28 / 100 : ℝ) :=
        (mul_le_mul_of_nonneg_left h28 (by positivity)).trans_lt (mul_lt_mul_of_pos_right h6 (Real.exp_pos _))
      have hnum : (516 : ℝ) < (271828 / 100000 : ℝ) ^ 6 * (128 / 100 : ℝ) := by norm_num
      linarith
    have hpos : 0 < Real.exp (2 * Real.pi) := Real.exp_pos _
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg]
    have hmul : (5 / 4 : ℝ) ^ 4 * 200 < 1 * Real.exp (2 * Real.pi) := by norm_num at hexp_gt ⊢; linarith
    have hdiv := (div_lt_iff₀ hpos).mpr hmul
    have h1 : (5 / 4 : ℝ) ^ 4 * (Real.exp (2 * Real.pi))⁻¹ * 200 < 1 := by
      rw [div_eq_mul_inv] at hdiv
      linarith
    linarith

end YMMassGap.ShiftAnisotropicThermalToron
