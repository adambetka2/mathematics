import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import spectral_graphs.bollobas_erdos
import spectral_graphs.cycle_bound

open Finset Matrix SimpleGraph Real

namespace SpectralGraphs

section ScalarHelpers

/-- For `x ≥ 1`, `1 + x ≤ 2 ^ x`. -/
lemma one_add_le_two_rpow {x : ℝ} (hx : 1 ≤ x) : 1 + x ≤ (2 : ℝ) ^ x := by
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have ht : 0 ≤ x - 1 := by linarith
  have h2x : (2 : ℝ) ^ x = 2 * Real.exp ((x - 1) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * x = Real.log 2 + (x - 1) * Real.log 2 := by ring
    rw [this, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [h2x]
  have hexp := Real.add_one_le_exp ((x - 1) * Real.log 2)
  nlinarith

/-- For all `R ≥ 0`, `(188 / 100) * R ≤ 2 ^ R`. -/
lemma const_mul_le_two_rpow {R : ℝ} (hR : 0 ≤ R) : (188 / 100 : ℝ) * R ≤ (2 : ℝ) ^ R := by
  have hlog2 : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have he1 : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp := Real.exp_one_mul_le_exp (x := Real.log 2 * R)
  have hprod : (188 / 100 : ℝ) ≤ Real.exp 1 * Real.log 2 := by nlinarith
  nlinarith

/-- For all `R ≥ 0`, `R ≤ 2 ^ R`. -/
lemma self_le_two_rpow {R : ℝ} (hR : 0 ≤ R) : R ≤ (2 : ℝ) ^ R := by
  linarith [const_mul_le_two_rpow hR]

/-- For `R ≥ √3` and `x ≥ 19/15`, `R * (1 + x) ≤ (1 + x) ^ R`. -/
lemma case_B2_scalar {R x : ℝ} (hR : Real.sqrt 3 ≤ R) (hx : (19 / 15 : ℝ) ≤ x) :
    R * (1 + x) ≤ (1 + x) ^ R := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hR_pos : 0 < R := lt_of_lt_of_le hs3_pos hR
  have hx1_pos : 0 < 1 + x := by linarith
  have hlog2 : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog3_gt : 1.0986 < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog3_lt : Real.log 3 < 1.0987 := lt_trans Real.log_three_lt_d9 (by norm_num)
  -- Lower bound `log(1 + x) ≥ log(9/4) = 2 * (log 3 - log 2) > 0.8108`.
  have hlog1x : (0.8108 : ℝ) < Real.log (1 + x) := by
    have h94 : (9 / 4 : ℝ) ≤ 1 + x := by linarith
    have h1 : Real.log (9 / 4 : ℝ) ≤ Real.log (1 + x) := Real.log_le_log (by norm_num) h94
    have h2 : Real.log (9 / 4 : ℝ) = 2 * (Real.log 3 - Real.log 2) := by
      have : (9 / 4 : ℝ) = (3 : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    linarith
  -- Upper bound `log R ≤ log √3 + (R / √3 - 1)`.
  have hlogR : Real.log R ≤ Real.log 3 / 2 + R / Real.sqrt 3 - 1 := by
    have hdiv_pos : 0 < R / Real.sqrt 3 := div_pos hR_pos hs3_pos
    have h1 : Real.log R = Real.log (Real.sqrt 3) + Real.log (R / Real.sqrt 3) := by
      rw [← Real.log_mul hs3_pos.ne' hdiv_pos.ne', mul_div_cancel₀ _ hs3_pos.ne']
    have h2 := Real.log_le_sub_one_of_pos hdiv_pos
    have h3 : Real.log (Real.sqrt 3) = Real.log 3 / 2 := Real.log_sqrt (by norm_num)
    linarith
  -- Show `log R ≤ (R - 1) * log (1 + x)`.
  have hinv_s3 : (1 : ℝ) / Real.sqrt 3 < 0.578 := by
    rw [div_lt_iff₀ hs3_pos]; nlinarith
  have hlog_ineq : Real.log R ≤ (R - 1) * Real.log (1 + x) := by
    have hR_sub : 0 ≤ R - Real.sqrt 3 := by linarith
    have hR1_pos : 0 < R - 1 := by linarith
    have hlin : Real.log 3 / 2 + R / Real.sqrt 3 - 1 ≤ (R - 1) * 0.8108 := by
      have hdiv_eq : R / Real.sqrt 3 = 1 + (R - Real.sqrt 3) * (1 / Real.sqrt 3) := by
        field_simp; ring
      rw [hdiv_eq]
      nlinarith
    nlinarith
  -- Exponentiate: `R ≤ (1 + x) ^ (R - 1)`.
  have hR_le : R ≤ (1 + x) ^ (R - 1) := by
    rw [Real.rpow_def_of_pos hx1_pos]
    calc R = Real.exp (Real.log R) := (Real.exp_log hR_pos).symm
      _ ≤ Real.exp (Real.log (1 + x) * (R - 1)) := Real.exp_le_exp.mpr (by linarith)
  calc R * (1 + x)
      ≤ (1 + x) ^ (R - 1) * (1 + x) := mul_le_mul_of_nonneg_right hR_le hx1_pos.le
    _ = (1 + x) ^ (R - 1) * (1 + x) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (1 + x) ^ ((R - 1) + 1) := (Real.rpow_add hx1_pos _ _).symm
    _ = (1 + x) ^ R := by ring_nf

/-- For `R > 0` and `x ≥ 19/15`, `R * (1 + x) ≤ (2 + R) ^ x`. -/
lemma case_D_scalar {R x : ℝ} (hR : 1 ≤ R) (hx : (19 / 15 : ℝ) ≤ x) :
    R * (1 + x) ≤ (2 + R) ^ x := by
  have hR_pos : 0 < R := by linarith
  have h2R_pos : 0 < 2 + R := by linarith
  -- Step 1: Weighted AM-GM at `x0 = 19/15` gives `(19/2)^(4/19) * ((19/15)*R)^(15/19) ≤ 2 + R`.
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (4 / 19 : ℝ)) (w₂ := (15 / 19 : ℝ))
    (p₁ := (19 / 2 : ℝ)) (p₂ := (19 / 15 : ℝ) * R)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num)
  have hrhs_eq : (4 / 19 : ℝ) * (19 / 2) + (15 / 19) * ((19 / 15) * R) = 2 + R := by ring
  rw [hrhs_eq] at hamgm
  -- Raise both sides to the `19/15` power.
  have hpow : ((19 / 2 : ℝ) ^ (4 / 19 : ℝ) * ((19 / 15 : ℝ) * R) ^ (15 / 19 : ℝ)) ^ (19 / 15 : ℝ) ≤
      (2 + R) ^ (19 / 15 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hamgm (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 19 / 2),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (19 / 15 : ℝ) * R)] at hpow
  norm_num at hpow
  -- Show `(34/15) * R ≤ (19/2)^(4/15) * ((19/15) * R)`, i.e. `34 ≤ (19/2)^(4/15) * 19`.
  have hconst : (34 / 15 : ℝ) ≤ (19 / 2 : ℝ) ^ (4 / 15 : ℝ) * (19 / 15 : ℝ) := by
    have hnum : ((34 / 19 : ℝ) ^ (15 : ℕ)) ≤ (19 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
    have h1 : (34 / 19 : ℝ) ≤ (19 / 2 : ℝ) ^ (4 / 15 : ℝ) := by
      have h15 := Real.rpow_le_rpow (by positivity) hnum (by norm_num : (0 : ℝ) ≤ 1 / 15)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)] at h15
      norm_num at h15
      exact h15
    linarith
  have hbase : R * (34 / 15 : ℝ) ≤ (2 + R) ^ (19 / 15 : ℝ) := by
    calc R * (34 / 15 : ℝ)
        ≤ R * ((19 / 2 : ℝ) ^ (4 / 15 : ℝ) * (19 / 15 : ℝ)) :=
          mul_le_mul_of_nonneg_left hconst hR_pos.le
      _ = (19 / 2 : ℝ) ^ (4 / 15 : ℝ) * ((19 / 15 : ℝ) * R) := by ring
      _ ≤ (2 + R) ^ (19 / 15 : ℝ) := hpow
  -- Step 2: Growth in `x ≥ 19/15`: `(2 + R) ^ (x - 19/15) ≥ (1 + x) / (34 / 15)`.
  have hlog2R : (1 : ℝ) ≤ Real.log (2 + R) := by
    have h3 : (3 : ℝ) ≤ 2 + R := by linarith
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hgrow : (1 + x) / (34 / 15 : ℝ) ≤ (2 + R) ^ (x - 19 / 15) := by
    rw [Real.rpow_def_of_pos h2R_pos]
    have hexp := Real.add_one_le_exp (Real.log (2 + R) * (x - 19 / 15))
    have hdx : 0 ≤ x - 19 / 15 := by linarith
    nlinarith
  -- Multiply Step 1 and Step 2.
  calc R * (1 + x)
      = (R * (34 / 15 : ℝ)) * ((1 + x) / (34 / 15 : ℝ)) := by ring
    _ ≤ (2 + R) ^ (19 / 15 : ℝ) * (2 + R) ^ (x - 19 / 15) :=
        mul_le_mul hbase hgrow (by positivity) (by positivity)
    _ = (2 + R) ^ ((19 / 15 : ℝ) + (x - 19 / 15)) := (Real.rpow_add h2R_pos _ _).symm
    _ = (2 + R) ^ x := by ring_nf

end ScalarHelpers

section PrimaryInequalities

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Corpus ID `160534`**: `r ≤ 2 R √ρ`. -/
theorem corpus_160534 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ 2 * randicIndex G * Real.sqrt (spectralRadius G) := by
  have hcore := corpus_200454 G hconn hn
  have hR : 0 ≤ randicIndex G := le_trans (by norm_num) (one_le_randicIndex G hconn hn)
  have hx : 1 ≤ Real.sqrt (spectralRadius G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_spectralRadius G hconn hn)
  nlinarith

/-- **Corpus ID `201641`**: `r ≤ R (2 + √ρ)`. -/
theorem corpus_201641 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ randicIndex G * (2 + Real.sqrt (spectralRadius G)) := by
  have hcore := corpus_200454 G hconn hn
  have hR : 0 ≤ randicIndex G := le_trans (by norm_num) (one_le_randicIndex G hconn hn)
  nlinarith

/-- **Corpus ID `201661`**: `r ≤ R * 2 ^ √ρ`. -/
theorem corpus_201661 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ randicIndex G * (2 : ℝ) ^ Real.sqrt (spectralRadius G) := by
  have hcore := corpus_200454 G hconn hn
  have hR : 0 ≤ randicIndex G := le_trans (by norm_num) (one_le_randicIndex G hconn hn)
  have hx : 1 ≤ Real.sqrt (spectralRadius G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_spectralRadius G hconn hn)
  exact le_trans hcore (mul_le_mul_of_nonneg_left (one_add_le_two_rpow hx) hR)

/-- **Corpus ID `34473`**: `r ≤ R * 2 ^ ρ`. -/
theorem corpus_34473 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ randicIndex G * (2 : ℝ) ^ spectralRadius G := by
  have h4 := corpus_201661 G hconn hn
  have hR : 0 ≤ randicIndex G := le_trans (by norm_num) (one_le_randicIndex G hconn hn)
  have hρ : 1 ≤ spectralRadius G := one_le_spectralRadius G hconn hn
  have hx_le : Real.sqrt (spectralRadius G) ≤ spectralRadius G := by
    have hsq : Real.sqrt (spectralRadius G) ^ 2 = spectralRadius G := Real.sq_sqrt (by linarith)
    have hx : 1 ≤ Real.sqrt (spectralRadius G) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ
    nlinarith
  exact le_trans h4 (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx_le) hR)

/-- **Corpus ID `160526`**: `r ≤ 2 ^ (R + √ρ)`. -/
theorem corpus_160526 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ (2 : ℝ) ^ (randicIndex G + Real.sqrt (spectralRadius G)) := by
  have h4 := corpus_201661 G hconn hn
  have hR : 0 ≤ randicIndex G := le_trans (by norm_num) (one_le_randicIndex G hconn hn)
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact le_trans h4 (mul_le_mul_of_nonneg_right (self_le_two_rpow hR) (by positivity))

/-- **Corpus ID `234593`**: `r ≤ (2 R) ^ √ρ`. -/
theorem corpus_234593 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ (2 * randicIndex G) ^ Real.sqrt (spectralRadius G) := by
  have h4 := corpus_201661 G hconn hn
  have hR1 : 1 ≤ randicIndex G := one_le_randicIndex G hconn hn
  have hx : 1 ≤ Real.sqrt (spectralRadius G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_spectralRadius G hconn hn)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
  have hRpow : randicIndex G ≤ randicIndex G ^ Real.sqrt (spectralRadius G) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR1 hx
  calc (adjRank G : ℝ)
      ≤ randicIndex G * (2 : ℝ) ^ Real.sqrt (spectralRadius G) := h4
    _ ≤ randicIndex G ^ Real.sqrt (spectralRadius G) * (2 : ℝ) ^ Real.sqrt (spectralRadius G) :=
        mul_le_mul_of_nonneg_right hRpow (by positivity)
    _ = (2 : ℝ) ^ Real.sqrt (spectralRadius G) * randicIndex G ^ Real.sqrt (spectralRadius G) :=
        mul_comm _ _

/-- **Corpus ID `235128`**: `r ≤ √ρ * 2 ^ R`. -/
theorem corpus_235128 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ Real.sqrt (spectralRadius G) * (2 : ℝ) ^ randicIndex G := by
  have hR1 : 1 ≤ randicIndex G := one_le_randicIndex G hconn hn
  have hρ1 : 1 ≤ spectralRadius G := one_le_spectralRadius G hconn hn
  have hx1 : 1 ≤ Real.sqrt (spectralRadius G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ1
  -- Case split on `n ≤ 3` vs `n ≥ 4`.
  by_cases hn4 : 4 ≤ Fintype.card V
  · -- Case A for `n ≥ 4`: `2 ^ R ≥ 1.88 R ≥ (1 + 1/x) R`.
    have hcore := corpus_200454 G hconn hn
    have hx := nineteen_div_fifteen_le_sqrt_spectralRadius G hconn hn4
    have h2R := const_mul_le_two_rpow (by linarith : 0 ≤ randicIndex G)
    nlinarith
  · -- `n = 2` or `n = 3`.
    by_cases hr2 : adjRank G ≤ 2
    · have hr2' : (adjRank G : ℝ) ≤ 2 := by exact_mod_cast hr2
      have h2R : (2 : ℝ) ≤ (2 : ℝ) ^ randicIndex G := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hR1
      nlinarith
    · -- Must have `n = 3` and `G = K_3`.
      have hcard3 : Fintype.card V = 3 := by
        have hle : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
        omega
      rcases connected_card_three_cases G hconn hcard3 with ⟨hr_eq, _, _⟩ | ⟨hr_eq, hR_eq, hρ_ge⟩
      · omega
      · rw [hr_eq, hR_eq]
        have hx_ge : Real.sqrt 2 ≤ Real.sqrt (spectralRadius G) := Real.sqrt_le_sqrt hρ_ge
        have h2pow : Real.sqrt 2 * (2 : ℝ) ^ (3 / 2 : ℝ) = 4 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
        have hstep : Real.sqrt 2 * (2 : ℝ) ^ (3 / 2 : ℝ) ≤
            Real.sqrt (spectralRadius G) * (2 : ℝ) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hx_ge (by positivity)
        push_cast
        linarith

/-- **Corpus ID `160551`**: `r ≤ 2 ^ (R + log ρ)`. -/
theorem corpus_160551 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ (2 : ℝ) ^ (randicIndex G + Real.log (spectralRadius G)) := by
  have h8 := corpus_235128 G hconn hn
  have hρ1 : 1 ≤ spectralRadius G := one_le_spectralRadius G hconn hn
  have hx1 : 1 ≤ Real.sqrt (spectralRadius G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ1
  -- Show `√ρ ≤ 2 ^ (log ρ)` since `2 ^ (log ρ) = (√ρ) ^ (2 log 2) ≥ √ρ`.
  have hlog2 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2log : Real.sqrt (spectralRadius G) ≤ (2 : ℝ) ^ Real.log (spectralRadius G) := by
    have hρ_pos : 0 < spectralRadius G := by linarith
    have hx_pos : 0 < Real.sqrt (spectralRadius G) := Real.sqrt_pos.mpr hρ_pos
    have h1 : (2 : ℝ) ^ Real.log (spectralRadius G) =
        (Real.sqrt (spectralRadius G)) ^ (2 * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hx_pos, Real.log_sqrt hρ_pos.le]
      congr 1; ring
    rw [h1]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hlog2
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  calc (adjRank G : ℝ)
      ≤ Real.sqrt (spectralRadius G) * (2 : ℝ) ^ randicIndex G := h8
    _ ≤ (2 : ℝ) ^ Real.log (spectralRadius G) * (2 : ℝ) ^ randicIndex G :=
        mul_le_mul_of_nonneg_right h2log (by positivity)
    _ = (2 : ℝ) ^ randicIndex G * (2 : ℝ) ^ Real.log (spectralRadius G) := mul_comm _ _

/-- **Corpus ID `160544`**: `r ≤ 2 * R ^ √ρ`. -/
theorem corpus_160544 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ 2 * (randicIndex G) ^ Real.sqrt (spectralRadius G) := by
  have hR1 : 1 ≤ randicIndex G := one_le_randicIndex G hconn hn
  have hρ1 : 1 ≤ spectralRadius G := one_le_spectralRadius G hconn hn
  have hx1 : 1 ≤ Real.sqrt (spectralRadius G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ1
  by_cases hn4 : 4 ≤ Fintype.card V
  · -- Case B1 for `n ≥ 4`: `log R ≥ (log 3)/2 > 1/2`, so `R^(x - 1) ≥ 1 + (x - 1)/2 = (1 + x)/2`.
    have hcore := corpus_200454 G hconn hn
    have hRs3 := sqrt_three_le_randicIndex G hconn hn4
    have hR_pos : 0 < randicIndex G := by linarith
    have hlogR : (1 / 2 : ℝ) ≤ Real.log (randicIndex G) := by
      have h1 : Real.log (Real.sqrt 3) ≤ Real.log (randicIndex G) :=
        Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) hRs3
      rw [Real.log_sqrt (by norm_num)] at h1
      linarith [Real.log_three_gt_d9]
    have hRx1 : (1 + Real.sqrt (spectralRadius G)) / 2 ≤
        (randicIndex G) ^ (Real.sqrt (spectralRadius G) - 1) := by
      rw [Real.rpow_def_of_pos hR_pos]
      have hexp := Real.add_one_le_exp (Real.log (randicIndex G) * (Real.sqrt (spectralRadius G) - 1))
      have hdx : 0 ≤ Real.sqrt (spectralRadius G) - 1 := by linarith
      nlinarith
    have hmul : randicIndex G * (1 + Real.sqrt (spectralRadius G)) ≤
        2 * (randicIndex G) ^ Real.sqrt (spectralRadius G) := by
      have h1 : randicIndex G * ((1 + Real.sqrt (spectralRadius G)) / 2) ≤
          randicIndex G * (randicIndex G) ^ (Real.sqrt (spectralRadius G) - 1) :=
        mul_le_mul_of_nonneg_left hRx1 hR_pos.le
      have h2 : randicIndex G * (randicIndex G) ^ (Real.sqrt (spectralRadius G) - 1) =
          (randicIndex G) ^ Real.sqrt (spectralRadius G) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (randicIndex G)]
        rw [← Real.rpow_add hR_pos]; ring_nf
      linarith
    exact le_trans hcore hmul
  · by_cases hr2 : adjRank G ≤ 2
    · have hr2' : (adjRank G : ℝ) ≤ 2 := by exact_mod_cast hr2
      have h1 : (1 : ℝ) ≤ (randicIndex G) ^ Real.sqrt (spectralRadius G) :=
        Real.one_le_rpow hR1 (by linarith)
      linarith
    · have hcard3 : Fintype.card V = 3 := by
        have hle : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
        omega
      rcases connected_card_three_cases G hconn hcard3 with ⟨hr_eq, _, _⟩ | ⟨hr_eq, hR_eq, _⟩
      · omega
      · rw [hr_eq, hR_eq]
        have h1 : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ Real.sqrt (spectralRadius G) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hx1
        push_cast; linarith

/-- **Corpus ID `253880`**: `r ≤ (1 + √ρ) ^ R`. -/
theorem corpus_253880 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ (1 + Real.sqrt (spectralRadius G)) ^ randicIndex G := by
  have hR1 : 1 ≤ randicIndex G := one_le_randicIndex G hconn hn
  have hρ1 : 1 ≤ spectralRadius G := one_le_spectralRadius G hconn hn
  have hx1 : 1 ≤ Real.sqrt (spectralRadius G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ1
  by_cases hn4 : 4 ≤ Fintype.card V
  · exact le_trans (corpus_200454 G hconn hn)
      (case_B2_scalar (sqrt_three_le_randicIndex G hconn hn4)
        (nineteen_div_fifteen_le_sqrt_spectralRadius G hconn hn4))
  · by_cases hr2 : adjRank G ≤ 2
    · have hr2' : (adjRank G : ℝ) ≤ 2 := by exact_mod_cast hr2
      have h2le : (2 : ℝ) ≤ 1 + Real.sqrt (spectralRadius G) := by linarith
      have hpow : (2 : ℝ) ≤ (1 + Real.sqrt (spectralRadius G)) ^ randicIndex G := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (1 + Real.sqrt (spectralRadius G)) ^ (1 : ℝ) := by
                rw [Real.rpow_one, Real.rpow_one]; exact h2le
          _ ≤ (1 + Real.sqrt (spectralRadius G)) ^ randicIndex G :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hR1
      linarith
    · have hcard3 : Fintype.card V = 3 := by
        have hle : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
        omega
      rcases connected_card_three_cases G hconn hcard3 with ⟨hr_eq, _, _⟩ | ⟨hr_eq, hR_eq, hρ_ge⟩
      · omega
      · rw [hr_eq, hR_eq]
        have hx_ge : Real.sqrt 2 ≤ Real.sqrt (spectralRadius G) := Real.sqrt_le_sqrt hρ_ge
        have hbase : (1 + Real.sqrt 2) ≤ 1 + Real.sqrt (spectralRadius G) := by linarith
        have h3 : (3 : ℝ) ≤ (1 + Real.sqrt 2) ^ (3 / 2 : ℝ) := by
          have hs2 : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          have hcub : (9 : ℝ) ≤ (1 + Real.sqrt 2) ^ (3 : ℕ) := by
            calc (9 : ℝ) ≤ (2.41 : ℝ) ^ (3 : ℕ) := by norm_num
              _ ≤ (1 + Real.sqrt 2) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 3
          have hhalf := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 9) hcub (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hhalf
          norm_num at hhalf
          have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
            rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        have hmono := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 3 / 2)
        push_cast; linarith

/-- **Corpus ID `245156`**: `r ≤ 2 ^ (ρ * √R)`. -/
theorem corpus_245156 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ (2 : ℝ) ^ (spectralRadius G * Real.sqrt (randicIndex G)) := by
  have hR1 : 1 ≤ randicIndex G := one_le_randicIndex G hconn hn
  have hρ1 : 1 ≤ spectralRadius G := one_le_spectralRadius G hconn hn
  have hsR1 : 1 ≤ Real.sqrt (randicIndex G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hR1
  by_cases hn4 : 4 ≤ Fintype.card V
  · -- Case C for `n ≥ 4`: `2 ^ (x^2 √R) = (exp (a x^2 √R / 2))^2 ≥ (e a / 2)^2 x^4 R ≥ (1 + x) R`.
    have hcore := corpus_200454 G hconn hn
    set x := Real.sqrt (spectralRadius G)
    have hx : (19 / 15 : ℝ) ≤ x := nineteen_div_fifteen_le_sqrt_spectralRadius G hconn hn4
    have hx_sq : x ^ 2 = spectralRadius G := Real.sq_sqrt (by linarith)
    have hR_pos : 0 < randicIndex G := by linarith
    have hsR_sq : Real.sqrt (randicIndex G) ^ 2 = randicIndex G := Real.sq_sqrt hR_pos.le
    have hlog2 : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have he1 : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hu_nn : 0 ≤ Real.log 2 * x ^ 2 * Real.sqrt (randicIndex G) / 2 := by positivity
    have hexp_half := Real.exp_one_mul_le_exp (x := Real.log 2 * x ^ 2 * Real.sqrt (randicIndex G) / 2)
    have hpow2 : (2 : ℝ) ^ (spectralRadius G * Real.sqrt (randicIndex G)) =
        (Real.exp (Real.log 2 * x ^ 2 * Real.sqrt (randicIndex G) / 2)) ^ 2 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul, ← hx_sq]
      congr 1; push_cast; ring
    have hsq_bound : (Real.exp 1 * (Real.log 2 * x ^ 2 * Real.sqrt (randicIndex G) / 2)) ^ 2 ≤
        (2 : ℝ) ^ (spectralRadius G * Real.sqrt (randicIndex G)) := by
      rw [hpow2]
      exact pow_le_pow_left₀ (by positivity) hexp_half 2
    have hsimp : (Real.exp 1 * (Real.log 2 * x ^ 2 * Real.sqrt (randicIndex G) / 2)) ^ 2 =
        ((Real.exp 1 * Real.log 2 / 2) ^ 2 * x ^ 4) * randicIndex G := by
      calc (Real.exp 1 * (Real.log 2 * x ^ 2 * Real.sqrt (randicIndex G) / 2)) ^ 2
          = ((Real.exp 1 * Real.log 2 / 2) ^ 2 * x ^ 4) * Real.sqrt (randicIndex G) ^ 2 := by ring
        _ = ((Real.exp 1 * Real.log 2 / 2) ^ 2 * x ^ 4) * randicIndex G := by rw [hsR_sq]
    rw [hsimp] at hsq_bound
    have hc1 : (0.9419 : ℝ) ≤ Real.exp 1 * Real.log 2 / 2 := by nlinarith
    have hc_ge : (0.887 : ℝ) ≤ (Real.exp 1 * Real.log 2 / 2) ^ 2 := by nlinarith
    have hx3 : (19 / 15 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have hprod_ge : (1.8 : ℝ) ≤ (Real.exp 1 * Real.log 2 / 2) ^ 2 * x ^ 3 := by nlinarith
    have h1x : 1 + x ≤ (Real.exp 1 * Real.log 2 / 2) ^ 2 * x ^ 4 := by
      have hx4 : x ^ 4 = x ^ 3 * x := by ring
      rw [hx4]
      nlinarith
    have hfin : randicIndex G * (1 + x) ≤
        ((Real.exp 1 * Real.log 2 / 2) ^ 2 * x ^ 4) * randicIndex G := by nlinarith
    linarith
  · by_cases hr2 : adjRank G ≤ 2
    · have hr2' : (adjRank G : ℝ) ≤ 2 := by exact_mod_cast hr2
      have hexp1 : 1 ≤ spectralRadius G * Real.sqrt (randicIndex G) := by nlinarith
      have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (spectralRadius G * Real.sqrt (randicIndex G)) := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp1
      linarith
    · have hcard3 : Fintype.card V = 3 := by
        have hle : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
        omega
      rcases connected_card_three_cases G hconn hcard3 with ⟨hr_eq, _, _⟩ | ⟨hr_eq, hR_eq, hρ_ge⟩
      · omega
      · rw [hr_eq, hR_eq]
        have hsR : (1 : ℝ) ≤ Real.sqrt (3 / 2 : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hexp2 : (2 : ℝ) ≤ spectralRadius G * Real.sqrt (3 / 2 : ℝ) := by nlinarith
        have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (spectralRadius G * Real.sqrt (3 / 2 : ℝ)) := by
          have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp2
          rwa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at h
        push_cast; linarith

/-- **Corpus ID `234048`**: `r ≤ (2 + R) ^ √ρ`. -/
theorem corpus_234048 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ (2 + randicIndex G) ^ Real.sqrt (spectralRadius G) := by
  have hR1 : 1 ≤ randicIndex G := one_le_randicIndex G hconn hn
  have hρ1 : 1 ≤ spectralRadius G := one_le_spectralRadius G hconn hn
  have hx1 : 1 ≤ Real.sqrt (spectralRadius G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ1
  by_cases hn4 : 4 ≤ Fintype.card V
  · exact le_trans (corpus_200454 G hconn hn)
      (case_D_scalar hR1 (nineteen_div_fifteen_le_sqrt_spectralRadius G hconn hn4))
  · -- For `n ≤ 3`, `r ≤ n ≤ 3 ≤ 2 + R ≤ (2 + R) ^ √ρ`!
    have hr3 : (adjRank G : ℝ) ≤ 3 := by
      have hle : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
      have : adjRank G ≤ 3 := by omega
      exact_mod_cast this
    have hpow : (3 : ℝ) ≤ (2 + randicIndex G) ^ Real.sqrt (spectralRadius G) := by
      calc (3 : ℝ) ≤ 2 + randicIndex G := by linarith
        _ = (2 + randicIndex G) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (2 + randicIndex G) ^ Real.sqrt (spectralRadius G) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hx1
    linarith

end PrimaryInequalities

end SpectralGraphs
