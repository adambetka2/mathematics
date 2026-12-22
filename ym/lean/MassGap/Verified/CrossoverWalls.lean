module

public import MassGap.Quantum.SU2Harmonic
public import MassGap.Verified.SU2U1Separation
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Topology
open Set Real Filter Topology Finset
open YMMassGap SU2Separation

namespace YMMassGap.FrontierVerified

section BareWigner6jCeilings

private def besselSumQ7 (d N : ℕ) (β : ℚ) : ℚ :=
  ∑ n ∈ Finset.range N, (β / 2) ^ (d + 2 * n) / ((n.factorial : ℚ) * ((d + n).factorial : ℚ))

private lemma besselSum_cast_eq7 (d N : ℕ) (β : ℚ) :
    besselSum d N (β : ℝ) = (besselSumQ7 d N β : ℝ) := by
  unfold besselSum besselTerm besselSumQ7
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [add_comm d (2 * n), add_comm d n]

private lemma su2BesselI_bounds_le2 {d : ℕ} {βq : ℚ} (hβ0 : 0 ≤ βq) (hβ2 : βq ≤ 2) :
    (besselSumQ7 d 6 βq : ℝ) ≤ su2BesselI d (βq : ℝ) ∧
    su2BesselI d (βq : ℝ) ≤ (besselSumQ7 d 6 βq : ℝ) +
      2 * (((βq : ℝ) / 2) ^ (d + 12) / (((6 : ℕ).factorial : ℝ) * ((d + 6).factorial : ℝ))) := by
  have hβ0R : (0 : ℝ) ≤ (βq : ℝ) := by exact_mod_cast hβ0
  have hβ2R : (βq : ℝ) ≤ 2 := by exact_mod_cast hβ2
  have hrat : ((βq : ℝ) ^ 2) / (4 * ((6 + 1 : ℕ) : ℝ) * ((6 + d + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
    have hd1 : (7 : ℝ) ≤ ((6 + d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 7 ≤ 6 + d + 1 by omega)
    have hden : (196 : ℝ) ≤ 4 * ((6 + 1 : ℕ) : ℝ) * ((6 + d + 1 : ℕ) : ℝ) := by
      have h7 : ((6 + 1 : ℕ) : ℝ) = 7 := by norm_num
      rw [h7]; linarith
    have hsq : (βq : ℝ) ^ 2 ≤ 4 := by nlinarith
    calc (βq : ℝ) ^ 2 / (4 * ((6 + 1 : ℕ) : ℝ) * ((6 + d + 1 : ℕ) : ℝ))
        ≤ 4 / 196 := div_le_div₀ (by norm_num) hsq (by norm_num) hden
      _ ≤ 1 / 2 := by norm_num
  have hlo := su2BesselI_ge_besselSum d 6 hβ0R
  have hhi := su2BesselI_le_besselSum_add_two_term d 6 hβ0R hrat
  rw [besselSum_cast_eq7] at hlo hhi
  refine ⟨hlo, hhi.trans_eq ?_⟩
  unfold besselTerm
  have he1 : 2 * 6 + d = d + 12 := by omega
  have he2 : 6 + d = d + 6 := by omega
  rw [he1, he2]

private lemma besselQ7_150 :
    (1646 / 1000 : ℚ) < besselSumQ7 0 6 (3 / 2) ∧
    besselSumQ7 0 6 (3 / 2) +
      2 * (((3 / 2 : ℚ) / 2) ^ 12 / (((6 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) < 1648 / 1000 ∧
    (981 / 1000 : ℚ) < besselSumQ7 1 6 (3 / 2) ∧
    besselSumQ7 1 6 (3 / 2) +
      2 * (((3 / 2 : ℚ) / 2) ^ 13 / (((6 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 982 / 1000 ∧
    (337 / 1000 : ℚ) < besselSumQ7 2 6 (3 / 2) ∧
    besselSumQ7 2 6 (3 / 2) +
      2 * (((3 / 2 : ℚ) / 2) ^ 14 / (((6 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 339 / 1000 ∧
    (80 / 1000 : ℚ) < besselSumQ7 3 6 (3 / 2) ∧
    besselSumQ7 3 6 (3 / 2) +
      2 * (((3 / 2 : ℚ) / 2) ^ 15 / (((6 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 82 / 1000 := by
  norm_num [besselSumQ7, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ7_190 :
    (1447 / 1000 : ℚ) < besselSumQ7 1 6 (19 / 10) ∧
    besselSumQ7 1 6 (19 / 10) +
      2 * (((19 / 10 : ℚ) / 2) ^ 13 / (((6 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 1449 / 1000 ∧
    (602 / 1000 : ℚ) < besselSumQ7 2 6 (19 / 10) ∧
    besselSumQ7 2 6 (19 / 10) +
      2 * (((19 / 10 : ℚ) / 2) ^ 14 / (((6 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 604 / 1000 ∧
    (177 / 1000 : ℚ) < besselSumQ7 3 6 (19 / 10) ∧
    besselSumQ7 3 6 (19 / 10) +
      2 * (((19 / 10 : ℚ) / 2) ^ 15 / (((6 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 179 / 1000 := by
  norm_num [besselSumQ7, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ7_195 :
    (1517 / 1000 : ℚ) < besselSumQ7 1 6 (39 / 20) ∧
    besselSumQ7 1 6 (39 / 20) +
      2 * (((39 / 20 : ℚ) / 2) ^ 13 / (((6 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 1519 / 1000 ∧
    (644 / 1000 : ℚ) < besselSumQ7 2 6 (39 / 20) ∧
    besselSumQ7 2 6 (39 / 20) +
      2 * (((39 / 20 : ℚ) / 2) ^ 14 / (((6 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 646 / 1000 ∧
    (194 / 1000 : ℚ) < besselSumQ7 3 6 (39 / 20) ∧
    besselSumQ7 3 6 (39 / 20) +
      2 * (((39 / 20 : ℚ) / 2) ^ 15 / (((6 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 196 / 1000 := by
  norm_num [besselSumQ7, Finset.sum_range_succ, Nat.factorial]

theorem su2_bessel_enclosures_crossover :

    ((343 / 1000 : ℝ) < su2WilsonRatio (3 / 2) 1 ∧ su2WilsonRatio (3 / 2) 1 < 346 / 1000 ∧
      (81 / 1000 : ℝ) < su2WilsonRatio (3 / 2) 2 ∧ su2WilsonRatio (3 / 2) 2 < 84 / 1000 ∧
      (595 / 1000 : ℝ) < su2BesselI 1 (3 / 2) / su2BesselI 0 (3 / 2)) ∧

    ((415 / 1000 : ℝ) < su2WilsonRatio (19 / 10) 1 ∧ su2WilsonRatio (19 / 10) 1 < 418 / 1000 ∧
      (122 / 1000 : ℝ) < su2WilsonRatio (19 / 10) 2 ∧ su2WilsonRatio (19 / 10) 2 < 124 / 1000) ∧

    ((423 / 1000 : ℝ) < su2WilsonRatio (39 / 20) 1 ∧ su2WilsonRatio (39 / 20) 1 < 426 / 1000 ∧
      (127 / 1000 : ℝ) < su2WilsonRatio (39 / 20) 2 ∧ su2WilsonRatio (39 / 20) 2 < 130 / 1000) := by
  have cR : ∀ {a b : ℚ}, a < b → (a : ℝ) < (b : ℝ) := fun h => by exact_mod_cast h
  have hcast150 : ((3 / 2 : ℚ) : ℝ) = (3 / 2 : ℝ) := by norm_num
  have hcast190 : ((19 / 10 : ℚ) : ℝ) = (19 / 10 : ℝ) := by norm_num
  have hcast195 : ((39 / 20 : ℚ) : ℝ) = (39 / 20 : ℝ) := by norm_num
  have hrat_eq : ∀ (β : ℝ) (hβ : β ≠ 0) (m : ℕ),
      su2WilsonRatio β m = su2BesselI (m + 1) β / su2BesselI 1 β := fun β hβ m =>
    su2WilsonRatio_eq_besselI_div hβ m
  refine ⟨?_, ?_, ?_⟩
  ·
    rcases besselQ7_150 with ⟨q0l, q0h, q1l, q1h, q2l, q2h, q3l, q3h⟩
    have b0 := su2BesselI_bounds_le2 (d := 0) (βq := 3 / 2) (by norm_num) (by norm_num)
    have b1 := su2BesselI_bounds_le2 (d := 1) (βq := 3 / 2) (by norm_num) (by norm_num)
    have b2 := su2BesselI_bounds_le2 (d := 2) (βq := 3 / 2) (by norm_num) (by norm_num)
    have b3 := su2BesselI_bounds_le2 (d := 3) (βq := 3 / 2) (by norm_num) (by norm_num)
    rw [hcast150] at b0 b1 b2 b3
    have i0lo : (1646 / 1000 : ℝ) < su2BesselI 0 (3 / 2) := lt_of_lt_of_le (by simpa using cR q0l) b0.1
    have i0hi : su2BesselI 0 (3 / 2) < 1648 / 1000 := lt_of_le_of_lt b0.2 (by simpa using cR q0h)
    have i1lo : (981 / 1000 : ℝ) < su2BesselI 1 (3 / 2) := lt_of_lt_of_le (by simpa using cR q1l) b1.1
    have i1hi : su2BesselI 1 (3 / 2) < 982 / 1000 := lt_of_le_of_lt b1.2 (by simpa using cR q1h)
    have i2lo : (337 / 1000 : ℝ) < su2BesselI 2 (3 / 2) := lt_of_lt_of_le (by simpa using cR q2l) b2.1
    have i2hi : su2BesselI 2 (3 / 2) < 339 / 1000 := lt_of_le_of_lt b2.2 (by simpa using cR q2h)
    have i3lo : (80 / 1000 : ℝ) < su2BesselI 3 (3 / 2) := lt_of_lt_of_le (by simpa using cR q3l) b3.1
    have i3hi : su2BesselI 3 (3 / 2) < 82 / 1000 := lt_of_le_of_lt b3.2 (by simpa using cR q3h)
    have hI0p : 0 < su2BesselI 0 (3 / 2) := by linarith
    have hI1p : 0 < su2BesselI 1 (3 / 2) := by linarith
    rw [hrat_eq _ (by norm_num) 1, hrat_eq _ (by norm_num) 2]
    refine ⟨(lt_div_iff₀ hI1p).mpr (by nlinarith), (div_lt_iff₀ hI1p).mpr (by nlinarith),
            (lt_div_iff₀ hI1p).mpr (by nlinarith), (div_lt_iff₀ hI1p).mpr (by nlinarith),
            (lt_div_iff₀ hI0p).mpr (by nlinarith)⟩
  ·
    rcases besselQ7_190 with ⟨q1l, q1h, q2l, q2h, q3l, q3h⟩
    have b1 := su2BesselI_bounds_le2 (d := 1) (βq := 19 / 10) (by norm_num) (by norm_num)
    have b2 := su2BesselI_bounds_le2 (d := 2) (βq := 19 / 10) (by norm_num) (by norm_num)
    have b3 := su2BesselI_bounds_le2 (d := 3) (βq := 19 / 10) (by norm_num) (by norm_num)
    rw [hcast190] at b1 b2 b3
    have i1lo : (1447 / 1000 : ℝ) < su2BesselI 1 (19 / 10) := lt_of_lt_of_le (by simpa using cR q1l) b1.1
    have i1hi : su2BesselI 1 (19 / 10) < 1449 / 1000 := lt_of_le_of_lt b1.2 (by simpa using cR q1h)
    have i2lo : (602 / 1000 : ℝ) < su2BesselI 2 (19 / 10) := lt_of_lt_of_le (by simpa using cR q2l) b2.1
    have i2hi : su2BesselI 2 (19 / 10) < 604 / 1000 := lt_of_le_of_lt b2.2 (by simpa using cR q2h)
    have i3lo : (177 / 1000 : ℝ) < su2BesselI 3 (19 / 10) := lt_of_lt_of_le (by simpa using cR q3l) b3.1
    have i3hi : su2BesselI 3 (19 / 10) < 179 / 1000 := lt_of_le_of_lt b3.2 (by simpa using cR q3h)
    have hI1p : 0 < su2BesselI 1 (19 / 10) := by linarith
    rw [hrat_eq _ (by norm_num) 1, hrat_eq _ (by norm_num) 2]
    refine ⟨(lt_div_iff₀ hI1p).mpr (by nlinarith), (div_lt_iff₀ hI1p).mpr (by nlinarith),
            (lt_div_iff₀ hI1p).mpr (by nlinarith), (div_lt_iff₀ hI1p).mpr (by nlinarith)⟩
  ·
    rcases besselQ7_195 with ⟨q1l, q1h, q2l, q2h, q3l, q3h⟩
    have b1 := su2BesselI_bounds_le2 (d := 1) (βq := 39 / 20) (by norm_num) (by norm_num)
    have b2 := su2BesselI_bounds_le2 (d := 2) (βq := 39 / 20) (by norm_num) (by norm_num)
    have b3 := su2BesselI_bounds_le2 (d := 3) (βq := 39 / 20) (by norm_num) (by norm_num)
    rw [hcast195] at b1 b2 b3
    have i1lo : (1517 / 1000 : ℝ) < su2BesselI 1 (39 / 20) := lt_of_lt_of_le (by simpa using cR q1l) b1.1
    have i1hi : su2BesselI 1 (39 / 20) < 1519 / 1000 := lt_of_le_of_lt b1.2 (by simpa using cR q1h)
    have i2lo : (644 / 1000 : ℝ) < su2BesselI 2 (39 / 20) := lt_of_lt_of_le (by simpa using cR q2l) b2.1
    have i2hi : su2BesselI 2 (39 / 20) < 646 / 1000 := lt_of_le_of_lt b2.2 (by simpa using cR q2h)
    have i3lo : (194 / 1000 : ℝ) < su2BesselI 3 (39 / 20) := lt_of_lt_of_le (by simpa using cR q3l) b3.1
    have i3hi : su2BesselI 3 (39 / 20) < 196 / 1000 := lt_of_le_of_lt b3.2 (by simpa using cR q3h)
    have hI1p : 0 < su2BesselI 1 (39 / 20) := by linarith
    rw [hrat_eq _ (by norm_num) 1, hrat_eq _ (by norm_num) 2]
    refine ⟨(lt_div_iff₀ hI1p).mpr (by nlinarith), (div_lt_iff₀ hI1p).mpr (by nlinarith),
            (lt_div_iff₀ hI1p).mpr (by nlinarith), (div_lt_iff₀ hI1p).mpr (by nlinarith)⟩

theorem iso_k4_survives_past_roughening_195 :

    (let u1 := su2WilsonRatio (39 / 20) 1
     let u2 := su2WilsonRatio (39 / 20) 2
     let b4 : ℝ := 40 / 33
     let w1 : ℝ := (33 / 20) * u1
     let w2 : ℝ := (43 / 20) * u2
     b4 * w1 = 2 * u1 ∧
     (b4 / 36) * k4EvalR true 2 0 0 0 0 0 [0, 1, 2, 3] false 0 w1 w2 < 99 / 100 ∧
     (b4 ^ 3 / 36) * k4EvalR true 2 2 0 2 0 0 [0, 1, 2, 3] false 0 w1 w2 < 99 / 100) ∧

    ((4 : ℝ) < 12 * (su2BesselI 1 (3 / 2) / su2BesselI 0 (3 / 2)) ^ 2) ∧

    (∀ c4 : ℝ, 0 < c4 →
      let u1 := su2WilsonRatio (3 / 2) 1
      let b4 : ℝ := 2 / c4
      let w1 : ℝ := c4 * u1
      ∀ w2 : ℝ, 0 ≤ w2 →
        (1 : ℝ) < max (b4 * k4EvalR false 2 0 0 0 0 0 [0, 1, 2, 3] false 0 w1 w2)
                      (b4 ^ 3 * k4EvalR false 2 2 0 2 0 0 [0, 1, 2, 3] false 0 w1 w2)) := by
  have henc := su2_bessel_enclosures_crossover
  have hpoly := k4_fin3_poly_cert
  refine ⟨?_, ?_, ?_⟩
  ·
    dsimp only
    set u1 := su2WilsonRatio (39 / 20) 1
    set u2 := su2WilsonRatio (39 / 20) 2
    have hu1_pos : 0 < u1 := by linarith [henc.2.2.1]
    have hu1_hi : u1 < 426 / 1000 := henc.2.2.2.1
    have hu2_pos : 0 < u2 := by linarith [henc.2.2.2.2.1]
    have hu2_hi : u2 < 130 / 1000 := henc.2.2.2.2.2
    have hw1_nn : 0 ≤ (33 / 20 : ℝ) * u1 := by positivity
    have hw1_hi : (33 / 20 : ℝ) * u1 ≤ 7029 / 10000 := by linarith
    have hw2_nn : 0 ≤ (43 / 20 : ℝ) * u2 := by positivity
    have hw2_hi : (43 / 20 : ℝ) * u2 ≤ 2795 / 10000 := by linarith
    refine ⟨by ring, ?_, ?_⟩
    · have hd1 := hpoly.2.2.2.1 0 ((33 / 20) * u1) ((43 / 20) * u2)
      simp only [Fin.val_zero] at hd1
      rw [hd1]
      simp only [d1Ex36, evalPoly2R]
      set x : ℝ := (33 / 20 : ℝ) * u1
      set y : ℝ := (43 / 20 : ℝ) * u2
      have hx2 : x ^ 2 ≤ (7029 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hw1_nn hw1_hi 2
      have hx3 : x ^ 3 ≤ (7029 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hw1_nn hw1_hi 3
      have hy2 : y ^ 2 ≤ (2795 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hw2_nn hw2_hi 2
      have hy3 : y ^ 3 ≤ (2795 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hw2_nn hw2_hi 3
      have hxy1 : x ^ 2 * y ^ 2 ≤ (7029 / 10000 : ℝ) ^ 2 * (2795 / 10000 : ℝ) ^ 2 :=
        mul_le_mul hx2 hy2 (by positivity) (by positivity)
      have hxy2 : x ^ 2 * y ^ 3 ≤ (7029 / 10000 : ℝ) ^ 2 * (2795 / 10000 : ℝ) ^ 3 :=
        mul_le_mul hx2 hy3 (by positivity) (by positivity)
      have hxy3 : x ^ 3 * y ≤ (7029 / 10000 : ℝ) ^ 3 * (2795 / 10000 : ℝ) :=
        mul_le_mul hx3 hw2_hi hw2_nn (by positivity)
      have hxy4 : x ^ 3 * y ^ 2 ≤ (7029 / 10000 : ℝ) ^ 3 * (2795 / 10000 : ℝ) ^ 2 :=
        mul_le_mul hx3 hy2 (by positivity) (by positivity)
      norm_num at hx2 hx3 hy2 hy3 hxy1 hxy2 hxy3 hxy4 ⊢
      linarith
    · have hd3 := hpoly.2.2.2.2.1 0 ((33 / 20) * u1) ((43 / 20) * u2)
      simp only [Fin.val_zero] at hd3
      rw [hd3]
      simp only [d3Ex36, evalPoly2R]
      set y : ℝ := (43 / 20 : ℝ) * u2
      have hy2 : y ^ 2 ≤ (2795 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hw2_nn hw2_hi 2
      have hy3 : y ^ 3 ≤ (2795 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hw2_nn hw2_hi 3
      norm_num at hy2 hy3 ⊢
      linarith
  ·
    have h := henc.1.2.2.2.2
    nlinarith
  ·
    intro c4 hc4
    dsimp only
    intro w2 hw2
    have hab1 := hpoly.2.2.2.2.2.2.1 0 (c4 * su2WilsonRatio (3 / 2) 1) w2
    have hab3 := hpoly.2.2.2.2.2.2.2 0 (c4 * su2WilsonRatio (3 / 2) 1) w2
    simp only [Fin.val_zero] at hab1 hab3
    rw [hab1, hab3]
    simp only [d1Ab1, d3Ab1, evalPoly2R]
    set u1 := su2WilsonRatio (3 / 2) 1
    have hu1 : (343 / 1000 : ℝ) < u1 := henc.1.1
    have hw1_nn : 0 ≤ c4 * u1 := by positivity

    by_cases hlt : c4 < 2
    · apply lt_max_of_lt_right
      have hb4_gt1 : (1 : ℝ) < 2 / c4 := (one_lt_div hc4).mpr hlt
      have hb4_cube : (1 : ℝ) < (2 / c4) ^ 3 := one_lt_pow₀ hb4_gt1 (by norm_num)
      have hpoly_ge1 : (1 : ℝ) ≤ (1 : ℕ) * (c4 * u1) ^ 0 * w2 ^ 0 +
          ((3 : ℕ) * (c4 * u1) ^ 0 * w2 ^ 2 + ((1 : ℕ) * (c4 * u1) ^ 0 * w2 ^ 3 + 0)) := by
        have hp2 : 0 ≤ w2 ^ 2 := sq_nonneg w2
        have hp3 : 0 ≤ w2 ^ 3 := pow_nonneg hw2 3
        push_cast; simp only [pow_zero, mul_one, one_mul, add_zero]; linarith
      have hmul_ge : (2 / c4) ^ 3 * 1 ≤ (2 / c4) ^ 3 *
          ((1 : ℕ) * (c4 * u1) ^ 0 * w2 ^ 0 +
            ((3 : ℕ) * (c4 * u1) ^ 0 * w2 ^ 2 + ((1 : ℕ) * (c4 * u1) ^ 0 * w2 ^ 3 + 0))) :=
        mul_le_mul_of_nonneg_left hpoly_ge1 (by positivity)
      linarith
    · push Not at hlt
      apply lt_max_of_lt_left
      have hterm1 : 2 * (c4 * u1) ^ 2 + 2 * (c4 * u1) ^ 3 ≤
          (2 : ℕ) * (c4 * u1) ^ 2 * w2 ^ 0 +
            ((6 : ℕ) * (c4 * u1) ^ 2 * w2 ^ 2 +
              ((2 : ℕ) * (c4 * u1) ^ 2 * w2 ^ 3 +
                ((2 : ℕ) * (c4 * u1) ^ 3 * w2 ^ 0 +
                  ((4 : ℕ) * (c4 * u1) ^ 3 * w2 ^ 1 +
                    ((2 : ℕ) * (c4 * u1) ^ 3 * w2 ^ 2 + 0))))) := by
        have hp1 : 0 ≤ (c4 * u1) ^ 2 * w2 ^ 2 := by positivity
        have hp2 : 0 ≤ (c4 * u1) ^ 2 * w2 ^ 3 := by positivity
        have hp3 : 0 ≤ (c4 * u1) ^ 3 * w2 ^ 1 := by positivity
        have hp4 : 0 ≤ (c4 * u1) ^ 3 * w2 ^ 2 := by positivity
        push_cast; simp only [pow_zero, mul_one, add_zero]; linarith
      have hmul : (2 / c4) * (2 * (c4 * u1) ^ 2 + 2 * (c4 * u1) ^ 3) =
          4 * c4 * u1 ^ 2 + 4 * c4 ^ 2 * u1 ^ 3 := by field_simp [hc4.ne']; ring
      have hlo : (1 : ℝ) < 4 * c4 * u1 ^ 2 + 4 * c4 ^ 2 * u1 ^ 3 := by
        have hu2 : (343 / 1000 : ℝ) ^ 2 < u1 ^ 2 := by nlinarith
        have hu3 : (343 / 1000 : ℝ) ^ 3 < u1 ^ 3 := by nlinarith
        have hc2 : (4 : ℝ) ≤ c4 ^ 2 := by nlinarith
        nlinarith
      have hpos : 0 < 2 / c4 := by positivity
      have hmul_le := mul_le_mul_of_nonneg_left hterm1 hpos.le
      rw [hmul] at hmul_le
      exact hlo.trans_le hmul_le

end BareWigner6jCeilings

section S3HeatKernelAntipodalConcavity

def chebyshevUDeriv : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 2
  | m + 2, x => 2 * chebyshevU (m + 1) x + 2 * x * chebyshevUDeriv (m + 1) x - chebyshevUDeriv m x

private lemma chebyshevU_hasDerivAt : ∀ (m : ℕ) (x : ℝ),
    HasDerivAt (chebyshevU m) (chebyshevUDeriv m x) x
  | 0, x => by
    have : chebyshevU 0 = fun _ => (1 : ℝ) := funext fun _ => rfl
    rw [this]; exact hasDerivAt_const x 1
  | 1, x => by
    have : chebyshevU 1 = fun y => 2 * y := funext fun _ => rfl
    rw [this]; simpa [chebyshevUDeriv] using (hasDerivAt_id x).const_mul (2 : ℝ)
  | m + 2, x => by
    have h1 := chebyshevU_hasDerivAt (m + 1) x
    have h0 := chebyshevU_hasDerivAt m x
    have h2 : HasDerivAt (fun y => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hmul := h2.mul h1
    have htot := hmul.sub h0
    have hfun : (fun y => 2 * y) * chebyshevU (m + 1) - chebyshevU m = chebyshevU (m + 2) :=
      funext fun y => rfl
    rw [hfun] at htot
    simpa [chebyshevUDeriv, mul_comm, mul_assoc] using htot

private lemma chebyshevUDeriv_continuous : ∀ m : ℕ, Continuous (chebyshevUDeriv m)
  | 0 => continuous_const
  | 1 => continuous_const
  | m + 2 =>
    ((continuous_const.mul (chebyshevU_continuous (m + 1))).add
      ((continuous_const.mul continuous_id).mul (chebyshevUDeriv_continuous (m + 1)))).sub
      (chebyshevUDeriv_continuous m)

private lemma chebyshevU_neg_one (m : ℕ) : chebyshevU m (-1) = (-1 : ℝ) ^ m * ((m : ℝ) + 1) := by
  rw [chebyshevU_neg, chebyshevU_one]

private lemma chebyshevUDeriv_neg_one : ∀ m : ℕ,
    chebyshevUDeriv m (-1) = (-1 : ℝ) ^ (m + 1) * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 3
  | 0 => by simp [chebyshevUDeriv]
  | 1 => by simp [chebyshevUDeriv]; norm_num
  | m + 2 => by
    have h1 := chebyshevUDeriv_neg_one (m + 1)
    have h0 := chebyshevUDeriv_neg_one m
    simp only [chebyshevUDeriv, chebyshevU_neg_one, h1, h0]
    push_cast
    rw [show (-1 : ℝ) ^ (m + 1 + 1 + 1) = (-1 : ℝ) ^ (m + 1) by
      rw [pow_succ, pow_succ]; ring]
    rw [show (-1 : ℝ) ^ (m + 1 + 1) = -((-1 : ℝ) ^ (m + 1)) by rw [pow_succ]; ring]
    ring

private lemma chebyshevU_growth_bounds : ∀ (m : ℕ) {x : ℝ}, |x| ≤ 5 / 4 →
    |chebyshevU m x| ≤ (3 : ℝ) ^ m ∧ |chebyshevUDeriv m x| ≤ (5 : ℝ) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hx
    match m with
    | 0 => simp [chebyshevU, chebyshevUDeriv]
    | 1 =>
      simp only [chebyshevU, chebyshevUDeriv, pow_one]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact ⟨by linarith, by norm_num⟩
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega) hx
      have hk0 := ih k (by omega) hx
      have hU : |chebyshevU (k + 2) x| ≤ (3 : ℝ) ^ (k + 2) := by
        simp only [chebyshevU]
        have h1 : |2 * x * chebyshevU (k + 1) x - chebyshevU k x| ≤
            |2 * x * chebyshevU (k + 1) x| + |chebyshevU k x| := abs_sub _ _
        have h2 : |2 * x * chebyshevU (k + 1) x| = 2 * |x| * |chebyshevU (k + 1) x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h3 : 2 * |x| * |chebyshevU (k + 1) x| ≤ (5 / 2) * (3 : ℝ) ^ (k + 1) := by
          have := mul_le_mul (show 2 * |x| ≤ 5 / 2 by linarith) hk1.1 (abs_nonneg _) (by norm_num)
          linarith
        have hpow3 : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := pow_succ' 3 k
        have hpow3' : (3 : ℝ) ^ (k + 2) = 9 * (3 : ℝ) ^ k := by rw [pow_succ', pow_succ']; ring
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k]
      have hD : |chebyshevUDeriv (k + 2) x| ≤ (5 : ℝ) ^ (k + 2) := by
        simp only [chebyshevUDeriv]
        have h1 : |2 * chebyshevU (k + 1) x + 2 * x * chebyshevUDeriv (k + 1) x - chebyshevUDeriv k x| ≤
            |2 * chebyshevU (k + 1) x| + |2 * x * chebyshevUDeriv (k + 1) x| + |chebyshevUDeriv k x| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have h2 : |2 * chebyshevU (k + 1) x| ≤ 2 * (3 : ℝ) ^ (k + 1) := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [hk1.1]
        have h35 : (3 : ℝ) ^ (k + 1) ≤ (5 : ℝ) ^ (k + 1) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) (k + 1)
        have h3 : |2 * x * chebyshevUDeriv (k + 1) x| ≤ (5 / 2) * (5 : ℝ) ^ (k + 1) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have := mul_le_mul (show 2 * |x| ≤ 5 / 2 by linarith) hk1.2 (abs_nonneg _) (by norm_num)
          linarith
        have hpow5 : (5 : ℝ) ^ (k + 1) = 5 * (5 : ℝ) ^ k := pow_succ' 5 k
        have hpow5' : (5 : ℝ) ^ (k + 2) = 25 * (5 : ℝ) ^ k := by rw [pow_succ', pow_succ']; ring
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) k]
      exact ⟨hU, hD⟩

private lemma summable_su2HeatDerivBound {g2 t : ℝ} (hg : 0 < g2) (ht : 0 < t) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) * (5 : ℝ) ^ m) := by
  set c : ℝ := g2 * t / 8
  have hc : 0 < c := by positivity

  obtain ⟨M, hM⟩ := exists_nat_gt ((Real.log 10 + 1) / c)
  have hdom : Summable (fun m : ℕ => ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) := by
    have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hs1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have hs0 := summable_pow_mul_geometric_of_norm_lt_one 0 hnorm
    have heq : (fun m : ℕ => ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) =
        fun m : ℕ => (m : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m + (m : ℝ) ^ 0 * (1 / 2 : ℝ) ^ m := by
      funext m; ring
    rw [heq]; exact hs1.add hs0
  rw [← summable_nat_add_iff M] at hdom ⊢
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
  set m : ℕ := k + M
  have hm_ge : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show M ≤ k + M by omega)
  have hcm : Real.log 10 ≤ c * (m : ℝ) := by
    have h1 : Real.log 10 + 1 < (M : ℝ) * c := (div_lt_iff₀ hc).mp hM
    nlinarith
  have hexp_le : -(g2 / 2) * su2Casimir m * t ≤ -(Real.log 10) * (m : ℝ) := by
    unfold su2Casimir
    have h1 : -(g2 / 2) * ((m : ℝ) * ((m : ℝ) + 2) / 4) * t =
        -(c * (m : ℝ)) * (m : ℝ) - 2 * c * (m : ℝ) := by dsimp only [c]; ring
    rw [h1]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have h5_le : Real.exp (-(g2 / 2) * su2Casimir m * t) * (5 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m := by
    calc Real.exp (-(g2 / 2) * su2Casimir m * t) * (5 : ℝ) ^ m
        ≤ Real.exp (-(Real.log 10) * (m : ℝ)) * (5 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = (Real.exp (-Real.log 10)) ^ m * (5 : ℝ) ^ m := by
          rw [mul_comm (-(Real.log 10)), Real.exp_natCast_mul]
      _ = (1 / 10 : ℝ) ^ m * (5 : ℝ) ^ m := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10), one_div]
      _ = (1 / 2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  calc ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) * (5 : ℝ) ^ m
      = ((m : ℝ) + 1) * (Real.exp (-(g2 / 2) * su2Casimir m * t) * (5 : ℝ) ^ m) := by ring
    _ ≤ ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left h5_le (by positivity)

def su2HeatKernelDeriv (g2 t x : ℝ) : ℝ :=
  ∑' m : ℕ, ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) * chebyshevUDeriv m x

theorem su2HeatKernel_antipodal_second_deriv {g2 t : ℝ} (hg : 0 < g2) (ht : 0 < t)
    (hKpos : 0 < su2HeatKernel g2 t (-1)) :
    (∀ x ∈ Set.Ioo (-5 / 4 : ℝ) (5 / 4),
      HasDerivAt (su2HeatKernel g2 t) (su2HeatKernelDeriv g2 t x) x) ∧
    HasDerivAt (fun θ => -Real.log (su2HeatKernel g2 t (Real.cos θ))) 0 Real.pi ∧
    HasDerivAt (deriv (fun θ => -Real.log (su2HeatKernel g2 t (Real.cos θ))))
      (-(su2HeatKernelDeriv g2 t (-1) / su2HeatKernel g2 t (-1))) Real.pi := by
  have hu : Summable (fun m : ℕ =>
      ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) * (5 : ℝ) ^ m) :=
    summable_su2HeatDerivBound hg ht
  have hKderiv : ∀ x ∈ Set.Ioo (-5 / 4 : ℝ) (5 / 4),
      HasDerivAt (su2HeatKernel g2 t) (su2HeatKernelDeriv g2 t x) x := by
    intro x hx
    unfold su2HeatKernel su2HeatKernelDeriv
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun m y => su2HeatTerm g2 t y m)
      (g' := fun m y => ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) * chebyshevUDeriv m y)
      hu isOpen_Ioo isPreconnected_Ioo
      (fun m y _ => ?_) (fun m y hy => ?_)
      (show (0 : ℝ) ∈ Set.Ioo (-5 / 4 : ℝ) (5 / 4) by norm_num)
      (su2HeatKernel_summable hg ht (by norm_num : |(0 : ℝ)| ≤ 1)) hx
    · exact (chebyshevU_hasDerivAt m y).const_mul _
    · have habs : |y| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (chebyshevU_growth_bounds m habs).2 (by positivity)
  have hKcont : ContinuousAt (su2HeatKernel g2 t) (-1) :=
    (hKderiv (-1) (by norm_num)).continuousAt
  have hK'cont : ContinuousAt (su2HeatKernelDeriv g2 t) (-1) := by
    have hco : ContinuousOn (su2HeatKernelDeriv g2 t) (Set.Ioo (-5 / 4 : ℝ) (5 / 4)) := by
      unfold su2HeatKernelDeriv
      refine continuousOn_tsum (fun m => (continuous_const.mul (chebyshevUDeriv_continuous m)).continuousOn)
        hu fun m y hy => ?_
      have habs : |y| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (chebyshevU_growth_bounds m habs).2 (by positivity)
    exact hco.continuousAt (isOpen_Ioo.mem_nhds (by norm_num))

  let V : ℝ → ℝ := fun θ => -Real.log (su2HeatKernel g2 t (Real.cos θ))
  let F : ℝ → ℝ := fun θ => su2HeatKernelDeriv g2 t (Real.cos θ) / su2HeatKernel g2 t (Real.cos θ)
  have hKcont_pi : ContinuousAt (su2HeatKernel g2 t) (Real.cos Real.pi) := by
    rwa [Real.cos_pi]
  have hK'cont_pi : ContinuousAt (su2HeatKernelDeriv g2 t) (Real.cos Real.pi) := by
    rwa [Real.cos_pi]
  have hV_deriv_near : ∀ᶠ θ in 𝓝 Real.pi, HasDerivAt V (F θ * Real.sin θ) θ := by
    have hK_near : ∀ᶠ θ in 𝓝 Real.pi, 0 < su2HeatKernel g2 t (Real.cos θ) := by
      have hc : ContinuousAt (fun θ => su2HeatKernel g2 t (Real.cos θ)) Real.pi :=
        hKcont_pi.comp Real.continuous_cos.continuousAt
      exact hc.eventually (isOpen_Ioi.mem_nhds (by simpa [Real.cos_pi] using hKpos))
    filter_upwards [hK_near] with θ hpos
    have hcos_mem : Real.cos θ ∈ Set.Ioo (-5 / 4 : ℝ) (5 / 4) := by
      have := Real.neg_one_le_cos θ
      have := Real.cos_le_one θ
      exact ⟨by linarith, by linarith⟩
    have h1 : HasDerivAt (fun r => su2HeatKernel g2 t (Real.cos r))
        (su2HeatKernelDeriv g2 t (Real.cos θ) * (-Real.sin θ)) θ :=
      (hKderiv (Real.cos θ) hcos_mem).comp θ (Real.hasDerivAt_cos θ)
    have h2 : HasDerivAt (fun r => Real.log (su2HeatKernel g2 t (Real.cos r)))
        ((su2HeatKernelDeriv g2 t (Real.cos θ) * (-Real.sin θ)) / su2HeatKernel g2 t (Real.cos θ)) θ :=
      h1.log hpos.ne'
    have h3 := h2.neg
    have heq : -((su2HeatKernelDeriv g2 t (Real.cos θ) * -Real.sin θ) / su2HeatKernel g2 t (Real.cos θ)) =
        F θ * Real.sin θ := by dsimp only [F]; ring
    rwa [heq] at h3
  have hV_pi : HasDerivAt V 0 Real.pi := by
    have h := hV_deriv_near.self_of_nhds
    simpa [Real.sin_pi] using h

  have hF_cont : ContinuousAt F Real.pi := by
    have hnum : ContinuousAt (fun θ => su2HeatKernelDeriv g2 t (Real.cos θ)) Real.pi :=
      hK'cont_pi.comp Real.continuous_cos.continuousAt
    have hden : ContinuousAt (fun θ => su2HeatKernel g2 t (Real.cos θ)) Real.pi :=
      hKcont_pi.comp Real.continuous_cos.continuousAt
    exact hnum.div hden (by simpa [Real.cos_pi] using hKpos.ne')
  have hprod_deriv : HasDerivAt (fun θ => F θ * Real.sin θ) (-F Real.pi) Real.pi := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsin := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin Real.pi)
    rw [Real.cos_pi] at hsin
    have hF_t : Tendsto (fun h : ℝ => F (Real.pi + h)) (𝓝[≠] 0) (𝓝 (F Real.pi)) := by
      have hadd0 : Tendsto (fun h : ℝ => Real.pi + h) (𝓝 0) (𝓝 (Real.pi + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at hadd0
      exact hF_cont.tendsto.comp (hadd0.mono_left nhdsWithin_le_nhds)
    have hmul := hF_t.mul hsin
    rw [mul_neg_one] at hmul
    refine hmul.congr' (Eventually.of_forall fun h => ?_)
    simp [Real.sin_pi, smul_eq_mul]; ring
  have hderiv_eq : deriv V =ᶠ[𝓝 Real.pi] fun θ => F θ * Real.sin θ :=
    hV_deriv_near.mono fun _ h => h.deriv
  have hV_second : HasDerivAt (deriv V) (-F Real.pi) Real.pi :=
    hprod_deriv.congr_of_eventuallyEq hderiv_eq
  refine ⟨hKderiv, hV_pi, ?_⟩
  dsimp only [F] at hV_second
  rwa [Real.cos_pi] at hV_second

private lemma exp_25_17_bounds :
    (229 / 1000 : ℝ) < Real.exp (-(25 / 17 : ℝ)) ∧ Real.exp (-(25 / 17 : ℝ)) < 231 / 1000 := by
  have hb := Real.exp_bound (x := (25 / 34 : ℝ)) (n := 7) (by norm_num) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 7, (25 / 34 : ℝ) ^ m / (m.factorial : ℝ) =
      (∑ m ∈ Finset.range 7, ((25 / 34 : ℚ) ^ m / (m.factorial : ℚ)) : ℝ) := by
    push_cast; rfl
  have hq : (20855 / 10000 : ℚ) < ∑ m ∈ Finset.range 7, (25 / 34 : ℚ) ^ m / (m.factorial : ℚ) ∧
      ∑ m ∈ Finset.range 7, (25 / 34 : ℚ) ^ m / (m.factorial : ℚ) < 20865 / 10000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have herr : |(25 / 34 : ℝ)| ^ 7 * (((7 : ℕ) + 1 : ℕ) / ((7 : ℕ).factorial * (7 : ℕ) : ℝ)) < 1 / 10000 := by
    norm_num [Nat.factorial]
  have he1 : (2085 / 1000 : ℝ) < Real.exp (25 / 34) ∧ Real.exp (25 / 34) < 2087 / 1000 := by
    have hql : (20855 / 10000 : ℝ) < ∑ m ∈ Finset.range 7, (25 / 34 : ℝ) ^ m / (m.factorial : ℝ) := by
      rw [hsum]; have h : ((20855 / 10000 : ℚ) : ℝ) < ((∑ m ∈ Finset.range 7, (25 / 34 : ℚ) ^ m / (m.factorial : ℚ)) : ℝ) := by exact_mod_cast hq.1
      simpa using h
    have hqh : ∑ m ∈ Finset.range 7, (25 / 34 : ℝ) ^ m / (m.factorial : ℝ) < 20865 / 10000 := by
      rw [hsum]; have h : ((∑ m ∈ Finset.range 7, (25 / 34 : ℚ) ^ m / (m.factorial : ℚ)) : ℝ) < ((20865 / 10000 : ℚ) : ℝ) := by exact_mod_cast hq.2
      simpa using h
    rw [abs_le] at hb
    exact ⟨by linarith, by linarith⟩
  have hsq : Real.exp (25 / 17) = Real.exp (25 / 34) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hlo : (4347 / 1000 : ℝ) < Real.exp (25 / 17) := by rw [hsq]; nlinarith
  have hhi : Real.exp (25 / 17) < 4356 / 1000 := by rw [hsq]; nlinarith
  rw [Real.exp_neg, inv_eq_one_div]
  have hp : 0 < Real.exp (25 / 17) := Real.exp_pos _
  exact ⟨(lt_div_iff₀ hp).mpr (by nlinarith), (div_lt_iff₀ hp).mpr (by nlinarith)⟩

private lemma exp_200_51_bounds :
    (19 / 1000 : ℝ) < Real.exp (-(200 / 51 : ℝ)) ∧ Real.exp (-(200 / 51 : ℝ)) < 21 / 1000 := by
  have hb := Real.exp_bound (x := (50 / 51 : ℝ)) (n := 7) (by norm_num) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 7, (50 / 51 : ℝ) ^ m / (m.factorial : ℝ) =
      (∑ m ∈ Finset.range 7, ((50 / 51 : ℚ) ^ m / (m.factorial : ℚ)) : ℝ) := by
    push_cast; rfl
  have hq : (2665 / 1000 : ℚ) < ∑ m ∈ Finset.range 7, (50 / 51 : ℚ) ^ m / (m.factorial : ℚ) ∧
      ∑ m ∈ Finset.range 7, (50 / 51 : ℚ) ^ m / (m.factorial : ℚ) < 2666 / 1000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have herr : |(50 / 51 : ℝ)| ^ 7 * (((7 : ℕ) + 1 : ℕ) / ((7 : ℕ).factorial * (7 : ℕ) : ℝ)) < 1 / 1000 := by
    norm_num [Nat.factorial]
  have he1 : (266 / 100 : ℝ) < Real.exp (50 / 51) ∧ Real.exp (50 / 51) < 267 / 100 := by
    have hql : (2665 / 1000 : ℝ) < ∑ m ∈ Finset.range 7, (50 / 51 : ℝ) ^ m / (m.factorial : ℝ) := by
      rw [hsum]; have h : ((2665 / 1000 : ℚ) : ℝ) < ((∑ m ∈ Finset.range 7, (50 / 51 : ℚ) ^ m / (m.factorial : ℚ)) : ℝ) := by exact_mod_cast hq.1
      simpa using h
    have hqh : ∑ m ∈ Finset.range 7, (50 / 51 : ℝ) ^ m / (m.factorial : ℝ) < 2666 / 1000 := by
      rw [hsum]; have h : ((∑ m ∈ Finset.range 7, (50 / 51 : ℚ) ^ m / (m.factorial : ℚ)) : ℝ) < ((2666 / 1000 : ℚ) : ℝ) := by exact_mod_cast hq.2
      simpa using h
    rw [abs_le] at hb
    exact ⟨by linarith, by linarith⟩
  have hpow4 : Real.exp (200 / 51) = (Real.exp (50 / 51) ^ 2) ^ 2 := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2lo : (266 / 100 : ℝ) ^ 2 < Real.exp (50 / 51) ^ 2 := by nlinarith
  have h2hi : Real.exp (50 / 51) ^ 2 < (267 / 100 : ℝ) ^ 2 := by nlinarith
  have hlo : (50 : ℝ) < Real.exp (200 / 51) := by rw [hpow4]; nlinarith
  have hhi : Real.exp (200 / 51) < 51 := by rw [hpow4]; nlinarith
  rw [Real.exp_neg, inv_eq_one_div]
  have hp : 0 < Real.exp (200 / 51) := Real.exp_pos _
  exact ⟨(lt_div_iff₀ hp).mpr (by nlinarith), (div_lt_iff₀ hp).mpr (by nlinarith)⟩

theorem su2HeatKernel_antipodal_concavity_102 :
    (22 / 100 : ℝ) < su2HeatKernel 8 (25 / 51) (-1) ∧
    su2HeatKernel 8 (25 / 51) (-1) < 28 / 100 ∧
    (43 / 100 : ℝ) < su2HeatKernelDeriv 8 (25 / 51) (-1) ∧
    HasDerivAt (deriv (fun θ => -Real.log (su2HeatKernel 8 (25 / 51) (Real.cos θ))))
      (-(su2HeatKernelDeriv 8 (25 / 51) (-1) / su2HeatKernel 8 (25 / 51) (-1))) Real.pi ∧
    -(su2HeatKernelDeriv 8 (25 / 51) (-1) / su2HeatKernel 8 (25 / 51) (-1)) < -(51 / 50 : ℝ) := by
  have he3 := exp_25_17_bounds
  have he8 := exp_200_51_bounds

  have hexp_eq : ∀ m : ℕ, -(8 / 2 : ℝ) * su2Casimir m * (25 / 51) = -((m : ℝ) * ((m : ℝ) + 2) * (25 / 51)) := by
    intro m; unfold su2Casimir; ring
  have he15_lo : (6 / 10000 : ℝ) < Real.exp (-(15 * (25 / 51 : ℝ))) := by
    have h15 : -(15 * (25 / 51 : ℝ)) = (5 : ℕ) * (-(25 / 17 : ℝ)) := by norm_num
    rw [h15, Real.exp_natCast_mul]
    have h5 : (229 / 1000 : ℝ) ^ 5 < Real.exp (-(25 / 17 : ℝ)) ^ 5 :=
      pow_lt_pow_left₀ he3.1 (by norm_num) (by norm_num)
    linarith [show (6 / 10000 : ℝ) < (229 / 1000 : ℝ) ^ 5 by norm_num]
  have he15_hi : Real.exp (-(15 * (25 / 51 : ℝ))) < 7 / 10000 := by
    have h15 : -(15 * (25 / 51 : ℝ)) = (5 : ℕ) * (-(25 / 17 : ℝ)) := by norm_num
    rw [h15, Real.exp_natCast_mul]
    have h5 : Real.exp (-(25 / 17 : ℝ)) ^ 5 < (231 / 1000 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ he3.2 (Real.exp_pos _).le (by norm_num)
    linarith [show (231 / 1000 : ℝ) ^ 5 < 7 / 10000 by norm_num]

  have hge6 : ∀ m : ℕ, 4 ≤ m → Real.exp (-(8 / 2 : ℝ) * su2Casimir m * (25 / 51)) ≤ (1 / 18 : ℝ) ^ m := by
    intro m hm
    rw [hexp_eq]
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h6 : -((m : ℝ) * ((m : ℝ) + 2) * (25 / 51)) ≤ (m : ℝ) * (2 * (-(25 / 17 : ℝ))) := by nlinarith
    have h2 : Real.exp (2 * (-(25 / 17 : ℝ))) ≤ 1 / 18 := by
      have hsq : Real.exp (2 * (-(25 / 17 : ℝ))) = Real.exp (-(25 / 17 : ℝ)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]; nlinarith [he3.2, Real.exp_pos (-(25 / 17 : ℝ))]
    calc Real.exp (-((m : ℝ) * ((m : ℝ) + 2) * (25 / 51)))
        ≤ Real.exp ((m : ℝ) * (2 * (-(25 / 17 : ℝ)))) := Real.exp_le_exp.mpr h6
      _ = Real.exp (2 * (-(25 / 17 : ℝ))) ^ m := by rw [Real.exp_natCast_mul]
      _ ≤ (1 / 18 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h2 m

  have hpow4_3 : ∀ k : ℕ, (((k + 4 : ℕ) : ℝ) + 1) ^ 4 ≤ 625 * (3 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ r ih =>
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hstep : (((r + 1 + 4 : ℕ) : ℝ) + 1) ≤ (6 / 5 : ℝ) * (((r + 4 : ℕ) : ℝ) + 1) := by
        push_cast; linarith
      have hstep4 : (((r + 1 + 4 : ℕ) : ℝ) + 1) ^ 4 ≤
          ((6 / 5 : ℝ) * (((r + 4 : ℕ) : ℝ) + 1)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hstep 4
      rw [mul_pow] at hstep4
      have h65 : (6 / 5 : ℝ) ^ 4 ≤ 3 := by norm_num
      have h3p : (3 : ℝ) ^ (r + 1) = 3 * (3 : ℝ) ^ r := pow_succ' 3 r
      rw [h3p]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ ((r + 4 : ℕ) : ℝ) + 1) 4]
  have htail_geom : ∑' k : ℕ, (625 / 104976 : ℝ) * (1 / 6 : ℝ) ^ k = 625 / 87480 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsum_geom : Summable (fun k : ℕ => (625 / 104976 : ℝ) * (1 / 6 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

  have hK_sum : Summable (su2HeatTerm 8 (25 / 51) (-1)) :=
    su2HeatKernel_summable (by norm_num) (by norm_num) (by norm_num)
  have hK_split := hK_sum.sum_add_tsum_nat_add 4
  have hK_tail_abs : |∑' k : ℕ, su2HeatTerm 8 (25 / 51) (-1) (k + 4)| ≤ 1 / 100 := by
    have hle : ∀ k : ℕ, ‖su2HeatTerm 8 (25 / 51) (-1) (k + 4)‖ ≤ (625 / 104976 : ℝ) * (1 / 6 : ℝ) ^ k := by
      intro k
      rw [Real.norm_eq_abs]
      unfold su2HeatTerm
      rw [chebyshevU_neg_one, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((k + 4 : ℕ) : ℝ) + 1),
        abs_of_nonneg (Real.exp_pos _).le]
      have h1 := hge6 (k + 4) (by omega)
      have h2 : (((k + 4 : ℕ) : ℝ) + 1) ^ 2 ≤ (((k + 4 : ℕ) : ℝ) + 1) ^ 4 := by
        have hg1 : (1 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (k + 4)]
        have hsq1 : (1 : ℝ) ≤ (((k + 4 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (((k + 4 : ℕ) : ℝ) + 1)]
      have hpow18 : (1 / 18 : ℝ) ^ (k + 4) = (1 / 104976 : ℝ) * (1 / 18 : ℝ) ^ k := by
        rw [pow_add]; norm_num; ring
      have hprod : (((k + 4 : ℕ) : ℝ) + 1) ^ 4 * (1 / 18 : ℝ) ^ (k + 4) ≤
          (625 / 104976 : ℝ) * (1 / 6 : ℝ) ^ k := by
        rw [hpow18]
        calc (((k + 4 : ℕ) : ℝ) + 1) ^ 4 * ((1 / 104976 : ℝ) * (1 / 18 : ℝ) ^ k)
            ≤ (625 * (3 : ℝ) ^ k) * ((1 / 104976 : ℝ) * (1 / 18 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right (hpow4_3 k) (by positivity)
          _ = (625 / 104976 : ℝ) * ((3 : ℝ) * (1 / 18 : ℝ)) ^ k := by rw [mul_pow]; ring
          _ = (625 / 104976 : ℝ) * (1 / 6 : ℝ) ^ k := by norm_num
      have hstep : (((k + 4 : ℕ) : ℝ) + 1) * Real.exp (-(8 / 2 : ℝ) * su2Casimir (k + 4) * (25 / 51)) *
          (((k + 4 : ℕ) : ℝ) + 1) ≤ (((k + 4 : ℕ) : ℝ) + 1) ^ 4 * (1 / 18 : ℝ) ^ (k + 4) := by
        have hsq_eq : (((k + 4 : ℕ) : ℝ) + 1) * Real.exp (-(8 / 2 : ℝ) * su2Casimir (k + 4) * (25 / 51)) *
            (((k + 4 : ℕ) : ℝ) + 1) =
            (((k + 4 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-(8 / 2 : ℝ) * su2Casimir (k + 4) * (25 / 51)) := by ring
        rw [hsq_eq]
        exact mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
      exact hstep.trans hprod
    have hnorm := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_geom)
    rw [Real.norm_eq_abs] at hnorm
    have hsum_le : ∑' k : ℕ, ‖su2HeatTerm 8 (25 / 51) (-1) (k + 4)‖ ≤
        ∑' k : ℕ, (625 / 104976 : ℝ) * (1 / 6 : ℝ) ^ k :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_geom).tsum_le_tsum hle hsum_geom
    linarith [hnorm.trans hsum_le, htail_geom]

  have hK_head : ∑ m ∈ Finset.range 4, su2HeatTerm 8 (25 / 51) (-1) m =
      1 - 4 * Real.exp (-(25 / 17 : ℝ)) + 9 * Real.exp (-(200 / 51 : ℝ)) -
        16 * Real.exp (-(15 * (25 / 51 : ℝ))) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, su2HeatTerm,
      chebyshevU_neg_one, su2Casimir]
    norm_num; ring
  have hK_lo : (22 / 100 : ℝ) < su2HeatKernel 8 (25 / 51) (-1) := by
    change (22 / 100 : ℝ) < ∑' m, su2HeatTerm 8 (25 / 51) (-1) m
    rw [← hK_split, hK_head]
    rw [abs_le] at hK_tail_abs
    linarith [he3.2, he8.1, he15_hi]
  have hK_hi : su2HeatKernel 8 (25 / 51) (-1) < 28 / 100 := by
    change (∑' m, su2HeatTerm 8 (25 / 51) (-1) m) < 28 / 100
    rw [← hK_split, hK_head]
    rw [abs_le] at hK_tail_abs
    linarith [he3.1, he8.2, he15_lo]

  let fd : ℕ → ℝ := fun m => ((m : ℝ) + 1) * Real.exp (-(8 / 2 : ℝ) * su2Casimir m * (25 / 51)) * chebyshevUDeriv m (-1)
  have hfd_sum : Summable fd := by
    refine Summable.of_norm_bounded (summable_su2HeatDerivBound (g2 := 8) (t := 25 / 51) (by norm_num) (by norm_num)) fun m => ?_
    dsimp only [fd]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (chebyshevU_growth_bounds m (by norm_num : |(-1 : ℝ)| ≤ 5 / 4)).2 (by positivity)
  have hD_split := hfd_sum.sum_add_tsum_nat_add 4
  have hD_tail_abs : |∑' k : ℕ, fd (k + 4)| ≤ 1 / 100 := by
    have hle : ∀ k : ℕ, ‖fd (k + 4)‖ ≤ (625 / 104976 : ℝ) * (1 / 6 : ℝ) ^ k := by
      intro k
      rw [Real.norm_eq_abs]
      dsimp only [fd]
      rw [chebyshevUDeriv_neg_one]
      have habs_d : |(-1 : ℝ) ^ (k + 4 + 1) * ((k + 4 : ℕ) : ℝ) * (((k + 4 : ℕ) : ℝ) + 1) *
          (((k + 4 : ℕ) : ℝ) + 2) / 3| =
          ((k + 4 : ℕ) : ℝ) * (((k + 4 : ℕ) : ℝ) + 1) * (((k + 4 : ℕ) : ℝ) + 2) / 3 := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      rw [abs_mul, abs_of_nonneg (by positivity), habs_d]
      have hpoly_le : (((k + 4 : ℕ) : ℝ) + 1) *
          (((k + 4 : ℕ) : ℝ) * (((k + 4 : ℕ) : ℝ) + 1) * (((k + 4 : ℕ) : ℝ) + 2) / 3) ≤
          (((k + 4 : ℕ) : ℝ) + 1) ^ 4 := by
        set u : ℝ := ((k + 4 : ℕ) : ℝ) + 1
        have hu : 1 ≤ u := by dsimp only [u]; linarith [Nat.cast_nonneg (α := ℝ) (k + 4)]
        have heq : ((k + 4 : ℕ) : ℝ) = u - 1 := by dsimp only [u]; ring
        have heq2 : ((k + 4 : ℕ) : ℝ) + 2 = u + 1 := by dsimp only [u]; ring
        rw [heq2, heq]
        nlinarith [sq_nonneg u]
      have h1 := hge6 (k + 4) (by omega)
      have hpow18 : (1 / 18 : ℝ) ^ (k + 4) = (1 / 104976 : ℝ) * (1 / 18 : ℝ) ^ k := by
        rw [pow_add]; norm_num; ring
      have hprod : (((k + 4 : ℕ) : ℝ) + 1) ^ 4 * (1 / 18 : ℝ) ^ (k + 4) ≤
          (625 / 104976 : ℝ) * (1 / 6 : ℝ) ^ k := by
        rw [hpow18]
        calc (((k + 4 : ℕ) : ℝ) + 1) ^ 4 * ((1 / 104976 : ℝ) * (1 / 18 : ℝ) ^ k)
            ≤ (625 * (3 : ℝ) ^ k) * ((1 / 104976 : ℝ) * (1 / 18 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right (hpow4_3 k) (by positivity)
          _ = (625 / 104976 : ℝ) * ((3 : ℝ) * (1 / 18 : ℝ)) ^ k := by rw [mul_pow]; ring
          _ = (625 / 104976 : ℝ) * (1 / 6 : ℝ) ^ k := by norm_num
      have hrearr : (((k + 4 : ℕ) : ℝ) + 1) * Real.exp (-(8 / 2 : ℝ) * su2Casimir (k + 4) * (25 / 51)) *
          (((k + 4 : ℕ) : ℝ) * (((k + 4 : ℕ) : ℝ) + 1) * (((k + 4 : ℕ) : ℝ) + 2) / 3) =
          ((((k + 4 : ℕ) : ℝ) + 1) *
            (((k + 4 : ℕ) : ℝ) * (((k + 4 : ℕ) : ℝ) + 1) * (((k + 4 : ℕ) : ℝ) + 2) / 3)) *
          Real.exp (-(8 / 2 : ℝ) * su2Casimir (k + 4) * (25 / 51)) := by ring
      rw [hrearr]
      exact (mul_le_mul hpoly_le h1 (Real.exp_pos _).le (by positivity)).trans hprod
    have hnorm := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_geom)
    rw [Real.norm_eq_abs] at hnorm
    have hsum_le : ∑' k : ℕ, ‖fd (k + 4)‖ ≤ ∑' k : ℕ, (625 / 104976 : ℝ) * (1 / 6 : ℝ) ^ k :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_geom).tsum_le_tsum hle hsum_geom
    linarith [hnorm.trans hsum_le, htail_geom]
  have hD_head : ∑ m ∈ Finset.range 4, fd m =
      4 * Real.exp (-(25 / 17 : ℝ)) - 24 * Real.exp (-(200 / 51 : ℝ)) +
        80 * Real.exp (-(15 * (25 / 51 : ℝ))) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, fd,
      chebyshevUDeriv_neg_one, su2Casimir]
    norm_num; ring
  have hD_lo : (43 / 100 : ℝ) < su2HeatKernelDeriv 8 (25 / 51) (-1) := by
    change (43 / 100 : ℝ) < ∑' m, fd m
    rw [← hD_split, hD_head]
    rw [abs_le] at hD_tail_abs
    linarith [he3.1, he8.2, he15_lo]
  have hKpos : 0 < su2HeatKernel 8 (25 / 51) (-1) := by linarith
  have hsec := (su2HeatKernel_antipodal_second_deriv (g2 := 8) (t := 25 / 51)
    (by norm_num) (by norm_num) hKpos).2.2
  have hratio : (51 / 50 : ℝ) < su2HeatKernelDeriv 8 (25 / 51) (-1) / su2HeatKernel 8 (25 / 51) (-1) :=
    (lt_div_iff₀ hKpos).mpr (by nlinarith)
  exact ⟨hK_lo, hK_hi, hD_lo, hsec, by linarith⟩

end S3HeatKernelAntipodalConcavity

section MaxwellStarAndSpanningTreeBlockDS

def starLap8 (i j : Fin 8) : ℚ :=
  if i = j then 6
  else if i.val / 2 = j.val / 2 then 0
  else -1

def starPinverse8 (i j : Fin 8) : ℚ :=
  if i = j then 25 / 192
  else if i.val / 2 = j.val / 2 then -7 / 192
  else -3 / 192

def starPlaqCov (i₁ j₁ i₂ j₂ : Fin 8) : ℚ :=
  starPinverse8 i₁ i₂ - starPinverse8 i₁ j₂ - starPinverse8 j₁ i₂ + starPinverse8 j₁ j₂

theorem free_maxwell_7link_star_35_24 :
    (∀ i j : Fin 8, (∑ k : Fin 8, starLap8 i k * starPinverse8 k j) = (if i = j then 1 else 0) - 1 / 8) ∧
    (∀ i : Fin 8, (∑ j : Fin 8, starPinverse8 i j) = 0) ∧
    starPlaqCov 0 2 0 3 = 1 / 8 ∧
    starPlaqCov 0 2 0 4 = 7 / 48 ∧
    starPlaqCov 0 2 1 3 = -1 / 24 ∧
    (2 * |starPlaqCov 0 2 0 3| + 8 * |starPlaqCov 0 2 0 4| + |starPlaqCov 0 2 1 3| = 35 / 24) ∧
    ((1 : ℚ) < 35 / 24) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_eight, starLap8, starPinverse8]
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_eight, starPinverse8]
  · norm_num [starPlaqCov, starPinverse8]
  · norm_num [starPlaqCov, starPinverse8]
  · norm_num [starPlaqCov, starPinverse8]
  · norm_num [starPlaqCov, starPinverse8]

def block2H (i j : Fin 7) : ℚ :=
  if i = j then 6
  else if i.val ≠ 0 ∧ j.val ≠ 0 ∧ (i.val + 1) / 2 = (j.val + 1) / 2 then 0
  else -1

def block2HInv (i j : Fin 7) : ℚ :=
  if i.val = 0 ∧ j.val = 0 then 1 / 3
  else if i.val = 0 ∨ j.val = 0 then 1 / 6
  else if i = j then 7 / 24
  else if (i.val + 1) / 2 = (j.val + 1) / 2 then 1 / 8
  else 7 / 48

def block2DSRowSum (i : Fin 7) : ℚ :=

  (∑ k : Fin 7, if k.val = 0 then 0 else 2 * |block2HInv i k|) +

  (∑ k : Fin 7, if k.val = 0 then 0 else 2 * |block2HInv i 0 - block2HInv i k|) +

  (∑ k : Fin 7, ∑ l : Fin 7,
    if 0 < k.val ∧ k.val < l.val ∧ (k.val + 1) / 2 ≠ (l.val + 1) / 2 then
      2 * |block2HInv i k - block2HInv i l|
    else 0)

theorem block2_spanning_tree_gaussian_ds_exact :
    (∀ i j : Fin 7, (∑ k : Fin 7, block2H i k * block2HInv k j) = if i = j then 1 else 0) ∧
    block2DSRowSum 0 = 4 ∧
    (∀ i : Fin 7, i ≠ 0 → block2DSRowSum i = 23 / 6) ∧
    ((∑ i : Fin 7, block2DSRowSum i) / 7 = 27 / 7) ∧
    ((-25 / 32 : ℚ) < -71 / 144 ∧ (-71 / 144 : ℚ) < -7 / 48 ∧ (-7 / 48 : ℚ) < 0) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_seven, block2H, block2HInv]
  · norm_num [block2DSRowSum, Fin.sum_univ_seven, block2HInv]
  · intro i hi; fin_cases i
    · exact absurd rfl hi
    all_goals norm_num [block2DSRowSum, Fin.sum_univ_seven, block2HInv]
  · norm_num [block2DSRowSum, Fin.sum_univ_seven, block2HInv]

abbrev BlockSite (b : ℕ) := Fin 4 → Fin (b + 1)

def isIntSite {b : ℕ} (x : BlockSite b) : Prop :=
  ∀ μ : Fin 4, 1 ≤ (x μ).val ∧ (x μ).val < b

instance decidableIsIntSite {b : ℕ} : DecidablePred (isIntSite (b := b)) := fun x => by
  unfold isIntSite; infer_instance

abbrev BlockLink (b : ℕ) := { p : BlockSite b × Fin 4 // (p.1 p.2).val < b }

def linkEnd {b : ℕ} (e : BlockLink b) : BlockSite b :=
  Function.update e.1.1 e.1.2 ⟨(e.1.1 e.1.2).val + 1, by have := e.2; omega⟩

def isIntLink {b : ℕ} (e : BlockLink b) : Prop :=
  isIntSite e.1.1 ∨ isIntSite (linkEnd e)

instance decidableIsIntLink {b : ℕ} : DecidablePred (isIntLink (b := b)) := fun e => by
  unfold isIntLink; infer_instance

def isTreeLink {b : ℕ} (e : BlockLink b) : Prop :=
  e.1.2 = 0 ∧ isIntSite (linkEnd e)

def isDynLink {b : ℕ} (e : BlockLink b) : Prop :=
  isIntLink e ∧ ¬ isTreeLink e

def isCenterDynLink {b : ℕ} (e : BlockLink b) : Prop :=
  isIntSite e.1.1 ∧ isIntSite (linkEnd e) ∧ ¬ isTreeLink e

def isBdryLink {b : ℕ} (e : BlockLink b) : Prop :=
  ¬ isIntLink e

def blockGrad {b : ℕ} (φ : BlockSite b → ℝ) (e : BlockLink b) : ℝ :=
  φ (linkEnd e) - φ e.1.1

theorem block_b_spanning_tree_gaussian_ds_ge_b :

    ((3 - 1) ^ 4 = 16 ∧
      (3 - 1) ^ 4 = 16 ∧
      4 * 3 * (3 - 1) ^ 3 - (3 - 1) ^ 4 = 80 ∧
      3 * (3 - 2) * (3 - 1) ^ 3 = 24 ∧
      6 * 3 ^ 2 * (3 - 1) ^ 2 = 216 ∧
      4 * 3 * (3 * 2) * (3 - 1) ^ 2 = 288 ∧
      (31 / 5 : ℚ) > 1) ∧

    (∀ (b : ℕ), 2 ≤ b →
      ∀ (J : BlockLink b → BlockLink b → ℝ),
        (∀ (φ : BlockSite b → ℝ),
          (∀ t : BlockLink b, isTreeLink t → blockGrad φ t = 0) →
          ∀ e : BlockLink b, isDynLink e →
            blockGrad φ e = ∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f),
              J e f * blockGrad φ f) →
        (∃ eStar : BlockLink b, isDynLink eStar ∧
          (b : ℝ) ≤ ∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f), |J eStar f|) ∧
        (3 ≤ b → ∃ eCtr : BlockLink b, isCenterDynLink eCtr ∧
          (1 : ℝ) ≤ ∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f), |J eCtr f|)) := by
  refine ⟨by norm_num, fun b hb J hJ => ?_⟩
  constructor
  ·
    let φ₁ : BlockSite b → ℝ := fun x => if isIntSite x then 0 else ((x 0).val : ℝ)

    have htree : ∀ t : BlockLink b, isTreeLink t → blockGrad φ₁ t = 0 := by
      rintro ⟨⟨x, μ⟩, hlt⟩ ⟨hμ0, hend⟩
      dsimp only at hμ0
      subst hμ0
      unfold blockGrad; dsimp only [φ₁]
      simp only [hend, ↓reduceIte]
      by_cases hstart : isIntSite x
      · simp only [hstart, ↓reduceIte, sub_self]
      · simp only [hstart, ↓reduceIte]
        have ht0 : (x 0).val = 0 := by
          have hother : ∀ ν : Fin 4, ν ≠ 0 → 1 ≤ (x ν).val ∧ (x ν).val < b := by
            intro ν hν
            have h := hend ν
            have hsame : linkEnd ⟨(x, 0), hlt⟩ ν = x ν := by
              unfold linkEnd; simp [Function.update_of_ne hν]
            rwa [hsame] at h
          by_contra hne0
          apply hstart
          intro ν
          by_cases hν : ν = 0
          · subst hν; exact ⟨by omega, hlt⟩
          · exact hother ν hν
        simp [ht0]

    have hbdry : ∀ f : BlockLink b, ¬ isIntLink f → |blockGrad φ₁ f| ≤ 1 := by
      rintro ⟨⟨x, μ⟩, hlt⟩ hf
      unfold isIntLink at hf; push Not at hf
      unfold blockGrad; dsimp only [φ₁]
      simp only [hf.1, hf.2, ↓reduceIte]
      by_cases hμ : μ = 0
      · subst hμ
        have hend0 : (linkEnd ⟨(x, 0), hlt⟩ 0).val = (x 0).val + 1 := by
          unfold linkEnd; simp
        rw [hend0]; push_cast; norm_num
      · have hend0 : linkEnd ⟨(x, μ), hlt⟩ 0 = x 0 := by
          unfold linkEnd; simp [Function.update_of_ne (Ne.symm hμ)]
        rw [hend0, sub_self, abs_zero]; norm_num

    let xStar : BlockSite b := fun μ =>
      if μ = 0 then ⟨b - 1, by omega⟩ else ⟨1, by omega⟩
    let eStar : BlockLink b := ⟨(xStar, 0), by dsimp only [xStar]; simp; omega⟩
    have hxStar_int : isIntSite xStar := by
      intro μ; dsimp only [xStar]; split_ifs <;> simp <;> omega
    have hendStar_not_int : ¬ isIntSite (linkEnd eStar) := by
      intro h
      have h0 := (h 0).2
      have hval : (linkEnd eStar 0).val = b := by
        unfold linkEnd; dsimp only [eStar, xStar]; simp; omega
      omega
    have heStar_dyn : isDynLink eStar :=
      ⟨Or.inl hxStar_int, fun ht => hendStar_not_int ht.2⟩
    have hval_star : blockGrad φ₁ eStar = (b : ℝ) := by
      unfold blockGrad; dsimp only [φ₁]
      have hstart_eq : eStar.1.1 = xStar := rfl
      rw [hstart_eq]
      simp only [hendStar_not_int, hxStar_int, ↓reduceIte, sub_zero]
      have hval : (linkEnd eStar 0).val = b := by
        unfold linkEnd; dsimp only [eStar, xStar]; simp; omega
      rw [hval]
    refine ⟨eStar, heStar_dyn, ?_⟩
    have heq := hJ φ₁ htree eStar heStar_dyn
    rw [hval_star] at heq
    calc (b : ℝ) = |∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f),
            J eStar f * blockGrad φ₁ f| := by rw [← heq, abs_of_nonneg (Nat.cast_nonneg b)]
      _ ≤ ∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f),
            |J eStar f * blockGrad φ₁ f| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f), |J eStar f| := by
          refine Finset.sum_le_sum fun f hf => ?_
          rw [abs_mul]
          have h1 := hbdry f (Finset.mem_filter.mp hf).2
          have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (J eStar f))
          linarith
  ·
    intro hb3
    let φ₂ : BlockSite b → ℝ := fun x => ((x 1).val : ℝ)
    have htree : ∀ t : BlockLink b, isTreeLink t → blockGrad φ₂ t = 0 := by
      rintro ⟨⟨x, μ⟩, hlt⟩ ⟨hμ0, _⟩
      dsimp only at hμ0
      subst hμ0
      unfold blockGrad; dsimp only [φ₂]
      have h1 : linkEnd ⟨(x, 0), hlt⟩ 1 = x 1 := by
        unfold linkEnd; simp
      rw [h1, sub_self]
    have hbdry : ∀ f : BlockLink b, |blockGrad φ₂ f| ≤ 1 := by
      rintro ⟨⟨x, μ⟩, hlt⟩
      unfold blockGrad; dsimp only [φ₂]
      by_cases hμ : μ = 1
      · subst hμ
        have hend1 : (linkEnd ⟨(x, 1), hlt⟩ 1).val = (x 1).val + 1 := by
          unfold linkEnd; simp
        rw [hend1]; push_cast; norm_num
      · have hend1 : linkEnd ⟨(x, μ), hlt⟩ 1 = x 1 := by
          unfold linkEnd; simp [Function.update_of_ne (Ne.symm hμ)]
        rw [hend1, sub_self, abs_zero]; norm_num
    let xCtr : BlockSite b := fun _ => ⟨1, by omega⟩
    let eCtr : BlockLink b := ⟨(xCtr, 1), by dsimp only [xCtr]; omega⟩
    have hxCtr_int : isIntSite xCtr := fun _ => by dsimp only [xCtr]; omega
    have hendCtr_int : isIntSite (linkEnd eCtr) := by
      intro μ; unfold linkEnd; dsimp only [eCtr, xCtr]
      by_cases hμ : μ = 1
      · subst hμ; simp; omega
      · simp [Function.update_of_ne hμ]; omega
    have heCtr_ctr : isCenterDynLink eCtr :=
      ⟨hxCtr_int, hendCtr_int, fun ht => by have := ht.1; dsimp only [eCtr] at this; exact (by decide : (1 : Fin 4) ≠ 0) this⟩
    have heCtr_dyn : isDynLink eCtr := ⟨Or.inl hxCtr_int, heCtr_ctr.2.2⟩
    have hval_ctr : blockGrad φ₂ eCtr = 1 := by
      unfold blockGrad; dsimp only [φ₂]
      have hend1 : (linkEnd eCtr 1).val = 2 := by
        unfold linkEnd; dsimp only [eCtr, xCtr]; simp
      have hx1 : (eCtr.1.1 1).val = 1 := rfl
      rw [hend1, hx1]; norm_num
    refine ⟨eCtr, heCtr_ctr, ?_⟩
    have heq := hJ φ₂ htree eCtr heCtr_dyn
    rw [hval_ctr] at heq
    calc (1 : ℝ) = |∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f),
            J eCtr f * blockGrad φ₂ f| := by rw [← heq]; norm_num
      _ ≤ ∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f),
            |J eCtr f * blockGrad φ₂ f| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f), |J eCtr f| := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [abs_mul]
          have := mul_le_mul_of_nonneg_left (hbdry f) (abs_nonneg (J eCtr f))
          linarith

end MaxwellStarAndSpanningTreeBlockDS

section UniversalD4StarAndForestColoring

def isEvenZ4 (x : Fin 4 → ℤ) : Prop :=
  (x 0 + x 1 + x 2 + x 3) % 2 = 0

def colorD4Z4 (x : Fin 4 → ℤ) : Fin 4 :=
  if x 0 % 2 = x 1 % 2 then
    if x 0 % 2 = x 2 % 2 then 0 else 1
  else
    if x 0 % 2 = x 2 % 2 then 2 else 3

def col2Z4 (x : Fin 4 → ℤ) : ℤ :=
  (x 0 / 2 + x 1 / 2 + x 2 / 2 + x 3 / 2) % 2

def col8Z4 (x : Fin 4 → ℤ) : ℤ × ℤ × ℤ :=
  (x 0 % 2, (x 0 / 2 + x 1 / 2) % 2, (x 2 / 2 + x 3 / 2) % 2)

def stepZ4 (x : Fin 4 → ℤ) (μ : Fin 4) (s : ℤ) : Fin 4 → ℤ :=
  Function.update x μ (x μ + s)

def isStarOddNbr (x z : Fin 4 → ℤ) : Prop :=
  ∃ (μ : Fin 4) (s : ℤ), (s = 1 ∨ s = -1) ∧ z = stepZ4 x μ s

private lemma stepZ4_mod2 (x : Fin 4 → ℤ) (μ α : Fin 4) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    stepZ4 x μ s α % 2 = if α = μ then 1 - x α % 2 else x α % 2 := by
  unfold stepZ4
  by_cases h : α = μ
  · subst h; simp only [Function.update_self, ↓reduceIte]
    rcases hs with rfl | rfl <;> omega
  · simp [h]

theorem d4_col2_universal_link_disjoint (x x' z : Fin 4 → ℤ)
    (hx : isEvenZ4 x) (hx' : isEvenZ4 x')
    (hcolD4 : colorD4Z4 x = colorD4Z4 x')
    (hcol2 : col2Z4 x = col2Z4 x')
    (hz : isStarOddNbr x z) (hz' : isStarOddNbr x' z) :
    x = x' := by
  rcases hz with ⟨μ, s, hs, rfl⟩
  rcases hz' with ⟨ν, s', hs', heq⟩

  have hμν : μ = ν := by
    by_contra hne
    have hpar : ∀ α : Fin 4, x' α % 2 =
        if α = μ ∨ α = ν then 1 - x α % 2 else x α % 2 := by
      intro α
      have hα := congr_fun heq α
      have h1 := stepZ4_mod2 x μ α hs
      have h2 := stepZ4_mod2 x' ν α hs'
      rw [hα] at h1
      by_cases hαμ : α = μ <;> by_cases hαν : α = ν
      · exfalso; exact hne (hαμ.symm.trans hαν)
      · subst hαμ
        simp only [↓reduceIte] at h1; simp only [hαν, ↓reduceIte] at h2
        simp only [true_or, ↓reduceIte]; omega
      · subst hαν
        simp only [hαμ, ↓reduceIte] at h1; simp only [↓reduceIte] at h2
        simp only [or_true, ↓reduceIte]; omega
      · simp only [hαμ, ↓reduceIte] at h1; simp only [hαν, ↓reduceIte] at h2
        simp only [hαμ, hαν, or_self, ↓reduceIte]; omega

    have hp0 := hpar 0; have hp1 := hpar 1; have hp2 := hpar 2; have hp3 := hpar 3
    unfold isEvenZ4 at hx hx'
    unfold colorD4Z4 at hcolD4
    fin_cases μ <;> fin_cases ν <;> simp at hne hp0 hp1 hp2 hp3 <;>
      split_ifs at hcolD4 <;> norm_num at hcolD4 <;> omega
  subst hμν

  by_cases hss : s = s'
  · subst hss
    funext α
    have hα := congr_fun heq α
    unfold stepZ4 at hα
    by_cases h : α = μ
    · subst h; simp only [Function.update_self] at hα; omega
    · simpa [Function.update_of_ne h] using hα
  · exfalso
    have hdiff : ∀ α : Fin 4, x' α = if α = μ then x α + 2 * s else x α := by
      intro α
      have hα := congr_fun heq α
      unfold stepZ4 at hα
      by_cases h : α = μ
      · subst h; simp only [Function.update_self, ↓reduceIte] at hα ⊢
        rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
          first | exact absurd rfl hss | omega
      · simp only [Function.update_of_ne h, h, ↓reduceIte] at hα ⊢; exact hα.symm
    have h0 := hdiff 0; have h1 := hdiff 1; have h2 := hdiff 2; have h3 := hdiff 3
    unfold col2Z4 at hcol2
    fin_cases μ <;> simp at h0 h1 h2 h3 <;> rcases hs with rfl | rfl <;> omega

def activeOddInPlane01 (cls : Fin 2) (c : ℤ × ℤ × ℤ) (a b : ℤ) (z : Fin 4 → ℤ) : Prop :=
  z 2 = a ∧ z 3 = b ∧
  ∃ (x : Fin 4 → ℤ), isEvenZ4 x ∧
    colorD4Z4 x = (if cls = 0 then 0 else 1) ∧ col8Z4 x = c ∧ isStarOddNbr x z

def activeOddInPlane23 (cls : Fin 2) (c : ℤ × ℤ × ℤ) (a b : ℤ) (z : Fin 4 → ℤ) : Prop :=
  z 0 = a ∧ z 1 = b ∧
  ∃ (x : Fin 4 → ℤ), isEvenZ4 x ∧
    colorD4Z4 x = (if cls = 0 then 0 else 1) ∧ col8Z4 x = c ∧ isStarOddNbr x z

theorem d4_col8_universal_2d_plane_forest (cls : Fin 2) (c : ℤ × ℤ × ℤ) (a b : ℤ)
    (hab : (a + b) % 2 = 1) :
    (∀ (y z₁ z₂ : Fin 4 → ℤ),
      isEvenZ4 y → y 2 = a → y 3 = b →
      activeOddInPlane01 cls c a b z₁ → activeOddInPlane01 cls c a b z₂ →
      isStarOddNbr y z₁ → isStarOddNbr y z₂ → z₁ = z₂) ∧
    (∀ (y z₁ z₂ : Fin 4 → ℤ),
      isEvenZ4 y → y 0 = a → y 1 = b →
      activeOddInPlane23 cls c a b z₁ → activeOddInPlane23 cls c a b z₂ →
      isStarOddNbr y z₁ → isStarOddNbr y z₂ → z₁ = z₂) := by

  have hprop01 : ∀ z : Fin 4 → ℤ, activeOddInPlane01 cls c a b z →
      z 0 % 2 = c.1 ∧ z 1 % 2 = c.1 ∧ (z 0 / 2 + z 1 / 2) % 2 = c.2.1 := by
    rintro z ⟨hz2, hz3, x, hx_ev, hxcls, hcol, μ, s, hs, rfl⟩
    have hx_23 : (x 2 + x 3) % 2 = 0 ∧ x 0 % 2 = x 1 % 2 := by
      unfold isEvenZ4 at hx_ev; unfold colorD4Z4 at hxcls
      fin_cases cls <;> simp at hxcls <;> split_ifs at hxcls <;> simp at hxcls <;> omega
    have hμ23 : μ = 2 ∨ μ = 3 := by
      by_contra hnot
      have hμ01 : μ = 0 ∨ μ = 1 := by fin_cases μ <;> simp_all
      have h2 : stepZ4 x μ s 2 = x 2 := by
        unfold stepZ4; rcases hμ01 with rfl | rfl <;> simp [Function.update_of_ne]
      have h3 : stepZ4 x μ s 3 = x 3 := by
        unfold stepZ4; rcases hμ01 with rfl | rfl <;> simp [Function.update_of_ne]
      omega
    have hz0 : stepZ4 x μ s 0 = x 0 := by
      unfold stepZ4; rcases hμ23 with rfl | rfl <;> simp [Function.update_of_ne]
    have hz1 : stepZ4 x μ s 1 = x 1 := by
      unfold stepZ4; rcases hμ23 with rfl | rfl <;> simp [Function.update_of_ne]
    unfold col8Z4 at hcol
    have hc1 : x 0 % 2 = c.1 := congr_arg Prod.fst hcol
    have hc2 : (x 0 / 2 + x 1 / 2) % 2 = c.2.1 := congr_arg (fun p => p.2.1) hcol
    rw [hz0, hz1]
    exact ⟨hc1, by omega, hc2⟩

  have hprop23 : ∀ z : Fin 4 → ℤ, activeOddInPlane23 cls c a b z →
      z 2 % 2 = (if cls = 0 then c.1 else 1 - c.1) ∧
      z 3 % 2 = (if cls = 0 then c.1 else 1 - c.1) ∧
      (z 2 / 2 + z 3 / 2) % 2 = c.2.2 := by
    rintro z ⟨hz0, hz1, x, hx_ev, hxcls, hcol, μ, s, hs, rfl⟩
    have hx_01 : (x 0 + x 1) % 2 = 0 ∧
        x 2 % 2 = (if cls = 0 then x 0 % 2 else 1 - x 0 % 2) ∧
        x 3 % 2 = (if cls = 0 then x 0 % 2 else 1 - x 0 % 2) := by
      unfold isEvenZ4 at hx_ev; unfold colorD4Z4 at hxcls
      fin_cases cls <;> simp at hxcls ⊢ <;> split_ifs at hxcls <;> simp at hxcls <;> omega
    have hμ01 : μ = 0 ∨ μ = 1 := by
      by_contra hnot
      have hμ23 : μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp_all
      have h0 : stepZ4 x μ s 0 = x 0 := by
        unfold stepZ4; rcases hμ23 with rfl | rfl <;> simp [Function.update_of_ne]
      have h1 : stepZ4 x μ s 1 = x 1 := by
        unfold stepZ4; rcases hμ23 with rfl | rfl <;> simp [Function.update_of_ne]
      omega
    have hz2 : stepZ4 x μ s 2 = x 2 := by
      unfold stepZ4; rcases hμ01 with rfl | rfl <;> simp [Function.update_of_ne]
    have hz3 : stepZ4 x μ s 3 = x 3 := by
      unfold stepZ4; rcases hμ01 with rfl | rfl <;> simp [Function.update_of_ne]
    unfold col8Z4 at hcol
    have hc1 : x 0 % 2 = c.1 := congr_arg Prod.fst hcol
    have hc3 : (x 2 / 2 + x 3 / 2) % 2 = c.2.2 := congr_arg (fun p => p.2.2) hcol
    rw [hz2, hz3]
    refine ⟨?_, ?_, hc3⟩ <;> rw [← hc1] <;> [exact hx_01.2.1; exact hx_01.2.2]
  constructor
  ·
    rintro y z₁ z₂ hy_ev hy2 hy3 hz1_act hz2_act ⟨μ₁, s₁, hs₁, rfl⟩ ⟨μ₂, s₂, hs₂, rfl⟩
    have hp1 := hprop01 _ hz1_act
    have hp2 := hprop01 _ hz2_act

    have hμ1 : μ₁ = 0 ∨ μ₁ = 1 := by
      fin_cases μ₁
      · left; rfl
      · right; rfl
      · exfalso; have h2 := hz1_act.1; unfold stepZ4 at h2; simp at h2; rcases hs₁ with rfl | rfl <;> omega
      · exfalso; have h3 := hz1_act.2.1; unfold stepZ4 at h3; simp at h3; rcases hs₁ with rfl | rfl <;> omega
    have hμ2 : μ₂ = 0 ∨ μ₂ = 1 := by
      fin_cases μ₂
      · left; rfl
      · right; rfl
      · exfalso; have h2 := hz2_act.1; unfold stepZ4 at h2; simp at h2; rcases hs₂ with rfl | rfl <;> omega
      · exfalso; have h3 := hz2_act.2.1; unfold stepZ4 at h3; simp at h3; rcases hs₂ with rfl | rfl <;> omega

    have hμeq : μ₁ = μ₂ := by
      rcases hμ1 with rfl | rfl <;> rcases hμ2 with rfl | rfl <;> try rfl
      · exfalso
        have h10 := stepZ4_mod2 y 0 0 hs₁; have h20 := stepZ4_mod2 y 1 0 hs₂
        simp at h10 h20; omega
      · exfalso
        have h10 := stepZ4_mod2 y 1 0 hs₁; have h20 := stepZ4_mod2 y 0 0 hs₂
        simp at h10 h20; omega
    subst hμeq

    have hseq : s₁ = s₂ := by
      rcases hμ1 with rfl | rfl <;>
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        first
        | rfl
        | (exfalso; simp only [stepZ4, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)] at hp1 hp2; omega)
    subst hseq; rfl
  ·
    rintro y z₁ z₂ hy_ev hy0 hy1 hz1_act hz2_act ⟨μ₁, s₁, hs₁, rfl⟩ ⟨μ₂, s₂, hs₂, rfl⟩
    have hp1 := hprop23 _ hz1_act
    have hp2 := hprop23 _ hz2_act
    have hμ1 : μ₁ = 2 ∨ μ₁ = 3 := by
      fin_cases μ₁
      · exfalso; have h0 := hz1_act.1; unfold stepZ4 at h0; simp at h0; rcases hs₁ with rfl | rfl <;> omega
      · exfalso; have h1 := hz1_act.2.1; unfold stepZ4 at h1; simp at h1; rcases hs₁ with rfl | rfl <;> omega
      · left; rfl
      · right; rfl
    have hμ2 : μ₂ = 2 ∨ μ₂ = 3 := by
      fin_cases μ₂
      · exfalso; have h0 := hz2_act.1; unfold stepZ4 at h0; simp at h0; rcases hs₂ with rfl | rfl <;> omega
      · exfalso; have h1 := hz2_act.2.1; unfold stepZ4 at h1; simp at h1; rcases hs₂ with rfl | rfl <;> omega
      · left; rfl
      · right; rfl
    have hμeq : μ₁ = μ₂ := by
      rcases hμ1 with rfl | rfl <;> rcases hμ2 with rfl | rfl <;> try rfl
      · exfalso
        have h12 := stepZ4_mod2 y 2 2 hs₁; have h22 := stepZ4_mod2 y 3 2 hs₂
        simp at h12 h22; omega
      · exfalso
        have h12 := stepZ4_mod2 y 3 2 hs₁; have h22 := stepZ4_mod2 y 2 2 hs₂
        simp at h12 h22; omega
    subst hμeq
    have hseq : s₁ = s₂ := by
      rcases hμ1 with rfl | rfl <;>
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        first
        | rfl
        | (exfalso; simp only [stepZ4, Function.update_self,
            Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)] at hp1 hp2; omega)
    subst hseq; rfl

end UniversalD4StarAndForestColoring

section Item7Master

theorem crossover_walls :

    ((let u1 := su2WilsonRatio (39 / 20) 1
      let u2 := su2WilsonRatio (39 / 20) 2
      (40 / 33 / 36 : ℝ) * k4EvalR true 2 0 0 0 0 0 [0, 1, 2, 3] false 0 ((33 / 20) * u1) ((43 / 20) * u2) < 99 / 100 ∧
      ((40 / 33 : ℝ) ^ 3 / 36) * k4EvalR true 2 2 0 2 0 0 [0, 1, 2, 3] false 0 ((33 / 20) * u1) ((43 / 20) * u2) < 99 / 100) ∧
     (4 : ℝ) < 12 * (su2BesselI 1 (3 / 2) / su2BesselI 0 (3 / 2)) ^ 2) ∧

    (HasDerivAt (deriv (fun θ => -Real.log (su2HeatKernel 8 (25 / 51) (Real.cos θ))))
      (-(su2HeatKernelDeriv 8 (25 / 51) (-1) / su2HeatKernel 8 (25 / 51) (-1))) Real.pi ∧
     -(su2HeatKernelDeriv 8 (25 / 51) (-1) / su2HeatKernel 8 (25 / 51) (-1)) < -(51 / 50 : ℝ)) ∧

    ((2 * |starPlaqCov 0 2 0 3| + 8 * |starPlaqCov 0 2 0 4| + |starPlaqCov 0 2 1 3| = 35 / 24) ∧
     block2DSRowSum 0 = 4 ∧ (∑ i : Fin 7, block2DSRowSum i) / 7 = 27 / 7 ∧
     (∀ (b : ℕ), 2 ≤ b →
       ∀ (J : BlockLink b → BlockLink b → ℝ),
         (∀ (φ : BlockSite b → ℝ),
           (∀ t : BlockLink b, isTreeLink t → blockGrad φ t = 0) →
           ∀ e : BlockLink b, isDynLink e →
             blockGrad φ e = ∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f),
               J e f * blockGrad φ f) →
         ∃ eStar : BlockLink b, isDynLink eStar ∧
           (b : ℝ) ≤ ∑ f ∈ Finset.univ.filter (fun f : BlockLink b => ¬ isIntLink f), |J eStar f|)) ∧

    ((∀ x x' z : Fin 4 → ℤ, isEvenZ4 x → isEvenZ4 x' →
        colorD4Z4 x = colorD4Z4 x' → col2Z4 x = col2Z4 x' →
        isStarOddNbr x z → isStarOddNbr x' z → x = x') ∧
     (∀ (cls : Fin 2) (c : ℤ × ℤ × ℤ) (a b : ℤ), (a + b) % 2 = 1 →
       ∀ y z₁ z₂ : Fin 4 → ℤ, isEvenZ4 y → y 2 = a → y 3 = b →
         activeOddInPlane01 cls c a b z₁ → activeOddInPlane01 cls c a b z₂ →
         isStarOddNbr y z₁ → isStarOddNbr y z₂ → z₁ = z₂)) := by
  have h1 := iso_k4_survives_past_roughening_195
  have h2 := su2HeatKernel_antipodal_concavity_102
  have h3 := free_maxwell_7link_star_35_24
  have h4 := block2_spanning_tree_gaussian_ds_exact
  have h5 := block_b_spanning_tree_gaussian_ds_ge_b
  refine ⟨⟨⟨h1.1.2.1, h1.1.2.2⟩, h1.2.1⟩, ⟨h2.2.2.2.1, h2.2.2.2.2⟩,
    ⟨h3.2.2.2.2.2.1, h4.2.1, h4.2.2.2.1, fun b hb J hJ => (h5.2 b hb J hJ).1⟩,
    ⟨d4_col2_universal_link_disjoint, fun cls c a b hab => (d4_col8_universal_2d_plane_forest cls c a b hab).1⟩⟩

end Item7Master

end YMMassGap.FrontierVerified
