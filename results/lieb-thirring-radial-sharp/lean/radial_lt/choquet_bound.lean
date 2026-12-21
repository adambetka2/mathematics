module
public import radial_lt.harmonic_sums
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.Compact

@[expose] public section
noncomputable section

namespace RadialLiebThirring

open MeasureTheory Set Filter Topology

/-- Exact semiclassical extreme-ray coefficient `C_d = 4 / ((d-2)! (d-1) (d+1))`. -/
def extremeRayCoeff (d : ℕ) : ℝ :=
  4 / ((Nat.factorial (d - 2) : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 1))

/-- Exact integral of the continuous angular-momentum density against an extreme ray `(a - c)_+`. -/
lemma integral_extreme_ray {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    (1 / (Nat.factorial (d - 2) : ℝ)) *
      ∫ c in (0 : ℝ)..a, c ^ (((d : ℝ) - 3) / 2) * (a - c) =
      extremeRayCoeff d * a ^ (((d : ℝ) + 1) / 2) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : (-1 : ℝ) < ((d : ℝ) - 3) / 2 := by linarith
  have hp2 : (-1 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hsub : ∫ c in (0 : ℝ)..a, c ^ (((d : ℝ) - 3) / 2) * (a - c) =
      ∫ c in (0 : ℝ)..a, (a * c ^ (((d : ℝ) - 3) / 2) - c ^ (((d : ℝ) - 1) / 2)) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun c hc => ?_)
    rw [uIoc_of_le ha] at hc
    have hc_pos : 0 < c := hc.1
    rw [mul_sub, mul_comm (c ^ (((d : ℝ) - 3) / 2)) a]
    congr 1
    have hexp : (((d : ℝ) - 3) / 2) + 1 = ((d : ℝ) - 1) / 2 := by ring
    rw [← hexp, Real.rpow_add hc_pos, Real.rpow_one]
  rw [hsub]
  have hint1 : IntervalIntegrable (fun c : ℝ => a * c ^ (((d : ℝ) - 3) / 2)) volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' hp1).const_mul a
  have hint2 : IntervalIntegrable (fun c : ℝ => c ^ (((d : ℝ) - 1) / 2)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hp2
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hp1), integral_rpow (Or.inl hp2)]
  have hne1 : (((d : ℝ) - 3) / 2 + 1) ≠ 0 := by linarith
  have hne2 : (((d : ℝ) - 1) / 2 + 1) ≠ 0 := by linarith
  rw [Real.zero_rpow hne1, Real.zero_rpow hne2, sub_zero, sub_zero]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow (by linarith : (((d : ℝ) + 1) / 2) ≠ 0),
      Real.zero_rpow hne1, Real.zero_rpow hne2]
  · have ha1 : a * a ^ (((d : ℝ) - 3) / 2 + 1) = a ^ (((d : ℝ) + 1) / 2) := by
      have hexp : 1 + (((d : ℝ) - 3) / 2 + 1) = ((d : ℝ) + 1) / 2 := by ring
      conv_rhs => rw [← hexp, Real.rpow_add ha_pos, Real.rpow_one]
    have ha2 : a ^ (((d : ℝ) - 1) / 2 + 1) = a ^ (((d : ℝ) + 1) / 2) := by
      congr 1; ring
    rw [← mul_div_assoc, ha1, ha2]
    unfold extremeRayCoeff
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have hd2 : (d : ℝ) + 1 ≠ 0 := by linarith
    have hfac : (Nat.factorial (d - 2) : ℝ) ≠ 0 := by positivity
    have h1 : ((d : ℝ) - 3) / 2 + 1 = ((d : ℝ) - 1) / 2 := by ring
    have h2 : ((d : ℝ) - 1) / 2 + 1 = ((d : ℝ) + 1) / 2 := by ring
    rw [h1, h2]
    field_simp [hd1, hd2, hfac]
    ring

/-- Core AM-GM spectral bound for all `d ≥ 6` and all cutoffs `L : ℕ`. -/
theorem cumDim_sq_le_pow {d : ℕ} (hd : 6 ≤ d) (L : ℕ) :
    ((Nat.factorial (d - 1) : ℝ) / 2 * cumDim d L) ^ 2 ≤
      (((L : ℝ) + ((d : ℝ) - 1) / 2) ^ 2 - 1) ^ (d - 1) := by
  have hd3 : 3 ≤ d := by omega
  have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set Y : ℝ := (L : ℝ) + ((d : ℝ) - 1) / 2
  rw [cumDim_sq_eq_paired_prod hd3 L]
  -- Define `d - 1` strictly positive terms on `Finset.range (d - 1)`:
  -- `k = 0 ↦ Y^2`, and `k ∈ 1..d-2 ↦ Y^2 - ((d - 1)/2 - k)^2`.
  let s : Finset ℕ := Finset.range (d - 1)
  let z : ℕ → ℝ := fun k =>
    if k = 0 then Y ^ 2 else Y ^ 2 - (((d : ℝ) - 1) / 2 - (k : ℝ)) ^ 2
  let w : ℕ → ℝ := fun _ => (1 : ℝ) / ((d : ℝ) - 1)
  have hs_split : s = insert 0 (Finset.Icc 1 (d - 2)) := by
    ext k; simp only [s, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 (d - 2) := by simp
  have hcard : (s.card : ℝ) = (d : ℝ) - 1 := by
    simp only [s, Finset.card_range]
    rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
  have hw_nonneg : ∀ k ∈ s, 0 ≤ w k := fun _ _ => by
    dsimp [w]; exact div_nonneg zero_le_one (by linarith)
  have hw_sum : ∑ k ∈ s, w k = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul, hcard]
    have : ((d : ℝ) - 1) ≠ 0 := by linarith
    field_simp [this]
  have hz_nonneg : ∀ k ∈ s, 0 ≤ z k := by
    intro k hk
    simp only [s, Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · simp only [z, hk0, ↓reduceIte]; positivity
    · simp only [z, hk0, ↓reduceIte]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hk2 : (k : ℝ) ≤ (d : ℝ) - 2 := by
        have : k ≤ d - 2 := by omega
        have := Nat.cast_le (α := ℝ).mpr this
        rw [Nat.cast_sub (by omega : 2 ≤ d)] at this
        norm_num at this; linarith
      have hY : ((d : ℝ) - 1) / 2 ≤ Y := by dsimp [Y]; linarith
      have habs : |((d : ℝ) - 1) / 2 - (k : ℝ)| ≤ ((d : ℝ) - 3) / 2 := by
        rw [abs_le]; constructor <;> linarith
      have hsq : (((d : ℝ) - 1) / 2 - (k : ℝ)) ^ 2 ≤ (((d : ℝ) - 3) / 2) ^ 2 := by
        nlinarith [sq_abs (((d : ℝ) - 1) / 2 - (k : ℝ)), abs_nonneg (((d : ℝ) - 1) / 2 - (k : ℝ))]
      nlinarith
  have hamgm := Real.geom_mean_le_arith_mean_weighted s w z hw_nonneg hw_sum hz_nonneg
  -- Evaluate the geometric mean (LHS) raised to `(d - 1)`:
  have hprod_eq : ∏ k ∈ s, z k =
      Y ^ 2 * ∏ j ∈ Finset.Icc 1 (d - 2), (Y ^ 2 - (((d : ℝ) - 1) / 2 - (j : ℝ)) ^ 2) := by
    rw [hs_split, Finset.prod_insert h0_not_mem]
    simp only [z, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have hj0 : j ≠ 0 := by omega
    simp [hj0]
  have hlhs : (∏ k ∈ s, z k ^ w k) ^ (d - 1) = ∏ k ∈ s, z k := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hzk : 0 ≤ z k := hz_nonneg k hk
    rw [← Real.rpow_natCast (z k ^ w k) (d - 1), ← Real.rpow_mul hzk]
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hne : ((d : ℝ) - 1) ≠ 0 := by linarith
    have hexp : w k * ((d - 1 : ℕ) : ℝ) = 1 := by
      dsimp [w]; rw [hd1]; field_simp [hne]
    rw [hexp, Real.rpow_one]
  -- Evaluate the arithmetic mean (RHS):
  have hsum_z : ∑ k ∈ s, z k =
      ((d : ℝ) - 1) * Y ^ 2 - ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) / 12 := by
    rw [hs_split, Finset.sum_insert h0_not_mem]
    simp only [z, ↓reduceIte]
    have htail : ∑ j ∈ Finset.Icc 1 (d - 2),
        (if j = 0 then Y ^ 2 else Y ^ 2 - (((d : ℝ) - 1) / 2 - (j : ℝ)) ^ 2) =
        ∑ j ∈ Finset.Icc 1 (d - 2), (Y ^ 2 - (((d : ℝ) - 1) / 2 - (j : ℝ)) ^ 2) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      have hj0 : j ≠ 0 := by omega
      simp [hj0]
    rw [htail, Finset.sum_sub_distrib, Finset.sum_const, centered_sq_sum d hd3]
    have hcard2 : (Finset.Icc 1 (d - 2)).card = d - 2 := by rw [Nat.card_Icc]; omega
    rw [hcard2, nsmul_eq_mul]
    have hc : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc]; ring
  have harith : ∑ k ∈ s, w k * z k = Y ^ 2 - ((d : ℝ) - 2) * ((d : ℝ) - 3) / 12 := by
    rw [← Finset.mul_sum, hsum_z]
    have hne : ((d : ℝ) - 1) ≠ 0 := by linarith
    field_simp [hne]
  have harith_le : ∑ k ∈ s, w k * z k ≤ Y ^ 2 - 1 := by
    rw [harith]
    nlinarith
  have hgeom_nonneg : 0 ≤ ∏ k ∈ s, z k ^ w k :=
    Finset.prod_nonneg fun k hk => Real.rpow_nonneg (hz_nonneg k hk) _
  have hle_mean : ∏ k ∈ s, z k ^ w k ≤ Y ^ 2 - 1 := hamgm.trans harith_le
  rw [← hprod_eq, ← hlhs]
  exact pow_le_pow_left₀ hgeom_nonneg hle_mean (d - 1)

/-- Elementary Young inequality: `x - (d - 1)/(d + 1) ≤ (2/(d + 1)) * x^((d + 1)/2)` for `x ≥ 0`. -/
lemma young_extreme_ray {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    x - ((d : ℝ) - 1) / ((d : ℝ) + 1) ≤ (2 / ((d : ℝ) + 1)) * x ^ (((d : ℝ) + 1) / 2) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hw1 : (0 : ℝ) ≤ 2 / ((d : ℝ) + 1) := by positivity
  have hw2 : (0 : ℝ) ≤ ((d : ℝ) - 1) / ((d : ℝ) + 1) := by
    have : 0 ≤ (d : ℝ) - 1 := by linarith
    positivity
  have hwsum : 2 / ((d : ℝ) + 1) + ((d : ℝ) - 1) / ((d : ℝ) + 1) = 1 := by
    have : (d : ℝ) + 1 ≠ 0 := by linarith
    field_simp [this]; ring
  have hp1 : 0 ≤ x ^ (((d : ℝ) + 1) / 2) := Real.rpow_nonneg hx _
  have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hp1 zero_le_one hwsum
  rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul hx] at h
  have hexp : (((d : ℝ) + 1) / 2) * (2 / ((d : ℝ) + 1)) = 1 := by
    have : (d : ℝ) + 1 ≠ 0 := by linarith
    field_simp [this]
  rw [hexp, Real.rpow_one] at h
  linarith

/-- Exact linear-sum extreme-ray bound for any cutoff `L` and all `d ≥ 6, a ≥ 0`. -/
lemma linear_extreme_ray_le_d_ge_6 {d : ℕ} (hd : 6 ≤ d) (L : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    cumDim d L * a - cumCentrifugal d L ≤ extremeRayCoeff d * a ^ (((d : ℝ) + 1) / 2) := by
  have hd3 : 3 ≤ d := by omega
  have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
  set Y : ℝ := (L : ℝ) + ((d : ℝ) - 1) / 2
  have hY2_pos : 0 < Y ^ 2 - 1 := by
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hY : (5 : ℝ) / 2 ≤ Y := by dsimp [Y]; linarith
    nlinarith
  have hM_nonneg : 0 ≤ cumDim d L := by
    unfold cumDim
    exact Finset.sum_nonneg fun ℓ _ => harmonicDim_nonneg hd3 ℓ
  rw [cumCentrifugal_eq hd3 L]
  set x : ℝ := a / (Y ^ 2 - 1)
  have hx : 0 ≤ x := div_nonneg ha hY2_pos.le
  have hlin : cumDim d L * a - (((d : ℝ) - 1) / ((d : ℝ) + 1)) * (Y ^ 2 - 1) * cumDim d L =
      cumDim d L * (Y ^ 2 - 1) * (x - ((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
    dsimp [x]
    field_simp [hY2_pos.ne']
  rw [hlin]
  have hy := young_extreme_ray hd3 hx
  have h1 : cumDim d L * (Y ^ 2 - 1) * (x - ((d : ℝ) - 1) / ((d : ℝ) + 1)) ≤
      cumDim d L * (Y ^ 2 - 1) * ((2 / ((d : ℝ) + 1)) * x ^ (((d : ℝ) + 1) / 2)) :=
    mul_le_mul_of_nonneg_left hy (mul_nonneg hM_nonneg hY2_pos.le)
  -- Now compare the coefficient using `cumDim_sq_le_pow`:
  have hsq := cumDim_sq_le_pow hd L
  have hA_nonneg : 0 ≤ (Nat.factorial (d - 1) : ℝ) / 2 * cumDim d L := by positivity
  have hB_nonneg : 0 ≤ (Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2) := Real.rpow_nonneg hY2_pos.le _
  have hB_sq : ((Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2)) ^ 2 = (Y ^ 2 - 1) ^ (d - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hY2_pos.le]
    have hexp : (((d : ℝ) - 1) / 2) * (2 : ℕ) = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
    rw [hexp, Real.rpow_natCast]
  have hM_bound : (Nat.factorial (d - 1) : ℝ) / 2 * cumDim d L ≤ (Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2) := by
    nlinarith [sq_nonneg ((Nat.factorial (d - 1) : ℝ) / 2 * cumDim d L -
      (Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2))]
  have hx_pow : (Y ^ 2 - 1) * x ^ (((d : ℝ) + 1) / 2) =
      a ^ (((d : ℝ) + 1) / 2) / (Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2) := by
    dsimp [x]
    rw [Real.div_rpow ha hY2_pos.le]
    have hpow_split : (Y ^ 2 - 1) ^ (((d : ℝ) + 1) / 2) =
        (Y ^ 2 - 1) * (Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2) := by
      have hexp : 1 + (((d : ℝ) - 1) / 2) = ((d : ℝ) + 1) / 2 := by ring
      rw [← hexp, Real.rpow_add hY2_pos, Real.rpow_one]
    rw [hpow_split]
    have hB_pos : 0 < (Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hY2_pos _
    field_simp [hY2_pos.ne', hB_pos.ne']
  have hfac_split : (Nat.factorial (d - 1) : ℝ) = ((d : ℝ) - 1) * (Nat.factorial (d - 2) : ℝ) := by
    have hA : d - 1 = (d - 2) + 1 := by omega
    rw [hA, Nat.factorial_succ]
    push_cast
    have hc : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc]; ring
  have hcoeff : cumDim d L * (2 / ((d : ℝ) + 1)) / (Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2) ≤
      extremeRayCoeff d := by
    unfold extremeRayCoeff
    have hB_pos : 0 < (Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hY2_pos _
    have hfac2_pos : (0 : ℝ) < (Nat.factorial (d - 2) : ℝ) := by positivity
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd2_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    rw [div_le_div_iff₀ hB_pos (by positivity)]
    rw [hfac_split] at hM_bound
    have hM2 : ((d : ℝ) - 1) * (Nat.factorial (d - 2) : ℝ) * cumDim d L ≤
        2 * (Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2) := by linarith
    have hM3 : cumDim d L * (2 / ((d : ℝ) + 1)) *
        ((Nat.factorial (d - 2) : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 1)) =
        2 * (((d : ℝ) - 1) * (Nat.factorial (d - 2) : ℝ) * cumDim d L) := by
      field_simp [hd2_pos.ne']
    rw [hM3]
    linarith
  calc
    cumDim d L * (Y ^ 2 - 1) * (x - ((d : ℝ) - 1) / ((d : ℝ) + 1))
        ≤ cumDim d L * (Y ^ 2 - 1) * ((2 / ((d : ℝ) + 1)) * x ^ (((d : ℝ) + 1) / 2)) := h1
    _ = (cumDim d L * (2 / ((d : ℝ) + 1)) / (Y ^ 2 - 1) ^ (((d : ℝ) - 1) / 2)) *
          a ^ (((d : ℝ) + 1) / 2) := by
        rw [show cumDim d L * (Y ^ 2 - 1) * ((2 / ((d : ℝ) + 1)) * x ^ (((d : ℝ) + 1) / 2)) =
            cumDim d L * (2 / ((d : ℝ) + 1)) * ((Y ^ 2 - 1) * x ^ (((d : ℝ) + 1) / 2)) by ring,
          hx_pow]
        ring
    _ ≤ extremeRayCoeff d * a ^ (((d : ℝ) + 1) / 2) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg ha _)

/-- **Theorem (Sharp Extreme-Ray Inequality for ALL `d ≥ 6`)**:
For every `d ≥ 6`, `a ≥ 0`, and `N : ℕ`,
`∑_{ℓ < N} d_d(ℓ) (a - c_d(ℓ))_+ ≤ (1/(d-2)!) ∫_0^a c^((d-3)/2) (a - c) dc`. -/
theorem extreme_ray_le_d_ge_6 {d : ℕ} (hd : 6 ≤ d) (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ ℓ ∈ Finset.range N, harmonicDim d ℓ * max (a - centrifugal d ℓ) 0 ≤
      extremeRayCoeff d * a ^ (((d : ℝ) + 1) / 2) := by
  have hd3 : 3 ≤ d := by omega
  let S := (Finset.range N).filter (fun ℓ => centrifugal d ℓ < a)
  have hsum_eq : ∑ ℓ ∈ Finset.range N, harmonicDim d ℓ * max (a - centrifugal d ℓ) 0 =
      ∑ ℓ ∈ S, harmonicDim d ℓ * (a - centrifugal d ℓ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases h : centrifugal d ℓ < a
    · simp only [h, ↓reduceIte, max_eq_left (by linarith : 0 ≤ a - centrifugal d ℓ)]
    · simp only [h, ↓reduceIte, max_eq_right (by linarith : a - centrifugal d ℓ ≤ 0), mul_zero]
  rw [hsum_eq]
  by_cases hS : S.Nonempty
  · let L := S.max' hS
    have hS_eq : S = Finset.range (L + 1) := by
      ext ℓ
      simp only [S, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hℓ
        have hle : ℓ ≤ L := Finset.le_max' S ℓ (by simpa [S] using hℓ)
        omega
      · intro hℓ
        have hL_mem : L ∈ S := Finset.max'_mem S hS
        simp only [S, Finset.mem_filter, Finset.mem_range] at hL_mem
        refine ⟨by omega, ?_⟩
        exact lt_of_le_of_lt ((centrifugal_strictMono hd3).monotone (by omega : ℓ ≤ L)) hL_mem.2
    rw [hS_eq]
    have hsplit : ∑ ℓ ∈ Finset.range (L + 1), harmonicDim d ℓ * (a - centrifugal d ℓ) =
        cumDim d L * a - cumCentrifugal d L := by
      unfold cumDim cumCentrifugal
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_; ring
    rw [hsplit]
    exact linear_extreme_ray_le_d_ge_6 hd L ha
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    unfold extremeRayCoeff
    have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : (0 : ℝ) ≤ extremeRayCoeff d := by
      unfold extremeRayCoeff
      have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      positivity
    exact mul_nonneg (by unfold extremeRayCoeff at h1; exact h1) (Real.rpow_nonneg ha _)

/-- Exact 3D non-`s`-wave cumulative sums (`ℓ = 1..L`). -/
lemma sum_3d_non_swave_dim (L : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 L, (2 * (ℓ : ℝ) + 1) = (L : ℝ) * ((L : ℝ) + 2) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp), ih]
    push_cast; ring

lemma sum_3d_non_swave_centrifugal (L : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 L, (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) =
      (L : ℝ) * ((L : ℝ) + 2) * ((L : ℝ) * ((L : ℝ) + 2) + 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp), ih]
    push_cast; ring

/-- **Theorem (Exact 1-Line 3D Non-`s`-Wave Extreme-Ray Inequality)**:
For every `a ≥ 0` and every `N : ℕ`,
`∑_{ℓ=1}^N (2ℓ + 1) (a - ℓ(ℓ + 1))_+ ≤ a^2 / 2 = ∫_0^a (a - c) dc`. -/
theorem extreme_ray_le_3d_non_swave (N : ℕ) {a : ℝ} (_ha : 0 ≤ a) :
    ∑ ℓ ∈ Finset.Icc 1 N, (2 * (ℓ : ℝ) + 1) * max (a - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) 0 ≤
      a ^ 2 / 2 := by
  let S : Finset ℕ := (Finset.Icc (1 : ℕ) N).filter (fun ℓ => (ℓ : ℝ) * ((ℓ : ℝ) + 1) < a)
  have hsum_eq : ∑ ℓ ∈ Finset.Icc 1 N, (2 * (ℓ : ℝ) + 1) * max (a - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) 0 =
      ∑ ℓ ∈ S, (2 * (ℓ : ℝ) + 1) * (a - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases h : (ℓ : ℝ) * ((ℓ : ℝ) + 1) < a
    · simp only [h, ↓reduceIte, max_eq_left (by linarith : 0 ≤ a - (ℓ : ℝ) * ((ℓ : ℝ) + 1))]
    · simp only [h, ↓reduceIte, max_eq_right (by linarith : a - (ℓ : ℝ) * ((ℓ : ℝ) + 1) ≤ 0),
        mul_zero]
  rw [hsum_eq]
  by_cases hS : S.Nonempty
  · let L := S.max' hS
    have hS_eq : S = Finset.Icc 1 L := by
      ext ℓ
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hℓ
        exact ⟨hℓ.1.1, Finset.le_max' S ℓ (by simpa [S] using hℓ)⟩
      · intro hℓ
        have hL_mem : L ∈ S := Finset.max'_mem S hS
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hL_mem
        refine ⟨⟨hℓ.1, le_trans hℓ.2 hL_mem.1.2⟩, ?_⟩
        have hle : (ℓ : ℝ) ≤ L := by exact_mod_cast hℓ.2
        have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
        nlinarith [hL_mem.2]
    rw [hS_eq]
    have hsplit : ∑ ℓ ∈ Finset.Icc 1 L, (2 * (ℓ : ℝ) + 1) * (a - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) =
        (∑ ℓ ∈ Finset.Icc 1 L, (2 * (ℓ : ℝ) + 1)) * a -
          ∑ ℓ ∈ Finset.Icc 1 L, (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_; ring
    rw [hsplit, sum_3d_non_swave_dim L, sum_3d_non_swave_centrifugal L]
    have hL0 : (0 : ℝ) ≤ (L : ℝ) * ((L : ℝ) + 2) := by positivity
    nlinarith [sq_nonneg (a - (L : ℝ) * ((L : ℝ) + 2))]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    positivity

/-! ### Elementary Piecewise-Linear Choquet Lifting (Zero Axioms, No Stieltjes Machinery) -/

/-- Uniform grid point `t_k = (k / n) * R`. -/
private def gridPt (R : ℝ) (n k : ℕ) : ℝ :=
  ((k : ℝ) / (n : ℝ)) * R

/-- Slopes `s_k = (g(t_{k+1}) - g(t_k)) / (R/n)` for `k < n`, and `0` for `k ≥ n`. -/
private def gridSlope (g : ℝ → ℝ) (R : ℝ) (n k : ℕ) : ℝ :=
  if k < n then (g (gridPt R n (k + 1)) - g (gridPt R n k)) / (R / (n : ℝ)) else 0

/-- Nonnegative hinge weights `α_k = s_k - s_{k-1}` for `k ∈ 1..n`. -/
private def hingeWeight (g : ℝ → ℝ) (R : ℝ) (n k : ℕ) : ℝ :=
  gridSlope g R n k - gridSlope g R n (k - 1)

/-- Piecewise-linear secant interpolant represented directly as a finite hinge combination. -/
private def hingeApprox (g : ℝ → ℝ) (R : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, hingeWeight g R n k * max (gridPt R n k - x) 0

private lemma hingeWeight_nonneg {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n)
    (hconv : ConvexOn ℝ (Ici 0) g) (hanti : AntitoneOn g (Ici 0))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    0 ≤ hingeWeight g R n k := by
  simp only [Finset.mem_Icc] at hk
  unfold hingeWeight gridSlope
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < R / (n : ℝ) := div_pos hR hnR
  by_cases hkn : k < n
  · have hk1 : k - 1 < n := by omega
    simp only [hkn, hk1, ↓reduceIte]
    have hmid : gridPt R n k =
        (1 / 2 : ℝ) • gridPt R n (k - 1) + (1 / 2 : ℝ) • gridPt R n (k + 1) := by
      unfold gridPt
      have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk.1]; norm_num
      simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, hk_sub]
      field_simp [hnR.ne']; ring
    have hmem1 : gridPt R n (k - 1) ∈ Ici (0 : ℝ) := by
      show 0 ≤ gridPt R n (k - 1); unfold gridPt; positivity
    have hmem2 : gridPt R n (k + 1) ∈ Ici (0 : ℝ) := by
      show 0 ≤ gridPt R n (k + 1); unfold gridPt; positivity
    have hc := hconv.2 hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid] at hc
    simp only [smul_eq_mul] at hc
    rw [← sub_div]
    apply div_nonneg _ hh.le
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq]
    linarith
  · have hkeq : k = n := by omega
    have hk1 : k - 1 < n := by omega
    simp only [hkn, hk1, ↓reduceIte, zero_sub]
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq]
    have hle : gridPt R n (k - 1) ≤ gridPt R n k := by
      unfold gridPt
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      gcongr
    have hmem1 : gridPt R n (k - 1) ∈ Ici (0 : ℝ) := by
      show 0 ≤ gridPt R n (k - 1); unfold gridPt; positivity
    have hmem2 : gridPt R n k ∈ Ici (0 : ℝ) := by
      show 0 ≤ gridPt R n k; unfold gridPt; positivity
    have hga := hanti hmem1 hmem2 hle
    rw [show -((g (gridPt R n k) - g (gridPt R n (k - 1))) / (R / (n : ℝ))) =
        (g (gridPt R n (k - 1)) - g (gridPt R n k)) / (R / (n : ℝ)) by ring]
    exact div_nonneg (by linarith) hh.le

/-- Exact evaluation of `hingeApprox` on each subinterval `[t_m, t_{m+1}]` (`m < n`). -/
private lemma hingeApprox_eq_secant {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n)
    (hgR : g R = 0) {m : ℕ} (hm : m < n) {x : ℝ}
    (hx1 : gridPt R n m ≤ x) (hx2 : x ≤ gridPt R n (m + 1)) :
    hingeApprox g R n x =
      g (gridPt R n m) + gridSlope g R n m * (x - gridPt R n m) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hh_ne : R / (n : ℝ) ≠ 0 := (div_pos hR hnR).ne'
  -- Express `hingeApprox` on `[t_m, t_{m+1}]` as the tail sum `k = m+1 .. n`:
  have htail : hingeApprox g R n x =
      ∑ k ∈ Finset.Icc (m + 1) n, hingeWeight g R n k * (gridPt R n k - x) := by
    unfold hingeApprox
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hleft : ∑ k ∈ Finset.Icc 1 m, hingeWeight g R n k * max (gridPt R n k - x) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have htk : gridPt R n k ≤ gridPt R n m := by
        unfold gridPt
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast hk.2) hnR.le) hR.le
      rw [max_eq_right (by linarith), mul_zero]
    rw [hleft, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have htk : gridPt R n (m + 1) ≤ gridPt R n k := by
      unfold gridPt
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast hk.1) hnR.le) hR.le
    rw [max_eq_left (by linarith)]
  rw [htail]
  -- Now prove by downward induction on `m` (equivalently induction on `d = n - 1 - m`):
  have hkey : ∀ j : ℕ, j < n →
      ∑ k ∈ Finset.Icc (j + 1) n, hingeWeight g R n k * (gridPt R n k - x) =
        g (gridPt R n j) + gridSlope g R n j * (x - gridPt R n j) := by
    intro j hj
    have hsum_wt : ∀ a : ℕ, a < n →
        ∑ k ∈ Finset.Icc (a + 1) n, hingeWeight g R n k = -gridSlope g R n a := by
      intro a ha
      -- Induction on `n - 1 - a`:
      obtain ⟨r, hr⟩ : ∃ r, n = a + 1 + r := ⟨n - 1 - a, by omega⟩
      subst hr
      induction r with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
        unfold hingeWeight gridSlope
        have h2 : a < a + 1 := by omega
        simp [h2]
      | succ r ih =>
        have hs : Finset.Icc (a + 1) (a + 1 + (r + 1)) =
            insert (a + 1 + (r + 1)) (Finset.Icc (a + 1) (a + 1 + r)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        -- Actually, do induction on `r` with fixed `n`! Much simpler:
        exact (by
          clear ih
          have htele : ∀ b : ℕ, a + 1 ≤ b →
              ∑ k ∈ Finset.Icc (a + 1) b,
                (gridSlope g R (a + 1 + (r + 1)) k - gridSlope g R (a + 1 + (r + 1)) (k - 1)) =
                gridSlope g R (a + 1 + (r + 1)) b - gridSlope g R (a + 1 + (r + 1)) a := by
            intro b hb
            induction b with
            | zero => omega
            | succ b ihb =>
              by_cases hba : a + 1 ≤ b
              · have hs' : Finset.Icc (a + 1) (b + 1) =
                    insert (b + 1) (Finset.Icc (a + 1) b) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hs', Finset.sum_insert (by simp), ihb hba]
                simp only [Nat.add_sub_cancel]; ring
              · have hbe : b = a := by omega
                subst hbe
                simp
          have h := htele (a + 1 + (r + 1)) (by omega)
          have h0 : gridSlope g R (a + 1 + (r + 1)) (a + 1 + (r + 1)) = 0 := by
            unfold gridSlope; simp
          unfold hingeWeight
          rw [h, h0, zero_sub])
    -- Summation by parts on `∑_{k = j+1}^n (s_k - s_{k-1}) (t_k - x)`:
    -- Let `r = n - 1 - j`; prove for all `b` with `j ≤ b ≤ n`:
    have hbyparts : ∀ r : ℕ, j + r ≤ n →
        ∑ k ∈ Finset.Icc (j + 1) (j + r), hingeWeight g R n k * (gridPt R n k - x) =
          gridSlope g R n (j + r) * (gridPt R n (j + r) - x) -
            gridSlope g R n j * (gridPt R n j - x) -
            ∑ i ∈ Finset.Ico j (j + r),
              gridSlope g R n i * (gridPt R n (i + 1) - gridPt R n i) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ihr =>
        have hs1 : Finset.Icc (j + 1) (j + (r + 1)) =
            insert (j + r + 1) (Finset.Icc (j + 1) (j + r)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hs2 : Finset.Ico j (j + (r + 1)) =
            insert (j + r) (Finset.Ico j (j + r)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs1, Finset.sum_insert (by simp), ihr (by omega), hs2,
          Finset.sum_insert (by simp)]
        unfold hingeWeight
        have hsub : j + r + 1 - 1 = j + r := by omega
        rw [hsub]
        have hadd : j + (r + 1) = j + r + 1 := by omega
        rw [hadd]
        ring
    have hbp := hbyparts (n - j) (by omega)
    have hnj : j + (n - j) = n := by omega
    rw [hnj] at hbp
    rw [hbp]
    have hsn : gridSlope g R n n = 0 := by unfold gridSlope; simp
    rw [hsn, zero_mul, zero_sub]
    -- Evaluate the telescoping sum `∑_{i=j}^{n-1} s_i * (t_{i+1} - t_i) = g(t_n) - g(t_j)`:
    have htele2 : ∀ r : ℕ, j + r ≤ n →
        ∑ i ∈ Finset.Ico j (j + r),
          gridSlope g R n i * (gridPt R n (i + 1) - gridPt R n i) =
          g (gridPt R n (j + r)) - g (gridPt R n j) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ihr =>
        have hs : Finset.Ico j (j + (r + 1)) = insert (j + r) (Finset.Ico j (j + r)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihr (by omega)]
        have hi : j + r < n := by omega
        have hstep : gridPt R n (j + r + 1) - gridPt R n (j + r) = R / (n : ℝ) := by
          unfold gridPt; push_cast; field_simp [hnR.ne']; ring
        have hmul : gridSlope g R n (j + r) * (gridPt R n (j + r + 1) - gridPt R n (j + r)) =
            g (gridPt R n (j + r + 1)) - g (gridPt R n (j + r)) := by
          unfold gridSlope
          simp only [hi, ↓reduceIte, hstep]
          exact div_mul_cancel₀ _ hh_ne
        have hadd : j + (r + 1) = j + r + 1 := by omega
        rw [hadd, hmul]; ring
    have ht := htele2 (n - j) (by omega)
    rw [hnj] at ht
    rw [ht]
    have htn : gridPt R n n = R := by
      unfold gridPt; field_simp [hnR.ne']
    rw [htn, hgR]
    ring
  exact hkey m hm

private lemma g_le_hingeApprox {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n)
    (hconv : ConvexOn ℝ (Ici 0) g) (hgR : ∀ c, R ≤ c → g c = 0)
    {x : ℝ} (hx0 : 0 ≤ x) :
    g x ≤ hingeApprox g R n x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hxR : R ≤ x
  · rw [hgR x hxR]
    have h0 : hingeApprox g R n x = 0 := by
      unfold hingeApprox
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have htk : gridPt R n k ≤ R := by
        unfold gridPt
        have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk.2
        calc ((k : ℝ) / (n : ℝ)) * R ≤ 1 * R := by
              gcongr; exact (div_le_one hnR).mpr hk'
          _ = R := one_mul R
      rw [max_eq_right (by linarith), mul_zero]
    rw [h0]
  · push Not at hxR
    -- Find `m < n` with `t_m ≤ x ≤ t_{m+1}`:
    let m : ℕ := Nat.floor (x * (n : ℝ) / R)
    have hm_nonneg : 0 ≤ x * (n : ℝ) / R := by positivity
    have hm_lt : m < n := by
      rw [Nat.floor_lt hm_nonneg]
      rw [div_lt_iff₀ hR]
      nlinarith
    have hxm1 : gridPt R n m ≤ x := by
      unfold gridPt
      have hfl : (m : ℝ) ≤ x * (n : ℝ) / R := Nat.floor_le hm_nonneg
      rw [div_mul_eq_mul_div, div_le_iff₀ hnR]
      rw [le_div_iff₀ hR] at hfl
      nlinarith
    have hxm2 : x ≤ gridPt R n (m + 1) := by
      unfold gridPt
      have hfl : x * (n : ℝ) / R < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hR] at hfl
      rw [div_mul_eq_mul_div, le_div_iff₀ hnR]
      push_cast; nlinarith
    rw [hingeApprox_eq_secant hR hn (hgR R le_rfl) hm_lt hxm1 hxm2]
    set θ : ℝ := (x - gridPt R n m) / (R / (n : ℝ))
    have hh : 0 < R / (n : ℝ) := div_pos hR hnR
    have hstep : gridPt R n (m + 1) - gridPt R n m = R / (n : ℝ) := by
      unfold gridPt; push_cast; field_simp [hnR.ne']; ring
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hh.le
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one hh]; linarith
    have hx_comb : x = (1 - θ) • gridPt R n m + θ • gridPt R n (m + 1) := by
      simp only [smul_eq_mul]
      dsimp [θ]
      have : (x - gridPt R n m) / (R / (n : ℝ)) * (gridPt R n (m + 1) - gridPt R n m) =
          x - gridPt R n m := by
        rw [hstep, div_mul_cancel₀ _ hh.ne']
      linarith
    have hmem1 : gridPt R n m ∈ Ici (0 : ℝ) := by
      show 0 ≤ gridPt R n m; unfold gridPt; positivity
    have hmem2 : gridPt R n (m + 1) ∈ Ici (0 : ℝ) := by
      show 0 ≤ gridPt R n (m + 1); unfold gridPt; positivity
    have hc := hconv.2 hmem1 hmem2 (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
    rw [← hx_comb] at hc
    simp only [smul_eq_mul] at hc
    unfold gridSlope
    simp only [hm_lt, ↓reduceIte]
    have heq : (1 - θ) * g (gridPt R n m) + θ * g (gridPt R n (m + 1)) =
        g (gridPt R n m) + (g (gridPt R n (m + 1)) - g (gridPt R n m)) / (R / (n : ℝ)) *
          (x - gridPt R n m) := by
      dsimp [θ]; field_simp [hh.ne']; ring
    linarith

private lemma hingeApprox_sub_g_le {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n)
    (hgR : ∀ c, R ≤ c → g c = 0) {ε : ℝ}
    (hmod : ∀ u ∈ Icc (0 : ℝ) R, ∀ v ∈ Icc (0 : ℝ) R, |u - v| ≤ R / (n : ℝ) → |g u - g v| ≤ ε)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) R) :
    hingeApprox g R n x - g x ≤ ε := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < R / (n : ℝ) := div_pos hR hnR
  by_cases hxR : x = R
  · rw [hxR, hgR R le_rfl, sub_zero]
    have h0 : hingeApprox g R n R = 0 := by
      unfold hingeApprox
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have htk : gridPt R n k ≤ R := by
        unfold gridPt; have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk.2
        calc ((k : ℝ) / (n : ℝ)) * R ≤ 1 * R := by gcongr; exact (div_le_one hnR).mpr hk'
          _ = R := one_mul R
      rw [max_eq_right (by linarith), mul_zero]
    rw [h0]
    have := hmod 0 ⟨le_rfl, hR.le⟩ 0 ⟨le_rfl, hR.le⟩ (by simp [hh.le])
    simpa using this
  · have hx_lt : x < R := lt_of_le_of_ne hx.2 hxR
    let m : ℕ := Nat.floor (x * (n : ℝ) / R)
    have hm_nonneg : 0 ≤ x * (n : ℝ) / R := by have := hx.1; positivity
    have hm_lt : m < n := by
      rw [Nat.floor_lt hm_nonneg, div_lt_iff₀ hR]; nlinarith
    have hxm1 : gridPt R n m ≤ x := by
      unfold gridPt
      have hfl : (m : ℝ) ≤ x * (n : ℝ) / R := Nat.floor_le hm_nonneg
      rw [div_mul_eq_mul_div, div_le_iff₀ hnR]; rw [le_div_iff₀ hR] at hfl; nlinarith
    have hxm2 : x ≤ gridPt R n (m + 1) := by
      unfold gridPt
      have hfl : x * (n : ℝ) / R < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hR] at hfl; rw [div_mul_eq_mul_div, le_div_iff₀ hnR]
      push_cast; nlinarith
    rw [hingeApprox_eq_secant hR hn (hgR R le_rfl) hm_lt hxm1 hxm2]
    set θ : ℝ := (x - gridPt R n m) / (R / (n : ℝ))
    have hstep : gridPt R n (m + 1) - gridPt R n m = R / (n : ℝ) := by
      unfold gridPt; push_cast; field_simp [hnR.ne']; ring
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hh.le
    have hθ1 : θ ≤ 1 := by rw [div_le_one hh]; linarith
    have hmem1 : gridPt R n m ∈ Icc (0 : ℝ) R := by
      refine ⟨by unfold gridPt; positivity, ?_⟩
      unfold gridPt
      have : (m : ℝ) ≤ n := by exact_mod_cast hm_lt.le
      calc ((m : ℝ) / (n : ℝ)) * R ≤ 1 * R := by gcongr; exact (div_le_one hnR).mpr this
        _ = R := one_mul R
    have hmem2 : gridPt R n (m + 1) ∈ Icc (0 : ℝ) R := by
      refine ⟨by unfold gridPt; positivity, ?_⟩
      unfold gridPt
      have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      calc (((m + 1 : ℕ) : ℝ) / (n : ℝ)) * R ≤ 1 * R := by gcongr; exact (div_le_one hnR).mpr this
        _ = R := one_mul R
    have hd1 : |gridPt R n m - x| ≤ R / (n : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hd2 : |gridPt R n (m + 1) - x| ≤ R / (n : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hm1 := (abs_le.mp (hmod _ hmem1 x hx hd1)).2
    have hm2 := (abs_le.mp (hmod _ hmem2 x hx hd2)).2
    unfold gridSlope
    simp only [hm_lt, ↓reduceIte]
    have heq : g (gridPt R n m) +
        (g (gridPt R n (m + 1)) - g (gridPt R n m)) / (R / (n : ℝ)) * (x - gridPt R n m) - g x =
        (1 - θ) * (g (gridPt R n m) - g x) + θ * (g (gridPt R n (m + 1)) - g x) := by
      dsimp [θ]; field_simp [hh.ne']; ring
    rw [heq]
    nlinarith

/-- **General Choquet Lifting Theorem (Zero Axioms)**:
Any discrete-to-continuous inequality that holds on all hinge extreme rays `c ↦ max (a - c) 0`
automatically lifts to EVERY convex, non-increasing, continuous, compactly supported function
`g : ℝ → ℝ` on `[0, ∞)`! -/
theorem choquet_lift {ι : Type*} (S : Finset ι) (w : ι → ℝ) (c : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, 0 ≤ c i)
    (ρ : ℝ → ℝ) (hρ_nonneg : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hρ_int : ∀ R, 0 ≤ R → IntervalIntegrable ρ volume 0 R)
    (hray : ∀ a : ℝ, 0 ≤ a →
      ∑ i ∈ S, w i * max (a - c i) 0 ≤ ∫ t in (0 : ℝ)..a, ρ t * (a - t))
    {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hconv : ConvexOn ℝ (Ici 0) g) (hanti : AntitoneOn g (Ici 0))
    (hcont : ContinuousOn g (Ici 0)) (hgR : ∀ t, R ≤ t → g t = 0) :
    ∑ i ∈ S, w i * g (c i) ≤ ∫ t in (0 : ℝ)..R, ρ t * g t := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · rw [intervalIntegral.integral_same]
    have h0 : ∑ i ∈ S, w i * g (c i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hgR (c i) (hc i hi), mul_zero]
    rw [h0]
  · -- Prove `∑ w_i g(c_i) ≤ ∫_0^R ρ g + δ` for every `δ > 0`:
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hρ_intR := hρ_int R hR_pos.le
    have hI_nonneg : 0 ≤ ∫ t in (0 : ℝ)..R, ρ t :=
      intervalIntegral.integral_nonneg hR_pos.le fun t ht => hρ_nonneg t ht.1
    set ε : ℝ := δ / ((∫ t in (0 : ℝ)..R, ρ t) + 1)
    have hε : 0 < ε := by positivity
    -- Uniform continuity of `g` on compact `[0, R]`:
    have hg_cont : ContinuousOn g (Icc 0 R) :=
      hcont.mono (fun t ht => ht.1)
    have hg_uc : UniformContinuousOn g (Icc 0 R) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
    rw [Metric.uniformContinuousOn_iff] at hg_uc
    obtain ⟨η, hη, hη_mod⟩ := hg_uc ε hε
    obtain ⟨n, hn_gt⟩ := exists_nat_gt (R / η)
    have hn_pos : 0 < n := by
      by_contra h
      have hn0 : n = 0 := by omega
      subst hn0; simp at hn_gt
      have : 0 < R / η := div_pos hR_pos hη
      linarith
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hstep_lt : R / (n : ℝ) < η := by
      rw [div_lt_iff₀ hnR]
      rw [div_lt_iff₀ hη] at hn_gt
      nlinarith
    have hmod : ∀ u ∈ Icc (0 : ℝ) R, ∀ v ∈ Icc (0 : ℝ) R,
        |u - v| ≤ R / (n : ℝ) → |g u - g v| ≤ ε := by
      intro u hu v hv huv
      have hdist : dist u v < η := by
        rw [Real.dist_eq]; exact lt_of_le_of_lt huv hstep_lt
      exact le_of_lt (by simpa [Real.dist_eq] using hη_mod u hu v hv hdist)
    -- Step 1: `∑ w_i g(c_i) ≤ ∑ w_i hingeApprox(c_i)`:
    have hstep1 : ∑ i ∈ S, w i * g (c i) ≤ ∑ i ∈ S, w i * hingeApprox g R n (c i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_left (g_le_hingeApprox hR_pos hn_pos hconv hgR (hc i hi)) (hw i hi)
    -- Step 2: Apply `hray` term-by-term to the nonnegative hinge combination:
    have hstep2 : ∑ i ∈ S, w i * hingeApprox g R n (c i) ≤
        ∫ t in (0 : ℝ)..R, ρ t * hingeApprox g R n t := by
      have hswap : ∑ i ∈ S, w i * hingeApprox g R n (c i) =
          ∑ k ∈ Finset.Icc 1 n, hingeWeight g R n k *
            ∑ i ∈ S, w i * max (gridPt R n k - c i) 0 := by
        unfold hingeApprox
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [hswap]
      have hray_sum : ∑ k ∈ Finset.Icc 1 n, hingeWeight g R n k *
            ∑ i ∈ S, w i * max (gridPt R n k - c i) 0 ≤
          ∑ k ∈ Finset.Icc 1 n, hingeWeight g R n k *
            ∫ t in (0 : ℝ)..(gridPt R n k), ρ t * (gridPt R n k - t) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hα : 0 ≤ hingeWeight g R n k := hingeWeight_nonneg hR_pos hn_pos hconv hanti hk
        have htk : 0 ≤ gridPt R n k := by unfold gridPt; positivity
        exact mul_le_mul_of_nonneg_left (hray (gridPt R n k) htk) hα
      -- Rewrite each `∫_0^{t_k} ρ(t) (t_k - t) dt = ∫_0^R ρ(t) max(t_k - t, 0) dt`:
      have htrunc : ∀ k ∈ Finset.Icc 1 n,
          ∫ t in (0 : ℝ)..(gridPt R n k), ρ t * (gridPt R n k - t) =
            ∫ t in (0 : ℝ)..R, ρ t * max (gridPt R n k - t) 0 := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have htk0 : 0 ≤ gridPt R n k := by unfold gridPt; positivity
        have htkR : gridPt R n k ≤ R := by
          unfold gridPt; have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk.2
          calc ((k : ℝ) / (n : ℝ)) * R ≤ 1 * R := by gcongr; exact (div_le_one hnR).mpr hk'
            _ = R := one_mul R
        have hint_full : IntervalIntegrable
            (fun t => ρ t * max (gridPt R n k - t) 0) volume 0 R :=
          hρ_intR.mul_continuousOn (by fun_prop)
        have hint1 : IntervalIntegrable
            (fun t => ρ t * max (gridPt R n k - t) 0) volume 0 (gridPt R n k) :=
          hint_full.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨htk0, htkR⟩)))
        have hint2 : IntervalIntegrable
            (fun t => ρ t * max (gridPt R n k - t) 0) volume (gridPt R n k) R :=
          hint_full.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨htk0, htkR⟩)))
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        have hright : ∫ t in (gridPt R n k)..R, ρ t * max (gridPt R n k - t) 0 = 0 := by
          have h0 : ∫ t in (gridPt R n k)..R, ρ t * max (gridPt R n k - t) 0 =
              ∫ _ in (gridPt R n k)..R, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [uIcc_of_le htkR] at ht
            rw [max_eq_right (by linarith [ht.1]), mul_zero]
          rw [h0, intervalIntegral.integral_zero]
        rw [hright, add_zero]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le htk0] at ht
        rw [max_eq_left (by linarith [ht.2])]
      have hcomb_int : ∑ k ∈ Finset.Icc 1 n, hingeWeight g R n k *
            ∫ t in (0 : ℝ)..(gridPt R n k), ρ t * (gridPt R n k - t) =
          ∫ t in (0 : ℝ)..R, ρ t * hingeApprox g R n t := by
        have h1 : ∑ k ∈ Finset.Icc 1 n, hingeWeight g R n k *
              ∫ t in (0 : ℝ)..(gridPt R n k), ρ t * (gridPt R n k - t) =
            ∑ k ∈ Finset.Icc 1 n,
              ∫ t in (0 : ℝ)..R, ρ t * (hingeWeight g R n k * max (gridPt R n k - t) 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [htrunc k hk, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_; ring
        have hsum_int : ∀ (T : Finset ℕ),
            ∑ k ∈ T, ∫ t in (0 : ℝ)..R, ρ t * (hingeWeight g R n k * max (gridPt R n k - t) 0) =
              ∫ t in (0 : ℝ)..R,
                ∑ k ∈ T, ρ t * (hingeWeight g R n k * max (gridPt R n k - t) 0) := by
          intro T
          refine Finset.induction_on T (by simp) fun a s ha ih => ?_
          rw [Finset.sum_insert ha, ih]
          have hia : IntervalIntegrable
              (fun t => ρ t * (hingeWeight g R n a * max (gridPt R n a - t) 0)) volume 0 R :=
            hρ_intR.mul_continuousOn (by fun_prop)
          have his : IntervalIntegrable
              (fun t => ∑ k ∈ s, ρ t * (hingeWeight g R n k * max (gridPt R n k - t) 0))
              volume 0 R := by
            have hcont_s : Continuous
                (fun t => ∑ k ∈ s, hingeWeight g R n k * max (gridPt R n k - t) 0) := by
              fun_prop
            have heq : (fun t => ∑ k ∈ s, ρ t * (hingeWeight g R n k * max (gridPt R n k - t) 0)) =
                fun t => ρ t * ∑ k ∈ s, hingeWeight g R n k * max (gridPt R n k - t) 0 := by
              ext t; rw [Finset.mul_sum]
            rw [heq]
            exact hρ_intR.mul_continuousOn hcont_s.continuousOn
          rw [← intervalIntegral.integral_add hia his]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [Finset.sum_insert ha]
        rw [h1, hsum_int]
        refine intervalIntegral.integral_congr fun t _ => ?_
        unfold hingeApprox; rw [Finset.mul_sum]
      linarith
    -- Step 3: `∫_0^R ρ * hingeApprox ≤ ∫_0^R ρ * g + δ`:
    have hstep3 : ∫ t in (0 : ℝ)..R, ρ t * hingeApprox g R n t ≤
        (∫ t in (0 : ℝ)..R, ρ t * g t) + δ := by
      have hint_g : IntervalIntegrable (fun t => ρ t * g t) volume 0 R :=
        hρ_intR.mul_continuousOn (by rwa [uIcc_of_le hR_pos.le])
      have hint_gn : IntervalIntegrable (fun t => ρ t * hingeApprox g R n t) volume 0 R := by
        have hcont_gn : Continuous (hingeApprox g R n) := by
          unfold hingeApprox; fun_prop
        exact hρ_intR.mul_continuousOn hcont_gn.continuousOn
      have hle_pt : ∀ t ∈ Icc (0 : ℝ) R,
          ρ t * hingeApprox g R n t ≤ ρ t * g t + ε * ρ t := by
        intro t ht
        have hdiff := hingeApprox_sub_g_le hR_pos hn_pos hgR hmod ht
        have hρt := hρ_nonneg t ht.1
        nlinarith
      have hint_eps : IntervalIntegrable (fun t => ε * ρ t) volume 0 R := hρ_intR.const_mul ε
      have hmono := intervalIntegral.integral_mono_on hR_pos.le hint_gn
        (hint_g.add hint_eps) hle_pt
      rw [intervalIntegral.integral_add hint_g hint_eps,
        intervalIntegral.integral_const_mul] at hmono
      have hε_bound : ε * ∫ t in (0 : ℝ)..R, ρ t ≤ δ := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    linarith

/-- **Master Choquet Theorem for ALL `d ≥ 6`**:
For every `d ≥ 6`, every `N : ℕ`, and every convex, non-increasing, continuous `g : ℝ → ℝ`
vanishing on `[R, ∞)`,
`∑_{ℓ < N} d_d(ℓ) g(c_d(ℓ)) ≤ (1 / (d - 2)!) ∫_0^R c^((d-3)/2) g(c) dc`. -/
theorem harmonic_choquet_bound_d_ge_6 {d : ℕ} (hd : 6 ≤ d) (N : ℕ)
    {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hconv : ConvexOn ℝ (Ici 0) g) (hanti : AntitoneOn g (Ici 0))
    (hcont : ContinuousOn g (Ici 0)) (hgR : ∀ c, R ≤ c → g c = 0) :
    ∑ ℓ ∈ Finset.range N, harmonicDim d ℓ * g (centrifugal d ℓ) ≤
      (1 / (Nat.factorial (d - 2) : ℝ)) * ∫ c in (0 : ℝ)..R, c ^ (((d : ℝ) - 3) / 2) * g c := by
  have hd3 : 3 ≤ d := by omega
  have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
  let ρ : ℝ → ℝ := fun c => (1 / (Nat.factorial (d - 2) : ℝ)) * c ^ (((d : ℝ) - 3) / 2)
  have h := choquet_lift (Finset.range N) (harmonicDim d) (centrifugal d)
    (fun ℓ _ => harmonicDim_nonneg hd3 ℓ)
    (fun ℓ _ => centrifugal_nonneg hd3 ℓ)
    ρ
    (fun t ht => mul_nonneg (by positivity) (Real.rpow_nonneg ht _))
    (fun T _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < ((d : ℝ) - 3) / 2)).const_mul _)
    (fun a ha => by
      have hint := integral_extreme_ray hd3 ha
      have hconv_int : ∫ t in (0 : ℝ)..a, ρ t * (a - t) =
          (1 / (Nat.factorial (d - 2) : ℝ)) *
            ∫ c in (0 : ℝ)..a, c ^ (((d : ℝ) - 3) / 2) * (a - c) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_; dsimp [ρ]; ring
      rw [hconv_int, hint]
      exact extreme_ray_le_d_ge_6 hd N ha)
    hR hconv hanti hcont hgR
  have hrhs : ∫ t in (0 : ℝ)..R, ρ t * g t =
      (1 / (Nat.factorial (d - 2) : ℝ)) * ∫ c in (0 : ℝ)..R, c ^ (((d : ℝ) - 3) / 2) * g c := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_; dsimp [ρ]; ring
  rwa [hrhs] at h

/-- **Master Choquet Theorem for 3D Non-`s`-Wave (`d = 3, ℓ ≥ 1`)**:
For every `N : ℕ` and every convex, non-increasing, continuous `g : ℝ → ℝ` vanishing on `[R, ∞)`,
`∑_{ℓ=1}^N (2ℓ + 1) g(ℓ(ℓ + 1)) ≤ ∫_0^R g(c) dc`. -/
theorem harmonic_choquet_bound_3d_non_swave (N : ℕ)
    {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hconv : ConvexOn ℝ (Ici 0) g) (hanti : AntitoneOn g (Ici 0))
    (hcont : ContinuousOn g (Ici 0)) (hgR : ∀ c, R ≤ c → g c = 0) :
    ∑ ℓ ∈ Finset.Icc 1 N, (2 * (ℓ : ℝ) + 1) * g ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ≤
      ∫ c in (0 : ℝ)..R, g c := by
  have h := choquet_lift (Finset.Icc 1 N)
    (fun ℓ => 2 * (ℓ : ℝ) + 1) (fun ℓ => (ℓ : ℝ) * ((ℓ : ℝ) + 1))
    (fun ℓ _ => by positivity)
    (fun ℓ _ => by positivity)
    (fun _ => 1)
    (fun _ _ => zero_le_one)
    (fun T _ => intervalIntegrable_const)
    (fun a ha => by
      have hint : ∫ t in (0 : ℝ)..a, (1 : ℝ) * (a - t) = a ^ 2 / 2 := by
        simp_rw [one_mul]
        have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 a :=
          continuous_id.intervalIntegrable 0 a
        rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
          intervalIntegral.integral_const, integral_id]
        simp only [sub_zero, smul_eq_mul]; ring
      rw [hint]
      exact extreme_ray_le_3d_non_swave N ha)
    hR hconv hanti hcont hgR
  simpa only [one_mul] using h

end RadialLiebThirring
