module

public import MassGap.Infrared.Discriminating

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory
open scoped BigOperators
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.Infrared

theorem asymptotic_loses_hessian_control {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    ∃ (r r' r'' : ℝ → ℝ),
      (∀ x, HasDerivAt r (r' x) x) ∧
      (∀ x, HasDerivAt r' (r'' x) x) ∧
      (∀ x, |r x| ≤ ε) ∧
      (∀ x, |r' x| ≤ ε) ∧
      (∃ xPos, M < -2 * r'' xPos) ∧
      (∃ xNeg, -2 * r'' xNeg < -M) := by
  let K : ℝ := max 1 (M / ε + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hKM : M < ε * K := by
    have h2 : M / ε + 1 ≤ K := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left h2 hε.le
    rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one] at hmul
    linarith
  let r : ℝ → ℝ := fun x => (ε / K) * Real.sin (K * x)
  let r' : ℝ → ℝ := fun x => ε * Real.cos (K * x)
  let r'' : ℝ → ℝ := fun x => -(ε * K) * Real.sin (K * x)
  refine ⟨r, r', r'', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 : HasDerivAt (fun t => K * t) K x := by
      simpa using (hasDerivAt_id' x).const_mul K
    convert (h1.sin.const_mul (ε / K)) using 1
    dsimp only [r']
    field_simp [hKpos.ne']
  · intro x
    have h1 : HasDerivAt (fun t => K * t) K x := by
      simpa using (hasDerivAt_id' x).const_mul K
    convert (h1.cos.const_mul ε) using 1
    dsimp only [r'']
    ring
  · intro x
    dsimp only [r]
    rw [abs_mul, abs_of_pos (div_pos hε hKpos)]
    have hsin : |Real.sin (K * x)| ≤ 1 := Real.abs_sin_le_one _
    have hdiv : ε / K ≤ ε := div_le_self hε.le hK1
    calc (ε / K) * |Real.sin (K * x)| ≤ (ε / K) * 1 :=
          mul_le_mul_of_nonneg_left hsin (div_pos hε hKpos).le
      _ = ε / K := mul_one _
      _ ≤ ε := hdiv
  · intro x
    dsimp only [r']
    rw [abs_mul, abs_of_pos hε]
    calc ε * |Real.cos (K * x)| ≤ ε * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hε.le
      _ = ε := mul_one _
  · refine ⟨Real.pi / (2 * K), ?_⟩
    dsimp only [r'']
    have harg : K * (Real.pi / (2 * K)) = Real.pi / 2 := by field_simp [hKpos.ne']
    rw [harg, Real.sin_pi_div_two]
    linarith
  · refine ⟨-(Real.pi / (2 * K)), ?_⟩
    dsimp only [r'']
    have harg : K * (-(Real.pi / (2 * K))) = -(Real.pi / 2) := by field_simp [hKpos.ne']
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
    linarith

def su2GaugeOrbit (σ t : ℝ) : SU2 :=
  su2Link1 t * su2Link2 (-σ * t)

theorem su2_gauge_orbit_acceleration (σ : ℝ) :
    (∀ t, (su2GaugeOrbit σ t).1 3 = -(Real.sin (t / 2) * Real.sin (σ * t / 2))) ∧
    HasDerivAt (fun t => (su2GaugeOrbit σ t).1 3) 0 0 ∧
    HasDerivAt (fun t => -(1 / 2 : ℝ) * (Real.cos (t / 2) * Real.sin (σ * t / 2) +
        σ * Real.sin (t / 2) * Real.cos (σ * t / 2))) (-σ / 2) 0 := by
  have hcoord : ∀ t, (su2GaugeOrbit σ t).1 3 = -(Real.sin (t / 2) * Real.sin (σ * t / 2)) := by
    intro t
    simp only [su2GaugeOrbit, su2_mul_val, SU2.qmul, su2Link1, su2Link2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hneg : -σ * t / 2 = -(σ * t / 2) := by ring
    rw [hneg, Real.sin_neg]
    ring
  refine ⟨hcoord, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t => t / 2) (1 / 2 : ℝ) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).div_const 2
    have h2 : HasDerivAt (fun t => σ * t / 2) (σ / 2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul σ).div_const 2
    have hprod := (h1.sin.mul h2.sin).neg
    convert hprod.congr_of_eventuallyEq (Eventually.of_forall hcoord) using 1
    simp
  · have h1 : HasDerivAt (fun t => t / 2) (1 / 2 : ℝ) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).div_const 2
    have h2 : HasDerivAt (fun t => σ * t / 2) (σ / 2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul σ).div_const 2
    have ha := h1.cos.mul h2.sin
    have hb := (h1.sin.const_mul σ).mul h2.cos
    convert (ha.add hb).const_mul (-(1 / 2 : ℝ)) using 1
    simp; ring

theorem nonabelian_gauge_orbit_hessian_both_signs {g : Vec 3} (hg : g ≠ 0) :
    (∃ ωu ωv : Vec 3, 0 < g ⬝ᵥ su2Bracket ωu ωv) ∧
    (∃ ωu ωv : Vec 3, g ⬝ᵥ su2Bracket ωu ωv < 0) := by
  have hex : ∃ a : Fin 3, g a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg (funext hall)
  obtain ⟨a, ha⟩ := hex

  have hpos : ∃ ωu ωv : Vec 3, 0 < g ⬝ᵥ su2Bracket ωu ωv := by
    fin_cases a
    · refine ⟨![0, g 0, 0], ![0, 0, 1], ?_⟩
      simp [dotProduct, Fin.sum_univ_three, su2Bracket]
      exact ha
    · refine ⟨![0, 0, g 1], ![1, 0, 0], ?_⟩
      simp [dotProduct, Fin.sum_univ_three, su2Bracket]
      exact ha
    · refine ⟨![g 2, 0, 0], ![0, 1, 0], ?_⟩
      simp [dotProduct, Fin.sum_univ_three, su2Bracket]
      exact ha
  obtain ⟨ωu, ωv, hgt⟩ := hpos
  refine ⟨⟨ωu, ωv, hgt⟩, ⟨ωu, -ωv, ?_⟩⟩
  have hneg : g ⬝ᵥ su2Bracket ωu (-ωv) = -(g ⬝ᵥ su2Bracket ωu ωv) := by
    simp [dotProduct, Fin.sum_univ_three, su2Bracket]; ring
  linarith

def noncommBg (α : ℝ) : Fin 3 → Vec 3
  | 0 => ![α, 0, 0]
  | 1 => ![0, α, 0]
  | 2 => 0

def noncommHorizDir : Fin 3 → Vec 3
  | 0 => ![0, 1, 0]
  | 1 => ![1, 0, 0]
  | 2 => 0

theorem greensite_noncommuting_negative_hessian {μ α : ℝ} (hμ : 0 < μ) (hα : α ≠ 0) :
    (∀ a : Fin 3, (∑ i : Fin 3, su2Bracket (noncommBg α i) (noncommHorizDir i) a) = 0) ∧
    (∀ i j a : Fin 3,
      su2Bracket (noncommBg α i) (noncommHorizDir j) a -
      su2Bracket (noncommBg α j) (noncommHorizDir i) a = 0) ∧
    (∀ t : ℝ,
      let At : Fin 3 → Vec 3 := fun i a => noncommBg α i a + t * noncommHorizDir i a
      μ * ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (fieldStrengthVec 0 0 (At i) (At j)) ⬝ᵥ (fieldStrengthVec 0 0 (At i) (At j))) =
      μ * (α ^ 2 - t ^ 2) ^ 2) ∧
    HasDerivAt (fun t : ℝ => -4 * μ * t * (α ^ 2 - t ^ 2)) (-4 * μ * α ^ 2) 0 ∧
    -4 * μ * α ^ 2 < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    fin_cases a <;>
      simp [Fin.sum_univ_three, noncommBg, noncommHorizDir, su2Bracket]
  · intro i j a
    fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [noncommBg, noncommHorizDir, su2Bracket]
  · intro t
    dsimp only
    simp only [Fin.sum_univ_three, dotProduct, fieldStrengthVec, noncommBg, noncommHorizDir,
      su2Bracket, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have h1 : HasDerivAt (fun t : ℝ => -4 * μ * t) (-4 * μ) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-4 * μ)
    have h2 : HasDerivAt (fun t : ℝ => α ^ 2 - t ^ 2) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) (α ^ 2)).sub ((hasDerivAt_id' (0 : ℝ)).pow 2) using 1
      simp
    convert h1.mul h2 using 1
    ring
  · have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    nlinarith

theorem vacuum_hessian_ibp_bound {κ V Hcross Lcross B M2 Qmix ε1 ε2 : ℝ}
    (hκ : 0 < κ) (hε1 : 0 < ε1) (hε2 : 0 < ε2)
    (hB : 0 ≤ B) (hM2 : 0 ≤ M2) (hQ : 0 ≤ Qmix)
    (hibp : V = 2 * κ ^ 2 * (Hcross + Lcross))
    (hH : (κ ^ 2 * Hcross) ^ 2 ≤ B * (κ ^ 2 * Qmix))
    (hL : (κ ^ 2 * Lcross) ^ 2 ≤ M2 * (κ ^ 2 * Qmix)) :
    |V| ≤ ε1 * B + ε2 * M2 + κ ^ 2 * (ε1⁻¹ + ε2⁻¹) * Qmix := by
  have h1 : 2 * |κ ^ 2 * Hcross| ≤ ε1 * B + ε1⁻¹ * (κ ^ 2 * Qmix) := by
    have hsq : 0 ≤ (Real.sqrt (ε1 * B) - Real.sqrt (ε1⁻¹ * (κ ^ 2 * Qmix))) ^ 2 := sq_nonneg _
    have hprod : (ε1 * B) * (ε1⁻¹ * (κ ^ 2 * Qmix)) = B * (κ ^ 2 * Qmix) := by
      field_simp [hε1.ne']
    have habs : |κ ^ 2 * Hcross| ≤ Real.sqrt (ε1 * B) * Real.sqrt (ε1⁻¹ * (κ ^ 2 * Qmix)) := by
      rw [← Real.sqrt_mul (mul_nonneg hε1.le hB), hprod]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hH)
    rw [sub_sq, Real.sq_sqrt (mul_nonneg hε1.le hB),
      Real.sq_sqrt (mul_nonneg (inv_pos.mpr hε1).le (by positivity))] at hsq
    linarith
  have h2 : 2 * |κ ^ 2 * Lcross| ≤ ε2 * M2 + ε2⁻¹ * (κ ^ 2 * Qmix) := by
    have hsq : 0 ≤ (Real.sqrt (ε2 * M2) - Real.sqrt (ε2⁻¹ * (κ ^ 2 * Qmix))) ^ 2 := sq_nonneg _
    have hprod : (ε2 * M2) * (ε2⁻¹ * (κ ^ 2 * Qmix)) = M2 * (κ ^ 2 * Qmix) := by
      field_simp [hε2.ne']
    have habs : |κ ^ 2 * Lcross| ≤ Real.sqrt (ε2 * M2) * Real.sqrt (ε2⁻¹ * (κ ^ 2 * Qmix)) := by
      rw [← Real.sqrt_mul (mul_nonneg hε2.le hM2), hprod]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hL)
    rw [sub_sq, Real.sq_sqrt (mul_nonneg hε2.le hM2),
      Real.sq_sqrt (mul_nonneg (inv_pos.mpr hε2).le (by positivity))] at hsq
    linarith
  have htri : |V| ≤ 2 * |κ ^ 2 * Hcross| + 2 * |κ ^ 2 * Lcross| := by
    rw [hibp, show 2 * κ ^ 2 * (Hcross + Lcross) =
        2 * (κ ^ 2 * Hcross) + 2 * (κ ^ 2 * Lcross) by ring]
    calc |2 * (κ ^ 2 * Hcross) + 2 * (κ ^ 2 * Lcross)|
        ≤ |2 * (κ ^ 2 * Hcross)| + |2 * (κ ^ 2 * Lcross)| := abs_add_le _ _
      _ = 2 * |κ ^ 2 * Hcross| + 2 * |κ ^ 2 * Lcross| := by
          rw [abs_mul 2, abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end YMMassGap.Infrared
