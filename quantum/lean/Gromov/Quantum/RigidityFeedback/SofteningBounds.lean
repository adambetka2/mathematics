module

public import Gromov.Quantum.Softening
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Set Real Filter Topology Finset MeasureTheory
open Gromov.Quantum.Softening

namespace Gromov.Quantum.RigidityFeedback.SofteningBounds

def majorantU (b : ℝ) : ℝ := 1 - Real.sqrt (1 - 16 * b / 3)

def majorantH (a b : ℝ) : ℝ := majorantU b ^ 2 / 2 + majorantU b ^ 2 / (a - majorantU b)

theorem majorantU_nonneg {b : ℝ} (hb0 : 0 ≤ b) (_hb1 : b ≤ 3 / 16) : 0 ≤ majorantU b := by
  unfold majorantU
  have hle : Real.sqrt (1 - 16 * b / 3) ≤ 1 := by
    calc Real.sqrt (1 - 16 * b / 3) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  linarith

theorem majorantU_mono {b₁ b₂ : ℝ} (h12 : b₁ ≤ b₂) (_hb2 : b₂ ≤ 3 / 16) :
    majorantU b₁ ≤ majorantU b₂ := by
  unfold majorantU
  have hsq : Real.sqrt (1 - 16 * b₂ / 3) ≤ Real.sqrt (1 - 16 * b₁ / 3) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

theorem majorantH_mono_U {a u₁ u₂ : ℝ} (hu1 : 0 ≤ u₁) (h12 : u₁ ≤ u₂) (hu2a : u₂ < a) :
    u₁ ^ 2 / 2 + u₁ ^ 2 / (a - u₁) ≤ u₂ ^ 2 / 2 + u₂ ^ 2 / (a - u₂) := by
  have hsq : u₁ ^ 2 ≤ u₂ ^ 2 := pow_le_pow_left₀ hu1 h12 2
  have hpos1 : 0 < a - u₂ := sub_pos.mpr hu2a
  have hpos2 : a - u₂ ≤ a - u₁ := by linarith
  have hdiv : u₁ ^ 2 / (a - u₁) ≤ u₂ ^ 2 / (a - u₂) :=
    (div_le_div_of_nonneg_right hsq (by linarith)).trans
      (div_le_div_of_nonneg_left (sq_nonneg u₂) hpos1 hpos2)
  linarith

theorem slope_bound_1_800 {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 800) :
    majorantU b ≤ 1 / 12 ∧
    (2 / 9 : ℝ) * (majorantU b / (1 / 3 - majorantU b)) ^ 2 ≤ 2 / 81 := by
  have hU_nn : 0 ≤ majorantU b := majorantU_nonneg hb0 (by linarith)
  have hU_le : majorantU b ≤ 1 / 12 := by
    unfold majorantU
    have hsq : (11 / 12 : ℝ) ≤ Real.sqrt (1 - 16 * b / 3) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 12)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  refine ⟨hU_le, ?_⟩
  have hden : 1 / 4 ≤ 1 / 3 - majorantU b := by linarith
  have hrat : majorantU b / (1 / 3 - majorantU b) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsq : (majorantU b / (1 / 3 - majorantU b)) ^ 2 ≤ (1 / 3) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hU_nn (by linarith)) hrat 2
  linarith

theorem majorantH_rational_bounds :
    majorantH (1 / 3) (1 / 16) < 1 / 4 ∧
    majorantH (2 / 9) (1 / 25) < 13 / 100 ∧
    majorantH (2 / 9) (1 / 20) < 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have hU_nn : 0 ≤ majorantU (1 / 16) := majorantU_nonneg (by norm_num) (by norm_num)
    have hU_lt : majorantU (1 / 16) < 23 / 125 := by
      unfold majorantU
      have hsq : (102 / 125 : ℝ) < Real.sqrt (1 - 16 * (1 / 16) / 3) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 102 / 125)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hmono := majorantH_mono_U (a := 1 / 3) hU_nn hU_lt.le (by norm_num)
    unfold majorantH
    have hnum : (23 / 125 : ℝ) ^ 2 / 2 + (23 / 125 : ℝ) ^ 2 / (1 / 3 - 23 / 125) < 1 / 4 := by
      norm_num
    linarith
  · have hU_nn : 0 ≤ majorantU (1 / 25) := majorantU_nonneg (by norm_num) (by norm_num)
    have hU_lt : majorantU (1 / 25) < 57 / 500 := by
      unfold majorantU
      have hsq : (443 / 500 : ℝ) < Real.sqrt (1 - 16 * (1 / 25) / 3) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 443 / 500)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hmono := majorantH_mono_U (a := 2 / 9) hU_nn hU_lt.le (by norm_num)
    unfold majorantH
    have hnum : (57 / 500 : ℝ) ^ 2 / 2 + (57 / 500 : ℝ) ^ 2 / (2 / 9 - 57 / 500) < 13 / 100 := by
      norm_num
    linarith
  · have hU_nn : 0 ≤ majorantU (1 / 20) := majorantU_nonneg (by norm_num) (by norm_num)
    have hU_lt : majorantU (1 / 20) < 18 / 125 := by
      unfold majorantU
      have hsq : (107 / 125 : ℝ) < Real.sqrt (1 - 16 * (1 / 20) / 3) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 107 / 125)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hmono := majorantH_mono_U (a := 2 / 9) hU_nn hU_lt.le (by norm_num)
    unfold majorantH
    have hnum : (18 / 125 : ℝ) ^ 2 / 2 + (18 / 125 : ℝ) ^ 2 / (2 / 9 - 18 / 125) < 1 / 3 := by
      norm_num
    linarith

theorem graph_stiffness_ratio {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 50) :
    ∀ k : ℕ, 6 ≤ k → ((k : ℝ) ^ 2 / 4) * q ^ k ≤ 9 * q ^ 6 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : ((↑(m + 1) : ℝ) ^ 2 / 4) * q ^ (m + 1) ≤ ((m : ℝ) ^ 2 / 4) * q ^ m := by
      rw [pow_succ q m]
      have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
      have hratio : ((↑(m + 1) : ℝ) ^ 2 / 4) * q ≤ (m : ℝ) ^ 2 / 4 := by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hq1 (sq_nonneg ((m : ℝ) + 1))]
      have hqm : 0 ≤ q ^ m := pow_nonneg hq0 m
      have := mul_le_mul_of_nonneg_right hratio hqm
      linarith
    exact hstep.trans ih

theorem eq2_numerical_bound :
    ((1 / 50 : ℝ) ^ (10 : ℕ)) / (1 - (1 / 50 : ℝ) ^ (4 : ℕ)) < 1025 / (10 : ℝ) ^ (20 : ℕ) := by
  norm_num

theorem eq3_grid_instantiation {c Cb b : ℝ} {N₀ : ℕ} (m : ℕ → ℝ)
    (hCb : 0 ≤ Cb) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 25) (hN : 6 ≤ N₀)
    (hfloor : ∀ i, 2 ≤ m i)
    (herr : ∀ i : ℕ,
      |m i - c| ≤ Cb / ((N₀ : ℝ) + 2 * i) ^ 2 +
        19 * (20 * b) ^ (((2 * (N₀ + 2 * i) - 2 : ℕ) : ℝ) / 3)) (n : ℕ) :
    let r : ℝ := 20 * b
    ∑ i ∈ range n, Softening.loss (m i) (m (i + 1)) ≤
      Cb / (2 * ((N₀ : ℝ) - 2)) +
      (19 * r ^ (((2 * N₀ - 2 : ℕ) : ℝ) / 3)) / (1 - r ^ (4 / 3 : ℝ)) := by
  dsimp only
  set r : ℝ := 20 * b
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hr1 : r ≤ 4 / 5 := by dsimp only [r]; linarith
  have hr43_nn : 0 ≤ r ^ (4 / 3 : ℝ) := rpow_nonneg hr0 _
  have hr43_lt : r ^ (4 / 3 : ℝ) < 1 := by
    rcases hr0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_rpow (by norm_num)]; norm_num
    · exact rpow_lt_one hr0 (by linarith) (by norm_num)
  have hD_nn : 0 ≤ 19 * r ^ (((2 * N₀ - 2 : ℕ) : ℝ) / 3) := by positivity
  have hN2 : (2 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 2 < N₀ by omega)
  refine Softening.grid_total (c := c) (C := Cb) (D := 19 * r ^ (((2 * N₀ - 2 : ℕ) : ℝ) / 3))
    (r := r ^ (4 / 3 : ℝ)) (N := (N₀ : ℝ)) m hCb hD_nn hr43_nn hr43_lt hN2 hfloor ?_ n
  intro i
  refine (herr i).trans ?_
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [mul_assoc]
  congr 1
  rcases hr0.eq_or_lt with h0 | hpos
  · have hpos1 : (0 : ℝ) < ((2 * (N₀ + 2 * i) - 2 : ℕ) : ℝ) / 3 := by
      have : 0 < 2 * (N₀ + 2 * i) - 2 := by omega
      exact div_pos (by exact_mod_cast this) (by norm_num)
    have hpos2 : (0 : ℝ) < ((2 * N₀ - 2 : ℕ) : ℝ) / 3 := by
      have : 0 < 2 * N₀ - 2 := by omega
      exact div_pos (by exact_mod_cast this) (by norm_num)
    rw [← h0, zero_rpow hpos1.ne', zero_rpow hpos2.ne', zero_mul]
  · rw [← rpow_natCast (r ^ (4 / 3 : ℝ)) i, ← rpow_mul hr0, ← rpow_add hpos]
    congr 1
    have hnat : 2 * (N₀ + 2 * i) - 2 = (2 * N₀ - 2) + 4 * i := by omega
    rw [hnat]
    push_cast
    ring

theorem momentum_3d {L H_star P_star : ℝ} (hL : 0 < L) (hH : 0 ≤ H_star) (hP : 0 ≤ P_star)
    (p d : Fin 3 → ℝ)
    (hp : ∑ i : Fin 3, p i ^ 2 ≤ P_star ^ 2)
    (hplus : ∀ i : Fin 3, 0 ≤ (2 * Real.pi / L) * d i + H_star * (2 * Real.pi / L) ^ 2 / 2)
    (hminus : ∀ i : Fin 3, 0 ≤ -(2 * Real.pi / L) * d i + H_star * (2 * Real.pi / L) ^ 2 / 2) :
    (∀ i : Fin 3, |d i| ≤ Real.pi * H_star / L) ∧
    Real.sqrt (∑ i : Fin 3, d i ^ 2) ≤ Real.sqrt 3 * Real.pi * H_star / L ∧
    |∑ i : Fin 3, p i * d i| ≤ Real.sqrt 3 * Real.pi * H_star * P_star / L := by
  have hh : 0 < 2 * Real.pi / L := div_pos (mul_pos (by norm_num) Real.pi_pos) hL
  have hcomp : ∀ i : Fin 3, |d i| ≤ Real.pi * H_star / L := by
    intro i
    have hm := Softening.momentum hh (hplus i) (by linarith [hminus i])
    have heq : H_star * (2 * Real.pi / L) / 2 = Real.pi * H_star / L := by ring
    linarith
  have hd_sq : ∑ i : Fin 3, d i ^ 2 ≤ 3 * (Real.pi * H_star / L) ^ 2 := by
    calc ∑ i : Fin 3, d i ^ 2
        = ∑ i : Fin 3, |d i| ^ 2 := Finset.sum_congr rfl fun i _ => (sq_abs (d i)).symm
      _ ≤ ∑ _i : Fin 3, (Real.pi * H_star / L) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2
      _ = 3 * (Real.pi * H_star / L) ^ 2 := by simp
  have hnorm : Real.sqrt (∑ i : Fin 3, d i ^ 2) ≤ Real.sqrt 3 * Real.pi * H_star / L := by
    have hrhs_nn : 0 ≤ Real.sqrt 3 * Real.pi * H_star / L := by positivity
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hrhs_nn).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (d i))]
    have heq : (Real.sqrt 3 * Real.pi * H_star / L) ^ 2 = 3 * (Real.pi * H_star / L) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    rw [heq]; exact hd_sq
  have hdot : |∑ i : Fin 3, p i * d i| ≤ Real.sqrt 3 * Real.pi * H_star * P_star / L := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) p d
    have hprod : (∑ i : Fin 3, p i ^ 2) * (∑ i : Fin 3, d i ^ 2) ≤
        P_star ^ 2 * (3 * (Real.pi * H_star / L) ^ 2) :=
      mul_le_mul hp hd_sq (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
    have hrhs_nn : 0 ≤ Real.sqrt 3 * Real.pi * H_star * P_star / L := by positivity
    apply (sq_le_sq₀ (abs_nonneg _) hrhs_nn).mp
    rw [sq_abs]
    have heq : (Real.sqrt 3 * Real.pi * H_star * P_star / L) ^ 2 =
        P_star ^ 2 * (3 * (Real.pi * H_star / L) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    rw [heq]
    exact hcs.trans hprod
  exact ⟨hcomp, hnorm, hdot⟩

theorem continuous_reserve {L₀ L₁ E_star D : ℝ} (hL : L₀ ≤ L₁)
    (hD0 : 0 ≤ D) (hDE : D < E_star)
    {m m' R : ℝ → ℝ}
    (hm_init : E_star ≤ m L₀)
    (hR_cont : ContinuousOn R (Icc L₀ L₁))
    (hR_nn : ∀ t ∈ Icc L₀ L₁, 0 ≤ R t)
    (hR_int : ∫ t in L₀..L₁, R t ≤ D)
    (hm_deriv : ∀ t ∈ Icc L₀ L₁, HasDerivAt m (m' t) t)
    (hm_rate : ∀ t ∈ Icc L₀ L₁, -R t ≤ m' t)
    (hint_loss : IntervalIntegrable (fun t => max (-m' t / m t) 0) volume L₀ L₁) :
    let s : ℝ → ℝ := fun L => E_star - ∫ t in L₀..L, R t
    (∀ L ∈ Icc L₀ L₁, E_star - D ≤ s L ∧ s L ≤ m L) ∧
    (∫ L in L₀..L₁, max (-m' L / m L) 0) ≤ Real.log (E_star / (E_star - D)) := by
  dsimp only
  let s : ℝ → ℝ := fun L => E_star - ∫ t in L₀..L, R t
  have hE_pos : 0 < E_star := lt_of_le_of_lt hD0 hDE
  have hR_intOn : IntegrableOn R (uIcc L₀ L₁) volume := by
    rw [uIcc_of_le hL]
    exact hR_cont.integrableOn_Icc
  have hs_cont : ContinuousOn s (Icc L₀ L₁) := by
    have hp := intervalIntegral.continuousOn_primitive_interval hR_intOn
    rw [uIcc_of_le hL] at hp
    exact continuousOn_const.sub hp
  have hs_deriv_oo : ∀ L ∈ Ioo L₀ L₁, HasDerivAt s (-R L) L := by
    intro L hLoo
    have hLin : L ∈ Icc L₀ L₁ := Ioo_subset_Icc_self hLoo
    have hint : IntervalIntegrable R volume L₀ L :=
      (hR_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr hL) hLin)).intervalIntegrable
    have hftc : HasDerivAt (fun x => ∫ t in L₀..x, R t) (R L) L :=
      intervalIntegral.integral_hasDerivAt_right hint
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hR_cont.mono Ioo_subset_Icc_self) L hLoo)
        (hR_cont.continuousAt (Icc_mem_nhds hLoo.1 hLoo.2))
    exact hftc.const_sub E_star
  have hs_lo : ∀ L ∈ Icc L₀ L₁, E_star - D ≤ s L := by
    intro L hLin
    dsimp only [s]
    have h1 : ∫ t in L₀..L, R t ≤ ∫ t in L₀..L₁, R t := by
      have h1a : IntervalIntegrable R volume L₀ L :=
        (hR_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr hL) hLin)).intervalIntegrable
      have h1b : IntervalIntegrable R volume L L₁ :=
        (hR_cont.mono (uIcc_subset_Icc hLin (right_mem_Icc.mpr hL))).intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h1a h1b
      have htail : 0 ≤ ∫ t in L..L₁, R t :=
        intervalIntegral.integral_nonneg hLin.2 fun t ht => hR_nn t ⟨hLin.1.trans ht.1, ht.2⟩
      linarith
    linarith
  have hs_le_m : ∀ L ∈ Icc L₀ L₁, s L ≤ m L := by
    have hm_cont : ContinuousOn m (Icc L₀ L₁) :=
      fun L hLin => (hm_deriv L hLin).continuousAt.continuousWithinAt
    have hmono : MonotoneOn (fun L => m L - s L) (Icc L₀ L₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc L₀ L₁) (hm_cont.sub hs_cont) ?_ ?_
      · intro L hLin
        rw [interior_Icc] at hLin
        exact ((hm_deriv L (Ioo_subset_Icc_self hLin)).sub (hs_deriv_oo L hLin)).differentiableAt.differentiableWithinAt
      · intro L hLin
        rw [interior_Icc] at hLin
        have hI := Ioo_subset_Icc_self hLin
        have hd_ms : HasDerivAt (fun x => m x - s x) (m' L - (-R L)) L :=
          (hm_deriv L hI).sub (hs_deriv_oo L hLin)
        rw [hd_ms.deriv]
        linarith [hm_rate L hI]
    intro L hLin
    have h0 := hmono (left_mem_Icc.mpr hL) hLin hLin.1
    have hs0 : s L₀ = E_star := by dsimp only [s]; simp
    linarith
  have hs_pos : ∀ L ∈ Icc L₀ L₁, 0 < s L := fun L hLin => by linarith [hs_lo L hLin, hDE]

  have hlog_deriv : ∀ L ∈ Ioo L₀ L₁,
      HasDerivAt (fun x => -Real.log (s x)) (R L / s L) L := by
    intro L hLoo
    have hLin : L ∈ Icc L₀ L₁ := Ioo_subset_Icc_self hLoo
    have hs_at : HasDerivAt s (-R L) L := hs_deriv_oo L hLoo
    have h1 : HasDerivAt (fun x => -Real.log (s x)) (-((s L)⁻¹ * -R L)) L :=
      ((Real.hasDerivAt_log (hs_pos L hLin).ne').comp L hs_at).neg
    convert h1 using 1
    rw [div_eq_mul_inv]; ring
  have hRs_cont : ContinuousOn (fun L => R L / s L) (Icc L₀ L₁) :=
    hR_cont.div hs_cont (fun L hLin => (hs_pos L hLin).ne')
  have hRs_int : IntervalIntegrable (fun L => R L / s L) volume L₀ L₁ := by
    rw [← uIcc_of_le hL] at hRs_cont
    exact hRs_cont.intervalIntegrable
  have hlog_cont : ContinuousOn (fun L => -Real.log (s L)) (Icc L₀ L₁) :=
    (hs_cont.log (fun L hLin => (hs_pos L hLin).ne')).neg
  have hftc_log := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hlog_cont hlog_deriv
    hRs_int
  have hpoint : ∀ L ∈ Icc L₀ L₁, max (-m' L / m L) 0 ≤ R L / s L := by
    intro L hLin
    have hsP := hs_pos L hLin
    have hmP : 0 < m L := lt_of_lt_of_le hsP (hs_le_m L hLin)
    refine max_le ?_ (div_nonneg (hR_nn L hLin) hsP.le)
    have h1 : -m' L ≤ R L := by linarith [hm_rate L hLin]
    exact (div_le_div_of_nonneg_right h1 hmP.le).trans
      (div_le_div_of_nonneg_left (hR_nn L hLin) hsP (hs_le_m L hLin))
  have hint_le : (∫ L in L₀..L₁, max (-m' L / m L) 0) ≤ ∫ L in L₀..L₁, R L / s L :=
    intervalIntegral.integral_mono_on hL hint_loss hRs_int hpoint
  have hs0 : s L₀ = E_star := by dsimp only [s]; simp
  rw [hftc_log, hs0] at hint_le
  have hlog_le : -Real.log (s L₁) - -Real.log E_star ≤ Real.log (E_star / (E_star - D)) := by
    rw [Real.log_div hE_pos.ne' (sub_pos.mpr hDE).ne']
    have h1 : Real.log (E_star - D) ≤ Real.log (s L₁) :=
      Real.log_le_log (sub_pos.mpr hDE) (hs_lo L₁ (right_mem_Icc.mpr hL))
    linarith
  exact ⟨fun L hLin => ⟨hs_lo L hLin, hs_le_m L hLin⟩, hint_le.trans hlog_le⟩

theorem cube_spectral_depletion {D D' : ℝ → ℝ} {C r m : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hm : 0 < m)
    (hD_pos : ∀ t ≥ 0, 0 < D t)
    (hD0 : D 0 ≤ 1)
    (hD_anti : AntitoneOn D (Ici 0))
    (hD_deriv : ∀ t ≥ 0, HasDerivAt D (D' t) t)
    (hD_nonpos : ∀ t ≥ 0, D' t ≤ 0)
    (hineq : ∀ t ≥ 0, D t ≤ C * Real.sqrt (r * (-D' t)) + C * r ^ 2 / m) :
    (∀ t ≥ 0, D t ≤ 4 * C ^ 2 * r / (4 * C ^ 2 * r + t) + 2 * C * r ^ 2 / m) ∧
    (∀ ω w : ℝ, 0 < ω → Real.exp (-1) * w ≤ D (1 / ω) →
      w ≤ Real.exp 1 * (4 * C ^ 2 * r * ω + 2 * C * r ^ 2 / m)) := by
  have hA_pos : 0 < 4 * C ^ 2 * r := by positivity
  have hmain : ∀ t ≥ 0, D t ≤ 4 * C ^ 2 * r / (4 * C ^ 2 * r + t) + 2 * C * r ^ 2 / m := by
    intro t ht
    by_cases hlow : D t ≤ 2 * C * r ^ 2 / m
    · have h1 : 0 ≤ 4 * C ^ 2 * r / (4 * C ^ 2 * r + t) := by positivity
      linarith
    · push Not at hlow

      have habove : ∀ s ∈ Icc 0 t, 2 * C * r ^ 2 / m < D s :=
        fun s hs => lt_of_lt_of_le hlow (hD_anti hs.1 ht hs.2)

      let g : ℝ → ℝ := fun s => (D s)⁻¹ - s / (4 * C ^ 2 * r)
      have hgd : ∀ s ∈ Icc 0 t, HasDerivAt g (-D' s / D s ^ 2 - 1 / (4 * C ^ 2 * r)) s := by
        intro s hs
        have h1 : HasDerivAt (fun u => (D u)⁻¹) (-D' s / D s ^ 2) s := by
          have hcomp : HasDerivAt (fun u => (D u)⁻¹) (-(D s ^ 2)⁻¹ * D' s) s :=
            (hasDerivAt_inv (hD_pos s hs.1).ne').comp s (hD_deriv s hs.1)
          convert hcomp using 1
          rw [div_eq_mul_inv]; ring
        have h2 : HasDerivAt (fun u => u / (4 * C ^ 2 * r)) (1 / (4 * C ^ 2 * r)) s := by
          convert (hasDerivAt_id' s).div_const (4 * C ^ 2 * r) using 1
        exact h1.sub h2
      have hmono : MonotoneOn g (Icc 0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
        · exact fun s hs => (hgd s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hI := interior_subset hs
          rw [(hgd s hI).deriv]
          have hDs := habove s hI
          have h1 := hineq s hI.1
          have h2eq : 2 * (C * r ^ 2 / m) = 2 * C * r ^ 2 / m := by ring
          have hhalf : D s / 2 ≤ C * Real.sqrt (r * (-D' s)) := by linarith
          have hsq : (D s / 2) ^ 2 ≤ (C * Real.sqrt (r * (-D' s))) ^ 2 :=
            pow_le_pow_left₀ (by linarith [hD_pos s hI.1]) hhalf 2
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hr.le (by linarith [hD_nonpos s hI.1]))] at hsq
          have h4 : D s ^ 2 ≤ 4 * C ^ 2 * r * (-D' s) := by linarith
          rw [sub_nonneg, div_le_div_iff₀ hA_pos (sq_pos_of_pos (hD_pos s hI.1))]
          linarith
      have hle := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
      dsimp only [g] at hle
      rw [zero_div, sub_zero] at hle
      have hinv0 : 1 ≤ (D 0)⁻¹ := (one_le_inv₀ (hD_pos 0 le_rfl)).mpr hD0
      have hinv_t : (4 * C ^ 2 * r + t) / (4 * C ^ 2 * r) ≤ (D t)⁻¹ := by
        rw [add_div, div_self hA_pos.ne']
        linarith
      have hDt_le : D t ≤ 4 * C ^ 2 * r / (4 * C ^ 2 * r + t) := by
        have hden : 0 < 4 * C ^ 2 * r + t := by linarith
        rw [le_div_iff₀ hden]
        have hmul := mul_le_mul_of_nonneg_right hinv_t (hD_pos t ht).le
        rw [inv_mul_cancel₀ (hD_pos t ht).ne', div_mul_eq_mul_div,
          div_le_iff₀ hA_pos] at hmul
        linarith
      have herr_nn : 0 ≤ 2 * C * r ^ 2 / m := by positivity
      linarith
  refine ⟨hmain, fun ω w hω hw => ?_⟩
  have h1 := hmain (1 / ω) (by positivity)
  have hrat : 4 * C ^ 2 * r / (4 * C ^ 2 * r + 1 / ω) ≤ 4 * C ^ 2 * r * ω := by
    have hden : 0 < 4 * C ^ 2 * r + 1 / ω := by positivity
    rw [div_le_iff₀ hden]
    have hprod : (4 * C ^ 2 * r * ω) * (1 / ω) = 4 * C ^ 2 * r := by field_simp [hω.ne']
    nlinarith [mul_nonneg hA_pos.le (mul_nonneg hA_pos.le hω.le)]
  have hD_le : D (1 / ω) ≤ 4 * C ^ 2 * r * ω + 2 * C * r ^ 2 / m := by linarith
  have hw_le : w ≤ Real.exp 1 * D (1 / ω) := by
    have hmul := mul_le_mul_of_nonneg_left (hw.trans le_rfl) (Real.exp_pos 1).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  exact hw_le.trans (mul_le_mul_of_nonneg_left hD_le (Real.exp_pos 1).le)

def mOsc (m₀ u : ℝ) : ℝ := m₀ * Real.exp (Real.sin u / (4 * (1 + u)))

theorem oscillatory_infinite_log_variation {m₀ : ℝ} (hm₀ : 0 < m₀) :
    Tendsto (mOsc m₀) atTop (𝓝 m₀) ∧
    Tendsto (fun u => (mOsc m₀ u + deriv (mOsc m₀) u) / mOsc m₀ u) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => ∑ k ∈ range N,
      Softening.loss (mOsc m₀ (Real.pi / 2 + 2 * Real.pi * k))
                     (mOsc m₀ (3 * Real.pi / 2 + 2 * Real.pi * k))) atTop atTop := by

  have harg0 : Tendsto (fun u : ℝ => Real.sin u / (4 * (1 + u))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u : ℝ => 1 / (4 * (1 + u))) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 4 * (1 + u))]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one u) (by linarith)
    · have hden : Tendsto (fun u : ℝ => 4 * (1 + u)) atTop atTop :=
        (tendsto_atTop_add_const_left atTop 1 tendsto_id).const_mul_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop hden
  have hlim_m : Tendsto (mOsc m₀) atTop (𝓝 m₀) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp harg0
    rw [Real.exp_zero] at h1
    change Tendsto (fun u => m₀ * Real.exp (Real.sin u / (4 * (1 + u)))) atTop (𝓝 m₀)
    simpa [mul_one] using h1.const_mul m₀

  have hlim_ratio : Tendsto (fun u => (mOsc m₀ u + deriv (mOsc m₀) u) / mOsc m₀ u) atTop (𝓝 1) := by
    have hphi : ∀ u > (0 : ℝ), HasDerivAt (fun t => Real.sin t / (4 * (1 + t)))
        ((Real.cos u * (1 + u) - Real.sin u) / (4 * (1 + u) ^ 2)) u := by
      intro u hu
      have hden : HasDerivAt (fun t => 4 * (1 + t)) 4 u := by
        simpa using ((hasDerivAt_id' u).const_add 1).const_mul 4
      have hd := (Real.hasDerivAt_sin u).div hden (by linarith)
      convert hd using 1
      field_simp [show (1 + u : ℝ) ≠ 0 by linarith]
    have heq : ∀ᶠ u in atTop,
        (mOsc m₀ u + deriv (mOsc m₀) u) / mOsc m₀ u =
          1 + (Real.cos u * (1 + u) - Real.sin u) / (4 * (1 + u) ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hm_d : HasDerivAt (mOsc m₀)
          (mOsc m₀ u * ((Real.cos u * (1 + u) - Real.sin u) / (4 * (1 + u) ^ 2))) u := by
        have h1 := ((hphi u hu).exp).const_mul m₀
        change HasDerivAt (fun y => m₀ * Real.exp (Real.sin y / (4 * (1 + y)))) _ u
        convert h1 using 1
        unfold mOsc; ring
      rw [hm_d.deriv]
      have hm_pos : mOsc m₀ u ≠ 0 := (mul_pos hm₀ (Real.exp_pos _)).ne'
      field_simp [hm_pos]
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have htail : Tendsto (fun u : ℝ => (Real.cos u * (1 + u) - Real.sin u) / (4 * (1 + u) ^ 2))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun u : ℝ => (2 + u) / (4 * (1 + u) ^ 2)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 4 * (1 + u) ^ 2)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc |Real.cos u * (1 + u) - Real.sin u|
            ≤ |Real.cos u * (1 + u)| + |Real.sin u| := abs_sub _ _
          _ = |Real.cos u| * (1 + u) + |Real.sin u| := by
              rw [abs_mul, abs_of_pos (show 0 < 1 + u by linarith)]
          _ ≤ 1 * (1 + u) + 1 := add_le_add
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one u) (by linarith))
              (Real.abs_sin_le_one u)
          _ = 2 + u := by ring
      · have hden : Tendsto (fun u : ℝ => 4 * (1 + u)) atTop atTop :=
          (tendsto_atTop_add_const_left atTop 1 tendsto_id).const_mul_atTop (by norm_num)
        have h1 : Tendsto (fun u : ℝ => 1 / (4 * (1 + u))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hden
        have h2 : Tendsto (fun u : ℝ => 1 / (4 * (1 + u) ^ 2)) atTop (𝓝 0) := by
          have hden2 : Tendsto (fun u : ℝ => 4 * (1 + u) ^ 2) atTop atTop :=
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul_atTop (by norm_num)
          exact tendsto_const_nhds.div_atTop hden2
        have hsum := h1.add h2
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        field_simp [show (1 + u : ℝ) ≠ 0 by linarith]
        ring
    simpa using tendsto_const_nhds.add htail

  have hdiv : Tendsto (fun N : ℕ => ∑ k ∈ range N,
      Softening.loss (mOsc m₀ (Real.pi / 2 + 2 * Real.pi * k))
                     (mOsc m₀ (3 * Real.pi / 2 + 2 * Real.pi * k))) atTop atTop := by
    have hstep : ∀ k : ℕ, 1 / (24 * ((k : ℝ) + 1)) ≤
        Softening.loss (mOsc m₀ (Real.pi / 2 + 2 * Real.pi * k))
                       (mOsc m₀ (3 * Real.pi / 2 + 2 * Real.pi * k)) := by
      intro k
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsin1 : Real.sin (Real.pi / 2 + 2 * Real.pi * k) = 1 := by
        rw [show (2 : ℝ) * Real.pi * k = (k : ℕ) * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      have hsin2 : Real.sin (3 * Real.pi / 2 + 2 * Real.pi * k) = -1 := by
        rw [show (2 : ℝ) * Real.pi * k = (k : ℕ) * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi,
          show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two]
      have hlog : Real.log (mOsc m₀ (Real.pi / 2 + 2 * Real.pi * k)) -
          Real.log (mOsc m₀ (3 * Real.pi / 2 + 2 * Real.pi * k)) =
          1 / (4 * (1 + (Real.pi / 2 + 2 * Real.pi * k))) +
          1 / (4 * (1 + (3 * Real.pi / 2 + 2 * Real.pi * k))) := by
        unfold mOsc
        rw [Real.log_mul hm₀.ne' (Real.exp_pos _).ne',
          Real.log_mul hm₀.ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp, hsin1, hsin2]
        ring
      have hden_le : 4 * (1 + (3 * Real.pi / 2 + 2 * Real.pi * k)) ≤ 48 * ((k : ℝ) + 1) := by
        have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
        nlinarith
      have hpos1 : 0 < 4 * (1 + (Real.pi / 2 + 2 * Real.pi * k)) := by
        have := Real.pi_pos; positivity
      have hpos2 : 0 < 4 * (1 + (3 * Real.pi / 2 + 2 * Real.pi * k)) := by
        have := Real.pi_pos; positivity
      have hle1 : 1 / (48 * ((k : ℝ) + 1)) ≤ 1 / (4 * (1 + (3 * Real.pi / 2 + 2 * Real.pi * k))) :=
        div_le_div_of_nonneg_left zero_le_one hpos2 hden_le
      have hle2 : 1 / (4 * (1 + (3 * Real.pi / 2 + 2 * Real.pi * k))) ≤
          1 / (4 * (1 + (Real.pi / 2 + 2 * Real.pi * k))) :=
        div_le_div_of_nonneg_left zero_le_one hpos1 (by linarith [Real.pi_pos])
      unfold Softening.loss
      rw [hlog]
      have hhalf : 1 / (24 * ((k : ℝ) + 1)) =
          1 / (48 * ((k : ℝ) + 1)) + 1 / (48 * ((k : ℝ) + 1)) := by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]; ring
      exact (by linarith : 1 / (24 * ((k : ℝ) + 1)) ≤
        1 / (4 * (1 + (Real.pi / 2 + 2 * Real.pi * k))) +
        1 / (4 * (1 + (3 * Real.pi / 2 + 2 * Real.pi * k)))).trans (le_max_left _ _)
    have hlog_le : ∀ N : ℕ, Real.log ((N : ℝ) + 1) / 24 ≤
        ∑ k ∈ range N, Softening.loss (mOsc m₀ (Real.pi / 2 + 2 * Real.pi * k))
                                      (mOsc m₀ (3 * Real.pi / 2 + 2 * Real.pi * k)) := by
      intro N
      have hharm : Real.log ((N : ℝ) + 1) ≤ ∑ k ∈ range N, (1 : ℝ) / ((k : ℝ) + 1) := by
        have htel : ∑ k ∈ range N, (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) =
            Real.log ((N : ℝ) + 1) := by
          have h := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) N
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, Real.log_one, sub_zero] at h
          rw [← h]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring_nf
        rw [← htel]
        refine Finset.sum_le_sum fun k _ => ?_
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [← Real.log_div hk2.ne' hk1.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hk2 hk1)).trans_eq ?_
        field_simp [hk1.ne']; ring
      have hdiv24 : Real.log ((N : ℝ) + 1) / 24 ≤ ∑ k ∈ range N, 1 / (24 * ((k : ℝ) + 1)) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 24)]
        refine hharm.trans_eq ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]
      exact hdiv24.trans (Finset.sum_le_sum fun k _ => hstep k)
    have hlog_top : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) / 24) atTop atTop :=
      (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).atTop_div_const
        (by norm_num)
    exact tendsto_atTop_mono hlog_le hlog_top
  exact ⟨hlim_m, hlim_ratio, hdiv⟩

def omegaChain (k : ℕ) : ℝ := 2 * Real.sin (Real.pi / (2 * ((k : ℝ) + 2)))

theorem acoustic_chain_counterexample :
    (∀ k : ℕ, 0 < omegaChain k) ∧
    (∀ k : ℕ, omegaChain (k + 1) < omegaChain k) ∧
    Tendsto omegaChain atTop (𝓝 0) ∧
    (∀ n : ℕ, ∑ k ∈ range n, Softening.loss (omegaChain k) (omegaChain (k + 1)) =
      Real.log (omegaChain 0) - Real.log (omegaChain n)) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ range n, Softening.loss (omegaChain k) (omegaChain (k + 1)))
      atTop atTop := by
  have harg_pos : ∀ k : ℕ, 0 < Real.pi / (2 * ((k : ℝ) + 2)) :=
    fun k => div_pos Real.pi_pos (by positivity)
  have harg_le : ∀ k : ℕ, Real.pi / (2 * ((k : ℝ) + 2)) ≤ Real.pi / 2 := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hpos : ∀ k : ℕ, 0 < omegaChain k := by
    intro k
    unfold omegaChain
    have hlt : Real.pi / (2 * ((k : ℝ) + 2)) < Real.pi := by linarith [harg_le k, Real.pi_pos]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (harg_pos k) hlt)
  have hdec : ∀ k : ℕ, omegaChain (k + 1) < omegaChain k := by
    intro k
    unfold omegaChain
    have hlt : Real.pi / (2 * ((↑(k + 1) : ℝ) + 2)) < Real.pi / (2 * ((k : ℝ) + 2)) := by
      apply div_lt_div_of_pos_left Real.pi_pos (by positivity)
      push_cast; linarith
    have hsin := Real.strictMonoOn_sin
      ⟨by linarith [harg_pos (k + 1), Real.pi_pos], harg_le (k + 1)⟩
      ⟨by linarith [harg_pos k, Real.pi_pos], harg_le k⟩ hlt
    linarith
  have hlim0 : Tendsto omegaChain atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 2)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    have harg0 : Tendsto (fun k : ℕ => Real.pi / (2 * ((k : ℝ) + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have hsin0 := (Real.continuous_sin.tendsto 0).comp harg0
    rw [Real.sin_zero] at hsin0
    change Tendsto (fun k : ℕ => 2 * Real.sin (Real.pi / (2 * ((k : ℝ) + 2)))) atTop (𝓝 0)
    simpa [mul_zero] using hsin0.const_mul 2
  have hsum : ∀ n : ℕ, ∑ k ∈ range n, Softening.loss (omegaChain k) (omegaChain (k + 1)) =
      Real.log (omegaChain 0) - Real.log (omegaChain n) := by
    intro n
    have hterm : ∀ k : ℕ, Softening.loss (omegaChain k) (omegaChain (k + 1)) =
        Real.log (omegaChain k) - Real.log (omegaChain (k + 1)) := by
      intro k
      unfold Softening.loss
      exact max_eq_left (sub_nonneg.mpr (Real.log_le_log (hpos (k + 1)) (hdec k).le))
    simp_rw [hterm]
    exact Finset.sum_range_sub' (fun k => Real.log (omegaChain k)) n
  have hdiv : Tendsto (fun n : ℕ => ∑ k ∈ range n, Softening.loss (omegaChain k) (omegaChain (k + 1)))
      atTop atTop := by
    simp_rw [hsum]
    have h0 : Tendsto omegaChain atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim0 (Eventually.of_forall hpos)
    have hlog_bot : Tendsto (fun n : ℕ => Real.log (omegaChain n)) atTop atBot :=
      Real.tendsto_log_nhdsGT_zero.comp h0
    have hneg_top : Tendsto (fun n : ℕ => -Real.log (omegaChain n)) atTop atTop :=
      tendsto_neg_atBot_atTop.comp hlog_bot
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atTop (Real.log (omegaChain 0)) hneg_top
  exact ⟨hpos, hdec, hlim0, hsum, hdiv⟩

def mExc (M B γ u : ℝ) : ℝ :=
  (M + B - Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))) / 2

theorem saturated_two_level_counterexample {M B : ℝ} (hM : 0 < M) (hMB : M < B) :

    (∀ γ u : ℝ, 0 ≤ γ → γ ≤ 1 → 0 ≤ u →
      (mExc M B γ u - M) * (mExc M B γ u - B) - γ * M * B * u / (1 + u) = 0 ∧
      mExc M B γ 0 = M ∧
      0 < mExc M B γ u ∧
      mExc M B γ u ≤ M) ∧

    (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      ∀ u ≥ 0, (1 - γ) * M * B / (M + B) ≤ mExc M B γ u ∧
        Real.log (mExc M B γ 0) - Real.log (mExc M B γ u) ≤
          Real.log (M / ((1 - γ) * M * B / (M + B)))) ∧

    ((∀ u ≥ 0, M * B / ((M + B) * (1 + u)) ≤ mExc M B 1 u ∧
               mExc M B 1 u ≤ M * B / (B * (1 + u))) ∧
      Tendsto (mExc M B 1) atTop (𝓝 0) ∧
      Tendsto (fun u => (mExc M B 1 u + deriv (mExc M B 1) u) / mExc M B 1 u) atTop (𝓝 1) ∧
      Tendsto (fun u => Real.log (mExc M B 1 0) - Real.log (mExc M B 1 u)) atTop atTop) := by
  have hB : 0 < B := hM.trans hMB
  have hdisc : ∀ γ u : ℝ, 0 ≤ γ → 0 ≤ u →
      0 < (B - M) ^ 2 + 4 * γ * M * B * u / (1 + u) := fun γ u hγ hu => by
    have h1 : 0 < (B - M) ^ 2 := sq_pos_of_pos (sub_pos.mpr hMB)
    have h2 : 0 ≤ 4 * γ * M * B * u / (1 + u) := by positivity
    linarith
  have hrad_lt : ∀ γ u : ℝ, 0 ≤ γ → γ ≤ 1 → 0 ≤ u →
      Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u)) < M + B := by
    intro γ u hγ hγ1 hu
    have hden : 0 < 1 + u := by linarith
    have hlt : (B - M) ^ 2 + 4 * γ * M * B * u / (1 + u) < (M + B) ^ 2 := by
      have hfrac : γ * u / (1 + u) < 1 := by
        rw [div_lt_one hden]
        nlinarith
      have h4 : 4 * γ * M * B * u / (1 + u) < 4 * M * B := by
        have heq : 4 * γ * M * B * u / (1 + u) = (4 * M * B) * (γ * u / (1 + u)) := by ring
        rw [heq]; nlinarith [mul_pos hM hB]
      nlinarith
    calc Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))
        < Real.sqrt ((M + B) ^ 2) := Real.sqrt_lt_sqrt (hdisc γ u hγ hu).le hlt
      _ = M + B := Real.sqrt_sq (by linarith)
  have hpart1 : ∀ γ u : ℝ, 0 ≤ γ → γ ≤ 1 → 0 ≤ u →
      (mExc M B γ u - M) * (mExc M B γ u - B) - γ * M * B * u / (1 + u) = 0 ∧
      mExc M B γ 0 = M ∧ 0 < mExc M B γ u ∧ mExc M B γ u ≤ M := by
    intro γ u hγ hγ1 hu
    have hd := hdisc γ u hγ hu
    have hsq := Real.sq_sqrt hd.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold mExc
      have hfac : ((M + B - Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))) / 2 - M) *
          ((M + B - Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))) / 2 - B) -
          γ * M * B * u / (1 + u) =
          ((Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))) ^ 2 -
            ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))) / 4 := by ring
      rw [hfac, hsq, sub_self, zero_div]
    · unfold mExc
      rw [mul_zero, zero_div, add_zero, Real.sqrt_sq (sub_nonneg.mpr hMB.le)]
      ring
    · unfold mExc
      linarith [hrad_lt γ u hγ hγ1 hu]
    · unfold mExc
      have hge : B - M ≤ Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u)) := by
        calc B - M = Real.sqrt ((B - M) ^ 2) := (Real.sqrt_sq (sub_nonneg.mpr hMB.le)).symm
          _ ≤ Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u)) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
      linarith
  have hprod_id : ∀ γ u : ℝ, 0 ≤ γ → γ ≤ 1 → 0 ≤ u →
      mExc M B γ u * ((M + B + Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))) / 2) =
        M * B * (1 - γ * u / (1 + u)) := by
    intro γ u hγ _ hu
    have hsq := Real.sq_sqrt (hdisc γ u hγ hu).le
    unfold mExc
    have hdiff : (M + B - Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))) / 2 *
        ((M + B + Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))) / 2) =
        ((M + B) ^ 2 - (Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))) ^ 2) / 4 := by ring
    rw [hdiff, hsq]
    ring
  have hpart2 : ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      ∀ u ≥ 0, (1 - γ) * M * B / (M + B) ≤ mExc M B γ u ∧
        Real.log (mExc M B γ 0) - Real.log (mExc M B γ u) ≤
          Real.log (M / ((1 - γ) * M * B / (M + B))) := by
    intro γ hγ hγ1 u hu
    have hden : 0 < 1 + u := by linarith
    have hplus_le : (M + B + Real.sqrt ((B - M) ^ 2 + 4 * γ * M * B * u / (1 + u))) / 2 ≤ M + B := by
      linarith [hrad_lt γ u hγ hγ1.le hu]
    have hm_pos := (hpart1 γ u hγ hγ1.le hu).2.2.1
    have hprod := hprod_id γ u hγ hγ1.le hu
    have h1mg : 1 - γ ≤ 1 - γ * u / (1 + u) := by
      have : γ * u / (1 + u) ≤ γ := by
        rw [div_le_iff₀ hden]; nlinarith
      linarith
    have hlo : (1 - γ) * M * B / (M + B) ≤ mExc M B γ u := by
      rw [div_le_iff₀ (by linarith : 0 < M + B)]
      have h1 : (1 - γ) * M * B ≤ M * B * (1 - γ * u / (1 + u)) := by
        nlinarith [mul_pos hM hB]
      have h2 := mul_le_mul_of_nonneg_left hplus_le hm_pos.le
      linarith
    refine ⟨hlo, ?_⟩
    have hfloor_pos : 0 < (1 - γ) * M * B / (M + B) := by
      have : 0 < 1 - γ := sub_pos.mpr hγ1
      positivity
    rw [(hpart1 γ u hγ hγ1.le hu).2.1, Real.log_div hM.ne' hfloor_pos.ne']
    linarith [Real.log_le_log hfloor_pos hlo]

  have henv : ∀ u ≥ 0, M * B / ((M + B) * (1 + u)) ≤ mExc M B 1 u ∧
      mExc M B 1 u ≤ M * B / (B * (1 + u)) := by
    intro u hu
    have hden : 0 < 1 + u := by linarith
    have hm_pos := (hpart1 1 u zero_le_one le_rfl hu).2.2.1
    have hprod := hprod_id 1 u zero_le_one le_rfl hu
    have hrhs : M * B * (1 - 1 * u / (1 + u)) = M * B / (1 + u) := by
      field_simp [hden.ne']; ring
    rw [hrhs] at hprod
    have hrad_ge : B - M ≤ Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u)) := by
      calc B - M = Real.sqrt ((B - M) ^ 2) := (Real.sqrt_sq (sub_nonneg.mpr hMB.le)).symm
        _ ≤ Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u)) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hplus_ge : B ≤ (M + B + Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u))) / 2 := by
      linarith
    have hplus_le : (M + B + Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u))) / 2 ≤ M + B := by
      linarith [hrad_lt 1 u zero_le_one le_rfl hu]
    constructor
    · rw [div_le_iff₀ (by positivity : 0 < (M + B) * (1 + u))]
      have h1 := mul_le_mul_of_nonneg_left hplus_le hm_pos.le
      rw [hprod] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hden.le
      rw [div_mul_cancel₀ _ hden.ne'] at h2
      linarith
    · rw [le_div_iff₀ (by positivity : 0 < B * (1 + u))]
      have h1 := mul_le_mul_of_nonneg_left hplus_ge hm_pos.le
      rw [hprod] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hden.le
      rw [div_mul_cancel₀ _ hden.ne'] at h2
      linarith
  have hlim0 : Tendsto (mExc M B 1) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun u => M * B / (B * (1 + u))) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact (hpart1 1 u zero_le_one le_rfl hu).2.2.1.le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact (henv u hu).2
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_left atTop 1 tendsto_id).const_mul_atTop hB)
  have hlim_ratio : Tendsto (fun u => (mExc M B 1 u + deriv (mExc M B 1) u) / mExc M B 1 u)
      atTop (𝓝 1) := by

    have hderiv_eq : ∀ u > (0 : ℝ),
        HasDerivAt (mExc M B 1)
          (-(M * B) / ((1 + u) ^ 2 * Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u)))) u := by
      intro u hu
      have hden : (1 + u : ℝ) ≠ 0 := by linarith
      have hfrac : HasDerivAt (fun t : ℝ => t / (1 + t)) (1 / (1 + u) ^ 2) u := by
        have h1 := (hasDerivAt_id' u).div ((hasDerivAt_id' u).const_add 1) hden
        convert h1 using 1; field_simp [hden]; ring
      have hD_d : HasDerivAt (fun t : ℝ => (B - M) ^ 2 + 4 * 1 * M * B * t / (1 + t))
          (4 * M * B / (1 + u) ^ 2) u := by
        have h1 : (fun t : ℝ => (B - M) ^ 2 + 4 * 1 * M * B * t / (1 + t)) =
            fun t => (B - M) ^ 2 + (4 * M * B) * (t / (1 + t)) := by ext t; ring
        rw [h1]
        have h2 := (hfrac.const_mul (4 * M * B)).const_add ((B - M) ^ 2)
        convert h2 using 1; ring
      have hsqrt_d := hD_d.sqrt (hdisc 1 u zero_le_one hu.le).ne'
      have hm_d := (hsqrt_d.const_sub (M + B)).div_const 2
      change HasDerivAt (fun x => (M + B - Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * x / (1 + x))) / 2) _ u
      convert hm_d using 1
      have hs_ne : Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u)) ≠ 0 :=
        (Real.sqrt_pos.mpr (hdisc 1 u zero_le_one hu.le)).ne'
      field_simp [hden, hs_ne]; ring
    have htail0 : Tendsto (fun u => deriv (mExc M B 1) u / mExc M B 1 u) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun u : ℝ => (M + B) / ((B - M) * (1 + u))) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        rw [(hderiv_eq u hu).deriv]
        have hsq_ge : B - M ≤ Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u)) := by
          calc B - M = Real.sqrt ((B - M) ^ 2) := (Real.sqrt_sq (sub_nonneg.mpr hMB.le)).symm
            _ ≤ Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u)) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
        have hBM : 0 < B - M := sub_pos.mpr hMB
        have hm_pos := (hpart1 1 u zero_le_one le_rfl hu.le).2.2.1
        have hm_lo := (henv u hu.le).1
        have hden : 0 < 1 + u := by linarith
        have hs_pos : 0 < Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u)) :=
          Real.sqrt_pos.mpr (hdisc 1 u zero_le_one hu.le)
        rw [Real.norm_eq_abs, abs_div, abs_div, abs_neg, abs_of_pos (mul_pos hM hB),
          abs_of_pos (mul_pos (sq_pos_of_pos hden) hs_pos), abs_of_pos hm_pos, div_div]
        have hden_ge : (1 + u) ^ 2 * (B - M) * (M * B / ((M + B) * (1 + u))) ≤
            (1 + u) ^ 2 * Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u)) * mExc M B 1 u := by
          have h1 : (1 + u) ^ 2 * (B - M) ≤
              (1 + u) ^ 2 * Real.sqrt ((B - M) ^ 2 + 4 * 1 * M * B * u / (1 + u)) :=
            mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg _)
          exact mul_le_mul h1 hm_lo (by positivity) (by positivity)
        have hsimp : (1 + u) ^ 2 * (B - M) * (M * B / ((M + B) * (1 + u))) =
            (M * B) * ((B - M) * (1 + u) / (M + B)) := by
          field_simp [hden.ne', (show M + B ≠ 0 by linarith)]
        have hle := div_le_div_of_nonneg_left (mul_pos hM hB).le
          (by rw [hsimp]; positivity) hden_ge
        refine hle.trans_eq ?_
        rw [hsimp]
        field_simp [(mul_pos hM hB).ne', hBM.ne', hden.ne', (show M + B ≠ 0 by linarith)]
      · exact tendsto_const_nhds.div_atTop
          ((tendsto_atTop_add_const_left atTop 1 tendsto_id).const_mul_atTop (sub_pos.mpr hMB))
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add htail0
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hm_ne : mExc M B 1 u ≠ 0 := (hpart1 1 u zero_le_one le_rfl hu.le).2.2.1.ne'
    field_simp [hm_ne]
  have hlog_div : Tendsto (fun u => Real.log (mExc M B 1 0) - Real.log (mExc M B 1 u)) atTop atTop := by
    have h0 : Tendsto (mExc M B 1) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim0
        (eventually_ge_atTop (0 : ℝ) |>.mono fun u hu => (hpart1 1 u zero_le_one le_rfl hu).2.2.1)
    have hbot := Real.tendsto_log_nhdsGT_zero.comp h0
    have htop := tendsto_neg_atBot_atTop.comp hbot
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atTop (Real.log (mExc M B 1 0)) htop
  exact ⟨hpart1, hpart2, henv, hlim0, hlim_ratio, hlog_div⟩

end Gromov.Quantum.RigidityFeedback.SofteningBounds
