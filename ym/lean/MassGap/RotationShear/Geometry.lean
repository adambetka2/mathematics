module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Real MeasureTheory intervalIntegral

namespace YMMassGap.RotationShear

def K_rot : ℝ := (8 : ℝ) ^ 4 * (4 * Real.pi ^ 2 / 3)

def lam_rot : ℝ := (3 / (2 * Real.pi)) * Real.sqrt (13 / 2)

def contractionConst (A O D : ℝ) : ℝ :=
  16 * K_rot * min A (Real.sqrt (lam_rot * O * (3 * O + D)))

def dyadicScale (ℓ : ℝ) (j : ℕ) : ℝ := 2 * ℓ * (8 : ℝ) ^ j

theorem K_rot_pos : 0 < K_rot := by
  unfold K_rot
  positivity

theorem lam_rot_pos : 0 < lam_rot := by
  unfold lam_rot
  positivity

theorem contractionConst_nonneg {A O D : ℝ} (hA : 0 ≤ A) :
    0 ≤ contractionConst A O D := by
  unfold contractionConst
  have hK : 0 ≤ K_rot := K_rot_pos.le
  have hmin : 0 ≤ min A (Real.sqrt (lam_rot * O * (3 * O + D))) :=
    le_min hA (Real.sqrt_nonneg _)
  positivity

theorem dyadicScale_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) : 0 < dyadicScale ℓ j := by
  unfold dyadicScale
  positivity

theorem dyadicScale_zero (ℓ : ℝ) : dyadicScale ℓ 0 = 2 * ℓ := by
  simp [dyadicScale]

theorem dyadicScale_succ (ℓ : ℝ) (j : ℕ) :
    dyadicScale ℓ (j + 1) = 8 * dyadicScale ℓ j := by
  unfold dyadicScale
  rw [pow_succ]
  ring

theorem K_rot_mul_leaf_lam :
    K_rot * 16 ^ 2 * lam_rot = (8 : ℝ) ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * (2 * Real.pi) := by
  unfold K_rot lam_rot
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

theorem integral_sqrt_unit : ∫ t in (0 : ℝ)..1, Real.sqrt t = 2 / 3 := by
  have heq : Set.EqOn (fun t : ℝ => Real.sqrt t) (fun t : ℝ => t ^ (1 / 2 : ℝ)) (Set.uIcc 0 1) := by
    intro t _
    exact Real.sqrt_eq_rpow t
  rw [intervalIntegral.integral_congr heq]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
  norm_num

theorem sphere3_rotation_flux_integral :
    2 * Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, Real.sqrt t) = 4 * Real.pi ^ 2 / 3 := by
  rw [integral_sqrt_unit]
  ring

theorem integral_cos_quarter : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ = 1 := by
  rw [integral_cos]
  simp [Real.sin_pi_div_two]

theorem integral_id_unit : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  simp

theorem integral_hopf_cross_radial :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2 = Real.pi / 8 := by
  let F : ℝ → ℝ := fun θ => θ / 4 - Real.sin (4 * θ) / 16
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (2 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) θ := by
      simpa using (hasDerivAt_id θ).div_const (4 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (4 * x) / 16)
        (Real.cos (4 * θ) * 4 / 16) θ := by
      have hm : HasDerivAt (fun x : ℝ => 4 * x) 4 θ := by
        simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
      exact (hm.sin).div_const (16 : ℝ)
    have hsub := h1.sub h2
    have htrig : 1 / 4 - Real.cos (4 * θ) * 4 / 16 =
        2 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2 := by
      have hc4 : Real.cos (4 * θ) = 1 - 2 * (Real.sin (2 * θ)) ^ 2 := by
        rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul']
        have hs := Real.sin_sq_add_cos_sq (2 * θ)
        linarith
      have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
      rw [hc4, hs2]
      ring
    rwa [htrig] at hsub
  have hint : IntervalIntegrable (fun θ => 2 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2)
      volume 0 (Real.pi / 2) := by
    exact (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hs : Real.sin (4 * (Real.pi / 2)) = 0 := by
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring]
    exact Real.sin_two_pi
  simp only [F, hs, mul_zero, Real.sin_zero, zero_div, sub_zero]
  ring

theorem sphere3_angular_flux_weight (O D : ℝ) :
    let eCos := (1 / (2 * Real.pi)) * (4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ)
    let eDiag := (∫ t in (0 : ℝ)..1, t) * eCos
    let eCross := (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2) * eCos ^ 2
    2 * Real.pi ^ 2 * (eDiag * O + eDiag * D + 4 * eCross * O) = 2 * Real.pi * (3 * O + D) := by
  dsimp only
  rw [integral_cos_quarter, integral_id_unit, integral_hopf_cross_radial]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

def polDiag (p q : Fin 4 → ℝ) (i : Fin 4) : ℝ := p i * q i

def polOff (p q : Fin 4 → ℝ) (i k : Fin 4) : ℝ := p i * q k + p k * q i

theorem polarization_frobenius_id {p q : Fin 4 → ℝ}
    (hp : ∑ i : Fin 4, p i ^ 2 = 1)
    (hq : ∑ i : Fin 4, q i ^ 2 = 1)
    (horth : ∑ i : Fin 4, p i * q i = 0) :
    (∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then (polOff p q i k) ^ 2 else 0) =
      1 - 2 * ∑ i : Fin 4, (polDiag p q i) ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two] at hp hq horth ⊢
  norm_num [polOff, polDiag]
  have h1 : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) *
      (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) = 1 := by rw [hp, hq]; ring
  have h2 : (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 = 0 := by rw [horth]; ring
  linarith only [h1, h2]

private lemma six_term_cs (x0 x1 x2 x3 x4 x5 : ℝ) :
    (x0 + x1 + x2 + x3 + x4 + x5) ^ 2 ≤
      6 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2) := by
  nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x2), sq_nonneg (x0 - x3),
    sq_nonneg (x0 - x4), sq_nonneg (x0 - x5), sq_nonneg (x1 - x2), sq_nonneg (x1 - x3),
    sq_nonneg (x1 - x4), sq_nonneg (x1 - x5), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4),
    sq_nonneg (x2 - x5), sq_nonneg (x3 - x4), sq_nonneg (x3 - x5), sq_nonneg (x4 - x5)]

private lemma four_term_cs (y0 y1 y2 y3 : ℝ) :
    (y0 + y1 + y2 + y3) ^ 2 ≤ 4 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
  nlinarith [sq_nonneg (y0 - y1), sq_nonneg (y0 - y2), sq_nonneg (y0 - y3),
    sq_nonneg (y1 - y2), sq_nonneg (y1 - y3), sq_nonneg (y2 - y3)]

theorem polarization_cost_bound {p q : Fin 4 → ℝ}
    (hp : ∑ i : Fin 4, p i ^ 2 = 1)
    (hq : ∑ i : Fin 4, q i ^ 2 = 1)
    (horth : ∑ i : Fin 4, p i * q i = 0) :
    (∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then |polOff p q i k| else 0) +
      (1 / 2 : ℝ) * ∑ i : Fin 4, |polDiag p q i| ≤ Real.sqrt (13 / 2) := by
  have hfrob := polarization_frobenius_id hp hq horth
  set S_off := ∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then |polOff p q i k| else 0
  set S_diag := ∑ i : Fin 4, |polDiag p q i|
  set Q_off := ∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then (polOff p q i k) ^ 2 else 0
  set Q_diag := ∑ i : Fin 4, (polDiag p q i) ^ 2
  have hS_off_nn : 0 ≤ S_off :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by
      split_ifs <;> positivity
  have hS_diag_nn : 0 ≤ S_diag := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hQ_off_nn : 0 ≤ Q_off :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by
      split_ifs <;> positivity
  have hQ_diag_nn : 0 ≤ Q_diag := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs6 : S_off ^ 2 ≤ 6 * Q_off := by
    have hS : S_off = |polOff p q 0 1| + |polOff p q 0 2| + |polOff p q 0 3| +
        |polOff p q 1 2| + |polOff p q 1 3| + |polOff p q 2 3| := by
      dsimp [S_off]
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      ring
    have hQ : Q_off = (polOff p q 0 1) ^ 2 + (polOff p q 0 2) ^ 2 + (polOff p q 0 3) ^ 2 +
        (polOff p q 1 2) ^ 2 + (polOff p q 1 3) ^ 2 + (polOff p q 2 3) ^ 2 := by
      dsimp [Q_off]
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      ring
    rw [hS, hQ]
    simpa only [sq_abs] using six_term_cs |polOff p q 0 1| |polOff p q 0 2| |polOff p q 0 3|
      |polOff p q 1 2| |polOff p q 1 3| |polOff p q 2 3|
  have hcs4 : S_diag ^ 2 ≤ 4 * Q_diag := by
    have hS : S_diag = |polDiag p q 0| + |polDiag p q 1| + |polDiag p q 2| + |polDiag p q 3| := by
      dsimp [S_diag]; simp only [Fin.sum_univ_four]
    have hQ : Q_diag = (polDiag p q 0) ^ 2 + (polDiag p q 1) ^ 2 + (polDiag p q 2) ^ 2 +
        (polDiag p q 3) ^ 2 := by
      dsimp [Q_diag]; simp only [Fin.sum_univ_four]
    rw [hS, hQ]
    simpa only [sq_abs] using four_term_cs |polDiag p q 0| |polDiag p q 1|
      |polDiag p q 2| |polDiag p q 3|
  have h_off_le : S_off ≤ Real.sqrt (6 * Q_off) := by
    rw [← Real.sqrt_sq hS_off_nn]
    exact Real.sqrt_le_sqrt hcs6
  have h_diag_le : (1 / 2 : ℝ) * S_diag ≤ Real.sqrt Q_diag := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * S_diag := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_comb_sq : (Real.sqrt (6 * Q_off) + Real.sqrt Q_diag) ^ 2 ≤ 13 / 2 := by
    have h2 : 0 ≤ (Real.sqrt Q_off - 2 * Real.sqrt 3 * Real.sqrt Q_diag) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt (6 * Q_off) = Real.sqrt 6 * Real.sqrt Q_off :=
      Real.sqrt_mul (by norm_num) Q_off
    have hs6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs6_sq : (Real.sqrt (6 * Q_off)) ^ 2 = 6 * Q_off :=
      Real.sq_sqrt (by positivity)
    have hqd_sq : (Real.sqrt Q_diag) ^ 2 = Q_diag := Real.sq_sqrt hQ_diag_nn
    have hqo_sq : (Real.sqrt Q_off) ^ 2 = Q_off := Real.sq_sqrt hQ_off_nn
    have hcross : 2 * Real.sqrt (6 * Q_off) * Real.sqrt Q_diag ≤ (1 / 2 : ℝ) * Q_off + 12 * Q_diag := by
      have hsq : 0 ≤ (Real.sqrt (6 * Q_off) - 2 * Real.sqrt 6 * Real.sqrt Q_diag) ^ 2 := sq_nonneg _
      have hsq_half : 0 ≤ (Real.sqrt (Q_off / 2) - Real.sqrt (12 * Q_diag)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (Q_off / 2) * Real.sqrt (12 * Q_diag) =
          Real.sqrt (6 * Q_off) * Real.sqrt Q_diag := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have ha : (Real.sqrt (Q_off / 2)) ^ 2 = Q_off / 2 := Real.sq_sqrt (by positivity)
      have hb : (Real.sqrt (12 * Q_diag)) ^ 2 = 12 * Q_diag := Real.sq_sqrt (by positivity)
      nlinarith [hsq_half, hprod, ha, hb]
    have hsum : Q_off + 2 * Q_diag = 1 := by linarith [hfrob]
    nlinarith [hs6_sq, hqd_sq, hcross, hsum]
  have hsum_le : S_off + (1 / 2 : ℝ) * S_diag ≤ Real.sqrt (6 * Q_off) + Real.sqrt Q_diag :=
    add_le_add h_off_le h_diag_le
  have htot_nn : 0 ≤ S_off + (1 / 2 : ℝ) * S_diag := by positivity
  have hsqrt_le : Real.sqrt (6 * Q_off) + Real.sqrt Q_diag ≤ Real.sqrt (13 / 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (6 * Q_off) + Real.sqrt Q_diag)]
    exact Real.sqrt_le_sqrt h_comb_sq
  exact hsum_le.trans hsqrt_le

theorem subtree_radius_exact (j : ℕ) :
    ∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1) = (1 - (1 / 8 : ℝ) ^ j) / 7 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem subtree_radius_lt (j : ℕ) :
    ∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1) < 1 / 7 := by
  rw [subtree_radius_exact]
  have hpos : (0 : ℝ) < (1 / 8 : ℝ) ^ j := by positivity
  linarith

theorem cell_bracketing_clearance {x y : ℝ} (hxy : x ≤ y) (hδ : y - x ≤ 1) :
    ∃ s : ℝ,
      (∀ k : ℤ, (1 / 4 : ℝ) ≤ |x - (s + k)| ∧ (1 / 4 : ℝ) ≤ |y - (s + k)|) ∧
      ((y - x < 1 / 2 → s + 1 / 4 < x ∧ y < s + 3 / 4) ∧
       (1 / 2 ≤ y - x → s - 1 / 2 ≤ x ∧ x ≤ s - 1 / 4 ∧ s + 1 / 4 ≤ y ∧ y ≤ s + 1 / 2)) ∧
      (∀ j : ℕ, ∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1) + (3 / 28 : ℝ) < 1 / 4) := by
  have hclear : ∀ j : ℕ, ∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1) + (3 / 28 : ℝ) < 1 / 4 := by
    intro j
    linarith [subtree_radius_lt j]
  by_cases hlt : y - x < 1 / 2
  · refine ⟨(x + y) / 2 - 1 / 2, ?_, ⟨?_, ?_⟩, hclear⟩
    · intro k
      have hx_lo : (1 / 4 : ℝ) < x - ((x + y) / 2 - 1 / 2) := by linarith
      have hx_hi : x - ((x + y) / 2 - 1 / 2) ≤ 1 / 2 := by linarith
      have hy_lo : (1 / 2 : ℝ) ≤ y - ((x + y) / 2 - 1 / 2) := by linarith
      have hy_hi : y - ((x + y) / 2 - 1 / 2) < 3 / 4 := by linarith
      rcases le_or_gt k 0 with hk | hk
      · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        constructor
        · exact le_trans (by linarith) (le_abs_self _)
        · exact le_trans (by linarith) (le_abs_self _)
      · have hk1 : (1 : ℤ) ≤ k := by omega
        have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        constructor
        · exact le_trans (by linarith) (neg_le_abs _)
        · exact le_trans (by linarith) (neg_le_abs _)
    · intro _
      constructor <;> linarith
    · intro hge
      linarith
  · push Not at hlt
    refine ⟨(x + y) / 2, ?_, ⟨?_, ?_⟩, hclear⟩
    · intro k
      have hx_lo : -(1 / 2 : ℝ) ≤ x - (x + y) / 2 := by linarith
      have hx_hi : x - (x + y) / 2 ≤ -(1 / 4 : ℝ) := by linarith
      have hy_lo : (1 / 4 : ℝ) ≤ y - (x + y) / 2 := by linarith
      have hy_hi : y - (x + y) / 2 ≤ 1 / 2 := by linarith
      constructor
      · rcases le_or_gt k (-1) with hk | hk
        · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
          exact le_trans (by linarith) (le_abs_self _)
        · have hk0 : (0 : ℤ) ≤ k := by omega
          have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
          exact le_trans (by linarith) (neg_le_abs _)
      · rcases le_or_gt k 0 with hk | hk
        · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
          exact le_trans (by linarith) (le_abs_self _)
        · have hk1 : (1 : ℤ) ≤ k := by omega
          have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          exact le_trans (by linarith) (neg_le_abs _)
    · intro hlt'
      linarith
    · intro _
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def tensorBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Fin 4 → Fin 4 → V) (p q : Fin 4 → ℝ) : V :=
  ∑ i : Fin 4, ∑ j : Fin 4, (p i * q j) • T i j

def tensorDiff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Fin 4 → Fin 4 → V) (i j : Fin 4) : V :=
  (1 / 2 : ℝ) • (T i i - T j j)

def transportMass (c : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, max (c i) 0

def transportWeight (c : Fin 4 → ℝ) (i k : Fin 4) : ℝ :=
  if transportMass c = 0 then 0 else max (c i) 0 * max (-c k) 0 / transportMass c

lemma transportMass_nonneg (c : Fin 4 → ℝ) : 0 ≤ transportMass c :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma transportWeight_nonneg (c : Fin 4 → ℝ) (i k : Fin 4) :
    0 ≤ transportWeight c i k := by
  unfold transportWeight
  split_ifs with h
  · exact le_rfl
  · have hP : 0 ≤ transportMass c := transportMass_nonneg c
    exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hP

lemma transportMass_neg_eq {c : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, c i = 0) :
    ∑ k : Fin 4, max (-c k) 0 = transportMass c := by
  have hpt : ∀ i : Fin 4, max (c i) 0 - max (-c i) 0 = c i := by
    intro i
    rcases le_total 0 (c i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hs : (∑ i : Fin 4, max (c i) 0) - (∑ i : Fin 4, max (-c i) 0) = ∑ i : Fin 4, c i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hpt i
  rw [hsum] at hs
  unfold transportMass
  linarith

lemma transportMass_eq_half_l1 {c : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, c i = 0) :
    transportMass c = (1 / 2 : ℝ) * ∑ i : Fin 4, |c i| := by
  have hpt : ∀ i : Fin 4, max (c i) 0 + max (-c i) 0 = |c i| := by
    intro i
    rcases le_total 0 (c i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have hs : (∑ i : Fin 4, max (c i) 0) + (∑ i : Fin 4, max (-c i) 0) = ∑ i : Fin 4, |c i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hpt i
  have hneg := transportMass_neg_eq hsum
  unfold transportMass at hneg ⊢
  linarith

lemma transportWeight_row_sum {c : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, c i = 0) (i : Fin 4) :
    ∑ k : Fin 4, transportWeight c i k = max (c i) 0 := by
  unfold transportWeight
  by_cases hP : transportMass c = 0
  · simp only [hP, ↓reduceIte, Finset.sum_const_zero]
    have hle : max (c i) 0 ≤ transportMass c :=
      Finset.single_le_sum (fun j _ => le_max_right (c j) 0) (Finset.mem_univ i)
    linarith [le_max_right (c i) 0]
  · simp only [hP, ↓reduceIte]
    have hpull : (∑ k : Fin 4, max (c i) 0 * max (-c k) 0 / transportMass c) =
        max (c i) 0 * (∑ k : Fin 4, max (-c k) 0) / transportMass c := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [hpull, transportMass_neg_eq hsum, mul_div_cancel_right₀ _ hP]

lemma transportWeight_col_sum {c : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, c i = 0) (k : Fin 4) :
    ∑ i : Fin 4, transportWeight c i k = max (-c k) 0 := by
  unfold transportWeight
  by_cases hP : transportMass c = 0
  · simp only [hP, ↓reduceIte, Finset.sum_const_zero]
    have hneg : ∑ j : Fin 4, max (-c j) 0 = 0 := by rw [transportMass_neg_eq hsum, hP]
    have hle : max (-c k) 0 ≤ ∑ j : Fin 4, max (-c j) 0 :=
      Finset.single_le_sum (fun j _ => le_max_right (-c j) 0) (Finset.mem_univ k)
    linarith [le_max_right (-c k) 0]
  · simp only [hP, ↓reduceIte]
    have hpull : (∑ i : Fin 4, max (c i) 0 * max (-c k) 0 / transportMass c) =
        (∑ i : Fin 4, max (c i) 0) * max (-c k) 0 / transportMass c := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [hpull]
    change transportMass c * max (-c k) 0 / transportMass c = max (-c k) 0
    rw [mul_div_cancel_left₀ _ hP]

theorem transportWeight_total {c : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, c i = 0) :
    ∑ i : Fin 4, ∑ k : Fin 4, transportWeight c i k = (1 / 2 : ℝ) * ∑ i : Fin 4, |c i| := by
  simp_rw [transportWeight_row_sum hsum]
  exact transportMass_eq_half_l1 hsum

theorem diagonal_transport_identity {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Fin 4 → Fin 4 → V) {c : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, c i = 0) :
    ∑ i : Fin 4, c i • T i i =
      ∑ i : Fin 4, ∑ k : Fin 4, transportWeight c i k • (T i i - T k k) := by
  have hrhs : (∑ i : Fin 4, ∑ k : Fin 4, transportWeight c i k • (T i i - T k k)) =
      (∑ i : Fin 4, (∑ k : Fin 4, transportWeight c i k) • T i i) -
      (∑ k : Fin 4, (∑ i : Fin 4, transportWeight c i k) • T k k) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
  rw [hrhs]
  simp_rw [transportWeight_row_sum hsum, transportWeight_col_sum hsum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  congr 1
  rcases le_total 0 (c i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem tensorBilin_orth_decomposition {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i)
    {p q : Fin 4 → ℝ} (horth : ∑ i : Fin 4, p i * q i = 0) :
    tensorBilin T p q =
      (∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then polOff p q i k • T i k else 0) +
      ∑ i : Fin 4, ∑ k : Fin 4, transportWeight (polDiag p q) i k • (T i i - T k k) := by
  have hdiag : ∑ i : Fin 4, polDiag p q i • T i i =
      ∑ i : Fin 4, ∑ k : Fin 4, transportWeight (polDiag p q) i k • (T i i - T k k) :=
    diagonal_transport_identity T horth
  rw [← hdiag]
  unfold tensorBilin polOff polDiag
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  rw [hsymm 1 0, hsymm 2 0, hsymm 3 0, hsymm 2 1, hsymm 3 1, hsymm 3 2]
  simp only [add_smul]
  abel

theorem tensorBilin_orthonormal_seminorm_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i)
    {z : V → ℝ} (hz0 : z 0 = 0) (hzadd : ∀ x y, z (x + y) ≤ z x + z y)
    (hzsmul : ∀ (a : ℝ) (x : V), z (a • x) ≤ |a| * z x)
    {M : ℝ} (hM : 0 ≤ M)
    (hO : ∀ i k : Fin 4, i.val < k.val → z (T i k) ≤ M)
    (hD : ∀ i k : Fin 4, z (T i i - T k k) ≤ M)
    {p q : Fin 4 → ℝ}
    (hp : ∑ i : Fin 4, p i ^ 2 = 1) (hq : ∑ i : Fin 4, q i ^ 2 = 1)
    (horth : ∑ i : Fin 4, p i * q i = 0) :
    z (tensorBilin T p q) ≤ Real.sqrt (13 / 2) * M := by
  have hz_sum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → V), z (∑ x ∈ s, f x) ≤ ∑ x ∈ s, z (f x) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hz0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hzadd _ _).trans (add_le_add le_rfl ih)
  rw [tensorBilin_orth_decomposition hsymm horth]
  refine (hzadd _ _).trans ?_
  have h_off : z (∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then polOff p q i k • T i k else 0) ≤
      (∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then |polOff p q i k| else 0) * M := by
    calc
      z (∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then polOff p q i k • T i k else 0)
          ≤ ∑ i : Fin 4, z (∑ k : Fin 4, if i.val < k.val then polOff p q i k • T i k else 0) :=
            hz_sum _ _
      _ ≤ ∑ i : Fin 4, ∑ k : Fin 4, z (if i.val < k.val then polOff p q i k • T i k else 0) :=
            Finset.sum_le_sum fun i _ => hz_sum _ _
      _ ≤ ∑ i : Fin 4, ∑ k : Fin 4, (if i.val < k.val then |polOff p q i k| else 0) * M := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
            split_ifs with hik
            · exact (hzsmul _ _).trans (mul_le_mul_of_nonneg_left (hO i k hik) (abs_nonneg _))
            · rw [hz0, zero_mul]
      _ = (∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then |polOff p q i k| else 0) * M := by
            simp only [Finset.sum_mul]
  have h_diag : z (∑ i : Fin 4, ∑ k : Fin 4, transportWeight (polDiag p q) i k • (T i i - T k k)) ≤
      ((1 / 2 : ℝ) * ∑ i : Fin 4, |polDiag p q i|) * M := by
    rw [← transportWeight_total (c := polDiag p q) horth]
    calc
      z (∑ i : Fin 4, ∑ k : Fin 4, transportWeight (polDiag p q) i k • (T i i - T k k))
          ≤ ∑ i : Fin 4, z (∑ k : Fin 4, transportWeight (polDiag p q) i k • (T i i - T k k)) :=
            hz_sum _ _
      _ ≤ ∑ i : Fin 4, ∑ k : Fin 4, z (transportWeight (polDiag p q) i k • (T i i - T k k)) :=
            Finset.sum_le_sum fun i _ => hz_sum _ _
      _ ≤ ∑ i : Fin 4, ∑ k : Fin 4, transportWeight (polDiag p q) i k * M := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
            have hwnn : 0 ≤ transportWeight (polDiag p q) i k := transportWeight_nonneg _ _ _
            have hstep := hzsmul (transportWeight (polDiag p q) i k) (T i i - T k k)
            rw [abs_of_nonneg hwnn] at hstep
            exact hstep.trans (mul_le_mul_of_nonneg_left (hD i k) hwnn)
      _ = (∑ i : Fin 4, ∑ k : Fin 4, transportWeight (polDiag p q) i k) * M := by
            simp only [Finset.sum_mul]
  have hpol := polarization_cost_bound hp hq horth
  have htot := mul_le_mul_of_nonneg_right hpol hM
  linarith

def rotVec12 (n : Fin 4 → ℝ) : Fin 4 → ℝ := ![-n 1, n 0, 0, 0]

theorem rotVec12_orth (n : Fin 4 → ℝ) :
    ∑ i : Fin 4, n i * rotVec12 n i = 0 := by
  simp [rotVec12, Fin.sum_univ_four]
  ring

theorem rotVec12_normSq (n : Fin 4 → ℝ) :
    ∑ i : Fin 4, (rotVec12 n i) ^ 2 = n 0 ^ 2 + n 1 ^ 2 := by
  simp [rotVec12, Fin.sum_univ_four]
  ring

theorem tensorBilin_rotFlux_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i) (n : Fin 4 → ℝ) :
    tensorBilin T n (rotVec12 n) =
      (n 0 ^ 2 - n 1 ^ 2) • T 0 1 - (2 * n 0 * n 1) • tensorDiff T 0 1 +
      (n 0 * n 2) • T 1 2 - (n 1 * n 2) • T 0 2 +
      (n 0 * n 3) • T 1 3 - (n 1 * n 3) • T 0 3 := by
  unfold tensorBilin rotVec12 tensorDiff
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, zero_smul, add_zero]
  rw [hsymm 1 0, hsymm 2 0, hsymm 2 1, hsymm 3 0, hsymm 3 1]
  have h1 : (n 0 * n 0) • T 0 1 + (n 1 * -n 1) • T 0 1 = (n 0 ^ 2 - n 1 ^ 2) • T 0 1 := by
    rw [← add_smul]; congr 1; ring
  have h2 : (n 0 * -n 1) • T 0 0 + (n 1 * n 0) • T 1 1 =
      -((2 * n 0 * n 1) • ((1 / 2 : ℝ) • (T 0 0 - T 1 1))) := by
    rw [smul_smul, smul_sub, neg_sub]
    have hc : 2 * n 0 * n 1 * (1 / 2 : ℝ) = n 1 * n 0 := by ring
    rw [hc, sub_eq_add_neg, ← neg_smul]
    have hc2 : -(n 1 * n 0) = n 0 * -n 1 := by ring
    rw [hc2, add_comm]
  have h3 : (n 2 * -n 1) • T 0 2 = -((n 1 * n 2) • T 0 2) := by
    rw [← neg_smul]; congr 1; ring
  have h4 : (n 2 * n 0) • T 1 2 = (n 0 * n 2) • T 1 2 := by congr 1; ring
  have h5 : (n 3 * -n 1) • T 0 3 = -((n 1 * n 3) • T 0 3) := by
    rw [← neg_smul]; congr 1; ring
  have h6 : (n 3 * n 0) • T 1 3 = (n 0 * n 3) • T 1 3 := by congr 1; ring
  calc
    ((n 0 * -n 1) • T 0 0 + (n 0 * n 0) • T 0 1) +
        ((n 1 * -n 1) • T 0 1 + (n 1 * n 0) • T 1 1) +
        ((n 2 * -n 1) • T 0 2 + (n 2 * n 0) • T 1 2) +
        ((n 3 * -n 1) • T 0 3 + (n 3 * n 0) • T 1 3)
        = ((n 0 * n 0) • T 0 1 + (n 1 * -n 1) • T 0 1) +
          ((n 0 * -n 1) • T 0 0 + (n 1 * n 0) • T 1 1) +
          (n 2 * n 0) • T 1 2 + (n 2 * -n 1) • T 0 2 +
          (n 3 * n 0) • T 1 3 + (n 3 * -n 1) • T 0 3 := by abel
    _ = (n 0 ^ 2 - n 1 ^ 2) • T 0 1 + -((2 * n 0 * n 1) • ((1 / 2 : ℝ) • (T 0 0 - T 1 1))) +
          (n 0 * n 2) • T 1 2 + -((n 1 * n 2) • T 0 2) +
          (n 0 * n 3) • T 1 3 + -((n 1 * n 3) • T 0 3) := by
            rw [h1, h2, h3, h4, h5, h6]
    _ = (n 0 ^ 2 - n 1 ^ 2) • T 0 1 - (2 * n 0 * n 1) • ((1 / 2 : ℝ) • (T 0 0 - T 1 1)) +
          (n 0 * n 2) • T 1 2 - (n 1 * n 2) • T 0 2 +
          (n 0 * n 3) • T 1 3 - (n 1 * n 3) • T 0 3 := by abel

def rotFluxMajorant (O D : ℝ) (n : Fin 4 → ℝ) : ℝ :=
  |n 0 ^ 2 - n 1 ^ 2| * O + |2 * n 0 * n 1| * D +
  (|n 0 * n 2| + |n 1 * n 2| + |n 0 * n 3| + |n 1 * n 3|) * O

theorem tensorBilin_rotFlux_seminorm_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i)
    {z : V → ℝ} (hzadd : ∀ x y, z (x + y) ≤ z x + z y)
    (hzsmul : ∀ (a : ℝ) (x : V), z (a • x) ≤ |a| * z x)
    {O D : ℝ}
    (hO01 : z (T 0 1) ≤ O) (hO12 : z (T 1 2) ≤ O) (hO02 : z (T 0 2) ≤ O)
    (hO13 : z (T 1 3) ≤ O) (hO03 : z (T 0 3) ≤ O)
    (hD01 : z (tensorDiff T 0 1) ≤ D) (n : Fin 4 → ℝ) :
    z (tensorBilin T n (rotVec12 n)) ≤ rotFluxMajorant O D n := by
  rw [tensorBilin_rotFlux_eq hsymm n]
  have hneg : ∀ (a : ℝ) (x : V), -(a • x) = (-a) • x := fun a x => by rw [neg_smul]
  have hrew : (n 0 ^ 2 - n 1 ^ 2) • T 0 1 - (2 * n 0 * n 1) • tensorDiff T 0 1 +
      (n 0 * n 2) • T 1 2 - (n 1 * n 2) • T 0 2 +
      (n 0 * n 3) • T 1 3 - (n 1 * n 3) • T 0 3 =
      ((n 0 ^ 2 - n 1 ^ 2) • T 0 1 + (-(2 * n 0 * n 1)) • tensorDiff T 0 1) +
      ((n 0 * n 2) • T 1 2 + (-(n 1 * n 2)) • T 0 2) +
      ((n 0 * n 3) • T 1 3 + (-(n 1 * n 3)) • T 0 3) := by
    simp only [sub_eq_add_neg, hneg]
    abel
  rw [hrew]
  have b1 := (hzsmul (n 0 ^ 2 - n 1 ^ 2) (T 0 1)).trans
    (mul_le_mul_of_nonneg_left hO01 (abs_nonneg _))
  have b2 : z ((-(2 * n 0 * n 1)) • tensorDiff T 0 1) ≤ |2 * n 0 * n 1| * D := by
    have h := (hzsmul (-(2 * n 0 * n 1)) (tensorDiff T 0 1)).trans
      (mul_le_mul_of_nonneg_left hD01 (abs_nonneg _))
    rwa [abs_neg] at h
  have b3 := (hzsmul (n 0 * n 2) (T 1 2)).trans
    (mul_le_mul_of_nonneg_left hO12 (abs_nonneg _))
  have b4 : z ((-(n 1 * n 2)) • T 0 2) ≤ |n 1 * n 2| * O := by
    have h := (hzsmul (-(n 1 * n 2)) (T 0 2)).trans
      (mul_le_mul_of_nonneg_left hO02 (abs_nonneg _))
    rwa [abs_neg] at h
  have b5 := (hzsmul (n 0 * n 3) (T 1 3)).trans
    (mul_le_mul_of_nonneg_left hO13 (abs_nonneg _))
  have b6 : z ((-(n 1 * n 3)) • T 0 3) ≤ |n 1 * n 3| * O := by
    have h := (hzsmul (-(n 1 * n 3)) (T 0 3)).trans
      (mul_le_mul_of_nonneg_left hO03 (abs_nonneg _))
    rwa [abs_neg] at h
  have htri : z (((n 0 ^ 2 - n 1 ^ 2) • T 0 1 + (-(2 * n 0 * n 1)) • tensorDiff T 0 1) +
        ((n 0 * n 2) • T 1 2 + (-(n 1 * n 2)) • T 0 2) +
        ((n 0 * n 3) • T 1 3 + (-(n 1 * n 3)) • T 0 3)) ≤
      z ((n 0 ^ 2 - n 1 ^ 2) • T 0 1) + z ((-(2 * n 0 * n 1)) • tensorDiff T 0 1) +
      z ((n 0 * n 2) • T 1 2) + z ((-(n 1 * n 2)) • T 0 2) +
      z ((n 0 * n 3) • T 1 3) + z ((-(n 1 * n 3)) • T 0 3) := by
    have t1 := hzadd (((n 0 ^ 2 - n 1 ^ 2) • T 0 1 + (-(2 * n 0 * n 1)) • tensorDiff T 0 1) +
      ((n 0 * n 2) • T 1 2 + (-(n 1 * n 2)) • T 0 2))
      ((n 0 * n 3) • T 1 3 + (-(n 1 * n 3)) • T 0 3)
    have t2 := hzadd ((n 0 ^ 2 - n 1 ^ 2) • T 0 1 + (-(2 * n 0 * n 1)) • tensorDiff T 0 1)
      ((n 0 * n 2) • T 1 2 + (-(n 1 * n 2)) • T 0 2)
    have t3 := hzadd ((n 0 ^ 2 - n 1 ^ 2) • T 0 1) ((-(2 * n 0 * n 1)) • tensorDiff T 0 1)
    have t4 := hzadd ((n 0 * n 2) • T 1 2) ((-(n 1 * n 2)) • T 0 2)
    have t5 := hzadd ((n 0 * n 3) • T 1 3) ((-(n 1 * n 3)) • T 0 3)
    linarith
  unfold rotFluxMajorant
  linarith

def hopf (t φ ψ : ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt t * Real.cos φ, Real.sqrt t * Real.sin φ,
    Real.sqrt (1 - t) * Real.cos ψ, Real.sqrt (1 - t) * Real.sin ψ]

theorem hopf_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (φ ψ : ℝ) :
    ∑ i : Fin 4, (hopf t φ ψ i) ^ 2 = 1 := by
  simp only [hopf, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht0, Real.sq_sqrt (sub_nonneg.mpr ht1)]
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq ψ
  calc
    t * Real.cos φ ^ 2 + t * Real.sin φ ^ 2 +
        (1 - t) * Real.cos ψ ^ 2 + (1 - t) * Real.sin ψ ^ 2
        = t * (Real.sin φ ^ 2 + Real.cos φ ^ 2) +
          (1 - t) * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
    _ = 1 := by rw [h1, h2]; ring

def sphere3Integral (f : (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    (1 / 2 : ℝ) * f (hopf t φ ψ)

theorem hopf_sphere3_volume : sphere3Integral (fun _ => 1) = 2 * Real.pi ^ 2 := by
  unfold sphere3Integral
  simp [intervalIntegral.integral_const]
  ring

theorem hopf_rotVec12_norm_integral :
    sphere3Integral (fun n => Real.sqrt (∑ i : Fin 4, (rotVec12 n i) ^ 2)) =
      4 * Real.pi ^ 2 / 3 := by
  unfold sphere3Integral
  have hinner : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin 4, (rotVec12 (hopf t φ ψ) i) ^ 2)) =
      2 * Real.pi ^ 2 * Real.sqrt t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hconst : ∀ φ ψ,
        (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin 4, (rotVec12 (hopf t φ ψ) i) ^ 2) =
        (1 / 2 : ℝ) * Real.sqrt t := by
      intro φ ψ
      rw [rotVec12_normSq]
      simp only [hopf, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, mul_pow, Real.sq_sqrt ht.1]
      have hsc := Real.sin_sq_add_cos_sq φ
      have heq : t * Real.cos φ ^ 2 + t * Real.sin φ ^ 2 = t := by
        calc
          t * Real.cos φ ^ 2 + t * Real.sin φ ^ 2 = t * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
          _ = t := by rw [hsc, mul_one]
      rw [heq]
    simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
    integral_sqrt_unit]
  ring

private lemma integral_abs_sin_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = 2 := by
  have heq : Set.EqOn (fun θ => |Real.sin θ|) Real.sin (Set.uIcc 0 Real.pi) := by
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  rw [intervalIntegral.integral_congr heq, integral_sin]
  simp [Real.cos_pi]
  norm_num

theorem integral_abs_sin_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin θ| = 4 := by
  have hcont : Continuous (fun θ : ℝ => |Real.sin θ|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2 * Real.pi))]
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), |Real.sin θ| = ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| := by
    have hshift := intervalIntegral.integral_comp_add_right (fun θ : ℝ => |Real.sin θ|) Real.pi
      (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_add_pi, abs_neg]
  rw [h2, integral_abs_sin_zero_pi]
  norm_num

theorem integral_abs_cos_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.pi / 2))
    (hcont.intervalIntegrable (Real.pi / 2) (2 * Real.pi))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))
    (hcont.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi))]
  have hcos_half : ∀ θ : ℝ, Real.cos (Real.pi / 2 + θ) = -Real.sin θ := fun θ => by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    have heq : Set.EqOn (fun θ => |Real.cos θ|) Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)
    rw [intervalIntegral.integral_congr heq, integral_cos_quarter]
  have h2 : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ| = 2 := by
    have hshift := intervalIntegral.integral_comp_add_left (fun θ : ℝ => |Real.cos θ|) (Real.pi / 2)
      (a := 0) (b := Real.pi)
    rw [add_zero, show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring] at hshift
    rw [← hshift]
    have heq : Set.EqOn (fun θ => |Real.cos (Real.pi / 2 + θ)|) (fun θ => |Real.sin θ|)
        (Set.uIcc 0 Real.pi) := fun θ _ => by
      dsimp only
      rw [hcos_half, abs_neg]
    rw [intervalIntegral.integral_congr heq, integral_abs_sin_zero_pi]
  have h3 : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| = 1 := by
    have hshift := intervalIntegral.integral_comp_add_left (fun θ : ℝ => |Real.cos θ|) (3 * Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    rw [add_zero, show 3 * Real.pi / 2 + Real.pi / 2 = 2 * Real.pi by ring] at hshift
    rw [← hshift]
    have heq : Set.EqOn (fun θ => |Real.cos (3 * Real.pi / 2 + θ)|) Real.sin
        (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      dsimp only
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have htrig : Real.cos (3 * Real.pi / 2 + θ) = Real.sin θ := by
        rw [show 3 * Real.pi / 2 + θ = (Real.pi / 2 + θ) + Real.pi by ring,
          Real.cos_add_pi, hcos_half, neg_neg]
      rw [htrig, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩)]
    rw [intervalIntegral.integral_congr heq, integral_sin]
    simp [Real.cos_pi_div_two]
  linarith

theorem integral_abs_sin_two_mul_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.sin (2 * φ)| = 4 := by
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ => |Real.sin u|)
    (by norm_num : (2 : ℝ) ≠ 0) (a := 0) (b := 2 * Real.pi)
  rw [mul_zero, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring] at hcomp
  have hcont : Continuous (fun u : ℝ => |Real.sin u|) := by fun_prop
  have h4pi : ∫ u in (0 : ℝ)..(4 * Real.pi), |Real.sin u| = 8 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * Real.pi))
      (hcont.intervalIntegrable (2 * Real.pi) (4 * Real.pi))]
    have h2 : ∫ u in (2 * Real.pi)..(4 * Real.pi), |Real.sin u| =
        ∫ u in (0 : ℝ)..(2 * Real.pi), |Real.sin u| := by
      have hs := intervalIntegral.integral_comp_add_right (fun u : ℝ => |Real.sin u|) (2 * Real.pi)
        (a := 0) (b := 2 * Real.pi)
      rw [zero_add, show 2 * Real.pi + 2 * Real.pi = 4 * Real.pi by ring] at hs
      rw [← hs]
      refine intervalIntegral.integral_congr fun u _ => by simp [Real.sin_add_two_pi]
    rw [h2, integral_abs_sin_two_pi]; norm_num
  rw [h4pi] at hcomp
  simpa using hcomp.trans (by norm_num : (2 : ℝ)⁻¹ * 8 = 4)

theorem integral_abs_cos_two_mul_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos (2 * φ)| = 4 := by
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ => |Real.cos u|)
    (by norm_num : (2 : ℝ) ≠ 0) (a := 0) (b := 2 * Real.pi)
  rw [mul_zero, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring] at hcomp
  have hcont : Continuous (fun u : ℝ => |Real.cos u|) := by fun_prop
  have h4pi : ∫ u in (0 : ℝ)..(4 * Real.pi), |Real.cos u| = 8 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * Real.pi))
      (hcont.intervalIntegrable (2 * Real.pi) (4 * Real.pi))]
    have h2 : ∫ u in (2 * Real.pi)..(4 * Real.pi), |Real.cos u| =
        ∫ u in (0 : ℝ)..(2 * Real.pi), |Real.cos u| := by
      have hs := intervalIntegral.integral_comp_add_right (fun u : ℝ => |Real.cos u|) (2 * Real.pi)
        (a := 0) (b := 2 * Real.pi)
      rw [zero_add, show 2 * Real.pi + 2 * Real.pi = 4 * Real.pi by ring] at hs
      rw [← hs]
      refine intervalIntegral.integral_congr fun u _ => by simp [Real.cos_add_two_pi]
    rw [h2, integral_abs_cos_two_pi]; norm_num
  rw [h4pi] at hcomp
  simpa using hcomp.trans (by norm_num : (2 : ℝ)⁻¹ * 8 = 4)

theorem integral_sqrt_mul_one_sub :
    ∫ t in (0 : ℝ)..1, Real.sqrt (t * (1 - t)) = Real.pi / 8 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := fun θ : ℝ => Real.sin θ ^ 2)
    (f' := fun θ : ℝ => 2 * Real.sin θ * Real.cos θ)
    (g := fun t : ℝ => Real.sqrt (t * (1 - t)))
    (a := 0) (b := Real.pi / 2)
    (fun θ _ => by
      have h := (Real.hasDerivAt_sin θ).pow 2
      convert h using 1
      norm_num)
    (by fun_prop : Continuous (fun θ => 2 * Real.sin θ * Real.cos θ)).continuousOn
    (by fun_prop : Continuous (fun t => Real.sqrt (t * (1 - t)))).continuousOn
  simp only [Real.sin_zero, zero_pow (by decide : 2 ≠ 0), Real.sin_pi_div_two, one_pow] at hsub
  rw [← hsub, ← integral_hopf_cross_radial]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  dsimp only [Function.comp_def]
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  have hs_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
  have hc_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have h1s : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [h1s, ← mul_pow, Real.sqrt_sq (mul_nonneg hs_nn hc_nn)]
  ring

theorem hopf_rotFluxMajorant_integral (O D : ℝ) :
    sphere3Integral (rotFluxMajorant O D) = 2 * Real.pi * (3 * O + D) := by
  unfold sphere3Integral rotFluxMajorant
  have h_n01_sq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (|(hopf t φ ψ 0) ^ 2 - (hopf t φ ψ 1) ^ 2| * O)) =
      4 * Real.pi * t * O := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hpt : ∀ φ ψ,
        (1 / 2 : ℝ) * (|(hopf t φ ψ 0) ^ 2 - (hopf t φ ψ 1) ^ 2| * O) =
        ((1 / 2 : ℝ) * t * O) * |Real.cos (2 * φ)| := by
      intro φ ψ
      simp only [hopf, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, mul_pow, Real.sq_sqrt ht.1]
      have hcos2 : t * Real.cos φ ^ 2 - t * Real.sin φ ^ 2 = t * Real.cos (2 * φ) := by
        rw [Real.cos_two_mul']; ring
      rw [hcos2, abs_mul, abs_of_nonneg ht.1]; ring
    simp_rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hfun : (fun φ : ℝ => 2 * Real.pi * (1 / 2 * t * O * |Real.cos (2 * φ)|)) =
        fun φ => (Real.pi * t * O) * |Real.cos (2 * φ)| := by ext φ; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_abs_cos_two_mul_two_pi]
    ring
  have h_2n01 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (|2 * hopf t φ ψ 0 * hopf t φ ψ 1| * D)) =
      4 * Real.pi * t * D := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hpt : ∀ φ ψ,
        (1 / 2 : ℝ) * (|2 * hopf t φ ψ 0 * hopf t φ ψ 1| * D) =
        ((1 / 2 : ℝ) * t * D) * |Real.sin (2 * φ)| := by
      intro φ ψ
      simp only [hopf, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsin2 : 2 * (Real.sqrt t * Real.cos φ) * (Real.sqrt t * Real.sin φ) =
          t * Real.sin (2 * φ) := by
        calc
          2 * (Real.sqrt t * Real.cos φ) * (Real.sqrt t * Real.sin φ)
              = (Real.sqrt t * Real.sqrt t) * (2 * Real.sin φ * Real.cos φ) := by ring
          _ = t * Real.sin (2 * φ) := by rw [Real.mul_self_sqrt ht.1, ← Real.sin_two_mul]
      rw [hsin2, abs_mul, abs_of_nonneg ht.1]; ring
    simp_rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hfun : (fun φ : ℝ => 2 * Real.pi * (1 / 2 * t * D * |Real.sin (2 * φ)|)) =
        fun φ => (Real.pi * t * D) * |Real.sin (2 * φ)| := by ext φ; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_abs_sin_two_mul_two_pi]
    ring
  have h_cross : ∀ (fφ fψ : ℝ → ℝ),
      (∫ φ in (0 : ℝ)..(2 * Real.pi), |fφ φ|) = 4 →
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), |fψ ψ|) = 4 →
      ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (|(Real.sqrt t * fφ φ) * (Real.sqrt (1 - t) * fψ ψ)| * O)) =
      8 * Real.sqrt (t * (1 - t)) * O := by
    intro fφ fψ hfφ hfψ t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hpt : ∀ φ ψ,
        (1 / 2 : ℝ) * (|(Real.sqrt t * fφ φ) * (Real.sqrt (1 - t) * fψ ψ)| * O) =
        ((1 / 2 : ℝ) * Real.sqrt (t * (1 - t)) * O * |fφ φ|) * |fψ ψ| := by
      intro φ ψ
      have hmul : (Real.sqrt t * fφ φ) * (Real.sqrt (1 - t) * fψ ψ) =
          Real.sqrt (t * (1 - t)) * (fφ φ * fψ ψ) := by
        rw [Real.sqrt_mul ht.1]; ring
      rw [hmul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, hfψ]
    have hfun : (fun φ : ℝ => 1 / 2 * Real.sqrt (t * (1 - t)) * O * |fφ φ| * 4) =
        fun φ => (2 * Real.sqrt (t * (1 - t)) * O) * |fφ φ| := by ext φ; ring
    rw [hfun, intervalIntegral.integral_const_mul, hfφ]
    ring
  have hinner : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (|(hopf t φ ψ 0) ^ 2 - (hopf t φ ψ 1) ^ 2| * O +
          |2 * hopf t φ ψ 0 * hopf t φ ψ 1| * D +
          (|hopf t φ ψ 0 * hopf t φ ψ 2| + |hopf t φ ψ 1 * hopf t φ ψ 2| +
           |hopf t φ ψ 0 * hopf t φ ψ 3| + |hopf t φ ψ 1 * hopf t φ ψ 3|) * O)) =
      4 * Real.pi * t * (O + D) + 32 * Real.sqrt (t * (1 - t)) * O := by
    intro t ht
    let g1 : ℝ → ℝ → ℝ := fun φ ψ => (1 / 2 : ℝ) * (|(hopf t φ ψ 0) ^ 2 - (hopf t φ ψ 1) ^ 2| * O)
    let g2 : ℝ → ℝ → ℝ := fun φ ψ => (1 / 2 : ℝ) * (|2 * hopf t φ ψ 0 * hopf t φ ψ 1| * D)
    let g3 : ℝ → ℝ → ℝ := fun φ ψ => (1 / 2 : ℝ) * (|hopf t φ ψ 0 * hopf t φ ψ 2| * O)
    let g4 : ℝ → ℝ → ℝ := fun φ ψ => (1 / 2 : ℝ) * (|hopf t φ ψ 1 * hopf t φ ψ 2| * O)
    let g5 : ℝ → ℝ → ℝ := fun φ ψ => (1 / 2 : ℝ) * (|hopf t φ ψ 0 * hopf t φ ψ 3| * O)
    let g6 : ℝ → ℝ → ℝ := fun φ ψ => (1 / 2 : ℝ) * (|hopf t φ ψ 1 * hopf t φ ψ 3| * O)
    have hci : ∀ (g : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => g p.1 p.2) →
        ∀ φ, IntervalIntegrable (fun ψ => g φ ψ) volume 0 (2 * Real.pi) :=
      fun g hg φ => (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hci_out : ∀ (g : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => g p.1 p.2) →
        IntervalIntegrable (fun φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), g φ ψ) volume 0 (2 * Real.pi) :=
      fun g hg =>
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 (2 * Real.pi)).intervalIntegrable _ _
    have c1 : Continuous (fun p : ℝ × ℝ => g1 p.1 p.2) := by
      dsimp only [g1, hopf]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; fun_prop
    have c2 : Continuous (fun p : ℝ × ℝ => g2 p.1 p.2) := by
      dsimp only [g2, hopf]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; fun_prop
    have c3 : Continuous (fun p : ℝ × ℝ => g3 p.1 p.2) := by
      dsimp only [g3, hopf]; simp only [Matrix.cons_val_zero, Matrix.cons_val]; fun_prop
    have c4 : Continuous (fun p : ℝ × ℝ => g4 p.1 p.2) := by
      dsimp only [g4, hopf]; simp only [Matrix.cons_val_one, Matrix.cons_val]; fun_prop
    have c5 : Continuous (fun p : ℝ × ℝ => g5 p.1 p.2) := by
      dsimp only [g5, hopf]; simp only [Matrix.cons_val_zero, Matrix.cons_val]; fun_prop
    have c6 : Continuous (fun p : ℝ × ℝ => g6 p.1 p.2) := by
      dsimp only [g6, hopf]; simp only [Matrix.cons_val_one, Matrix.cons_val]; fun_prop
    have hstep1 : ∀ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (|(hopf t φ ψ 0) ^ 2 - (hopf t φ ψ 1) ^ 2| * O +
          |2 * hopf t φ ψ 0 * hopf t φ ψ 1| * D +
          (|hopf t φ ψ 0 * hopf t φ ψ 2| + |hopf t φ ψ 1 * hopf t φ ψ 2| +
           |hopf t φ ψ 0 * hopf t φ ψ 3| + |hopf t φ ψ 1 * hopf t φ ψ 3|) * O)) =
        ((∫ ψ in (0 : ℝ)..(2 * Real.pi), g1 φ ψ) + (∫ ψ in (0 : ℝ)..(2 * Real.pi), g2 φ ψ)) +
        (((∫ ψ in (0 : ℝ)..(2 * Real.pi), g3 φ ψ) + (∫ ψ in (0 : ℝ)..(2 * Real.pi), g4 φ ψ)) +
         ((∫ ψ in (0 : ℝ)..(2 * Real.pi), g5 φ ψ) + (∫ ψ in (0 : ℝ)..(2 * Real.pi), g6 φ ψ))) := by
      intro φ
      have hrew : (fun ψ => (1 / 2 : ℝ) * (|(hopf t φ ψ 0) ^ 2 - (hopf t φ ψ 1) ^ 2| * O +
            |2 * hopf t φ ψ 0 * hopf t φ ψ 1| * D +
            (|hopf t φ ψ 0 * hopf t φ ψ 2| + |hopf t φ ψ 1 * hopf t φ ψ 2| +
             |hopf t φ ψ 0 * hopf t φ ψ 3| + |hopf t φ ψ 1 * hopf t φ ψ 3|) * O)) =
          fun ψ => (g1 φ ψ + g2 φ ψ) + ((g3 φ ψ + g4 φ ψ) + (g5 φ ψ + g6 φ ψ)) := by
        ext ψ; dsimp only [g1, g2, g3, g4, g5, g6]; ring
      rw [hrew,
        intervalIntegral.integral_add ((hci g1 c1 φ).add (hci g2 c2 φ))
          (((hci g3 c3 φ).add (hci g4 c4 φ)).add ((hci g5 c5 φ).add (hci g6 c6 φ))),
        intervalIntegral.integral_add (hci g1 c1 φ) (hci g2 c2 φ),
        intervalIntegral.integral_add ((hci g3 c3 φ).add (hci g4 c4 φ))
          ((hci g5 c5 φ).add (hci g6 c6 φ)),
        intervalIntegral.integral_add (hci g3 c3 φ) (hci g4 c4 φ),
        intervalIntegral.integral_add (hci g5 c5 φ) (hci g6 c6 φ)]
    simp_rw [hstep1]
    rw [intervalIntegral.integral_add ((hci_out g1 c1).add (hci_out g2 c2))
        (((hci_out g3 c3).add (hci_out g4 c4)).add ((hci_out g5 c5).add (hci_out g6 c6))),
      intervalIntegral.integral_add (hci_out g1 c1) (hci_out g2 c2),
      intervalIntegral.integral_add ((hci_out g3 c3).add (hci_out g4 c4))
        ((hci_out g5 c5).add (hci_out g6 c6)),
      intervalIntegral.integral_add (hci_out g3 c3) (hci_out g4 c4),
      intervalIntegral.integral_add (hci_out g5 c5) (hci_out g6 c6)]
    dsimp only [g1, g2, g3, g4, g5, g6]
    rw [h_n01_sq t ht, h_2n01 t ht]
    have h3 : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (|hopf t φ ψ 0 * hopf t φ ψ 2| * O)) = 8 * Real.sqrt (t * (1 - t)) * O := by
      simpa [hopf] using h_cross Real.cos Real.cos integral_abs_cos_two_pi integral_abs_cos_two_pi t ht
    have h4 : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (|hopf t φ ψ 1 * hopf t φ ψ 2| * O)) = 8 * Real.sqrt (t * (1 - t)) * O := by
      simpa [hopf] using h_cross Real.sin Real.cos integral_abs_sin_two_pi integral_abs_cos_two_pi t ht
    have h5 : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (|hopf t φ ψ 0 * hopf t φ ψ 3| * O)) = 8 * Real.sqrt (t * (1 - t)) * O := by
      simpa [hopf] using h_cross Real.cos Real.sin integral_abs_cos_two_pi integral_abs_sin_two_pi t ht
    have h6 : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (|hopf t φ ψ 1 * hopf t φ ψ 3| * O)) = 8 * Real.sqrt (t * (1 - t)) * O := by
      simpa [hopf] using h_cross Real.sin Real.sin integral_abs_sin_two_pi integral_abs_sin_two_pi t ht
    rw [h3, h4, h5, h6]
    ring
  rw [intervalIntegral.integral_congr hinner]
  have hi1 : IntervalIntegrable (fun t : ℝ => 4 * Real.pi * t * (O + D)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => 4 * Real.pi * t * (O + D)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ => 32 * Real.sqrt (t * (1 - t)) * O) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => 32 * Real.sqrt (t * (1 - t)) * O).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi1 hi2]
  have ht1 : ∫ t in (0 : ℝ)..1, 4 * Real.pi * t * (O + D) = 2 * Real.pi * (O + D) := by
    have hrew : (fun t : ℝ => 4 * Real.pi * t * (O + D)) = fun t => (4 * Real.pi * (O + D)) * t := by
      ext t; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_id_unit]; ring
  have ht2 : ∫ t in (0 : ℝ)..1, 32 * Real.sqrt (t * (1 - t)) * O = 4 * Real.pi * O := by
    have hrew : (fun t : ℝ => 32 * Real.sqrt (t * (1 - t)) * O) =
        fun t => (32 * O) * Real.sqrt (t * (1 - t)) := by
      ext t; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_sqrt_mul_one_sub]; ring
  rw [ht1, ht2]
  ring

private lemma hopf_coord_continuous (i : Fin 4) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => hopf p.1.1 p.1.2 p.2 i) := by
  fin_cases i <;> (dsimp [hopf]; fun_prop)

theorem hopf_rotFlux_seminorm_integral_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i)
    {z : V → ℝ} (hzadd : ∀ x y, z (x + y) ≤ z x + z y)
    (hzsmul : ∀ (a : ℝ) (x : V), z (a • x) ≤ |a| * z x)
    (hcont : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      z (tensorBilin T (hopf p.1.1 p.1.2 p.2) (rotVec12 (hopf p.1.1 p.1.2 p.2)))))
    {O D : ℝ}
    (hO01 : z (T 0 1) ≤ O) (hO12 : z (T 1 2) ≤ O) (hO02 : z (T 0 2) ≤ O)
    (hO13 : z (T 1 3) ≤ O) (hO03 : z (T 0 3) ≤ O)
    (hD01 : z (tensorDiff T 0 1) ≤ D) :
    sphere3Integral (fun n => z (tensorBilin T n (rotVec12 n))) ≤ 2 * Real.pi * (3 * O + D) := by
  rw [← hopf_rotFluxMajorant_integral O D]
  unfold sphere3Integral
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    (1 / 2 : ℝ) * z (tensorBilin T (hopf p.1.1 p.1.2 p.2) (rotVec12 (hopf p.1.1 p.1.2 p.2)))
  let G : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    (1 / 2 : ℝ) * rotFluxMajorant O D (hopf p.1.1 p.1.2 p.2)
  have hF_cont : Continuous F := continuous_const.mul hcont
  have hG_cont : Continuous G := by
    have h0 := hopf_coord_continuous 0
    have h1 := hopf_coord_continuous 1
    have h2 := hopf_coord_continuous 2
    have h3 := hopf_coord_continuous 3
    change Continuous (fun p : (ℝ × ℝ) × ℝ => (1 / 2 : ℝ) * (
      |(hopf p.1.1 p.1.2 p.2 0) ^ 2 - (hopf p.1.1 p.1.2 p.2 1) ^ 2| * O +
      |2 * hopf p.1.1 p.1.2 p.2 0 * hopf p.1.1 p.1.2 p.2 1| * D +
      (|hopf p.1.1 p.1.2 p.2 0 * hopf p.1.1 p.1.2 p.2 2| +
       |hopf p.1.1 p.1.2 p.2 1 * hopf p.1.1 p.1.2 p.2 2| +
       |hopf p.1.1 p.1.2 p.2 0 * hopf p.1.1 p.1.2 p.2 3| +
       |hopf p.1.1 p.1.2 p.2 1 * hopf p.1.1 p.1.2 p.2 3|) * O))
    fun_prop
  have h1 : ∀ t φ,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), F ((t, φ), ψ)) ≤
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), G ((t, φ), ψ)) := by
    intro t φ
    refine intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ?_ ?_ ?_
    · exact (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact (hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · intro ψ _
      exact mul_le_mul_of_nonneg_left
        (tensorBilin_rotFlux_seminorm_le hsymm hzadd hzsmul hO01 hO12 hO02 hO13 hO03 hD01 _)
        (by norm_num)
  have hF_mid : Continuous (fun q : ℝ × ℝ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (q, ψ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 (2 * Real.pi)
  have hG_mid : Continuous (fun q : ℝ × ℝ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), G (q, ψ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont 0 (2 * Real.pi)
  have h2 : ∀ t,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), F ((t, φ), ψ)) ≤
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), G ((t, φ), ψ)) := by
    intro t
    refine intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ?_ ?_ ?_
    · exact (hF_mid.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact (hG_mid.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · intro φ _
      exact h1 t φ
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) ?_ ?_ ?_
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_mid 0 (2 * Real.pi)).intervalIntegrable _ _
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_mid 0 (2 * Real.pi)).intervalIntegrable _ _
  · intro t _
    exact h2 t

end YMMassGap.RotationShear
