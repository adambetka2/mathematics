module
public import RadialLT.ChoquetBound
public import RadialLT.Liouville
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Matrix.Basic

@[expose] public section
noncomputable section

namespace RadialLiebThirring

open Finset BigOperators

theorem anisotropy_3d_cubic_identity (α : ℝ) :
    (4 / 3 : ℝ) - 9 * α * (1 - α) ^ 2 = (1 / 3 : ℝ) * (1 - 3 * α) ^ 2 * (4 - 3 * α) := by
  ring

theorem anisotropy_3d_beats_read_schulz {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hne : α ≠ 1 / 3) :
    3 * Real.sqrt α * (1 - α) < 2 / Real.sqrt 3 := by
  have hsq_pos : 0 < (1 - 3 * α) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hne; linarith)
  have h4_pos : 0 < 4 - 3 * α := by linarith
  have hgap : 9 * α * (1 - α) ^ 2 < 4 / 3 := by
    have h := anisotropy_3d_cubic_identity α
    nlinarith
  have hlhs_nonneg : 0 ≤ 3 * Real.sqrt α * (1 - α) := by
    have h1 : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
    have h2 : 0 ≤ 1 - α := by linarith
    positivity
  have hrhs_pos : 0 < 2 / Real.sqrt 3 := by positivity
  have hsq_lt : (3 * Real.sqrt α * (1 - α)) ^ 2 < (2 / Real.sqrt 3) ^ 2 := by
    have hL : (3 * Real.sqrt α * (1 - α)) ^ 2 = 9 * α * (1 - α) ^ 2 := by
      have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
      nlinarith [mul_pow (3 * Real.sqrt α) (1 - α) 2, mul_pow (3 : ℝ) (Real.sqrt α) 2]
    have hR : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hL, hR]
    exact hgap
  nlinarith [sq_nonneg (2 / Real.sqrt 3 - 3 * Real.sqrt α * (1 - α))]

theorem anisotropy_kinetic_rigidity_d {d : ℕ} (hd : 2 ≤ d)
    {T_ω T_perp K_d I_ρ : ℝ} (hTω : 0 < T_ω) (hTp : 0 < T_perp)
    (hRS : ∀ lam : ℝ, 0 < lam →
      lam * T_ω + T_perp ≥ ((3 / 4 : ℝ) ^ (1 / (d : ℝ))) * (lam ^ (1 / (d : ℝ))) * K_d * I_ρ) :
    let T := T_ω + T_perp
    let α := T_ω / T
    let aniso := (d : ℝ) * (α ^ (1 / (d : ℝ))) *
      (((1 - α) / ((d : ℝ) - 1)) ^ (((d : ℝ) - 1) / (d : ℝ)))
    aniso * T ≥ ((3 / 4 : ℝ) ^ (1 / (d : ℝ))) * K_d * I_ρ := by
  intro T α aniso
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hα_pos : 0 < α := div_pos hTω hT_pos
  have h1mα : 1 - α = T_perp / T := by
    dsimp [α, T]
    field_simp
    ring
  have h1mα_pos : 0 < 1 - α := by rw [h1mα]; exact div_pos hTp hT_pos
  let lam : ℝ := (1 - α) / (((d : ℝ) - 1) * α)
  have hlam_pos : 0 < lam := div_pos h1mα_pos (mul_pos hd1_pos hα_pos)
  have hbound := hRS lam hlam_pos
  have hlhs_eq : lam * T_ω + T_perp = ((d : ℝ) / ((d : ℝ) - 1)) * (1 - α) * T := by
    have hTω_eq : T_ω = α * T := by
      dsimp [α]; field_simp
    have hTp_eq : T_perp = (1 - α) * T := by
      rw [h1mα]; field_simp
    rw [hTω_eq, hTp_eq]
    dsimp [lam]
    field_simp
    ring
  have hlam_pow_pos : 0 < lam ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hlam_pos _
  have hfac : ((d : ℝ) / ((d : ℝ) - 1)) * (1 - α) / (lam ^ (1 / (d : ℝ))) = aniso := by
    dsimp [aniso, lam]
    have hdiv_pos : 0 < (1 - α) / ((d : ℝ) - 1) := div_pos h1mα_pos hd1_pos
    have hlam_eq : (1 - α) / (((d : ℝ) - 1) * α) = ((1 - α) / ((d : ℝ) - 1)) / α := by
      field_simp
    rw [hlam_eq, Real.div_rpow hdiv_pos.le hα_pos.le]
    have h1 : (1 - α) / ((d : ℝ) - 1) =
        (((1 - α) / ((d : ℝ) - 1)) ^ (1 / (d : ℝ))) *
          (((1 - α) / ((d : ℝ) - 1)) ^ (((d : ℝ) - 1) / (d : ℝ))) := by
      rw [← Real.rpow_add hdiv_pos]
      have hexp : 1 / (d : ℝ) + ((d : ℝ) - 1) / (d : ℝ) = 1 := by field_simp; ring
      rw [hexp, Real.rpow_one]
    have hdp : 0 < (((1 - α) / ((d : ℝ) - 1)) ^ (1 / (d : ℝ))) := Real.rpow_pos_of_pos hdiv_pos _
    have hαp : 0 < α ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hα_pos _
    calc
      (d : ℝ) / ((d : ℝ) - 1) * (1 - α) /
          (((1 - α) / ((d : ℝ) - 1)) ^ (1 / (d : ℝ)) / α ^ (1 / (d : ℝ)))
          = (d : ℝ) * ((1 - α) / ((d : ℝ) - 1)) * α ^ (1 / (d : ℝ)) /
              (((1 - α) / ((d : ℝ) - 1)) ^ (1 / (d : ℝ))) := by
            field_simp
      _ = (d : ℝ) * ((((1 - α) / ((d : ℝ) - 1)) ^ (1 / (d : ℝ))) *
            (((1 - α) / ((d : ℝ) - 1)) ^ (((d : ℝ) - 1) / (d : ℝ)))) * α ^ (1 / (d : ℝ)) /
            (((1 - α) / ((d : ℝ) - 1)) ^ (1 / (d : ℝ))) := by
          rw [← h1]
      _ = (d : ℝ) * α ^ (1 / (d : ℝ)) *
            (((1 - α) / ((d : ℝ) - 1)) ^ (((d : ℝ) - 1) / (d : ℝ))) := by
          field_simp
  have hdiv := div_le_div_of_nonneg_right hbound hlam_pow_pos.le
  rw [hlhs_eq] at hdiv
  have hlhs_simp : ((d : ℝ) / ((d : ℝ) - 1)) * (1 - α) * T / (lam ^ (1 / (d : ℝ))) = aniso * T := by
    rw [mul_div_right_comm, hfac]
  have hrhs_simp : ((3 / 4 : ℝ) ^ (1 / (d : ℝ))) * (lam ^ (1 / (d : ℝ))) * K_d * I_ρ /
      (lam ^ (1 / (d : ℝ))) = ((3 / 4 : ℝ) ^ (1 / (d : ℝ))) * K_d * I_ρ := by
    field_simp
  rw [hlhs_simp, hrhs_simp] at hdiv
  exact hdiv

theorem anisotropy_3d_exact_semiclassical {T_ω T_perp K_3 I_ρ : ℝ}
    (hTω : 0 < T_ω) (hTp : 0 < T_perp)
    (haniso : 9 * (T_ω / (T_ω + T_perp)) * (1 - T_ω / (T_ω + T_perp)) ^ 2 ≤ 1)
    (hRS : ∀ lam : ℝ, 0 < lam →
      lam * T_ω + T_perp ≥ ((3 / 4 : ℝ) ^ (1 / (3 : ℝ))) * (lam ^ (1 / (3 : ℝ))) * K_3 * I_ρ) :
    T_ω + T_perp ≥ K_3 * I_ρ := by
  have hmain := anisotropy_kinetic_rigidity_d (d := 3) (by omega) hTω hTp hRS
  dsimp only at hmain
  set T := T_ω + T_perp
  set α := T_ω / T
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hα_pos : 0 < α := div_pos hTω hT_pos
  have h1mα : 1 - α = T_perp / T := by dsimp [α, T]; field_simp; ring
  have h1mα_pos : 0 < 1 - α := by rw [h1mα]; exact div_pos hTp hT_pos
  set A := (3 : ℝ) * (α ^ (1 / (3 : ℝ))) * (((1 - α) / ((3 : ℝ) - 1)) ^ (((3 : ℝ) - 1) / (3 : ℝ)))
  have hA3 : A ^ 3 = (27 / 4 : ℝ) * α * (1 - α) ^ 2 := by
    have h31 : ((3 : ℝ) - 1) = 2 := by norm_num
    have h12 : (1 - α) / 2 ≥ 0 := by linarith
    have hA_eq : A = 3 * α ^ ((1 : ℝ) / 3) * ((1 - α) / 2) ^ ((2 : ℝ) / 3) := by
      dsimp [A]; rw [h31]
    rw [hA_eq, mul_pow, mul_pow]
    have hp1 : (α ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]; norm_num
    have hp2 : (((1 - α) / 2) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = ((1 - α) / 2) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h12]
      have : (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    rw [hp1, hp2]; ring
  have hA_le : A ≤ (3 / 4 : ℝ) ^ (1 / (3 : ℝ)) := by
    have hA3_le : A ^ 3 ≤ 3 / 4 := by rw [hA3]; linarith
    have hR3 : ((3 / 4 : ℝ) ^ (1 / (3 : ℝ))) ^ (3 : ℕ) = 3 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]; norm_num
    have hR_pos : 0 < (3 / 4 : ℝ) ^ (1 / (3 : ℝ)) := by positivity
    by_contra hlt
    push Not at hlt
    have hpow : ((3 / 4 : ℝ) ^ (1 / (3 : ℝ))) ^ 3 < A ^ 3 :=
      pow_lt_pow_left₀ hlt hR_pos.le (by norm_num)
    linarith
  have h34_pos : 0 < (3 / 4 : ℝ) ^ (1 / (3 : ℝ)) := by positivity
  have hAT : A * T ≤ (3 / 4 : ℝ) ^ (1 / (3 : ℝ)) * T := mul_le_mul_of_nonneg_right hA_le hT_pos.le
  have hmain' : (3 / 4 : ℝ) ^ (1 / (3 : ℝ)) * (K_3 * I_ρ) ≤ A * T := by
    have hcast : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [hcast] at hmain
    have h1 : (3 / 4 : ℝ) ^ (1 / (3 : ℝ)) * (K_3 * I_ρ) =
        (3 / 4 : ℝ) ^ (1 / (3 : ℝ)) * K_3 * I_ρ := by ring
    have h2 : A * T =
        (3 : ℝ) * (α ^ (1 / (3 : ℝ))) * (((1 - α) / ((3 : ℝ) - 1)) ^ (((3 : ℝ) - 1) / (3 : ℝ))) * T := rfl
    linarith
  exact le_of_mul_le_mul_left (hmain'.trans hAT) h34_pos

theorem anisotropy_3d_explicit_thresholds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hwin : α ≤ 149 / 1000 ∨ 563 / 1000 ≤ α) :
    9 * α * (1 - α) ^ 2 ≤ 1 := by
  rcases hwin with hlo | hhi
  · have hfac : 9 * (149 / 1000 : ℝ) * (1 - 149 / 1000) ^ 2 - 9 * α * (1 - α) ^ 2 =
        9 * (149 / 1000 - α) * (1 - 2 * (α + 149 / 1000) + α ^ 2 + α * (149 / 1000) + (149 / 1000) ^ 2) := by
      ring
    have hpos : 0 ≤ 1 - 2 * (α + 149 / 1000) + α ^ 2 + α * (149 / 1000) + (149 / 1000) ^ 2 := by
      nlinarith
    have hval : 9 * (149 / 1000 : ℝ) * (1 - 149 / 1000) ^ 2 ≤ 1 := by norm_num
    nlinarith
  · have hfac : 9 * (563 / 1000 : ℝ) * (1 - 563 / 1000) ^ 2 - 9 * α * (1 - α) ^ 2 =
        9 * (α - 563 / 1000) * (2 * (α + 563 / 1000) - 1 - α ^ 2 - α * (563 / 1000) - (563 / 1000) ^ 2) := by
      ring
    have hpos : 0 ≤ 2 * (α + 563 / 1000) - 1 - α ^ 2 - α * (563 / 1000) - (563 / 1000) ^ 2 := by
      nlinarith
    have hval : 9 * (563 / 1000 : ℝ) * (1 - 563 / 1000) ^ 2 ≤ 1 := by norm_num
    nlinarith

theorem anisotropy_2d_exact_semiclassical {T_ω T_perp K_2 I_ρ : ℝ}
    (hTω : 0 < T_ω) (hTp : 0 < T_perp)
    (haniso : T_ω / (T_ω + T_perp) ≤ 1 / 4 ∨ 3 / 4 ≤ T_ω / (T_ω + T_perp))
    (hRS : ∀ lam : ℝ, 0 < lam →
      lam * T_ω + T_perp ≥ ((3 / 4 : ℝ) ^ (1 / (2 : ℝ))) * (lam ^ (1 / (2 : ℝ))) * K_2 * I_ρ) :
    T_ω + T_perp ≥ K_2 * I_ρ := by
  have hmain := anisotropy_kinetic_rigidity_d (d := 2) (by omega) hTω hTp hRS
  dsimp only at hmain
  set T := T_ω + T_perp
  set α := T_ω / T
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hα_pos : 0 < α := div_pos hTω hT_pos
  have h1mα : 1 - α = T_perp / T := by dsimp [α, T]; field_simp; ring
  have h1mα_pos : 0 < 1 - α := by rw [h1mα]; exact div_pos hTp hT_pos
  have h4α : 4 * α * (1 - α) ≤ 3 / 4 := by
    rcases haniso with hlo | hhi <;> nlinarith
  set A := (2 : ℝ) * (α ^ (1 / (2 : ℝ))) * (((1 - α) / ((2 : ℝ) - 1)) ^ (((2 : ℝ) - 1) / (2 : ℝ)))
  have hA2 : A ^ 2 = 4 * α * (1 - α) := by
    have h21 : ((2 : ℝ) - 1) = 1 := by norm_num
    have hA_eq : A = 2 * α ^ ((1 : ℝ) / 2) * (1 - α) ^ ((1 : ℝ) / 2) := by
      dsimp [A]; rw [h21, div_one]
    rw [hA_eq, mul_pow, mul_pow]
    have hp1 : (α ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]; norm_num
    have hp2 : ((1 - α) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = 1 - α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1mα_pos.le]; norm_num
    rw [hp1, hp2]; ring
  have h34_pos : 0 < (3 / 4 : ℝ) ^ (1 / (2 : ℝ)) := by positivity
  have hR2 : ((3 / 4 : ℝ) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = 3 / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]; norm_num
  have hA_le : A ≤ (3 / 4 : ℝ) ^ (1 / (2 : ℝ)) := by
    by_contra hlt
    push Not at hlt
    have hpow : ((3 / 4 : ℝ) ^ (1 / (2 : ℝ))) ^ 2 < A ^ 2 :=
      pow_lt_pow_left₀ hlt h34_pos.le (by norm_num)
    linarith
  have hAT : A * T ≤ (3 / 4 : ℝ) ^ (1 / (2 : ℝ)) * T := mul_le_mul_of_nonneg_right hA_le hT_pos.le
  have hmain' : (3 / 4 : ℝ) ^ (1 / (2 : ℝ)) * (K_2 * I_ρ) ≤ A * T := by
    have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast] at hmain
    have h1 : (3 / 4 : ℝ) ^ (1 / (2 : ℝ)) * (K_2 * I_ρ) =
        (3 / 4 : ℝ) ^ (1 / (2 : ℝ)) * K_2 * I_ρ := by ring
    have h2 : A * T =
        (2 : ℝ) * (α ^ (1 / (2 : ℝ))) * (((1 - α) / ((2 : ℝ) - 1)) ^ (((2 : ℝ) - 1) / (2 : ℝ))) * T := rfl
    linarith
  exact le_of_mul_le_mul_left (hmain'.trans hAT) h34_pos

theorem transport_exact_cross_cancellation {d N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (gρ : Fin d → ℝ) (u : Fin N → ℝ) (du : Fin N → Fin d → ℝ)
    (hunit : ∑ j : Fin N, (u j) ^ 2 = 1)
    (htang : ∀ a : Fin d, ∑ j : Fin N, u j * du j a = 0) :
    ∑ j : Fin N, ∑ a : Fin d, (gρ a * u j + Real.sqrt ρ * du j a) ^ 2 =
      (∑ a : Fin d, (gρ a) ^ 2) + ρ * ∑ j : Fin N, ∑ a : Fin d, (du j a) ^ 2 := by
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hexpand : ∀ j : Fin N, ∀ a : Fin d,
      (gρ a * u j + Real.sqrt ρ * du j a) ^ 2 =
        (gρ a) ^ 2 * (u j) ^ 2 + 2 * gρ a * Real.sqrt ρ * (u j * du j a) +
          ρ * (du j a) ^ 2 := fun j a => by
    nlinarith [hsq]
  simp_rw [hexpand, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin N, ∑ a : Fin d, (gρ a) ^ 2 * (u j) ^ 2 = ∑ a : Fin d, (gρ a) ^ 2 := by
    rw [Finset.sum_comm]
    have : ∀ a : Fin d, ∑ j : Fin N, (gρ a) ^ 2 * (u j) ^ 2 = (gρ a) ^ 2 := fun a => by
      rw [← Finset.mul_sum, hunit, mul_one]
    simp_rw [this]
  have h2 : ∑ j : Fin N, ∑ a : Fin d, 2 * gρ a * Real.sqrt ρ * (u j * du j a) = 0 := by
    rw [Finset.sum_comm]
    have : ∀ a : Fin d, ∑ j : Fin N, 2 * gρ a * Real.sqrt ρ * (u j * du j a) = 0 := fun a => by
      rw [← Finset.mul_sum, htang a, mul_zero]
    simp_rw [this, Finset.sum_const_zero]
  have h3 : ∑ j : Fin N, ∑ a : Fin d, ρ * (du j a) ^ 2 =
      ρ * ∑ j : Fin N, ∑ a : Fin d, (du j a) ^ 2 := by
    simp_rw [← Finset.mul_sum]
  rw [h1, h2, h3, add_zero]

theorem transport_quadratic_collapse_d {d : ℕ} (hd : 1 ≤ d) {w : ℝ} (hw : 0 < w)
    (gw : Fin d → ℝ) (Ghat M : Matrix (Fin d) (Fin d) ℝ) :
    let ρ := w ^ d
    let gρ : Fin d → ℝ := fun a => (d : ℝ) * w ^ (d - 1) * gw a
    let G : Matrix (Fin d) (Fin d) ℝ := (w ^ 2) • Ghat
    (1 / (4 * ρ ^ 2)) * (∑ a : Fin d, ∑ b : Fin d, gρ a * G a b * gρ b) +
        (∑ a : Fin d, ∑ b : Fin d, G a b * M b a) =
      ((d : ℝ) ^ 2 / 4) * (∑ a : Fin d, ∑ b : Fin d, gw a * Ghat a b * gw b) +
        w ^ 2 * (∑ a : Fin d, ∑ b : Fin d, Ghat a b * M b a) := by
  intro ρ gρ G
  have hρ_pos : 0 < ρ := pow_pos hw d
  have hpow : w ^ (d - 1) * w = w ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have hterm1 : (1 / (4 * ρ ^ 2)) * (∑ a : Fin d, ∑ b : Fin d, gρ a * G a b * gρ b) =
      ((d : ℝ) ^ 2 / 4) * (∑ a : Fin d, ∑ b : Fin d, gw a * Ghat a b * gw b) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [ρ, gρ, G, Matrix.smul_apply, smul_eq_mul]
    have hsq_eq : (w ^ (d - 1)) ^ 2 * w ^ 2 = (w ^ d) ^ 2 := by
      calc (w ^ (d - 1)) ^ 2 * w ^ 2 = (w ^ (d - 1) * w) ^ 2 := by ring
      _ = (w ^ d) ^ 2 := by rw [hpow]
    have hwd_ne : (w ^ d) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero d hw.ne')
    calc
      1 / (4 * (w ^ d) ^ 2) *
          ((d : ℝ) * w ^ (d - 1) * gw a * (w ^ 2 * Ghat a b) * ((d : ℝ) * w ^ (d - 1) * gw b))
          = 1 / (4 * (w ^ d) ^ 2) *
              (((w ^ (d - 1)) ^ 2 * w ^ 2) * ((d : ℝ) ^ 2 * (gw a * Ghat a b * gw b))) := by ring
      _ = 1 / (4 * (w ^ d) ^ 2) *
            ((w ^ d) ^ 2 * ((d : ℝ) ^ 2 * (gw a * Ghat a b * gw b))) := by rw [hsq_eq]
      _ = (d : ℝ) ^ 2 / 4 * (gw a * Ghat a b * gw b) := by field_simp [hwd_ne]
  have hterm2 : (∑ a : Fin d, ∑ b : Fin d, G a b * M b a) =
      w ^ 2 * (∑ a : Fin d, ∑ b : Fin d, Ghat a b * M b a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [G, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hterm1, hterm2]

theorem transport_amgm_determinant_lower_bound {d : ℕ} (hd : 1 ≤ d)
    (g m : Fin d → ℝ) (hg : ∀ a, 0 ≤ g a) (hm : ∀ a, 0 ≤ m a)
    (hdet : ∏ a : Fin d, g a = 1) :
    (d : ℝ) * (∏ a : Fin d, m a) ^ (1 / (d : ℝ)) ≤ ∑ a : Fin d, g a * m a := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsum_w : ∑ _a : Fin d, (1 / (d : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d => (1 / (d : ℝ))) (fun a => g a * m a)
    (fun _ _ => by positivity) hsum_w (fun a _ => mul_nonneg (hg a) (hm a))
  have hprod_rpow : ∀ (s : Finset (Fin d)),
      (∏ a ∈ s, g a * m a) ^ (1 / (d : ℝ)) = ∏ a ∈ s, (g a * m a) ^ (1 / (d : ℝ)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx,
        Real.mul_rpow (mul_nonneg (hg x) (hm x))
          (Finset.prod_nonneg fun a _ => mul_nonneg (hg a) (hm a)), ih]
  have hprod_eq : ∏ a : Fin d, (g a * m a) ^ (1 / (d : ℝ)) =
      (∏ a : Fin d, m a) ^ (1 / (d : ℝ)) := by
    rw [← hprod_rpow Finset.univ, Finset.prod_mul_distrib, hdet, one_mul]
  have hsum_eq : ∑ a : Fin d, (1 / (d : ℝ)) * (g a * m a) =
      (1 / (d : ℝ)) * ∑ a : Fin d, g a * m a := by
    rw [← Finset.mul_sum]
  rw [hprod_eq, hsum_eq] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hd_pos.le
  have hcancel : (d : ℝ) * ((1 / (d : ℝ)) * ∑ a : Fin d, g a * m a) =
      ∑ a : Fin d, g a * m a := by field_simp
  rw [hcancel] at hmul
  exact hmul

theorem transport_sl_degeneration_obstruction {d : ℕ} (hd : 2 ≤ d)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ (diagG : Fin d → ℝ),
      (∀ a, 0 < diagG a) ∧
      (∏ a : Fin d, diagG a = 1) ∧
      diagG ⟨0, by omega⟩ * c < δ := by
  let ε : ℝ := min (1 / 2) (δ / (2 * (c + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let diagG : Fin d → ℝ := fun a => if a.1 = 0 then ε ^ (d - 1) else ε⁻¹
  refine ⟨diagG, ?_, ?_, ?_⟩
  · intro a
    dsimp [diagG]
    split_ifs
    · exact pow_pos hε_pos _
    · exact inv_pos.mpr hε_pos
  · have h0mem : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase _ _ h0mem]
    have hhead : diagG ⟨0, by omega⟩ = ε ^ (d - 1) := by simp [diagG]
    have htail : ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩, diagG a = (ε⁻¹) ^ (d - 1) := by
      have hcongr : ∀ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), diagG a = ε⁻¹ := by
        intro a ha
        have hne : a ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ha).1
        have hne0 : a.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [diagG, hne0]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem h0mem,
        Finset.card_univ, Fintype.card_fin]
    rw [hhead, htail, ← mul_pow, mul_inv_cancel₀ hε_pos.ne', one_pow]
  · have hhead : diagG ⟨0, by omega⟩ = ε ^ (d - 1) := by simp [diagG]
    rw [hhead]
    have hpow_le : ε ^ (d - 1) ≤ ε := by
      calc ε ^ (d - 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega)
      _ = ε := pow_one ε
    have hε_bound : ε ≤ δ / (2 * (c + 1)) := min_le_right _ _
    have h1 : ε ^ (d - 1) * c ≤ (δ / (2 * (c + 1))) * c :=
      mul_le_mul_of_nonneg_right (hpow_le.trans hε_bound) hc
    have h2 : (δ / (2 * (c + 1))) * c < δ := by
      have hc1 : 0 < c + 1 := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (c + 1))]
      nlinarith
    linarith

theorem radial_3d_surplus_linear_lower_bound (L : ℕ) (a : ℝ) :
    (1 / 2 : ℝ) * a ^ 2 - ∑ ℓ ∈ Finset.Icc 1 L, (2 * (ℓ : ℝ) + 1) * (a - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) ≥
      (1 / 2 : ℝ) * a - 1 / 8 := by
  have hid : (1 / 2 : ℝ) * a ^ 2 -
      ∑ ℓ ∈ Finset.Icc 1 L, (2 * (ℓ : ℝ) + 1) * (a - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) =
      (1 / 2 : ℝ) * (a - (L : ℝ) * ((L : ℝ) + 2)) ^ 2 + (1 / 2 : ℝ) * ((L : ℝ) * ((L : ℝ) + 2)) := by
    induction L with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot]
      push_cast
      linarith
  rw [hid]
  set u : ℝ := a - (L : ℝ) * ((L : ℝ) + 2)
  have hsq : (1 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * ((L : ℝ) * ((L : ℝ) + 2)) -
      ((1 / 2 : ℝ) * a - 1 / 8) = (1 / 2 : ℝ) * (u - 1 / 2) ^ 2 := by
    dsimp [u]; ring
  nlinarith [sq_nonneg (u - 1 / 2)]

theorem radial_3d_langer_midpoint_obstruction (M : ℕ) :
    ∑ ℓ ∈ Finset.range M, (2 * (ℓ : ℝ) + 1) * ((M : ℝ) ^ 2 - ((ℓ : ℝ) + 1 / 2) ^ 2) =
      (1 / 2 : ℝ) * (M : ℝ) ^ 4 + (1 / 4 : ℝ) * (M : ℝ) ^ 2 := by
  have hsum1 : ∀ K : ℕ, ∑ ℓ ∈ Finset.range K, (2 * (ℓ : ℝ) + 1) = (K : ℝ) ^ 2 := by
    intro K; induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum3 : ∀ K : ℕ, ∑ ℓ ∈ Finset.range K, (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1 / 2) ^ 2 =
      (1 / 2 : ℝ) * (K : ℝ) ^ 4 - (1 / 4 : ℝ) * (K : ℝ) ^ 2 := by
    intro K; induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsplit : ∑ ℓ ∈ Finset.range M, (2 * (ℓ : ℝ) + 1) * ((M : ℝ) ^ 2 - ((ℓ : ℝ) + 1 / 2) ^ 2) =
      (M : ℝ) ^ 2 * (∑ ℓ ∈ Finset.range M, (2 * (ℓ : ℝ) + 1)) -
        ∑ ℓ ∈ Finset.range M, (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1 / 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  rw [hsplit, hsum1 M, hsum3 M]
  ring

theorem liouville_schwarzian_criticality_and_floor :
    (∀ α : ℝ, (∀ y : ℝ, 0 ≤ y →
        0 ≤ ((1 - 4 * α) + (6 - 8 * α) * y - 4 * α * y ^ 2) / (4 * (1 + y) ^ 3)) ↔ α ≤ 0) ∧
    (∀ y : ℝ, 0 ≤ y → -(3 / 250 : ℝ) ≤ y * (4 - y) / (4 * (1 + y) ^ 3)) := by
  constructor
  · intro α
    constructor
    · intro h
      by_contra hpos
      push Not at hpos
      let y0 : ℝ := 2 / α + 4
      have hy0 : 0 ≤ y0 := by dsimp [y0]; positivity
      have hval := h y0 hy0
      have hden : 0 < 4 * (1 + y0) ^ 3 := by positivity
      have hnum : 0 ≤ (1 - 4 * α) + (6 - 8 * α) * y0 - 4 * α * y0 ^ 2 := by
        exact (div_nonneg_iff.mp hval).elim (fun ⟨h1, _⟩ => h1) (fun ⟨_, h2⟩ => by linarith)
      have hneg : (1 - 4 * α) + (6 - 8 * α) * y0 - 4 * α * y0 ^ 2 < 0 := by
        dsimp [y0]
        have hα_ne : α ≠ 0 := hpos.ne'
        have hcalc : (1 - 4 * α) + (6 - 8 * α) * (2 / α + 4) - 4 * α * (2 / α + 4) ^ 2 =
            -(4 / α + 100 * α + 55) := by field_simp [hα_ne]; ring
        rw [hcalc]
        have : 0 < 4 / α := by positivity
        linarith
      linarith
    · intro hα y hy
      have hden : 0 < 4 * (1 + y) ^ 3 := by positivity
      refine div_nonneg ?_ hden.le
      nlinarith [sq_nonneg y]
  · intro y hy
    have hden : 0 < 4 * (1 + y) ^ 3 := by positivity
    rw [le_div_iff₀ hden]

    have hpoly : 0 ≤ 12 * (1 + y) ^ 3 + 250 * (y * (4 - y)) := by
      have hid : 12 * (1 + y) ^ 3 + 250 * (y * (4 - y)) =
          12 * y * (y - 9) ^ 2 + 2 * y ^ 2 + 64 * y + 12 := by ring
      rw [hid]
      positivity
    linarith

theorem witten_3d_hypercube_alternating_identity (a h₁ h₂ h₃ : ℝ) :
    ((a - h₁ - h₂ - h₃) ^ 3
      - ((a + h₁ - h₂ - h₃) ^ 3 + (a - h₁ + h₂ - h₃) ^ 3 + (a - h₁ - h₂ + h₃) ^ 3)
      + ((a + h₁ + h₂ - h₃) ^ 3 + (a + h₁ - h₂ + h₃) ^ 3 + (a - h₁ + h₂ + h₃) ^ 3)
      - (a + h₁ + h₂ + h₃) ^ 3) = -48 * h₁ * h₂ * h₃ := by
  ring

theorem inv_L_cl_one_three : (L_cl 1 3)⁻¹ = 15 * Real.pi ^ 2 := by
  rw [L_cl_one_three, one_div, inv_inv]

end RadialLiebThirring
