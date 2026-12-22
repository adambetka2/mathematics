module

public import Gromov.Physics.YangMills.Prolonged.Covariance

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Physics Gromov.Physics.YangMills

namespace Gromov.Physics.YangMills.Prolonged

private lemma pderiv_x0_pow_smul (m : ℕ) (i : Fin 3) (c : ℝ) (v : Vec 3) (x : Vec 3) :
    pderiv i (fun y : Vec 3 => (c * (y 0) ^ (m + 1)) • v) x =
      (if i = 0 then c * ((m + 1 : ℕ) : ℝ) * (x 0) ^ m else 0) • v := by
  have hx0_cd : ContDiff ℝ ∞ (fun y : Vec 3 => y 0) :=
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3)
  have hf_cd : ContDiff ℝ ∞ (fun y : Vec 3 => (c * (y 0) ^ (m + 1)) • v) :=
    (contDiff_const.mul (hx0_cd.pow (m + 1))).smul contDiff_const
  have hx0_d : HasDerivAt (fun t : ℝ => (x + t • eVec i) 0) (if i = 0 then 1 else 0) 0 := by
    have hfn : (fun t : ℝ => (x + t • eVec i) 0) = fun t => x 0 + t * (if i = 0 then 1 else 0) := by
      funext t; by_cases hi : i = 0 <;> simp [hi, eVec]
    rw [hfn]
    simpa using (hasDerivAt_const (0 : ℝ) (x 0)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (if i = 0 then (1 : ℝ) else 0))
  have hpow_d : HasDerivAt (fun t : ℝ => c * ((x + t • eVec i) 0) ^ (m + 1))
      (if i = 0 then c * ((m + 1 : ℕ) : ℝ) * (x 0) ^ m else 0) 0 := by
    have h1 := (hx0_d.pow (m + 1)).const_mul c
    by_cases hi : i = 0
    · simpa [hi, zero_smul, add_zero, mul_assoc] using h1
    · simpa [hi, zero_smul, add_zero] using h1
  have hline : HasDerivAt (fun t : ℝ => (c * ((x + t • eVec i) 0) ^ (m + 1)) • v)
      ((if i = 0 then c * ((m + 1 : ℕ) : ℝ) * (x 0) ^ m else 0) • v) 0 :=
    hpow_d.smul_const v
  exact (hasDerivAt_pderiv_line i (hf_cd.contDiffAt.differentiableAt (by simp))).unique hline

private lemma pderiv_x0_smul (i : Fin 3) (v : Vec 3) (x : Vec 3) :
    pderiv i (fun y : Vec 3 => y 0 • v) x = (if i = 0 then v else 0) := by
  have h := pderiv_x0_pow_smul 0 i 1 v x
  have hfn : (fun y : Vec 3 => ((1 : ℝ) * (y 0) ^ (0 + 1)) • v) = fun y => y 0 • v := by
    funext y; simp
  rw [hfn] at h
  rw [h]
  by_cases hi : i = 0 <;> simp [hi]

private lemma pderiv_x0_cube_smul (i : Fin 3) (v : Vec 3) (x : Vec 3) :
    pderiv i (fun y : Vec 3 => (y 0) ^ 3 • v) x =
      (if i = 0 then (3 * (x 0) ^ 2) • v else 0) := by
  have h := pderiv_x0_pow_smul 2 i 1 v x
  have hfn : (fun y : Vec 3 => ((1 : ℝ) * (y 0) ^ (2 + 1)) • v) = fun y => (y 0) ^ 3 • v := by
    funext y; simp
  rw [hfn] at h
  rw [h]
  by_cases hi : i = 0 <;> simp [hi]

lemma su2_ker_two_axes {e₁ e₂ w : Vec 3} (hne : su2.bracket e₁ e₂ ≠ 0)
    (h1 : su2.bracket e₁ w = 0) (h2 : su2.bracket e₂ w = 0) : w = 0 := by
  have h10 := congrFun h1 0
  have h11 := congrFun h1 1
  have h12 := congrFun h1 2
  have h20 := congrFun h2 0
  have h21 := congrFun h2 1
  have h22 := congrFun h2 2
  simp only [su2, su2Bracket, Pi.zero_apply] at h10 h11 h12 h20 h21 h22
  have hprod : ∀ a b : Fin 3, w a * su2.bracket e₁ e₂ b = 0 := fun a b => by
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, su2, su2Bracket]
    · linear_combination -e₂ 2 * h12 - e₂ 1 * h11 - e₁ 0 * h20
    · linear_combination e₂ 0 * h11 - e₁ 0 * h21
    · linear_combination e₂ 0 * h12 - e₁ 0 * h22
    · linear_combination e₂ 1 * h10 - e₁ 1 * h20
    · linear_combination -e₂ 0 * h10 - e₂ 2 * h12 - e₁ 1 * h21
    · linear_combination e₂ 1 * h12 - e₁ 1 * h22
    · linear_combination e₂ 2 * h10 - e₁ 2 * h20
    · linear_combination e₂ 2 * h11 - e₁ 2 * h21
    · linear_combination -e₂ 1 * h11 - e₂ 0 * h10 - e₁ 2 * h22
  have hex : ∃ b : Fin 3, su2.bracket e₁ e₂ b ≠ 0 := by
    by_contra hall
    exact hne (funext fun b => not_not.mp fun hb => hall ⟨b, hb⟩)
  obtain ⟨b, hb⟩ := hex
  funext a
  exact (mul_eq_zero.mp (hprod a b)).resolve_right hb

lemma ymCubicConn_smooth (e₁ e₂ : Vec 3) : ContDiff ℝ ∞ (ymCubicConn e₁ e₂) := by
  have hx0 : ContDiff ℝ ∞ (fun y : Vec 3 => y 0) :=
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3)
  refine contDiff_pi.mpr fun i => ?_
  match i with
  | ⟨0, _⟩ => exact contDiff_const
  | ⟨1, _⟩ => exact hx0.smul contDiff_const
  | ⟨2, _⟩ => exact (hx0.pow 3).smul contDiff_const

lemma ymCubicConn_curv (e₁ e₂ : Vec 3) (x : Vec 3) (m k : Fin 3) :
    ymCurvature su2 (ymCubicConn e₁ e₂) x m k =
      if m = 0 ∧ k = 1 then e₁
      else if m = 1 ∧ k = 0 then -e₁
      else if m = 0 ∧ k = 2 then (3 * (x 0) ^ 2) • e₂
      else if m = 2 ∧ k = 0 then -((3 * (x 0) ^ 2) • e₂)
      else if m = 1 ∧ k = 2 then (x 0) ^ 4 • su2.bracket e₁ e₂
      else if m = 2 ∧ k = 1 then -((x 0) ^ 4 • su2.bracket e₁ e₂)
      else 0 := by
  unfold ymCurvature ymCubicConn
  fin_cases m <;> fin_cases k <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      pderiv_const, pderiv_x0_smul, pderiv_x0_cube_smul,
      su2.bracket_zero_left, su2.bracket_zero_right, su2.bracket_self,
      su2.bracket_smul_left, su2.bracket_smul_right,
      ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and,
      sub_zero, zero_sub, add_zero, zero_add, sub_self]
  · rw [smul_smul, show x 0 * (x 0) ^ 3 = (x 0) ^ 4 by ring]
  · rw [su2.bracket_antisymm e₂ e₁, smul_neg, smul_neg, smul_smul,
      show (x 0) ^ 3 * x 0 = (x 0) ^ 4 by ring]

lemma ymCubicConn_curv_01 (e₁ e₂ : Vec 3) (x : Vec 3) :
    ymCurvature su2 (ymCubicConn e₁ e₂) x 0 1 = e₁ := by
  simp [ymCubicConn_curv]

lemma ymCubicConn_curv_02 (e₁ e₂ : Vec 3) (x : Vec 3) :
    ymCurvature su2 (ymCubicConn e₁ e₂) x 0 2 = (3 * (x 0) ^ 2) • e₂ := by
  simp [ymCubicConn_curv]

lemma ymCubicConn_curvDeriv_002 (e₁ e₂ : Vec 3) (x : Vec 3) :
    ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) x 0 0 2 = (6 * x 0) • e₂ := by
  unfold ymCurvatureDeriv
  have hfn : (fun y : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) y 0 2) =
      fun y => (3 * (y 0) ^ (1 + 1)) • e₂ := funext fun y => ymCubicConn_curv_02 e₁ e₂ y
  have hA0 : ymCubicConn e₁ e₂ x 0 = 0 := rfl
  rw [hfn, hA0, su2.bracket_zero_left, add_zero, pderiv_x0_pow_smul 1 0 3 e₂ x]
  simp only [↓reduceIte, pow_one]
  congr 1; norm_num

lemma ymCubicConn_curvDeriv2_0002 (e₁ e₂ : Vec 3) (x : Vec 3) :
    ymCurvatureDeriv2 su2 (ymCubicConn e₁ e₂) x 0 0 0 2 = (6 : ℝ) • e₂ := by
  unfold ymCurvatureDeriv2
  have hfn : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y 0 0 2) =
      fun y => (6 * (y 0) ^ (0 + 1)) • e₂ := funext fun y => by
    rw [ymCubicConn_curvDeriv_002]; simp
  have hA0 : ymCubicConn e₁ e₂ x 0 = 0 := rfl
  rw [hfn, hA0, su2.bracket_zero_left, add_zero, pderiv_x0_pow_smul 0 0 6 e₂ x]
  simp

lemma ymCubicConn_curvDeriv_zero (e₁ e₂ : Vec 3) (r m k : Fin 3) :
    ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) 0 r m k = 0 := by
  unfold ymCurvatureDeriv
  have hA0 : ymCubicConn e₁ e₂ 0 r = 0 := by
    match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => simp [ymCubicConn] | ⟨2, _⟩ => simp [ymCubicConn]
  rw [hA0, su2.bracket_zero_left, add_zero]
  fin_cases m <;> fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun y : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) y 0 0) = fun _ => 0 :=
      funext fun y => by simp [ymCubicConn_curv]
    rw [hfn, pderiv_const]
  · have hfn : (fun y : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) y 0 1) = fun _ => e₁ :=
      funext fun y => by simp [ymCubicConn_curv]
    rw [hfn, pderiv_const]
  · have hfn : (fun y : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) y 0 2) =
        fun y => (3 * (y 0) ^ (1 + 1)) • e₂ := funext fun y => by simp [ymCubicConn_curv]
    rw [hfn, pderiv_x0_pow_smul 1 r 3 e₂ 0]; simp
  · have hfn : (fun y : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) y 1 0) = fun _ => -e₁ :=
      funext fun y => by simp [ymCubicConn_curv]
    rw [hfn, pderiv_const]
  · have hfn : (fun y : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) y 1 1) = fun _ => 0 :=
      funext fun y => by simp [ymCubicConn_curv]
    rw [hfn, pderiv_const]
  · have hfn : (fun y : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) y 1 2) =
        fun y => ((1 : ℝ) * (y 0) ^ (3 + 1)) • su2.bracket e₁ e₂ :=
      funext fun y => by simp [ymCubicConn_curv]
    rw [hfn, pderiv_x0_pow_smul 3 r 1 (su2.bracket e₁ e₂) 0]; simp
  · have hfn : (fun y : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) y 2 0) =
        fun y => -((3 * (y 0) ^ (1 + 1)) • e₂) := funext fun y => by simp [ymCubicConn_curv]
    rw [hfn, pderiv_neg r, pderiv_x0_pow_smul 1 r 3 e₂ 0]; simp
  · have hfn : (fun y : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) y 2 1) =
        fun y => -(((1 : ℝ) * (y 0) ^ (3 + 1)) • su2.bracket e₁ e₂) :=
      funext fun y => by simp [ymCubicConn_curv]
    rw [hfn, pderiv_neg r, pderiv_x0_pow_smul 3 r 1 (su2.bracket e₁ e₂) 0]; simp
  · have hfn : (fun y : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) y 2 2) = fun _ => 0 :=
      funext fun y => by simp [ymCubicConn_curv]
    rw [hfn, pderiv_const]

lemma ymCubicConn_curvDeriv2_zero (e₁ e₂ : Vec 3) (s r m k : Fin 3) :
    ymCurvatureDeriv2 su2 (ymCubicConn e₁ e₂) 0 s r m k =
      if s = 0 ∧ r = 0 ∧ m = 0 ∧ k = 2 then (6 : ℝ) • e₂
      else if s = 0 ∧ r = 0 ∧ m = 2 ∧ k = 0 then -((6 : ℝ) • e₂)
      else 0 := by
  have hA0 : ymCubicConn e₁ e₂ 0 s = 0 := by
    match s with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => simp [ymCubicConn] | ⟨2, _⟩ => simp [ymCubicConn]
  unfold ymCurvatureDeriv2
  rw [hA0, su2.bracket_zero_left, add_zero]
  have hpow_hi : ∀ (p : ℕ) (c : ℝ) (v : Vec 3),
      pderiv s (fun y : Vec 3 => (c * (y 0) ^ (p + 2)) • v) 0 = 0 := fun p c v => by
    have h := pderiv_x0_pow_smul (p + 1) s c v 0
    simp only [Pi.zero_apply, zero_pow (Nat.succ_ne_zero p), mul_zero, ite_self, zero_smul] at h
    exact h
  have hpow_hi1 : ∀ (p : ℕ) (v : Vec 3),
      pderiv s (fun y : Vec 3 => (y 0) ^ (p + 2) • v) 0 = 0 := fun p v => by
    have h := hpow_hi p 1 v
    simpa only [one_mul] using h
  have hneg_pow_hi : ∀ (p : ℕ) (c : ℝ) (v : Vec 3),
      pderiv s (fun y : Vec 3 => -((c * (y 0) ^ (p + 2)) • v)) 0 = 0 := fun p c v => by
    rw [pderiv_neg s, hpow_hi p c v, neg_zero]
  have hneg_pow_hi1 : ∀ (p : ℕ) (v : Vec 3),
      pderiv s (fun y : Vec 3 => -((y 0) ^ (p + 2) • v)) 0 = 0 := fun p v => by
    rw [pderiv_neg s, hpow_hi1 p v, neg_zero]
  have hcurvD_eq : ∀ (r' m' k' : Fin 3) (y : Vec 3),
      ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y r' m' k' =
      pderiv r' (fun z => ymCurvature su2 (ymCubicConn e₁ e₂) z m' k') y +
      su2.bracket (ymCubicConn e₁ e₂ y r') (ymCurvature su2 (ymCubicConn e₁ e₂) y m' k') :=
    fun _ _ _ _ => rfl
  fin_cases m <;> fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
  ·
    have hfn : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y r 0 0) = fun _ => 0 :=
      funext fun y => by
        have hF : (fun z : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) z 0 0) = fun _ => 0 :=
          funext fun z => by simp [ymCubicConn_curv]
        rw [hcurvD_eq, hF, pderiv_const, zero_add, show ymCurvature su2 (ymCubicConn e₁ e₂) y 0 0 = 0 from
          congrFun hF y, su2.bracket_zero_right]
    rw [hfn, pderiv_const]; simp
  ·
    have hfn : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y r 0 1) =
        fun y => match r with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => 0
          | ⟨2, _⟩ => (y 0) ^ 3 • su2.bracket e₂ e₁ :=
      funext fun y => by
        have hF : (fun z : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) z 0 1) = fun _ => e₁ :=
          funext fun z => by simp [ymCubicConn_curv]
        rw [hcurvD_eq, hF, pderiv_const, zero_add,
          show ymCurvature su2 (ymCubicConn e₁ e₂) y 0 1 = e₁ from congrFun hF y]
        match r with
        | ⟨0, _⟩ => exact su2.bracket_zero_left _
        | ⟨1, _⟩ =>
          change su2.bracket (y 0 • e₁) e₁ = 0
          rw [su2.bracket_smul_left, su2.bracket_self, smul_zero]
        | ⟨2, _⟩ =>
          change su2.bracket ((y 0) ^ 3 • e₂) e₁ = (y 0) ^ 3 • su2.bracket e₂ e₁
          exact su2.bracket_smul_left _ _ _
    rw [hfn]
    fin_cases r
    · simp [pderiv_const]
    · simp [pderiv_const]
    · simp [hpow_hi1 1 (su2.bracket e₂ e₁)]
  ·
    have hfn : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y r 0 2) =
        fun y => match r with
          | ⟨0, _⟩ => (6 * (y 0) ^ 1) • e₂
          | ⟨1, _⟩ => (3 * (y 0) ^ 3) • su2.bracket e₁ e₂
          | ⟨2, _⟩ => 0 :=
      funext fun y => by
        have hF : (fun z : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) z 0 2) =
            fun z => (3 * (z 0) ^ (1 + 1)) • e₂ := funext fun z => by simp [ymCubicConn_curv]
        rw [hcurvD_eq, hF, pderiv_x0_pow_smul 1 r 3 e₂ y,
          show ymCurvature su2 (ymCubicConn e₁ e₂) y 0 2 = (3 * (y 0) ^ 2) • e₂ from congrFun hF y]
        match r with
        | ⟨0, _⟩ =>
          change ((3 : ℝ) * ((1 + 1 : ℕ) : ℝ) * (y 0) ^ 1) • e₂ + su2.bracket 0 _ = _
          rw [su2.bracket_zero_left, add_zero]; congr 1; push_cast; ring
        | ⟨1, _⟩ =>
          change 0 • e₂ + su2.bracket (y 0 • e₁) ((3 * (y 0) ^ 2) • e₂) = _
          rw [zero_smul, zero_add, su2.bracket_smul_left, su2.bracket_smul_right, smul_smul]
          congr 1; ring
        | ⟨2, _⟩ =>
          change 0 • e₂ + su2.bracket ((y 0) ^ 3 • e₂) ((3 * (y 0) ^ 2) • e₂) = 0
          rw [zero_smul, zero_add, su2.bracket_smul_left, su2.bracket_smul_right, su2.bracket_self,
            smul_zero, smul_zero]
    rw [hfn]
    fin_cases r
    · have h := pderiv_x0_pow_smul 0 s 6 e₂ 0
      by_cases hs : s = 0 <;> simp [hs] at h ⊢ <;> exact h
    · simp [hpow_hi 1 3 (su2.bracket e₁ e₂)]
    · simp [pderiv_const]
  ·
    have hfn : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y r 1 0) =
        fun y => match r with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => 0
          | ⟨2, _⟩ => -((y 0) ^ 3 • su2.bracket e₂ e₁) :=
      funext fun y => by
        have hF : (fun z : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) z 1 0) = fun _ => -e₁ :=
          funext fun z => by simp [ymCubicConn_curv]
        rw [hcurvD_eq, hF, pderiv_const, zero_add,
          show ymCurvature su2 (ymCubicConn e₁ e₂) y 1 0 = -e₁ from congrFun hF y]
        match r with
        | ⟨0, _⟩ => exact su2.bracket_zero_left _
        | ⟨1, _⟩ =>
          change su2.bracket (y 0 • e₁) (-e₁) = 0
          rw [su2.bracket_neg_right, su2.bracket_smul_left, su2.bracket_self, smul_zero, neg_zero]
        | ⟨2, _⟩ =>
          change su2.bracket ((y 0) ^ 3 • e₂) (-e₁) = -((y 0) ^ 3 • su2.bracket e₂ e₁)
          rw [su2.bracket_neg_right, su2.bracket_smul_left]
    rw [hfn]
    fin_cases r
    · simp [pderiv_const]
    · simp [pderiv_const]
    · simp [hneg_pow_hi1 1 (su2.bracket e₂ e₁)]
  ·
    have hfn : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y r 1 1) = fun _ => 0 :=
      funext fun y => by
        have hF : (fun z : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) z 1 1) = fun _ => 0 :=
          funext fun z => by simp [ymCubicConn_curv]
        rw [hcurvD_eq, hF, pderiv_const, zero_add,
          show ymCurvature su2 (ymCubicConn e₁ e₂) y 1 1 = 0 from congrFun hF y,
          su2.bracket_zero_right]
    rw [hfn, pderiv_const]; simp
  ·
    have hfn : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y r 1 2) =
        fun y => match r with
          | ⟨0, _⟩ => (4 * (y 0) ^ 3) • su2.bracket e₁ e₂
          | ⟨1, _⟩ => (y 0) ^ 5 • su2.bracket e₁ (su2.bracket e₁ e₂)
          | ⟨2, _⟩ => (y 0) ^ 7 • su2.bracket e₂ (su2.bracket e₁ e₂) :=
      funext fun y => by
        have hF : (fun z : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) z 1 2) =
            fun z => ((1 : ℝ) * (z 0) ^ (3 + 1)) • su2.bracket e₁ e₂ :=
          funext fun z => by simp [ymCubicConn_curv]
        rw [hcurvD_eq, hF, pderiv_x0_pow_smul 3 r 1 (su2.bracket e₁ e₂) y,
          show ymCurvature su2 (ymCubicConn e₁ e₂) y 1 2 = (y 0) ^ 4 • su2.bracket e₁ e₂ from by
            simpa using congrFun hF y]
        match r with
        | ⟨0, _⟩ =>
          change ((1 : ℝ) * ((3 + 1 : ℕ) : ℝ) * (y 0) ^ 3) • su2.bracket e₁ e₂ + su2.bracket 0 _ = _
          rw [su2.bracket_zero_left, add_zero]; congr 1; push_cast; ring
        | ⟨1, _⟩ =>
          change 0 • _ + su2.bracket (y 0 • e₁) ((y 0) ^ 4 • su2.bracket e₁ e₂) = _
          rw [zero_smul, zero_add, su2.bracket_smul_left, su2.bracket_smul_right, smul_smul]
          congr 1; ring
        | ⟨2, _⟩ =>
          change 0 • _ + su2.bracket ((y 0) ^ 3 • e₂) ((y 0) ^ 4 • su2.bracket e₁ e₂) = _
          rw [zero_smul, zero_add, su2.bracket_smul_left, su2.bracket_smul_right, smul_smul]
          congr 1; ring
    rw [hfn]
    fin_cases r
    · simp [hpow_hi 1 4 (su2.bracket e₁ e₂)]
    · simp [hpow_hi1 3 (su2.bracket e₁ (su2.bracket e₁ e₂))]
    · simp [hpow_hi1 5 (su2.bracket e₂ (su2.bracket e₁ e₂))]
  ·
    have hfn : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y r 2 0) =
        fun y => match r with
          | ⟨0, _⟩ => -((6 * (y 0) ^ 1) • e₂)
          | ⟨1, _⟩ => -((3 * (y 0) ^ 3) • su2.bracket e₁ e₂)
          | ⟨2, _⟩ => 0 :=
      funext fun y => by
        have hF : (fun z : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) z 2 0) =
            fun z => -((3 * (z 0) ^ (1 + 1)) • e₂) := funext fun z => by simp [ymCubicConn_curv]
        rw [hcurvD_eq, hF, pderiv_neg r, pderiv_x0_pow_smul 1 r 3 e₂ y,
          show ymCurvature su2 (ymCubicConn e₁ e₂) y 2 0 = -((3 * (y 0) ^ 2) • e₂) from congrFun hF y]
        match r with
        | ⟨0, _⟩ =>
          change -(((3 : ℝ) * ((1 + 1 : ℕ) : ℝ) * (y 0) ^ 1) • e₂) + su2.bracket 0 _ = _
          rw [su2.bracket_zero_left, add_zero]; congr 2; push_cast; ring
        | ⟨1, _⟩ =>
          change -(0 • e₂) + su2.bracket (y 0 • e₁) (-((3 * (y 0) ^ 2) • e₂)) = _
          rw [zero_smul, neg_zero, zero_add, su2.bracket_neg_right,
            su2.bracket_smul_left, su2.bracket_smul_right, smul_smul]
          congr 2; ring
        | ⟨2, _⟩ =>
          change -(0 • e₂) + su2.bracket ((y 0) ^ 3 • e₂) (-((3 * (y 0) ^ 2) • e₂)) = 0
          rw [zero_smul, neg_zero, zero_add, su2.bracket_neg_right,
            su2.bracket_smul_left, su2.bracket_smul_right, su2.bracket_self,
            smul_zero, smul_zero, neg_zero]
    rw [hfn]
    fin_cases r
    · rw [pderiv_neg s]
      have h := pderiv_x0_pow_smul 0 s 6 e₂ 0
      by_cases hs : s = 0
      · simp [hs] at h ⊢; rw [h]
      · simp [hs] at h ⊢; rw [h]
    · simp [hneg_pow_hi 1 3 (su2.bracket e₁ e₂)]
    · simp [pderiv_const]
  ·
    have hfn : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y r 2 1) =
        fun y => match r with
          | ⟨0, _⟩ => -((4 * (y 0) ^ 3) • su2.bracket e₁ e₂)
          | ⟨1, _⟩ => -((y 0) ^ 5 • su2.bracket e₁ (su2.bracket e₁ e₂))
          | ⟨2, _⟩ => -((y 0) ^ 7 • su2.bracket e₂ (su2.bracket e₁ e₂)) :=
      funext fun y => by
        have hF : (fun z : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) z 2 1) =
            fun z => -(((1 : ℝ) * (z 0) ^ (3 + 1)) • su2.bracket e₁ e₂) :=
          funext fun z => by simp [ymCubicConn_curv]
        rw [hcurvD_eq, hF, pderiv_neg r, pderiv_x0_pow_smul 3 r 1 (su2.bracket e₁ e₂) y,
          show ymCurvature su2 (ymCubicConn e₁ e₂) y 2 1 = -((y 0) ^ 4 • su2.bracket e₁ e₂) from by
            simpa using congrFun hF y]
        match r with
        | ⟨0, _⟩ =>
          change -(((1 : ℝ) * ((3 + 1 : ℕ) : ℝ) * (y 0) ^ 3) • su2.bracket e₁ e₂) + su2.bracket 0 _ = _
          rw [su2.bracket_zero_left, add_zero]; congr 2; push_cast; ring
        | ⟨1, _⟩ =>
          change -(0 • _) + su2.bracket (y 0 • e₁) (-((y 0) ^ 4 • su2.bracket e₁ e₂)) = _
          rw [zero_smul, neg_zero, zero_add, su2.bracket_neg_right,
            su2.bracket_smul_left, su2.bracket_smul_right, smul_smul]
          congr 2; ring
        | ⟨2, _⟩ =>
          change -(0 • _) + su2.bracket ((y 0) ^ 3 • e₂) (-((y 0) ^ 4 • su2.bracket e₁ e₂)) = _
          rw [zero_smul, neg_zero, zero_add, su2.bracket_neg_right,
            su2.bracket_smul_left, su2.bracket_smul_right, smul_smul]
          congr 2; ring
    rw [hfn]
    fin_cases r
    · simp [hneg_pow_hi 1 4 (su2.bracket e₁ e₂)]
    · simp [hneg_pow_hi1 3 (su2.bracket e₁ (su2.bracket e₁ e₂))]
    · simp [hneg_pow_hi1 5 (su2.bracket e₂ (su2.bracket e₁ e₂))]
  ·
    have hfn : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) y r 2 2) = fun _ => 0 :=
      funext fun y => by
        have hF : (fun z : Vec 3 => ymCurvature su2 (ymCubicConn e₁ e₂) z 2 2) = fun _ => 0 :=
          funext fun z => by simp [ymCubicConn_curv]
        rw [hcurvD_eq, hF, pderiv_const, zero_add,
          show ymCurvature su2 (ymCubicConn e₁ e₂) y 2 2 = 0 from congrFun hF y,
          su2.bracket_zero_right]
    rw [hfn, pderiv_const]; simp

private lemma adMat_zero (L : MetricLieAlg 3) : L.adMat 0 = 0 := by
  ext a b; simp [MetricLieAlg.adMat, L.bracket_zero_left]

private lemma adMat_neg (L : MetricLieAlg 3) (v : Vec 3) : L.adMat (-v) = -L.adMat v := by
  ext a b; simp [MetricLieAlg.adMat, L.bracket_neg_left]

private lemma adMat_smul (L : MetricLieAlg 3) (c : ℝ) (v : Vec 3) :
    L.adMat (c • v) = c • L.adMat v := by
  ext a b; simp [MetricLieAlg.adMat, L.bracket_smul_left]

theorem ymCubicConn_gram_zero (e₁ e₂ : Vec 3) :
    ymGram su2 (ymCubicConn e₁ e₂) 0 = (2 : ℝ) • ((su2.adMat e₁)ᵀ * su2.adMat e₁) := by
  unfold ymGram
  have hDF0 : ∑ r : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
      (su2.adMat (ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) 0 r m k))ᵀ *
        su2.adMat (ymCurvatureDeriv su2 (ymCubicConn e₁ e₂) 0 r m k) = 0 := by
    simp only [ymCubicConn_curvDeriv_zero, adMat_zero, Matrix.transpose_zero, Matrix.zero_mul,
      Finset.sum_const_zero]
  rw [hDF0, add_zero]
  simp only [Fin.sum_univ_three, ymCubicConn_curv, Fin.reduceEq, and_self, and_false, false_and,
    ↓reduceIte, Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    mul_zero, zero_smul, neg_zero, adMat_zero, adMat_neg, Matrix.transpose_zero,
    Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    add_zero, zero_add]
  ext a b; simp; ring

theorem ymCubicConn_gram_zero_ker (e₁ e₂ w : Vec 3) :
    ymGram su2 (ymCubicConn e₁ e₂) 0 *ᵥ w = 0 ↔ su2.bracket e₁ w = 0 := by
  rw [ymCubicConn_gram_zero]
  constructor
  · intro h
    have hq : ∑ a : Fin 3, ∑ b : Fin 3, w a * w b *
        ((2 : ℝ) • ((su2.adMat e₁)ᵀ * su2.adMat e₁)) a b = 0 := by
      have hdot : ∑ a : Fin 3, w a * (((2 : ℝ) • ((su2.adMat e₁)ᵀ * su2.adMat e₁)) *ᵥ w) a = 0 := by
        simp [h]
      have hrew : ∑ a : Fin 3, w a * (((2 : ℝ) • ((su2.adMat e₁)ᵀ * su2.adMat e₁)) *ᵥ w) a =
          ∑ a : Fin 3, ∑ b : Fin 3, w a * w b * ((2 : ℝ) • ((su2.adMat e₁)ᵀ * su2.adMat e₁)) a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      linarith
    have hq2 : (2 : ℝ) * euclInner (su2.bracket e₁ w) (su2.bracket e₁ w) = 0 := by
      rw [← su2.adMat_mulVec, ← quad_transpose_mul_self]
      have hsc : (2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, w a * w b * ((su2.adMat e₁)ᵀ * su2.adMat e₁) a b =
          ∑ a : Fin 3, ∑ b : Fin 3, w a * w b * ((2 : ℝ) • ((su2.adMat e₁)ᵀ * su2.adMat e₁)) a b := by
        simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have h0 : euclInner (su2.bracket e₁ w) (su2.bracket e₁ w) = 0 := by linarith
    exact euclInner_self_eq_zero.mp h0
  · intro h
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, su2.adMat_mulVec, h, Matrix.mulVec_zero, smul_zero]

theorem ymCubicConn_gram_zero_det (e₁ e₂ : Vec 3) :
    (ymGram su2 (ymCubicConn e₁ e₂) 0).det = 0 := by
  rw [ymCubicConn_gram_zero, Matrix.det_fin_three]
  simp [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    MetricLieAlg.adMat, su2, su2Bracket, eVec, Fin.sum_univ_three]
  ring

theorem ymCubicConn_gram2_zero (e₁ e₂ : Vec 3) :
    ymGram2 su2 (ymCubicConn e₁ e₂) 0 =
      (2 : ℝ) • ((su2.adMat e₁)ᵀ * su2.adMat e₁) + (72 : ℝ) • ((su2.adMat e₂)ᵀ * su2.adMat e₂) := by
  unfold ymGram2
  rw [ymCubicConn_gram_zero]
  congr 1
  have hterm : ∀ s r m k : Fin 3,
      (su2.adMat (ymCurvatureDeriv2 su2 (ymCubicConn e₁ e₂) 0 s r m k))ᵀ *
        su2.adMat (ymCurvatureDeriv2 su2 (ymCubicConn e₁ e₂) 0 s r m k) =
      if (s = 0 ∧ r = 0 ∧ m = 0 ∧ k = 2) ∨ (s = 0 ∧ r = 0 ∧ m = 2 ∧ k = 0) then
        (36 : ℝ) • ((su2.adMat e₂)ᵀ * su2.adMat e₂)
      else 0 := fun s r m k => by
    rw [ymCubicConn_curvDeriv2_zero]
    by_cases h1 : s = 0 ∧ r = 0 ∧ m = 0 ∧ k = 2
    · rw [ite_eq_left h1, ite_eq_left (Or.inl h1), adMat_smul, Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; norm_num
    · by_cases h2 : s = 0 ∧ r = 0 ∧ m = 2 ∧ k = 0
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2), adMat_neg, adMat_smul,
          Matrix.transpose_neg, Matrix.transpose_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1; norm_num
      · have hnot : ¬((s = 0 ∧ r = 0 ∧ m = 0 ∧ k = 2) ∨ (s = 0 ∧ r = 0 ∧ m = 2 ∧ k = 0)) :=
          fun h => h.elim h1 h2
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnot, adMat_zero,
          Matrix.transpose_zero, Matrix.zero_mul]
  simp_rw [hterm]
  simp only [Fin.sum_univ_three]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    Fin.reduceEq, and_false, false_and, true_and, or_self, or_false, or_true,
    ↓reduceIte, add_zero, zero_add]
  ring

theorem ymCubicConn_gram2_zero_det (e₁ e₂ : Vec 3) :
    (ymGram2 su2 (ymCubicConn e₁ e₂) 0).det =
      288 * euclInner (su2.bracket e₁ e₂) (su2.bracket e₁ e₂) *
        (euclInner e₁ e₁ + 36 * euclInner e₂ e₂) := by
  rw [ymCubicConn_gram2_zero, Matrix.det_fin_three]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    MetricLieAlg.adMat, su2, su2Bracket, euclInner, eVec, Fin.sum_univ_three]
  ring

theorem ymCubicConn_prolongedIrreducible (e₁ e₂ : Vec 3) (hne : su2.bracket e₁ e₂ ≠ 0) (x : Vec 3) :
    YMProlongedIrreducible su2 (ymCubicConn e₁ e₂) x := by
  refine ymGram2_det_pos_of_ker su2 fun w hk1 _ hk3 => ?_
  have h1 : su2.bracket e₁ w = 0 := by
    have := hk1 0 1; rwa [ymCubicConn_curv_01] at this
  have h2 : su2.bracket e₂ w = 0 := by
    have h6 := hk3 0 0 0 2
    rw [ymCubicConn_curvDeriv2_0002, su2.bracket_smul_left] at h6
    have hne6 : (6 : ℝ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp h6).resolve_left hne6
  exact su2_ker_two_axes hne h1 h2

theorem ymCubicWitness_gram2_zero_det :
    (ymGram2 su2 ymCubicWitness 0).det = 10656 := by
  rw [ymCubicConn_gram2_zero_det]
  simp [euclInner, su2, su2Bracket, eVec, Fin.sum_univ_three]
  norm_num

theorem ymCubicConn_e1_e2_gram2_zero_det :
    (ymGram2 su2 (ymCubicConn (eVec 1) (eVec 2)) 0).det = 10656 := by
  rw [ymCubicConn_gram2_zero_det]
  simp [euclInner, su2, su2Bracket, eVec, Fin.sum_univ_three]
  norm_num

theorem ymCubicWitness_prolongedIrreducible (x : Vec 3) :
    YMProlongedIrreducible su2 ymCubicWitness x := by
  have hne : su2.bracket (eVec (0 : Fin 3)) (eVec (1 : Fin 3)) ≠ 0 := by
    intro h; have := congrFun h 2; simp [su2, su2Bracket, eVec] at this
  exact ymCubicConn_prolongedIrreducible (eVec 0) (eVec 1) hne x

theorem ymCubicWitness_rightInv_solves {ρ : YMGauge 3 3} (hρ : ContDiff ℝ ∞ ρ) :
    let e := ymRightInv2 su2 ymCubicWitness ρ
    ContDiff ℝ ∞ e ∧
    (∀ {K : Set (Vec 3)}, IsClosed K → Off K ρ → Off K e) ∧
    (∀ {ρ' : YMGauge 3 3} {x : Vec 3}, ContDiffAt ℝ ∞ ρ' x →
      jet 3 ρ x = jet 3 ρ' x → ymRightInv2 su2 ymCubicWitness ρ x = ymRightInv2 su2 ymCubicWitness ρ' x) ∧
    (∀ x : Vec 3, ymGauss su2 ymCubicWitness e x = ρ x) := by
  have hA : ∀ x ∈ (Set.univ : Set (Vec 3)), ContDiffAt ℝ ∞ ymCubicWitness x := fun _ _ =>
    (ymCubicConn_smooth (eVec 0) (eVec 1)).contDiffAt
  have hirr : ∀ x ∈ (Set.univ : Set (Vec 3)), YMProlongedIrreducible su2 ymCubicWitness x :=
    fun x _ => ymCubicWitness_prolongedIrreducible x
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ymRightInv2_contDiffAt su2 hA hirr trivial hρ.contDiffAt,
    fun hK hoff => ymRightInv2_off su2 ymCubicWitness hK hoff,
    fun hρ' hjet => ymRightInv2_congr_jet3 su2 ymCubicWitness hρ.contDiffAt hρ' hjet,
    fun x => ymRightInv2_solves su2 isOpen_univ hA hirr (fun _ _ => hρ.contDiffAt) x trivial⟩

theorem targetCubicWitness_proved : TargetCubicWitness := by
  refine ⟨fun e₁ e₂ hne => ?_, ymCubicWitness_gram2_zero_det, ymCubicWitness_prolongedIrreducible⟩
  have hdet0 := ymCubicConn_gram_zero_det e₁ e₂
  exact ⟨ymCubicConn_smooth e₁ e₂,
    ymCubicConn_curv_01 e₁ e₂ 0,
    ymCubicConn_curvDeriv2_0002 e₁ e₂ 0,
    ymCubicConn_gram_zero_ker e₁ e₂,
    hdet0,
    fun h => by unfold YMInfinitesimallyIrreducible at h; linarith,
    ymCubicConn_gram2_zero_det e₁ e₂,
    ymCubicConn_prolongedIrreducible e₁ e₂ hne 0⟩

lemma ymReducibleConn_smooth (e₁ : Vec 3) : ContDiff ℝ ∞ (ymReducibleConn e₁) := by
  have hx0 : ContDiff ℝ ∞ (fun y : Vec 3 => y 0) :=
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3)
  refine contDiff_pi.mpr fun i => ?_
  match i with
  | ⟨0, _⟩ => exact contDiff_const
  | ⟨1, _⟩ => exact hx0.smul contDiff_const
  | ⟨2, _⟩ => exact contDiff_const

lemma ymReducibleConn_curv (e₁ : Vec 3) (x : Vec 3) (m k : Fin 3) :
    ymCurvature su2 (ymReducibleConn e₁) x m k =
      if m = 0 ∧ k = 1 then e₁
      else if m = 1 ∧ k = 0 then -e₁
      else 0 := by
  unfold ymCurvature ymReducibleConn
  fin_cases m <;> fin_cases k <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      pderiv_const, pderiv_x0_smul,
      su2.bracket_zero_left, su2.bracket_zero_right, su2.bracket_self,
      ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and,
      sub_zero, zero_sub, add_zero, sub_self]

lemma ymReducibleConn_curvDeriv (e₁ : Vec 3) (x : Vec 3) (r m k : Fin 3) :
    ymCurvatureDeriv su2 (ymReducibleConn e₁) x r m k = 0 := by
  unfold ymCurvatureDeriv
  have hF : (fun y : Vec 3 => ymCurvature su2 (ymReducibleConn e₁) y m k) =
      fun _ => if m = 0 ∧ k = 1 then e₁ else if m = 1 ∧ k = 0 then -e₁ else 0 :=
    funext fun y => ymReducibleConn_curv e₁ y m k
  rw [hF, pderiv_const, zero_add, ymReducibleConn_curv]
  fin_cases m <;> fin_cases k <;> fin_cases r <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte, ymReducibleConn,
      su2.bracket_zero_left, su2.bracket_zero_right,
      su2.bracket_neg_right, su2.bracket_smul_left, su2.bracket_self, smul_zero, neg_zero]

lemma ymReducibleConn_curvDeriv2 (e₁ : Vec 3) (x : Vec 3) (s r m k : Fin 3) :
    ymCurvatureDeriv2 su2 (ymReducibleConn e₁) x s r m k = 0 := by
  unfold ymCurvatureDeriv2
  have hDF : (fun y : Vec 3 => ymCurvatureDeriv su2 (ymReducibleConn e₁) y r m k) = fun _ => 0 :=
    funext fun y => ymReducibleConn_curvDeriv e₁ y r m k
  rw [hDF, pderiv_const, zero_add, ymReducibleConn_curvDeriv, su2.bracket_zero_right]

theorem ymReducibleConn_gram2_det_zero {e₁ : Vec 3} (he₁ : e₁ ≠ 0) (x : Vec 3) :
    (ymGram2 su2 (ymReducibleConn e₁) x).det = 0 ∧
    ¬ YMProlongedIrreducible su2 (ymReducibleConn e₁) x := by
  have hobs := ymGram2_det_eq_zero_of_ker su2 (A := ymReducibleConn e₁) (x := x) he₁
    (fun m k => by
      rw [ymReducibleConn_curv]
      fin_cases m <;> fin_cases k <;>
        simp [su2.bracket_self, su2.bracket_neg_left, su2.bracket_zero_left])
    (fun r m k => by rw [ymReducibleConn_curvDeriv, su2.bracket_zero_left])
    (fun s r m k => by rw [ymReducibleConn_curvDeriv2, su2.bracket_zero_left])
  exact ⟨hobs.2.1, hobs.2.2⟩

theorem ymReducibleConn_obstruction {e₁ : Vec 3} (he₁ : e₁ ≠ 0)
    {U : Set (Vec 3)} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ YMIrreducibleOn su2 U (ymReducibleConn e₁) ∧
    ¬ (∀ ρ : YMGauge 3 3, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ U →
        ∃ e : YMField 3 3, ContDiff ℝ ∞ e ∧ HasCompactSupport e ∧ tsupport e ⊆ U ∧
          ∀ x ∈ U, ymGauss su2 (ymReducibleConn e₁) e x = ρ x) := by
  have hnotIrr : ¬ YMIrreducibleOn su2 U (ymReducibleConn e₁) := by
    intro hirr
    obtain ⟨x₀, hx₀⟩ := hne
    have h0 : e₁ = 0 :=
      hirr (fun _ => e₁) contDiff_const (fun x _ i => by
        unfold ymCovDeriv ymReducibleConn
        rw [pderiv_const, zero_add]
        fin_cases i
        · exact su2.bracket_zero_left _
        · rw [su2.bracket_smul_left, su2.bracket_self, smul_zero]
        · exact su2.bracket_zero_left _) x₀ hx₀
    exact he₁ h0
  exact ⟨hnotIrr, fun hsolve => hnotIrr (ym_compact_right_inverse_implies_irreducible su2 hU hsolve)⟩

theorem targetReducibleObstruction_proved : TargetReducibleObstruction := by
  have he0 : (eVec (0 : Fin 3)) ≠ 0 := by
    intro h; have := congrFun h 0; simp [eVec] at this
  refine ⟨ymReducibleConn_smooth (eVec 0),
    fun x => ⟨ymReducibleConn_curv (eVec 0) x 0 1, by rw [ymReducibleConn_curv]; exact he0⟩,
    fun x => ymReducibleConn_gram2_det_zero he0 x,
    fun U hU hne => ymReducibleConn_obstruction he0 hU hne⟩

section NonlinearProlonged

variable {n d : ℕ}

private lemma bracket_contDiff_gen' (L : MetricLieAlg d) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → Vec d} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => L.bracket (f z) (g z)) := by
  have h := (L.bracketCLM.contDiff.comp hf).clm_apply hg
  simpa only [Function.comp_apply, MetricLieAlg.bracketCLM_apply] using h

theorem ym_prolonged_nonlinear_localized_correction (L : MetricLieAlg d)
    {U K : Set (Vec n)} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    {A E a : YMField n d} {ρ : YMGauge n d}
    (hA : ContDiff ℝ ∞ A) (hE : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ a) (hρ : ContDiff ℝ ∞ ρ)
    (ha_off : Off K a) (hρ_off : Off K ρ)
    (hirr : ∀ x ∈ U, YMProlongedIrreducible L (A + a) x) :
    ∃ e : YMField n d,
      ContDiff ℝ ∞ e ∧
      Off K e ∧
      (∀ x : Vec n, ymGauss L (A + a) (E + e) x = ymGauss L A E x + ρ x) ∧
      (a = 0 → ρ = 0 → e = 0) := by
  let ρ_eff : YMGauge n d := fun x => ρ x + ∑ i : Fin n, L.bracket (a x i) (E x i)
  have hρ_eff_cd : ContDiff ℝ ∞ ρ_eff :=
    hρ.add (ContDiff.sum fun i _ => L.bracket_contDiff (contDiff_pi.mp ha i) (contDiff_pi.mp hE i))
  have hρ_eff_off : Off K ρ_eff := fun x hx => by
    simp only [ρ_eff, hρ_off x hx, ha_off x hx, Pi.zero_apply, L.bracket_zero_left,
      Finset.sum_const_zero, add_zero]
  let e : YMField n d := ymRightInv2 L (A + a) ρ_eff
  have hAa_cd : ContDiff ℝ ∞ (A + a) := hA.add ha
  have he_cd : ContDiff ℝ ∞ e :=
    ymRightInv2_contDiff_of_off L hK hKU (fun _ _ => hAa_cd.contDiffAt) hirr hρ_eff_cd hρ_eff_off
  have he_off : Off K e := ymRightInv2_off L (A + a) hK hρ_eff_off
  have he_solves_U : ∀ x ∈ U, ymGauss L (A + a) e x = ρ_eff x :=
    ymRightInv2_solves L hU (fun _ _ => hAa_cd.contDiffAt) hirr (fun _ _ => hρ_eff_cd.contDiffAt)
  refine ⟨e, he_cd, he_off, fun x => ?_, ?_⟩
  · rw [ymGauss_add_perturbation L hE.contDiffAt he_cd.contDiffAt]
    by_cases hx : x ∈ U
    · rw [he_solves_U x hx]
      simp only [ρ_eff]
      abel
    · have hxK : x ∉ K := fun hm => hx (hKU hm)
      have ha0 : a x = 0 := ha_off x hxK
      have hρ0 : ρ x = 0 := hρ_off x hxK
      have he_near : e =ᶠ[𝓝 x] fun _ => (0 : Fin n → Vec d) := by
        filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
        exact he_off y hy
      have hGe0 : ymGauss L (A + a) e x = 0 := by
        unfold ymGauss
        have hsum0 : ∑ i : Fin n, (pderiv i (fun y => e y i) x + L.bracket ((A + a) x i) (e x i)) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hni : (fun y => e y i) =ᶠ[𝓝 x] fun _ => (0 : Vec d) :=
              he_near.mono fun y hy => congrFun hy i
            have hni0 : e x i = 0 := hni.self_of_nhds
            rw [pderiv_congr i hni, pderiv_const, hni0, L.bracket_zero_right, add_zero]
        rw [hsum0, neg_zero]
      have hbr0 : ∑ i : Fin n, L.bracket (a x i) (E x i) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [ha0, L.bracket_zero_left]
      rw [hGe0, hbr0, hρ0, sub_zero, add_zero]
  · intro ha0 hρ0
    have hzero_eff : ρ_eff = 0 := by
      funext x
      simp [ρ_eff, ha0, hρ0, L.bracket_zero_left]
    funext x i a_idx
    have h0 : (ymLeftInv2 L (A + a)).adj.apply ρ_eff x = 0 := by
      rw [hzero_eff]
      exact (ymLeftInv2 L (A + a)).adj.apply_eq_zero_of_eventuallyEq_zero (Eventually.of_forall fun _ => rfl)
    exact congrFun h0 (i, a_idx)

theorem ym_prolonged_nonlinear_gauss_restoration (L : MetricLieAlg d)
    {U K : Set (Vec n)} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    {A E a : YMField n d}
    (hA : ContDiff ℝ ∞ A) (hE : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ a)
    (ha_off : Off K a) (hdef_off : Off K (ymGauss L A E))
    (hirr : ∀ x ∈ U, YMProlongedIrreducible L (A + a) x) :
    ∃ e : YMField n d,
      ContDiff ℝ ∞ e ∧
      Off K e ∧
      (∀ x : Vec n, ymGauss L (A + a) (E + e) x = 0) := by
  have hdef_cd : ContDiff ℝ ∞ (ymGauss L A E) := by
    unfold ymGauss
    exact (ContDiff.sum fun i _ =>
      (pderiv_contDiff i (contDiff_pi.mp hE i)).add
        (L.bracket_contDiff (contDiff_pi.mp hA i) (contDiff_pi.mp hE i))).neg
  obtain ⟨e, he_cd, he_off, he_eq, _⟩ :=
    ym_prolonged_nonlinear_localized_correction L hU hK hKU hA hE ha hdef_cd.neg ha_off
      (fun x hx => by simp [hdef_off x hx]) hirr
  refine ⟨e, he_cd, he_off, fun x => ?_⟩
  rw [he_eq x, add_neg_cancel]

def ymCurvDeriv2Jet3 (L : MetricLieAlg d) (s r m k : Fin n)
    (z : Tower n 3 (Fin n → Vec d)) : Vec d :=
  jetPDeriv s (ymCurvDerivJet2 L r m k) z +
    L.bracket (jetVal0 3 z s) (ymCurvDerivJet2 L r m k (truncateTower (Nat.le_succ 2) z))

lemma ymCurvDeriv2Jet3_contDiff (L : MetricLieAlg d) (s r m k : Fin n) :
    ContDiff ℝ ∞ (ymCurvDeriv2Jet3 (n := n) L s r m k) := by
  unfold ymCurvDeriv2Jet3
  have h1 : ContDiff ℝ ∞ (jetPDeriv (n := n) s (ymCurvDerivJet2 L r m k)) := by
    rw [← contDiffOn_univ]
    have h := contDiffOn_jetPDeriv (n := n) isOpen_univ (ymCurvDerivJet2_contDiff L r m k).contDiffOn s
    simpa only [preimage_univ] using h
  have h0s : ContDiff ℝ ∞ (fun z : Tower n 3 (Fin n → Vec d) => jetVal0 3 z s) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) s).comp (jetVal0 3)).contDiff
  have hDF : ContDiff ℝ ∞ (fun z : Tower n 3 (Fin n → Vec d) =>
      ymCurvDerivJet2 L r m k (truncateTower (Nat.le_succ 2) z)) :=
    (ymCurvDerivJet2_contDiff L r m k).comp
      (ContinuousLinearMap.contDiff (truncateTower (n := n) (F := Fin n → Vec d) (Nat.le_succ 2)))
  exact h1.add (bracket_contDiff_gen' L h0s hDF)

lemma ymCurvDeriv2Jet3_jet (L : MetricLieAlg d) (s r m k : Fin n) {A : YMField n d} {x : Vec n}
    (hA : Reg A x) :
    ymCurvDeriv2Jet3 L s r m k (jet 3 A x) = ymCurvatureDeriv2 L A x s r m k := by
  unfold ymCurvDeriv2Jet3 ymCurvatureDeriv2
  have hpd := jetPDeriv_eval (n := n) (r := 2) isOpen_univ (ymCurvDerivJet2_contDiff L r m k).contDiffOn
    hA.atPt (Set.mem_univ _) s
  have hcongr : (fun y => ymCurvDerivJet2 L r m k (jet 2 A y)) =ᶠ[𝓝 x]
      fun y => ymCurvatureDeriv L A y r m k :=
    (eventually_eventually_nhds.mpr hA).mono fun y hy => ymCurvDerivJet2_jet L r m k hy
  rw [hpd, pderiv_congr s hcongr, jetVal0_jet, truncate_jet, ymCurvDerivJet2_jet L r m k hA]

def ymGram2Jet (L : MetricLieAlg d) (z : Tower n 3 (Fin n → Vec d)) : SMat d :=
  fun a b =>
    ymGramJet L (truncateTower (Nat.le_succ 2) z) a b +
    (∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
      (L.adMat (ymCurvDeriv2Jet3 L s r m k z))ᵀ * L.adMat (ymCurvDeriv2Jet3 L s r m k z)) a b

lemma ymGram2Jet_contDiff (L : MetricLieAlg d) :
    ContDiff ℝ ∞ (ymGram2Jet (n := n) L) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
  unfold ymGram2Jet
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hG1 : ContDiff ℝ ∞ (fun z : Tower n 3 (Fin n → Vec d) =>
      ymGramJet L (truncateTower (Nat.le_succ 2) z) a b) :=
    contDiff_pi.mp (contDiff_pi.mp
      ((ymGramJet_contDiff L).comp
        (ContinuousLinearMap.contDiff (truncateTower (n := n) (F := Fin n → Vec d) (Nat.le_succ 2))))
      a) b
  refine hG1.add (ContDiff.sum fun s _ => ContDiff.sum fun r _ =>
    ContDiff.sum fun m _ => ContDiff.sum fun k _ => ContDiff.sum fun c _ => ?_)
  exact (contDiff_pi.mp (bracket_contDiff_gen' L (ymCurvDeriv2Jet3_contDiff L s r m k) contDiff_const) c).mul
    (contDiff_pi.mp (bracket_contDiff_gen' L (ymCurvDeriv2Jet3_contDiff L s r m k) contDiff_const) c)

lemma ymGram2Jet_eq (L : MetricLieAlg d) {A : YMField n d} {x : Vec n} (hA : Reg A x) :
    ymGram2Jet L (jet 3 A x) = fun a b => ymGram2 L A x a b := by
  ext a b
  unfold ymGram2Jet ymGram2
  rw [truncate_jet, ymGramJet_eq L hA]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [ymCurvDeriv2Jet3_jet L _ _ _ _ hA]

def ymProlongedIrrJetDomain (L : MetricLieAlg d) : Set (Tower n 3 (Fin n → Vec d)) :=
  { z | 0 < matDet (ymGram2Jet L z) }

lemma isOpen_ymProlongedIrrJetDomain (L : MetricLieAlg d) :
    IsOpen (ymProlongedIrrJetDomain (n := n) L) :=
  isOpen_Ioi.preimage (contDiff_matrix_det.comp (ymGram2Jet_contDiff L)).continuous

theorem ym_prolonged_nonlinear_perturbation_exists (L : MetricLieAlg d)
    {K Lset : Set (Vec n)} (hK : IsClosed K) (hL : IsCompact Lset) (hKL : K ⊆ interior Lset)
    {A : YMField n d} (hA : ContDiff ℝ ∞ A)
    (hirr : ∀ x ∈ Lset, YMProlongedIrreducible L A x) :
    ∃ ε > 0, ∀ (E a : YMField n d) (ρ : YMGauge n d),
      ContDiff ℝ ∞ E → ContDiff ℝ ∞ a → ContDiff ℝ ∞ ρ →
      Off K a → Small 3 a ε → Off K ρ →
      ∃ e : YMField n d,
        ContDiff ℝ ∞ e ∧
        Off K e ∧
        (∀ x : Vec n, ymGauss L (A + a) (E + e) x = ymGauss L A E x + ρ x) ∧
        (a = 0 → ρ = 0 → e = 0) := by
  let : ProperSpace (Tower n 3 (Fin n → Vec d)) := FiniteDimensional.proper ℝ _
  have himg : IsCompact ((jet 3 A) '' Lset) :=
    hL.image_of_continuousOn fun x _ => (jet_smooth hA.contDiffAt 3).continuousAt.continuousWithinAt
  have hsub : (jet 3 A) '' Lset ⊆ ymProlongedIrrJetDomain L := by
    rintro _ ⟨x, hx, rfl⟩
    change 0 < matDet (ymGram2Jet L (jet 3 A x))
    rw [ymGram2Jet_eq L (Reg.of_global hA)]
    exact (hirr x hx).det_pos
  obtain ⟨ε, hε, hthick⟩ := himg.exists_cthickening_subset_open (isOpen_ymProlongedIrrJetDomain L) hsub
  refine ⟨ε, hε, fun E a ρ hE ha hρ ha_off ha_small hρ_off => ?_⟩
  have hirr_Aa : ∀ x ∈ interior Lset, YMProlongedIrreducible L (A + a) x := fun x hx => by
    have hxL : x ∈ Lset := interior_subset hx
    have hmem : jet 3 (A + a) x ∈ cthickening ε ((jet 3 A) '' Lset) := by
      apply closedBall_subset_cthickening (mem_image_of_mem _ hxL) ε
      rw [mem_closedBall, dist_eq_norm_sub, jet_add hA.contDiffAt ha.contDiffAt, add_sub_cancel_left]
      exact control_iff.mp (ha_small x)
    have hdom := hthick hmem
    change 0 < matDet (ymGram2Jet L (jet 3 (A + a) x)) at hdom
    have hAa : ContDiff ℝ ∞ (A + a) := hA.add ha
    rw [ymGram2Jet_eq L (Reg.of_global hAa)] at hdom
    exact ⟨hdom⟩
  exact ym_prolonged_nonlinear_localized_correction L isOpen_interior hK hKL hA hE ha hρ
    ha_off hρ_off hirr_Aa

theorem ym_prolonged_nonlinear_localized_family (L : MetricLieAlg d)
    {Param : Type} [TopologicalSpace Param] [CompactSpace Param]
    {K Lset : Set (Vec n)} (hK : IsClosed K) (hL : IsCompact Lset) (hKL : K ⊆ interior Lset)
    {A : Param → YMField n d}
    (hA_glob : ∀ p, ContDiff ℝ ∞ (A p))
    (hA_fam : OnSet Lset A)
    (hirr : ∀ p, ∀ x ∈ Lset, YMProlongedIrreducible L (A p) x) :
    ∃ ε > 0, ∀ (E a : Param → YMField n d) (ρ : Param → YMGauge n d),
      (∀ p, ContDiff ℝ ∞ (E p)) → (∀ p, ContDiff ℝ ∞ (a p)) → (∀ p, ContDiff ℝ ∞ (ρ p)) →
      (∀ p, Off K (a p)) → (∀ p, Small 3 (a p) ε) → (∀ p, Off K (ρ p)) →
      ∃ e : Param → YMField n d,
        (∀ p, ContDiff ℝ ∞ (e p)) ∧
        (∀ p, Off K (e p)) ∧
        (∀ p x, ymGauss L (A p + a p) (E p + e p) x = ymGauss L (A p) (E p) x + ρ p x) ∧
        (∀ p, a p = 0 → ρ p = 0 → e p = 0) := by
  let : ProperSpace (Tower n 3 (Fin n → Vec d)) := FiniteDimensional.proper ℝ _
  have hPL : IsCompact ((univ : Set Param) ×ˢ Lset) := isCompact_univ.prod hL
  have himg : IsCompact ((fun z : Param × Vec n => jet 3 (A z.1) z.2) '' (univ ×ˢ Lset)) :=
    hPL.image_of_continuousOn fun z hz => ((hA_fam z.1 z.2 hz.2).jets 3).continuousWithinAt
  have hsub : (fun z : Param × Vec n => jet 3 (A z.1) z.2) '' (univ ×ˢ Lset) ⊆
      ymProlongedIrrJetDomain L := by
    rintro _ ⟨⟨p, x⟩, ⟨_, hx⟩, rfl⟩
    change 0 < matDet (ymGram2Jet L (jet 3 (A p) x))
    rw [ymGram2Jet_eq L (Reg.of_global (hA_glob p))]
    exact (hirr p x hx).det_pos
  obtain ⟨ε, hε, hthick⟩ := himg.exists_cthickening_subset_open (isOpen_ymProlongedIrrJetDomain L) hsub
  refine ⟨ε, hε, fun E a ρ hE ha hρ ha_off ha_small hρ_off => ?_⟩
  have hex : ∀ p : Param, ∃ e : YMField n d,
      ContDiff ℝ ∞ e ∧ Off K e ∧
      (∀ x : Vec n, ymGauss L (A p + a p) (E p + e) x = ymGauss L (A p) (E p) x + ρ p x) ∧
      (a p = 0 → ρ p = 0 → e = 0) := fun p => by
    have hirr_Aa : ∀ x ∈ interior Lset, YMProlongedIrreducible L (A p + a p) x := fun x hx => by
      have hxL : x ∈ Lset := interior_subset hx
      have hmem : jet 3 (A p + a p) x ∈
          cthickening ε ((fun z : Param × Vec n => jet 3 (A z.1) z.2) '' (univ ×ˢ Lset)) := by
        apply closedBall_subset_cthickening
          (mem_image_of_mem _ (show (p, x) ∈ (univ : Set Param) ×ˢ Lset from ⟨trivial, hxL⟩)) ε
        rw [mem_closedBall, dist_eq_norm_sub, jet_add (hA_glob p).contDiffAt (ha p).contDiffAt,
          add_sub_cancel_left]
        exact control_iff.mp (ha_small p x)
      have hdom := hthick hmem
      change 0 < matDet (ymGram2Jet L (jet 3 (A p + a p) x)) at hdom
      have hAa : ContDiff ℝ ∞ (A p + a p) := (hA_glob p).add (ha p)
      rw [ymGram2Jet_eq L (Reg.of_global hAa)] at hdom
      exact ⟨hdom⟩
    exact ym_prolonged_nonlinear_localized_correction L isOpen_interior hK hKL (hA_glob p) (hE p)
      (ha p) (hρ p) (ha_off p) (hρ_off p) hirr_Aa
  choose e he_cd he_off he_eq he_stat using hex
  exact ⟨e, he_cd, he_off, he_eq, he_stat⟩

theorem targetNonlinearLocalized_proved : TargetNonlinearLocalized :=
  fun {_ _} L {_ _} hK hL hKL {_} hA hirr =>
    ym_prolonged_nonlinear_perturbation_exists L hK hL hKL hA hirr

end NonlinearProlonged

theorem ymCubicWitness_nonlinear_perturbation_common (R : ℝ) (hR : 0 < R) :
    ∃ ε > 0, ∀ (E a : YMField 3 3) (ρ : YMGauge 3 3),
      ContDiff ℝ ∞ E → ContDiff ℝ ∞ a → ContDiff ℝ ∞ ρ →
      Off (Metric.closedBall (0 : Vec 3) (R / 2)) a → Small 3 a ε →
      Off (Metric.closedBall (0 : Vec 3) (R / 2)) ρ →
      ∃ e : YMField 3 3,
        ContDiff ℝ ∞ e ∧
        Off (Metric.closedBall (0 : Vec 3) (R / 2)) e ∧
        (∀ x : Vec 3, ymGauss su2 (ymCubicWitness + a) (E + e) x =
          ymGauss su2 ymCubicWitness E x + ρ x) ∧
        (a = 0 → ρ = 0 → e = 0) := by
  have hKL : Metric.closedBall (0 : Vec 3) (R / 2) ⊆ interior (Metric.closedBall (0 : Vec 3) R) :=
    (Metric.closedBall_subset_ball (by linarith : R / 2 < R)).trans
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  exact ym_prolonged_nonlinear_perturbation_exists su2 Metric.isClosed_closedBall
    (isCompact_closedBall 0 R) hKL (ymCubicConn_smooth (eVec 0) (eVec 1))
    (fun x _ => ymCubicWitness_prolongedIrreducible x)

end Gromov.Physics.YangMills.Prolonged
end
