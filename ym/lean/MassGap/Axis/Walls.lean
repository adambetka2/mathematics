module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Real Finset Set

namespace YMMassGap.Axis.Walls

theorem wall_fraction_identity {b : ℝ} (hb : b ≠ 0) :
    (9 * b ^ 2 - 6 * b + 1) / (4 * b ^ 3) =
      1 - (3 * b * (b - 1) ^ 2 + (b - 1) ^ 3) / (4 * b ^ 3) := by
  field_simp
  ring

theorem wall_fraction_bounds {b : ℝ} (hb : 1 ≤ b) :
    0 < (9 * b ^ 2 - 6 * b + 1) / (4 * b ^ 3) ∧
    (9 * b ^ 2 - 6 * b + 1) / (4 * b ^ 3) ≤ 9 / (4 * b) := by
  have hb_pos : 0 < b := by linarith
  constructor
  · refine div_pos ?_ (by positivity)
    have : 9 * b ^ 2 - 6 * b + 1 = (3 * b - 1) ^ 2 := by ring
    rw [this]; exact sq_pos_of_pos (by linarith)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg b]

def PosKernel {α β : Type*} (K : α → β → ℝ) : Prop := ∀ x y, 0 < K x y

def kMul {α β γ : Type*} [Fintype β] (A : α → β → ℝ) (B : β → γ → ℝ) (x : α) (z : γ) : ℝ :=
  ∑ y : β, A x y * B y z

def kTrans {α β : Type*} (K : α → β → ℝ) (y : β) (x : α) : ℝ := K x y

def kTrace {α : Type*} [Fintype α] (K : α → α → ℝ) : ℝ := ∑ x : α, K x x

lemma posKernel_kMul {α β γ : Type*} [Fintype β] [Nonempty β]
    {A : α → β → ℝ} {B : β → γ → ℝ} (hA : PosKernel A) (hB : PosKernel B) :
    PosKernel (kMul A B) := fun x z =>
  Finset.sum_pos (fun y _ => mul_pos (hA x y) (hB y z)) Finset.univ_nonempty

lemma posKernel_kTrans {α β : Type*} {K : α → β → ℝ} (hK : PosKernel K) :
    PosKernel (kTrans K) := fun y x => hK x y

lemma kMul_assoc {α β γ δ : Type*} [Fintype β] [Fintype γ]
    (A : α → β → ℝ) (B : β → γ → ℝ) (C : γ → δ → ℝ) :
    kMul (kMul A B) C = kMul A (kMul B C) := by
  funext x w
  unfold kMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

lemma kTrans_kMul {α β γ : Type*} [Fintype β] (A : α → β → ℝ) (B : β → γ → ℝ) :
    kTrans (kMul A B) = kMul (kTrans B) (kTrans A) := by
  funext z x
  unfold kTrans kMul
  refine Finset.sum_congr rfl fun y _ => mul_comm _ _

def crossLog {α β : Type*} (K : α → β → ℝ) (x x' : α) (y y' : β) : ℝ :=
  Real.log ((K x y * K x' y') / (K x y' * K x' y))

def projDiam {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (K : α → β → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : (α × α) × (β × β) => crossLog K p.1.1 p.1.2 p.2.1 p.2.2)

lemma crossLog_le_projDiam {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (K : α → β → ℝ) (x x' : α) (y y' : β) :
    crossLog K x x' y y' ≤ projDiam K :=
  Finset.le_sup' (f := fun p : (α × α) × (β × β) => crossLog K p.1.1 p.1.2 p.2.1 p.2.2)
    (Finset.mem_univ ((x, x'), (y, y')))

lemma projDiam_nonneg {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {K : α → β → ℝ} (hK : PosKernel K) : 0 ≤ projDiam K := by
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨y⟩ := ‹Nonempty β›
  have h0 : crossLog K x x y y = 0 := by
    unfold crossLog
    have hpos : 0 < K x y * K x y := mul_pos (hK x y) (hK x y)
    rw [div_self hpos.ne', Real.log_one]
  linarith [crossLog_le_projDiam K x x y y]

lemma crossLog_ratio_le_exp_projDiam {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {K : α → β → ℝ} (hK : PosKernel K) (x x' : α) (y y' : β) :
    (K x y * K x' y') / (K x y' * K x' y) ≤ Real.exp (projDiam K) := by
  have hpos : 0 < (K x y * K x' y') / (K x y' * K x' y) :=
    div_pos (mul_pos (hK x y) (hK x' y')) (mul_pos (hK x y') (hK x' y))
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (crossLog_le_projDiam K x x' y y')

lemma projDiam_transpose {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (K : α → β → ℝ) : projDiam (kTrans K) = projDiam K := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun ⟨⟨y, y'⟩, ⟨x, x'⟩⟩ _ => ?_
    have heq : crossLog (kTrans K) y y' x x' = crossLog K x x' y y' := by
      unfold crossLog kTrans; congr 1; ring
    rw [heq]; exact crossLog_le_projDiam K x x' y y'
  · refine Finset.sup'_le _ _ fun ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ _ => ?_
    have heq : crossLog K x x' y y' = crossLog (kTrans K) y y' x x' := by
      unfold crossLog kTrans; congr 1; ring
    rw [heq]; exact crossLog_le_projDiam (kTrans K) y y' x x'

theorem projDiam_scale_invariant {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {K : α → β → ℝ} {r : α → ℝ} {c : β → ℝ} (hr : ∀ x, 0 < r x) (hc : ∀ y, 0 < c y) :
    projDiam (fun x y => r x * K x y * c y) = projDiam K := by
  have hcl : ∀ x x' y y', crossLog (fun x y => r x * K x y * c y) x x' y y' = crossLog K x x' y y' := by
    intro x x' y y'
    unfold crossLog
    congr 1
    have h1 : (r x) ≠ 0 := (hr x).ne'
    have h2 : (r x') ≠ 0 := (hr x').ne'
    have h3 : (c y) ≠ 0 := (hc y).ne'
    have h4 : (c y') ≠ 0 := (hc y').ne'
    field_simp
  unfold projDiam
  congr 1; funext ⟨⟨x, x'⟩, ⟨y, y'⟩⟩; exact hcl x x' y y'

theorem projDiam_rank_one {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {r : α → ℝ} {c : β → ℝ} (hr : ∀ x, 0 < r x) (hc : ∀ y, 0 < c y) :
    projDiam (fun x y => r x * c y) = 0 := by
  have h0 : ∀ x x' y y', crossLog (fun x y => r x * c y) x x' y y' = 0 := fun x x' y y' => by
    unfold crossLog
    have hpos : 0 < (r x * c y') * (r x' * c y) := mul_pos (mul_pos (hr x) (hc y')) (mul_pos (hr x') (hc y))
    have heq : (r x * c y) * (r x' * c y') = (r x * c y') * (r x' * c y) := by ring
    rw [heq, div_self hpos.ne', Real.log_one]
  refine le_antisymm ?_ (projDiam_nonneg fun x y => mul_pos (hr x) (hc y))
  exact Finset.sup'_le _ _ fun ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ _ => (h0 x x' y y').le

private lemma tanh_div_four_eq (D : ℝ) :
    Real.tanh (D / 4) = (Real.exp (D / 2) - 1) / (Real.exp (D / 2) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (D / 4) := Real.exp_pos _
  have hsq : Real.exp (D / 4) * Real.exp (D / 4) = Real.exp (D / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (-(D / 4)) * Real.exp (D / 4) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hden : Real.exp (D / 2) + 1 ≠ 0 := by positivity
  have hden2 : (Real.exp (D / 4) + Real.exp (-(D / 4))) / 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden2 hden]
  calc (Real.exp (D / 4) - Real.exp (-(D / 4))) / 2 * (Real.exp (D / 2) + 1)
      = (Real.exp (D / 4) - Real.exp (-(D / 4))) / 2 *
          (Real.exp (D / 4) * Real.exp (D / 4) + Real.exp (-(D / 4)) * Real.exp (D / 4)) := by
        rw [hsq, hinv]
    _ = (Real.exp (D / 4) * Real.exp (D / 4) - Real.exp (-(D / 4)) * Real.exp (D / 4)) *
          ((Real.exp (D / 4) + Real.exp (-(D / 4))) / 2) := by ring
    _ = (Real.exp (D / 2) - 1) * ((Real.exp (D / 4) + Real.exp (-(D / 4))) / 2) := by
        rw [hsq, hinv]

theorem tv_le_tanh_of_ratio_bound {β : Type*} [Fintype β] [Nonempty β]
    {p q : β → ℝ} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y)
    (hp1 : ∑ y : β, p y = 1) (hq1 : ∑ y : β, q y = 1)
    {D : ℝ} (hD : 0 ≤ D)
    (hratio : ∀ y y' : β, (q y / p y) / (q y' / p y') ≤ Real.exp D) :
    (1 / 2 : ℝ) * ∑ y : β, |q y - p y| ≤ Real.tanh (D / 4) := by
  let r : β → ℝ := fun y => q y / p y
  have hr_pos : ∀ y, 0 < r y := fun y => div_pos (hq y) (hp y)
  let l : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  let H : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  obtain ⟨y_min, _, hy_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
  obtain ⟨y_max, _, hy_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
  have hl_pos : 0 < l := by dsimp only [l]; rw [hy_min]; exact hr_pos y_min
  have hl_le : ∀ y, l ≤ r y := fun y => Finset.inf'_le r (Finset.mem_univ y)
  have hH_ge : ∀ y, r y ≤ H := fun y => Finset.le_sup' r (Finset.mem_univ y)
  have hl_le_1 : l ≤ 1 := by
    have hsum : l * (∑ y : β, p y) ≤ ∑ y : β, p y * r y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (hl_le y) (hp y).le
      linarith
    have hpr : ∑ y : β, p y * r y = 1 := by
      have : ∀ y : β, p y * r y = q y := fun y => mul_div_cancel₀ (q y) (hp y).ne'
      simp_rw [this]; exact hq1
    rw [hp1, mul_one, hpr] at hsum; exact hsum
  have h1_le_H : 1 ≤ H := by
    have hsum : ∑ y : β, p y * r y ≤ H * (∑ y : β, p y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (hH_ge y) (hp y).le
      linarith
    have hpr : ∑ y : β, p y * r y = 1 := by
      have : ∀ y : β, p y * r y = q y := fun y => mul_div_cancel₀ (q y) (hp y).ne'
      simp_rw [this]; exact hq1
    rw [hp1, mul_one, hpr] at hsum; exact hsum
  have hHl_exp : H / l ≤ Real.exp D := by
    dsimp only [H, l]; rw [hy_max, hy_min]; exact hratio y_max y_min

  have htv_eq : (1 / 2 : ℝ) * ∑ y : β, |q y - p y| = ∑ y : β, max (q y - p y) 0 := by
    have hpt : ∀ y : β, |q y - p y| = 2 * max (q y - p y) 0 - (q y - p y) := fun y => by
      by_cases h : 0 ≤ q y - p y
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · push Not at h
        rw [abs_of_neg h, max_eq_right h.le]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hq1, hp1, sub_self, sub_zero]
    ring
  rw [htv_eq]
  rcases eq_or_lt_of_le (le_trans hl_le_1 h1_le_H) with hEq | hl_lt_H
  · have hall : ∀ y : β, q y - p y = 0 := fun y => by
      have h1 : l = 1 := by linarith
      have hr1 : r y = 1 := le_antisymm (by linarith [hH_ge y]) (by linarith [hl_le y])
      have : q y = p y := by
        have := (div_eq_one_iff_eq (hp y).ne').mp hr1; exact this
      linarith
    have hzero_sum : ∑ y : β, max (q y - p y) 0 = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [hall y, max_self]
    rw [hzero_sum, tanh_div_four_eq]
    exact div_nonneg (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ D / 2)]) (by positivity)
  · have hH_sub_l : 0 < H - l := sub_pos.mpr hl_lt_H

    have hpt_le : ∀ y : β, max (q y - p y) 0 ≤ ((H - 1) / (H - l)) * (q y - l * p y) := fun y => by
      have h1 : q y - l * p y = p y * (r y - l) := by dsimp only [r]; field_simp [(hp y).ne']
      have h2 : q y - p y = p y * (r y - 1) := by dsimp only [r]; field_simp [(hp y).ne']
      rw [h1, h2]
      by_cases hr1 : r y ≤ 1
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hp y).le (by linarith))]
        exact mul_nonneg (div_nonneg (by linarith) hH_sub_l.le)
          (mul_nonneg (hp y).le (by linarith [hl_le y]))
      · push Not at hr1
        rw [max_eq_left (mul_nonneg (hp y).le (by linarith))]
        have hgap : (H - 1) / (H - l) * (r y - l) - (r y - 1) =
            (1 - l) * (H - r y) / (H - l) := by field_simp [hH_sub_l.ne']; ring
        have hnn : 0 ≤ (1 - l) * (H - r y) / (H - l) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith [hH_ge y])) hH_sub_l.le
        have hr_ineq : r y - 1 ≤ (H - 1) / (H - l) * (r y - l) := by linarith
        have := mul_le_mul_of_nonneg_left hr_ineq (hp y).le
        linarith
    have hsum_le : ∑ y : β, max (q y - p y) 0 ≤ (1 - l) * (H - 1) / (H - l) := by
      calc ∑ y : β, max (q y - p y) 0
          ≤ ∑ y : β, ((H - 1) / (H - l)) * (q y - l * p y) :=
            Finset.sum_le_sum fun y _ => hpt_le y
        _ = ((H - 1) / (H - l)) * (∑ y : β, (q y - l * p y)) := (Finset.mul_sum _ _ _).symm
        _ = ((H - 1) / (H - l)) * (1 - l) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq1, hp1, mul_one]
        _ = (1 - l) * (H - 1) / (H - l) := by ring

    let s : ℝ := Real.sqrt (H / l)
    have hs_sq : s ^ 2 = H / l := Real.sq_sqrt (div_nonneg (by linarith) hl_pos.le)
    have hs_gt1 : 1 < s := by
      have h1 : 1 < H / l := (one_lt_div hl_pos).mpr hl_lt_H
      have h2 : 1 < s ^ 2 := by linarith
      nlinarith [Real.sqrt_nonneg (H / l)]
    have hH_eq : H = s ^ 2 * l := by rw [hs_sq]; field_simp [hl_pos.ne']
    have halg : (1 - l) * (H - 1) / (H - l) ≤ (s - 1) / (s + 1) := by
      rw [hH_eq]
      have hden1 : 0 < s ^ 2 * l - l := by nlinarith
      have hden2 : 0 < s + 1 := by linarith
      rw [div_le_div_iff₀ hden1 hden2]
      have hid : (s - 1) * (s ^ 2 * l - l) - (1 - l) * (s ^ 2 * l - 1) * (s + 1) =
          (s + 1) * (s * l - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (s * l - 1)]
    have hs_le_exp : s ≤ Real.exp (D / 2) := by
      have h1 : s ^ 2 ≤ (Real.exp (D / 2)) ^ 2 := by
        rw [hs_sq, ← Real.exp_natCast_mul]
        have : ((2 : ℕ) : ℝ) * (D / 2) = D := by push_cast; ring
        rw [this]; exact hHl_exp
      nlinarith [Real.sqrt_nonneg (H / l), Real.exp_pos (D / 2)]
    have hmon : (s - 1) / (s + 1) ≤ (Real.exp (D / 2) - 1) / (Real.exp (D / 2) + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    rw [tanh_div_four_eq]
    exact le_trans hsum_le (le_trans halg hmon)

theorem birkhoff_contraction {α β γ : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {A : α → β → ℝ} {B : β → γ → ℝ} (hA : PosKernel A) (hB : PosKernel B) :
    projDiam (kMul A B) ≤ projDiam A * Real.tanh (projDiam B / 4) := by
  refine Finset.sup'_le _ _ fun ⟨⟨x, x'⟩, ⟨z, z'⟩⟩ _ => ?_
  let u : β → ℝ := fun y => A x y
  let v : β → ℝ := fun y => A x' y
  let g : β → ℝ := fun y => Real.log (u y / v y)
  have hu : ∀ y, 0 < u y := fun y => hA x y
  have hv : ∀ y, 0 < v y := fun y => hA x' y
  let gMin : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  let gMax : ℝ := Finset.univ.sup' Finset.univ_nonempty g
  obtain ⟨y_min, _, hy_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  obtain ⟨y_max, _, hy_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  have hosc : gMax - gMin ≤ projDiam A := by
    have heq : gMax - gMin = crossLog A x x' y_max y_min := by
      dsimp only [gMax, gMin]
      rw [hy_max, hy_min]
      unfold crossLog g u v
      have h1 : 0 < A x y_max / A x' y_max := div_pos (hA x y_max) (hA x' y_max)
      have h2 : 0 < A x y_min / A x' y_min := div_pos (hA x y_min) (hA x' y_min)
      rw [← Real.log_div h1.ne' h2.ne']
      congr 1
      have ha1 := (hA x y_max).ne'
      have ha2 := (hA x' y_max).ne'
      have ha3 := (hA x y_min).ne'
      have ha4 := (hA x' y_min).ne'
      field_simp
    rw [heq]; exact crossLog_le_projDiam A x x' y_max y_min
  let c : ℝ := (gMax + gMin) / 2
  have hg_osc : ∀ y : β, |g y - c| ≤ (gMax - gMin) / 2 := fun y => by
    rw [abs_le]
    have h1 : gMin ≤ g y := Finset.inf'_le g (Finset.mem_univ y)
    have h2 : g y ≤ gMax := Finset.le_sup' g (Finset.mem_univ y)
    dsimp only [c]; exact ⟨by linarith, by linarith⟩

  let S1 : ℝ → ℝ := fun t => ∑ y : β, v y * Real.exp (t * g y) * B y z
  let S2 : ℝ → ℝ := fun t => ∑ y : β, v y * Real.exp (t * g y) * B y z'
  let S1' : ℝ → ℝ := fun t => ∑ y : β, v y * Real.exp (t * g y) * B y z * g y
  let S2' : ℝ → ℝ := fun t => ∑ y : β, v y * Real.exp (t * g y) * B y z' * g y
  let F : ℝ → ℝ := fun t => Real.log (S1 t) - Real.log (S2 t)
  let F' : ℝ → ℝ := fun t => S1' t / S1 t - S2' t / S2 t
  have hS1_pos : ∀ t, 0 < S1 t := fun t =>
    Finset.sum_pos (fun y _ => mul_pos (mul_pos (hv y) (Real.exp_pos _)) (hB y z)) Finset.univ_nonempty
  have hS2_pos : ∀ t, 0 < S2 t := fun t =>
    Finset.sum_pos (fun y _ => mul_pos (mul_pos (hv y) (Real.exp_pos _)) (hB y z')) Finset.univ_nonempty
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    have hd1 : HasDerivAt S1 (S1' t) t := by
      have hterm : ∀ y : β, HasDerivAt (fun s : ℝ => v y * Real.exp (s * g y) * B y z)
          (v y * Real.exp (t * g y) * B y z * g y) t := fun y => by
        have hlin : HasDerivAt (fun s : ℝ => s * g y) (g y) t := by
          simpa using (hasDerivAt_id' t).mul_const (g y)
        convert ((hlin.exp.const_mul (v y)).mul_const (B y z)) using 1; ring
      exact HasDerivAt.fun_sum fun y _ => hterm y
    have hd2 : HasDerivAt S2 (S2' t) t := by
      have hterm : ∀ y : β, HasDerivAt (fun s : ℝ => v y * Real.exp (s * g y) * B y z')
          (v y * Real.exp (t * g y) * B y z' * g y) t := fun y => by
        have hlin : HasDerivAt (fun s : ℝ => s * g y) (g y) t := by
          simpa using (hasDerivAt_id' t).mul_const (g y)
        convert ((hlin.exp.const_mul (v y)).mul_const (B y z')) using 1; ring
      exact HasDerivAt.fun_sum fun y _ => hterm y
    exact (hd1.log (hS1_pos t).ne').fun_sub (hd2.log (hS2_pos t).ne')
  have hF_diff : F 1 - F 0 = crossLog (kMul A B) x x' z z' := by
    have hS1_0 : S1 0 = kMul A B x' z := by
      unfold S1 kMul v; simp only [zero_mul, Real.exp_zero, mul_one]
    have hS2_0 : S2 0 = kMul A B x' z' := by
      unfold S2 kMul v; simp only [zero_mul, Real.exp_zero, mul_one]
    have hS1_1 : S1 1 = kMul A B x z := by
      unfold S1 kMul g u v
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [one_mul, Real.exp_log (div_pos (hA x y) (hA x' y)), mul_div_cancel₀ _ (hA x' y).ne']
    have hS2_1 : S2 1 = kMul A B x z' := by
      unfold S2 kMul g u v
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [one_mul, Real.exp_log (div_pos (hA x y) (hA x' y)), mul_div_cancel₀ _ (hA x' y).ne']
    unfold F crossLog
    rw [hS1_0, hS2_0, hS1_1, hS2_1]
    have hp1 : 0 < kMul A B x z := posKernel_kMul hA hB x z
    have hp2 : 0 < kMul A B x z' := posKernel_kMul hA hB x z'
    have hp3 : 0 < kMul A B x' z := posKernel_kMul hA hB x' z
    have hp4 : 0 < kMul A B x' z' := posKernel_kMul hA hB x' z'
    rw [Real.log_div (mul_pos hp1 hp4).ne' (mul_pos hp2 hp3).ne',
      Real.log_mul hp1.ne' hp4.ne', Real.log_mul hp2.ne' hp3.ne']
    ring
  have hF'_le : ∀ t : ℝ, F' t ≤ projDiam A * Real.tanh (projDiam B / 4) := fun t => by
    let p : β → ℝ := fun y => v y * Real.exp (t * g y) * B y z / S1 t
    let q : β → ℝ := fun y => v y * Real.exp (t * g y) * B y z' / S2 t
    have hp_pos : ∀ y, 0 < p y := fun y =>
      div_pos (mul_pos (mul_pos (hv y) (Real.exp_pos _)) (hB y z)) (hS1_pos t)
    have hq_pos : ∀ y, 0 < q y := fun y =>
      div_pos (mul_pos (mul_pos (hv y) (Real.exp_pos _)) (hB y z')) (hS2_pos t)
    have hp1 : ∑ y : β, p y = 1 := by
      dsimp only [p]; rw [← Finset.sum_div]; exact div_self (hS1_pos t).ne'
    have hq1 : ∑ y : β, q y = 1 := by
      dsimp only [q]; rw [← Finset.sum_div]; exact div_self (hS2_pos t).ne'
    have hratio : ∀ y y' : β, (q y / p y) / (q y' / p y') ≤ Real.exp (projDiam B) := fun y y' => by
      have heq : (q y / p y) / (q y' / p y') = (B y' z * B y z') / (B y' z' * B y z) := by
        dsimp only [p, q]
        have h1 := (hv y).ne'; have h2 := (hv y').ne'
        have h3 := (Real.exp_pos (t * g y)).ne'; have h4 := (Real.exp_pos (t * g y')).ne'
        have h5 := (hB y z).ne'; have h6 := (hB y' z).ne'
        have h7 := (hB y z').ne'; have h8 := (hB y' z').ne'
        have h9 := (hS1_pos t).ne'; have h10 := (hS2_pos t).ne'
        field_simp
      rw [heq]; exact crossLog_ratio_le_exp_projDiam hB y' y z z'
    have htv := tv_le_tanh_of_ratio_bound hp_pos hq_pos hp1 hq1 (projDiam_nonneg hB) hratio
    have hF'_eq : F' t = ∑ y : β, (p y - q y) * (g y - c) := by
      have h1 : S1' t / S1 t = ∑ y : β, p y * g y := by
        dsimp only [S1', p]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => by ring
      have h2 : S2' t / S2 t = ∑ y : β, q y * g y := by
        dsimp only [S2', q]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => by ring
      have h3 : ∑ y : β, (p y - q y) * c = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp1, hq1, sub_self, zero_mul]
      dsimp only [F']; rw [h1, h2]
      calc (∑ y : β, p y * g y) - (∑ y : β, q y * g y)
          = ∑ y : β, (p y - q y) * g y := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ y : β, (p y - q y) * g y) - (∑ y : β, (p y - q y) * c) := by rw [h3, sub_zero]
        _ = ∑ y : β, (p y - q y) * (g y - c) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
    have hosc_nn : 0 ≤ gMax - gMin := by
      obtain ⟨y0⟩ := ‹Nonempty β›
      linarith [Finset.inf'_le g (Finset.mem_univ y0), Finset.le_sup' g (Finset.mem_univ y0)]
    have hbd1 : F' t ≤ (∑ y : β, |q y - p y|) * ((gMax - gMin) / 2) := by
      rw [hF'_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      calc (p y - q y) * (g y - c)
          ≤ |(p y - q y) * (g y - c)| := le_abs_self _
        _ = |q y - p y| * |g y - c| := by rw [abs_mul, abs_sub_comm]
        _ ≤ |q y - p y| * ((gMax - gMin) / 2) := mul_le_mul_of_nonneg_left (hg_osc y) (abs_nonneg _)
    have hbd2 : (∑ y : β, |q y - p y|) * ((gMax - gMin) / 2) =
        ((1 / 2 : ℝ) * ∑ y : β, |q y - p y|) * (gMax - gMin) := by ring
    have htanh_nn : 0 ≤ Real.tanh (projDiam B / 4) := by
      rw [tanh_div_four_eq]
      exact div_nonneg (by linarith [Real.one_le_exp (by linarith [projDiam_nonneg hB] : (0 : ℝ) ≤ projDiam B / 2)])
        (by positivity)
    calc F' t
        ≤ ((1 / 2 : ℝ) * ∑ y : β, |q y - p y|) * (gMax - gMin) := by linarith
      _ ≤ Real.tanh (projDiam B / 4) * projDiam A :=
          mul_le_mul htv hosc hosc_nn htanh_nn
      _ = projDiam A * Real.tanh (projDiam B / 4) := mul_comm _ _

  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope F F' (by norm_num : (0 : ℝ) < 1)
    (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt) (fun t _ => hF_deriv t)
  rw [sub_zero, div_one, hF_diff] at hξ
  rw [← hξ]
  exact hF'_le ξ

lemma tanh_le_one (x : ℝ) : Real.tanh x ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  rw [div_le_one (by positivity)]
  linarith [Real.exp_pos (-x)]

lemma projDiam_kMul_le_left {α β γ : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {A : α → β → ℝ} {B : β → γ → ℝ} (hA : PosKernel A) (hB : PosKernel B) :
    projDiam (kMul A B) ≤ projDiam A := by
  calc projDiam (kMul A B)
      ≤ projDiam A * Real.tanh (projDiam B / 4) := birkhoff_contraction hA hB
    _ ≤ projDiam A * 1 := mul_le_mul_of_nonneg_left (tanh_le_one _) (projDiam_nonneg hA)
    _ = projDiam A := mul_one _

lemma projDiam_kMul_le_right {α β γ : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {A : α → β → ℝ} {B : β → γ → ℝ} (hA : PosKernel A) (hB : PosKernel B) :
    projDiam (kMul A B) ≤ projDiam B := by
  rw [← projDiam_transpose (kMul A B), kTrans_kMul]
  calc projDiam (kMul (kTrans B) (kTrans A))
      ≤ projDiam (kTrans B) := projDiam_kMul_le_left (posKernel_kTrans hB) (posKernel_kTrans hA)
    _ = projDiam B := projDiam_transpose B

def kProd {α : Type*} [Fintype α] : (k : ℕ) → (Fin (k + 1) → α → α → ℝ) → (α → α → ℝ)
  | 0, K => K 0
  | k + 1, K => kMul (kProd k (fun i => K i.castSucc)) (K (Fin.last (k + 1)))

lemma posKernel_kProd {α : Type*} [Fintype α] [Nonempty α] :
    ∀ (k : ℕ) (K : Fin (k + 1) → α → α → ℝ), (∀ i, PosKernel (K i)) → PosKernel (kProd k K)
  | 0, _, hK => hK 0
  | k + 1, K, hK => posKernel_kMul (posKernel_kProd k (fun i => K i.castSucc) (fun i => hK i.castSucc)) (hK _)

theorem projDiam_iterated_contraction {α : Type*} [Fintype α] [Nonempty α] :
    ∀ (k : ℕ) (K : Fin (k + 1) → α → α → ℝ) {D : ℝ}, 0 ≤ D →
      (∀ i, PosKernel (K i)) → (∀ i, projDiam (K i) ≤ D) →
      projDiam (kProd k K) ≤ D * (Real.tanh (D / 4)) ^ k
  | 0, K, D, _, _, hD => by simpa [kProd] using hD 0
  | k + 1, K, D, hD0, hK, hD => by
    have ih := projDiam_iterated_contraction k (fun i => K i.castSucc) hD0
      (fun i => hK i.castSucc) (fun i => hD i.castSucc)
    have hpos := posKernel_kProd k (fun i => K i.castSucc) (fun i => hK i.castSucc)
    have htanh_mono : Real.tanh (projDiam (K (Fin.last (k + 1))) / 4) ≤ Real.tanh (D / 4) := by
      rw [tanh_div_four_eq, tanh_div_four_eq]
      have hle : Real.exp (projDiam (K (Fin.last (k + 1))) / 2) ≤ Real.exp (D / 2) :=
        Real.exp_le_exp.mpr (by linarith [hD (Fin.last (k + 1))])
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have htanh_nn : 0 ≤ Real.tanh (projDiam (K (Fin.last (k + 1))) / 4) := by
      rw [tanh_div_four_eq]
      exact div_nonneg (by linarith [Real.one_le_exp (by linarith [projDiam_nonneg (hK (Fin.last (k + 1)))] :
        (0 : ℝ) ≤ projDiam (K (Fin.last (k + 1))) / 2)]) (by positivity)
    calc projDiam (kProd (k + 1) K)
        ≤ projDiam (kProd k (fun i => K i.castSucc)) * Real.tanh (projDiam (K (Fin.last (k + 1))) / 4) :=
          birkhoff_contraction hpos (hK (Fin.last (k + 1)))
      _ ≤ (D * (Real.tanh (D / 4)) ^ k) * Real.tanh (D / 4) :=
          mul_le_mul ih htanh_mono htanh_nn (mul_nonneg hD0 (pow_nonneg (le_trans htanh_nn htanh_mono) k))
      _ = D * (Real.tanh (D / 4)) ^ (k + 1) := by rw [pow_succ]; ring

def constJ (α : Type*) : α → α → ℝ := fun _ _ => 1

def stepRatioInf {α : Type*} [Fintype α] [Nonempty α] (A K B : α → α → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : α × α => kMul (kMul A K) B p.1 p.2 / kMul (kMul A (constJ α)) B p.1 p.2)

theorem step_trace_ratio_bounds {α : Type*} [Fintype α] [Nonempty α]
    {A K B C : α → α → ℝ} (hA : PosKernel A) (hK : PosKernel K) (hB : PosKernel B) (hC : PosKernel C) :
    0 < stepRatioInf A K B ∧
    stepRatioInf A K B ≤ kTrace (kMul C (kMul (kMul A K) B)) / kTrace (kMul C (kMul (kMul A (constJ α)) B)) ∧
    kTrace (kMul C (kMul (kMul A K) B)) / kTrace (kMul C (kMul (kMul A (constJ α)) B)) ≤
      Real.exp (projDiam A + projDiam B) * stepRatioInf A K B := by
  have hJ : PosKernel (constJ α) := fun _ _ => by norm_num [constJ]
  have hAKB : PosKernel (kMul (kMul A K) B) := posKernel_kMul (posKernel_kMul hA hK) hB
  have hAJB : PosKernel (kMul (kMul A (constJ α)) B) := posKernel_kMul (posKernel_kMul hA hJ) hB
  obtain ⟨⟨x₀, y₀⟩, _, hinf_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : α × α => kMul (kMul A K) B p.1 p.2 / kMul (kMul A (constJ α)) B p.1 p.2)
  have hd_pos : 0 < stepRatioInf A K B := by
    unfold stepRatioInf; rw [hinf_eq]; exact div_pos (hAKB x₀ y₀) (hAJB x₀ y₀)

  have hratio_up : ∀ x y : α,
      kMul (kMul A K) B x y / kMul (kMul A (constJ α)) B x y ≤
        Real.exp (projDiam A + projDiam B) * stepRatioInf A K B := fun x y => by
    let rA : α → ℝ := fun u => A x u / A x₀ u
    let rB : α → ℝ := fun v => B v y / B v y₀
    let mA : ℝ := Finset.univ.inf' Finset.univ_nonempty rA
    let MA : ℝ := Finset.univ.sup' Finset.univ_nonempty rA
    let mB : ℝ := Finset.univ.inf' Finset.univ_nonempty rB
    let MB : ℝ := Finset.univ.sup' Finset.univ_nonempty rB
    obtain ⟨u_min, _, hu_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty rA
    obtain ⟨u_max, _, hu_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty rA
    obtain ⟨v_min, _, hv_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty rB
    obtain ⟨v_max, _, hv_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty rB
    have hmA_pos : 0 < mA := by dsimp only [mA]; rw [hu_min]; exact div_pos (hA x u_min) (hA x₀ u_min)
    have hmB_pos : 0 < mB := by dsimp only [mB]; rw [hv_min]; exact div_pos (hB v_min y) (hB v_min y₀)
    have hMA_ratio : MA / mA ≤ Real.exp (projDiam A) := by
      dsimp only [MA, mA]; rw [hu_max, hu_min]
      have heq : rA u_max / rA u_min = (A x u_max * A x₀ u_min) / (A x u_min * A x₀ u_max) := by
        dsimp only [rA]; field_simp [(hA x₀ u_max).ne', (hA x₀ u_min).ne', (hA x u_min).ne']
      rw [heq]; exact crossLog_ratio_le_exp_projDiam hA x x₀ u_max u_min
    have hMB_ratio : MB / mB ≤ Real.exp (projDiam B) := by
      dsimp only [MB, mB]; rw [hv_max, hv_min]
      have heq : rB v_max / rB v_min = (B v_max y * B v_min y₀) / (B v_max y₀ * B v_min y) := by
        dsimp only [rB]; field_simp [(hB v_max y₀).ne', (hB v_min y₀).ne', (hB v_min y).ne']
      rw [heq]; exact crossLog_ratio_le_exp_projDiam hB v_max v_min y y₀
    have hA_le : ∀ u, A x u ≤ MA * A x₀ u := fun u => by
      have := Finset.le_sup' rA (Finset.mem_univ u)
      dsimp only [rA] at this
      exact (div_le_iff₀ (hA x₀ u)).mp this
    have hA_ge : ∀ u, mA * A x₀ u ≤ A x u := fun u => by
      have := Finset.inf'_le rA (Finset.mem_univ u)
      dsimp only [rA] at this
      exact (le_div_iff₀ (hA x₀ u)).mp this
    have hB_le : ∀ v, B v y ≤ MB * B v y₀ := fun v => by
      have := Finset.le_sup' rB (Finset.mem_univ v)
      dsimp only [rB] at this
      exact (div_le_iff₀ (hB v y₀)).mp this
    have hB_ge : ∀ v, mB * B v y₀ ≤ B v y := fun v => by
      have := Finset.inf'_le rB (Finset.mem_univ v)
      dsimp only [rB] at this
      exact (le_div_iff₀ (hB v y₀)).mp this
    have hnum_le : kMul (kMul A K) B x y ≤ (MA * MB) * kMul (kMul A K) B x₀ y₀ := by
      unfold kMul
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
      have h1 := hA_le u
      have h2 := hB_le v
      have hK_nn := (hK u v).le
      have hA_nn := (hA x u).le
      have hA0_nn := (hA x₀ u).le
      have hB0_nn := (hB v y₀).le
      have hMA_nn : 0 ≤ MA := le_trans hmA_pos.le (le_trans (Finset.inf'_le rA (Finset.mem_univ u)) (Finset.le_sup' rA (Finset.mem_univ u)))
      calc A x u * K u v * B v y
          ≤ (MA * A x₀ u) * K u v * (MB * B v y₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hK_nn) h2 (hB v y).le (by positivity)
        _ = MA * MB * (A x₀ u * K u v * B v y₀) := by ring
    have hden_ge : (mA * mB) * kMul (kMul A (constJ α)) B x₀ y₀ ≤ kMul (kMul A (constJ α)) B x y := by
      unfold kMul
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
      have h1 := hA_ge u
      have h2 := hB_ge v
      have hJ_nn := (hJ u v).le
      have hA0_nn := (hA x₀ u).le
      have hB0_nn := (hB v y₀).le
      have hA_nn := (hA x u).le
      calc mA * mB * (A x₀ u * constJ α u v * B v y₀)
          = (mA * A x₀ u) * constJ α u v * (mB * B v y₀) := by ring
        _ ≤ A x u * constJ α u v * B v y :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hJ_nn) h2 (by positivity) (by positivity)
    have hprod_le : (MA / mA) * (MB / mB) ≤ Real.exp (projDiam A + projDiam B) := by
      rw [Real.exp_add]
      have hMA_nn : 0 ≤ MA := le_trans hmA_pos.le (le_trans (Finset.inf'_le rA (Finset.mem_univ u_max)) (Finset.le_sup' rA (Finset.mem_univ u_max)))
      have hMB_nn : 0 ≤ MB := le_trans hmB_pos.le (le_trans (Finset.inf'_le rB (Finset.mem_univ v_max)) (Finset.le_sup' rB (Finset.mem_univ v_max)))
      exact mul_le_mul hMA_ratio hMB_ratio (by positivity) (Real.exp_pos _).le
    have hstep1 : kMul (kMul A K) B x y / kMul (kMul A (constJ α)) B x y ≤
        ((MA * MB) / (mA * mB)) * (kMul (kMul A K) B x₀ y₀ / kMul (kMul A (constJ α)) B x₀ y₀) := by
      rw [div_le_iff₀ (hAJB x y)]
      calc kMul (kMul A K) B x y
          ≤ (MA * MB) * kMul (kMul A K) B x₀ y₀ := hnum_le
        _ = ((MA * MB) / (mA * mB)) * (kMul (kMul A K) B x₀ y₀ / kMul (kMul A (constJ α)) B x₀ y₀) *
              ((mA * mB) * kMul (kMul A (constJ α)) B x₀ y₀) := by
            field_simp [hmA_pos.ne', hmB_pos.ne', (hAJB x₀ y₀).ne']
        _ ≤ ((MA * MB) / (mA * mB)) * (kMul (kMul A K) B x₀ y₀ / kMul (kMul A (constJ α)) B x₀ y₀) *
              kMul (kMul A (constJ α)) B x y := by
            refine mul_le_mul_of_nonneg_left hden_ge ?_
            have hMA_nn : 0 ≤ MA := le_trans hmA_pos.le (le_trans (Finset.inf'_le rA (Finset.mem_univ u_max)) (Finset.le_sup' rA (Finset.mem_univ u_max)))
            have hMB_nn : 0 ≤ MB := le_trans hmB_pos.le (le_trans (Finset.inf'_le rB (Finset.mem_univ v_max)) (Finset.le_sup' rB (Finset.mem_univ v_max)))
            have hAKB_nn := (hAKB x₀ y₀).le
            have hAJB_nn := (hAJB x₀ y₀).le
            positivity
    have hstep2 : (MA * MB) / (mA * mB) = (MA / mA) * (MB / mB) := by ring
    rw [hstep2] at hstep1
    have hinf_val : stepRatioInf A K B = kMul (kMul A K) B x₀ y₀ / kMul (kMul A (constJ α)) B x₀ y₀ := by
      unfold stepRatioInf; exact hinf_eq
    rw [← hinf_val] at hstep1
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right hprod_le hd_pos.le)
  have htr_den_pos : 0 < kTrace (kMul C (kMul (kMul A (constJ α)) B)) :=
    Finset.sum_pos (fun y _ => posKernel_kMul hC hAJB y y) Finset.univ_nonempty
  refine ⟨hd_pos, ?_, ?_⟩
  · rw [le_div_iff₀ htr_den_pos]
    change stepRatioInf A K B * ∑ y : α, ∑ x : α, C y x * kMul (kMul A (constJ α)) B x y ≤
      ∑ y : α, ∑ x : α, C y x * kMul (kMul A K) B x y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hle : stepRatioInf A K B * kMul (kMul A (constJ α)) B x y ≤ kMul (kMul A K) B x y :=
      (le_div_iff₀ (hAJB x y)).mp (Finset.inf'_le
        (f := fun p : α × α => kMul (kMul A K) B p.1 p.2 / kMul (kMul A (constJ α)) B p.1 p.2)
        (Finset.mem_univ (x, y)))
    have := mul_le_mul_of_nonneg_left hle (hC y x).le
    linarith
  · rw [div_le_iff₀ htr_den_pos]
    change ∑ y : α, ∑ x : α, C y x * kMul (kMul A K) B x y ≤
      Real.exp (projDiam A + projDiam B) * stepRatioInf A K B *
        ∑ y : α, ∑ x : α, C y x * kMul (kMul A (constJ α)) B x y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hle : kMul (kMul A K) B x y ≤
        Real.exp (projDiam A + projDiam B) * stepRatioInf A K B * kMul (kMul A (constJ α)) B x y :=
      (div_le_iff₀ (hAJB x y)).mp (hratio_up x y)
    have := mul_le_mul_of_nonneg_left hle (hC y x).le
    linarith

theorem tv_of_dominated_density {α : Type*} [Fintype α]
    {w w_hat : α → ℝ} (hnn : ∀ y, 0 ≤ w_hat y) (hle : ∀ y, w_hat y ≤ w y)
    (hZ : 0 < ∑ y : α, w y) (hZ_hat : 0 < ∑ y : α, w_hat y) :
    (1 / 2 : ℝ) * ∑ y : α, |w_hat y / (∑ x, w_hat x) - w y / (∑ x, w x)| ≤
      1 - (∑ x, w_hat x) / (∑ x, w x) := by
  let Z := ∑ x : α, w x
  let Zh := ∑ x : α, w_hat x
  have hZ_ne : Z ≠ 0 := hZ.ne'
  have hZh_ne : Zh ≠ 0 := hZ_hat.ne'
  have hZh_le_Z : Zh ≤ Z := Finset.sum_le_sum fun y _ => hle y
  have h1_sub : 0 ≤ 1 - Zh / Z := sub_nonneg.mpr ((div_le_one hZ).mpr hZh_le_Z)
  have hpt : ∀ y : α, |w_hat y / Zh - w y / Z| ≤
      (w_hat y / Zh) * (1 - Zh / Z) + (w y - w_hat y) / Z := fun y => by
    have heq : w_hat y / Zh - w y / Z =
        (w_hat y / Zh) * (1 - Zh / Z) - (w y - w_hat y) / Z := by
      field_simp [hZ_ne, hZh_ne]; ring
    rw [heq]
    calc |(w_hat y / Zh) * (1 - Zh / Z) - (w y - w_hat y) / Z|
        ≤ |(w_hat y / Zh) * (1 - Zh / Z)| + |(w y - w_hat y) / Z| := abs_sub _ _
      _ = (w_hat y / Zh) * (1 - Zh / Z) + (w y - w_hat y) / Z := by
          rw [abs_of_nonneg (mul_nonneg (div_nonneg (hnn y) hZ_hat.le) h1_sub),
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hle y)) hZ.le)]
  have hsum : ∑ y : α, |w_hat y / Zh - w y / Z| ≤ 2 * (1 - Zh / Z) := by
    calc ∑ y : α, |w_hat y / Zh - w y / Z|
        ≤ ∑ y : α, ((w_hat y / Zh) * (1 - Zh / Z) + (w y - w_hat y) / Z) :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = (∑ y : α, w_hat y / Zh) * (1 - Zh / Z) + (∑ y : α, (w y - w_hat y)) / Z := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_div (s := Finset.univ) (f := fun y => w y - w_hat y)]
      _ = 1 * (1 - Zh / Z) + (Z - Zh) / Z := by
          rw [← Finset.sum_div, div_self hZh_ne, Finset.sum_sub_distrib]
      _ = 2 * (1 - Zh / Z) := by field_simp [hZ_ne]; ring
  linarith

theorem joint_ratio_of_crossLog {α β : Type*} [Fintype α] [Fintype β]
    {q : α → β → ℝ} (hq_sum : ∑ x : α, ∑ y : β, q x y = 1)
    {lam : ℝ}
    (hcross : ∀ x x' y y',
      Real.exp (-lam) * (q x y' * q x' y) ≤ q x y * q x' y' ∧
      q x y * q x' y' ≤ Real.exp lam * (q x y' * q x' y)) :
    ∀ x y,
      Real.exp (-lam) * ((∑ y' : β, q x y') * (∑ x' : α, q x' y)) ≤ q x y ∧
      q x y ≤ Real.exp lam * ((∑ y' : β, q x y') * (∑ x' : α, q x' y)) := fun x y => by
  have hprod : ∑ x' : α, ∑ y' : β, q x y' * q x' y = (∑ y' : β, q x y') * (∑ x' : α, q x' y) := by
    trans ∑ x' : α, (∑ y' : β, q x y') * q x' y
    · refine Finset.sum_congr rfl fun x' _ => by rw [Finset.sum_mul]
    · rw [← Finset.mul_sum]
  constructor
  · have h := Finset.sum_le_sum fun x' (_ : x' ∈ Finset.univ) =>
      Finset.sum_le_sum fun y' (_ : y' ∈ Finset.univ) => (hcross x x' y y').1
    simp_rw [← Finset.mul_sum] at h
    rw [hprod, hq_sum, mul_one] at h; exact h
  · have h := Finset.sum_le_sum fun x' (_ : x' ∈ Finset.univ) =>
      Finset.sum_le_sum fun y' (_ : y' ∈ Finset.univ) => (hcross x x' y y').2
    simp_rw [← Finset.mul_sum] at h
    rw [hprod, hq_sum, mul_one] at h; exact h

theorem centered_corr_of_crossLog {α β : Type*} [Fintype α] [Fintype β]
    {q : α → β → ℝ} (hq_nn : ∀ x y, 0 ≤ q x y) (hq_sum : ∑ x : α, ∑ y : β, q x y = 1)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hbd : ∀ x y,
      Real.exp (-lam) * ((∑ y' : β, q x y') * (∑ x' : α, q x' y)) ≤ q x y ∧
      q x y ≤ Real.exp lam * ((∑ y' : β, q x y') * (∑ x' : α, q x' y)))
    {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∑ x : α, (∑ y' : β, q x y') * f x = 0) :
    |∑ x : α, ∑ y : β, q x y * f x * g y| ≤
      (Real.exp lam - 1) * Real.sqrt (∑ x : α, (∑ y' : β, q x y') * (f x) ^ 2) *
        Real.sqrt (∑ y : β, (∑ x' : α, q x' y) * (g y) ^ 2) := by
  let q1 : α → ℝ := fun x => ∑ y' : β, q x y'
  let q2 : β → ℝ := fun y => ∑ x' : α, q x' y
  have hq1_nn : ∀ x, 0 ≤ q1 x := fun x => Finset.sum_nonneg fun y _ => hq_nn x y
  have hq2_nn : ∀ y, 0 ≤ q2 y := fun y => Finset.sum_nonneg fun x _ => hq_nn x y
  have hq1_sum1 : ∑ x : α, q1 x = 1 := hq_sum
  have hq2_sum1 : ∑ y : β, q2 y = 1 := by dsimp only [q2]; rw [Finset.sum_comm]; exact hq_sum
  have hzero : ∑ x : α, ∑ y : β, q1 x * q2 y * f x * g y = 0 := by
    have heq : ∑ x : α, ∑ y : β, q1 x * q2 y * f x * g y =
        (∑ x : α, q1 x * f x) * (∑ y : β, q2 y * g y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [heq, hf0, zero_mul]
  have hdiff : ∑ x : α, ∑ y : β, q x y * f x * g y =
      ∑ x : α, ∑ y : β, (q x y - q1 x * q2 y) * (f x * g y) := by
    have h1 : ∑ x : α, ∑ y : β, (q x y - q1 x * q2 y) * (f x * g y) =
        (∑ x : α, ∑ y : β, q x y * f x * g y) - (∑ x : α, ∑ y : β, q1 x * q2 y * f x * g y) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h1, hzero, sub_zero]
  have hgap : ∀ x y, |q x y - q1 x * q2 y| ≤ (Real.exp lam - 1) * (q1 x * q2 y) := fun x y => by
    have h1 := (hbd x y).1
    have h2 := (hbd x y).2
    have hinv : 1 - Real.exp (-lam) ≤ Real.exp lam - 1 := by
      have hpos := Real.exp_pos lam
      have hmul : Real.exp lam * Real.exp (-lam) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hge1 : 1 ≤ Real.exp lam := Real.one_le_exp hlam
      nlinarith [sq_nonneg (Real.exp lam - 1)]
    rw [abs_le]
    exact ⟨by nlinarith [mul_nonneg (hq1_nn x) (hq2_nn y)], by linarith⟩
  have hsum_abs : |∑ x : α, ∑ y : β, q x y * f x * g y| ≤
      (Real.exp lam - 1) * ((∑ x : α, q1 x * |f x|) * (∑ y : β, q2 y * |g y|)) := by
    have hfact : ∑ x : α, ∑ y : β, q1 x * q2 y * |f x| * |g y| =
        (∑ x : α, q1 x * |f x|) * (∑ y : β, q2 y * |g y|) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [← hfact, hdiff, Finset.mul_sum]
    calc |∑ x : α, ∑ y : β, (q x y - q1 x * q2 y) * (f x * g y)|
        ≤ ∑ x : α, |∑ y : β, (q x y - q1 x * q2 y) * (f x * g y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : α, ∑ y : β, |(q x y - q1 x * q2 y) * (f x * g y)| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : α, (Real.exp lam - 1) * ∑ y : β, q1 x * q2 y * |f x| * |g y| := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_mul]
          calc |q x y - q1 x * q2 y| * (|f x| * |g y|)
              ≤ ((Real.exp lam - 1) * (q1 x * q2 y)) * (|f x| * |g y|) :=
                mul_le_mul_of_nonneg_right (hgap x y) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = (Real.exp lam - 1) * (q1 x * q2 y * |f x| * |g y|) := by ring
  have hcs1 : ∑ x : α, q1 x * |f x| ≤ Real.sqrt (∑ x : α, q1 x * (f x) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
      (fun x => Real.sqrt (q1 x)) (fun x => Real.sqrt (q1 x) * |f x|)
    have hL : ∑ x : α, Real.sqrt (q1 x) * (Real.sqrt (q1 x) * |f x|) = ∑ x : α, q1 x * |f x| :=
      Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, Real.mul_self_sqrt (hq1_nn x)]
    have hR1 : ∑ x : α, (Real.sqrt (q1 x)) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hq1_nn x)]; exact hq1_sum1
    have hR2 : ∑ x : α, (Real.sqrt (q1 x) * |f x|) ^ 2 = ∑ x : α, q1 x * (f x) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hq1_nn x), sq_abs]
    rw [hL, hR1, hR2, one_mul] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hcs2 : ∑ y : β, q2 y * |g y| ≤ Real.sqrt (∑ y : β, q2 y * (g y) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
      (fun y => Real.sqrt (q2 y)) (fun y => Real.sqrt (q2 y) * |g y|)
    have hL : ∑ y : β, Real.sqrt (q2 y) * (Real.sqrt (q2 y) * |g y|) = ∑ y : β, q2 y * |g y| :=
      Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt (hq2_nn y)]
    have hR1 : ∑ y : β, (Real.sqrt (q2 y)) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hq2_nn y)]; exact hq2_sum1
    have hR2 : ∑ y : β, (Real.sqrt (q2 y) * |g y|) ^ 2 = ∑ y : β, q2 y * (g y) ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (hq2_nn y), sq_abs]
    rw [hL, hR1, hR2, one_mul] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hprod_le : (∑ x : α, q1 x * |f x|) * (∑ y : β, q2 y * |g y|) ≤
      Real.sqrt (∑ x : α, q1 x * (f x) ^ 2) * Real.sqrt (∑ y : β, q2 y * (g y) ^ 2) :=
    mul_le_mul hcs1 hcs2 (Finset.sum_nonneg fun y _ => mul_nonneg (hq2_nn y) (abs_nonneg _))
      (Real.sqrt_nonneg _)
  have hexp_nn : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam)
  calc |∑ x : α, ∑ y : β, q x y * f x * g y|
      ≤ (Real.exp lam - 1) * ((∑ x : α, q1 x * |f x|) * (∑ y : β, q2 y * |g y|)) := hsum_abs
    _ ≤ (Real.exp lam - 1) * (Real.sqrt (∑ x : α, q1 x * (f x) ^ 2) * Real.sqrt (∑ y : β, q2 y * (g y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod_le hexp_nn
    _ = (Real.exp lam - 1) * Real.sqrt (∑ x : α, q1 x * (f x) ^ 2) * Real.sqrt (∑ y : β, q2 y * (g y) ^ 2) := by
        ring

theorem fejer_spectral_bound (d : ℕ) (hd : 1 ≤ d) {u : ℝ} (hsin : Real.sin u ≠ 0) :
    (1 - (Real.cos u) ^ 2) * (Real.sin (((2 * d - 1 : ℕ) : ℝ) * u) / (((2 * d - 1 : ℕ) : ℝ) * Real.sin u)) ^ 2 ≤
      1 / (((2 * d - 1 : ℕ) : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < ((2 * d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * d - 1 by omega)
  have h1 : 1 - (Real.cos u) ^ 2 = (Real.sin u) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq u]
  rw [h1, div_pow, mul_pow]
  have heq : (Real.sin u) ^ 2 * ((Real.sin (((2 * d - 1 : ℕ) : ℝ) * u)) ^ 2 /
        (((2 * d - 1 : ℕ) : ℝ) ^ 2 * (Real.sin u) ^ 2)) =
      (Real.sin (((2 * d - 1 : ℕ) : ℝ) * u)) ^ 2 / (((2 * d - 1 : ℕ) : ℝ) ^ 2) := by
    field_simp [hsin, hd_pos.ne']
  rw [heq]
  exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)

theorem clip_error_le_sq_div (x : ℝ) {C : ℝ} (hC : 0 < C) :
    |max (-C) (min C x) - x| ≤ x ^ 2 / (4 * C) := by
  have h1 : |max (-C) (min C x) - x| = max (|x| - C) 0 := by
    by_cases hhi : C ≤ x
    · rw [min_eq_left hhi, max_eq_right (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
    · push Not at hhi
      rw [min_eq_right hhi.le]
      by_cases hlo : x ≤ -C
      · rw [max_eq_left hlo, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          max_eq_left (by linarith)]; ring
      · push Not at hlo
        have habs : |x| ≤ C := abs_le.mpr ⟨hlo.le, hhi.le⟩
        rw [max_eq_right hlo.le, sub_self, abs_zero, max_eq_right (by linarith)]
  rw [h1]
  refine max_le ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have hsq : (|x| - 2 * C) ^ 2 ≥ 0 := sq_nonneg _
  rw [show x ^ 2 = |x| ^ 2 by exact (sq_abs x).symm]
  nlinarith

end YMMassGap.Axis.Walls
