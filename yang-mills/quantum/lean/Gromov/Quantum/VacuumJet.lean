module

public import Gromov.Quantum.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped RealInnerProductSpace
open Gromov.Quantum.Transfer YMMassGap

namespace Gromov.Quantum.VacuumJet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H} {Ω x y : H} {s : ℝ}

def form (T : H →L[ℝ] H) (x y : H) : ℝ := ⟪x, y - T y⟫

theorem swap (B : Block T Ω) (x y : H) : form T x y = form T y x := by
  unfold form
  rw [inner_sub_right, inner_sub_right, ← B.symm, real_inner_comm x y,
    real_inner_comm (T x) y]

theorem nonneg (B : Block T Ω) (x : H) : 0 ≤ form T x x := by
  rw [form, inner_sub_right, real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (B.upper x)

theorem scale (T : H →L[ℝ] H) (a : ℝ) (x : H) :
    form T (a • x) (a • x) = a^2 * form T x x := by
  unfold form
  rw [map_smul, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
  ring

theorem expand (B : Block T Ω) (x y : H) (a : ℝ) :
    form T (x + a • y) (x + a • y) =
      form T x x + 2 * a * form T x y + a^2 * form T y y := by
  have t := swap B x y
  unfold form at *
  rw [map_add, map_smul, add_sub_add_comm, ← smul_sub]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [t]
  ring

theorem vacuum (B : Block T Ω) (x : H) (a : ℝ) :
    form T (Ω + a • x) (Ω + a • x) = a^2 * form T x x := by
  rw [expand B, swap B Ω x]
  simp [form, B.fixed]

def jet (T : H →L[ℝ] H) (x h : H) : ℝ × ℝ :=
  (2 * ⟪x,h⟫, 2 * form T x h)

def residual (T : H →L[ℝ] H) (x : H) : H :=
  (x - T x) - form T x x • x

theorem residual_orth (T : H →L[ℝ] H) (hx : ‖x‖ = 1) : ⟪x,residual T x⟫ = 0 := by
  rw [residual, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
  simp [form]

theorem residual_centered (B : Block T Ω) (h : ⟪x,Ω⟫ = 0) : ⟪residual T x,Ω⟫ = 0 := by
  simp [residual, inner_sub_left, real_inner_smul_left, B.symm, B.fixed, h]

theorem resolve (B : Block T Ω) (x h : H) :
    form T x h = form T x x * ⟪x,h⟫ + ⟪residual T x,h⟫ := by
  rw [residual, inner_sub_left, real_inner_smul_left, real_inner_comm h (x - T x)]
  have e : ⟪h, x - T x⟫ = form T x h := swap B h x
  rw [e]
  ring

def lift (T : H →L[ℝ] H) (x : H) (a b : ℝ) : H :=
  (a / 2) • x + ((b - form T x x * a) / (2 * ‖residual T x‖^2)) • residual T x

theorem right_inverse (B : Block T Ω) (ho : ⟪x,Ω⟫ = 0) (hx : ‖x‖ = 1)
    (hr : residual T x ≠ 0) (a b : ℝ) :
    ⟪lift T x a b,Ω⟫ = 0 ∧ jet T x (lift T x a b) = (a,b) := by
  have h := residual_orth T hx
  have hh : ⟪residual T x,x⟫ = 0 := (real_inner_comm _ _).trans h
  have hp := norm_pos_iff.mpr hr
  constructor
  · simp [lift, inner_add_left, real_inner_smul_left, ho, residual_centered B ho]
  · rw [jet, resolve B x (lift T x a b)]
    simp only [lift, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h,
      hh, hx, Prod.mk.injEq]
    constructor <;> field_simp <;> ring

theorem regular_iff (B : Block T Ω) (ho : ⟪x,Ω⟫ = 0) (hx : ‖x‖ = 1) :
    (∀ a b : ℝ, ∃ h : H, ⟪h,Ω⟫ = 0 ∧ jet T x h = (a,b)) ↔ residual T x ≠ 0 := by
  refine ⟨fun h hr => ?_, fun hr a b => ⟨_,right_inverse B ho hx hr a b⟩⟩
  obtain ⟨z,_,he⟩ := h 0 1
  rw [jet, resolve B x z, hr, inner_zero_left, Prod.mk.injEq] at he
  rcases he with ⟨h0,h1⟩
  rw [show ⟪x,z⟫ = 0 by linarith] at h1
  norm_num at h1

theorem least_norm (B : Block T Ω) {h : H} {a b : ℝ} (hj : jet T x h = (a,b)) :
    |b - form T x x * a| ≤ 2 * ‖residual T x‖ * ‖h‖ := by
  rw [jet, Prod.mk.injEq] at hj
  rw [← hj.1, ← hj.2, resolve B x h,
    show 2 * (form T x x * ⟪x,h⟫ + ⟪residual T x,h⟫) - form T x x * (2 * ⟪x,h⟫) =
      2 * ⟪residual T x,h⟫ by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

theorem fixed_length_price (T : H →L[ℝ] H) (hr : residual T x ≠ 0) (b : ℝ) :
    ‖lift T x 0 b‖ = |b| / (2 * ‖residual T x‖) := by
  have hp := norm_pos_iff.mpr hr
  rw [lift, zero_div, zero_smul, zero_add, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos (by positivity : 0 < 2 * ‖residual T x‖^2)]
  field_simp

def Ratio (T : H →L[ℝ] H) (Ω : H) (s : ℝ) : Prop :=
  ∀ x y : H, ⟪x,Ω⟫ = 0 → ⟪y,Ω⟫ = 0 → ‖x‖ = ‖y‖ →
    s^2 * form T y y ≤ form T x x

def Angle (T : H →L[ℝ] H) (Ω : H) (s : ℝ) : Prop :=
  ∀ x y : H, ⟪x,Ω⟫ = 0 → ⟪y,Ω⟫ = 0 → ‖x‖ = ‖y‖ →
    2 * s * form T x y ≤ (1+s^2) * form T x x

def Slope (T : H →L[ℝ] H) (Ω : H) (s : ℝ) : Prop :=
  ∀ x y : H, ⟪x,Ω⟫ = 0 → ⟪y,Ω⟫ = 0 → ‖x‖ = ‖y‖ → ⟪x,y⟫ = 0 →
    2 * s * form T x y ≤ (1-s^2) * form T x x

private theorem mix (B : Block T Ω) (x y : H) (s : ℝ) :
    form T (x - s • y) (x - s • y) - s^2 * form T (y - s • x) (y - s • x) =
    (1-s^2) * ((1+s^2) * form T x x - 2*s*form T x y) := by
  simp only [sub_eq_add_neg, ← neg_smul, expand B]
  rw [swap B y x]
  ring

private theorem equal_mix (h : ‖x‖ = ‖y‖) (s : ℝ) :
    ‖x - s • y‖ = ‖y - s • x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm x y, norm_smul, norm_smul, h]

theorem angle_iff_ratio (B : Block T Ω) (hs : 0 < s) (hu : s < 1) :
    Angle T Ω s ↔ Ratio T Ω s := by
  have hp : 0 < 1-s^2 := by nlinarith
  constructor
  · intro hm x y hx hy he
    let u := x - (-s) • y
    let v := y - (-s) • x
    have ha := hm u v (by simp [u, inner_add_left, real_inner_smul_left,hx,hy])
      (by simp [v, inner_add_left, real_inner_smul_left,hx,hy]) (equal_mix he (-s))
    have hh := mul_nonneg hp.le (sub_nonneg.mpr ha)
    rw [← mix B, show u - s • v = (1-s^2) • x by unfold u v; module,
      show v - s • u = (1-s^2) • y by unfold u v; module, scale, scale] at hh
    apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_right _ (pow_pos hp 2)
    linarith only [hh]
  · intro hm x y hx hy he
    have ha := hm (x - s • y) (y - s • x)
      (by simp [inner_sub_left, real_inner_smul_left, hx,hy])
      (by simp [inner_sub_left, real_inner_smul_left, hx,hy]) (equal_mix he s)
    have hh := sub_nonneg.mpr ha
    rw [mix B] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hp)

private theorem circle {a b : ℝ} (h : a^2 + b^2 = 1) (s : ℝ) :
    2*s*a + (1-s^2)*b ≤ 1+s^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(1+s^2) by positivity)
  linarith only [sq_nonneg (2*s - a*(1+s^2)), sq_nonneg (1-s^2-b*(1+s^2)),
    congrArg (fun r : ℝ => r*(1+s^2)^2) h]

private theorem ortho_bound (h : Slope T Ω s) (hx : ⟪x,Ω⟫ = 0)
    (hy : ⟪y,Ω⟫ = 0) (ho : ⟪x,y⟫ = 0) {b : ℝ} (hb : 0 ≤ b) (he : ‖y‖ = b * ‖x‖) :
    2*s*form T x y ≤ (1-s^2)*b*form T x x := by
  rcases hb.eq_or_lt with h0 | hp
  · have e : y = 0 := norm_eq_zero.mp (by rw [he, ← h0, zero_mul])
    simp [e, ← h0, form]
  have hy' : ⟪b⁻¹ • y,Ω⟫ = 0 := by rw [real_inner_smul_left, hy, mul_zero]
  have he' : ‖x‖ = ‖b⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he, inv_mul_cancel_left₀ hp.ne']
  have hh := h x (b⁻¹ • y) hx hy' he' (by simp [real_inner_smul_right, ho])
  rw [show form T x (b⁻¹ • y) = b⁻¹ * form T x y by
    rw [form, form, map_smul, ← smul_sub, real_inner_smul_right]] at hh
  rw [← mul_assoc, mul_comm (2*s), mul_assoc, inv_mul_le_iff₀ hp] at hh
  linarith only [hh]

theorem slope_iff_angle (B : Block T Ω) (hs : 0 < s) (hu : s < 1) :
    Slope T Ω s ↔ Angle T Ω s := by
  constructor
  · intro h x y hx hy he
    by_cases hz : x = 0
    · simp [hz, form]
    have hn := norm_pos_iff.mpr hz
    let a := ⟪x,y⟫ / ‖x‖^2
    let z := y - a • x
    let b := ‖z‖ / ‖x‖
    have ho : ⟪x,z⟫ = 0 := by
      rw [show z = _ from rfl, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, show a = _ from rfl, div_mul_cancel₀ _ (by positivity),
        sub_self]
    have hez : ‖z‖ = b*‖x‖ := (div_mul_cancel₀ _ hn.ne').symm
    have hunit : a^2+b^2 = 1 := by
      have hh := congrArg (fun r : H => ‖r‖^2)
        (show a • x + z = y by unfold z; abel)
      rw [norm_add_sq_real, real_inner_smul_left, ho, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, hez, ← he] at hh
      apply mul_right_cancel₀ (show ‖x‖^2 ≠ 0 by positivity)
      linarith only [hh]
    have h1 := ortho_bound h hx
      (show ⟪z,Ω⟫ = 0 by simp [z, inner_sub_left, real_inner_smul_left, hx, hy])
      ho (by unfold b; positivity) hez
    have h2 := mul_le_mul_of_nonneg_right (circle hunit s) (nonneg B x)
    have h3 : form T x z = form T x y - a*form T x x := by
      unfold form z
      rw [map_sub, map_smul, sub_sub_sub_comm, ← smul_sub, inner_sub_right,
        real_inner_smul_right]
    rw [h3] at h1
    linarith only [h1,h2]
  · intro h x y hx hy he ho
    let a := 1+s^2
    let b := 1-s^2
    have ha : 0 < a := by unfold a; positivity
    have hb : 0 < b := by unfold b; nlinarith
    have he' : ‖a • x‖ = ‖(2*s) • x + b • y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, real_inner_smul_left,
        real_inner_smul_right, ho, norm_smul, norm_smul, norm_smul, ← he]
      simp only [Real.norm_eq_abs, mul_pow, sq_abs]
      unfold a b
      ring
    have hh := h _ _ (by rw [real_inner_smul_left,hx,mul_zero])
      (by simp [inner_add_left, real_inner_smul_left, hx, hy]) he'
    have h1 : form T (a • x) ((2*s) • x + b • y) =
        a * (2*s*form T x x + b*form T x y) := by
      unfold form
      rw [map_add, map_smul, map_smul, add_sub_add_comm, ← smul_sub, ← smul_sub,
        real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [h1, scale] at hh
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    unfold a b at *
    linarith only [hh]

theorem slope_iff_ratio (B : Block T Ω) (hs : 0 < s) (hu : s < 1) :
    Slope T Ω s ↔ Ratio T Ω s :=
  (slope_iff_angle B hs hu).trans (angle_iff_ratio B hs hu)

theorem floor_of_slope (B : Block T Ω) (hs : 0 < s) (hu : s < 1)
    (h : Slope T Ω s) (hy : ⟪y,Ω⟫ = 0) (hn : ‖y‖ = 1) :
    Coercive T Ω (s^2 * form T y y) := by
  intro x hx
  have hh := (slope_iff_ratio B hs hu).mp h x (‖x‖ • y) hx
    (by simp [real_inner_smul_left, hy])
    (by rw [norm_smul, hn, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_one])
  rw [scale] at hh
  change _ ≤ form T x x
  linarith only [hh]

theorem slope_of_floor (B : Block T Ω) (hs : 0 < s) (hu : s < 1)
    (h : Coercive T Ω (s^2)) : Slope T Ω s := by
  apply (slope_iff_ratio B hs hu).mpr
  intro x y hx _ he
  have h1 := h x hx
  have h2 : form T y y ≤ ‖x‖^2 := by
    rw [form, inner_sub_right, real_inner_self_eq_norm_sq, he]
    exact sub_le_self _ (B.pos y)
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg s)).trans h1

theorem continuum (S : ContinuousOSSystem) {τ m : ℝ} (hτ : 0 < τ) (hm : 0 < m)
    (hs : 0 < s) (hu : s < 1)
    (h : Slope (osContSemigroup S τ) (osContVac S) s)
    {v : OSContHilbert S} (hv : ⟪v,osContVac S⟫ = 0) (hn : ‖v‖ = 1)
    (bound : 1 - Real.exp (-m*τ) ≤ s^2 * form (osContSemigroup S τ) v v) :
    HasContinuousGap (osContSemigroup S) (osContVac S) m := by
  apply (continuous_iff_block S hm hτ).mpr
  intro x hx
  exact (mul_le_mul_of_nonneg_right bound (sq_nonneg _)).trans
    (floor_of_slope (blockCont S hτ.le) hs hu h hv hn x hx)

theorem wilson {β : ℝ} (hβ : 0 < β ∧ β < 1/72)
    (hs : 0 < s) (hu : s < 1) (h : s^2 ≤ 1 - 72*β) :
    Slope (osTransfer (wilson4DInfiniteOS β hβ)) (osVac (wilson4DInfiniteOS β hβ)) s := by
  obtain ⟨hg,hm⟩ := wilson4D_transfer_gap_below_one_seventy_second hβ
  have hd := (gap_iff_coercive (blockOS _) hm).mp hg
  rw [neg_neg, Real.exp_log (by linarith : 0 < 72*β)] at hd
  apply slope_of_floor (blockOS _) hs hu
  intro x hx
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (hd x hx)

theorem wilson_sharp {β : ℝ} (hβ : 0 < β ∧ β < 1/72)
    (hs : 0 < s) (hu : s < 1) (h : s^2 ≤ 1 - 18*β) :
    Slope (osTransfer (wilson4DInfiniteOS β hβ)) (osVac (wilson4DInfiniteOS β hβ)) s := by
  obtain ⟨hg, hm⟩ := YMMassGap.Slab.wilson_gap hβ
  have hd := (gap_iff_coercive (blockOS _) hm).mp hg
  rw [neg_neg, Real.exp_log (by linarith : 0 < 18 * β)] at hd
  apply slope_of_floor (blockOS _) hs hu
  intro x hx
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (hd x hx)

open Filter Topology

theorem cylinder {g2 L τ : ℝ} (hg : 0 < g2) (hL : 0 < L) (ht : 0 < τ)
    (hs : 0 < s) (hu : s < 1) :
    Slope (osContSemigroup (ym2DCylinderOS g2 L hg hL) τ)
      (osContVac (ym2DCylinderOS g2 L hg hL)) s ↔
      s^2 ≤ 1 - Real.exp (-((3/8 : ℝ)*g2*L)*τ) := by
  let S := ym2DCylinderOS g2 L hg hL
  let u := fun n : ℕ => osContEmbed S (Finsupp.single n 1)
  have B := blockCont S ht.le
  constructor
  · intro h
    obtain ⟨orth,eig⟩ := ym2d_su2_excited_spectrum hg hL
    have hc (n : ℕ) (hn : 0 < n) : ⟪u n,osContVac S⟫ = 0 := by
      simpa [u,osContVac,S,ym2DCylinderOS,ym2DVac,hn.ne'] using orth n 0
    have hi (n : ℕ) : ⟪u n,u n⟫ = 1 := by simpa [u] using orth n n
    have he (n : ℕ) : ‖u 1‖ = ‖u n‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hi, hi]
    have hf (n : ℕ) : form (osContSemigroup S τ) (u n) (u n) =
        1 - Real.exp (-((g2/2)*su2Casimir n*L*τ)) := by
      have hh : osContSemigroup S τ (u n) =
          Real.exp (-(g2/2)*su2Casimir n*L*τ) • u n := eig n ht.le
      rw [form, inner_sub_right, hh, real_inner_smul_right, hi, mul_one]
      simp only [neg_mul]
    have hcLim : Tendsto (fun n : ℕ => su2Casimir n) atTop atTop := by
      apply tendsto_atTop_mono _ ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        (by norm_num : (0:ℝ) < 1/2))
      intro n
      simp only [su2Casimir]
      nlinarith
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((hcLim.const_mul_atTop (by positivity : 0 < g2 / 2)).atTop_mul_const hL).atTop_mul_const ht)
    have hl := (tendsto_const_nhds (x := s^2)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub hh)
    rw [sub_zero, mul_one] at hl
    apply le_of_tendsto hl
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hr := (slope_iff_ratio B hs hu).mp h _ _ (hc 1 (by decide)) (hc n hn) (he n)
    rw [hf, hf, su2Casimir_one,
      show -((g2/2)*(3/4)*L*τ) = -((3/8)*g2*L)*τ by ring] at hr
    exact hr
  · intro h
    have hr := (continuous_iff_block S (by positivity : 0 < (3/8:ℝ)*g2*L) ht).mp
      (ym2d_su2_exact_mass_gap hg hL)
    apply slope_of_floor B hs hu
    intro x hx
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (hr x hx)

end Gromov.Quantum.VacuumJet
