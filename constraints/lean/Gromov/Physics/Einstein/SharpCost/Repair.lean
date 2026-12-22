module

public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Gromov.Physics.Einstein.SharpCost

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def rate (t r : ℝ) : ℝ := r ^ 3 * (|t| + r)

theorem rate_pos (t : ℝ) {r : ℝ} (hr : 0 < r) : 0 < rate t r := by
  unfold rate
  positivity

theorem rate_le_two {t r : ℝ} (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) :
    rate t r ≤ 2 := by
  calc
    _ ≤ (1 : ℝ) ^ 3 * (1 + 1) := by unfold rate; gcongr
    _ = 2 := by norm_num

def blend (t r : ℝ) (T J : Z →L[ℝ] X) : Z →L[ℝ] X :=
  (r ^ 3 * (t ^ 2 + r ^ 2))⁻¹ • (t • T + r • J)

theorem blend_exact {t r : ℝ} (hr : 0 < r)
    (L : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (T J : Z →L[ℝ] X)
    (hT : ∀ z, L (T z) = (r ^ 3 * t) • B z)
    (hJ : ∀ z, L (J z) = (r ^ 4) • B z) (z : Z) :
    L (blend t r T J z) = B z := by
  have hd : 0 < r ^ 3 * (t ^ 2 + r ^ 2) := by positivity
  change L ((r ^ 3 * (t ^ 2 + r ^ 2))⁻¹ • (t • T z + r • J z)) = B z
  rw [map_smul, map_add, map_smul, map_smul, hT, hJ, smul_smul t, smul_smul r,
    ← add_smul, show t * (r ^ 3 * t) + r * r ^ 4 = r ^ 3 * (t ^ 2 + r ^ 2) by ring,
    inv_smul_smul₀ hd.ne']

theorem blend_bound {t r K : ℝ} (hr : 0 < r)
    (T J : Z →L[ℝ] X) (hT : ‖T‖ ≤ K) (hJ : ‖J‖ ≤ K) :
    rate t r * ‖blend t r T J‖ ≤ 2 * K := by
  have hK := (norm_nonneg T).trans hT
  have hd : 0 < r ^ 3 * (t ^ 2 + r ^ 2) := by positivity
  have hsq : (|t| + r) ^ 2 ≤ 2 * (t ^ 2 + r ^ 2) := by
    nlinarith [sq_abs t, sq_nonneg (|t| - r)]
  have hu : ‖t • T + r • J‖ ≤ (|t| + r) * K := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, add_mul]
    gcongr
  rw [blend, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  calc
    _ ≤ rate t r * ((r ^ 3 * (t ^ 2 + r ^ 2))⁻¹ * ((|t| + r) * K)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (rate_pos t hr).le
    _ = (|t| + r) ^ 2 * K / (t ^ 2 + r ^ 2) := by
      unfold rate
      field_simp
    _ ≤ 2 * K := by
      apply (div_le_iff₀ (by positivity : 0 < t ^ 2 + r ^ 2)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hsq hK]

theorem remove_error [CompleteSpace Y] (E : Y →L[ℝ] Y) (he : ‖E‖ ≤ 1 / 2) :
    ∃ U : Y →L[ℝ] Y, (∀ f, U f + E (U f) = f) ∧ ‖U‖ ≤ 2 := by
  have hu : IsUnit (1 + E) := by
    simpa only [sub_neg_eq_add] using
      IsUnit.one_sub_of_norm_lt_one (x := -E) (by rw [norm_neg]; linarith)
  obtain ⟨u, h⟩ := hu
  let U : Y →L[ℝ] Y := ↑u⁻¹
  have hi : (1 + E) * U = 1 := by rw [← h]; exact u.mul_inv
  have hp (f : Y) : U f + E (U f) = f :=
    congrArg (fun (A : Y →L[ℝ] Y) => A f) hi
  refine ⟨U, hp, U.opNorm_le_bound (by norm_num) fun f => ?_⟩
  have ha := norm_sub_le f (E (U f))
  rw [show f - E (U f) = U f from sub_eq_iff_eq_add.mpr (hp f).symm] at ha
  have hb := (E.le_opNorm (U f)).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  linarith

theorem repair [CompleteSpace Y] {t r K : ℝ} (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (L L₀ : X →L[ℝ] Y) (S : Y →L[ℝ] X) (B : Z →L[ℝ] Y) (M : Y →L[ℝ] Z)
    (T J : Z →L[ℝ] X)
    (hflat : ∀ f, L₀ (S f) = f - B (M f))
    (hsmall : ‖L - L₀‖ * ‖S‖ ≤ 1 / 2)
    (hT : ∀ z, L (T z) = (r ^ 3 * t) • B z)
    (hJ : ∀ z, L (J z) = (r ^ 4) • B z)
    (hTb : ‖T‖ ≤ K) (hJb : ‖J‖ ≤ K) :
    ∃ R : Y →L[ℝ] X, (∀ f, L (R f) = f) ∧
      rate t r * ‖R‖ ≤ 4 * (‖S‖ + K * ‖M‖) := by
  let E := (L - L₀).comp S
  have he : ‖E‖ ≤ 1 / 2 := ((L - L₀).opNorm_comp_le S).trans hsmall
  obtain ⟨U, hu, hb⟩ := remove_error E he
  let V := blend t r T J
  have hv := blend_exact hr L B T J hT hJ
  have hvb : rate t r * ‖V‖ ≤ 2 * K := blend_bound hr T J hTb hJb
  refine ⟨(S + V.comp M).comp U, fun f => ?_, ?_⟩
  · change L (S (U f) + blend t r T J (M (U f))) = f
    rw [map_add, hv]
    have hi := hu f
    change U f + (L (S (U f)) - L₀ (S (U f))) = f at hi
    rw [hflat] at hi
    exact Eq.trans (by abel) hi
  · have hd := rate_pos t hr
    have hc : ‖S + V.comp M‖ ≤ ‖S‖ + ‖V‖ * ‖M‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (V.opNorm_comp_le M))
    calc
      _ ≤ rate t r * (‖S + V.comp M‖ * ‖U‖) :=
        mul_le_mul_of_nonneg_left ((S + V.comp M).opNorm_comp_le U) hd.le
      _ ≤ rate t r * ((‖S‖ + ‖V‖ * ‖M‖) * 2) := by gcongr
      _ = 2 * (rate t r * ‖S‖ + rate t r * ‖V‖ * ‖M‖) := by ring
      _ ≤ 2 * (2 * ‖S‖ + 2 * K * ‖M‖) := by
        have := rate_le_two ht hr hr'
        gcongr
      _ = _ := by ring

theorem necessary {t r c A : ℝ} (hr : 0 < r)
    (L : X →L[ℝ] Y) (f : Y) (test : Y →L[ℝ] ℝ)
    (α β : X →L[ℝ] ℝ)
    (hpair : ∀ x, test (L x) = r^2 * α x + r * β x)
    (hα : ‖α‖ ≤ A * r * (|t| + r)) (hβ : ‖β‖ ≤ A * r^2 * (|t| + r))
    (hf : c ≤ |test f|) {x : X} (hx : L x = f) :
    c ≤ 2 * A * rate t r * ‖x‖ := by
  rw [← hx, hpair] at hf
  have ha := (α.le_opNorm x).trans (mul_le_mul_of_nonneg_right hα (norm_nonneg x))
  have hb := (β.le_opNorm x).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg x))
  rw [Real.norm_eq_abs] at ha hb
  refine (hf.trans (abs_add_le _ _)).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hr), abs_of_pos hr]
  calc
    _ ≤ r^2 * (A * r * (|t| + r) * ‖x‖) + r * (A * r^2 * (|t| + r) * ‖x‖) := by gcongr
    _ = _ := by unfold rate; ring

end Gromov.Physics.Einstein.SharpCost
