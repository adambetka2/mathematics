module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section

namespace YMMassGap.ScaleAnomaly.SphereLiouvilleShield

open Real

def sphereWeight (a t : ℝ) : ℝ :=
  1 + a / (Real.cosh t) ^ 2

def shieldNum (x a b : ℝ) : ℝ :=
  4 + 16 * b * x + a * (24 * x + (32 * b - 24) * x ^ 2) + a ^ 2 * (16 * b - 4) * x ^ 3

def sphereShield (x a b : ℝ) : ℝ :=
  shieldNum x a b / (16 * (1 + a * x) ^ 3)

lemma sphereWeight_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < sphereWeight a t := by
  unfold sphereWeight
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  positivity

theorem conformal_cancellation_at_quarter (x a : ℝ) :
    shieldNum x a (1 / 4) = 4 * (1 + x) + 8 * a * x * (3 - 2 * x) := by
  unfold shieldNum
  ring

theorem su2_witten_bound_formula (x a : ℝ) :
    shieldNum x a (5 / 4) = 4 + 20 * x + a * (24 * x + 16 * x ^ 2) + 16 * a ^ 2 * x ^ 3 := by
  unfold shieldNum
  ring

theorem sphere_liouville_bound_iff (b : ℝ) :
    (∀ x : ℝ, 0 < x → x ≤ 1 → ∀ a : ℝ, 0 < a → 0 < sphereShield x a b) ↔ (1 / 4 : ℝ) ≤ b := by
  constructor
  · intro hpos
    by_contra hlt
    push Not at hlt

    have hcoeff : 16 * b - 4 < 0 := by linarith
    set δ : ℝ := 4 - 16 * b
    have hδ : 0 < δ := by dsimp [δ]; linarith

    set a : ℝ := max 1 ((32 * |b| + |4 + 16 * b| + 1) / δ) + 1
    have ha1 : 1 < a := by
      dsimp [a]; linarith [le_max_left (1 : ℝ) ((32 * |b| + |4 + 16 * b| + 1) / δ)]
    have ha_pos : 0 < a := by linarith
    have hshield := hpos 1 zero_lt_one le_rfl a ha_pos
    unfold sphereShield at hshield
    have hden_pos : 0 < 16 * (1 + a * 1) ^ 3 := by positivity
    have hnum_pos : 0 < shieldNum 1 a b := (div_pos_iff_of_pos_right hden_pos).mp hshield
    have hnum_eq : shieldNum 1 a b = -δ * a ^ 2 + 32 * b * a + (4 + 16 * b) := by
      unfold shieldNum; dsimp [δ]; ring
    have ha_ge : (32 * |b| + |4 + 16 * b| + 1) / δ < a := by
      dsimp [a]
      linarith [le_max_right (1 : ℝ) ((32 * |b| + |4 + 16 * b| + 1) / δ)]
    have hδa : 32 * |b| + |4 + 16 * b| + 1 < δ * a := by
      have := (div_lt_iff₀ hδ).mp ha_ge; linarith
    have hb1 : 32 * b * a ≤ 32 * |b| * a := by
      have := le_abs_self b; nlinarith
    have hb2 : 4 + 16 * b ≤ |4 + 16 * b| * a := by
      have h1 := le_abs_self (4 + 16 * b)
      have h2 : |4 + 16 * b| ≤ |4 + 16 * b| * a := by
        nlinarith [abs_nonneg (4 + 16 * b)]
      linarith
    have hneg : shieldNum 1 a b < 0 := by
      rw [hnum_eq]
      have ha_sq : a ≤ a ^ 2 := by nlinarith
      have hda2 : (32 * |b| + |4 + 16 * b| + 1) * a < δ * a ^ 2 := by nlinarith
      have hb_sum : 32 * b * a + (4 + 16 * b) ≤ (32 * |b| + |4 + 16 * b|) * a := by linarith
      nlinarith
    linarith
  · intro hb x hx0 hx1 a ha
    unfold sphereShield
    have hden_pos : 0 < 16 * (1 + a * x) ^ 3 := by positivity
    apply div_pos _ hden_pos
    have hdecomp : shieldNum x a b =
        (4 * (1 + x) + 8 * a * x * (3 - 2 * x)) +
        (b - 1 / 4) * (16 * x + 32 * a * x ^ 2 + 16 * a ^ 2 * x ^ 3) := by
      unfold shieldNum; ring
    rw [hdecomp]
    have hbase : 0 < 4 * (1 + x) + 8 * a * x * (3 - 2 * x) := by
      have h32 : 0 < 3 - 2 * x := by linarith
      positivity
    have hextra : 0 ≤ (b - 1 / 4) * (16 * x + 32 * a * x ^ 2 + 16 * a ^ 2 * x ^ 3) := by
      have h1 : 0 ≤ b - 1 / 4 := by linarith
      have h2 : 0 ≤ 16 * x + 32 * a * x ^ 2 + 16 * a ^ 2 * x ^ 3 := by positivity
      exact mul_nonneg h1 h2
    linarith

theorem su2_witten_vs_u1_contrast :
    (∀ x : ℝ, 0 < x → x ≤ 1 → ∀ a : ℝ, 0 < a → 0 < sphereShield x a (5 / 4)) ∧
    (∀ a : ℝ, 1 < a → sphereShield 1 a 0 = (1 - a ^ 2) / (4 * (1 + a) ^ 3) ∧
      sphereShield 1 a 0 < 0) := by
  constructor
  · exact (sphere_liouville_bound_iff (5 / 4)).mpr (by norm_num)
  · intro a ha
    have heq : sphereShield 1 a 0 = (1 - a ^ 2) / (4 * (1 + a) ^ 3) := by
      unfold sphereShield shieldNum
      have hne : (1 + a) ^ 3 ≠ 0 := by positivity
      field_simp [hne]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

lemma hasDerivAt_sech_sq (t : ℝ) :
    HasDerivAt (fun τ : ℝ => (Real.cosh τ)⁻¹ ^ 2)
      (-2 * Real.sinh t / (Real.cosh t) ^ 3) t := by
  have hc : HasDerivAt Real.cosh (Real.sinh t) t := Real.hasDerivAt_cosh t
  have hinv : HasDerivAt (fun τ => (Real.cosh τ)⁻¹) (-Real.sinh t / (Real.cosh t) ^ 2) t := by
    convert hc.inv (Real.cosh_pos t).ne' using 1
  have hsq : HasDerivAt (fun τ => (Real.cosh τ)⁻¹ ^ 2)
      (2 * (Real.cosh t)⁻¹ * (-Real.sinh t / (Real.cosh t) ^ 2)) t := by
    convert hinv.mul hinv using 1
    · ext τ; simp [sq]
    · ring
  convert hsq using 1
  have hc_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp [hc_ne]

theorem sphere_liouville_pointwise_identity {a b t v' : ℝ} (ha : 0 < a) {v ξ : ℝ → ℝ}
    (hξ : HasDerivAt ξ (Real.sqrt (sphereWeight a t)) t)
    (hv : HasDerivAt v v' (ξ t)) :
    ∃ u' B' : ℝ,
      HasDerivAt (fun τ => (sphereWeight a τ) ^ (-(1 / 4 : ℝ)) * v (ξ τ)) u' t ∧
      HasDerivAt (fun τ => (a * Real.sinh τ /
        (2 * (Real.cosh τ) ^ 3 * (sphereWeight a τ) ^ ((3 : ℝ) / 2))) * (v (ξ τ)) ^ 2) B' t ∧
      u' ^ 2 + (1 / 4 + b / (Real.cosh t) ^ 2) * ((sphereWeight a t) ^ (-(1 / 4 : ℝ)) * v (ξ t)) ^ 2 =
        Real.sqrt (sphereWeight a t) * v' ^ 2 +
          Real.sqrt (sphereWeight a t) * sphereShield (1 / (Real.cosh t) ^ 2) a b * (v (ξ t)) ^ 2 + B' := by
  have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hw_pos : 0 < sphereWeight a t := sphereWeight_pos ha t
  have hsech := hasDerivAt_sech_sq t
  have hw_d : HasDerivAt (sphereWeight a) (-2 * a * Real.sinh t / (Real.cosh t) ^ 3) t := by
    have h1 := (hsech.const_mul a).const_add (1 : ℝ)
    unfold sphereWeight
    convert h1 using 1
    · ext τ; simp [div_eq_mul_inv]
    · ring
  have hamp_d : HasDerivAt (fun τ => (sphereWeight a τ) ^ (-(1 / 4 : ℝ)))
      ((1 / 2 : ℝ) * a * Real.sinh t / (Real.cosh t) ^ 3 * (sphereWeight a t) ^ (-(5 / 4 : ℝ))) t := by
    convert hw_d.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hw_pos.ne') using 1
    have hexp : -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) := by norm_num
    rw [hexp]; ring
  have hvξ : HasDerivAt (fun τ => v (ξ τ)) (v' * Real.sqrt (sphereWeight a t)) t :=
    hv.comp t hξ
  have hu := hamp_d.mul hvξ

  have hnum_d : HasDerivAt (fun τ => a * Real.sinh τ) (a * Real.cosh t) t :=
    (Real.hasDerivAt_sinh t).const_mul a
  have hc3_d : HasDerivAt (fun τ => (Real.cosh τ) ^ 3) (3 * (Real.cosh t) ^ 2 * Real.sinh t) t := by
    have h1 := (Real.hasDerivAt_cosh t).mul ((Real.hasDerivAt_cosh t).mul (Real.hasDerivAt_cosh t))
    convert h1 using 1
    · ext τ; simp only [Pi.mul_apply]; ring
    · simp only [Pi.mul_apply]; ring
  have hw32_d : HasDerivAt (fun τ => (sphereWeight a τ) ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * (sphereWeight a t) ^ ((1 : ℝ) / 2) *
        (-2 * a * Real.sinh t / (Real.cosh t) ^ 3)) t := by
    convert hw_d.rpow_const (p := (3 : ℝ) / 2) (Or.inl hw_pos.ne') using 1
    have hexp : (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 := by norm_num
    rw [hexp]; ring
  have hden_d : HasDerivAt (fun τ => 2 * (Real.cosh τ) ^ 3 * (sphereWeight a τ) ^ ((3 : ℝ) / 2))
      (2 * (3 * (Real.cosh t) ^ 2 * Real.sinh t) * (sphereWeight a t) ^ ((3 : ℝ) / 2) +
        2 * (Real.cosh t) ^ 3 * (((3 : ℝ) / 2) * (sphereWeight a t) ^ ((1 : ℝ) / 2) *
          (-2 * a * Real.sinh t / (Real.cosh t) ^ 3))) t := by
    have h2c := hc3_d.const_mul (2 : ℝ)
    convert h2c.mul hw32_d using 1
  have hden_ne : 2 * (Real.cosh t) ^ 3 * (sphereWeight a t) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  have hcoeff_d := hnum_d.div hden_d hden_ne
  have hv2 : HasDerivAt (fun τ => (v (ξ τ)) ^ 2)
      (2 * v (ξ t) * (v' * Real.sqrt (sphereWeight a t))) t := by
    convert hvξ.mul hvξ using 1
    · ext τ; simp [sq]
    · ring
  have hB := hcoeff_d.mul hv2
  refine ⟨_, _, hu, hB, ?_⟩

  set c : ℝ := Real.cosh t
  set s : ℝ := Real.sinh t
  set w : ℝ := sphereWeight a t
  set V : ℝ := v (ξ t)
  set r : ℝ := w ^ ((1 : ℝ) / 4)
  have hrp : 0 < r := Real.rpow_pos_of_pos hw_pos _
  have hr4 : r ^ 4 = w := by
    dsimp [r]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hw_pos.le]; norm_num
  have hsqrt : Real.sqrt w = r ^ 2 := by
    rw [Real.sqrt_eq_rpow]
    dsimp [r]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hw_pos.le]; norm_num
  have hr_neg1 : w ^ (-(1 / 4 : ℝ)) = r⁻¹ := by
    dsimp [r]; rw [Real.rpow_neg hw_pos.le]
  have hr_neg5 : w ^ (-(5 / 4 : ℝ)) = (r ^ 5)⁻¹ := by
    dsimp [r]; rw [Real.rpow_neg hw_pos.le, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hw_pos.le]; norm_num
  have hr_half : w ^ ((1 : ℝ) / 2) = r ^ 2 := by
    dsimp [r]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hw_pos.le]; norm_num
  have hr_32 : w ^ ((3 : ℝ) / 2) = r ^ 6 := by
    dsimp [r]; rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hw_pos.le]; norm_num
  have hcs : s ^ 2 = c ^ 2 - 1 := by
    have h := Real.cosh_sq_sub_sinh_sq t
    dsimp [c, s]; linarith
  have hw_def : w = 1 + a / c ^ 2 := rfl
  have ha_eq : a = c ^ 2 * (r ^ 4 - 1) := by
    have h1 : r ^ 4 = 1 + a / c ^ 2 := hr4.trans hw_def
    field_simp [hc_pos.ne'] at h1 ⊢
    linarith
  unfold sphereShield shieldNum
  simp only [Pi.div_apply]
  rw [hr_neg1, hr_neg5, hr_half, hr_32, hsqrt]
  have h1ax : 1 + a * (1 / c ^ 2) = r ^ 4 := by
    rw [ha_eq]; field_simp [hc_pos.ne']; ring
  rw [h1ax]
  field_simp [hrp.ne', hc_pos.ne']
  rw [ha_eq]
  ring_nf
  rw [hcs]
  ring

end YMMassGap.ScaleAnomaly.SphereLiouvilleShield
