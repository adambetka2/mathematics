module

public import Gromov.Physics.Einstein.SharpCost.Nonlinear

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Gromov.Physics.Einstein.SharpCost

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Obstruction (t r A : ℝ) (L : X →L[ℝ] Y) (f : Y) where
  test : Y →L[ℝ] ℝ
  metric : X →L[ℝ] ℝ
  second : X →L[ℝ] ℝ
  norm_test : ‖test‖ ≤ A
  detects : 1 ≤ |test f|
  pairing : ∀ x, test (L x) = r^2 * metric x + r * second x
  norm_metric : ‖metric‖ ≤ A * r * (|t| + r)
  norm_second : ‖second‖ ≤ A * r^2 * (|t| + r)

theorem nonlinear_necessary {t r A ε : ℝ} (ht : |t| ≤ 1) (hr : 0 < r)
    (hr' : r ≤ 1) (ha : 1 ≤ A)
    {L : X →L[ℝ] Y} {f : Y} (o : Obstruction t r A L f)
    {Q : X → Y} (hq : ∀ x, Real.sqrt r * ‖x‖ ≤ 1 → ‖Q x‖ ≤ A * Real.sqrt r * ‖x‖^2)
    (he : 0 ≤ ε) (hs : Real.sqrt r * ε ≤ (rate t r)^2)
    {x : X} (hx : L x + Q x = ε • f) :
    ε ≤ (2 * A + A^2) * rate t r * ‖x‖ := by
  have hd := rate_pos t hr
  have hn := Real.sqrt_pos.mpr hr
  have hA : 0 < A := by linarith
  by_cases hb : Real.sqrt r * ‖x‖ ≤ rate t r / 2
  · have hsmall : Real.sqrt r * ‖x‖ ≤ 1 := by linarith only [hb, rate_le_two ht hr hr']
    have hlin := necessary (c := |o.test (L x)|) hr L (L x) o.test o.metric o.second
      o.pairing o.norm_metric o.norm_second le_rfl (x := x) rfl
    have hu : |o.test (Q x)| ≤ A^2 * rate t r * ‖x‖ := by
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ‖o.test‖ * ‖Q x‖ := o.test.le_opNorm _
        _ ≤ A * (A * Real.sqrt r * ‖x‖^2) := by
          exact mul_le_mul o.norm_test (hq x hsmall) (norm_nonneg _) hA.le
        _ = A^2 * (Real.sqrt r * ‖x‖) * ‖x‖ := by ring
        _ ≤ _ := by
          have : Real.sqrt r * ‖x‖ ≤ rate t r := by linarith only [hb, hd]
          gcongr
    have hv : ε ≤ |o.test (L x) + o.test (Q x)| := by
      rw [← map_add, hx, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg he]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left o.detects he
    linarith only [hv.trans (abs_add_le _ _), hu, hlin]
  · have hc : ε ≤ 2 * rate t r * ‖x‖ := by
      apply le_of_mul_le_mul_left _ hn
      nlinarith only [hs, mul_le_mul_of_nonneg_right (le_of_not_ge hb) hd.le]
    have : 2 ≤ 2 * A + A^2 := by linarith [sq_nonneg A]
    exact hc.trans (by gcongr)

def CostBounds (t r A D : ℝ) (F : X → Y) (f : Y) : Prop :=
  ‖f‖ = 1 ∧
  ∀ ε : ℝ, 0 ≤ ε → 8 * A * Real.sqrt r * D^2 * ε ≤ (rate t r)^2 →
    (∀ y : Y, ‖y‖ ≤ ε → ∃ x, F x = y ∧ rate t r * ‖x‖ ≤ 2 * D * ‖y‖) ∧
    (∀ x, F x = ε • f → ε ≤ (2 * A + A^2) * rate t r * ‖x‖)

theorem cost_of_modes [CompleteSpace X] [CompleteSpace Y]
    {t r A D K : ℝ} (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hA : 1 ≤ A) (hD : 1 ≤ D)
    (L L₀ : X →L[ℝ] Y) (S : Y →L[ℝ] X) (B : Z →L[ℝ] Y) (M : Y →L[ℝ] Z)
    (T J : Z →L[ℝ] X)
    (hflat : ∀ y, L₀ (S y) = y - B (M y))
    (hsmall : ‖L - L₀‖ * ‖S‖ ≤ 1 / 2)
    (hT : ∀ z, L (T z) = (r ^ 3 * t) • B z)
    (hJ : ∀ z, L (J z) = (r ^ 4) • B z)
    (hTb : ‖T‖ ≤ K) (hJb : ‖J‖ ≤ K)
    (hD' : 4 * (‖S‖ + K * ‖M‖) ≤ D)
    (Q : X → Y) (h0 : Q 0 = 0)
    (hq : ∀ x y, Real.sqrt r * ‖x‖ ≤ 1 → Real.sqrt r * ‖y‖ ≤ 1 →
      ‖Q x - Q y‖ ≤ A * Real.sqrt r * (‖x‖ + ‖y‖) * ‖x - y‖)
    (f : Y) (hf : ‖f‖ = 1) (o : Obstruction t r A L f) :
    CostBounds t r A D (fun x => L x + Q x) f := by
  obtain ⟨R, hi, hb⟩ := repair ht hr hr' L L₀ S B M T J hflat hsmall hT hJ hTb hJb
  refine ⟨hf, fun ε he hs => ⟨fun y hy => ?_, fun x hx => ?_⟩⟩
  · have ha : 0 < A := by linarith
    have hsize := (mul_le_mul_of_nonneg_left hy
      (by positivity : 0 ≤ 8 * A * Real.sqrt r * D^2)).trans hs
    obtain ⟨u, hu, hn, _⟩ :=
      nonlinear_repair ht hr hr' hD hA L R Q y hi (hb.trans hD') h0 hq hsize
    exact ⟨u, hu, hn⟩
  · have hq' (u : X) (hu : Real.sqrt r * ‖u‖ ≤ 1) : ‖Q u‖ ≤ A * Real.sqrt r * ‖u‖^2 := by
      have hh := hq u 0 hu (by simp)
      rw [h0, sub_zero, norm_zero, add_zero, sub_zero, mul_assoc (A * Real.sqrt r), ← sq] at hh
      exact hh
    have hs' : Real.sqrt r * ε ≤ (rate t r)^2 := by
      have hk : 1 ≤ 8 * A * D^2 :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hD)
      have hi' := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ Real.sqrt r * ε)
      linarith only [hi', hs]
    exact nonlinear_necessary ht hr hr' hA o hq' he hs' hx

theorem scalar_fold {t r : ℝ} (x : ℝ) :
    4 * Real.sqrt r * (rate t r * x - Real.sqrt r * x ^ 2) ≤ (rate t r)^2 := by
  nlinarith only [sq_nonneg (rate t r - 2 * Real.sqrt r * x)]

end Gromov.Physics.Einstein.SharpCost
