module

public import MassGap.Bending.Spin.Newton
public import MassGap.Bending.Spin.Fusion

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.Bending.YM.Gap
open Newton
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def drift (M : X →ₗ[ℝ] Y →ₗ[ℝ] Y) (x : X) (y : Y) := y - (2:ℝ) • M x y

theorem certified (M : X →ₗ[ℝ] Y →ₗ[ℝ] Y) (P : Y →ₗ[ℝ] Y) (w z : X)
    {e c d R lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (defect : ∀ y, ‖y-P (drift M w y)‖ ≤ e*‖y‖)
    (quad : ∀ x y, ‖P (M x y)‖ ≤ c*‖x‖*‖y‖)
    (close : ‖z-w‖ ≤ R)
    {f y : Y} (hy : y ≠ 0) (form : ‖P f‖ ≤ d*‖y‖)
    (eig : drift M z y = lam • f) :
    1-e-2*c*R ≤ lam*d := by
  have he : y = (y-P (drift M w y)) + (2:ℝ) • P (M (z-w) y) + lam • P f := by
    rw [← map_smul P lam f,← eig]
    simp only [drift,map_sub,map_smul,LinearMap.sub_apply,smul_sub]
    abel
  have ht := norm_add_le (y-P (drift M w y)+(2:ℝ) • P (M (z-w) y)) (lam • P f)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam] at ht
  have hr := norm_add_le (y-P (drift M w y)) ((2:ℝ) • P (M (z-w) y))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hr
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
  linarith only [ht,hr,defect y,quad (z-w) y,
    mul_le_mul_of_nonneg_left close (by positivity : 0 ≤ c*‖y‖),
    mul_le_mul_of_nonneg_left form hlam]

theorem direct (M : X →ₗ[ℝ] Y →ₗ[ℝ] Y) {c R lam G : ℝ} (z : X)
    (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hG : 0 < G)
    (quad : ∀ x y, ‖M x y‖ ≤ c*‖x‖*‖y‖)
    (close : ‖z‖ ≤ R)
    {f y : Y} (hy : y ≠ 0) (form : G*‖f‖ ≤ ‖y‖)
    (eig : drift M z y = lam • f) :
    G*(1-2*c*R) ≤ lam := by
  have hh : ‖f‖ ≤ 1/G*‖y‖ := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hG,mul_comm]
    exact form
  have h := certified M LinearMap.id 0 z (e:=0) hc hlam
    (by intro y; simp [drift]) quad (by simpa using close) hy hh eig
  rw [sub_zero,← mul_div_assoc,mul_one,le_div_iff₀ hG,mul_comm] at h
  exact h

variable [CompleteSpace X]

theorem start (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (v : X) {c R r : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hv : ‖v‖ ≤ r)
    (quad : ∀ x y, ‖B x y‖ ≤ c*‖x‖*‖y‖)
    (fits : r+c*R^2 ≤ R) (ct : 2*c*R < 1) :
    ∃ z, ‖z‖ ≤ R ∧ v+B z z = z := by
  have h := solve B LinearMap.id v 0 (e:=0) (r:=r) hc le_rfl hR
    (fun _ _ h => h) (by simpa [Newton.residual] using hv) (by intro x; simp [linear]) quad
    (by simpa using fits) (by simpa using ct)
  simpa using h

def root (b : ℝ) := Real.sqrt (1-16*b/3)
def rad (b : ℝ) := 3/2*(1-root b)

theorem radius {b : ℝ} (hb : 0 ≤ b) (hs : b < 3/16) :
    0 ≤ rad b ∧ 4*b+1/3*rad b^2 = rad b ∧ 2*(1/3)*rad b < 1 := by
  have hx : 0 < 1-16*b/3 := by linarith
  have hp : 0 < root b := Real.sqrt_pos.mpr hx
  have he : root b^2 = 1-16*b/3 := Real.sq_sqrt hx.le
  have hu : root b ≤ 1 := by nlinarith
  unfold rad
  exact ⟨by linarith, by linarith only [he], by linarith⟩

theorem physical (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (M : X →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (v : X) {b : ℝ} (hb : 0 ≤ b) (hs : b < 3/16) (hv : ‖v‖ ≤ 4*b)
    (quad : ∀ x y, ‖B x y‖ ≤ 1/3*‖x‖*‖y‖)
    (mix : ∀ x y, ‖M x y‖ ≤ 1/3*‖x‖*‖y‖) :
    ∃ z, ‖z‖ ≤ rad b ∧ v+B z z = z ∧ ∀ (lam : ℝ) (f y : Y), 0 ≤ lam → y ≠ 0 →
      6*‖f‖ ≤ ‖y‖ → drift M z y = lam • f → 6*root b ≤ lam := by
  obtain ⟨h0,h1,h2⟩ := radius hb hs
  obtain ⟨z,hz,hf⟩ := start B v (by norm_num) h0 hv quad h1.le h2
  refine ⟨z,hz,hf,?_⟩
  intro lam f y hlam hy hg he
  have h := direct M z (by norm_num) hlam (by norm_num) mix hz hy hg he
  unfold rad at h
  linarith only [h]

end YMMassGap.Bending.YM.Gap
