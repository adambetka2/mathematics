module

public import ym_mass_gap.opposite.macroscopic

/-! A scale change at fixed action raises a small pressure to the full
scale ratio. This works even if the integer ratio is not a power of three. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real Gromov.Quantum.Thermal
open YMMassGap.Bending.ThermalSteps YMMassGap.ThermalBridge
namespace YMMassGap.Opposite
variable {Z : ThermalBridge.Table} (H : Tori Z) {t : ℕ}

theorem pressure_excess (ht : 3 ≤ t) (h : pressure Z t ≤ 3/2000) :
    96 * excess H t ≤ 34 * pressure Z t := by
  have p := pressure_controls H ht
  have v := partition H ht
  have a : 0 ≤ defect Z t := (H.box.nonneg ht).trans v.1
  have b : defect Z t ≤ 1/1000 := by linarith
  have e : exp (defect Z t) - 1 ≤ (101/100) * defect Z t := by
    have d := add_one_le_exp (-(defect Z t))
    rw [exp_neg] at d
    have m := mul_le_mul_of_nonneg_right d (exp_pos (defect Z t)).le
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at m
    have u : exp (defect Z t) ≤ 101/100 := by
      linarith only [m,mul_le_mul_of_nonneg_right b (exp_pos (defect Z t)).le]
    linarith only [m,mul_le_mul_of_nonneg_right u a]
  have low : 0 ≤ excess H t :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (H.box.nonneg ht))
  have upper : excess H t ≤ 2/1000 := by
    unfold excess
    linarith only [exp_monotone v.1,e,b]
  have c := (purity H ht).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (pow_le_pow_left₀ low upper 2) 1)
      (sub_nonneg.mpr (one_le_exp_iff.mpr a)))
  linarith only [e,p,c,a]

private theorem stretch_size {X : ℕ → ℕ → ℝ} (h : Slice X) (ht : 3 ≤ t) :
    X (3*(3*t)) t ≤ 9/2 * X (3*t) t := by
  have he := h.grow (p:=3*t) (a:=3*(3*t)) ht (by omega) (by omega)
  push_cast at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < t by exact_mod_cast (show 0 < t by omega))
  linarith only [he]

private theorem scale_bound {x c d r : ℝ} (hx : x ≤ c*r) (hr : 0 ≤ r)
    (hu : r ≤ 51/1000) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (pay : c*(1+d*(51/1000)) ≤ d) : x ≤ d*r/(1+d*r) := by
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul hx (add_le_add_right (mul_le_mul_of_nonneg_left hu hd) 1)
    (by positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right pay hr]

include H in
theorem pressure_cube (ht : 3 ≤ t) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 51/1000)
    (hs : seed H.thermal t ≤ r/96) : pressure Z (3*t) ≤ 4*r^3 := by
  have hn : 3 ≤ 3*t := by omega
  have hm : 3 ≤ 3*(3*t) := by omega
  have e₁ := stretch_size (H.box.first _ _ hn hn) ht
  have e₂ := stretch_size (H.box.second _ _ hm hn) ht
  have e₃ := stretch_size (H.box.third _ _ hm hm) ht
  unfold seed at hs
  have a₀ := cool H hn hn hn ht (u:=(11/1000)*r) (by positivity)
    (scale_bound (c:=1/96) (by linarith only [hs]) hr hu (by norm_num) (by norm_num) (by norm_num))
  have a₁ := cool H hm hn hn ht (u:=(5/100)*r) (by positivity)
    (scale_bound (c:=9/192) (by linarith only [hs,e₁]) hr hu (by norm_num) (by norm_num) (by norm_num))
  have a₂ := cool H hm hm hn ht (u:=(22/100)*r) (by positivity)
    (scale_bound (c:=81/384) (by linarith only [hs,e₁,e₂]) hr hu (by norm_num) (by norm_num) (by norm_num))
  have a₃ := cool H hm hm hm ht (u:=(101/100)*r) (by positivity)
    (scale_bound (c:=729/768) (by linarith only [hs,e₁,e₂,e₃]) hr hu (by norm_num) (by norm_num)
      (by norm_num))
  rw [telescope H hn]
  linarith only [a₀,a₁,a₂,a₃,(stretch_bounds H hn hn hn hn).2,(stretch_bounds H hm hn hn hn).2,
    (stretch_bounds H hm hm hn hn).2,(stretch_bounds H hm hm hm hn).2,pow_nonneg hr 3]

include H
theorem pressure_power (ht : 2000 ≤ t) (dt : 3 ∣ t) {L : ℕ} (hL : 3 ≤ L)
    (h : pressure Z t ≤ 3/2000) :
    pressure Z (L*t) ≤ 4 * (34 * pressure Z t)^L := by
  have a := pressure_excess H (by omega : 3 ≤ t) h
  have b : 0 ≤ excess H t :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (H.box.nonneg (by omega)))
  have ht' : t ≠ 0 := by omega
  have hq : 34 * pressure Z t ∈ Set.Icc ((0:ℝ)^t) ((1:ℝ)^t) := by
    rw [zero_pow ht',one_pow]
    constructor <;> linarith
  obtain ⟨w,⟨hw,hw'⟩,eq⟩ := intermediate_value_Icc (f:=fun w : ℝ => w^t)
    (by norm_num : (0:ℝ) ≤ 1) (by fun_prop) hq
  change w^t = _ at eq
  have u : excess H t ≤ (1/96)*w^t := by rw [eq]; linarith only [a]
  obtain ⟨j,hj⟩ := dt
  let m := L*j
  have hm : t ≤ m := hj.le.trans (Nat.mul_le_mul_right j hL)
  have he : 3*m = L*t := by unfold m; rw [hj]; ring
  have small := propagate H ht hm hw hw' u
  have cap : w^m ≤ 51/1000 :=
    (pow_le_pow_of_le_one hw hw' hm).trans (by rw [eq];linarith only [h])
  have e := pressure_cube H (by omega : 3 ≤ m) (pow_nonneg hw m) cap
    (by linarith only [small,add_one_le_exp (seed H.thermal m)])
  rw [he,←pow_mul,mul_comm m 3,he,mul_comm L t,pow_mul,eq,mul_comm t L] at e
  exact e

theorem scaled_pressure (ht : 2000 ≤ t) (dt : 3 ∣ t) {L : ℕ} (hL : 3 ≤ L)
    (h : pressure Z t ≤ 3/2000) :
    400 * pressure Z (L*t) ≤ (400 * pressure Z t)^L := by
  have p := pressure_power H ht dt hL h
  have g : 0 ≤ pressure Z t := by
    have low : 0 ≤ seed H.thermal t := H.box.nonneg (by omega)
    linarith only [low,(partition H (by omega : 3 ≤ t)).1,pressure_controls H (by omega : 3 ≤ t)]
  have l := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 34/400) (by norm_num) hL
  rw [show 34 * pressure Z t = (34/400)*(400*pressure Z t) by ring,mul_pow] at p
  have e : 4 * (34/400:ℝ)^L ≤ 1/400 := by linarith only [l]
  linarith only [p,mul_le_mul_of_nonneg_right e (pow_nonneg (by positivity : 0 ≤ 400*pressure Z t) L)]

end YMMassGap.Opposite
