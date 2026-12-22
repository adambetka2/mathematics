module

public import Gromov.Quantum.GTG.Dynamics
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.GTG

open Transfer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {Ω : H} {d : ℝ}

def Certified (T : H →L[ℝ] H) (Ω : H) {n : ℕ} (w j : Fin n → H) (L a : ℝ) : Prop :=
  Tests T w j ∧ Overlap w L ∧ ∀ x, ⟪x,Ω⟫ = 0 → a * ‖x‖^2 ≤ power (response j x)

theorem Certified.coercive {n : ℕ} {w j : Fin n → H} {L a : ℝ} (h : Certified T Ω w j L a)
    (B : Block T Ω) (hL : 0 < L) : Coercive T Ω (a/L) :=
  h.1.coercive B h.2.1 hL h.2.2

theorem weaken {c : ℝ} (h : Coercive T Ω d) (hc : c ≤ d) : Coercive T Ω c :=
  fun x hx => (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (h x hx)

variable [FiniteDimensional ℝ H]

theorem certificate (B : Block T Ω) (hd : d ≤ 1) (h : Coercive T Ω d) :
    ∃ w j : Fin (Module.finrank ℝ H) → H, Certified T Ω w j 2 (d*(2-d)) := by
  have hs : (T : H →ₗ[ℝ] H).IsSymmetric := B.symm
  let e := hs.eigenvectorBasis rfl
  let t := hs.eigenvalues rfl
  have ev (i) : T (e i) = t i • e i := hs.apply_eigenvectorBasis rfl i
  have one (i) : ⟪e i,e i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
  have lo (i) : 0 ≤ t i := by
    simpa only [ev, real_inner_smul_right, one, mul_one] using B.pos (e i)
  have hi (i) : t i ≤ 1 := by
    simpa only [ev, real_inner_smul_right, one, mul_one, e.orthonormal.1 i, one_pow] using
      B.upper (e i)
  let s := fun i => √(1-t i^2)
  have root (i) : s i^2 = 1-t i^2 := Real.sq_sqrt (by nlinarith only [lo i,hi i])
  have parseval (x : H) : ‖x‖^2 = ∑ i, ⟪e i,x⟫^2 := by
    rw [← e.sum_sq_norm_inner_right x]
    simp only [Real.norm_eq_abs, sq_abs]
  have drop (x : H) : ‖x‖^2-‖T x‖^2 = ∑ i, s i^2*⟪e i,x⟫^2 := by
    rw [parseval (T x), parseval x, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← B.symm, ev, real_inner_smul_left, root]
    ring
  have size (c : Fin (Module.finrank ℝ H) → ℝ) :
      ‖mix (fun i => √2 • e i) c‖^2 = 2*power c := by
    have hk (k : Fin (Module.finrank ℝ H)) : ⟪e k,mix (fun i => √2 • e i) c⟫ = √2*c k := by
      simp [mix, inner_sum, real_inner_smul_right, e.inner_eq_ite, mul_comm]
    rw [parseval]
    simp only [hk, power, mul_pow, Real.sq_sqrt zero_le_two, mul_sum]
  refine ⟨fun i => √2 • e i,fun i => s i • e i,?_,fun c => (size c).le,?_⟩
  · intro c g
    rw [size, drop, mul_div_cancel_left₀ _ two_ne_zero]
    have he : ⟪mix (fun i => s i • e i) c,g⟫ = ∑ i, c i*(s i*⟪e i,g⟫) := by
      simp [mix, sum_inner, real_inner_smul_left]
    rw [he, power]
    simpa only [mul_pow] using sum_mul_sq_le_sq_mul_sq univ c fun i => s i*⟪e i,g⟫
  · intro x hx
    have he : power (response (fun i => s i • e i) x) = ‖x‖^2-‖T x‖^2 := by
      rw [drop]
      simp only [power, response, real_inner_smul_left, mul_pow]
    rw [he]
    have hc := pow_le_pow_left₀ (norm_nonneg _) (h.contract B hd hx) 2
    rw [mul_pow] at hc
    linarith only [hc]

theorem recovered (B : Block T Ω) (hd : d ≤ 1) (h : Coercive T Ω d) :
    ∃ w j : Fin (Module.finrank ℝ H) → H, Certified T Ω w j 2 (d*(2-d)) ∧
      Coercive T Ω (d*(1-d/2)) := by
  obtain ⟨w,j,hc⟩ := certificate B hd h
  refine ⟨w,j,hc,?_⟩
  have hr := hc.coercive B two_pos
  rwa [show d*(2-d)/2 = d*(1-d/2) by ring] at hr

theorem coercive_iff_certified (B : Block T Ω) : (∃ d > 0, Coercive T Ω d) ↔
    ∃ (n : ℕ) (w j : Fin n → H) (L a : ℝ), 0 < L ∧ 0 < a ∧ Certified T Ω w j L a := by
  constructor
  · rintro ⟨d,hd,h⟩
    have hp : 0 < min d 1 := lt_min hd one_pos
    obtain ⟨w,j,hc⟩ := certificate B (min_le_right d 1) (weaken h (min_le_left d 1))
    exact ⟨_,w,j,2,_,two_pos,mul_pos hp (by linarith only [min_le_right d 1]),hc⟩
  · rintro ⟨_,_,_,L,a,hL,ha,hc⟩
    exact ⟨a/L,div_pos ha hL,hc.coercive B hL⟩

theorem gap_iff_certified (B : Block T Ω) : (∃ m > 0, YMMassGap.HasTransferGap T Ω m) ↔
    ∃ (n : ℕ) (w j : Fin n → H) (L a : ℝ), 0 < L ∧ 0 < a ∧ Certified T Ω w j L a := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  rw [← coercive_iff_certified B]
  constructor
  · rintro ⟨m,hm,h⟩
    exact ⟨_,sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hm)),(gap_iff_coercive B hm).mp h⟩
  · rintro ⟨d,hd,h⟩
    have hp : 0 < min d (1/2) := lt_min hd one_half_pos
    have hq : 0 < 1-min d (1/2) := by linarith only [min_le_right d (1/2)]
    have hm : 0 < -Real.log (1-min d (1/2)) :=
      neg_pos.mpr (Real.log_neg hq (by linarith only [hp]))
    refine ⟨_,hm,(gap_iff_coercive B hm).mpr ?_⟩
    rw [neg_neg, Real.exp_log hq, sub_sub_cancel]
    exact weaken h (min_le_left d (1/2))

end Gromov.Quantum.GTG
