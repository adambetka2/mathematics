module

public import MassGap.Lattice.Slab.Anisotropy

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

variable {b c : ℝ} {n : ℕ}

theorem later_upper (hb : Window b) (n k : ℕ) {v : OSHilbert (wilson4DInfiniteOS b hb)}
    (hv : ⟪v,osVac (wilson4DInfiniteOS b hb)⟫ = 0) :
    moment _ v ((k+1)*n) ≤ (18*b)^n * moment _ v (k*n) := by
  let S := wilson4DInfiniteOS b hb
  induction k using Nat.twoStepInduction generalizing v with
  | zero =>
    rw [zero_add,one_mul,zero_mul, show moment S v 0 = ‖v‖^2 from real_inner_self_eq_norm_sq _]
    exact upper_of_norm _ n (wilson_norm hb n hv)
  | one =>
    rw [one_mul]
    exact moment_twice S n (pow_nonneg (mul_pos (by norm_num) hb.1).le _)
      (wilson_norm hb n (iter_vacuum_orth S hv n))
  | more k ih _ =>
    rw [show (k+2+1)*n = n + ((k+1)*n + n) by ring, show (k+2)*n = n + (k*n + n) by ring,
      diagonal, diagonal]
    exact ih (iter_vacuum_orth S hv n)

theorem later_bound (hb : Window b) (n k : ℕ) :
    signal b ((k+1)*n) ≤ ((18*b)^n)^k * signal b n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih
      (pow_nonneg (mul_pos (by norm_num) hb.1).le _))
    unfold signal
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (variance_pos hb).le
    rw [covariance_eq hb, covariance_eq hb]
    exact later_upper hb n (k+1) (plaqExcitedVec_orth_vac hb)

lemma signal_hankel (hb : Window b) (k n : ℕ) :
    signal b ((k+1)*n)^2 ≤ signal b (k*n) * signal b ((k+2)*n) := by
  unfold signal
  rw [div_pow,← mul_div_mul_comm,← sq (covariance b 0)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [show (k+2)*n = n + (k*n+n) by ring, Nat.add_mul, one_mul,
    covariance_eq hb, covariance_eq hb, covariance_eq hb]
  exact moment_cs _ _ _ _

theorem later_lower (hb : Window b) (hp : 0 < signal b n) (k : ℕ) :
    signal b n ^ k ≤ signal b (k*n) := by
  have step (i : ℕ) : 0 < signal b (i*n) ∧
      signal b n * signal b (i*n) ≤ signal b ((i+1)*n) := by
    induction i with
    | zero => simp [signal_zero hb]
    | succ i ih =>
      have h := (mul_pos hp ih.1).trans_le ih.2
      refine ⟨h, le_of_mul_le_mul_left ?_ ih.1⟩
      linarith only [signal_hankel hb i n,mul_le_mul_of_nonneg_right ih.2 h.le]
  induction k with
  | zero => simp [signal_zero hb]
  | succ k ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih hp.le).trans (step k).2

def ceiling (b c : ℝ) (n : ℕ) := max ((18*b)^n) ((18*c)^(2*n))

theorem later_error (hb : Window b) (hc : Window c)
    (hp : 0 < signal b n) (he : signal c (2*n) = signal b n) (k : ℕ) :
    |signal c (2*((k+1)*n)) - signal b ((k+1)*n)| ≤
      (ceiling b c n ^ k - signal b n ^ k) * signal b n := by
  rw [show 2*((k+1)*n) = (k+1)*(2*n) by ring]
  have low := later_lower hb hp (k+1)
  have low' := later_lower hc (show 0 < signal c (2*n) by rwa [he]) (k+1)
  rw [he] at low'
  have high := (later_bound hb n k).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg (mul_pos (by norm_num) hb.1).le _)
      (show (18*b)^n ≤ ceiling b c n from le_max_left _ _) k) hp.le)
  have high' := later_bound hc (2*n) k
  rw [he] at high'
  have high'' := high'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg (mul_pos (by norm_num) hc.1).le _)
      (show (18*c)^(2*n) ≤ ceiling b c n from le_max_right _ _) k) hp.le)
  rw [pow_succ] at low low'
  rw [abs_le]
  constructor <;> linarith only [low,low',high,high'']

theorem residual (hb : Window b) (n : ℕ) :
    let S := wilson4DInfiniteOS b hb
    let x := plaqExcitedVec b hb
    ‖(osTransfer S)^[n] x - signal b n • x‖^2 / ‖x‖^2 =
      signal b (2*n) - signal b n ^ 2 := by
  let x := plaqExcitedVec b hb
  let S := wilson4DInfiniteOS b hb
  have h0 : 0 < ‖x‖^2 := sq_pos_of_pos (wilson4D_plaq_os_norm_pos hb)
  have hm : signal b n = ⟪x,(osTransfer S)^[n] x⟫ / ‖x‖^2 := by
    rw [signal,covariance_eq hb n,variance_eq hb]; rfl
  have h2 : signal b (2*n) = ‖(osTransfer S)^[n] x‖^2 / ‖x‖^2 := by
    rw [signal,covariance_eq hb (2*n),moment_double,variance_eq hb]
  change ‖(osTransfer S)^[n] x - signal b n • x‖^2 / ‖x‖^2 = _
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (signal_nonneg hb n),
    real_inner_smul_right, real_inner_comm x _, h2, hm]
  have hn : 0 < ‖x‖ := wilson4D_plaq_os_norm_pos hb
  field_simp [hn.ne']
  ring

end YMMassGap.Slab
end
