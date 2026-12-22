module

public import MassGap.Bending.Relative

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology
namespace YMMassGap.Bending.Power

def diff (h : ℝ) (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => F
  | k+1 => fun t => diff h F k t - diff h F k (t+h)

def base (n : ℕ) (t : ℝ) := (t^(n+1))⁻¹
def order (n k : ℕ) := n+1+k

def rising : ℕ → ℕ → ℝ
  | _, 0 => 1
  | n, k+1 => (n+1:ℝ)*rising (n+1) k

variable {h t : ℝ} (n k : ℕ)

theorem agrees (S : Spectrum) (hh : 0 < h) (ht : S.cut < t) :
    diff h S.D k t = Difference.D S h k t := by
  induction k generalizing t with
  | zero => exact Difference.zero S |>.symm
  | succ k ih =>
    simp only [diff]
    rw [ih ht,ih (t:=t+h) (by linarith),Difference.step S k hh ht]

theorem scale (F : ℝ → ℝ) (c : ℝ) :
    diff h (fun u => c*F u) k t = c*diff h F k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp only [diff,ih,mul_sub]

theorem rising_pos : 0 < rising n k := by
  induction k generalizing n with
  | zero => simp [rising]
  | succ k ih => rw [rising];exact mul_pos (by positivity) (ih _)

theorem deriv (hh : 0 < h) (ht : 0 < t) :
    HasDerivAt (diff h (base n) k) (-(n+1:ℝ)*diff h (base (n+1)) k t) t := by
  induction k generalizing t with
  | zero =>
    simp only [diff,base]
    have he := ((hasDerivAt_id' t).pow (n+1)).inv (by dsimp;positivity)
    simp only [Nat.succ_sub_one,Nat.cast_succ,mul_one] at he
    convert he using 1 <;> first | rfl | (simp only [Pi.pow_apply,pow_succ];field_simp)
  | succ k ih =>
    have he := (ih ht).sub ((ih (t:=t+h) (by linarith)).comp t ((hasDerivAt_id' t).add_const h))
    rw [diff,diff,mul_sub]
    simpa only [mul_one,Function.comp_def] using! he

theorem point (hh : 0 < h) (ht : 0 < t) :
    ∃ ξ ∈ Icc t (t+k*h), diff h (base n) k t = rising n k*h^k / ξ^(order n k) := by
  induction k generalizing n t with
  | zero => exact ⟨t,by simp,by simp [diff,rising,base,order]⟩
  | succ k ih =>
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (diff h (base n) k)
      (fun x => -(n+1:ℝ)*diff h (base (n+1)) k x) (show t < t+h by linarith)
      (fun x hx => (deriv n k hh (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => deriv _ _ hh (ht.trans hx.1))
    obtain ⟨ξ,hξ,hf⟩ := ih (n+1) (ht.trans hs.1)
    refine ⟨ξ,⟨hs.1.le.trans hξ.1,?_⟩,?_⟩
    · push_cast
      linarith only [hξ.2,hs.2]
    · simp only [diff]
      rw [rising,pow_succ,show order n (k+1) = order (n+1) k by unfold order;omega]
      rw [hf,show t+h-t = h by ring,eq_div_iff hh.ne'] at he
      simp only [div_eq_mul_inv] at he ⊢
      linarith only [he]

theorem asymptotic (hh : 0 < h) :
    Tendsto (fun t => t^(order n k)*diff h (base n) k t) atTop (𝓝 (rising n k*h^k)) := by
  have he := (tendsto_const_nhds (x:=(k:ℝ)*h)).div_atTop (tendsto_id (α:=ℝ))
  have hl := (((he.const_add 1).inv₀ (by norm_num)).pow (order n k)).const_mul (rising n k*h^k)
  rw [add_zero,inv_one,one_pow,mul_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨ξ,hξ,hf⟩ := point n k hh ht
    have hu := ht.trans_le hξ.1
    have hc := rising_pos n k
    simp only [id_eq,hf]
    rw [show (1+(k:ℝ)*h/t)⁻¹ = t/(t+k*h) by field_simp,div_pow,← mul_div_assoc,← mul_div_assoc]
    rw [mul_comm (rising n k*_)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hu.le hξ.2 _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨ξ,hξ,hf⟩ := point n k hh ht
    have hu := ht.trans_le hξ.1
    have hc := rising_pos n k
    rw [hf,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hξ.1 _) (by positivity)

def signal (n k : ℕ) (h t : ℝ) :=
  t^k * diff h (base n) k t ^ 2 / diff h (base n) k (2*t)

theorem coefficient (hh : 0 < h) :
    Tendsto (fun t => t^(n+1)*signal n k h t) atTop
      (𝓝 (2^(order n k) * (rising n k*h^k))) := by
  have hp := rising_pos n k
  have he := asymptotic n k hh
  have hg := he.comp (tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
  have hl := (((he.pow 2).div hg (by positivity)).const_mul ((2:ℝ)^(order n k)))
  rw [sq,mul_div_cancel_right₀ _ (by positivity)] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Pi.div_apply,Function.comp_apply,id_eq,signal,order,pow_add,mul_pow,div_eq_mul_inv,
    mul_inv_rev]
  field_simp

theorem fades (hh : 0 < h) : Tendsto (signal n k h) atTop (𝓝 0) := by
  have he := (coefficient n k hh).div_atTop (tendsto_pow_atTop (by omega : n+1 ≠ 0))
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact mul_div_cancel_left₀ _ (by positivity)

end YMMassGap.Bending.Power
