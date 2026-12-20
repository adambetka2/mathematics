module

public import ym_mass_gap.windows.separation
public import Mathlib.Algebra.Polynomial.Div

/-! Control high energies without normalizing by a divergent diagonal.
A polynomial approximates the resolvent up to constants on the entire
transfer interval. Its ninth power will handle eighth-power growth. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

/-- A divided difference of a Chebyshev polynomial has no pole. -/
theorem damp (hh : 0 < h) (hs : h ≤ 1/2) (gain : 2 ≤ cosh (n * √h)) :
    ∃ Q : ℝ[X], Q.natDegree ≤ n ∧ ∀ z ∈ Set.Icc (0:ℝ) 1,
      0 ≤ Q.eval z ∧ Q.eval z ≤ 2*h / (exp h - z) ∧
      (exp (-(h/2)) ≤ z → 1/6 ≤ Q.eval z) := by
  let P := probe n 0
  let A := P.eval (exp h)
  have val : (probe n h).eval 1 = A := by simp [A,P,probe,eval_comp]
  have hi : 2 ≤ A := gain.trans ((strong n hh
    (exp_le_one_iff.mpr (by linarith : -(h/2) ≤ 0))).trans val.le)
  have pa : 0 < A := by linarith
  have sm (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : |P.eval z| ≤ 1 :=
    inside n 0 hz.1 (by simpa using hz.2)
  have nz : P - C A ≠ 0 := by
    intro z
    have e := congrArg (eval (0:ℝ)) z
    rw [eval_sub,eval_C,eval_zero] at e
    linarith only [e,(abs_le.mp (sm 0 ⟨le_rfl,zero_le_one⟩)).2,hi]
  obtain ⟨R,hr⟩ := (X_sub_C_dvd_sub_C_eval (p:=P) (a:=exp h))
  change P - C A = (X - C (exp h)) * R at hr
  have deg : R.natDegree ≤ n :=
    (natDegree_le_of_dvd ⟨_,hr.trans (mul_comm _ _)⟩ nz).trans
      ((natDegree_sub_le _ _).trans (max_le (degree n 0) (by simp)))
  refine ⟨C (h/A) * R,natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact deg),?_⟩
  intro z hz
  have den : 0 < exp h - z := by linarith only [hh,hz.2,add_one_le_exp h]
  have eq := congrArg (eval z) hr
  simp only [eval_sub,eval_C,eval_mul,eval_X] at eq
  have lo : A / 2 ≤ (exp h - z) * R.eval z := by
    linarith only [hi,eq,(abs_le.mp (sm z hz)).2]
  have up : (exp h - z) * R.eval z ≤ 2*A := by
    linarith only [hi,eq,(abs_le.mp (sm z hz)).1]
  rw [eval_mul,eval_C]
  have l : h/2 ≤ h/A * R.eval z * (exp h-z) := by
    have v := mul_le_mul_of_nonneg_left lo (div_pos hh pa).le
    rw [show h/A * (A/2) = h/2 by field_simp] at v
    linarith only [v]
  have u : h/A * R.eval z * (exp h-z) ≤ 2*h := by
    have v := mul_le_mul_of_nonneg_left up (div_pos hh pa).le
    rw [show h/A * (2*A) = 2*h by field_simp] at v
    linarith only [v]
  refine ⟨le_of_mul_le_mul_right (by rw [zero_mul]; linarith only [hh,l]) den,
    (le_div_iff₀ den).mpr u,fun edge => ?_⟩
  have ub : exp h ≤ 1 + 2*h := by
    refine (exp_bound_div_one_sub_of_interval hh.le (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  apply le_of_mul_le_mul_right _ den
  linarith only [hh,l,edge,ub,add_one_le_exp (-(h/2))]

/-- A positive, directly summable majorant. The sample index starts at
zero and the physical time of that sample is h. -/
def majorant (D : ℕ) (h z : ℝ) : ℝ :=
  h^9 * ∑ j ∈ range D, ((j:ℝ)+1)^8 * z^j

theorem dominate {D : ℕ} (hh : 0 < h) (scale : h*D = 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (2*h / (exp h-z))^9 ≤ 2 * 8^9 * majorant D h z := by
  let b := exp h - z
  have bh : h ≤ b := by unfold b; linarith only [add_one_le_exp h,hz.2]
  have pb := hh.trans_le bh
  let m := ⌊1 / (4*b)⌋₊
  have ml : (m:ℝ) * (4*b) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have mh : 1 < ((m:ℝ)+1) * (4*b) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (1/(4*b)))
  have sub : Icc m (2*m) ⊆ range D := by
    intro j hj
    rw [mem_range]
    have p : (2:ℝ)*m < D := by
      apply lt_of_mul_lt_mul_left _ hh.le
      linarith only [ml,scale,mul_le_mul_of_nonneg_left bh (Nat.cast_nonneg (α:=ℝ) m)]
    exact lt_of_le_of_lt (mem_Icc.mp hj).2 (by exact_mod_cast p)
  have term (j : ℕ) (hj : j ∈ Icc m (2*m)) :
      ((m:ℝ)+1)^8 * (1/2) ≤ ((j:ℝ)+1)^8 * z^j := by
    obtain ⟨l,u⟩ := mem_Icc.mp hj
    have jl : (m:ℝ) ≤ j := by exact_mod_cast l
    have ju : (j:ℝ) ≤ 2*m := by exact_mod_cast u
    have power : (1:ℝ)/2 ≤ z^j := by
      have q := one_add_mul_le_pow (show -2 ≤ z-1 by linarith [hz.1]) j
      rw [add_sub_cancel] at q
      have d : 1-z ≤ b := by unfold b; linarith [one_le_exp hh.le]
      linarith only [q,ml,mul_le_mul_of_nonneg_right ju pb.le,
        mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) j)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) power
      (by norm_num) (by positivity)
  have sum := (sum_le_sum term).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun j _ _ => mul_nonneg (by positivity) (pow_nonneg hz.1 j)))
  rw [sum_const,Nat.card_Icc,show 2*m+1-m=m+1 by omega,nsmul_eq_mul,Nat.cast_succ] at sum
  have high : 2*h/b ≤ 8*h*((m:ℝ)+1) := by
    rw [div_le_iff₀ pb]
    linarith only [mul_le_mul_of_nonneg_left mh.le hh.le]
  refine (pow_le_pow_left₀ (by positivity) high 9).trans ?_
  unfold majorant
  linarith only [mul_le_mul_of_nonneg_left sum (show 0 ≤ 2*8^9*h^9 by positivity)]

end YMMassGap.Windows
