module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Information between two fair signs, shift-bits.md §2

The public component and the pins have already been averaged out.
Rows and columns are indexed by the two signs + and - in that order.
The logarithm is natural. Zero cells contribute zero, including at
correlation ±1.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.SignInformation

structure Law where
  pp : ℝ
  pm : ℝ
  mp : ℝ
  mm : ℝ
  hpp : 0 ≤ pp
  hpm : 0 ≤ pm
  hmp : 0 ≤ mp
  hmm : 0 ≤ mm
  row : pp + pm = 1/2
  row' : mp + mm = 1/2
  col : pp + mp = 1/2

def corr (p : Law) := p.pp - p.pm - p.mp + p.mm

def term (x a b : ℝ) := x * log (x/(a*b))

def information (p : Law) :=
  term p.pp (p.pp+p.pm) (p.pp+p.mp) + term p.pm (p.pp+p.pm) (p.pm+p.mm) +
  term p.mp (p.mp+p.mm) (p.pp+p.mp) + term p.mm (p.mp+p.mm) (p.pm+p.mm)

theorem cells (p : Law) :
    p.pp = (1+corr p)/4 ∧ p.mm = (1+corr p)/4 ∧
    p.pm = (1-corr p)/4 ∧ p.mp = (1-corr p)/4 := by
  unfold corr
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [p.row,p.row',p.col]

theorem formula (p : Law) :
    information p = ((1+corr p)*log (1+corr p) + (1-corr p)*log (1-corr p))/2 := by
  have c : p.pm+p.mm = 1/2 := by linarith [p.row,p.row',p.col]
  obtain ⟨a,b,d,e⟩ := cells p
  unfold information term
  rw [p.row,p.row',p.col,c,a,b,d,e]
  rw [show (1+corr p)/4/(1/2*(1/2)) = 1+corr p by ring,
      show (1-corr p)/4/(1/2*(1/2)) = 1-corr p by ring]
  ring

theorem entropy_bounds {x : ℝ} (h : 0 ≤ x) :
    x-1 ≤ x*log x ∧ x*log x ≤ x*(x-1) := by
  rcases h.eq_or_lt with h|h
  · rw [← h]
    norm_num
  have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ h.ne'] at l
  exact ⟨by linarith, mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) h.le⟩

theorem quadratic (p : Law) : 0 ≤ information p ∧ information p ≤ corr p ^ 2 := by
  obtain ⟨a,_,b,_⟩ := cells p
  obtain ⟨l,u⟩ := entropy_bounds (show 0 ≤ 1+corr p by linarith [p.hpp])
  obtain ⟨l',u'⟩ := entropy_bounds (show 0 ≤ 1-corr p by linarith [p.hpm])
  rw [formula]
  constructor <;> linarith

end YMMassGap.SignInformation
