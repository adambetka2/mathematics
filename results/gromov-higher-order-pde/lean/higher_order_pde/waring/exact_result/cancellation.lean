module

public import higher_order_pde.waring.exact_result.frame

@[expose] public section

/-! A scalar exponential changes a pure p-th power with varying coefficient
into a mixed product plus one exact derivative. A second Veronese basis
absorbs all of those derivatives simultaneously. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact
open Finset
open scoped ContDiff
open Gromov.Targets

variable {n p : ℕ}

structure Design (n p : ℕ) where
  degree : 2 ≤ p
  high : Frame n p
  low : Frame n (p-1)
  packet : Packet p

theorem design_exists (hn : 0 < n) (hp : 2 ≤ p) : Nonempty (Design n p) := by
  obtain ⟨H⟩ := frame_exists hn p
  obtain ⟨B⟩ := frame_exists hn (p-1)
  obtain ⟨P⟩ := packet_exists hp
  exact ⟨⟨hp,H,B,P⟩⟩

def normal (p : ℕ) := ((p : ℝ) * ((p-1 : ℕ) : ℝ))⁻¹

theorem normal_exact (hp : 2 ≤ p) :
    (p : ℝ) * normal p * ((p-1 : ℕ) : ℝ) = 1 := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hd0 : 0 < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p-1)
  unfold normal
  field_simp

def highX (p : ℕ) (a y : ℝ) :=
  -normal p * a * Real.exp (-((p-1 : ℕ) : ℝ) * y)

theorem highX_partial (a : R n → ℝ) (x : R n) (ha : DifferentiableAt ℝ a x)
    (w : R n) (i : Fin n) :
    d1 i (fun z => highX p (a z) (covector w z)) x =
      normal p * (((p-1 : ℕ) : ℝ) * a x * w i - d1 i a x) *
        Real.exp (-((p-1 : ℕ) : ℝ) * covector w x) := by
  let c := -((p-1 : ℕ) : ℝ)
  have hl := (covector w).hasFDerivAt (x := x)
  have he := ((ha.hasFDerivAt.const_mul (-normal p)).mul (hl.const_mul c).exp).fderiv
  unfold d1 highX
  change fderiv ℝ ((fun y => -normal p * a y) * fun z => Real.exp (c * covector w z))
    x (basisVector i) = _
  rw [he]
  simp [c, covector_apply, basisVector, Pi.single_apply, smul_eq_mul]
  ring

theorem exp_partial (w x : R n) (i : Fin n) :
    d1 i (fun z => Real.exp (covector w z)) x = Real.exp (covector w x) * w i := by
  rw [d1,fderiv_exp (covector w).differentiableAt,ContinuousLinearMap.fderiv]
  simp [covector_apply,basisVector,Pi.single_apply]

theorem highX_mixed (a : R n → ℝ) (x : R n) (ha : DifferentiableAt ℝ a x)
    (w : R n) (t : SymSlotP n p) (k : Fin p) :
    d1 (repT t k) (fun z => highX p (a z) (covector w z)) x *
      (∏ l ∈ univ.erase k, d1 (repT t l) (fun z => Real.exp (covector w z)) x) =
    normal p * ((p-1 : ℕ) : ℝ) * a x * veronese p w t -
      normal p * d1 (repT t k) a x * veronese (p-1) w (eraseSlot t k) := by
  rw [highX_partial a x ha]
  simp_rw [exp_partial]
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ k),
    card_univ,Fintype.card_fin,prod_erase_eq_veronese]
  have hi : Real.exp (-((p-1 : ℕ) : ℝ) * covector w x) *
      Real.exp (covector w x) ^ (p-1) = 1 := by
    rw [← Real.exp_natCast_mul,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  have he : w (repT t k) * veronese (p-1) w (eraseSlot t k) = veronese p w t := by
    rw [← prod_erase_eq_veronese]
    exact mul_prod_erase univ (fun j => w (repT t j)) (mem_univ k)
  rw [← he]
  generalize veronese (p-1) w (eraseSlot t k) = V
  conv_lhs => rw [← mul_assoc, mul_assoc (normal p * _), hi, mul_one]
  ring

/-- The j-th high direction decomposed at degree p-1. -/
def Design.share (D : Design n p) (j : Index n p) : Index n (p-1) → ℝ :=
  D.low.read (veronese (p-1) (D.high.vector j))

/-- The compensation takes only dim Sym^(p-1) scalar functions. -/
def Design.compensate (D : Design n p) (l : Index n (p-1)) : TenP n p →L[ℝ] ℝ :=
  ∑ j : Index n p, (normal p * D.share j l) • D.high.amplitude j

theorem Design.compensate_apply (D : Design n p) (l : Index n (p-1)) (c : TenP n p) :
    D.compensate l c = ∑ j, normal p * D.share j l * D.high.amplitude j c := by
  simp [Design.compensate]

theorem Design.cancel (D : Design n p) (c : TenP n p) (t : SymSlotP n (p-1)) :
    ∑ l, D.compensate l c * veronese (p-1) (D.low.vector l) t =
    ∑ j, normal p * D.high.amplitude j c * veronese (p-1) (D.high.vector j) t := by
  simp_rw [Design.compensate_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have he := D.low.expand (veronese (p-1) (D.high.vector j)) t
  rw [← he,mul_sum]
  apply sum_congr rfl
  intro l _
  unfold share
  ring

end HigherOrderPDE.Waring.Exact
