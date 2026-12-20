module

public import higher_order_pde.waring.cone.direction

@[expose] public section

/-! A common nonvanishing shift for all tensor values in all dimensions. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

open HigherOrderPDE.Waring.Exact

abbrev Row (n p : ℕ) := Option (Index n p)

variable {B : Frame n p} (E : Extra B)

def Extra.b (i : Index n p) := B.read (veronese p E.w) i

def Extra.offset (c : TenP n p) :=
  1 + ∑ j : Index n p, (B.amplitude j c / E.b j)^2

lemma Extra.offset_pos (c : TenP n p) : 0 < E.offset c := by unfold offset; positivity

lemma Extra.offset_ne (i : Index n p) (c : TenP n p) :
    B.amplitude i c + E.offset c * E.b i ≠ 0 := by
  let r := B.amplitude i c / E.b i
  have hh : r ^ 2 ≤ ∑ j, (B.amplitude j c / E.b j)^2 :=
    single_le_sum (f := fun j => (B.amplitude j c / E.b j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have he : 0 < r + E.offset c := by
    unfold offset
    nlinarith [sq_nonneg (r + 1/2)]
  have hb : E.b i ≠ 0 := E.good i
  rw [← div_mul_cancel₀ (B.amplitude i c) hb,← add_mul]
  exact mul_ne_zero he.ne' hb

lemma Extra.offset_smooth : ContDiff ℝ ∞ E.offset := by
  unfold offset
  simp_rw [div_eq_mul_inv]
  fun_prop

def Extra.direction : Row n p → R n
  | none => E.w
  | some i => B.vector i

def Extra.weight : Row n p → TenP n p → ℝ
  | none => fun c => -E.offset c
  | some i => fun c => B.amplitude i c + E.offset c * E.b i

theorem Extra.weight_ne (i : Row n p) (c : TenP n p) : E.weight i c ≠ 0 := by
  cases i with
  | none => exact neg_ne_zero.mpr (E.offset_pos c).ne'
  | some j => exact E.offset_ne j c

theorem Extra.weight_smooth (i : Row n p) : ContDiff ℝ ∞ (E.weight i) := by
  cases i with
  | none => exact E.offset_smooth.neg
  | some j => exact (B.amplitude j).contDiff.add (E.offset_smooth.mul contDiff_const)

lemma Extra.cancel (c : TenP n p) (t : SymSlotP n p) :
    ∑ i, E.weight i c * veronese p (E.direction i) t = c (repT t) := by
  rw [Fintype.sum_option]
  simp only [direction,weight,b,add_mul,sum_add_distrib,B.reconstruct]
  simp_rw [mul_assoc,← mul_sum,B.expand]
  ring

theorem Extra.decompose (c : TenP n p) (hc : IsSymTen c) (I : Fin p → Fin n) :
    ∑ i, E.weight i c * ∏ j, E.direction i (I j) = c I := by
  simp_rw [← tensor_product,E.cancel]
  obtain ⟨σ,hσ⟩ := exists_perm_of_symOfTuple_eq (I := repT (symOfTuple I)) (J := I)
    (symOfTuple_repT _)
  exact (hc σ _).symm.trans (congrArg c hσ)

end HigherOrderPDE.Waring.Cone
