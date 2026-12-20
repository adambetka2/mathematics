module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Cyclic tiling at the start of stress-innovation.md, proof of (1)

The W i are the J translates of a unit trial around the periodic time
circle. Only real parts of the correlations need to be translation
invariant. Reflection supplies the sign and the diagonal identification.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexInnerProductSpace Fin.NatCast
open Finset
namespace YMMassGap.StressTiling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : ℕ} [NeZero J]

def cost (W : Fin J → E) (i : Fin J) := -(⟪W 0,W i⟫).re

theorem symmetry (W : Fin J → E)
    (stationary : ∀ i j : Fin J, (⟪W i,W (i+j)⟫).re = (⟪W 0,W j⟫).re) (i : Fin J) :
    cost W (-i) = cost W i := by
  unfold cost
  rw [← stationary i (-i), add_neg_cancel, ← inner_conj_symm (W i) (W 0)]
  rfl

theorem tiling (W : Fin J → E) (norm : ‖W 0‖ = 1)
    (stationary : ∀ i j : Fin J, (⟪W i,W (i+j)⟫).re = (⟪W 0,W j⟫).re) :
    ‖∑ i, W i‖^2 = (J:ℝ) * (1 - ∑ i ∈ univ.erase 0, cost W i) := by
  have row (i : Fin J) : (⟪W i, ∑ j, W j⟫).re = 1 - ∑ j ∈ univ.erase 0, cost W j := by
    rw [inner_sum]
    change Complex.reCLM _ = _
    rw [map_sum]
    have shift : (∑ j, (⟪W 0,W j⟫).re) = ∑ j, Complex.reCLM ⟪W i,W j⟫ :=
      Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => (stationary i j).symm
    rw [← shift, ← sum_erase_add _ _ (mem_univ (0 : Fin J))]
    have h : (⟪W 0,W 0⟫).re = 1 := by
      change RCLike.re (⟪W 0,W 0⟫) = 1
      rw [inner_self_eq_norm_sq, norm, one_pow]
    simp only [cost,h,sum_neg_distrib]
    ring
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  change Complex.reCLM _ = _
  rw [map_sum]
  change (∑ i, (⟪W i,∑ j, W j⟫).re) = _
  simp only [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem total_budget (W : Fin J → E) (norm : ‖W 0‖ = 1)
    (stationary : ∀ i j : Fin J, (⟪W i,W (i+j)⟫).re = (⟪W 0,W j⟫).re) :
    ∑ i ∈ univ.erase 0, cost W i ≤ 1 := by
  have h := sq_nonneg ‖∑ i, W i‖
  rw [tiling W norm stationary] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)))

theorem half_budget (W : Fin J → E) (norm : ‖W 0‖ = 1)
    (stationary : ∀ i j : Fin J, (⟪W i,W (i+j)⟫).re = (⟪W 0,W j⟫).re)
    (off : ∀ i ≠ (0 : Fin J), (⟪W 0,W i⟫).re ≤ 0) {k : ℕ} (size : 2*k < J)
    (v : ℕ → E) (diag : ∀ i < k, ‖v i‖^2 = cost W ((i+1 : ℕ) : Fin J)) :
    ∑ i ∈ range k, ‖v i‖^2 ≤ 1/2 := by
  let f (i : ℕ) : Fin J := ↑(i+1)
  let A := (range k).image f
  let B := A.image Neg.neg
  have val (i : ℕ) (hi : i ∈ range k) : (f i).val = i+1 := by
    rw [mem_range] at hi
    exact (Fin.val_natCast (i+1) J).trans (Nat.mod_eq_of_lt (by omega))
  have ne (i : Fin J) (hi : i ∈ A) : i ≠ 0 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    intro eq
    have e := val j hj
    rw [eq, Fin.val_zero] at e
    omega
  have inc : A ∪ B ⊆ univ.erase 0 := by
    intro i hi
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rcases mem_union.mp hi with h|h
    · exact ne i h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact neg_ne_zero.mpr (ne j hj)
  have sep : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    obtain ⟨r,hr,e⟩ := mem_image.mp hi
    rw [mem_range] at hl hr
    have sum : (↑((r+1)+(l+1)) : Fin J) = 0 := by
      rw [Nat.cast_add]
      exact add_eq_zero_iff_eq_neg.mpr e
    have a := congrArg Fin.val sum
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at a
    omega
  have same : ∑ i ∈ B, cost W i = ∑ i ∈ A, cost W i := by
    unfold B
    rw [sum_image (neg_injective.injOn)]
    simp only [symmetry W stationary]
  have front : ∑ i ∈ A, cost W i = ∑ i ∈ range k, ‖v i‖^2 := by
    have inj : Set.InjOn f (range k) := by
      intro i hi j hj h
      have e := congrArg Fin.val h
      rw [val i hi,val j hj] at e
      omega
    unfold A
    rw [sum_image inj]
    exact sum_congr rfl fun i hi => (diag i (mem_range.mp hi)).symm
  have h := (sum_le_sum_of_subset_of_nonneg (f := cost W) inc
    (fun i hi _ => neg_nonneg.mpr (off i (mem_erase.mp hi).1))).trans
      (total_budget W norm stationary)
  rw [sum_union sep,same,front] at h
  linarith

end YMMassGap.StressTiling
