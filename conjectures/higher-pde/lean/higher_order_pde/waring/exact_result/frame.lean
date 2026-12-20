module

public import higher_order_pde.waring.openness
public import higher_order_pde.waring.exact_result.packet
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! Two independent Veronese bases. A single basis in degree p-1 will
cancel derivatives coming from every direction in degree p. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact
open Finset
open scoped ContDiff
open Gromov.Targets

variable {n p : ℕ}

abbrev Index (n d : ℕ) := Fin (symDim n d)
abbrev Slots (n d : ℕ) := SymSlotP n d → ℝ

structure Frame (n d : ℕ) where
  vector : Index n d → R n
  read : Slots n d →L[ℝ] (Index n d → ℝ)
  expand : ∀ a t, ∑ i, read a i * veronese d (vector i) t = a t

theorem frame_exists (hn : 0 < n) (d : ℕ) : Nonempty (Frame n d) := by
  classical
  obtain ⟨v,hv⟩ := veronese_basis_exists (n := n) d
  have hc : Fintype.card (Index n d) = Module.finrank ℝ (Slots n d) := by
    unfold Slots Index
    rw [Fintype.card_fin,Module.finrank_pi,symSlotP_card]
  have hpos : 0 < symDim n d := Nat.choose_pos (by omega)
  let : Nonempty (Index n d) := ⟨⟨0,hpos⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hv hc
  refine ⟨⟨v,B.equivFun.toContinuousLinearEquiv.toContinuousLinearMap,?_⟩⟩
  intro a t
  have hh := congrFun (B.sum_equivFun a) t
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  simpa [B] using hh

def covector (v : R n) : R n →L[ℝ] ℝ :=
  ∑ i, v i • (ContinuousLinearMap.proj i : R n →L[ℝ] ℝ)

theorem covector_apply (v x : R n) : covector v x = ∑ i, v i * x i := by
  simp [covector]

theorem d_covector (v : R n) (x : R n) (i : Fin n) : d1 i (covector v) x = v i := by
  rw [d1,ContinuousLinearMap.fderiv,covector_apply]
  simp [basisVector,Pi.single_apply]

theorem tensor_product (w : R n) (I : Fin p → Fin n) :
    veronese p w (symOfTuple I) = ∏ i, w (I i) := by
  obtain ⟨σ,hσ⟩ := exists_perm_of_symOfTuple_eq (I := repT (symOfTuple I)) (J := I)
    (symOfTuple_repT _)
  unfold veronese
  have h := Equiv.prod_comp σ (fun i => w (repT (symOfTuple I) i))
  have hh (i : Fin p) : repT (symOfTuple I) (σ i) = I i := congrFun hσ i
  simp_rw [hh] at h
  exact h.symm

def restrictTensor (n p : ℕ) : TenP n p →L[ℝ] Slots n p :=
  ContinuousLinearMap.pi (fun t => slotP t)

def Frame.amplitude (B : Frame n p) (j : Index n p) : TenP n p →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (B.read.comp (restrictTensor n p))

theorem Frame.reconstruct (B : Frame n p) (c : TenP n p) (t : SymSlotP n p) :
    ∑ j, B.amplitude j c * veronese p (B.vector j) t = c (repT t) :=
  B.expand (restrictTensor n p c) t

/-- Left inverse for the family of linear coordinates, by contracting a
coordinate tensor in all but one slot. -/
theorem Frame.left (B : Frame n p) (hp : 0 < p) :
    ∃ b : Fin n → Index n p → ℝ, ∀ (x : R n) i,
      ∑ j, b i j * covector (B.vector j) x = x i := by
  cases p with
  | zero => omega
  | succ d =>
    let a (i : Fin n) := B.read (veronese (d+1) (basisVector i))
    have hh (i k : Fin n) :
        ∑ j, a i j * (B.vector j i)^d * B.vector j k = basisVector i k := by
      let I : Fin (d+1) → Fin n := Fin.cons k (fun _ => i)
      have h := B.expand (veronese (d+1) (basisVector i)) (symOfTuple I)
      have hr (w : R n) : veronese (d+1) w (symOfTuple I) = w k * (w i)^d := by
        rw [tensor_product, Fin.prod_univ_succ]
        simp [I]
      simp_rw [hr] at h
      rw [show basisVector i i = 1 by simp [basisVector],one_pow,mul_one] at h
      refine Eq.trans ?_ h
      apply sum_congr rfl
      intro j _
      unfold a
      ring
    refine ⟨fun i j => a i j * (B.vector j i)^d,?_⟩
    intro x i
    simp_rw [covector_apply,mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ k, basisVector i k * x k := by
        apply sum_congr rfl
        intro k _
        rw [← hh i k, sum_mul]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by simp [basisVector,Pi.single_apply]

end HigherOrderPDE.Waring.Exact
