module

public import MassGap.Descent.Channel
public import MassGap.Descent.Transfer
public import MassGap.Descent.Schur
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open YMMassGap.Bending
namespace YMMassGap.Descent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {N : ℕ} {B M g m : ℝ}

structure Kernel (K : E →L[ℝ] E) where
  size : ℕ → ℕ
  height : ℕ → ℕ
  R : ∀ n, Fin (height n) → Fin (size n) → ℝ
  input : ∀ n, E →ₗ[ℝ] (Fin (size n) → ℝ)
  norm_in : ∀ x, Tendsto (fun n => ∑ i, (input n x i)^2) atTop (nhds (‖x‖^2))
  norm_out : ∀ x, Tendsto (fun n => ∑ r, (∑ i, R n r i * input n x i)^2)
    atTop (nhds (‖K x‖^2))

namespace Kernel
variable {K : E →L[ℝ] E} (D : Kernel K)
def gram (n : ℕ) (i j : Fin (D.size n)) := ∑ r, D.R n r i * D.R n r j

omit [CompleteSpace E] in
theorem form_gram (n : ℕ) (x : Fin (D.size n) → ℝ) :
    form (D.gram n) x = ∑ r, (∑ i, D.R n r i * x i)^2 := by
  simp only [form,gram,Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def frames : Frames K where
  size := D.size
  G := D.gram
  symm := fun n i j => Finset.sum_congr rfl fun r _ => mul_comm _ _
  coeff := fun n => D.input n
  input := D.norm_in
  output := fun x => by simpa only [D.form_gram] using D.norm_out x

def Rows (c : ℝ) := D.frames.Rows c

omit [CompleteSpace E] in
theorem bound {c : ℝ} (hc : 0 ≤ c) (h : D.Rows c) : ‖K‖ ≤ c :=
  D.frames.estimate hc h
end Kernel

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Nontrivial V] (U : Fin 3 → Channel (E →L[ℝ] E) N)
  (oneSide : ∀ i, Kernel (U i).Y) (twoSides : ∀ i, Kernel (U i).Z)

end YMMassGap.Descent
