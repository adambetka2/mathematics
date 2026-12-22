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

theorem run_of_rows (hb : Budget N B M) (hw : ∀ i, (U i).Translation)
    (hy : ∀ i, (oneSide i).Rows (M/3)) (hz : ∀ i, (twoSides i).Rows (B/9)) (i : Fin 3) :
    Run N B M (U i).F := by
  apply (U i).run hb _ _ (hw i)
  · linarith only [(oneSide i).bound (by linarith [hb.high] : 0 ≤ M/3) (hy i)]
  · linarith only [(twoSides i).bound (by linarith [hb.low] : 0 ≤ B/9) (hz i)]

theorem fixed_scale (S : Data X) (hb : Budget N B M) (hw : ∀ i, (U i).Translation)
    (hy : ∀ i, (oneSide i).Rows (M/3)) (hz : ∀ i, (twoSides i).Rows (B/9))
    (ho : S.Observed (fun i => (U i).F)) (ht : S.Reads g)
    (hp : Completion.HasPackets V m g) :
    1/2 ≤ g ∧ 1/4 ≤ m :=
  S.gap ho (run_of_rows U oneSide twoSides hb hw hy hz) ht hp

theorem normal {A : Type*} [AddCommGroup A] [Module ℝ A]
    {J : Jet A} {L : ℝ → Submodule ℝ A} (hl : BandLaw J L)
    (S : Data X) (hb : Budget N B M) (hw : ∀ i, (U i).Translation)
    (hy : ∀ i, (oneSide i).Rows (M/3)) (hz : ∀ i, (twoSides i).Rows (B/9))
    (ho : S.Observed (fun i => (U i).F))
    (faithful : ∀ b : ℝ, 0 < b → b < 1/2 →
      (∀ᵐ x ∂S.μ, 0 < S.E x → S.E x ≤ b → S.density x = 0) → J.T00 ∈ L b) :
    Quiet L (J.response 0) (1/2) := by
  apply (normal_iff_energy hl _).mpr
  intro b hb' hh
  apply faithful b hb' hh
  filter_upwards [S.silent ho (run_of_rows U oneSide twoSides hb hw hy hz),S.density_nonneg]
    with x hx h0
  intro he he'
  exact le_antisymm (le_of_not_gt fun h => hx ⟨he,he'.trans hh.le,h⟩) h0

end YMMassGap.Descent
