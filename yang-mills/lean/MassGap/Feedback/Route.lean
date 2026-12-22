module

public import MassGap.Feedback.Channels
public import MassGap.Feedback.Formula

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter YMMassGap.Bending
open scoped RealInnerProductSpace
namespace YMMassGap.Feedback

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {K : Submodule ℝ H} [K.HasOrthogonalProjection] {ι : Type*} {S : Spectrum}

structure Blocks (K : Submodule ℝ H) (ι : Type*) (S : Spectrum) (t h : ℝ) where
  slice : Slice H K (corr S h t) (corr S (2*h) t)
  active : Finset ι
  g : ι → H
  cost : ι → ℝ
  displacement : ι → ℝ
  fixed : ∀ i ∈ active, ∀ b ∈ K, ⟪b,g i⟫ = 0
  orthogonal : ∀ i ∈ active, ∀ j ∈ active, i ≠ j → ⟪g i,g j⟫ = 0
  observed : ∀ i ∈ active, ⟪slice.mid,g i⟫ = ‖g i‖^2
  local_bound : ∀ i ∈ active, Real.exp (-(2*h*cost i))*displacement i ≤ 4*‖g i‖^2

def Blocks.signal {t h : ℝ} (B : Blocks K ι S t h) :=
  ∑ i ∈ B.active, Real.exp (-(2*h*B.cost i))*B.displacement i

theorem Blocks.bound {t h : ℝ} (B : Blocks K ι S t h) :
    B.signal ≤ 4 * flexibility K B.slice.mid :=
  summed_exchange K B.slice.mid B.active B.g B.fixed B.orthogonal B.observed
    h B.cost B.displacement B.local_bound

theorem from_blocks {δ : ℝ}
    (ht : ∃ᶠ t in atTop, ∃ h > 0, ∃ B : Blocks K ι S t h, 4*δ*h ≤ B.signal) :
    δ ≤ S.edge := by
  refine adaptive S (ht.mono ?_)
  rintro t ⟨h,hh,B,hb⟩
  exact ⟨h,hh,by linarith only [hb,B.bound,residual_trial S B.slice]⟩

theorem from_blocks_sector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {m δ : ℝ} (hp : Descent.Completion.HasPackets V m S.edge)
    (ht : ∃ᶠ t in atTop, ∃ h > 0, ∃ B : Blocks K ι S t h, 4*δ*h ≤ B.signal) :
    δ/2 ≤ m := by
  linarith only [from_blocks ht,Descent.Completion.threshold hp]

end YMMassGap.Feedback
