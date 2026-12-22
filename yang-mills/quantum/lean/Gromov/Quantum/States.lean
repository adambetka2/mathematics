module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Gromov.Quantum
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Matrix Module

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev Herm (ι : Type*) := selfAdjoint.submodule ℝ (Mat ι)

theorem dim_herm (ι : Type*) [Fintype ι] :
    finrank ℝ (Herm ι) = Fintype.card ι ^ 2 := by
  have : FiniteDimensional ℝ (selfAdjoint (Mat ι)) :=
    inferInstanceAs (FiniteDimensional ℝ (Herm ι))
  have h := (imaginaryPart (A := Mat ι)).finrank_range_add_finrank_ker
  rw [ker_imaginaryPart, LinearMap.range_eq_top.mpr imaginaryPart_surjective, finrank_top] at h
  change finrank ℝ (Herm ι) + finrank ℝ (Herm ι) = finrank ℝ (Matrix ι ι ℂ) at h
  rw [finrank_matrix, Complex.finrank_real_complex] at h
  rw [sq]
  omega

variable {ι : Type*} [Fintype ι]

def realTrace (ι : Type*) [Fintype ι] : Herm ι →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((traceLinearMap ι ℝ ℂ).comp (Herm ι).subtype)

abbrev Variation (ι : Type*) [Fintype ι] := (realTrace ι).ker

def matrix (ι : Type*) [Fintype ι] : Variation ι →ₗ[ℝ] Mat ι :=
  (Herm ι).subtype.comp (Variation ι).subtype

theorem matrix_injective : Function.Injective (matrix ι) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem hermitian (x : Variation ι) : IsSelfAdjoint (matrix ι x) := x.val.property

@[simp] theorem traceless (x : Variation ι) : (matrix ι x).trace = 0 := by
  apply Complex.ext
  · exact x.property
  · apply Complex.conj_eq_iff_im.mp
    change star (matrix ι x).trace = _
    rw [← trace_conjTranspose, ← star_eq_conjTranspose, (hermitian x).star_eq]

theorem dimension (ι : Type*) [Fintype ι] [Nonempty ι] :
    finrank ℝ (Variation ι) + 1 = Fintype.card ι ^ 2 := by
  classical
  have hs : Function.Surjective (realTrace ι) := by
    intro r
    let i := Classical.arbitrary ι
    refine ⟨⟨single i i (r : ℂ), ?_⟩, ?_⟩
    · change (single i i (r : ℂ))ᴴ = _
      simp
    · change (single i i (r : ℂ)).trace.re = _
      simp
  have h := (realTrace ι).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, dim_herm, add_comm] at h
  exact h

def State (ρ : Mat ι) : Prop := 0 ≤ ρ ∧ ρ.trace = 1

def readout (A : Mat ι) : Variation ι →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((traceLinearMap ι ℝ ℂ).comp
    ((LinearMap.mulLeft ℝ A).comp (matrix ι)))

theorem expectation (A ρ : Mat ι) (x : Variation ι) :
    (A * (ρ + matrix ι x)).trace.re = (A * ρ).trace.re + readout A x := by
  rw [mul_add, trace_add, Complex.add_re]
  rfl

theorem coordinates {ρ σ : Mat ι} (hρ : State ρ) (hσ : State σ) :
    ∃! x : Variation ι, ρ + matrix ι x = σ := by
  let y : Herm ι := ⟨σ - ρ, (IsSelfAdjoint.of_nonneg hσ.1).sub (.of_nonneg hρ.1)⟩
  have hy : y ∈ Variation ι := by
    change (σ - ρ).trace.re = 0
    simp [trace_sub, hρ.2, hσ.2]
  refine ⟨⟨y, hy⟩, show ρ + (σ - ρ) = σ from add_sub_cancel .., fun z hz => ?_⟩
  apply matrix_injective
  exact eq_sub_of_add_eq' hz

variable [DecidableEq ι]

theorem margin [Nonempty ι] {ρ : Mat ι} (hp : ρ.PosDef) :
    ∃ r : ℝ, 0 < r ∧ algebraMap ℝ (Mat ι) r ≤ ρ := by
  have h := isHermitian_iff_isSelfAdjoint.mp hp.isHermitian
  exact (CFC.exists_pos_algebraMap_le_iff ρ h).mpr
    ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) ρ h).mp hp.isStrictlyPositive)

theorem state_ball {ρ : Mat ι} (hρ : State ρ) {r : ℝ}
    (hr : algebraMap ℝ (Mat ι) r ≤ ρ) {x : Variation ι} (hx : ‖x‖ ≤ r) :
    State (ρ + matrix ι x) := by
  have h : algebraMap ℝ (Mat ι) ‖matrix ι x‖ ≤ ρ :=
    (algebraMap_mono (Mat ι) (show ‖matrix ι x‖ ≤ r from hx)).trans hr
  refine ⟨?_, by rw [trace_add, traceless, add_zero, hρ.2]⟩
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp ((neg_le_neg h).trans (hermitian x).neg_algebraMap_norm_le_self)

end Gromov.Quantum
