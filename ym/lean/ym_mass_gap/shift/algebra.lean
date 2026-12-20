module

public import ym_mass_gap.torus.resolution
public import ym_mass_gap.shift.kernel

/-! # Real continuous slab kernels

A compact-space calculation with no transfer eigenbasis. The real and
imaginary parts of a complex insertion can be treated separately.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Shift

abbrev Sheet (X : Type) [TopologicalSpace X] := C(X × X, ℝ)

namespace Sheet

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def entry (A : Sheet X) (x y : X) := A (x,y)

def flip (A : Sheet X) : Sheet X :=
  ⟨fun p => A (p.2,p.1), A.continuous.comp continuous_swap⟩

omit [MeasurableSpace X] in
@[simp] theorem flip_flip (A : Sheet X) : flip (flip A) = A := rfl

structure Move (μ : Measure X) where
  S : C(X,X)
  pres : MeasurePreserving S μ μ

def slide {μ : Measure X} (s : Move μ) (A : Sheet X) : Sheet X :=
  ⟨fun p => A (s.S p.1,p.2), A.continuous.comp
    ((s.S.continuous.comp continuous_fst).prodMk continuous_snd)⟩

def changeRow {μ : Measure X} (s : Move μ) (A : Sheet X) := slide s A - A

def changeBoth {μ : Measure X} (s : Move μ) (A : Sheet X) :=
  slide s (flip (slide s (flip A))) - A

def Invariant {μ : Measure X} (s : Move μ) (A : Sheet X) :=
  ∀ x y, A (s.S x,s.S y) = A (x,y)

def scalar (μ : Measure X) (A B : Sheet X) := dot (μ.prod μ) A B

def size (μ : Measure X) (A : Sheet X) := scalar μ A A

theorem size_nonneg (μ : Measure X) (A : Sheet X) : 0 ≤ size μ A := dot_nn _ _

theorem comm (μ : Measure X) (A B : Sheet X) : scalar μ A B = scalar μ B A :=
  swap _ _

variable [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]

def glue (A B : Sheet X) : Sheet X :=
  ⟨fun p => Torus.compose μ (entry A) (entry B) p.1 p.2,
    Torus.compose_cont (A:=entry A) (B:=entry B) A.continuous B.continuous⟩

omit [SecondCountableTopology X] in
theorem glue_apply (A B : Sheet X) (x y : X) :
    glue μ A B (x,y) = ∫ z, A (x,z) * B (z,y) ∂μ := rfl

theorem scalar_eq (A B : Sheet X) :
    scalar μ A B = ∫ x, ∫ y, A (x,y) * B (x,y) ∂μ ∂μ :=
  integral_prod _ (ci (A.continuous.mul B.continuous))

theorem size_eq (A : Sheet X) : size μ A = hs μ (entry A) := scalar_eq μ A A

theorem flip_scalar (A B : Sheet X) :
    scalar μ (flip A) (flip B) = scalar μ A B := by
  rw [scalar_eq, scalar_eq]
  exact integral_integral_swap (f:=fun x y => A (y,x) * B (y,x))
    (ci ((flip A).continuous.mul (flip B).continuous))

theorem flip_size (A : Sheet X) : size μ (flip A) = size μ A := flip_scalar μ A A

omit [SecondCountableTopology X] in
theorem flip_glue (A B : Sheet X) : flip (glue μ A B) = glue μ (flip B) (flip A) := by
  ext ⟨x,y⟩
  change glue μ A B (y,x) = _
  rw [glue_apply,glue_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem glue_assoc (A B C : Sheet X) :
    glue μ (glue μ A B) C = glue μ A (glue μ B C) := by
  ext ⟨x,y⟩
  simp only [glue_apply]
  simp_rw [← integral_mul_const, ← integral_const_mul, mul_assoc]
  have h : Continuous (fun p : X × X => A (x,p.2) * (B (p.2,p.1) * C (p.1,y))) :=
    (A.continuous.comp (continuous_const.prodMk continuous_snd)).mul
      ((flip B).continuous.mul (C.continuous.comp (continuous_fst.prodMk continuous_const)))
  exact integral_integral_swap (f:=fun u v => A (x,v) * (B (v,u) * C (u,y))) (ci h)

theorem left_adjoint (A B C : Sheet X) :
    scalar μ (glue μ A B) C = scalar μ B (glue μ (flip A) C) := by
  rw [← flip_scalar, ← flip_scalar μ B, scalar_eq, scalar_eq]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change (∫ x, glue μ A B (x,y) * C (x,y) ∂μ) =
    ∫ z, B (z,y) * glue μ (flip A) C (z,y) ∂μ
  simp only [glue_apply]
  have h : Continuous (fun p : X × X => A p * B (p.2,y) * C (p.1,y)) :=
    (A.continuous.mul (B.continuous.comp (continuous_snd.prodMk continuous_const))).mul
      (C.continuous.comp (continuous_fst.prodMk continuous_const))
  simp_rw [← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap (f:=fun x z => A (x,z) * B (z,y) * C (x,y)) (ci h)]
  exact integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae
    (Eventually.of_forall fun x => by
      change A (x,z) * B (z,y) * C (x,y) = B (z,y) * (A (x,z) * C (x,y))
      ring))

theorem right_adjoint (A B C : Sheet X) :
    scalar μ (glue μ A B) C = scalar μ A (glue μ C (flip B)) := by
  rw [← flip_scalar, ← flip_scalar μ A (glue μ C (flip B)), flip_glue, left_adjoint,
    flip_glue, flip_flip]

theorem sub_bound (A B : Sheet X) : size μ (A-B) ≤ 2*(size μ A + size μ B) := by
  unfold size scalar dot
  erw [← integral_add (ci (A.continuous.mul A.continuous))
    (ci (B.continuous.mul B.continuous)), ← integral_const_mul]
  apply integral_mono (ci ((A-B).continuous.mul (A-B).continuous))
    (ci (by fun_prop))
  intro p
  change (A p - B p) * (A p - B p) ≤ 2 * (A p*A p + B p*B p)
  nlinarith only [sq_nonneg (A p + B p)]

variable {μ}

theorem slide_size (s : Move μ) (A : Sheet X) : size μ (slide s A) = size μ A := by
  rw [size_eq, size_eq]
  exact shifted_hs (K:=entry A) A.continuous s.pres

theorem row_bound (s : Move μ) (A : Sheet X) : size μ (changeRow s A) ≤ 4 * size μ A := by
  have b := sub_bound μ (slide s A) A
  rw [slide_size] at b
  unfold changeRow
  linarith only [b]

theorem both_bound (s : Move μ) (A : Sheet X) :
    size μ (changeBoth s A) ≤ 2*(size μ (changeRow s A) + size μ (changeRow s (flip A))) := by
  have b := sub_bound μ (slide s (flip (changeRow s (flip A)))) (-changeRow s A)
  have he : slide s (flip (changeRow s (flip A))) - -changeRow s A = changeBoth s A := by
    ext ⟨x,y⟩
    change A (s.S x,s.S y) - A (s.S x,y) - -(A (s.S x,y) - A (x,y)) =
      A (s.S x,s.S y) - A (x,y)
    ring
  have neg (B : Sheet X) : size μ (-B) = size μ B := by
    simp [size,scalar,dot]
  rw [he, slide_size, flip_size, neg, add_comm] at b
  exact b

omit [SecondCountableTopology X] in
theorem row_glue (s : Move μ) (A B : Sheet X) :
    changeRow s (glue μ A B) = glue μ (changeRow s A) B := by
  ext ⟨x,y⟩
  change glue μ A B (s.S x,y) - glue μ A B (x,y) = ∫ z, (A (s.S x,z) - A (x,z)) * B (z,y) ∂μ
  simp only [glue_apply,sub_mul]
  have h (u : X) : Continuous (fun z => A (u,z) * B (z,y)) :=
    (A.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (B.continuous.comp (continuous_id.prodMk continuous_const))
  exact (integral_sub (ci (h _)) (ci (h _))).symm

omit [SecondCountableTopology X] in
theorem row_slide {s : Move μ} {A : Sheet X} (h : Invariant s A) (B : Sheet X) :
    changeRow s (glue μ A B) = glue μ A (changeRow s B) := by
  ext ⟨x,y⟩
  change glue μ A B (s.S x,y) - glue μ A B (x,y) =
    ∫ z, A (x,z) * (B (s.S z,y) - B (z,y)) ∂μ
  have h1 (u) : Continuous (fun z => A (u,z) * B (z,y)) :=
    (A.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (B.continuous.comp (continuous_id.prodMk continuous_const))
  have h2 : Continuous (fun z => A (x,z) * B (s.S z,y)) :=
    (A.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (B.continuous.comp (s.S.continuous.prodMk continuous_const))
  simp only [glue_apply,mul_sub]
  rw [← subst_integral s.pres (h1 (s.S x)), integral_sub (ci h2) (ci (h1 x))]
  simp only [h _ _]

theorem schwarz_scalar [μ.IsOpenPosMeasure] (A B : Sheet X) :
    scalar μ A B ^ 2 ≤ size μ A * size μ B := schwarz A.continuous B.continuous

end Sheet

end YMMassGap.Shift
