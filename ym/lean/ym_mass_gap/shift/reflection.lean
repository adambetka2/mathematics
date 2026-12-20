module

public import ym_mass_gap.shift.algebra

/-!
# Reflection on a single circular lattice

The endpoint estimate doubles the number of copies of the word. Each
doubling spends another Cauchy–Schwarz inequality and recovers half the
remaining exponent. The interior estimate moves a single empty step
across a Hilbert–Schmidt inner product.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Real
open YMMassGap.Shift.Sheet

namespace YMMassGap.Shift

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Empty slabs of positive integral width. No kernel for the identity
operator is needed. -/
structure Stack (μ : Measure X) [IsProbabilityMeasure μ] where
  s : Move μ
  P : ℕ → Sheet X
  sym : ∀ n, 0 < n → flip (P n) = P n
  slide : ∀ n, 0 < n → Invariant s (P n)
  join : ∀ m n, 0 < m → 0 < n → glue μ (P m) (P n) = P (m+n)

namespace Stack

variable (Q : Stack μ)

/-- The unknown word has width w. The rest of the half-period t is empty. -/
def endSheet (t w : ℕ) (B : Sheet X) := glue μ (Q.P (t-w)) B

def Z (t : ℕ) := size μ (Q.P t)

def loss (t : ℕ) := size μ (changeRow Q.s (Q.P t))

def costEnd (t w : ℕ) (B : Sheet X) := size μ (changeRow Q.s (Q.endSheet t w B))

def repeatWord (B : Sheet X) := glue μ B (flip B)

theorem reflect_end {t w : ℕ} (hw : 0 < w) (ht : 2*w < t) (B : Sheet X) :
    Q.costEnd t w B = scalar μ (changeRow Q.s (Q.P t))
      (changeRow Q.s (Q.endSheet t (2*w) (repeatWord (μ:=μ) B))) := by
  have he : Q.P (t-w) = glue μ (Q.P w) (Q.P (t-2*w)) := by
    rw [Q.join _ _ hw (by omega), show w+(t-2*w) = t-w by omega]
  have move : changeRow Q.s (Q.endSheet t w B) =
      glue μ (Q.P w) (changeRow Q.s (Q.endSheet t (2*w) B)) := by
    unfold endSheet
    rw [he, glue_assoc, row_slide (Q.slide w hw)]
  have up : glue μ (Q.P w) (changeRow Q.s (Q.P (t-w))) = changeRow Q.s (Q.P t) := by
    rw [← row_slide (Q.slide w hw), Q.join _ _ hw (by omega), Nat.add_sub_of_le (by omega)]
  unfold costEnd size
  conv_lhs => rhs; rw [move]
  unfold endSheet repeatWord
  rw [row_glue, right_adjoint, glue_assoc μ (Q.P w), ← row_glue, glue_assoc,
    Sheet.comm, left_adjoint, Q.sym w hw, up, Sheet.comm]

variable [μ.IsOpenPosMeasure]

theorem square_end {t w : ℕ} (hw : 0 < w) (ht : 2*w < t) (B : Sheet X) :
    Q.costEnd t w B ^ 2 ≤ Q.loss t * Q.costEnd t (2*w) (repeatWord (μ:=μ) B) := by
  rw [Q.reflect_end hw ht B]
  exact schwarz_scalar _ _

omit [μ.IsOpenPosMeasure] in
/-- Each gap includes one mandatory empty link on its half, which
costs two extra links per reflected pair at each end. -/
def line (B : Sheet X) (i j : ℕ) :=
  glue μ (Q.P (i+1)) (glue μ B (Q.P (j+1)))

omit [μ.IsOpenPosMeasure] in
theorem line_flip (B : Sheet X) (i j : ℕ) :
    flip (Q.line B i j) = Q.line (flip B) j i := by
  unfold line
  rw [flip_glue, flip_glue, Q.sym _ (by omega), Q.sym _ (by omega), glue_assoc]

omit [μ.IsOpenPosMeasure] in
theorem line_left (B : Sheet X) (i j : ℕ) :
    Q.line B (i+1) j = glue μ (Q.P 1) (Q.line B i j) := by
  unfold line
  rw [← glue_assoc μ (Q.P 1), Q.join 1 _ (by decide) (by omega), Nat.add_comm 1]

omit [μ.IsOpenPosMeasure] in
theorem line_right (B : Sheet X) (i j : ℕ) :
    Q.line B i (j+1) = glue μ (Q.line B i j) (Q.P 1) := by
  unfold line
  rw [glue_assoc, glue_assoc, Q.join _ 1 (by omega) (by decide)]

def row (B : Sheet X) (i j : ℕ) := changeRow Q.s (Q.line B i j)

omit [μ.IsOpenPosMeasure] in
theorem row_left (B : Sheet X) (i j : ℕ) :
    Q.row B (i+1) j = glue μ (Q.P 1) (Q.row B i j) := by
  unfold row
  rw [line_left, row_slide (Q.slide 1 (by decide))]

omit [μ.IsOpenPosMeasure] in
theorem row_right (B : Sheet X) (i j : ℕ) :
    Q.row B i (j+1) = glue μ (Q.row B i j) (Q.P 1) := by
  unfold row
  rw [line_right, row_glue]

omit [μ.IsOpenPosMeasure] in
theorem midpoint (B : Sheet X) (i j : ℕ) :
    scalar μ (Q.row B (i+2) j) (Q.row B i (j+2)) =
      size μ (Q.row B (i+1) (j+1)) := by
  unfold size
  rw [row_left, left_adjoint, Q.sym 1 (by decide), ← row_left,
    Q.row_right B (i+1) (j+1), Sheet.comm, right_adjoint, Q.sym 1 (by decide), ← row_right]

theorem log_convex (B : Sheet X) (i j : ℕ) :
    size μ (Q.row B (i+1) (j+1)) ^ 2 ≤
      size μ (Q.row B (i+2) j) * size μ (Q.row B i (j+2)) := by
  rw [← Q.midpoint]
  exact schwarz_scalar _ _

end Stack

end YMMassGap.Shift
