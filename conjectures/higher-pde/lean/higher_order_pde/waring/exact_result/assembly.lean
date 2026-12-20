module

public import higher_order_pde.waring.exact_result.cancellation

@[expose] public section

/-! The construction is a smooth function of the point and the tensor
value. All derivatives of the target cancel pointwise. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact
open Finset
open scoped ContDiff
open Gromov.Targets

variable {n p : ℕ}

abbrev Row (n p : ℕ) := Index n p ⊕ Index n (p-1)
abbrev Output (n p : ℕ) := Row n p × Fin p
abbrev Input (n p : ℕ) := R n × TenP n p

def width (n p : ℕ) := (symDim n p + symDim n (p-1)) * p

theorem output_card (n p : ℕ) : Fintype.card (Output n p) = width n p := by
  simp [Output, Row, Index, width]

def Design.X (D : Design n p) (a : Row n p) (z : Input n p) : ℝ :=
  match a with
  | .inl j => highX p (D.high.amplitude j z.2) (covector (D.high.vector j) z.1)
  | .inr j => D.compensate j z.2

def Design.Y (D : Design n p) (a : Row n p) (z : Input n p) : ℝ :=
  match a with
  | .inl j => Real.exp (covector (D.high.vector j) z.1)
  | .inr j => covector (D.low.vector j) z.1

def Design.build (D : Design n p) (z : Input n p) (i : Output n p) : ℝ :=
  D.packet.factor i.2 * (D.X i.1 z + node i.2 * D.Y i.1 z)

theorem Design.smoothX (D : Design n p) (a : Row n p) : ContDiff ℝ ∞ (D.X a) := by
  rcases a with j|j
  · have hc := (D.high.amplitude j).contDiff.comp
      (contDiff_snd : ContDiff ℝ ∞ (@Prod.snd (R n) (TenP n p)))
    have he := (covector (D.high.vector j)).contDiff.comp
      (contDiff_fst : ContDiff ℝ ∞ (@Prod.fst (R n) (TenP n p)))
    exact (hc.const_smul (-normal p)).mul (he.const_smul (-((p-1 : ℕ) : ℝ))).exp
  · exact (D.compensate j).contDiff.comp contDiff_snd

theorem Design.smoothY (D : Design n p) (a : Row n p) : ContDiff ℝ ∞ (D.Y a) := by
  rcases a with j|j
  · exact ((covector (D.high.vector j)).contDiff.comp
      (contDiff_fst : ContDiff ℝ ∞ (@Prod.fst (R n) (TenP n p)))).exp
  · exact (covector (D.low.vector j)).contDiff.comp contDiff_fst

theorem Design.smooth (D : Design n p) : ContDiff ℝ ∞ D.build := by
  refine contDiff_pi.mpr fun i => ?_
  exact ((D.smoothX i.1).add ((D.smoothY i.1).const_smul (node i.2))).const_smul
    (D.packet.factor i.2)

def along (c : R n → TenP n p) (x : R n) : Input n p := (x,c x)

theorem along_deriv {c : R n → TenP n p} {x : R n} (h : DifferentiableAt ℝ c x) :
    DifferentiableAt ℝ (along c) x :=
  differentiableAt_id.prodMk h

theorem d_comp {c : R n → TenP n p} {x : R n} (h : DifferentiableAt ℝ c x)
    (w : TenP n p →L[ℝ] ℝ) (i : Fin n) : d1 i (fun z => w (c z)) x = w (d1 i c x) := by
  have he := (w.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  unfold d1
  change fderiv ℝ (w ∘ c) x (basisVector i) = _
  rw [he]
  rfl

theorem Design.coordinate (D : Design n p) {c : R n → TenP n p} {x : R n}
    (h : DifferentiableAt ℝ c x) (a : Row n p) (j : Fin p) (i : Fin n) :
    d1 i (fun y => D.build (along c y) (a,j)) x = D.packet.factor j *
      (d1 i (D.X a ∘ along c) x + node j * d1 i (D.Y a ∘ along c) x) := by
  have hX := ((D.smoothX a).differentiable (by simp) _).comp x (along_deriv h)
  have hY := ((D.smoothY a).differentiable (by simp) _).comp x (along_deriv h)
  have he := ((hX.hasFDerivAt.add (hY.hasFDerivAt.const_mul (node j))).const_mul
    (D.packet.factor j)).fderiv
  unfold d1
  exact (congrArg (fun l : R n →L[ℝ] ℝ => l (basisVector i)) he).trans (by
    simp [smul_eq_mul, mul_add])

/-- One high row contributes the desired tensor entry plus an error
linear in the derivative of the input tensor. -/
theorem Design.high_row (D : Design n p) {c : R n → TenP n p} {x : R n}
    (h : DifferentiableAt ℝ c x) (j : Index n p) (t : SymSlotP n p) (k : Fin p) :
    d1 (repT t k) (D.X (.inl j) ∘ along c) x *
      (∏ m ∈ univ.erase k, d1 (repT t m) (D.Y (.inl j) ∘ along c) x) =
    normal p * ((p-1 : ℕ) : ℝ) * D.high.amplitude j (c x) * veronese p (D.high.vector j) t -
      normal p * D.high.amplitude j (d1 (repT t k) c x) *
        veronese (p-1) (D.high.vector j) (eraseSlot t k) := by
  have he := highX_mixed (fun z => D.high.amplitude j (c z)) x
    ((D.high.amplitude j).differentiableAt.comp x h) (D.high.vector j) t k
  rw [d_comp h] at he
  exact he

theorem Design.low_row (D : Design n p) {c : R n → TenP n p} {x : R n}
    (h : DifferentiableAt ℝ c x) (j : Index n (p-1)) (t : SymSlotP n p) (k : Fin p) :
    d1 (repT t k) (D.X (.inr j) ∘ along c) x *
      (∏ m ∈ univ.erase k, d1 (repT t m) (D.Y (.inr j) ∘ along c) x) =
    D.compensate j (d1 (repT t k) c x) *
      veronese (p-1) (D.low.vector j) (eraseSlot t k) := by
  change d1 (repT t k) (fun z => D.compensate j (c z)) x *
    (∏ m ∈ univ.erase k, d1 (repT t m) (covector (D.low.vector j)) x) = _
  simp_rw [d_comp h,d_covector,prod_erase_eq_veronese]

theorem Design.mixed (D : Design n p) {c : R n → TenP n p} {x : R n}
    (h : DifferentiableAt ℝ c x) (t : SymSlotP n p) (k : Fin p) :
    (∑ a : Row n p, d1 (repT t k) (D.X a ∘ along c) x *
      (∏ m ∈ univ.erase k, d1 (repT t m) (D.Y a ∘ along c) x)) =
    normal p * ((p-1 : ℕ) : ℝ) * c x (repT t) := by
  rw [Fintype.sum_sum_type]
  simp_rw [D.high_row h,D.low_row h]
  rw [sum_sub_distrib,D.cancel,sub_add_cancel,← D.high.reconstruct (c x) t,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Exact identity on the representatives of all symmetric slots. -/
theorem Design.slot (D : Design n p) {c : R n → TenP n p} {x : R n}
    (h : DifferentiableAt ℝ c x) (t : SymSlotP n p) :
    (∑ i : Output n p, D.packet.sign i.2 *
      ∏ k, d1 (repT t k) (fun y => D.build (along c y) i) x) = c x (repT t) := by
  rw [Fintype.sum_prod_type]
  simp_rw [D.coordinate h]
  have hprod (a : Row n p) := D.packet.product D.degree
    (fun k => d1 (repT t k) (D.X a ∘ along c) x)
    (fun k => d1 (repT t k) (D.Y a ∘ along c) x)
  simp_rw [hprod]
  rw [sum_comm]
  simp_rw [D.mixed h]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination c x (repT t) * (normal_exact D.degree)

end HigherOrderPDE.Waring.Exact
