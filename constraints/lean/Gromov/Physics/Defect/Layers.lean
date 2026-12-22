module

public import Gromov.Physics.Defect.Jets

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Defect
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors Frames Obstruction

variable (F : Expansion) (t r : ℝ) (x : Vec 3)

def n₂ := F.n2 t x + r * (F.n3 t x + r * F.n4 t x)
def n₁ := F.n1 t x + r * n₂ F t r x
def v₁ := F.v1 t x + r • (F.v2 t x + r • (F.v3 t x + r • F.v4 t x))
def h₃ := hes F.n3 t x + r • hes F.n4 t x
def z₃ := jac F.v3 t x + r • jac F.v4 t x
def z₂ := jac F.v2 t x + r • z₃ F t r x

variable {F}

lemma pd4 (r c : ℝ) {a b d e : Vec 3 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e)
    (x : Vec 3) (i : Fin 3) :
    pderiv i (fun y => c+r*(a y+r*(b y+r*(d y+r*e y)))) x =
      r*(pderiv i a x + r*(pderiv i b x + r*(pderiv i d x + r*pderiv i e x))) := by
  have ha' := ha.differentiable (by simp) x
  have hb' := hb.differentiable (by simp) x
  have hd' := hd.differentiable (by simp) x
  have he' := he.differentiable (by simp) x
  have h₃ := hd'.fun_add (he'.const_mul r)
  have h₂ := hb'.fun_add (h₃.const_mul r)
  have h₁ := ha'.fun_add (h₂.const_mul r)
  rw [pderiv_add i (differentiableAt_const c) (h₁.const_mul r),pderiv_const,zero_add,
    pderiv_const_mul i r h₁,pderiv_add i ha' (h₂.const_mul r),
    pderiv_const_mul i r h₂,pderiv_add i hb' (h₃.const_mul r),
    pderiv_const_mul i r h₃,pderiv_add i hd' (he'.const_mul r),pderiv_const_mul i r he']

theorem derivative_v (h : Regular F) (i j : Fin 3) :
    pderiv i (fun y => V F t r y j) x =
      (r • (jac F.v1 t x + r • z₂ F t r x)) i j :=
  pd4 r (F.v0 t j) (contDiff_pi.mp (h.v1.at_t t) j) (contDiff_pi.mp (h.v2.at_t t) j)
    (contDiff_pi.mp (h.v3.at_t t) j) (contDiff_pi.mp (h.v4.at_t t) j) x i

theorem derivative_n (h : Regular F) (hc : Cancels F) (i j : Fin 3) :
    pderiv i (pderiv j (N F t r)) x =
      (r^2 • (hes F.n2 t x + r • h₃ F t r x)) i j := by
  have hn₁ := h.n1.at_t t
  have hn₂ := h.n2.at_t t
  have hn₃ := h.n3.at_t t
  have hn₄ := h.n4.at_t t
  have he : pderiv i (pderiv j (F.n1 t)) x = 0 := hc.linear t x i j
  have hfirst : pderiv j (N F t r) =
      fun y => 0+r*(pderiv j (F.n1 t) y+r*(pderiv j (F.n2 t) y+
        r*(pderiv j (F.n3 t) y+r*pderiv j (F.n4 t) y))) := by
    funext y
    rw [zero_add]
    exact pd4 r _ hn₁ hn₂ hn₃ hn₄ y j
  rw [hfirst, pd4 r 0 (pderiv_contDiff j hn₁) (pderiv_contDiff j hn₂)
    (pderiv_contDiff j hn₃) (pderiv_contDiff j hn₄),he,zero_add,pow_two,← smul_smul]
  rfl

end Gromov.Physics.Defect
