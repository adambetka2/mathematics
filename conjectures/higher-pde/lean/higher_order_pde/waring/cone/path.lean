module

public import higher_order_pde.waring.cone.embedding

@[expose] public section

/-! Mixed derivatives give a support-preserving order-zero inverse
for the linearization at every member of a pointwise section. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

open HigherOrderPDE.Waring.Exact

abbrev PathSpace (n : ℕ) := ℝ × R n

def axis (n : ℕ) : PathSpace n := (1,0)

def velocity (F : PathSpace n → R q) (x : R n) :=
  fderiv ℝ F (0,x) (axis n)

theorem velocity_smooth {F : PathSpace n → R q} (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (velocity F) :=
  ((hf.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

theorem path_d1 (F : PathSpace n → R q) (hf : ContDiff ℝ ∞ F)
    (x : R n) (i : Fin n) (s : ℝ) :
    d1 i (fun y => F (s,y)) x = fderiv ℝ F (s,x) (0,basisVector i) := by
  have hh := ((hf.differentiable (by simp) _).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))).fderiv
  unfold d1
  change fderiv ℝ (F ∘ fun y => (s,y)) x _ = _
  exact DFunLike.congr_fun hh (basisVector i)

theorem path_mixed {F : PathSpace n → R q} (hf : ContDiff ℝ ∞ F) (x : R n) (i : Fin n) :
    HasDerivAt (fun s : ℝ => d1 i (fun y => F (s,y)) x) (d1 i (velocity F) x) 0 := by
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (0,x)).hasFDerivAt
  have h₁ : HasDerivAt (fun t : ℝ => (t,x)) (axis n) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have he := (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (0,basisVector i) _)).comp_hasDerivAt 0 h₁
  have h₂ := ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  have hg := congrArg (fun L : R n →L[ℝ] R q => L (basisVector i))
    ((hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (axis n) _)).comp x h₂).fderiv
  change fderiv ℝ (velocity F) x _ = _ at hg
  have hm : d1 i (velocity F) x = fderiv ℝ (fderiv ℝ F) (0,x) (0,basisVector i) (axis n) := by
    simpa [d1] using hg
  simp_rw [path_d1 F hf x i]
  rw [hm,(hf.contDiffAt (x := (0,x))).isSymmSndFDerivAt (by simp) (0,basisVector i) (axis n)]
  simpa [Function.comp_def] using he

theorem path_variation {F : PathSpace n → R q} (hf : ContDiff ℝ ∞ F)
    (x : R n) (I : Fin p → Fin n) :
    HasDerivAt (fun s : ℝ => PhiP p (fun y => F (s,y)) x I)
      (linPhiP p (fun y => F (0,y)) (velocity F) x I) 0 := by
  unfold PhiP linPhiP
  apply HasDerivAt.fun_sum
  intro a _
  let g (i : Fin p) (s : ℝ) := d1 (I i) (fun y => F (s,y)) x a
  have hd (i : Fin p) : HasDerivAt (g i) (d1 (I i) (velocity F) x a) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a).hasFDerivAt.comp_hasDerivAt 0
      (path_mixed hf x (I i))
  have hh := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => hd i)
  simp only [smul_eq_mul] at hh
  convert hh using 1
  apply sum_congr rfl
  intro k _
  exact mul_comm _ _

end HigherOrderPDE.Waring.Cone
