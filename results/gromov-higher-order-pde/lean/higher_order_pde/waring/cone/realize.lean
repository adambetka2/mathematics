module

public import higher_order_pde.waring.cone.curve

@[expose] public section

/-! A smooth formula on the complement of zero in the data coordinate.
The full multilinear pullback is computed before making any restriction to sections. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

variable (K : Knots p)

def Knots.normalize (z : Plane) : Plane := (z.1,root p (z.2 / K.scale z.1))

def Knots.realize : Plane → R (p+1) := K.raw ∘ K.normalize

lemma Knots.normalize_smooth (hp : 2 ≤ p) {z : Plane} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ K.normalize z := by
  refine contDiffAt_fst.prodMk ?_
  have hsc : ContDiffAt ℝ ∞ (fun w : Plane => K.scale w.1) z :=
    (K.scale_smooth.comp contDiff_fst).contDiffAt
  exact (root_smooth p (div_ne_zero hz (K.scale_ne hp z.1))).comp z
    (contDiffAt_snd.div hsc (K.scale_ne hp z.1))

theorem Knots.realize_smooth (hp : 2 ≤ p) {z : Plane} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ K.realize z :=
  K.raw_smooth.contDiffAt.comp z (K.normalize_smooth hp hz)

lemma Knots.normalize_fst (hp : 2 ≤ p) {z : Plane} (hz : z.2 ≠ 0) (w : Plane) :
    (fderiv ℝ K.normalize z w).1 = w.1 := by
  have hh := ((K.normalize_smooth hp hz).differentiableAt (by simp)).hasFDerivAt.fst
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_id (𝕜 := ℝ) z).fst) w

theorem Knots.identity (hp : 2 ≤ p) (ho : Odd p) {z : Plane} (hz : z.2 ≠ 0)
    (w : Fin p → Plane) :
    (∑ i, ∏ j, fderiv ℝ K.realize z (w j) i) = z.2 * ∏ j, (w j).1 := by
  rw [realize,fderiv_comp _ (K.raw_smooth.differentiable (by simp) _)
    ((K.normalize_smooth hp hz).differentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply]
  rw [K.raw_identity ho.pos (K.normalize z) (fun j => fderiv ℝ K.normalize z (w j))]
  simp_rw [K.normalize_fst hp hz]
  rw [normalize,root_pow ho,mul_div_cancel₀ _ (K.scale_ne hp z.1)]

end HigherOrderPDE.Waring.Cone
