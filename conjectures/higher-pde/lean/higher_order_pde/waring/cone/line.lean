module

public import higher_order_pde.waring.cone.moving

@[expose] public section

/-! Lower bound for nonlinear rules on a strip. Only the identity
near the zero data and smoothness along the zero section are used. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

abbrev Plane := ℝ × ℝ

def e : Plane := (1,0)
def v : Plane := (0,1)

def Strip (p : ℕ) (H : Plane → R q) :=
  ∀ x c : ℝ, |c| < 1 → ContDiffAt ℝ ∞ H (x,c) ∧
    ∀ b : ℝ, powerSum p (fderiv ℝ H (x,c) (1,b)) = c

def field (H : Plane → R q) (w : Plane) (x : ℝ) :=
  fderiv ℝ H (x,0) w

variable {H : Plane → R q}

lemma Strip.base (h : Strip p H) (x : ℝ) :
    ContDiffAt ℝ ∞ H (x,0) := (h x 0 (by simp)).1

lemma Strip.partial (h : Strip p H) (w : Plane) (x : ℝ) :
    HasDerivAt (field H w) (fderiv ℝ (fderiv ℝ H) (x,0) e w) x := by
  have hd := ((h.base x).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he : HasDerivAt (fun t : ℝ => (t,(0:ℝ))) e x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)
  unfold field
  simpa [Function.comp_def] using (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w _)).comp_hasDerivAt x he

lemma Strip.null (h : Strip p H) (x : ℝ) : Null p (field H e x) (field H v x) := by
  intro b
  have hh := (h x 0 (by simp)).2 b
  rw [show ((1,b) : Plane) = e + b • v by ext <;> simp [e,v],map_add,map_smul] at hh
  exact hh

lemma Strip.motion (h : Strip p H) (x : ℝ) :
    fderiv ℝ (powerSum p) (field H e x) (deriv (field H v) x) = 1 := by
  rw [(h.partial v x).deriv,(h.base x).isSymmSndFDerivAt (by simp) e v]
  have hd := ((h.base x).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hv : HasDerivAt (fun t : ℝ => (x,t)) v 0 :=
    (hasDerivAt_const (0:ℝ) x).prodMk (hasDerivAt_id' (0:ℝ))
  have ht := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) e _)).comp_hasDerivAt 0 hv
  have he := ((power_smooth p q).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 ht
  have hh : (fun t : ℝ => powerSum p (fderiv ℝ H (x,t) e)) =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht
    exact (h x t (by simpa [Metric.mem_ball,Real.dist_eq] using ht)).2 0
  simpa [field] using he.unique ((hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq hh)

theorem lower (h : Strip p H) (hp : 0 < p) : p + 2 ≤ q :=
  null_motion hp (continuous_iff_continuousAt.mpr fun x => (h.partial e x).continuousAt)
    (fun x => (h.partial v x).differentiableAt) h.null
    (fun x => (h.motion x).trans_ne one_ne_zero)

end HigherOrderPDE.Waring.Cone
