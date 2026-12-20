module

public import higher_order_pde.waring.cone.path

@[expose] public section

/-! Every smooth pointwise section differentiates to a pointwise right
inverse on the full space of smooth symmetric perturbations. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

open HigherOrderPDE.Waring.Exact

def delta (H : Input n p → R q) (c h : R n → TenP n p) (x : R n) :=
  fderiv ℝ H (x,c x) (0,h x)

def path (H : Input n p → R q) (c h : R n → TenP n p) (z : PathSpace n) :=
  H (z.2,c z.2 + z.1 • h z.2)

variable {H : Input n p → R q} {c h : R n → TenP n p}

lemma path_smooth (hH : ContDiff ℝ ∞ H) (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (path H c h) := by
  unfold path
  fun_prop

lemma delta_reg (hH : ContDiff ℝ ∞ H) (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (delta H c h) :=
  ((hH.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_id.prodMk hc)).clm_apply (contDiff_const.prodMk hh)

lemma delta_support (H : Input n p → R q) (c : R n → TenP n p)
    {x : R n} (hz : h x = 0) : delta H c h x = 0 := by
  simp [delta,hz]
  exact map_zero _

lemma path_velocity (hH : ContDiff ℝ ∞ H) (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h) :
    velocity (path H c h) = delta H c h := by
  funext x
  have h₁ : HasDerivAt (fun t : ℝ => (t,x)) (axis n) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have h₂ : HasDerivAt (fun t : ℝ => (x,c x + t • h x)) (0,h x) 0 := by
    have hs : HasDerivAt (fun t : ℝ => c x + t • h x) (h x) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (h x)).const_add (c x))
    exact (hasDerivAt_const (0:ℝ) x).prodMk hs
  have hd := ((path_smooth hH hc hh).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h₁
  have he := (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h₂
  simpa [delta,velocity] using hd.unique he

theorem pointwise_linearization (hH : ContDiff ℝ ∞ H) (he : SectionAt p H)
    (hc : ContDiff ℝ ∞ c) (hs : ∀ x, IsSymTen (c x))
    (hh : ContDiff ℝ ∞ h) (ht : ∀ x, IsSymTen (h x)) :
    linPhiP p (realize H c) (delta H c h) = h := by
  funext x I
  have hu := path_variation (path_smooth hH hc hh) x I
  have ha (s : ℝ) : PhiP p (fun y => path H c h (s,y)) x = c x + s • h x :=
    he (c + s • h) x ((hc.differentiable (by simp) x).add
      ((hh.differentiable (by simp) x).const_smul s)) (add_symmetric (hs x) (ht x) s)
  have hz : (fun y => path H c h (0,y)) = realize H c := by
    funext y
    simp [path,realize]
  rw [path_velocity hH hc hh,hz] at hu
  have heq : (fun s : ℝ => PhiP p (fun y => path H c h (s,y)) x I) =
      fun s => c x I + s * h x I := funext fun s => congrFun (ha s) I
  rw [heq] at hu
  have hv := (((hasDerivAt_id' (0:ℝ)).mul_const (h x I)).const_add (c x I))
  rw [one_mul] at hv
  exact hu.unique hv

end HigherOrderPDE.Waring.Cone
