module

public import higher_order_pde.waring.bounds.cost

@[expose] public section

/-! A local version of Exact.Lower.Induces.immersion. It suffices
that a subfamily still induces the tautological form on a neighborhood. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Bounds
open Finset Module

open Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ} {H : Bundle n p → R q}

def Here (H : Bundle n p → R q) (z : Bundle n p) :=
  ∀ᶠ y in 𝓝 z, ∀ v, powerSum p (fderiv ℝ H y v) = taut y.2 v.1

variable {z : Bundle n p}

/-- Differentiate the pullback equality in the base point of the total space. -/
theorem Here.moving (h : Here H z) (hH : ContDiff ℝ ∞ H) (v w : Bundle n p) :
    fderiv ℝ (powerSum p) (fderiv ℝ H z v) (fderiv ℝ (fderiv ℝ H) z w v) =
      taut w.2 v.1 := by
  have hD := ((hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have hv := hD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v z)
  have he := (((power_smooth p q).differentiable (by simp) _).hasFDerivAt.comp z hv).fderiv
  have hh : powerSum p ∘ (fun y => fderiv ℝ H y v) =ᶠ[𝓝 z] test p v.1 := by
    filter_upwards [h] with y hy
    exact (hy v).trans (test_apply _ _).symm
  rw [hh.fderiv_eq,ContinuousLinearMap.fderiv] at he
  have ht := congrArg (fun A : Bundle n p →L[ℝ] ℝ => A w) he
  simpa [test_apply] using ht.symm

/-- The diagonal polynomial is independent of every vertical velocity. -/
theorem Here.vertical (h : Here H z) (v w : Bundle n p) (hw : w.1 = 0) :
    fderiv ℝ (powerSum p) (fderiv ℝ H z v) (fderiv ℝ H z w) = 0 := by
  have hv : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v)
  have he := ((power_smooth p q).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    ((fderiv ℝ H z).hasFDerivAt.comp_hasDerivAt 0 hv)
  have hh : (powerSum p ∘ (fderiv ℝ H z) ∘ fun s : ℝ => v + s • w) =
      fun _ => taut z.2 v.1 := by
    funext s
    exact (h.self_of_nhds _).trans (by simp [hw])
  rw [hh] at he
  simpa using he.unique (hasDerivAt_const 0 (taut z.2 v.1))

/-- If the vertical derivative vanishes, differentiating the vertical
identity leaves only the Hessian term. -/
theorem Here.vertical_kernel (h : Here H z) (hH : ContDiff ℝ ∞ H)
    (v w : Bundle n p) (hw : w.1 = 0) (hk : fderiv ℝ H z w = 0) :
    taut w.2 v.1 = 0 := by
  let A := fderiv ℝ H
  let B := fderiv ℝ (powerSum (q := q) p)
  have hD := ((hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have hB := (((power_smooth p q).fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) (A z v)).hasFDerivAt
  have hv := hD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v z)
  have hm := hD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w z)
  have he := ((hB.comp z hv).clm_apply hm).fderiv
  have hh : (fun y => (B ∘ fun y => A y v) y (A y w)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    exact Here.vertical (H := H) hy v w hw
  change fderiv ℝ (fun y => (B ∘ fun y => A y v) y (A y w)) z = _ at he
  rw [hh.fderiv_eq,fderiv_const_apply] at he
  have ht := congrArg (fun T : Bundle n p →L[ℝ] ℝ => T v) he
  have hz : B (A z v) (fderiv ℝ A z v w) = 0 := by
    simpa [B,A,hk] using ht.symm
  have hs := (hH.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) v w
  rw [← h.moving hH v w, ← hs]
  exact hz

/-- No differential kernel is allowed, even in the fiber variables. -/
theorem Here.immersion (h : Here H z) (hp : 2 ≤ p) (hH : ContDiff ℝ ∞ H) : Function.Injective (fderiv ℝ H z) := by
  change Function.Injective (fderiv ℝ H z).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fderiv ℝ H z v = 0 at hv
  have h1 : v.1 = 0 := by
    funext i
    have hh := h.moving hH v (0, veronese p (basisVector i))
    rw [hv,power_zero hp] at hh
    change 0 = taut (veronese p (basisVector i)) v.1 at hh
    rw [taut_pure,covector_apply] at hh
    simp [basisVector,Pi.single_apply] at hh
    exact eq_zero_of_pow_eq_zero hh.symm
  have h2 := taut_separates v.2 (fun u => h.vertical_kernel hH (u,0) v h1 hv)
  exact Prod.ext h1 h2

end HigherOrderPDE.Waring.Bounds
