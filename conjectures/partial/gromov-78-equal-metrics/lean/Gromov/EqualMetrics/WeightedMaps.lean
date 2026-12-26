module

public import Gromov.EqualMetrics.RareDefects

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {T J : Type} [Fintype T] [Fintype J] {d : ℕ}


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def average {X : Type} (u : J → E) (c : J → X → ℝ) (x : X) : E :=
  ∑ i, c i x • u i

def slope (c : J → E → ℝ) (x v : E) (i : J) : ℝ := fderiv ℝ (c i) x v

lemma average_deriv {c : J → E → ℝ} {x : E} (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    (u : J → F) (v : E) :
    fderiv ℝ (average u c) x v = ∑ i, slope c x v i • u i := by
  have hd := HasFDerivAt.fun_sum (u := Finset.univ)
    fun i _ => (hc i).hasFDerivAt.smul_const (u i)
  have he := congrArg (ContinuousLinearMap.apply ℝ F v) hd.fderiv
  rw [map_sum] at he
  exact he

lemma slope_zero {c : J → E → ℝ} {x : E} (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    {μ : ℝ} (h : ∀ᶠ y in 𝓝 x, ∑ i, c i y = μ) (v : E) : ∑ i, slope c x v i = 0 := by
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hc i).hasFDerivAt
  have he := congrArg (ContinuousLinearMap.apply ℝ ℝ v) hd.fderiv
  have h' : (fun y => ∑ i, c i y) =ᶠ[𝓝 x] Function.const E μ := h
  rw [map_sum,h'.fderiv_eq,fderiv_const] at he
  exact he.symm

def realizeMap {X : Type} (u : J → A (Fin q)) (c : J → X → ℝ) (x : X) : R q :=
  ∑ i, c i x • (u i).ofLp

lemma realize_deriv {c : J → E → ℝ} {x : E} (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    (u : J → A (Fin q)) (v : E) :
    fderiv ℝ (realizeMap u c) x v = (∑ i, slope c x v i • u i).ofLp :=
  (average_deriv hc (fun i => (u i).ofLp) v).trans (transfer _ _)

lemma realize_injective {c : J → E → ℝ} {x : E} (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    {μ : ℝ} (h : ∀ᶠ y in 𝓝 x, ∑ i, c i y = μ) {u : J → A T} {v : J → A (Fin q)}
    (hi : Function.Injective (fderiv ℝ (average u c) x))
    (he : ∀ w i j, slope c x w i ≠ 0 → slope c x w j ≠ 0 →
      dist (u i) (u j) = dist (v i) (v j)) :
    Function.Injective (fderiv ℝ (realizeMap v c) x) := by
  suffices hh : ∀ w, fderiv ℝ (realizeMap v c) x w = 0 → w = 0 by
    exact LinearMap.ker_eq_bot.mp ((LinearMap.ker_eq_bot' (f := (fderiv ℝ (realizeMap v c) x).toLinearMap)).mpr hh)
  intro w hw
  rw [realize_deriv hc] at hw
  have hv : ∑ i, slope c x w i • v i = 0 := congrArg (WithLp.toLp 2) hw
  have hm := equal_moments (slope_zero hc h w) (slope_zero hc h w)
    (v := u) (w := v) (he w)
  rw [hv,inner_zero_right] at hm
  apply hi
  rw [map_zero,average_deriv hc]
  exact inner_self_eq_zero.mp hm

lemma realize_gram {c : J → E → ℝ} {x : E} (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    {μ : ℝ} (h : ∀ᶠ y in 𝓝 x, ∑ i, c i y = μ) {u v : J → A (Fin q)} (l r : E)
    (he : ∀ i j, slope c x l i ≠ 0 → slope c x r j ≠ 0 →
      dist (u i) (u j) = dist (v i) (v j)) :
    (∑ a, fderiv ℝ (realizeMap u c) x l a * fderiv ℝ (realizeMap u c) x r a) =
      ∑ a, fderiv ℝ (realizeMap v c) x l a * fderiv ℝ (realizeMap v c) x r a := by
  have hm := equal_moments (slope_zero hc h l) (slope_zero hc h r) (v := u) (w := v) he
  simp only [realize_deriv hc]
  simpa only [PiLp.inner_apply,Real.inner_apply] using hm

end Gromov.EqualMetrics.Folding
end
