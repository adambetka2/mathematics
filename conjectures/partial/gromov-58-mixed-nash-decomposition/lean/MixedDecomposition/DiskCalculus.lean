module

public import MixedDecomposition.HessianSign

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Wave3.Elliptic
open scoped ContDiff Manifold

namespace Wave3.Mixed.Surface

local notation "J" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)


variable {f g : Scalar} {x : Plane}

lemma slope_eq (v : Plane) (he : f =ᶠ[𝓝 x] g) : slope v f x = slope v g x := by
  unfold slope
  rw [he.fderiv_eq]

lemma slope_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (v : Plane) :
    slope v (fun z => f z + g z) x = slope v f x + slope v g x := by
  unfold slope
  rw [fderiv_fun_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  rfl

lemma slope_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (v : Plane) :
    slope v (fun z => f z - g z) x = slope v f x - slope v g x := by
  unfold slope
  rw [fderiv_fun_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  rfl

lemma slope_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (v : Plane) :
    slope v (fun z => f z * g z) x = f x * slope v g x + g x * slope v f x := by
  unfold slope
  rw [fderiv_fun_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  rfl

lemma slope_zero (h : IsLocalMax f x) (v : Plane) : slope v f x = 0 := by
  rw [slope,h.fderiv_eq_zero]
  rfl

lemma smooth_scale (x : Plane) : ContDiffAt ℝ ∞ s x := by
  unfold s
  fun_prop

lemma slope_scale (v x : Plane) : slope v s x = -x.1*v.1-x.2*v.2 := ds x v

lemma slope_const (v x : Plane) (c : ℝ) : slope v (fun _ => c) x = 0 := by
  simp [slope]

def X (f : Scalar) (x : Plane) := s x * slope ex f x
def Y (f : Scalar) (x : Plane) := s x * slope ey f x

lemma smooth_X (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (X f) x :=
  (smooth_scale _).mul (slope_smooth hf ex)

lemma smooth_Y (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (Y f) x :=
  (smooth_scale _).mul (slope_smooth hf ey)

lemma commute (hf : ContDiffAt ℝ ∞ f x) :
    s x * slope ey (X f) x = s x * slope ex (Y f) x - x.2 * X f x + x.1 * Y f x := by
  unfold X Y
  rw [slope_mul (smooth_scale x) (slope_smooth hf ex),
    slope_mul (smooth_scale x) (slope_smooth hf ey),slope_scale,slope_scale]
  rw [show slope ey (slope ex f) x = slope ex (slope ey f) x from hess_symm hf _ _]
  simp only [ex,ey]
  ring

def area (f : Scalar) (x : Plane) :=
  slope ex (X f) x * slope ey (Y f) x - slope ey (X f) x * slope ex (Y f) x

lemma area_critical (hf : ContDiffAt ℝ ∞ f x) (h : IsLocalMax f x) :
    area f x = s x ^ 2 * detH f x := by
  unfold area X Y detH hess
  simp only [slope_mul (smooth_scale x) (slope_smooth hf _),slope_zero h]
  rw [show slope ey (slope ex f) x = slope ex (slope ey f) x from hess_symm hf _ _]
  ring

def turn (v : Plane) (f : Scalar) (x : Plane) := s x * slope v (X f) x * Y f x

lemma turn_smooth (hf : ContDiffAt ℝ ∞ f x) (v : Plane) : ContDiffAt ℝ ∞ (turn v f) x :=
  ((smooth_scale x).mul (slope_smooth (smooth_X hf) v)).mul (smooth_Y hf)

lemma turn_curl (hf : ContDiffAt ℝ ∞ f x) :
    s x * (slope ey (turn ex f) x - slope ex (turn ey f) x) =
      -x.2 * turn ex f x + x.1 * turn ey f x + s x ^ 2 * area f x := by
  unfold turn area
  simp only [slope_mul ((smooth_scale x).mul (slope_smooth (smooth_X hf) _)) (smooth_Y hf),
    slope_mul (smooth_scale x) (slope_smooth (smooth_X hf) _),slope_scale]
  rw [show slope ey (slope ex (X f)) x = slope ex (slope ey (X f)) x from
    hess_symm (smooth_X hf) _ _]
  simp only [ex,ey]
  ring

end Wave3.Mixed.Surface
end
