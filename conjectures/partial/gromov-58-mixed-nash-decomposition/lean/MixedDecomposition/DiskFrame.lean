module

public import MixedDecomposition.DiskCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Wave3.Elliptic
open scoped ContDiff Manifold

namespace Wave3.Mixed.Surface

local notation "J" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)


def row (P Q : Scalar → Scalar) (w h f u : Scalar) (z : Plane) :=
  w z * P h z * Q h z + P f z * Q f z + P u z * Q u z

def connection (v : Plane) (w h f u : Scalar) (z : Plane) :=
  w z * turn v h z + turn v f z + turn v u z

structure LocalMetric (w h f u : Scalar) (x : Plane) : Prop where
  cw : ContDiffAt ℝ ∞ w x
  ch : ContDiffAt ℝ ∞ h x
  cf : ContDiffAt ℝ ∞ f x
  cu : ContDiffAt ℝ ∞ u x
  xx : row X X w h f u =ᶠ[𝓝 x] fun _ => 1
  xy : row X Y w h f u =ᶠ[𝓝 x] fun _ => 0
  yy : row Y Y w h f u =ᶠ[𝓝 x] fun _ => 1

variable {w h f u : Scalar} {x : Plane}

lemma LocalMetric.row_deriv (g : LocalMetric w h f u x) (v : Plane)
    (P Q : Scalar → Scalar)
    (hp : ∀ {a : Scalar}, ContDiffAt ℝ ∞ a x → ContDiffAt ℝ ∞ (P a) x)
    (hq : ∀ {a : Scalar}, ContDiffAt ℝ ∞ a x → ContDiffAt ℝ ∞ (Q a) x)
    {c : ℝ} (he : row P Q w h f u =ᶠ[𝓝 x] fun _ => c) :
    (w x * P h x * slope v (Q h) x +
      Q h x * (w x * slope v (P h) x + P h x * slope v w x)) +
    (P f x * slope v (Q f) x + Q f x * slope v (P f) x) +
    (P u x * slope v (Q u) x + Q u x * slope v (P u) x) = 0 := by
  have hh := slope_eq v he
  unfold row at hh
  have ha := (g.cw.mul (hp g.ch)).mul (hq g.ch)
  have hb := (hp g.cf).mul (hq g.cf)
  have hc := (hp g.cu).mul (hq g.cu)
  rwa [slope_add (ha.add hb) hc,slope_add ha hb,slope_mul (g.cw.mul (hp g.ch)) (hq g.ch),
    slope_mul g.cw (hp g.ch),slope_mul (hp g.cf) (hq g.cf),slope_mul (hp g.cu) (hq g.cu),
    slope_const] at hh

def extraX (w h : Scalar) (x : Plane) :=
  (s x * slope ey w x / 2 * X h x) * X h x - (s x * slope ex w x * X h x) * Y h x

def extraY (w h : Scalar) (x : Plane) :=
  (s x * slope ex w x / 2 * Y h x) * Y h x

set_option maxHeartbeats 800000 in
lemma LocalMetric.turn_x (g : LocalMetric w h f u x) :
    connection ex w h f u x = -x.2 + extraX w h x := by
  have h₁ := g.xx.self_of_nhds
  have h₂ := g.xy.self_of_nhds
  unfold row at h₁ h₂
  unfold connection turn extraX
  linear_combination s x * g.row_deriv ex X Y smooth_X smooth_Y g.xy - s x / 2 * g.row_deriv ey X X smooth_X smooth_X g.xx +
    w x * X h x * commute g.ch + X f x * commute g.cf + X u x * commute g.cu -
    x.2 * h₁ + x.1 * h₂

set_option maxHeartbeats 800000 in
lemma LocalMetric.turn_y (g : LocalMetric w h f u x) :
    connection ey w h f u x = x.1 - extraY w h x := by
  have h₁ := g.xy.self_of_nhds
  have h₂ := g.yy.self_of_nhds
  unfold row at h₁ h₂
  unfold connection turn extraY
  linear_combination s x / 2 * g.row_deriv ex Y Y smooth_Y smooth_Y g.yy +
    w x * Y h x * commute g.ch + Y f x * commute g.cf + Y u x * commute g.cu -
    x.2 * h₁ + x.1 * h₂

end Wave3.Mixed.Surface
end
