module

public import MixedDecomposition.DiskCurl

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Wave3.Elliptic
open scoped ContDiff Manifold

namespace Wave3.Mixed.Surface

local notation "J" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)


lemma cross_zero {a b c d A B C D : ℝ} (hx : A*A + B*B = 1) (hy : C*C + D*D = 1)
    (hxy : A*C + B*D = 0) (ha : A*a + B*b = 0) (hb : C*c + D*d = 0) :
    a*c + b*d = 0 := by
  have hh : a*D-b*C = 0 := by
    linear_combination (A*D-B*C)*ha + (B*a-A*b)*hxy - (a*D-b*C)*hx
  linear_combination (a*C+b*D)*hb + (c*D-d*C)*hh - (a*c+b*d)*hy

variable {w h f u : Scalar} {x : Plane}

lemma LocalMetric.cross (g : LocalMetric w h f u x) (hh : IsLocalMax h x) (v t : Plane) :
    slope v (X f) x * slope t (Y f) x + slope v (X u) x * slope t (Y u) x = 0 := by
  have hx := g.xx.self_of_nhds
  have hy := g.yy.self_of_nhds
  have hz := g.xy.self_of_nhds
  have ha := g.row_deriv v X X smooth_X smooth_X g.xx
  have hb := g.row_deriv t Y Y smooth_Y smooth_Y g.yy
  simp only [row,X_zero hh,Y_zero hh,mul_zero,zero_mul,zero_add,add_zero] at hx hy hz ha hb
  exact cross_zero hx hy hz (by linarith) (by linarith)

lemma LocalMetric.area_zero (g : LocalMetric w h f u x) (hh : IsLocalMax h x) :
    area f x + area u x = 0 := by
  unfold area
  linear_combination g.cross hh ex ey - g.cross hh ey ex

lemma critical_identity (hg : ∀ᶠ z in 𝓝 x, LocalMetric w h f u z) (hh : IsLocalMax h x) :
    s x ^ 4 * w x * detH h x = -1 := by
  have g := hg.self_of_nhds
  have he := curl_identity hg hh
  rw [add_assoc,g.area_zero hh,add_zero,area_critical g.ch hh] at he
  linear_combination he

theorem at_potential (hg : ∀ᶠ z in 𝓝 x, LocalMetric w h f u z) (hh : IsLocalMax h x) :
    w x < 0 := by
  by_contra! h'
  have he := critical_identity hg hh
  have hpos := mul_nonneg (mul_nonneg (by positivity : 0 ≤ s x ^ 4) h')
    (det_nonneg hg.self_of_nhds.ch hh)
  linarith

theorem at_first (g : LocalMetric w h f u x) (hf : IsLocalMax f x) : 0 < w x := by
  have hx := g.xx.self_of_nhds
  have hy := g.yy.self_of_nhds
  have hz := g.xy.self_of_nhds
  simp only [row,X_zero hf,Y_zero hf,mul_zero,add_zero] at hx hy hz
  have he : w x * (X h x * Y u x - Y h x * X u x)^2 = 1 := by
    calc
      _ = (w x * X h x * X h x + X u x * X u x) *
          (w x * Y h x * Y h x + Y u x * Y u x) -
          (w x * X h x * Y h x + X u x * Y u x)^2 := by ring
      _ = 1 := by rw [hx,hy,hz]; norm_num
  exact pos_of_mul_pos_left (he.symm ▸ one_pos) (sq_nonneg _)

end Wave3.Mixed.Surface
end
