module

public import MixedDecomposition.DiskFrame

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Wave3.Elliptic
open scoped ContDiff Manifold

namespace Wave3.Mixed.Surface

local notation "J" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)


variable {w h f u : Scalar} {x : Plane}

lemma X_zero (hh : IsLocalMax h x) : X h x = 0 := by simp [X,slope_zero hh]
lemma Y_zero (hh : IsLocalMax h x) : Y h x = 0 := by simp [Y,slope_zero hh]

lemma turn_zero (hh : IsLocalMax h x) (v : Plane) : turn v h x = 0 := by
  simp [turn,Y_zero hh]

lemma LocalMetric.extra_x (g : LocalMetric w h f u x) (hh : IsLocalMax h x) :
    ContDiffAt ℝ ∞ (extraX w h) x ∧ slope ey (extraX w h) x = 0 := by
  have ha := (((smooth_scale x).mul (slope_smooth g.cw ey)).div_const 2).mul (smooth_X g.ch)
  have hb := ((smooth_scale x).mul (slope_smooth g.cw ex)).mul (smooth_X g.ch)
  refine ⟨(ha.mul (smooth_X g.ch)).sub (hb.mul (smooth_Y g.ch)),?_⟩
  unfold extraX
  rw [slope_sub (ha.mul (smooth_X g.ch)) (hb.mul (smooth_Y g.ch)),
    slope_mul ha (smooth_X g.ch),slope_mul hb (smooth_Y g.ch)]
  simp [X_zero hh,Y_zero hh]

lemma LocalMetric.extra_y (g : LocalMetric w h f u x) (hh : IsLocalMax h x) :
    ContDiffAt ℝ ∞ (extraY w h) x ∧ slope ex (extraY w h) x = 0 := by
  have ha := (((smooth_scale x).mul (slope_smooth g.cw ex)).div_const 2).mul (smooth_Y g.ch)
  refine ⟨ha.mul (smooth_Y g.ch),?_⟩
  unfold extraY
  rw [slope_mul ha (smooth_Y g.ch)]
  simp [Y_zero hh]

lemma spin_dx (hg : ∀ᶠ z in 𝓝 x, LocalMetric w h f u z) (hh : IsLocalMax h x) :
    slope ey (connection ex w h f u) x = -1 := by
  have he : connection ex w h f u =ᶠ[𝓝 x] fun z => -z.2 + extraX w h z :=
    hg.mono fun _ g => g.turn_x
  have hd : ContDiffAt ℝ ∞ (fun z : Plane => -z.2) x := by fun_prop
  obtain ⟨h₁,h₂⟩ := hg.self_of_nhds.extra_x hh
  rw [slope_eq _ he,slope_add hd h₁,h₂,add_zero]
  have hp : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  unfold slope
  erw [hp.neg.fderiv]
  simp [ey]

lemma spin_dy (hg : ∀ᶠ z in 𝓝 x, LocalMetric w h f u z) (hh : IsLocalMax h x) :
    slope ex (connection ey w h f u) x = 1 := by
  have he : connection ey w h f u =ᶠ[𝓝 x] fun z => z.1 - extraY w h z :=
    hg.mono fun _ g => g.turn_y
  have hd : ContDiffAt ℝ ∞ (fun z : Plane => z.1) x := by fun_prop
  obtain ⟨h₁,h₂⟩ := hg.self_of_nhds.extra_y hh
  rw [slope_eq _ he,slope_sub hd h₁,h₂,sub_zero]
  have hp : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  unfold slope
  erw [hp.fderiv]
  simp [ex]

lemma LocalMetric.dconn (g : LocalMetric w h f u x) (hh : IsLocalMax h x) (v t : Plane) :
    slope v (connection t w h f u) x = w x * slope v (turn t h) x +
      slope v (turn t f) x + slope v (turn t u) x := by
  have ha := g.cw.mul (turn_smooth g.ch t)
  have hb := turn_smooth g.cf t
  unfold connection
  rw [slope_add (ha.add hb) (turn_smooth g.cu t),slope_add ha hb,slope_mul g.cw (turn_smooth g.ch t),
    turn_zero hh,zero_mul,add_zero]

lemma curl_identity (hg : ∀ᶠ z in 𝓝 x, LocalMetric w h f u z) (hh : IsLocalMax h x) :
    s x ^ 2 * (w x * area h x + area f x + area u x) = -1 := by
  have g := hg.self_of_nhds
  have hd := spin_dx hg hh
  have he := spin_dy hg hh
  rw [g.dconn hh] at hd he
  have hx := g.turn_x
  have hy := g.turn_y
  simp only [connection,extraX,extraY,X_zero hh,Y_zero hh,mul_zero,sub_zero,add_zero] at hx hy
  have hs : 2*s x + x.1^2 + x.2^2 = 1 := by unfold s; ring
  linear_combination s x * hd - s x * he - w x * turn_curl g.ch - turn_curl g.cf -
    turn_curl g.cu + x.2 * hx - x.1 * hy - hs

end Wave3.Mixed.Surface
end
