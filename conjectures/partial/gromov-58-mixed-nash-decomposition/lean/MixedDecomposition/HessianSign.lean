module

public import MixedDecomposition.SurfaceWeights

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Wave3.Elliptic
open scoped ContDiff Manifold

namespace Wave3.Mixed.Surface

local notation "J" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)


abbrev Scalar := Plane → ℝ

def slope (v : Plane) (f : Scalar) (x : Plane) := fderiv ℝ f x v

def hess (v t : Plane) (f : Scalar) := slope v (slope t f)

def detH (f : Scalar) (x : Plane) :=
  hess ex ex f x * hess ey ey f x - hess ex ey f x ^ 2

variable {f g : Scalar} {x : Plane}

lemma slope_smooth (hf : ContDiffAt ℝ ∞ f x) (v : Plane) : ContDiffAt ℝ ∞ (slope v f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma hess_eq (hf : ContDiffAt ℝ ∞ f x) (v t : Plane) :
    hess v t f x = fderiv ℝ (fderiv ℝ f) x v t := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold hess slope
  rw [fderiv_clm_apply hd (differentiableAt_const t)]
  simp

lemma hess_symm (hf : ContDiffAt ℝ ∞ f x) (v t : Plane) :
    hess v t f x = hess t v f x := by
  rw [hess_eq hf,hess_eq hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

lemma second_nonpos {f : ℝ → ℝ} {a : ℝ} (h : IsLocalMax f a) (hc : ContinuousAt f a) :
    deriv (deriv f) a ≤ 0 := by
  by_contra! hp
  have hl := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] fun _ => f a := by
    exact (show ∀ᶠ x in 𝓝 a, f x ≤ f a from h).and
      (show ∀ᶠ x in 𝓝 a, f a ≤ f x from hl) |>.mono (fun _ hx => le_antisymm hx.1 hx.2)
  rw [he.deriv.deriv_eq] at hp
  simp at hp

lemma hess_nonpos (hf : ContDiffAt ℝ ∞ f x) (h : IsLocalMax f x) (v : Plane) :
    hess v v f x ≤ 0 := by
  let L (t : ℝ) := x + t • v
  have hl (t : ℝ) : HasDerivAt L v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h0 : L 0 = x := by simp [L]
  have hc : Tendsto L (𝓝 0) (𝓝 x) := h0 ▸ (hl 0).continuousAt
  have hm : IsLocalMax (f ∘ L) 0 := by
    show ∀ᶠ t : ℝ in 𝓝 0, f (L t) ≤ f (L 0)
    rw [h0]
    exact hc.eventually h
  have he : deriv (f ∘ L) =ᶠ[𝓝 0] (slope v f ∘ L) := by
    have hh := (hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [hc.eventually hh] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hd : DifferentiableAt ℝ (slope v f) (L 0) := by
    rw [h0]
    exact (slope_smooth hf v).differentiableAt (by simp)
  have hn := second_nonpos hm (hf.continuousAt.comp_of_eq (hl 0).continuousAt h0)
  rw [he.deriv_eq,(hd.hasFDerivAt.comp_hasDerivAt 0 (hl 0)).deriv,h0] at hn
  exact hn


lemma det_nonneg (hf : ContDiffAt ℝ ∞ f x) (h : IsLocalMax f x) : 0 ≤ detH f x := by
  have hh (t : ℝ) :
      hess ex ex f x * (t*t) + 2*hess ex ey f x*t + hess ey ey f x ≤ 0 := by
    have hh := hess_nonpos hf h (t • ex + ey)
    simp only [hess_eq hf,map_add,map_smul] at hh
    let H := fderiv ℝ (fderiv ℝ f) x
    change t*(t*H ex ex+H ey ex)+(t*H ex ey+H ey ey) ≤ (0:ℝ) at hh
    rw [show H ey ex = H ex ey from (hf.isSymmSndFDerivAt (by simp)).eq _ _] at hh
    rw [hess_eq hf,hess_eq hf,hess_eq hf]
    unfold H at hh
    linarith
  have he := discrim_le_zero_of_nonpos hh
  unfold discrim at he
  unfold detH
  linarith
end Wave3.Mixed.Surface
end
