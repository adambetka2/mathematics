module
public import wave3.free_surfaces.profile
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


def cut (t : ℝ) := t^3 * Real.smoothTransition (2-t^2)

theorem cut_smooth : ContDiff ℝ ∞ cut :=
  (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => t^3)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 2-t^2)))

lemma cut_germ : cut =ᶠ[𝓝 (0:ℝ)] fun t => t^3 := by
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ)<1 by norm_num)] with t ht
  rw [cut,Real.smoothTransition.one_of_one_le (by nlinarith [ht.1,ht.2]),mul_one]

lemma cut_out {t : ℝ} (ht : t ∉ Icc (-2:ℝ) 2) : cut t = 0 := by
  rw [cut,Real.smoothTransition.zero_of_nonpos,mul_zero]
  simp only [mem_Icc,not_and] at ht
  by_cases h : -2 ≤ t
  · nlinarith [not_le.mp (ht h)]
  · nlinarith [not_le.mp h]

def patchAt (a A : ℝ → ℝ) (p δ u : ℝ) := a u + δ^3*A u*cut ((u-p)/δ)
def val0 (a A : ℝ → ℝ) (δ u t : ℝ) := a u + δ^3*A u*cut t
def val1 (a A : ℝ → ℝ) (δ u t : ℝ) := deriv a u + δ^3*deriv A u*cut t + δ^2*A u*deriv cut t
def val2 (a A : ℝ → ℝ) (δ u t : ℝ) :=
  deriv (deriv a) u + δ^3*deriv (deriv A) u*cut t +
    2*δ^2*deriv A u*deriv cut t + δ*A u*deriv (deriv cut) t

variable {a A c C : ℝ → ℝ} {p δ : ℝ}

lemma patch_smooth (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (patchAt a A p δ) := by
  have := cut_smooth
  unfold patchAt
  fun_prop

lemma val1_eq (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) (_hd : 0 < δ) (p : ℝ) :
    deriv (patchAt a A p δ) = fun u => val1 a A δ u ((u-p)/δ) := by
  funext u
  have hp := ((hasDerivAt_id' u).sub_const p).div_const δ
  have hc := (cut_smooth.differentiable (by simp) _).hasDerivAt.comp u hp
  have h := (ha.differentiable (by simp) u).hasDerivAt.add
    (((hA.differentiable (by simp) u).hasDerivAt.const_mul (δ^3)).mul hc)
  unfold patchAt val1
  erw [h.deriv]
  simp only [Function.comp_apply]
  field_simp
  ring

lemma val2_eq (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) (hd : 0 < δ) (p : ℝ) (u : ℝ) :
    deriv (deriv (patchAt a A p δ)) u = val2 a A δ u ((u-p)/δ) := by
  rw [val1_eq ha hA hd p]
  have hp := ((hasDerivAt_id' u).sub_const p).div_const δ
  have hc := (cut_smooth.differentiable (by simp) _).hasDerivAt.comp u hp
  have hc' := ((contDiff_infty_iff_deriv.mp cut_smooth).2.differentiable (by simp) _).hasDerivAt.comp u hp
  have h₀ := ((contDiff_infty_iff_deriv.mp ha).2.differentiable (by simp) u).hasDerivAt
  have h₁ := ((contDiff_infty_iff_deriv.mp hA).2.differentiable (by simp) u).hasDerivAt
  have h := (h₀.add ((h₁.const_mul (δ^3)).mul hc)).add
    (((hA.differentiable (by simp) u).hasDerivAt.const_mul (δ^2)).mul hc')
  unfold val1 val2
  erw [h.deriv]
  simp only [Function.comp_apply]
  field_simp
  ring
end Wave3.FreeSurfaces
