module
public import wave3.free_surfaces.positive
public import wave3.free_surfaces.seam
public import Mathlib.Analysis.Calculus.Deriv.Add
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


def energy (u a p P r T : ℝ) :=
  2*a^3*((3*u*p-a)*T+(2*p-3*u*P)*r)

structure Good (a c : ℝ → ℝ) : Prop where
  left : ContDiff ℝ ∞ a
  right : ContDiff ℝ ∞ c
  pos : ∀ u ∈ Icc (0:ℝ) 1, 0 <
    energy u (a u) (deriv a u) (deriv (deriv a) u) (deriv c u) (deriv (deriv c) u)

lemma Good.regular {a c : ℝ → ℝ} (h : Good a c) {x : Plane} (hx : x.1 ∈ Icc (0:ℝ) 1) :
    Regular (polar a (fun u => u*a u) c) x := by
  have ha := h.left
  have hb : ContDiff ℝ ∞ (fun u => u*a u) := by fun_prop
  refine ⟨(polar_smooth ha hb h.right).contDiffAt,?_⟩
  rw [polar_det ha hb h.right]
  have e : deriv (fun u => u*a u) = fun u => a u + u*deriv a u := by
    funext u
    simpa [Pi.mul_def,Pi.add_def] using ((hasDerivAt_id' u).mul (ha.differentiable (by simp) u).hasDerivAt).deriv
  have e' : deriv (fun u => a u + u*deriv a u) =
      fun u => deriv a u + (deriv a u + u*deriv (deriv a) u) := by
    funext u
    have hu := ((contDiff_infty_iff_deriv.mp ha).2.differentiable (by simp) u).hasDerivAt
    simpa [Pi.mul_def,Pi.add_def] using ((ha.differentiable (by simp) u).hasDerivAt.add ((hasDerivAt_id' u).mul hu)).deriv
  apply ne_of_gt
  unfold score
  rw [e,e']
  convert h.pos x.1 hx using 1
  unfold scalar energy
  ring

set_option maxHeartbeats 1500000 in
lemma poly_good : Good polyA polyC := by
  refine ⟨by unfold polyA; fun_prop,by unfold polyC; fun_prop,?_⟩
  intro u hu
  have dA : deriv polyA = polyA₁ := by
    funext t
    unfold polyA polyA₁
    simp (disch := fun_prop) only [deriv_div_const,deriv_fun_add,deriv_fun_sub,
      deriv_const_mul_field,deriv_pow_field,deriv_const]
    ring
  have dA₁ : deriv polyA₁ = polyA₂ := by
    funext t
    unfold polyA₁ polyA₂
    simp (disch := fun_prop) only [deriv_div_const,deriv_fun_add,deriv_fun_sub,
      deriv_const_mul_field,deriv_pow_field]
    ring
  have dC : deriv polyC = polyC₁ := by
    funext t
    unfold polyC polyC₁
    simp (disch := fun_prop) only [deriv_div_const,deriv_fun_add,deriv_fun_sub,
      deriv_const_mul_field,deriv_pow_field]
    ring
  have dC₁ : deriv polyC₁ = polyC₂ := by
    funext t
    unfold polyC₁ polyC₂
    simp (disch := fun_prop) only [deriv_div_const,deriv_fun_add,deriv_fun_sub,
      deriv_const_mul_field,deriv_pow_field,deriv_const_mul_id]
    ring
  rw [dA,dC,dA₁,dC₁]
  have he : (3*u*polyA₁ u-polyA u)*polyC₂ u+(2*polyA₁ u-3*u*polyA₂ u)*polyC₁ u = K u/1000000 := by
    unfold polyA polyA₁ polyA₂ polyC₁ polyC₂ K
    ring
  unfold energy
  rw [he]
  have := polyA_pos hu
  have := K_pos hu
  positivity
end Wave3.FreeSurfaces
