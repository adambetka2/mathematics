module

public import gromov.curved.hemisphere
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Central projection gives the stated metric on precisely the upper open hemisphere. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

namespace Round

def height (y : R q) := Real.sqrt (ρ y)

def embed (y : R q) : ℝ × R q := (height y,height y • y)

def upper (q : ℕ) := {z : ℝ × R q | 0 < z.1 ∧ z.1^2 + dot z.2 z.2 = 1}

def inverse (z : ℝ × R q) : R q := z.1⁻¹ • z.2

def ambient (u v : ℝ × R q) := u.1*v.1 + dot u.2 v.2

lemma rho_pos (y : R q) : 0 < ρ y := inv_pos.mpr (pos y)

lemma height_pos (y : R q) : 0 < height y := Real.sqrt_pos.mpr (rho_pos y)

lemma sq (y : R q) : height y ^ 2 = ρ y := Real.sq_sqrt (rho_pos y).le

lemma mul_D (y : R q) : ρ y * D y = 1 := inv_mul_cancel₀ (pos y).ne'

lemma smul_dot (a b : ℝ) (u v : R q) : dot (a • u) (b • v) = a * b * dot u v := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma in_upper (y : R q) : embed y ∈ upper q := by
  refine ⟨height_pos _,?_⟩
  simp only [embed,smul_dot]
  rw [← pow_two,sq,← mul_one (ρ y),mul_assoc,one_mul,← mul_add]
  exact mul_D y

lemma left (y : R q) : inverse (embed y) = y :=
  inv_smul_smul₀ (height_pos y).ne' y

lemma right {z : ℝ × R q} (hz : z ∈ upper q) : embed (inverse z) = z := by
  obtain ⟨hp,he⟩ := hz
  have hb : z.1^2 * D (inverse z) = 1 := by
    rw [D,inverse,smul_dot, mul_add, mul_one,← mul_assoc]
    have h : z.1 ^ 2 * (z.1⁻¹ * z.1⁻¹) = 1 := by field_simp
    rwa [h,one_mul]
  have hv : height (inverse z) = z.1 := by
    have hh : height (inverse z)^2 = z.1^2 := by
      rw [sq]
      exact mul_right_cancel₀ (pos _).ne' ((mul_D _).trans hb.symm)
    nlinarith [height_pos (inverse z)]
  rw [embed,hv,inverse,smul_inv_smul₀ hp.ne']

theorem chart (q : ℕ) : Set.range (embed (q := q)) = upper q ∧
    Function.LeftInverse inverse (embed (q := q)) := by
  refine ⟨Set.ext (fun z => ⟨?_,fun hz => ⟨inverse z,right hz⟩⟩),left⟩
  rintro ⟨y,rfl⟩
  exact in_upper y

lemma height_smooth : ContDiff ℝ ∞ (height (q := q)) :=
  ρ_smooth.sqrt (fun y => (rho_pos y).ne')

lemma embed_smooth : ContDiff ℝ ∞ (embed (q := q)) :=
  height_smooth.prodMk (height_smooth.smul contDiff_id)

lemma derivative (y u : R q) :
    fderiv ℝ embed y u = (fderiv ℝ height y u,
      height y • u + (fderiv ℝ height y u) • y) := by
  have h := (height_smooth.differentiable (by simp) y).hasFDerivAt
  have H := h.prodMk (h.smul (hasFDerivAt_id (𝕜 := ℝ) y))
  exact congrArg (fun f : R q →L[ℝ] (ℝ × R q) => f u) H.fderiv

lemma radial_deriv (y u : R q) : fderiv ℝ height y u = -height y * ρ y * dot y u := by
  have h := (height_smooth.differentiable (by simp) y).hasFDerivAt
  have he : (height (q := q) * height) = ρ :=
    funext fun _ => (pow_two _).symm.trans (sq _)
  have he' := h.mul h
  rw [he] at he'
  have hu := congrArg (fun f : R q →L[ℝ] ℝ => f u) he'.fderiv
  change fderiv ℝ ρ y u = height y * fderiv ℝ height y u + height y * fderiv ℝ height y u at hu
  rw [scale_deriv] at hu
  apply mul_left_cancel₀ (height_pos y).ne'
  linear_combination -(1/2) * hu + (ρ y * dot y u) * sq y

lemma dot_expand (a b c d : ℝ) (u v y : R q) :
    dot (a • u + b • y) (c • v + d • y) =
      a*c*dot u v + b*c*dot y v + a*d*dot u y + b*d*dot y y := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pullback (y u v : R q) :
    ambient (fderiv ℝ embed y u) (fderiv ℝ embed y v) = contract (form y) u v := by
  rw [ambient,derivative,derivative,eval]
  dsimp only
  rw [dot_expand,radial_deriv,radial_deriv,dot_symm u y]
  have h : ρ y * (1 + dot y y) = 1 := mul_D _
  ring_nf
  simp only [sq y]
  linear_combination (ρ y ^ 2 * dot y u * dot y v) * h

end Round

end Gromov.Curved
end
