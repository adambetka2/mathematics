module

public import ym_mass_gap.vacuum.two_stars

/-! Subtract the first Wilson character before applying the two-star
estimate. Every source in the new maximum principle is quadratic in the
coupling near zero. We use 3ℓ+V to keep the identities in the algebra. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Filter Topology
namespace YMMassGap.Vacuum.Magnetic

/-- Two perpendicular color rotations at one vertex. -/
theorem one_vertex {G : Type} [NormedAddCommGroup G]
    (d : Fin 2 → Fin 6 → G) {m E : ℝ} (rotate : ∀ i, ‖∑ j, d i j‖^2 = m)
    (trace : ∑ i, ∑ j, ‖d i j‖^2 ≤ E) : m ≤ 3*E := by
  have hc (i : Fin 2) : m ≤ 6 * ∑ j, ‖d i j‖^2 := by
    have hu := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin 6 => (1:ℝ)) (fun j => ‖d i j‖)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_ofNat] at hu
    exact (rotate i).symm.le.trans
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hu)
  rw [Fin.sum_univ_two] at trace
  linarith only [hc 0,hc 1,trace]

namespace Core
variable {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]
variable (C : Core (Axis L) A)

def residual (u f : A) := u+u+u-f

theorem H_residual (u f : A) (hf : lap C.X f = -(f+f+f)) :
    C.H (residual u f) = C.H u + C.H u + C.H u - (f+f+f) +
      (grad C.X C.ℓ f + grad C.X C.ℓ f) := by
  have hl : lap C.X (residual u f) =
      lap C.X u + lap C.X u + lap C.X u - lap C.X f := by
    simp only [lap,residual,map_sub,map_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hg : grad C.X C.ℓ (residual u f) =
      grad C.X C.ℓ u + grad C.X C.ℓ u + grad C.X C.ℓ u - grad C.X C.ℓ f := by
    simp only [grad,residual,map_sub,map_add,mul_sub,mul_add,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
  unfold H
  rw [hl,hg,hf]
  ring

/-- V is the sum of a constant and eigenfunctions of -Δ at eigenvalue
three. For a Wilson square each of its four links contributes 3/4. -/
def Character : Prop := ∃ v : ℝ, lap C.X C.V = v • (1:A) - (C.V+C.V+C.V)

variable {C}

theorem Direction.zero (Y : C.Direction) : Y.act 1 = 0 := by
  have h := Y.product 1 1
  simp at h
  exact h

theorem Direction.eigen (Y : C.Direction) (h : C.Character) :
    lap C.X (-Y.act C.V) = -(-Y.act C.V + -Y.act C.V + -Y.act C.V) := by
  obtain ⟨v,hv⟩ := h
  have hl : ∀ u, lap C.X (-u) = -lap C.X u := by
    intro u
    simp only [lap,map_neg,Finset.sum_neg_distrib]
  rw [hl,← Y.killing,hv,map_sub,map_smul,Y.zero,smul_zero,map_add,map_add]
  ring

theorem Direction.first_residual (Y : C.Direction) (h : C.Character) :
    C.H (residual (Y.act C.ℓ) (-Y.act C.V)) =
    grad C.X C.ℓ (-Y.act C.V) + grad C.X C.ℓ (-Y.act C.V) := by
  rw [C.H_residual _ _ (Y.eigen h),Y.source]
  ring

theorem Direction.second_residual (Y Z : C.Direction) (h : C.Character) :
    let a := grad C.X (Y.act C.ℓ) (Z.act C.ℓ)
    let d := grad C.X C.ℓ (-Y.act (Z.act C.V))
    C.H (residual (Y.act (Z.act C.ℓ)) (-Y.act (Z.act C.V))) =
      (a+a)+(a+a)+(a+a)+(d+d) := by
  have he := congrArg Y.act (Z.eigen h)
  simp only [Y.killing, map_neg, map_add] at he
  rw [C.H_residual _ _ he,Y.riccati Z]
  ring

/-- A spatial Cauchy estimate evaluated on a single configuration. -/
theorem grad_bound (z : A →ₐ[ℝ] ℝ) (u v : A) {r s : L → ℝ}
    (hr : ∀ k, 0 ≤ r k) (hs : ∀ k, 0 ≤ s k)
    (hu : ∀ k, C.rowSq z u k ≤ (r k)^2) (hv : ∀ k, C.rowSq z v k ≤ (s k)^2) :
    z (grad C.X u v) ≤ ∑ k, r k*s k := by
  unfold grad
  rw [map_sum,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [map_mul]
  refine le_of_sq_le_sq ?_ (mul_nonneg (hr k) (hs k))
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 3 => z (C.X (k,i) u)) (fun i : Fin 3 => z (C.X (k,i) v))).trans
      (mul_le_mul (hu k) (hv k) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

