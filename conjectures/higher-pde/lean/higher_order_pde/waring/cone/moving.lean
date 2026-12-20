module

public import higher_order_pde.waring.cone.pattern

@[expose] public section

/-! At a regular point of the zero curve the derivative of each
class sum is zero. Replace the vertical power by the horizontal one within
each class to force the mixed derivative to vanish. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

variable {A B : ℝ → R q} {x : ℝ}

lemma Fixed.horizontal (h : Fixed A B x) (hb : DifferentiableAt ℝ B x)
    (hp : 0 < p) (hq : q ≤ p + 1) (he : ∀ y, Null p (A y) (B y)) :
    ∑ j, A x j ^ (p-1) * deriv B x j = 0 := by
  classical
  let c (j : Fin q) := A x j / B x j
  let S := univ.filter fun j => B x j ≠ 0
  let f (j : Fin q) := A x j ^ (p-1) * deriv B x j
  have hh : ∑ j, f j = ∑ j ∈ S, f j := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro j _ hj
    have hz : B x j = 0 := by simpa [S] using hj
    simp [f,h.zeros hb hz]
  change ∑ j, f j = 0
  rw [hh,← Finset.sum_fiberwise_of_maps_to
    (show ∀ j ∈ S, c j ∈ S.image c from fun _ hj => mem_image_of_mem _ hj)]
  apply sum_eq_zero
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have hbi := (mem_filter.mp hi).2
  have hs : (∑ j ∈ S with c j = c i, f j) =
      c i ^ (p-1) * ∑ j ∈ block (A x) (B x) i, B x j ^ (p-1) * deriv B x j := by
    unfold S
    rw [mul_sum,block,sum_filter,sum_filter,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : B x j = 0
    · simp [hj,h.zeros hb hj]
    have eq : c j = c i ↔ det (A x) (B x) i j = 0 := by
      unfold c det
      rw [div_eq_div_iff hj hbi,sub_eq_zero,mul_comm (B x i)]
    simp only [hj,ne_eq,not_false_eq_true,ite_true,eq]
    by_cases hji : det (A x) (B x) i j = 0
    · have ha : A x j = c i * B x j := (div_eq_iff hj).mp (eq.mpr hji)
      simp [f,hji,ha,mul_pow,mul_assoc]
    · simp [hji]
  rw [hs,h.sum hb hp hq he hbi,mul_zero]

theorem null_motion (hp : 0 < p) (ha : Continuous A) (hb : Differentiable ℝ B)
    (he : ∀ y, Null p (A y) (B y))
    (hm : ∀ y, fderiv ℝ (powerSum p) (A y) (deriv B y) ≠ 0) : p + 2 ≤ q := by
  by_contra! h
  obtain ⟨x,hx⟩ := fixed_at ha hb.continuous
  apply hm x
  rw [power_deriv]
  simp_rw [mul_assoc]
  rw [← mul_sum,hx.horizontal (hb x) hp (by omega) he,mul_zero]

end HigherOrderPDE.Waring.Cone
