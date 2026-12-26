module

public import MixedDecomposition.Kernel
public import WeightedPullbacks.Triangular

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Wave3.Pullbacks.Frame (priority prior distinguish)

def flow (u : Direction n) (k : ℕ) :
    Scalar n ℝ →ₗ[ℝ] Density n k →ₗ[ℝ] (Box n k → ℝ) := by
  refine LinearMap.mk₂ ℝ
    (fun w e b => ∑ i, ∑ t : SymSlot n,
      link i u t * times (extend e t) w (coord b + unitMI i)) ?_ ?_ ?_ ?_
  · intro w z e
    funext b
    simp [times_add,mul_add,Finset.sum_add_distrib]
  · intro c w e
    funext b
    simp [times_scale,mul_left_comm,Finset.mul_sum]
  · intro w e f
    funext b
    simp [extend_add,times_add_left,mul_add,Finset.sum_add_distrib]
  · intro c w e
    funext b
    simp [extend_scale,times_scale_left,mul_left_comm,Finset.mul_sum]

lemma flow_apply (u : Direction n) (w : Scalar n ℝ) (e : Density n k) (b : Box n k) :
    flow u k w e b = ∑ i, ∑ t : SymSlot n,
      link i u t * times (extend e t) w (coord b + unitMI i) := rfl

lemma scalar_pulse (l : Fin n) (u : Direction n) (e : Density n k)
    (α b : Box n k) (h : priority l (coord b) ≤ priority l (coord α)) :
    flow u k (fun y => if y = coord α + unitMI l then 1 else 0) e b =
      if b = α then vertical (valueMap n k e) l u else 0 := by
  rw [flow_apply]
  have hp := prior h
  have ht (i : Fin n) (t : SymSlot n) :
      times (extend e t) (fun y => if y = coord α + unitMI l then 1 else 0)
          (coord b + unitMI i) =
        valueMap n k e t * (if b = α ∧ i = l then 1 else 0) := by
    rw [times_principal]
    · simp only [distinguish h,coord_injective.eq_iff]; rfl
    · intro y hy
      exact ite_eq_right fun he => by rw [he,deg_step,deg_step] at hy; omega
  simp only [ht]
  by_cases he : b = α
  · subst b
    simp [vertical,pair,dotProduct]
  · simp [he]

lemma correct {E : Type} [AddCommGroup E] [Module ℝ E] (l : Fin n)
    (F : E →ₗ[ℝ] (Box n k → ℝ)) (h : ∀ (α : Box n k) (y : ℝ), ∃ x,
      ∀ b : Box n k, priority l (coord b) ≤ priority l (coord α) →
        F x b = if b = α then y else 0)
    (y : Box n k → ℝ) (S : Finset (Box n k)) : ∃ x, ∀ b ∈ S, F x b = y b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨α,hα,hmax⟩ := S.exists_max_image (fun b => priority l (coord b)) hs
      obtain ⟨x,hx⟩ := ih (S.erase α) (Finset.erase_ssubset hα)
      obtain ⟨v,hv⟩ := h α (y α - F x α)
      refine ⟨x+v,fun b hb => ?_⟩
      rw [map_add, Pi.add_apply,hv b (hmax b hb)]
      by_cases he : b = α
      · subst b; simp
      · simp [he,hx b (Finset.mem_erase.mpr ⟨he,hb⟩)]
    · exact ⟨0,fun _ hb => (hs ⟨_,hb⟩).elim⟩

lemma flow_onto (u : Direction n) (e : Density n k) (l : Fin n)
    (h : vertical (valueMap n k e) l u ≠ 0) :
    Function.Surjective (fun w => flow u k w e) := by
  intro y
  let F := (flow u k).flip e
  have hv (α : Box n k) (r : ℝ) : ∃ x,
      ∀ b : Box n k, priority l (coord b) ≤ priority l (coord α) →
        F x b = if b = α then r else 0 := by
    let x : Scalar n ℝ := fun y => if y = coord α + unitMI l then 1 else 0
    refine ⟨(r / vertical (valueMap n k e) l u) • x,fun b hb => ?_⟩
    rw [map_smul,Pi.smul_apply,smul_eq_mul,show F x b = _ from scalar_pulse l u e α b hb]
    split <;> simp [h]
  obtain ⟨w,hw⟩ := correct l F hv y Finset.univ
  exact ⟨w,funext fun b => hw b (Finset.mem_univ b)⟩

end Wave3.Mixed.Adjoint
end
