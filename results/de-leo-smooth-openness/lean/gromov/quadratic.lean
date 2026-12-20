module

public import gromov.micro

@[expose] public section

/-! Exact error identity for the nonlinear metric equation. A smoothed
correction introduces just a linear smoothing error and a quadratic term. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Universal

namespace Gromov.Targets

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X Y V : M → R q} {g h : Tensors n M} {c : Chart n M} {x : R n}

lemma metric_self (X : M → R q) (c : Chart n M) (x : R n) (i j : Fin n) :
    linearized X X c x i j = 2 * metric X c x i j := by
  rw [linearized,metric,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma metric_symm (X : M → R q) (c : Chart n M) (x : R n) (i j : Fin n) :
    metric X c x i j = metric X c x j i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma SmoothTensor.sub (hg : SmoothTensor g) (hh : SmoothTensor h) : SmoothTensor (g-h) := by
  refine ⟨fun c => (hg.1 c).sub (hh.1 c),?_,?_⟩
  · intro c x hx i j
    simp only [Pi.sub_apply,hg.2.1 c x hx i j,hh.2.1 c x hx i j]
  · intro c d x hx hd i j
    simp only [Pi.sub_apply,hg.2.2 c d x hx hd i j,hh.2.2 c d x hx hd i j,mul_sub,
      Finset.sum_sub_distrib]

lemma SmoothMap.add (hX : SmoothMap n X) (hY : SmoothMap n Y) : SmoothMap n (X+Y) :=
  fun c => (hX c).add (hY c)

lemma SmoothMap.sub (hX : SmoothMap n X) (hY : SmoothMap n Y) : SmoothMap n (X-Y) :=
  fun c => (hX c).sub (hY c)

lemma partial_add (hX : SmoothMap n X) (hY : SmoothMap n Y) (hx : x ∈ c.val.target)
    (i : Fin n) : partialMap (X+Y) c x i = partialMap X c x i + partialMap Y c x i := by
  have he : localMap (X+Y) c = localMap X c + localMap Y c := rfl
  unfold partialMap
  rw [he,fderiv_add ((patch_of_map hX c ⟨_,hx⟩).differentiableAt (by simp))
    ((patch_of_map hY c ⟨_,hx⟩).differentiableAt (by simp))]
  rfl

theorem metric_sum (hX : SmoothMap n X) (hY : SmoothMap n Y) (hx : x ∈ c.val.target)
    (i j : Fin n) : metric (X+Y) c x i j =
      metric X c x i j + linearized X Y c x i j + metric Y c x i j := by
  simp only [metric,linearized,partial_add hX hY hx,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem linearized_add (X : M → R q) (hY : SmoothMap n Y) (hV : SmoothMap n V)
    (hx : x ∈ c.val.target) (i j : Fin n) :
    linearized X (Y+V) c x i j = linearized X Y c x i j + linearized X V c x i j := by
  simp only [linearized,partial_add hY hV hx,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem metric_tensor (hX : SmoothMap n X) : SmoothTensor (metric (n := n) X) := by
  refine ⟨?_,fun c x _ i j => metric_symm X c x i j,?_⟩
  · intro c
    apply (onPatch_iff c.val.open_target _).mp
    intro x
    have hc (i : Fin n) : ContDiffAt ℝ ∞ (fun w => partialMap X c w i) x.val :=
      ((patch_of_map hX c x).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    exact ContDiffAt.sum fun r _ =>
      (contDiffAt_pi.mp (hc i) r).mul (contDiffAt_pi.mp (hc j) r)
  · intro c d x hx hd i j
    have he := linearized_change (c := c) (d := d) (x := x) ⟨hx,hd⟩ hX hX i j
    simp only [metric_self] at he
    apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
    rw [he,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [IsManifold 𝓘(ℝ,R n) ∞ M] in
/-- If V is the exact linear correction and Y the actual update, the
next residual has no unsmoothed first-order error except L_X(V-Y). -/
theorem error_step (hX : SmoothMap n X) (hV : SmoothMap n V) (hY : SmoothMap n Y)
    (he : same (linearized X V) (h - metric X)) :
    same (h - metric (X+Y)) (linearized X (V-Y) - metric Y) := by
  intro c x hx
  funext i j
  have e := linearized_add X (hV.sub hY) hY hx i j
  rw [sub_add_cancel,he c hx] at e
  simp only [Pi.sub_apply] at e ⊢
  rw [metric_sum hX hY hx]
  linarith

end Gromov.Targets
end
