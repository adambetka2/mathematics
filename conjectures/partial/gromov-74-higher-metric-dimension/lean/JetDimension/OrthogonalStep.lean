module

public import JetDimension.OrderKeys

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


abbrev Flat (q : ℕ) := Submodule ℝ (Ambient q)

def perp (K : Flat q) (u : Ambient q) := u - K.starProjection u

lemma perp_zero (K : Flat q) (u : Ambient q) {w : Ambient q} (hw : w ∈ K) :
    inner ℝ (perp K u) w = 0 := Submodule.starProjection_inner_eq_zero u w hw

lemma perp_pair (K : Flat q) (u v : Ambient q) :
    inner ℝ (perp K u) (perp K v) = inner ℝ (perp K u) v := by
  rw [show perp K v = v - _ from rfl,inner_sub_right,perp_zero K u (K.starProjection_apply_mem v),sub_zero]

lemma perp_norm {K : Flat q} {x : Ambient q} (hx : x ∉ K) :
    inner ℝ (perp K x) (perp K x) ≠ 0 := by
  rw [inner_self_ne_zero,perp,sub_ne_zero]
  exact fun h => hx (Submodule.starProjection_eq_self_iff.mp h.symm)

lemma perp_insert (L : Set (Ambient q)) (u x : Ambient q)
    (hx : x ∉ Submodule.span ℝ L) :
    let K := Submodule.span ℝ L
    let d := inner ℝ (perp K u) (perp K x) / inner ℝ (perp K x) (perp K x)
    perp (Submodule.span ℝ (insert x L)) u = perp K u - d • perp K x := by
  intro K d
  have hp : (Submodule.span ℝ (insert x L)).starProjection u =
      K.starProjection u + d • perp K x := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · refine Submodule.mem_span_insert.mpr ⟨d,K.starProjection u - d • K.starProjection x,
        K.sub_mem (K.starProjection_apply_mem _) (K.smul_mem d (K.starProjection_apply_mem _)),?_⟩
      rw [perp,smul_sub]
      abel
    intro w hw
    obtain ⟨c,z,hz,rfl⟩ := Submodule.mem_span_insert.mp hw
    rw [← sub_sub]
    change inner ℝ (perp K u - d • perp K x) _ = 0
    rw [inner_add_right,real_inner_smul_right,inner_sub_left,inner_sub_left,
      real_inner_smul_left,real_inner_smul_left,perp_zero K u hz,perp_zero K x hz,
      ← perp_pair K u x,← perp_pair K x x,div_mul_cancel₀ _ (perp_norm hx)]
    ring
  rw [perp,hp,← sub_sub]
  rfl

lemma perp_update (L : Set (Ambient q)) (u v x : Ambient q)
    (hx : x ∉ Submodule.span ℝ L) :
    let K := Submodule.span ℝ L
    let M := Submodule.span ℝ (insert x L)
    inner ℝ (perp M u) (perp M v) =
      inner ℝ (perp K u) (perp K v) -
        inner ℝ (perp K u) (perp K x) * inner ℝ (perp K x) (perp K v) *
          (inner ℝ (perp K x) (perp K x))⁻¹ := by
  intro K M
  rw [perp_pair,perp_insert L u x hx,inner_sub_left,real_inner_smul_left,
    perp_pair K u v,perp_pair K x v]
  unfold K
  ring

end Wave3.JetDimension.Graded
end
