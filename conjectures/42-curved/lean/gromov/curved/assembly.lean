module

public import gromov.curved.transport

@[expose] public section

/-! Combine the lowered local solutions with the partition on the data, before applying the differential formula. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets

variable {n q k : ℕ}

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Compare

variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ, R n) ∞ M]
    {b : RingX n q}

variable {C : Targets.Cover n M} {ρ : Partition n M} {A : Plan.System n q}
    {X : M → R q} {h : Tensors n M} {Γ : Coeff q} {i : ℕ}

theorem piece_correct [T2Space M] (hρ : Inside ρ C) (hA : Inverse (correction n Γ) A b)
    (hX : X ∈ C.admissible b (Expr.budget A b)) (hh : SmoothTensor h)
    (c : Chart n M) (x : R n) (hx : x ∈ c.val.target)
    (hi : i ∈ ρ.fintsupport (c.val.symm x)) (a d : Fin n) :
    twisted Γ X (piece C ρ A b X h i) c x a d = ρ i (c.val.symm x) * h c x a d := by
  have ho := hρ.overlap hx hi
  refine twisted_weight Γ ho hX.1 (piece_smooth hρ hX hh i) hh ?_ a d
  intro u v
  let y := changeCoord c (C.chart i) x
  have hy : y ∈ C.core i := ⟨_,hρ.mem hi,rfl⟩
  have he := patch hA (C.core_open i) (core_map C i hX.1)
    (Targets.Cover.core_fits hX i) (core_weighted C ρ i hh) (core_symm C ρ i hh) ⟨y,hy⟩ u v
  simp only [map_add,read_correction] at he
  have hg := piece_on C ρ A b X h i (C.core_in i hy)
  unfold twisted linearized partialMap
  rw [hg.fderiv_eq,hg.eq_of_nhds]
  refine he.trans ?_
  unfold Targets.weighted
  rw [show (C.chart i).val.symm y = c.val.symm x from (C.chart i).val.left_inv ho.2]
  rfl

omit [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma twisted_sum (Γ : Coeff q) (X : M → R q) (Y : ℕ → M → R q)
    (I : Finset ℕ) (c : Chart n M) (x : R n)
    (hY : ∀ i ∈ I, ContDiffAt ℝ ∞ (localMap (Y i) c) x) (a b : Fin n) :
    twisted Γ X (∑ i ∈ I, Y i) c x a b = ∑ i ∈ I, twisted Γ X (Y i) c x a b := by
  unfold twisted
  rw [linearized_sum _ _ _ _ _ hY,Finset.sum_sub_distrib]
  congr 1
  unfold gammaPair
  rw [Finset.sum_comm (s := I)]
  simp only [localMap,Function.comp_apply,Finset.sum_apply,Finset.mul_sum]

theorem assemble [T2Space M] (hρ : Inside ρ C) (hA : Inverse (correction n Γ) A b)
    (hX : X ∈ C.admissible b (Expr.budget A b)) (hh : SmoothTensor h) :
    same (twisted Γ X (glue C ρ A b X h)) h := by
  intro c x hx
  funext a d
  have germ := glue_germ C ρ A b X h c hx
  have he := fun i (_ : i ∈ ρ.fintsupport (c.val.symm x)) =>
    patch_of_map (piece_smooth hρ hX hh i) c ⟨x,hx⟩
  have ht : twisted Γ X (glue C ρ A b X h) c x a d =
      ∑ i ∈ ρ.fintsupport (c.val.symm x), twisted Γ X (piece C ρ A b X h i) c x a d := by
    rw [← twisted_sum Γ X _ _ c x he]
    unfold twisted
    rw [linearized_germ germ,germ.eq_of_nhds]
  rw [ht]
  calc
    _ = ∑ i ∈ ρ.fintsupport (c.val.symm x), ρ i (c.val.symm x) * h c x a d :=
      Finset.sum_congr rfl fun _ hi => piece_correct hρ hA hX hh c x hx hi a d
    _ = h c x a d := by
      rw [← Finset.sum_mul,ρ.sum_finsupport' _ (mem_univ _) (ρ.finsupport_subset_fintsupport _),
        one_mul]

end Gromov.Curved.Poly
end
