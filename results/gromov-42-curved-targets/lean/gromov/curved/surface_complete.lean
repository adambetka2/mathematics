module

public import gromov.curved.surface_bounds

@[expose] public section

/-! Every immersed two-jet belongs to at least one of the finite frame charts. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

open Module

lemma expand_basis (w : R 4) : ∑ i, w i • basisVector i = w := by
  funext r
  simp [Finset.sum_apply,basisVector,Pi.single_apply]

lemma outside {k : ℕ} (hk : k < 4) (U : Fin k → R 4) :
    ∃ i : Fin 4, ∀ (c : R k) (t : ℝ), columns _ _ U c + t • basisVector i = 0 →
      t = 0 ∧ columns _ _ U c = 0 := by
  let L := (columns _ _ U).toLinearMap
  have hh : ∃ i : Fin 4, basisVector i ∉ LinearMap.range L := by
    by_contra! h
    have hr : LinearMap.range L = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro w
      exact show w ∈ LinearMap.range L from
        (expand_basis w) ▸ (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (w i) (h i)))
    have hd := L.finrank_range_add_finrank_ker
    rw [hr,finrank_top] at hd
    simp only [Coords,R,finrank_pi,Fintype.card_fin] at hd
    omega
  obtain ⟨i,hi⟩ := hh
  refine ⟨i,fun c t he => ?_⟩
  have ht : t = 0 := by
    by_contra hn
    apply hi
    refine ⟨t⁻¹ • (-c),?_⟩
    change columns _ _ U _ = _
    rw [map_smul,map_neg,← eq_neg_of_add_eq_zero_right he,inv_smul_smul₀ hn]
  exact ⟨ht,by simpa [ht] using he⟩

theorem complete {Z : Box} (h : independent (fun i : Fin 2 => Z (some (.inl i)))) :
    ∃ p, Z ∈ active p := by
  let U := fun i : Fin 2 => Z (some (.inl i))
  obtain ⟨i,hi⟩ := outside (by decide : 2 < 4) U
  let W := ![U 0,U 1,basisVector i]
  obtain ⟨j,hj⟩ := outside (by decide : 3 < 4) W
  refine ⟨![i,j],(injective_iff_map_eq_zero _).mpr ?_⟩
  intro c hc
  change columns _ _ (base ![i,j] Z) c = 0 at hc
  have hs : columns _ _ W ![c 0,c 1,c 2] + c 3 • basisVector j = 0 := by
    simpa [columns_apply,Fin.sum_univ_succ,base,W,U,add_assoc] using hc
  obtain ⟨h3,hw⟩ := hj _ _ hs
  have hs' : columns _ _ U ![c 0,c 1] + c 2 • basisVector i = 0 := by
    simpa [columns_apply,Fin.sum_univ_succ,W,add_assoc] using hw
  obtain ⟨h2,hu⟩ := hi _ _ hs'
  have he : (![c 0,c 1] : R 2) = 0 := h (hu.trans (map_zero _).symm)
  funext r
  fin_cases r
  · exact congrFun he 0
  · exact congrFun he 1
  · exact h2
  · exact h3

end Gromov.Curved.Surface.ChartRing
end
