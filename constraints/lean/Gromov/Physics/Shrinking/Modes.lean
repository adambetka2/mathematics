module

public import Gromov.Physics.Shrinking.Reduction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

variable {L : X →L[ℝ] Y} {G : Y →L[ℝ] X} {D : Y →L[ℝ] Z}

def accessible (L : X →L[ℝ] Y) (D : Y →L[ℝ] Z) : Submodule ℝ Z :=
  flat.ker.map (D.comp (L - flat)).toLinearMap

theorem accessible_iff {z : Z} : z ∈ accessible L D ↔ ∃ x, flat x = 0 ∧ D (L x) = z := by
  change (∃ x, flat x = 0 ∧ D (L x - flat x) = z) ↔ _
  constructor <;> rintro ⟨x, hx, h⟩ <;> exact ⟨x, hx, by simpa [hx] using h⟩

theorem Reduction.range_iff (h : Reduction L G D) (f : Y) :
    f ∈ L.range ↔ D f ∈ accessible L D := by
  rw [accessible_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x - S (flat x), ?_, ?_⟩
    · rw [map_sub, flat_S, moments_flat, map_zero, sub_zero, sub_self]
    · change D (L (x - S (flat x))) = D (L x)
      rw [map_sub, map_sub, h.cancel, sub_zero]
  · rintro ⟨x, -, hx⟩
    refine ⟨x + G (f - L x), ?_⟩
    change L (x + G (f - L x)) = f
    rw [map_add, h.split, map_sub, hx, sub_self, map_zero, sub_zero]
    abel

theorem Reduction.closed (h : Reduction L G D) : IsClosed (L.range : Set Y) := by
  have he : (L.range : Set Y) = D ⁻¹' (accessible L D : Set Z) :=
    Set.ext (h.range_iff)
  rw [he]
  exact ((accessible L D).isClosed_of_finiteDimensional).preimage D.continuous

theorem Reduction.quotient (h : Reduction L G D) :
    Nonempty ((Y ⧸ L.range) ≃ₗ[ℝ] (Z ⧸ accessible L D)) := by
  let T := (accessible L D).mkQ.comp D.toLinearMap
  have hs : Function.Surjective T :=
    (accessible L D).mkQ_surjective.comp
      (show Function.Surjective D.toLinearMap from fun z => ⟨bumps z, h.normalized z⟩)
  have he : L.range = T.ker := by
    ext f
    change f ∈ L.range ↔ Submodule.Quotient.mk (D f) = (0 : Z ⧸ accessible L D)
    rw [Submodule.Quotient.mk_eq_zero, h.range_iff]
  rw [he]
  exact ⟨T.quotKerEquivOfSurjective hs⟩

theorem Reduction.codimension (h : Reduction L G D) :
    Module.finrank ℝ (Y ⧸ L.range) + Module.finrank ℝ (accessible L D) = 10 := by
  obtain ⟨e⟩ := h.quotient
  rw [e.finrank_eq, Submodule.finrank_quotient_add_finrank]
  simp [Z]

theorem Reduction.onto_iff (h : Reduction L G D) :
    Function.Surjective L ↔ ∀ z, ∃ x, flat x = 0 ∧ D ((L-flat) x) = z := by
  constructor
  · intro hs z
    have hm : D (bumps z) ∈ accessible L D := (h.range_iff _).mp (hs _)
    rw [h.normalized] at hm
    exact hm
  · intro hs f
    exact (h.range_iff f).mpr (hs (D f))

theorem Reduction.cost_from_modes (h : Reduction L G D) {f : Y} {x : X}
    (hx : flat x = 0) (he : D ((L-flat) x) = D f) :
    ∃ u, L u = f ∧ ‖u‖ ≤ 2*‖S‖*‖f‖ + (1+2*‖S‖*‖L-flat‖)*‖x‖ := by
  refine ⟨x + G (f - (L-flat) x), ?_, ?_⟩
  · rw [map_add, h.split, map_sub, he, sub_self, map_zero, sub_zero,
      show (L-flat) x = L x - flat x from rfl, hx, sub_zero]
    abel
  · refine (norm_add_le _ _).trans ((add_le_add le_rfl (G.le_opNorm _)).trans ?_)
    have ha := (norm_sub_le f ((L-flat) x)).trans (add_le_add le_rfl ((L-flat).le_opNorm x))
    calc
      _ ≤ ‖x‖ + 2 * ‖S‖ * (‖f‖ + ‖L-flat‖ * ‖x‖) := by
        gcongr
        exact h.cost
      _ = _ := by ring

theorem Reduction.modes_from_solution (h : Reduction L G D) {u : X} {f : Y}
    (hu : L u = f) :
    ∃ x, flat x = 0 ∧ D ((L-flat) x) = D f ∧ ‖x‖ ≤ (1+‖S‖*‖flat‖)*‖u‖ := by
  have ha : flat (u - S (flat u)) = 0 := by
    rw [map_sub, flat_S, moments_flat, map_zero, sub_zero, sub_self]
  refine ⟨u - S (flat u), ha, ?_, ?_⟩
  · rw [show (L-flat) (u - S (flat u)) = L (u - S (flat u)) - flat (u - S (flat u)) from rfl, ha, sub_zero, map_sub, map_sub, h.cancel, hu, sub_zero]
  · have hb := (S.le_opNorm (flat u)).trans
      (mul_le_mul_of_nonneg_left (flat.le_opNorm u) (norm_nonneg S))
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl hb).trans (le_of_eq (by ring)))

end Gromov.Physics.Shrinking
