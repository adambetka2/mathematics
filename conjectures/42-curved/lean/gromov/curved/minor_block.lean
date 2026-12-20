module

public import gromov.curved.minor_gram

@[expose] public section

/-! Append scalar moment equations to a frame. Split the smooth Gram solution into two blocks. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

variable {ι β : Type} [Fintype ι] [Fintype β]

abbrev count (q : ℕ) (β : Type) [Fintype β] := Fintype.card (Fin q ⊕ β)

def block (Z : ι → R q) (H : ι → β → ℝ) (i : ι) : R (count q β) :=
  fun l => Sum.elim (Z i) (H i) ((Fintype.equivFin (Fin q ⊕ β)).symm l)

def main (q : ℕ) (β : Type) [Fintype β] : R (count q β) →L[ℝ] R q :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
    (Fintype.equivFin (Fin q ⊕ β) (.inl i))

def extra (q : ℕ) (β : Type) [Fintype β] : R (count q β) →L[ℝ] Coords β :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
    (Fintype.equivFin (Fin q ⊕ β) (.inr i))

omit [Fintype ι] in
lemma split_dot (Z : ι → R q) (H : ι → β → ℝ) (i : ι) (w : R (count q β)) :
    dot (block Z H i) w = dot (Z i) (main q β w) + ∑ j, H i j * extra q β w j := by
  unfold dot
  rw [← Equiv.sum_comp (Fintype.equivFin (Fin q ⊕ β)) (fun l => block Z H i l * w l),
    Fintype.sum_sum_type]
  simp only [block,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  rfl

lemma block_test {Z : ι → R q} {H : ι → β → ℝ}
    (h : ∀ b : Coords ι, columns _ _ Z b = 0 →
      (∀ j, ∑ i, b i * H i j = 0) → b = 0) :
    independent (block Z H) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  have he (r : Fin q ⊕ β) :=
    congrFun hb (Fintype.equivFin (Fin q ⊕ β) r)
  apply h
  · ext l
    simpa only [columns_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,block,
      Equiv.symm_apply_apply,Sum.elim_inl,Pi.zero_apply] using he (.inl l)
  · intro l
    simpa only [columns_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,block,
      Equiv.symm_apply_apply,Sum.elim_inr,Pi.zero_apply] using he (.inr l)

lemma block_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E → ι → R q} {H : E → ι → β → ℝ}
    (hz : ContDiff ℝ ∞ Z) (hh : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun w => block (Z w) (H w)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  unfold block
  cases (Fintype.equivFin (Fin q ⊕ β)).symm j with
  | inl l => exact contDiff_pi.mp (contDiff_pi.mp hz i) l
  | inr l => exact contDiff_pi.mp (contDiff_pi.mp hh i) l

end Gromov.Curved.Minor
end
