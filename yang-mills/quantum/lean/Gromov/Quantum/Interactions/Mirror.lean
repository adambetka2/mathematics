module

public import Gromov.Quantum.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Gromov.Quantum.Interactions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem inverse_mirror (L J : H →ₗ[ℝ] H) (f z w : H)
    (sym : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫) (pos : ∀ x, 0 ≤ ⟪x,L x⟫)
    (mirror : ∀ x y, ⟪J x,y⟫ = ⟪x,J y⟫)
    (commute : ∀ x, L (J x) = J (L x)) (solve : L z = f)
    (fold : w + J w = z + J z) (sep : ⟪w,J f⟫ = 0)
    (reflect : 0 ≤ ⟪w,L (J w)⟫) :
    -⟪J z,f⟫ = ⟪w,L (J w)⟫ + ⟪w-z,L (w-z)⟫ ∧ ⟪J z,f⟫ ≤ 0 := by
  have hw : J w = z + J z - w := by rw [← fold]; abel
  have hwf := congrArg (fun x => ⟪x,f⟫) fold
  simp only [inner_add_left, mirror w, sep] at hwf
  have he : -⟪J z,f⟫ = ⟪w,L (J w)⟫ + ⟪w-z,L (w-z)⟫ := by
    rw [hw, map_sub, map_add, commute, map_sub, inner_sub_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right, ← sym z w, solve,
      real_inner_comm w f, sep]
    linarith
  exact ⟨he, by linarith only [he, reflect, pos (w-z)]⟩

theorem pinned_energy {S U : Type*} (energy : S → U → S → U → ℝ)
    (value : S → S → ℝ)
    (reflection : ∀ s u t v,
      energy s u s u + energy t v t v ≤ 2 * energy s u t v)
    (dominates : ∀ s u t v, energy s u t v ≤ value s t)
    (attained : ∀ s, ∃ u v, value s s = energy s u s v)
    (symmetrize : ∀ s u v, ∃ w, energy s u s v ≤ energy s w s w)
    (s t : S) :
    value s s + value t t ≤ 2 * value s t := by
  have diagonal (a : S) : ∃ w, value a a = energy a w a w := by
    obtain ⟨u,v,he⟩ := attained a
    obtain ⟨w, hw⟩ := symmetrize a u v
    exact ⟨w, le_antisymm (he.le.trans hw) (dominates a w a w)⟩
  obtain ⟨u,hu⟩ := diagonal s
  obtain ⟨v,hv⟩ := diagonal t
  rw [hu,hv]
  exact (reflection s u t v).trans (mul_le_mul_of_nonneg_left (dominates s u t v) (by norm_num))

end Gromov.Quantum.Interactions
