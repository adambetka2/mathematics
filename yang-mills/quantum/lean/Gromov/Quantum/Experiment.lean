module

public import Gromov.Quantum.Dynamics

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Gromov.Quantum
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Module LinearMap
open Prolongation (allReadout sampled finite_selection)

variable {ι J Y Z : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]

def BlindLine (A : Variation ι →ₗ[ℝ] Y) (E : Variation ι →ₗ[ℝ] Z)
    (x : Variation ι) : Prop :=
  ‖x‖ = 1 ∧ A x = 0 ∧ E x ≠ 0 ∧
  ∀ (ρ : Mat ι), State ρ → ∀ r : ℝ, algebraMap ℝ (Mat ι) r ≤ ρ →
    ∀ t : ℝ, |t| ≤ r → State (ρ + matrix ι (t • x)) ∧ A (t • x) = 0 ∧
      (t ≠ 0 → E (t • x) ≠ 0)

theorem blind_iff (A : Variation ι →ₗ[ℝ] Y) (E : Variation ι →ₗ[ℝ] Z) :
    (∃ x, BlindLine A E x) ↔ ¬ (ker A ≤ ker E) := by
  constructor
  · rintro ⟨x, _, ha, he, _⟩ h
    exact he (h (mem_ker.mpr ha))
  · intro hn
    obtain ⟨x, ha, he⟩ := not_le_iff_exists_mem_notMem.mp hn
    have hx : x ≠ 0 := by rintro rfl; exact he (E.ker.zero_mem)
    have hne : ‖x‖ ≠ 0 := by simpa using hx
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [show u = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hne]
    have hA : A u = 0 := A.ker.smul_mem _ ha
    have hE : E u ≠ 0 := by
      rw [show u = _ from rfl, map_smul]
      exact smul_ne_zero (inv_ne_zero hne) (show E x ≠ 0 from he)
    refine ⟨u, hu, hA, hE, fun ρ hρ r hr t ht => ⟨state_ball hρ hr ?_, ?_, ?_⟩⟩
    · rwa [norm_smul, hu, mul_one, Real.norm_eq_abs]
    · rw [map_smul, hA, smul_zero]
    · exact fun h => by rw [map_smul]; exact smul_ne_zero h hE

theorem experiment (A : Variation ι →ₗ[ℝ] Y) (U : J → unitary (Mat ι)) :
    let T := fun i => conjugate (U i)
    let L := allReadout (K := ℝ) (V := ↥(Variation ι)) A T
    ∃ D : Finset {w : List J // w.length ≤ finrank ℝ A.ker},
      D.card ≤ finrank ℝ A.ker ∧
      let S := sampled (K := ℝ) (V := ↥(Variation ι)) A T D
      ∀ E : Variation ι →ₗ[ℝ] Z,
        (∀ ρ, Determines (Y := Y × (↥D → Y)) ρ S E ↔ Determines (Y := List J → Y) ρ L E) ∧
        ((∃ B : (Y × (↥D → Y)) →ₗ[ℝ] Z, B.comp S = E) ↔
          ¬ ∃ x, BlindLine (Y := List J → Y) L E x) := by
  intro T L
  obtain ⟨D, hd, he⟩ := finite_selection (K := ℝ) (V := ↥(Variation ι)) A T
  refine ⟨D, hd, ?_⟩
  intro S E
  change S.ker = L.ker at he
  constructor
  · intro ρ
    have eq (x : Variation ι) : S x = 0 ↔ L x = 0 := by
      rw [← mem_ker, ← mem_ker, he]
    simp only [Determines, eq]
  · rw [← factor (V := ↥(Variation ι)) S E, he, blind_iff, not_not]

end Gromov.Quantum
