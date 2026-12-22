module

public import Gromov.Quantum.States

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Gromov.Quantum
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Module LinearMap

section Algebra
variable {V Y Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]

theorem factor (A : V →ₗ[ℝ] Y) (E : V →ₗ[ℝ] Z) :
    ker A ≤ ker E ↔ ∃ B : Y →ₗ[ℝ] Z, B.comp A = E := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
    obtain ⟨B, hB⟩ := (E.comp R).exists_extend
    refine ⟨B, LinearMap.ext fun x => ?_⟩
    have e : A (R (A.rangeRestrict x)) = A x :=
      congrArg Subtype.val (LinearMap.congr_fun hR (A.rangeRestrict x))
    have z := mem_ker.mp (h (mem_ker.mpr (by rw [map_sub, e, sub_self] :
      A (R (A.rangeRestrict x) - x) = 0)))
    rw [map_sub, sub_eq_zero] at z
    exact (LinearMap.congr_fun hB (A.rangeRestrict x)).trans z
  · rintro ⟨B, rfl⟩
    exact A.ker_le_ker_comp B

theorem splitting (A : V →ₗ[ℝ] Y) :
    ∃ (R : A.range →ₗ[ℝ] V) (P : V →ₗ[ℝ] V),
      A.rangeRestrict.comp R = LinearMap.id ∧
      P = LinearMap.id - R.comp A.rangeRestrict ∧ P.comp P = P ∧ P.range = A.ker := by
  obtain ⟨R, hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let P := LinearMap.id - R.comp A.rangeRestrict
  have hide (x : V) : A.rangeRestrict (P x) = 0 := by
    change A.rangeRestrict (x - R (A.rangeRestrict x)) = 0
    rw [map_sub, ← comp_apply, hR, id_apply, sub_self]
  have fix (x : V) (hx : A.rangeRestrict x = 0) : P x = x := by
    change x - R (A.rangeRestrict x) = x
    rw [hx, map_zero, sub_zero]
  refine ⟨R, P, hR, rfl, LinearMap.ext fun x => fix _ (hide x), ?_⟩
  rw [← A.ker_rangeRestrict]
  exact le_antisymm (by rintro _ ⟨x, rfl⟩; exact hide x)
    (fun x hx => ⟨x, fix _ hx⟩)

end Algebra

variable {ι Y Z : Type*} [Fintype ι] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

def Determines (ρ : Mat ι) (A : Variation ι →ₗ[ℝ] Y) (E : Variation ι →ₗ[ℝ] Z) : Prop :=
  ∀ x, State (ρ + matrix ι x) → A x = 0 → E x = 0

theorem relative_test {ρ : Mat ι} (A : Variation ι →ₗ[ℝ] Y) (E : Variation ι →ₗ[ℝ] Z)
    (K : Submodule ℝ (Variation ι))
    (stay : ∀ x, State (ρ + matrix ι x) → A x = 0 → x ∈ K)
    (move : ∀ x ∈ K, ∃ t : ℝ, 0 < t ∧ State (ρ + matrix ι (t • x))) :
    Determines ρ A E ↔ ker A ⊓ K ≤ ker E := by
  constructor
  · intro h x hx
    obtain ⟨t, ht, hs⟩ := move x hx.2
    have e := h _ hs (by rw [map_smul, mem_ker.mp hx.1, smul_zero])
    rw [map_smul, smul_eq_zero] at e
    exact e.resolve_left ht.ne'
  · intro h x hx ha
    exact h (show x ∈ ker A ⊓ K from ⟨ha, stay x hx ha⟩)

theorem step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ}
    (hr : 0 < r) (x : V) : ∃ t : ℝ, 0 < t ∧ ‖t • x‖ ≤ r := by
  by_cases h : x = 0
  · exact ⟨1, one_pos, by simpa [h] using hr.le⟩
  have hx := norm_pos_iff.mpr h
  refine ⟨r / ‖x‖, by positivity, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx.ne']

variable [DecidableEq ι] [Nonempty ι] {ρ : Mat ι}

theorem recovery (hρ : State ρ) (hp : ρ.PosDef)
    (A : Variation ι →ₗ[ℝ] Y) (E : Variation ι →ₗ[ℝ] Z) :
    Determines ρ A E ↔ ∃ B : Y →ₗ[ℝ] Z, B.comp A = E := by
  obtain ⟨r, hr, h⟩ := margin hp
  rw [← factor (V := ↥(Variation ι)) A E, relative_test A E ⊤ (fun _ _ _ => Submodule.mem_top) (by
    intro x _
    obtain ⟨t, ht, hx⟩ := step hr x
    exact ⟨t, ht, state_ball hρ h hx⟩), inf_top_eq]

theorem rigidity (hρ : State ρ) (hp : ρ.PosDef) (A : Variation ι →ₗ[ℝ] Y) :
    Determines (Z := ↥(Variation ι)) ρ A (LinearMap.id : Variation ι →ₗ[ℝ] Variation ι) ↔ Function.Injective A := by
  rw [recovery hρ hp, ← factor (V := ↥(Variation ι)) (Z := ↥(Variation ι)), ker_id, le_bot_iff]
  exact LinearMap.ker_eq_bot (R := ℝ) (R₂ := ℝ) (M := ↥(Variation ι)) (M₂ := Y) (f := A)

theorem bending (hρ : State ρ) (hp : ρ.PosDef)
    (A : Variation ι →ₗ[ℝ] Y) (E : Variation ι →ₗ[ℝ] Z)
    (hf : ¬ Determines ρ A E) :
    ∃ (x : Variation ι) (r : ℝ), 0 < r ∧ A x = 0 ∧ E x ≠ 0 ∧
      ∀ t : ℝ, |t| ≤ r → State (ρ + matrix ι (t • x)) ∧ A (t • x) = 0 ∧
        (t ≠ 0 → E (t • x) ≠ 0) := by
  unfold Determines at hf
  push Not at hf
  obtain ⟨x, _, hA, hE⟩ := hf
  obtain ⟨s, hs, h⟩ := margin hp
  obtain ⟨r, hr, hx⟩ := step hs x
  refine ⟨x, r, hr, hA, hE, fun t ht => ⟨state_ball hρ h ?_, by simp [hA], ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs]
    rw [norm_smul, Real.norm_of_nonneg hr.le] at hx
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg x)).trans hx
  · exact fun hn => by simp [hn, hE]

omit [DecidableEq ι] in

theorem count (A : Variation ι →ₗ[ℝ] Y) :
    finrank ℝ A.range + finrank ℝ A.ker + 1 = Fintype.card ι ^ 2 := by
  exact (congrArg (· + 1) (LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := ↥(Variation ι)) A)).trans (dimension ι)

theorem underdetermined [FiniteDimensional ℝ Y] (hρ : State ρ) (hp : ρ.PosDef)
    (A : Variation ι →ₗ[ℝ] Y) (h : finrank ℝ Y + 1 < Fintype.card ι ^ 2) :
    ¬ Determines (Z := ↥(Variation ι)) ρ A (LinearMap.id : Variation ι →ₗ[ℝ] Variation ι) := by
  rw [rigidity hρ hp]
  exact fun hi => h.not_ge ((dimension ι).symm.le.trans
    (Nat.add_le_add_right (finrank_le_finrank_of_injective (R := ℝ) (M := ↥(Variation ι)) (f := A) hi) 1))

section Prescription
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [Nonempty ι] in

theorem prescribe (hρ : State ρ) {r : ℝ} (hr : algebraMap ℝ (Mat ι) r ≤ ρ)
    (A : Variation ι →ₗ[ℝ] W) (R : W →ₗ[ℝ] Variation ι)
    {C : ℝ} (cost : ∀ y, ‖R y‖ ≤ C * ‖y‖)
    (hR : ∀ y, A (R y) = y) (y : W) (k : Variation ι) (hk : A k = 0)
    (budget : C * ‖y‖ + ‖k‖ ≤ r) :
    State (ρ + matrix ι (R y + k)) ∧ A (R y + k) = y := by
  refine ⟨state_ball hρ hr ?_, by rw [map_add, hR, hk, add_zero]⟩
  exact (norm_add_le (R y) k).trans ((add_le_add_left (cost y) _).trans budget)

end Prescription

end Gromov.Quantum
