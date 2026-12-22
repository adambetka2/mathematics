module

public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected
open Module LinearMap

variable {𝕜 V W Z U : Type*} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
  [AddCommGroup Z] [Module 𝕜 Z] [AddCommGroup U] [Module 𝕜 U]

def visibleKernel (A : V →ₗ[𝕜] W) (P : V →ₗ[𝕜] Z) : Submodule 𝕜 Z :=
  A.ker.map P

theorem mem_visibleKernel {A : V →ₗ[𝕜] W} {P : V →ₗ[𝕜] Z} {z : Z} :
    z ∈ visibleKernel A P ↔ ∃ v, A v = 0 ∧ P v = z := Iff.rfl

theorem recoverable_iff (A : V →ₗ[𝕜] W) (P : V →ₗ[𝕜] Z) (ℓ : Dual 𝕜 Z) :
    (∃ d : Dual 𝕜 W, ∀ v, d (A v) = ℓ (P v)) ↔ ℓ ∈ (visibleKernel A P).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨d, hd⟩ _ ⟨v, hv, rfl⟩
    rw [← hd, mem_ker.mp hv, map_zero]
  · intro h
    have hz : P.dualMap ℓ ∈ range A.dualMap := by
      rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun v hv => h (P v) ⟨v, hv, rfl⟩
    obtain ⟨d, hd⟩ := hz
    exact ⟨d, fun v => LinearMap.congr_fun hd v⟩

theorem recoverable_count [FiniteDimensional 𝕜 Z] (A : V →ₗ[𝕜] W) (P : V →ₗ[𝕜] Z) :
    finrank 𝕜 (visibleKernel A P) + finrank 𝕜 (visibleKernel A P).dualAnnihilator =
      finrank 𝕜 Z :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq _

def defect (A : V →ₗ[𝕜] W) (J : Z →ₗ[𝕜] W) : Submodule 𝕜 (Dual 𝕜 Z) :=
  visibleKernel A.dualMap J.dualMap

theorem test_iff (A : V →ₗ[𝕜] W) (J : Z →ₗ[𝕜] W) (z : Z) :
    z ∈ (defect A J).dualCoannihilator ↔ ∃ v, A v = J z := by
  change _ ↔ J z ∈ range A
  conv_rhs => rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := range A)]
  rw [Submodule.mem_dualCoannihilator, Submodule.mem_dualCoannihilator]
  unfold defect visibleKernel
  rw [ker_dualMap_eq_dualAnnihilator_range]
  constructor
  · exact fun h g hg => h (J.dualMap g) ⟨g, hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    exact h g hg

theorem liftable_eq (A : V →ₗ[𝕜] W) (J : Z →ₗ[𝕜] W) :
    (range A).comap J = (defect A J).dualCoannihilator := by
  ext z
  exact (test_iff A J z).symm

theorem lift_family_iff (A : V →ₗ[𝕜] W) (J : Z →ₗ[𝕜] W) (B : U →ₗ[𝕜] Z) :
    (∃ T : U →ₗ[𝕜] V, ∀ u, A (T u) = J (B u)) ↔
      range B ≤ (defect A J).dualCoannihilator := by
  constructor
  · rintro ⟨T, hT⟩ _ ⟨u, rfl⟩
    exact (test_iff A J _).mpr ⟨T u, hT u⟩
  · intro h
    let C : U →ₗ[𝕜] range A :=
      (J.comp B).codRestrict (range A) fun u => (test_iff A J _).mp (h ⟨u, rfl⟩)
    obtain ⟨R, hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
    exact ⟨R.comp C, fun u =>
      congrArg (fun x : range A => x.val) (LinearMap.congr_fun hR (C u))⟩

theorem defect_codimension (A : V →ₗ[𝕜] W) (J : Z →ₗ[𝕜] W)
    [FiniteDimensional 𝕜 (defect A J)] :
    finrank 𝕜 (Z ⧸ (range A).comap J) = finrank 𝕜 (defect A J) := by
  rw [liftable_eq]
  let D := defect A J
  let e := LinearEquiv.ofBijective _ (Subspace.quotDualCoannihilatorToDual_bijective D)
  exact e.finrank_eq.trans (Subspace.dual_finrank_eq (K := 𝕜) (V := D))

end Gromov.Physics.Projected
