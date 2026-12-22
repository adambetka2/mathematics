module

public import Gromov.Physics.Projected.Rates

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected
open Finset

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

open Module

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {L : ℝ → X →L[ℝ] Y} {A : ℕ → X →L[ℝ] Y} {B : Z →L[ℝ] Y}
  {C : ℝ}

theorem Completes.finite_kernel [FiniteDimensional ℝ Z] {F : X →L[ℝ] Y}
    (h : Completes F B) : FiniteDimensional ℝ (LinearMap.ker F.toLinearMap.dualMap) := by
  let W := LinearMap.ker F.toLinearMap.dualMap
  let E : W →ₗ[ℝ] Dual ℝ Z := B.toLinearMap.dualMap.comp W.subtype
  refine Module.Finite.of_injective E ?_
  intro u v he
  refine Subtype.ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, z, rfl⟩ := h y
  have hu : u.val (F x) = 0 := LinearMap.congr_fun u.property x
  have hv : v.val (F x) = 0 := LinearMap.congr_fun v.property x
  have hz : u.val (B z) = v.val (B z) := LinearMap.congr_fun he z
  rw [map_add, map_add, hu, hv, hz]

theorem Completes.finite_obstacles [FiniteDimensional ℝ Z]
    (h : Completes (A 0) B) (m : Fin (k+1)) :
    FiniteDimensional ℝ (obstacles A m) := by
  have := (h.block k).finite_kernel
  unfold obstacles defect visibleKernel
  infer_instance

theorem Completes.dual_continuous [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Z]
    {F : X →L[ℝ] Y} (h : Completes F B) {ℓ : Dual ℝ Y} (hl : ℓ ∈ F.toLinearMap.dualMap.ker) :
    Continuous ℓ := by
  let T := F.coprod B
  have ht : Function.Surjective T := by
    intro y
    obtain ⟨x, z, e⟩ := h y
    exact ⟨(x, z), e⟩
  have he : (ℓ : Y → ℝ) ∘ T = (ℓ.comp B.toLinearMap : Z → ℝ) ∘ Prod.snd := by
    funext p
    have hf : ℓ (F p.1) = 0 := LinearMap.congr_fun hl _
    change ℓ (F p.1 + B p.2) = ℓ (B p.2)
    rw [map_add, hf, zero_add]
  rw [(T.isQuotientMap ht).continuous_iff, he]
  exact (ℓ.comp B.toLinearMap).continuous_of_finiteDimensional.comp continuous_snd

theorem Completes.obstacle_continuous [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Z]
    (h : Completes (A 0) B) (m : Fin (k+1)) {ℓ : Dual ℝ Y} (hl : ℓ ∈ obstacles A m) :
    Continuous ℓ := by
  obtain ⟨φ, hφ, rfl⟩ := hl
  exact ((h.block k).dual_continuous hφ).comp (slot m).continuous

def stratum (A : ℕ → X →L[ℝ] Y) (m : Fin (k+1)) : Submodule ℝ Y :=
  (LinearMap.range (block k A).toLinearMap).comap (slot m).toLinearMap

theorem mem_stratum (A : ℕ → X →L[ℝ] Y) (m : Fin (k+1)) (y : Y) :
    y ∈ stratum A m ↔ ∃ u, block k A u = slot m y := Iff.rfl

theorem Completes.stratum_codim [FiniteDimensional ℝ Z]
    (h : Completes (A 0) B) (m : Fin (k+1)) :
    finrank ℝ (Y ⧸ stratum A m) = finrank ℝ (obstacles A m) := by
  have : FiniteDimensional ℝ (defect (Projected.block k A).toLinearMap
      (slot m : Y →L[ℝ] Jet k Y).toLinearMap) := h.finite_obstacles m
  exact defect_codimension (Projected.block k A).toLinearMap (slot m : Y →L[ℝ] Jet k Y).toLinearMap

theorem Completes.stratum_closed [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Z]
    (h : Completes (A 0) B) (m : Fin (k+1)) :
    IsClosed (stratum A m : Set Y) :=
  (h.block k).closed.preimage (slot m).continuous

theorem all_orders_iff [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Z]
    (h : Expansion k L A C) (hc : 0 < C) (hflat : Completes (A 0) B) :
    (∀ y, HasOrder L k y) ↔ obstacles A (Fin.last k) = ⊥ := by
  constructor
  · intro hall
    apply eq_bot_iff.mpr
    intro ℓ hℓ
    change ℓ = 0
    ext y
    have hy : y ∈ (obstacles A (Fin.last k)).dualCoannihilator := by
      by_contra hn
      exact (h.lower hc (hflat.block k).closed _ hn).not_lower (hall y)
    exact (Submodule.mem_dualCoannihilator y).mp hy ℓ hℓ
  · intro ht y
    apply (fixed_source h hc hflat ht (Fin.last k) y).1.mpr
    rw [ht]
    simp

theorem cost_codimension [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Z]
    (h : Expansion k L A C) (hc : 0 < C) (hflat : Completes (A 0) B)
    (htop : obstacles A (Fin.last k) = ⊥) (m : Fin (k+1)) :
    ∃ S : Submodule ℝ Y, IsClosed (S : Set Y) ∧ FiniteDimensional ℝ (Y ⧸ S) ∧
      finrank ℝ (Y ⧸ S) = finrank ℝ (obstacles A m) ∧
      (∀ y, y ∈ S ↔ HasOrder L m.val y) ∧
      (∀ y, y ∉ S → NeedsOrder L (m.val+1) y) := by
  refine ⟨stratum A m, hflat.stratum_closed m, ?_, hflat.stratum_codim m, ?_, ?_⟩
  · unfold stratum
    rw [liftable_eq]
    exact Subspace.finiteDimensional_quot_dualCoannihilator_iff.mpr (hflat.finite_obstacles m)
  · intro y
    exact (order_iff_jet h hc hflat htop m y).symm
  · intro y hy
    exact h.lower hc (hflat.block k).closed m (fun hz => hy ((neutral_iff _ _ _).mp hz))

end Gromov.Physics.Projected
