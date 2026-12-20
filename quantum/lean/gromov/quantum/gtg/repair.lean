module

public import gromov.quantum.currents

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.GTG

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable {U V : Submodule ℝ H} {x u v : H}

/-- A certificate for the least-cost correction, usable even for nonclosed ranges. -/
structure Best (U : Submodule ℝ H) (x u : H) : Prop where
  mem : u ∈ U
  normal : ∀ y ∈ U, ⟪x-u,y⟫ = 0

theorem Best.split (h : Best U x u) (hv : v ∈ U) :
    ‖x-v‖^2 = ‖x-u‖^2 + ‖u-v‖^2 := by
  have he : x-v = (x-u)+(u-v) := by abel
  rw [he, norm_add_sq_real, h.normal _ (U.sub_mem h.mem hv)]
  ring

theorem Best.minimal (h : Best U x u) (hv : v ∈ U) :
    ‖x-u‖^2 ≤ ‖x-v‖^2 := by
  rw [h.split hv]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Eliminate a second space of corrections after removing its component in U.
The second normal equation must be tested on the residualized directions. -/
theorem Best.eliminate (h : Best U x u) (hv : v ∈ U ⊔ V)
    (perp : ∀ y ∈ U, ⟪v,y⟫ = 0)
    (step : ∀ z ∈ V, ∃ y ∈ U, ⟪(x-u)-v,z-y⟫ = 0) :
    Best (U ⊔ V) x (u+v) := by
  have hu : ∀ y ∈ U, ⟪(x-u)-v,y⟫ = 0 := by
    intro y hy
    rw [inner_sub_left, h.normal y hy, perp y hy, sub_zero]
  refine ⟨Submodule.add_mem _ (Submodule.mem_sup_left h.mem) hv, ?_⟩
  intro w hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨y,hy,he⟩ := step b hb
  rw [inner_sub_right, hu y hy, sub_zero] at he
  rw [← sub_sub, inner_add_right, hu a ha, he, add_zero]

theorem Best.transport (h : Best U x u) (e : H →ₗᵢ[ℝ] K) :
    Best (U.map e.toLinearMap) (e x) (e u) := by
  refine ⟨⟨u,h.mem,rfl⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change ⟪e x-e u,e z⟫ = 0
  rw [← map_sub, e.inner_map_map, h.normal z hz]

/-- A shared repair can leave a defect even when each separate problem is soluble. -/
theorem shared (a b t : H) :
    ‖a-t‖^2 + ‖b-t‖^2 = ‖a-b‖^2/2 + ‖(a+b)-(2:ℝ) • t‖^2/2 := by
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2), inner_add_left, real_inner_smul_right]
  ring

end Gromov.Quantum.GTG
