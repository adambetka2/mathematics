import Gromov.Quantum.VacuumBalance

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped RealInnerProductSpace
open Gromov.Quantum.VacuumBalance

example {X : Type*} [MeasurableSpace X] (μ : Measure X) (F J : X → ℝ)
    (ε M : ℝ) (he : 0 ≤ ε) (hs : 0 < 1-ε*M) (bound : ∀ x, -M ≤ J x)
    (hf : Integrable F μ) (hj : Integrable (fun x => F x * J x) μ)
    (hz : (∫ x, F x * J x ∂μ) = 0) :
    (∫ x, F x * (Real.sqrt (1 + ε * J x))^2 ∂μ) = ∫ x, F x ∂μ :=
  fixed_reading he hs bound F hf hj hz

example (V K M : ℝ) (hv : 0 < V) (hk : 0 < K) (hm : 0 ≤ M) :
    ∃ t : ℝ, 0 < t ∧ t*M < 1 ∧
      t*V - t^2*K/(4*(1-t*M)) = V^2/(K+2*M*V) := by
  obtain ⟨h,hs,eq⟩ := step hv hk hm
  exact ⟨_, h, sub_pos.mp hs, eq⟩

example (V K M : ℝ) (hv : 0 < V) (hk : 0 < K) (hm : 0 ≤ M) :
    (∃ t : ℝ, 0 < t ∧ t * M < 1 ∧
      t * V - t^2 * K / (4 * (1 - t * M)) =
        4 * V^2 / (Real.sqrt K + Real.sqrt (K + 4 * M * V))^2) ∧
    (∀ t : ℝ, t * M < 1 →
      t * V - t^2 * K / (4 * (1 - t * M)) ≤
        4 * V^2 / (Real.sqrt K + Real.sqrt (K + 4 * M * V))^2) := by
  obtain ⟨ht, hs, heq⟩ := step_exact hv hk hm
  exact ⟨⟨_, ht, sub_pos.mp hs, heq⟩, fun t h => (step_optimal hv hk hm (sub_pos.mpr h)).2⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

example (T : H →ₗ[ℝ] H) (z p : H)
    (hs : ∀ a b, ⟪T a,b⟫ = ⟪a,T b⟫) (hp : ∀ a, 0 ≤ ⟪a,T a⟫)
    (tz : T z = (5:ℝ) • z - (3/2:ℝ) • p)
    (tp : T p = (6:ℝ) • p - (1/2:ℝ) • z)
    (zz : ⟪z,z⟫ = 3/16) (pz : ⟪p,z⟫ = 0) :
    let gain := fun u : H => 2*⟪(1/18:ℝ) • z,u⟫ - ⟪u,T u⟫
    (∀ u, gain u ≤ 1/8424) ∧ (∃ u, gain u = 1/8424) ∧
    (∀ u, ⟪p,u⟫ = 0 → gain u ≤ 1/8640) ∧
    (∃ u, ⟪p,u⟫ = 0 ∧ gain u = 1/8640) := by
  refine ⟨fun u => (free hs hp tz tp zz pz u).1, ⟨_, (free hs hp tz tp zz pz 0).2⟩,
    fun u h => (fixed_joint hs hp tz zz pz u h).1,
    ⟨_, ?_, (fixed_joint hs hp tz zz pz z pz).2⟩⟩
  rw [real_inner_smul_right, pz, mul_zero]
