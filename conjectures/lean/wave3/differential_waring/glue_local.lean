module
public import wave3.differential_waring.statement
public import wave3.globalization.algebra
@[expose] public section
noncomputable section
namespace Wave3.Waring
open Global Gromov.Targets
open scoped Manifold ContDiff
open Filter Topology
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  [IsManifold 𝓘(ℝ,R n) ∞ M] [T2Space M] [SecondCountableTopology M]
  {z : Fin m → M → ℝ}

/-- Smooth local coefficients glue since their solution sets are affine. -/
lemma glue_local {g : TM 𝓘(ℝ,R n) M → ℝ}
    (h : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ c : Fin m → M → ℝ,
      (∀ i, ContMDiffOn 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (c i) U) ∧
      ∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ,R n) y,
        (∑ i, c i y * d 𝓘(ℝ,R n) (z i) ⟨y,v⟩ ^ p) = g ⟨y,v⟩) :
    ∃ c : Fin m → M → ℝ, (∀ i, ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (c i)) ∧
      ∀ w, (∑ i, c i w.1 * d 𝓘(ℝ,R n) (z i) w ^ p) = g w := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let t (x : M) : Set (Fin m → ℝ) :=
    {u | ∀ v : TangentSpace 𝓘(ℝ,R n) x,
      (∑ i, u i * d 𝓘(ℝ,R n) (z i) ⟨x,v⟩ ^ p) = g ⟨x,v⟩}
  have ht (x : M) : Convex ℝ (t x) := by
    intro u hu w hw a b _ _ hab v
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,←Finset.mul_sum,hu v,hw v]
    rw [←add_mul,hab,one_mul]
  have hl (x : M) : ∃ U ∈ 𝓝 x, ∃ f : M → Fin m → ℝ,
      ContMDiffOn 𝓘(ℝ,R n) 𝓘(ℝ,Fin m → ℝ) ∞ f U ∧ ∀ y ∈ U, f y ∈ t y := by
    obtain ⟨U,ho,hx,c,hc,he⟩ := h x
    exact ⟨U,ho.mem_nhds hx,fun y i => c i y,contMDiffOn_pi_module_iff.mpr hc,he⟩
  obtain ⟨f,hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,R n) ht hl
  exact ⟨fun i x => f x i,contMDiff_pi_module_iff.mp f.contMDiff,fun w => hf w.1 w.2⟩
end Wave3.Waring
