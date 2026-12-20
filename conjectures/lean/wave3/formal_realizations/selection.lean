module
public import wave3.formal_realizations.manifold
@[expose] public section
noncomputable section
namespace Wave3.Formal
open HigherOrderPDE Gromov.Targets Wave3.Global Wave3.Waring
open scoped Manifold ContDiff
open Filter Topology
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

variable [IsManifold 𝓘(ℝ,R n) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "I" => 𝓘(ℝ,R n)

lemma select_coeff {z : Fin m → M → ℝ} (hz : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (z i))
    (hs : Spans (n := n) p z) {g : TM I M → ℝ} (hg : ContinuousTensor p g) :
    ∃ c : Fin m → M → ℝ, (∀ i, Continuous (c i)) ∧
      ∀ w, (∑ i, c i w.1 * d I (z i) w ^ p) = g w := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let t (x : M) : Set (Fin m → ℝ) :=
    {u | ∀ v : TangentSpace I x, (∑ i, u i * d I (z i) ⟨x,v⟩ ^ p) = g ⟨x,v⟩}
  have ht (x : M) : Convex ℝ (t x) := by
    intro u hu w hw a b _ _ hab v
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,←Finset.mul_sum,hu v,hw v]
    rw [←add_mul,hab,one_mul]
  have hl (x : M) : ∃ U ∈ 𝓝 x, ∃ f : M → Fin m → ℝ,
      ContinuousOn f U ∧ ∀ y ∈ U, f y ∈ t y := by
    obtain ⟨U,ho,hx,q,a,b,ha,hb,he⟩ := hg x
    obtain ⟨K,hxK,hK,sub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
    choose B hB eB using fun j k => extend_local hK ho sub (hb j k)
    choose c hc ec using fun j => span_coeff (z := z)
      (fun f hf => glue_local (g := fun w => d I f w ^ p) (local_atom hz hs f hf))
      (monomial _ (hB j))
    refine ⟨K,hxK,fun y i => ∑ j, a j y * c j i y,?_,fun y hy v => ?_⟩
    · exact continuousOn_pi.mpr fun i => continuousOn_finsetSum _ fun j _ =>
        ((ha j).mono sub).mul (hc j i).continuous.continuousOn
    rw [he y (sub hy) v]
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum,ec j ⟨y,v⟩]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    have de := (eB j k y hy).mfderiv_eq (I' := 𝓘(ℝ)) («I» := I)
    unfold d mvfderiv
    rw [de]
    rfl
  obtain ⟨f,hf⟩ := exists_continuous_forall_mem_convex_of_local ht hl
  exact ⟨fun i x => f x i,continuous_pi_iff.mp f.continuous,fun w => hf w.1 w.2⟩

theorem formal_of_spans (ho : Odd p) {z : Fin (symDim n p + n) → M → ℝ}
    (hz : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (z i)) (hs : Spans (n := n) p z) :
    ManifoldBound (n := n) p M := by
  refine ⟨z,hz,fun g hg => ?_⟩
  obtain ⟨c,hc,he⟩ := select_coeff hz hs hg
  refine ⟨fun i x => root p (c i x),fun i => (contRoot p).comp (hc i),fun w => ?_⟩
  simp only [mul_pow,root_pow ho,he]
end Wave3.Formal
