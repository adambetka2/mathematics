module
public import wave3.differential_waring.glue_local
@[expose] public section
noncomputable section
namespace Wave3.Waring
open Global Gromov.Targets
open scoped Manifold ContDiff
open Filter Topology
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  [IsManifold 𝓘(ℝ,R n) ∞ M] [T2Space M] [SecondCountableTopology M]
  {z : Fin m → M → ℝ}

/-- Extend a local function while preserving its germs on a closed set. -/
lemma extend_local {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (sub : K ⊆ U)
    {f : M → ℝ} (hf : ContMDiffOn 𝓘(ℝ,R n) 𝓘(ℝ) ∞ f U) :
    ∃ F : M → ℝ, ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ F ∧ ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨b,hb,hb',_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,R n) (n := ⊤)
    hU.isClosed_compl hK (Set.disjoint_left.mpr fun _ h hK => h (sub hK))
  refine ⟨fun x => b x • f x,fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact (b.contMDiff x).smul (hf.contMDiffAt (hU.mem_nhds hx))
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hb.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hx))] with y hy
      simp [hy]
  · filter_upwards [hb'.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]

omit [IsManifold 𝓘(ℝ,R n) ∞ M] [T2Space M] [SecondCountableTopology M] in
lemma span_coeff
    (atom_solve : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ f →
      ∃ c : Fin m → M → ℝ, (∀ i, ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (c i)) ∧
      ∀ w, (∑ i, c i w.1 * d 𝓘(ℝ,R n) (z i) w ^ p) = d 𝓘(ℝ,R n) f w ^ p)
    {g : TM 𝓘(ℝ,R n) M → ℝ} (hg : g ∈ powers (forms 𝓘(ℝ,R n) M) p) :
    ∃ c : Fin m → M → ℝ, (∀ i, ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (c i)) ∧
      ∀ w, (∑ i, c i w.1 * d 𝓘(ℝ,R n) (z i) w ^ p) = g w := by
  induction hg using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨_,f,hf,rfl⟩,rfl⟩ := hu
    exact atom_solve f hf
  | zero =>
    exact ⟨fun _ _ => 0, fun _ => contMDiff_const, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,ha,ea⟩ := hu
    obtain ⟨b,hb,eb⟩ := hv
    refine ⟨fun i => a i + b i,fun i => (ha i).add (hb i),fun w => ?_⟩
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,ea,eb]
  | smul r u _ hu =>
    obtain ⟨a,ha,ea⟩ := hu
    refine ⟨fun i => r • a i,fun i =>
      (show ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul (ha i),
      fun w => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum,ea]

lemma glue_coeff (hp : 2 ≤ p)
    (atom_solve : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ f →
      ∃ c : Fin m → M → ℝ, (∀ i, ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (c i)) ∧
      ∀ w, (∑ i, c i w.1 * d 𝓘(ℝ,R n) (z i) w ^ p) = d 𝓘(ℝ,R n) f w ^ p)
    {g : TM 𝓘(ℝ,R n) M → ℝ} (hg : Tensor 𝓘(ℝ,R n) p g) :
    ∃ c : Fin m → M → ℝ, (∀ i, ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (c i)) ∧
      ∀ w, (∑ i, c i w.1 * d 𝓘(ℝ,R n) (z i) w ^ p) = g w := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  apply glue_local
  intro x
  obtain ⟨U,ho,hx,q,a,b,ha,hb,he⟩ := hg x
  obtain ⟨K,hxK,hK,hs⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
  choose A hA eA using fun j => extend_local hK ho hs (ha j)
  choose B hB eB using fun j k => extend_local hK ho hs (hb j k)
  let G : TM 𝓘(ℝ,R n) M → ℝ := ∑ j : Fin q, fun w => A j w.1 * ∏ k, d 𝓘(ℝ,R n) (B j k) w
  have hG : G ∈ powers (forms 𝓘(ℝ,R n) M) p :=
    Submodule.sum_mem _ (fun j _ => module_mul hp (hA j) (monomial _ (hB j)))
  obtain ⟨c,hc,ec⟩ := span_coeff atom_solve hG
  refine ⟨interior K,isOpen_interior,mem_interior_iff_mem_nhds.mpr hxK,c,
    fun i => (hc i).contMDiffOn,fun y hy v => ?_⟩
  have hk : y ∈ K := interior_subset hy
  rw [ec ⟨y,v⟩,he y (hs hk) v]
  unfold G
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [(eA j y hk).eq_of_nhds]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  have de := (eB j k y hk).mfderiv_eq (I := 𝓘(ℝ,R n)) (I' := 𝓘(ℝ))
  unfold d mvfderiv
  rw [de]
  rfl
end Wave3.Waring
