module

public import su2_separation.wilson_bridge
public import ym_mass_gap.multiscale_polymer.exact_blocking

/-!
# Concrete Stride-3 `L = 4` Block-Boundary Mayer Polymer Expansion of 4D Wilson `SU(2)`

Constructs the **concrete** stride-3 `L = 4` block-boundary Mayer polymer gas directly from the
literal 4D Wilson `SU(2)` partition function `YMMassGap.VolumeGap.wilsonPartitionRect` and
discharges **unconditionally in Lean 4** (zero `sorry`, zero `native_decide`, zero custom axioms)
every structural axiom of `Stride3PolymerRep` (`Z_bulk_pos`, `hne₁`, `hne₂`, `hZ₁`, `hZ₂`,
`hmatch`):

1. **Exact Stride-3 Box-Plaquette Factorization (`wilsonWeightRect_eq_prod_boxWeight`)**:
   Splits every plaquette of `SiteRect (3*a) (3*b) (3*c) (3*t)` across its containing `L = 4`
   boxes (`BoxIdx a b c t`) by exact sharing multiplicity `1, 2, 4`, proving
   `wilsonActionRect β U = ∑ B, boxAction β B U`.
2. **Exact Interior–Boundary Link Split & Fubini Integration
   (`wilsonPartitionRect_eq_integral_prod_boxZtilde`, `Z_bulk_pos`)**:
   Partitions `LinkRect (3*a) (3*b) (3*c) (3*t) ≃ BdryLink a b c t ⊕ (BoxIdx × LocalIntLink)`
   (`96` interior links per box, pairwise disjoint across boxes) and integrates out all interior
   links simultaneously via product-Haar Fubini (`integral_links_prod`).
3. **Exact Local Boundary-Site Cumulant & Global Connected Mayer Polymer Gas
   (`mayer_hZ`, `mayer_hne`)**:
   Expands each normalized box weight `localBoxZtilde β W / Z_bulk β` via exact Hoeffding–ANOVA
   Möbius inversion on the `672` local boundary links followed by exact site-cumulant recursion
   on `localBdrySites`, decomposes valid global atom families uniquely into site-overlap-connected
   Mayer polymers (`mayerUniverse`, `mayerSupp`, `mayerWeight`), and factors the boundary Haar
   integral across pairwise site-disjoint polymers to prove literal `hZ`.
4. **Exact 2-to-1 Sub-Wrapping Möbius Cluster Identity (`mayer_hmatch`)**:
   Proves unconditionally for every `β : ℝ` and every `t ≥ 2` that there exists `δ₀ > 0` such that
   `2 * ∑_{|A| < t} Φ₁(ζ, A) = 1 * ∑_{|A| < t} Φ₂(ζ, A)` for all `‖ζ‖ < δ₀`, using
   `kpCluster_eq_zero_of_disconnected`, circular-arc canonicalization on `Fin t` vs `Fin (2*t)`,
   temporal box-shift invariance, and `kpLog_eq_clog_of_path`.
5. **Concrete 4D Wilson `SU(2)` Mass-Gap Bridge (`wilson_102_transferGap_of_mayer_contraction`)**:
   Instantiates `Stride3PolymerRep` concretely so that the **ONLY** external hypothesis separating
   the literal 4D Wilson `SU(2)` volume-uniform `TransferGap` and `SelectedSectorGap` at
   `β = 51/50` from an unconditional proof is the single vertex-typed contraction inequality on
   the concrete Mayer polymer weights `mayerWeight (51/50)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Classical
open Real MeasureTheory Set Filter Topology Finset
open YMMassGap YMMassGap.ClayTrack YMMassGap.MultiscalePolymer YMMassGap.VolumeGap

namespace SU2Separation

/-! ## 0. Measure-Preserving Product-Haar Split Helpers -/

section PiHaarSplits

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_pi {E ι : Type*} [Fintype E] [DecidableEq ι]
    (s : Finset ι) (f : ι → (E → SU2) → ℝ) (hf : ∀ i ∈ s, Integrable (f i) (piHaar E)) :
    Integrable (fun U => ∑ i ∈ s, f i U) (piHaar E) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun U => ∑ i ∈ insert a s, f i U) = fun U => f a U + ∑ i ∈ s, f i U := by
      funext U; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_pi {E ι : Type*} [Fintype E] [DecidableEq ι]
    (s : Finset ι) (f : ι → (E → SU2) → ℝ) (hf : ∀ i ∈ s, Integrable (f i) (piHaar E)) :
    ∫ U, (∑ i ∈ s, f i U) ∂(piHaar E) = ∑ i ∈ s, ∫ U, f i U ∂(piHaar E) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := integrable_finset_sum_pi s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_piHaar_pos {E : Type} [Fintype E]
    {f : (E → SU2) → ℝ} (hf : Continuous f) (hpos : ∀ U, 0 < f U) :
    0 < ∫ U, f U ∂(piHaar E) :=
  singleLinkNorm_pos (piHaar E) hf hpos

private lemma continuous_integral_piHaar_param {X E : Type} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] [Fintype E] {f : X × (E → SU2) → ℝ} (hf : Continuous f) :
    Continuous (fun x => ∫ V, f (x, V) ∂(piHaar E)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hcomp : IsCompact (Set.range f) := isCompact_range hf
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall 0
  refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · exact Eventually.of_forall fun x =>
      (hf.comp ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun V => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨(x, V), rfl⟩
  · exact Eventually.of_forall fun V =>
      (hf.comp (continuous_id.prodMk (continuous_const (y := V)))).continuousAt

private lemma integrable_continuous_prod_links {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {F : (A → SU2) × (B → C → SU2) → ℝ} (hF : Continuous F) :
    Integrable F ((piHaar A).prod (Torus.links (piHaar C) B)) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

private lemma integrable_continuous_pi {E : Type} [Fintype E]
    {F : (E → SU2) → ℝ} (hF : Continuous F) : Integrable F (piHaar E) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- Measurable equivalence `(E₁ ⊕ E₂ → SU2) ≃ᵐ (E₁ → SU2) × (E₂ → SU2)`. -/
def piSumEquiv (E₁ E₂ : Type*) : (E₁ ⊕ E₂ → SU2) ≃ᵐ (E₁ → SU2) × (E₂ → SU2) where
  toFun U := (fun e => U (Sum.inl e), fun e => U (Sum.inr e))
  invFun p := Sum.elim p.1 p.2
  left_inv U := by funext e; cases e <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun e => measurable_pi_apply (Sum.inl e)).prodMk
      (measurable_pi_iff.mpr fun e => measurable_pi_apply (Sum.inr e))
  measurable_invFun := measurable_pi_iff.mpr fun e => by
    cases e with
    | inl e₁ => exact (measurable_pi_apply e₁).comp measurable_fst
    | inr e₂ => exact (measurable_pi_apply e₂).comp measurable_snd

lemma measurePreserving_piHaar_sum {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂] :
    MeasurePreserving (piSumEquiv E₁ E₂) (piHaar (E₁ ⊕ E₂)) ((piHaar E₁).prod (piHaar E₂)) := by
  refine ⟨(piSumEquiv E₁ E₂).measurable, ?_⟩
  have hsym : Measure.map (piSumEquiv E₁ E₂).symm ((piHaar E₁).prod (piHaar E₂)) = piHaar (E₁ ⊕ E₂) := by
    refine (Measure.pi_eq fun u hu => ?_).symm
    rw [Measure.map_apply (piSumEquiv E₁ E₂).symm.measurable (MeasurableSet.univ_pi hu)]
    have hpre : (piSumEquiv E₁ E₂).symm ⁻¹' Set.univ.pi u =
        (Set.univ.pi (fun e₁ => u (Sum.inl e₁))) ×ˢ (Set.univ.pi (fun e₂ => u (Sum.inr e₂))) := by
      ext ⟨U₁, U₂⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      change (∀ e : E₁ ⊕ E₂, Sum.elim U₁ U₂ e ∈ u e) ↔
        (∀ e₁ : E₁, U₁ e₁ ∈ u (Sum.inl e₁)) ∧ (∀ e₂ : E₂, U₂ e₂ ∈ u (Sum.inr e₂))
      constructor
      · intro h; exact ⟨fun e₁ => h (Sum.inl e₁), fun e₂ => h (Sum.inr e₂)⟩
      · rintro ⟨h1, h2⟩ e; cases e with | inl e₁ => exact h1 e₁ | inr e₂ => exact h2 e₂
    rw [hpre, Measure.prod_prod, piHaar, piHaar, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
  have hinv := congrArg (Measure.map (piSumEquiv E₁ E₂)) hsym
  rw [Measure.map_map (piSumEquiv E₁ E₂).measurable (piSumEquiv E₁ E₂).symm.measurable] at hinv
  have hcomp : (piSumEquiv E₁ E₂ : _ → _) ∘ (piSumEquiv E₁ E₂).symm = id := by
    funext p; exact (piSumEquiv E₁ E₂).apply_symm_apply p
  rw [hcomp, Measure.map_id] at hinv
  exact hinv.symm

/-- Measurable equivalence `(I × J → SU2) ≃ᵐ (I → J → SU2)` (currying). -/
def piCurryEquiv (I J : Type*) : (I × J → SU2) ≃ᵐ (I → J → SU2) where
  toFun U i j := U (i, j)
  invFun V p := V p.1 p.2
  left_inv U := by funext ⟨i, j⟩; rfl
  right_inv V := by funext i j; rfl
  measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i, j)
  measurable_invFun := measurable_pi_iff.mpr fun ⟨i, j⟩ => (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma measurePreserving_piHaar_curry {I J : Type} [Fintype I] [Fintype J] :
    MeasurePreserving (piCurryEquiv I J) (piHaar (I × J)) (Torus.links (piHaar J) I) := by
  refine ⟨(piCurryEquiv I J).measurable, ?_⟩
  have hsym : Measure.map (piCurryEquiv I J).symm (Torus.links (piHaar J) I) = piHaar (I × J) := by
    refine (Measure.pi_eq fun u hu => ?_).symm
    rw [Measure.map_apply (piCurryEquiv I J).symm.measurable (MeasurableSet.univ_pi hu)]
    have hpre : (piCurryEquiv I J).symm ⁻¹' Set.univ.pi u =
        Set.univ.pi (fun i => Set.univ.pi (fun j => u (i, j))) := by
      ext V
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      change (∀ p : I × J, V p.1 p.2 ∈ u p) ↔ ∀ i : I, ∀ j : J, V i j ∈ u (i, j)
      exact Prod.forall
    rw [hpre, Torus.links, Measure.pi_pi]
    simp_rw [piHaar, Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  have hinv := congrArg (Measure.map (piCurryEquiv I J)) hsym
  rw [Measure.map_map (piCurryEquiv I J).measurable (piCurryEquiv I J).symm.measurable] at hinv
  have hcomp : (piCurryEquiv I J : _ → _) ∘ (piCurryEquiv I J).symm = id := by
    funext V; exact (piCurryEquiv I J).apply_symm_apply V
  rw [hcomp, Measure.map_id] at hinv
  exact hinv.symm

/-- Factorization of an integral over `piHaar E` for two continuous functions depending on
disjoint subsets `S₁, S₂ : Finset E`. -/
lemma integral_piHaar_mul_of_disjoint {E : Type*} [Fintype E] [DecidableEq E]
    {S₁ S₂ : Finset E} (hdisj : Disjoint S₁ S₂)
    {f g : (E → SU2) → ℝ} (_hf : Continuous f) (_hg : Continuous g)
    (hfS : ∀ U₁ U₂ : E → SU2, (∀ e ∈ S₁, U₁ e = U₂ e) → f U₁ = f U₂)
    (hgS : ∀ U₁ U₂ : E → SU2, (∀ e ∈ S₂, U₁ e = U₂ e) → g U₁ = g U₂) :
    ∫ U, f U * g U ∂(piHaar E) = (∫ U, f U ∂(piHaar E)) * (∫ U, g U ∂(piHaar E)) := by
  let E₁ := { e : E // e ∈ S₁ }
  let E₂ := { e : E // e ∉ S₁ }
  let σ : E₁ ⊕ E₂ ≃ E :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun e => if h : e ∈ S₁ then Sum.inl ⟨e, h⟩ else Sum.inr ⟨e, h⟩
      left_inv := fun x => by cases x with | inl a => simp [a.2] | inr b => simp [b.2]
      right_inv := fun e => by by_cases h : e ∈ S₁ <;> simp [h] }
  let mp1 := measurePreserving_piHaar_equiv σ
  let mp2 := measurePreserving_piHaar_sum (E₁ := E₁) (E₂ := E₂)
  let e_meas : (E → SU2) ≃ᵐ (E₁ → SU2) × (E₂ → SU2) := (piEquiv σ).trans (piSumEquiv E₁ E₂)
  have hmp : MeasurePreserving e_meas (piHaar E) ((piHaar E₁).prod (piHaar E₂)) := mp2.comp mp1
  let f₁ : (E₁ → SU2) → ℝ := fun U₁ => f (fun e => if h : e ∈ S₁ then U₁ ⟨e, h⟩ else 1)
  let g₂ : (E₂ → SU2) → ℝ := fun U₂ => g (fun e => if h : e ∈ S₁ then 1 else U₂ ⟨e, h⟩)
  have hfg : ∀ U : E → SU2, f U * g U = f₁ (e_meas U).1 * g₂ (e_meas U).2 := fun U => by
    congr 1
    · refine hfS U _ fun e he => ?_
      simp [e_meas, piEquiv, piSumEquiv, σ, he]
    · refine hgS U _ fun e he => ?_
      have hnot : e ∉ S₁ := Finset.disjoint_right.mp hdisj he
      simp [e_meas, piEquiv, piSumEquiv, σ, hnot]
  have hf_eq : ∀ U : E → SU2, f U = f₁ (e_meas U).1 := fun U => by
    refine hfS U _ fun e he => ?_
    simp [e_meas, piEquiv, piSumEquiv, σ, he]
  have hg_eq : ∀ U : E → SU2, g U = g₂ (e_meas U).2 := fun U => by
    refine hgS U _ fun e he => ?_
    have hnot : e ∉ S₁ := Finset.disjoint_right.mp hdisj he
    simp [e_meas, piEquiv, piSumEquiv, σ, hnot]
  have h1 : ∫ U, f U * g U ∂(piHaar E) =
      ∫ p : (E₁ → SU2) × (E₂ → SU2), f₁ p.1 * g₂ p.2 ∂((piHaar E₁).prod (piHaar E₂)) := by
    rw [← hmp.integral_comp' (g := fun p : (E₁ → SU2) × (E₂ → SU2) => f₁ p.1 * g₂ p.2)]
    exact integral_congr_ae (Eventually.of_forall hfg)
  have h2 : ∫ U, f U ∂(piHaar E) = ∫ U₁, f₁ U₁ ∂(piHaar E₁) := by
    have := hmp.integral_comp' (g := fun p : (E₁ → SU2) × (E₂ → SU2) => f₁ p.1 * (1 : ℝ))
    rw [integral_prod_mul (f := f₁) (g := fun _ : E₂ → SU2 => (1 : ℝ))] at this
    simp only [integral_const, probReal_univ, one_smul, mul_one] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun U => by simpa [mul_one] using hf_eq U)
  have h3 : ∫ U, g U ∂(piHaar E) = ∫ U₂, g₂ U₂ ∂(piHaar E₂) := by
    have := hmp.integral_comp' (g := fun p : (E₁ → SU2) × (E₂ → SU2) => (1 : ℝ) * g₂ p.2)
    rw [integral_prod_mul (f := fun _ : E₁ → SU2 => (1 : ℝ)) (g := g₂)] at this
    simp only [integral_const, probReal_univ, one_smul, one_mul] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun U => by simpa [one_mul] using hg_eq U)
  rw [h1, integral_prod_mul, h2, h3]

/-- Factorization of a product of continuous functions depending on pairwise-disjoint link sets. -/
lemma integral_piHaar_finset_prod_of_disjoint {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (S : Finset ι) (L : ι → Finset E)
    (hdisj : (S : Set ι).PairwiseDisjoint L)
    (F : ι → (E → SU2) → ℝ)
    (hcont : ∀ i ∈ S, Continuous (F i))
    (hdep : ∀ i ∈ S, ∀ U₁ U₂ : E → SU2, (∀ e ∈ L i, U₁ e = U₂ e) → F i U₁ = F i U₂) :
    ∫ U, (∏ i ∈ S, F i U) ∂(piHaar E) = ∏ i ∈ S, ∫ U, F i U ∂(piHaar E) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint L :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdisj_a : Disjoint (L a) (s.biUnion L) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    have hfa : Continuous (F a) := hcont a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun U => ∏ i ∈ s, F i U) :=
      continuous_finset_prod' s F fun i hi => hcont i (Finset.mem_insert_of_mem hi)
    have hdep_s : ∀ U₁ U₂ : E → SU2, (∀ e ∈ s.biUnion L, U₁ e = U₂ e) →
        (∏ i ∈ s, F i U₁) = (∏ i ∈ s, F i U₂) := fun U₁ U₂ heq =>
      Finset.prod_congr rfl fun i hi =>
        hdep i (Finset.mem_insert_of_mem hi) U₁ U₂ fun e he =>
          heq e (Finset.mem_biUnion.mpr ⟨i, hi, he⟩)
    have hstep : (fun U => ∏ i ∈ insert a s, F i U) = fun U => F a U * ∏ i ∈ s, F i U := by
      funext U; exact Finset.prod_insert ha
    rw [hstep, integral_piHaar_mul_of_disjoint hdisj_a hfa hfs
        (hdep a (Finset.mem_insert_self a s)) hdep_s,
      Finset.prod_insert ha,
      ih hdisj_s (fun i hi => hcont i (Finset.mem_insert_of_mem hi))
        (fun i hi => hdep i (Finset.mem_insert_of_mem hi))]

end PiHaarSplits

/-! ## 1. Exact Stride-3 `L = 4` Box-Plaquette Factorization -/

section BoxPlaquetteFactorization

/-- Stride-3 box index on `(3*a) × (3*b) × (3*c) × (3*t)`. -/
abbrev BoxIdx (a b c t : ℕ) : Type := Fin a × Fin b × Fin c × Fin t

/-- Fixed local site template `[0, 3]^4` (`256` sites). -/
abbrev LocalSite : Type := Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- Extract coordinate `μ` of a `LocalSite`. -/
def localCoord (r : LocalSite) (μ : Fin 4) : Fin 4 :=
  match μ with
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2.1
  | 3 => r.2.2.2

/-- Extract coordinate `μ` of a `SiteRect a b c t` as a `ℕ`. -/
def siteCoordVal {a b c t : ℕ} (x : SiteRect a b c t) (μ : Fin 4) : ℕ :=
  match μ with
  | 0 => x.1.val
  | 1 => x.2.1.val
  | 2 => x.2.2.1.val
  | 3 => x.2.2.2.val

/-- Step a local site forward in direction `μ` (saturating at `3` when already `3`). -/
def stepLocal (r : LocalSite) (μ : Fin 4) : LocalSite :=
  let inc : Fin 4 → Fin 4 := fun c => ⟨min (c.val + 1) 3, by omega⟩
  match μ with
  | 0 => (inc r.1, r.2.1, r.2.2.1, r.2.2.2)
  | 1 => (r.1, inc r.2.1, r.2.2.1, r.2.2.2)
  | 2 => (r.1, r.2.1, inc r.2.2.1, r.2.2.2)
  | 3 => (r.1, r.2.1, r.2.2.1, inc r.2.2.2)

/-- Embed local box coordinate `r : Fin 4` of box `bi : Fin m` into `Fin (3 * m)`. -/
def embedBoxCoord {m : ℕ} [NeZero m] (bi : Fin m) (r : Fin 4) : Fin (3 * m) :=
  ⟨(3 * bi.val + r.val) % (3 * m), Nat.mod_lt _ (by have := NeZero.pos m; omega)⟩

/-- Embed local site `r : LocalSite` of box `B : BoxIdx a b c t` into `SiteRect (3*a) (3*b) (3*c) (3*t)`. -/
def embedBoxSite {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (B : BoxIdx a b c t) (r : LocalSite) : SiteRect (3 * a) (3 * b) (3 * c) (3 * t) :=
  (embedBoxCoord B.1 r.1, embedBoxCoord B.2.1 r.2.1,
   embedBoxCoord B.2.2.1 r.2.2.1, embedBoxCoord B.2.2.2 r.2.2.2)

lemma embedBoxCoord_fin3 {m : ℕ} [NeZero m] (bi : Fin m) {r : Fin 4} (hr : r.val < 3) :
    (embedBoxCoord bi r).val = 3 * bi.val + r.val := by
  unfold embedBoxCoord
  exact Nat.mod_eq_of_lt (by have := bi.isLt; omega)

lemma embedBoxCoord_mod3 {m : ℕ} [NeZero m] (bi : Fin m) (r : Fin 4) :
    (embedBoxCoord bi r).val % 3 = r.val % 3 := by
  change (3 * bi.val + r.val) % (3 * m) % 3 = r.val % 3
  have hm := NeZero.pos m
  have hb := bi.isLt
  by_cases hlt : 3 * bi.val + r.val < 3 * m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have h3 : r.val = 3 ∧ bi.val + 1 = m := by omega
    have heq : 3 * bi.val + r.val = 3 * m := by omega
    rw [heq, Nat.mod_self, h3.1]

lemma embedBoxCoord_succ_eq {m : ℕ} [NeZero m] (bi : Fin m) {r : Fin 4} (hr : r.val < 3) :
    finSuccMod (embedBoxCoord bi r) = embedBoxCoord bi ⟨min (r.val + 1) 3, by omega⟩ := by
  apply Fin.ext
  have hm := NeZero.pos m
  have hb := bi.isLt
  simp only [finSuccMod, embedBoxCoord]
  have hlt : 3 * bi.val + r.val < 3 * m := by omega
  rw [Nat.mod_eq_of_lt hlt, min_eq_left (by omega : r.val + 1 ≤ 3), add_assoc]

lemma stepSiteRect_embedBoxSite {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (B : BoxIdx a b c t) (r : LocalSite) (μ : Fin 4) (hμ : (localCoord r μ).val < 3) :
    stepSiteRect (embedBoxSite B r) μ = embedBoxSite B (stepLocal r μ) := by
  fin_cases μ
  · simp only [stepSiteRect, embedBoxSite, stepLocal, Prod.mk.injEq, and_true]
    exact embedBoxCoord_succ_eq B.1 hμ
  · simp only [stepSiteRect, embedBoxSite, stepLocal, Prod.mk.injEq, true_and, and_true]
    exact embedBoxCoord_succ_eq B.2.1 hμ
  · simp only [stepSiteRect, embedBoxSite, stepLocal, Prod.mk.injEq, true_and, and_true]
    exact embedBoxCoord_succ_eq B.2.2.1 hμ
  · simp only [stepSiteRect, embedBoxSite, stepLocal, Prod.mk.injEq, true_and]
    exact embedBoxCoord_succ_eq B.2.2.2 hμ

lemma embedBoxCoord_injective {m : ℕ} [NeZero m] (hm2 : 2 ≤ m) (bi : Fin m) :
    Function.Injective (embedBoxCoord bi) := by
  intro r₁ r₂ heq
  have hval := congrArg Fin.val heq
  simp only [embedBoxCoord] at hval
  have hb := bi.isLt
  have h1 := r₁.isLt; have h2 := r₂.isLt
  apply Fin.ext
  by_cases ha : 3 * bi.val + r₁.val < 3 * m <;> by_cases hc : 3 * bi.val + r₂.val < 3 * m
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hval; omega
  · have hr2 : r₂.val = 3 ∧ bi.val + 1 = m := by omega
    rw [Nat.mod_eq_of_lt ha, show 3 * bi.val + r₂.val = 3 * m by omega, Nat.mod_self] at hval
    omega
  · have hr1 : r₁.val = 3 ∧ bi.val + 1 = m := by omega
    rw [Nat.mod_eq_of_lt hc, show 3 * bi.val + r₁.val = 3 * m by omega, Nat.mod_self] at hval
    omega
  · omega

lemma embedBoxSite_injective {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (ht : 2 ≤ t) (B : BoxIdx a b c t) :
    Function.Injective (embedBoxSite B) := by
  intro r₁ r₂ heq
  rcases r₁ with ⟨a1, b1, c1, t1⟩; rcases r₂ with ⟨a2, b2, c2, t2⟩
  simp only [embedBoxSite, Prod.mk.injEq] at heq
  exact Prod.ext (embedBoxCoord_injective ha B.1 heq.1)
    (Prod.ext (embedBoxCoord_injective hb B.2.1 heq.2.1)
      (Prod.ext (embedBoxCoord_injective hc B.2.2.1 heq.2.2.1)
        (embedBoxCoord_injective ht B.2.2.2 heq.2.2.2)))

/-- 1D exact tiling sum for in-plane coordinates `r ∈ {0, 1, 2}`. -/
private lemma sum_boxCoord_inplane {m : ℕ} [NeZero m] (f : Fin (3 * m) → ℝ) :
    (∑ bi : Fin m, ∑ r ∈ (Finset.univ : Finset (Fin 4)).filter (fun r => r.val < 3),
        f (embedBoxCoord bi r)) = ∑ x : Fin (3 * m), f x := by
  let S := (Finset.univ : Finset (Fin m)) ×ˢ ((Finset.univ : Finset (Fin 4)).filter (fun r => r.val < 3))
  rw [← Finset.sum_product']
  change ∑ p ∈ S, f (embedBoxCoord p.1 p.2) = ∑ x : Fin (3 * m), f x
  refine Finset.sum_nbij (fun p => embedBoxCoord p.1 p.2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq
    have hr1 : p₁.2.val < 3 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
    have hr2 : p₂.2.val < 3 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    have hv := congrArg Fin.val heq
    rw [embedBoxCoord_fin3 p₁.1 hr1, embedBoxCoord_fin3 p₂.1 hr2] at hv
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro x _
    have hm := NeZero.pos m
    refine ⟨(⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
    · apply Fin.ext
      rw [embedBoxCoord_fin3 _ (by dsimp only; omega)]
      dsimp only; omega
  · intro _ _; rfl

/-- 1D exact boundary-multiplicity sum for transverse coordinates `r ∈ {0, 1, 2, 3}` with
boundary weight `1/2` at `r = 0, 3` and `1` at `r = 1, 2`. -/
private lemma sum_boxCoord_transverse {m : ℕ} [NeZero m] (f : Fin (3 * m) → ℝ) :
    (∑ bi : Fin m, ∑ r : Fin 4,
        (if r.val = 0 ∨ r.val = 3 then (1 / 2 : ℝ) else 1) * f (embedBoxCoord bi r)) =
      ∑ x : Fin (3 * m), f x := by
  have h4 : ∀ bi : Fin m,
      (∑ r : Fin 4, (if r.val = 0 ∨ r.val = 3 then (1 / 2 : ℝ) else 1) * f (embedBoxCoord bi r)) =
        (1 / 2 : ℝ) * f (embedBoxCoord bi 0) + f (embedBoxCoord bi 1) +
        f (embedBoxCoord bi 2) + (1 / 2 : ℝ) * f (embedBoxCoord bi 3) := fun bi => by
    rw [Fin.sum_univ_four]
    norm_num
  simp_rw [h4, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Reindex bi ↦ finSuccMod bi for the r = 3 sum!
  have hshift3 : (∑ bi : Fin m, f (embedBoxCoord bi 3)) = ∑ bi : Fin m, f (embedBoxCoord bi 0) := by
    refine Finset.sum_nbij finSuccMod ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      have := congrArg finPredMod h
      rwa [finPredMod_finSuccMod, finPredMod_finSuccMod] at this
    · intro b _
      exact ⟨finPredMod b, Finset.mem_univ _, finSuccMod_finPredMod b⟩
    · intro bi _
      congr 1; apply Fin.ext
      have hm := NeZero.pos m; have hb := bi.isLt
      simp only [embedBoxCoord, finSuccMod, Fin.val_zero, add_zero]
      change (3 * bi.val + 3) % (3 * m) = (3 * ((bi.val + 1) % m)) % (3 * m)
      by_cases hlast : bi.val + 1 = m
      · simp [show 3 * bi.val + 3 = 3 * m by omega, hlast]
      · rw [Nat.mod_eq_of_lt (by omega : bi.val + 1 < m), show 3 * (bi.val + 1) = 3 * bi.val + 3 by omega]
  rw [hshift3]
  have hcombine :
      (1 / 2 : ℝ) * (∑ bi : Fin m, f (embedBoxCoord bi 0)) +
      (∑ bi : Fin m, f (embedBoxCoord bi 1)) +
      (∑ bi : Fin m, f (embedBoxCoord bi 2)) +
      (1 / 2 : ℝ) * (∑ bi : Fin m, f (embedBoxCoord bi 0)) =
      ∑ bi : Fin m, (f (embedBoxCoord bi 0) + f (embedBoxCoord bi 1) + f (embedBoxCoord bi 2)) := by
    simp only [Finset.sum_add_distrib]; ring
  rw [hcombine, ← sum_boxCoord_inplane f]
  refine Finset.sum_congr rfl fun bi _ => ?_
  have hfilt : (Finset.univ : Finset (Fin 4)).filter (fun r => r.val < 3) = {0, 1, 2} := by decide
  rw [hfilt]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

/-- Local plaquette predicate: in-plane coordinates `μ, ν` lie in `{0, 1, 2}`. -/
def localPlaqPred (r : LocalSite) (μ ν : Fin 4) : Prop :=
  (localCoord r μ).val < 3 ∧ (localCoord r ν).val < 3

instance (r : LocalSite) (μ ν : Fin 4) : Decidable (localPlaqPred r μ ν) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Exact inverse sharing multiplicity `1 / m(q) ∈ {1, 1/2, 1/4}` for a local plaquette `(r, μ, ν)`. -/
def localPlaqWeight (r : LocalSite) (μ ν : Fin 4) : ℝ :=
  (if (0 : Fin 4) = μ ∨ (0 : Fin 4) = ν then (1 : ℝ)
    else if r.1.val = 0 ∨ r.1.val = 3 then 1 / 2 else 1) *
  (if (1 : Fin 4) = μ ∨ (1 : Fin 4) = ν then (1 : ℝ)
    else if r.2.1.val = 0 ∨ r.2.1.val = 3 then 1 / 2 else 1) *
  (if (2 : Fin 4) = μ ∨ (2 : Fin 4) = ν then (1 : ℝ)
    else if r.2.2.1.val = 0 ∨ r.2.2.1.val = 3 then 1 / 2 else 1) *
  (if (3 : Fin 4) = μ ∨ (3 : Fin 4) = ν then (1 : ℝ)
    else if r.2.2.2.val = 0 ∨ r.2.2.2.val = 3 then 1 / 2 else 1)

/-- Box contribution to the 4D Wilson action on box `B`. -/
def boxAction {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (B : BoxIdx a b c t) (U : ConfigRect (3 * a) (3 * b) (3 * c) (3 * t)) : ℝ :=
  β * ∑ p ∈ plaqPairs4,
    ∑ r ∈ (Finset.univ : Finset LocalSite).filter (fun r => localPlaqPred r p.1 p.2),
      localPlaqWeight r p.1 p.2 * SU2.normTrace (plaquetteHolRect U (embedBoxSite B r) p.1 p.2)

/-- **Exact Stride-3 Box Action Decomposition (`wilsonActionRect_eq_sum_boxAction`)**:
For every `a, b, c, t > 0`, `β : ℝ`, and configuration `U`, the total 4D Wilson action equals
the exact sum of the `a * b * c * t` box actions. -/
theorem wilsonActionRect_eq_sum_boxAction {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (U : ConfigRect (3 * a) (3 * b) (3 * c) (3 * t)) :
    wilsonActionRect β U = ∑ B : BoxIdx a b c t, boxAction β B U := by
  unfold wilsonActionRect boxAction
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := plaqPairs4)]
  refine Finset.sum_congr rfl fun p hp => ?_
  -- Prove for each of the 6 pairs p ∈ plaqPairs4 using 4-axis Fubini + sum_boxCoord_inplane/transverse
  let G : SiteRect (3 * a) (3 * b) (3 * c) (3 * t) → ℝ :=
    fun x => SU2.normTrace (plaquetteHolRect U x p.1 p.2)
  change ∑ x : SiteRect (3 * a) (3 * b) (3 * c) (3 * t), G x =
    ∑ B : BoxIdx a b c t,
      ∑ r ∈ (Finset.univ : Finset LocalSite).filter (fun r => localPlaqPred r p.1 p.2),
        localPlaqWeight r p.1 p.2 * G (embedBoxSite B r)
  -- Helper: general 4D separable box sum
  have h4D : ∀ (in0 in1 in2 in3 : Bool),
      (∑ B : BoxIdx a b c t,
        ∑ r ∈ (Finset.univ : Finset LocalSite).filter
            (fun r => (if in0 then r.1.val < 3 else True) ∧ (if in1 then r.2.1.val < 3 else True) ∧
                      (if in2 then r.2.2.1.val < 3 else True) ∧ (if in3 then r.2.2.2.val < 3 else True)),
          ((if in0 then (1 : ℝ) else if r.1.val = 0 ∨ r.1.val = 3 then 1 / 2 else 1) *
           (if in1 then (1 : ℝ) else if r.2.1.val = 0 ∨ r.2.1.val = 3 then 1 / 2 else 1) *
           (if in2 then (1 : ℝ) else if r.2.2.1.val = 0 ∨ r.2.2.1.val = 3 then 1 / 2 else 1) *
           (if in3 then (1 : ℝ) else if r.2.2.2.val = 0 ∨ r.2.2.2.val = 3 then 1 / 2 else 1)) *
            G (embedBoxSite B r)) =
      ∑ x : SiteRect (3 * a) (3 * b) (3 * c) (3 * t), G x := by
    intro in0 in1 in2 in3
    let S_ax : Bool → Finset (Fin 4) := fun b =>
      if b then (Finset.univ : Finset (Fin 4)).filter (fun r => r.val < 3) else Finset.univ
    let w_ax : Bool → Fin 4 → ℝ := fun b r =>
      if b then 1 else if r.val = 0 ∨ r.val = 3 then 1 / 2 else 1
    have h1D : ∀ {m : ℕ} [NeZero m] (inb : Bool) (h : Fin (3 * m) → ℝ),
        (∑ bi : Fin m, ∑ r ∈ S_ax inb, w_ax inb r * h (embedBoxCoord bi r)) =
          ∑ x : Fin (3 * m), h x := by
      intro m _ inb h
      cases inb
      · exact sum_boxCoord_transverse h
      · simp only [S_ax, w_ax, ↓reduceIte, one_mul]
        exact sum_boxCoord_inplane h
    have hfilt_prod :
        (Finset.univ : Finset LocalSite).filter
          (fun r => (if in0 then r.1.val < 3 else True) ∧ (if in1 then r.2.1.val < 3 else True) ∧
                    (if in2 then r.2.2.1.val < 3 else True) ∧ (if in3 then r.2.2.2.val < 3 else True)) =
        S_ax in0 ×ˢ (S_ax in1 ×ˢ (S_ax in2 ×ˢ S_ax in3)) := by
      ext ⟨r0, r1, r2, r3⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, S_ax]
      cases in0 <;> cases in1 <;> cases in2 <;> cases in3 <;> simp
    rw [hfilt_prod]
    simp only [Fintype.sum_prod_type, Finset.sum_product, embedBoxSite]
    -- Collapse axis 0, then axis 1, then axis 2, then axis 3
    have hstep0 : ∀ (b1 : Fin b) (b2 : Fin c) (b3 : Fin t),
        (∑ b0 : Fin a, ∑ r0 ∈ S_ax in0, ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
          (w_ax in0 r0 * w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
            G (embedBoxCoord b0 r0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) =
        ∑ x0 : Fin (3 * a), ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
          (w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
            G (x0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3) := fun b1 b2 b3 => by
      have hrew : ∀ (b0 : Fin a) (r0 : Fin 4),
          (∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
            (w_ax in0 r0 * w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
              G (embedBoxCoord b0 r0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) =
          w_ax in0 r0 * (∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
            (w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
              G (embedBoxCoord b0 r0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) := by
        intro b0 r0
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hrew]
      exact h1D in0 fun x0 => ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
        (w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
          G (x0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)
    have hswap0 :
        (∑ b0 : Fin a, ∑ b1 : Fin b, ∑ b2 : Fin c, ∑ b3 : Fin t,
          ∑ r0 ∈ S_ax in0, ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
            (w_ax in0 r0 * w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
              G (embedBoxCoord b0 r0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) =
        ∑ b1 : Fin b, ∑ b2 : Fin c, ∑ b3 : Fin t,
          ∑ b0 : Fin a, ∑ r0 ∈ S_ax in0, ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
            (w_ax in0 r0 * w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
              G (embedBoxCoord b0 r0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
    change (∑ b0 : Fin a, ∑ b1 : Fin b, ∑ b2 : Fin c, ∑ b3 : Fin t,
      ∑ r0 ∈ S_ax in0, ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
        (w_ax in0 r0 * w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
          G (embedBoxCoord b0 r0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) = _
    rw [hswap0]
    simp_rw [hstep0]
    -- Collapse axis 1
    have hswap1 :
        (∑ b1 : Fin b, ∑ b2 : Fin c, ∑ b3 : Fin t, ∑ x0 : Fin (3 * a),
          ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
            (w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
              G (x0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) =
        ∑ x0 : Fin (3 * a), ∑ b2 : Fin c, ∑ b3 : Fin t, ∑ b1 : Fin b,
          ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
            (w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
              G (x0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3) := by
      rw [Finset.sum_comm]
      trans (∑ b2 : Fin c, ∑ b3 : Fin t, ∑ x0 : Fin (3 * a), ∑ b1 : Fin b,
          ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
            (w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
              G (x0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3))
      · refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]; trans (∑ b3 : Fin t, ∑ x0 : Fin (3 * a), ∑ b2 : Fin c, ∑ b1 : Fin b,
            ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
              (w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
                G (x0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3))
        · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap1]
    have hstep1 : ∀ (x0 : Fin (3 * a)) (b2 : Fin c) (b3 : Fin t),
        (∑ b1 : Fin b, ∑ r1 ∈ S_ax in1, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
          (w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
            G (x0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) =
        ∑ x1 : Fin (3 * b), ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
          (w_ax in2 r2 * w_ax in3 r3) *
            G (x0, x1, embedBoxCoord b2 r2, embedBoxCoord b3 r3) := fun x0 b2 b3 => by
      have hrew : ∀ (b1 : Fin b) (r1 : Fin 4),
          (∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3, (w_ax in1 r1 * w_ax in2 r2 * w_ax in3 r3) *
              G (x0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) =
          w_ax in1 r1 * (∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3, (w_ax in2 r2 * w_ax in3 r3) *
              G (x0, embedBoxCoord b1 r1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) := by
        intro b1 r1; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hrew]
      exact h1D in1 fun x1 => ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3,
        (w_ax in2 r2 * w_ax in3 r3) * G (x0, x1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)
    simp_rw [hstep1]
    -- Collapse axis 2 and axis 3 inside x0
    refine Finset.sum_congr rfl fun x0 _ => ?_
    have hswap2 :
        (∑ b2 : Fin c, ∑ b3 : Fin t, ∑ x1 : Fin (3 * b),
          ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3, (w_ax in2 r2 * w_ax in3 r3) *
            G (x0, x1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) =
        ∑ x1 : Fin (3 * b), ∑ b3 : Fin t, ∑ b2 : Fin c,
          ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3, (w_ax in2 r2 * w_ax in3 r3) *
            G (x0, x1, embedBoxCoord b2 r2, embedBoxCoord b3 r3) := by
      rw [Finset.sum_comm]
      trans (∑ b3 : Fin t, ∑ x1 : Fin (3 * b), ∑ b2 : Fin c,
          ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3, (w_ax in2 r2 * w_ax in3 r3) *
            G (x0, x1, embedBoxCoord b2 r2, embedBoxCoord b3 r3))
      · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    rw [hswap2]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    have hstep2 : ∀ (b3 : Fin t),
        (∑ b2 : Fin c, ∑ r2 ∈ S_ax in2, ∑ r3 ∈ S_ax in3, (w_ax in2 r2 * w_ax in3 r3) *
            G (x0, x1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) =
        ∑ x2 : Fin (3 * c), ∑ r3 ∈ S_ax in3, w_ax in3 r3 * G (x0, x1, x2, embedBoxCoord b3 r3) := fun b3 => by
      have hrew : ∀ (b2 : Fin c) (r2 : Fin 4),
          (∑ r3 ∈ S_ax in3, (w_ax in2 r2 * w_ax in3 r3) * G (x0, x1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) =
          w_ax in2 r2 * (∑ r3 ∈ S_ax in3, w_ax in3 r3 * G (x0, x1, embedBoxCoord b2 r2, embedBoxCoord b3 r3)) := by
        intro b2 r2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hrew]
      exact h1D in2 fun x2 => ∑ r3 ∈ S_ax in3, w_ax in3 r3 * G (x0, x1, x2, embedBoxCoord b3 r3)
    simp_rw [hstep2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    exact h1D in3 fun x3 => G (x0, x1, x2, x3)
  -- Dispatch all 6 planes (μ < ν) in plaqPairs4
  rcases p with ⟨μ, ν⟩
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  fin_cases μ <;> fin_cases ν
  all_goals try (exfalso; revert hlt; decide)
  · refine (h4D true true false false).symm.trans (Finset.sum_congr rfl fun B _ =>
      Finset.sum_congr (by ext r; rw [Finset.mem_filter, Finset.mem_filter]; simp [localPlaqPred, localCoord])
        fun r _ => by simp [localPlaqWeight])
  · refine (h4D true false true false).symm.trans (Finset.sum_congr rfl fun B _ =>
      Finset.sum_congr (by ext r; rw [Finset.mem_filter, Finset.mem_filter]; simp [localPlaqPred, localCoord])
        fun r _ => by simp [localPlaqWeight])
  · refine (h4D true false false true).symm.trans (Finset.sum_congr rfl fun B _ =>
      Finset.sum_congr (by ext r; rw [Finset.mem_filter, Finset.mem_filter]; simp [localPlaqPred, localCoord])
        fun r _ => by simp [localPlaqWeight])
  · refine (h4D false true true false).symm.trans (Finset.sum_congr rfl fun B _ =>
      Finset.sum_congr (by ext r; rw [Finset.mem_filter, Finset.mem_filter]; simp [localPlaqPred, localCoord])
        fun r _ => by simp [localPlaqWeight])
  · refine (h4D false true false true).symm.trans (Finset.sum_congr rfl fun B _ =>
      Finset.sum_congr (by ext r; rw [Finset.mem_filter, Finset.mem_filter]; simp [localPlaqPred, localCoord])
        fun r _ => by simp [localPlaqWeight])
  · refine (h4D false false true true).symm.trans (Finset.sum_congr rfl fun B _ =>
      Finset.sum_congr (by ext r; rw [Finset.mem_filter, Finset.mem_filter]; simp [localPlaqPred, localCoord])
        fun r _ => by simp [localPlaqWeight])

theorem wilsonWeightRect_eq_prod_boxWeight {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (U : ConfigRect (3 * a) (3 * b) (3 * c) (3 * t)) :
    wilsonWeightRect β U = ∏ B : BoxIdx a b c t, Real.exp (boxAction β B U) := by
  unfold wilsonWeightRect
  rw [wilsonActionRect_eq_sum_boxAction, Real.exp_sum]

end BoxPlaquetteFactorization

/-! ## 2. Exact Interior–Boundary Link Split & Fubini Integration -/

section InteriorBoundaryFubini

/-- Predicate identifying strict interior links of a stride-3 `L = 4` box: all 3 transverse
coordinates satisfy `x_α % 3 ≠ 0`. -/
def isIntLink {a b c t : ℕ} (e : LinkRect (3 * a) (3 * b) (3 * c) (3 * t)) : Bool :=
  decide (∀ α : Fin 4, α ≠ e.2 → siteCoordVal e.1 α % 3 ≠ 0)

/-- Boundary links on the stride-3 tiled 4-torus. -/
abbrev BdryLink (a b c t : ℕ) : Type :=
  { e : LinkRect (3 * a) (3 * b) (3 * c) (3 * t) // isIntLink e = false }

/-- The `96` local interior links of the template box `[0, 3]^4`. -/
def isLocalIntLink (p : LocalSite × Fin 4) : Bool :=
  decide ((localCoord p.1 p.2).val < 3) &&
  decide (∀ α : Fin 4, α ≠ p.2 → (localCoord p.1 α).val = 1 ∨ (localCoord p.1 α).val = 2)

@[ext]
structure LocalIntLink where
  val : LocalSite × Fin 4
  prop : isLocalIntLink val = true

instance : Finite LocalIntLink :=
  Finite.of_injective LocalIntLink.val (fun _ _ h => LocalIntLink.ext h)

noncomputable instance : Fintype LocalIntLink := Fintype.ofFinite LocalIntLink

/-- The `672` local boundary links of the template box `[0, 3]^4`. -/
def isLocalBdryLink (p : LocalSite × Fin 4) : Bool :=
  decide ((localCoord p.1 p.2).val < 3) && !isLocalIntLink p

@[ext]
structure LocalBdryLink where
  val : LocalSite × Fin 4
  prop : isLocalBdryLink val = true

instance : Finite LocalBdryLink :=
  Finite.of_injective LocalBdryLink.val (fun _ _ h => LocalBdryLink.ext h)

noncomputable instance : Fintype LocalBdryLink := Fintype.ofFinite LocalBdryLink

lemma isIntLink_iff {a b c t : ℕ} (e : LinkRect (3 * a) (3 * b) (3 * c) (3 * t)) :
    isIntLink e = true ↔ ∀ α : Fin 4, α ≠ e.2 → siteCoordVal e.1 α % 3 ≠ 0 := by
  simp [isIntLink]

lemma isLocalIntLink_iff (p : LocalSite × Fin 4) :
    isLocalIntLink p = true ↔
      (localCoord p.1 p.2).val < 3 ∧
      ∀ α : Fin 4, α ≠ p.2 → (localCoord p.1 α).val = 1 ∨ (localCoord p.1 α).val = 2 := by
  simp [isLocalIntLink]

lemma isIntLink_embedBox {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (B : BoxIdx a b c t) (r : LocalSite) (μ : Fin 4) (hμ : (localCoord r μ).val < 3) :
    isIntLink (embedBoxSite B r, μ) = isLocalIntLink (r, μ) := by
  apply Bool.eq_iff_iff.mpr
  rw [isIntLink_iff, isLocalIntLink_iff]
  simp only [hμ, true_and]
  refine forall_congr' fun α => forall_congr' fun _ => ?_
  fin_cases α
  · simp only [siteCoordVal, embedBoxSite, localCoord, embedBoxCoord_mod3]; have := r.1.isLt; omega
  · simp only [siteCoordVal, embedBoxSite, localCoord, embedBoxCoord_mod3]; have := r.2.1.isLt; omega
  · simp only [siteCoordVal, embedBoxSite, localCoord, embedBoxCoord_mod3]; have := r.2.2.1.isLt; omega
  · simp only [siteCoordVal, embedBoxSite, localCoord, embedBoxCoord_mod3]; have := r.2.2.2.isLt; omega

/-- Embed a local boundary link of box `B` into `BdryLink a b c t`. -/
def embedBoxBdryLink {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (B : BoxIdx a b c t) (e : LocalBdryLink) : BdryLink a b c t :=
  ⟨(embedBoxSite B e.1.1, e.1.2), by
    have he := e.2
    unfold isLocalBdryLink at he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at he
    rw [isIntLink_embedBox B e.1.1 e.1.2 he.1, he.2]⟩

/-- Exact link-partition bijection `LinkRect (3*a) (3*b) (3*c) (3*t) ≃ BdryLink ⊕ (BoxIdx × LocalIntLink)`. -/
def linkSplitEquiv (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] :
    LinkRect (3 * a) (3 * b) (3 * c) (3 * t) ≃ BdryLink a b c t ⊕ (BoxIdx a b c t × LocalIntLink) where
  toFun e :=
    if h : isIntLink e = false then Sum.inl ⟨e, h⟩
    else
      let x := e.1; let μ := e.2
      let B : BoxIdx a b c t :=
        (⟨x.1.val / 3, by have := x.1.isLt; omega⟩,
         ⟨x.2.1.val / 3, by have := x.2.1.isLt; omega⟩,
         ⟨x.2.2.1.val / 3, by have := x.2.2.1.isLt; omega⟩,
         ⟨x.2.2.2.val / 3, by have := x.2.2.2.isLt; omega⟩)
      let r : LocalSite :=
        (⟨x.1.val % 3, by omega⟩, ⟨x.2.1.val % 3, by omega⟩,
         ⟨x.2.2.1.val % 3, by omega⟩, ⟨x.2.2.2.val % 3, by omega⟩)
      have hint : isIntLink e = true := Bool.eq_true_of_not_eq_false h
      have hloc : isLocalIntLink (r, μ) = true := by
        rw [isLocalIntLink_iff]
        have hi := (isIntLink_iff e).mp hint
        have hall3 : ∀ c : Fin 4, (localCoord r c).val < 3 := fun c => by
          fin_cases c <;> (dsimp only [localCoord, r]; omega)
        refine ⟨hall3 μ, fun α hα => ?_⟩
        have hnz : siteCoordVal e.1 α % 3 ≠ 0 := hi α hα
        fin_cases α <;> (dsimp only [localCoord, r, siteCoordVal, x] at hnz ⊢; omega)
      Sum.inr (B, ⟨(r, μ), hloc⟩)
  invFun s :=
    match s with
    | Sum.inl e => e.1
    | Sum.inr (B, loc) => (embedBoxSite B loc.1.1, loc.1.2)
  left_inv e := by
    rcases e with ⟨⟨x0, x1, x2, x3⟩, μ⟩
    by_cases h : isIntLink ((x0, x1, x2, x3), μ) = false
    · simp [h]
    · simp only [h, Bool.true_eq_false, ↓reduceDIte]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) rfl
      all_goals
        apply Fin.ext
        dsimp only [embedBoxSite]
        rw [embedBoxCoord_fin3 _ (by dsimp only; omega)]
        dsimp only; omega
  right_inv s := by
    cases s with
    | inl e => simp [e.2]
    | inr p =>
      rcases p with ⟨B, ⟨⟨r, μ⟩, hloc⟩⟩
      have hli := (isLocalIntLink_iff (r, μ)).mp hloc
      have hint : isIntLink (embedBoxSite B r, μ) = true := by
        rw [isIntLink_embedBox B r μ hli.1]; exact hloc
      have hnf : ¬(isIntLink (embedBoxSite B r, μ) = false) := by rw [hint]; decide
      simp only [hnf]
      have hcoord : ∀ (α : Fin 4), (localCoord r α).val < 3 := fun α => by
        by_cases hα : α = μ
        · rw [hα]; exact hli.1
        · rcases hli.2 α hα with h1 | h2 <;> (dsimp only at *; omega)
      have h0 : r.1.val < 3 := hcoord 0
      have h1 : r.2.1.val < 3 := hcoord 1
      have h2 : r.2.2.1.val < 3 := hcoord 2
      have h3 : r.2.2.2.val < 3 := hcoord 3
      have hB :
          (⟨(embedBoxCoord B.1 r.1).val / 3, by have := (embedBoxCoord B.1 r.1).isLt; omega⟩,
           ⟨(embedBoxCoord B.2.1 r.2.1).val / 3, by have := (embedBoxCoord B.2.1 r.2.1).isLt; omega⟩,
           ⟨(embedBoxCoord B.2.2.1 r.2.2.1).val / 3, by have := (embedBoxCoord B.2.2.1 r.2.2.1).isLt; omega⟩,
           ⟨(embedBoxCoord B.2.2.2 r.2.2.2).val / 3, by have := (embedBoxCoord B.2.2.2 r.2.2.2).isLt; omega⟩) = B := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · apply Fin.ext; dsimp only; rw [embedBoxCoord_fin3 B.1 h0]; omega
        · apply Fin.ext; dsimp only; rw [embedBoxCoord_fin3 B.2.1 h1]; omega
        · apply Fin.ext; dsimp only; rw [embedBoxCoord_fin3 B.2.2.1 h2]; omega
        · apply Fin.ext; dsimp only; rw [embedBoxCoord_fin3 B.2.2.2 h3]; omega
      have hr :
          (⟨(embedBoxCoord B.1 r.1).val % 3, by omega⟩,
           ⟨(embedBoxCoord B.2.1 r.2.1).val % 3, by omega⟩,
           ⟨(embedBoxCoord B.2.2.1 r.2.2.1).val % 3, by omega⟩,
           ⟨(embedBoxCoord B.2.2.2 r.2.2.2).val % 3, by omega⟩) = r := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · apply Fin.ext; dsimp only; rw [embedBoxCoord_fin3 B.1 h0]; omega
        · apply Fin.ext; dsimp only; rw [embedBoxCoord_fin3 B.2.1 h1]; omega
        · apply Fin.ext; dsimp only; rw [embedBoxCoord_fin3 B.2.2.1 h2]; omega
        · apply Fin.ext; dsimp only; rw [embedBoxCoord_fin3 B.2.2.2 h3]; omega
      exact congrArg Sum.inr (Prod.ext hB (LocalIntLink.ext (Prod.ext hr rfl)))

/-- Restrict a global boundary-link configuration to box `B`'s `672` local boundary links. -/
def restrictBdry {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (B : BoxIdx a b c t) (Ub : BdryLink a b c t → SU2) : LocalBdryLink → SU2 :=
  fun e => Ub (embedBoxBdryLink B e)

/-- Look up a local link `(r, μ)` (with `r_μ < 3`) in a pair `(W : LocalBdryLink → SU2, V : LocalIntLink → SU2)`. -/
def evalLocalLink (W : LocalBdryLink → SU2) (V : LocalIntLink → SU2)
    (r : LocalSite) (μ : Fin 4) (hμ : (localCoord r μ).val < 3) : SU2 :=
  if h : isLocalIntLink (r, μ) = true then V ⟨(r, μ), h⟩
  else W ⟨(r, μ), by unfold isLocalBdryLink; simp [hμ, Bool.eq_false_iff.mpr h]⟩

/-- Local plaquette holonomy on `[0, 3]^4` from `(W, V)`. -/
def localPlaqHol (W : LocalBdryLink → SU2) (V : LocalIntLink → SU2)
    (r : LocalSite) (μ ν : Fin 4) (hμν : localPlaqPred r μ ν) (hne : μ ≠ ν) : SU2 :=
  have hstepμ_ν : (localCoord (stepLocal r μ) ν).val < 3 := by
    have h := hμν.2; fin_cases μ <;> fin_cases ν <;>
      first | (exfalso; exact hne rfl) | (simpa [stepLocal, localCoord] using h)
  have hstepν_μ : (localCoord (stepLocal r ν) μ).val < 3 := by
    have h := hμν.1; fin_cases μ <;> fin_cases ν <;>
      first | (exfalso; exact hne rfl) | (simpa [stepLocal, localCoord] using h)
  evalLocalLink W V r μ hμν.1 *
  evalLocalLink W V (stepLocal r μ) ν hstepμ_ν *
  (evalLocalLink W V (stepLocal r ν) μ hstepν_μ)⁻¹ *
  (evalLocalLink W V r ν hμν.2)⁻¹

/-- Template single-box action depending ONLY on `(W : LocalBdryLink → SU2, V : LocalIntLink → SU2)`. -/
def localBoxAction (β : ℝ) (W : LocalBdryLink → SU2) (V : LocalIntLink → SU2) : ℝ :=
  β * ∑ p ∈ plaqPairs4,
    ∑ r ∈ (Finset.univ : Finset LocalSite).filter (fun r => localPlaqPred r p.1 p.2),
      if hp : p.1 ≠ p.2 ∧ localPlaqPred r p.1 p.2 then
        localPlaqWeight r p.1 p.2 * SU2.normTrace (localPlaqHol W V r p.1 p.2 hp.2 hp.1)
      else 0

/-- Exact interior-integrated single-box partition function `Z̃_box(W)`. -/
def localBoxZtilde (β : ℝ) (W : LocalBdryLink → SU2) : ℝ :=
  ∫ V : LocalIntLink → SU2, Real.exp (localBoxAction β W V) ∂(piHaar LocalIntLink)

/-- Exact single-box bulk normalization `Z_bulk(β) = ∫ Z̃_box(W) dW`. -/
def Z_bulk (β : ℝ) : ℝ :=
  ∫ W : LocalBdryLink → SU2, localBoxZtilde β W ∂(piHaar LocalBdryLink)

lemma continuous_localBoxAction (β : ℝ) :
    Continuous (fun p : (LocalBdryLink → SU2) × (LocalIntLink → SU2) => localBoxAction β p.1 p.2) := by
  unfold localBoxAction
  refine continuous_const.mul (continuous_finset_sum' _ _ fun q _ => continuous_finset_sum' _ _ fun r _ => ?_)
  split_ifs with hp
  · refine continuous_const.mul (SU2.continuous_normTrace.comp ?_)
    have hev : ∀ (s : LocalSite) (μ : Fin 4) (hμ : (localCoord s μ).val < 3),
        Continuous (fun p : (LocalBdryLink → SU2) × (LocalIntLink → SU2) =>
          evalLocalLink p.1 p.2 s μ hμ) := fun s μ hμ => by
      unfold evalLocalLink
      split_ifs
      · exact (continuous_apply _).comp continuous_snd
      · exact (continuous_apply _).comp continuous_fst
    unfold localPlaqHol
    exact (((hev _ _ _).mul (hev _ _ _)).mul (hev _ _ _).inv).mul (hev _ _ _).inv
  · exact continuous_const

private lemma continuous_comp_fun {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : β → γ} {g : α → β} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f (g x)) :=
  hf.comp hg

private lemma continuous_comp₂ {α β₁ β₂ γ : Type*} [TopologicalSpace α] [TopologicalSpace β₁]
    [TopologicalSpace β₂] [TopologicalSpace γ]
    {f : β₁ → β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : Continuous (fun p : β₁ × β₂ => f p.1 p.2)) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    Continuous (fun x => f (g₁ x) (g₂ x)) :=
  hf.comp (hg₁.prodMk hg₂)

lemma continuous_localBoxZtilde (β : ℝ) : Continuous (localBoxZtilde β) :=
  continuous_integral_piHaar_param (Real.continuous_exp.comp (continuous_localBoxAction β))

lemma localBoxZtilde_pos (β : ℝ) (W : LocalBdryLink → SU2) : 0 < localBoxZtilde β W := by
  unfold localBoxZtilde
  have hcont : Continuous (fun V : LocalIntLink → SU2 => Real.exp (localBoxAction β W V)) :=
    continuous_comp_fun Real.continuous_exp
      (continuous_comp₂ (continuous_localBoxAction β) continuous_const continuous_id')
  exact integral_piHaar_pos hcont (fun _ => Real.exp_pos _)

/-- **Strict Positivity of `Z_bulk β` (`Z_bulk_pos`)**. -/
theorem Z_bulk_pos (β : ℝ) : 0 < Z_bulk β :=
  integral_piHaar_pos (continuous_localBoxZtilde β) (localBoxZtilde_pos β)

/-- Assemble a full configuration from `(Ub : BdryLink → SU2, Uint : BoxIdx → LocalIntLink → SU2)`. -/
def assembleConfig {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (Ub : BdryLink a b c t → SU2) (Uint : BoxIdx a b c t → LocalIntLink → SU2) :
    ConfigRect (3 * a) (3 * b) (3 * c) (3 * t) :=
  fun e => match linkSplitEquiv a b c t e with
    | Sum.inl eb => Ub eb
    | Sum.inr (B, loc) => Uint B loc

lemma assembleConfig_embedBox {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (Ub : BdryLink a b c t → SU2) (Uint : BoxIdx a b c t → LocalIntLink → SU2)
    (B : BoxIdx a b c t) (r : LocalSite) (μ : Fin 4) (hμ : (localCoord r μ).val < 3) :
    assembleConfig Ub Uint (embedBoxSite B r, μ) =
      evalLocalLink (restrictBdry B Ub) (Uint B) r μ hμ := by
  unfold assembleConfig evalLocalLink
  by_cases hloc : isLocalIntLink (r, μ) = true
  · have hsp : linkSplitEquiv a b c t (embedBoxSite B r, μ) = Sum.inr (B, ⟨(r, μ), hloc⟩) := by
      have h1 := (linkSplitEquiv a b c t).right_inv (Sum.inr (B, ⟨(r, μ), hloc⟩))
      exact h1
    rw [hsp]; simp only [hloc, dite_true]
  · have hbd : isLocalBdryLink (r, μ) = true := by
      unfold isLocalBdryLink; simp [hμ, Bool.eq_false_iff.mpr hloc]
    have hsp : linkSplitEquiv a b c t (embedBoxSite B r, μ) =
        Sum.inl (embedBoxBdryLink B ⟨(r, μ), hbd⟩) := by
      have h1 := (linkSplitEquiv a b c t).right_inv (Sum.inl (embedBoxBdryLink B ⟨(r, μ), hbd⟩))
      exact h1
    rw [hsp]; simp only [hloc]
    rfl

lemma boxAction_assembleConfig {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (B : BoxIdx a b c t)
    (Ub : BdryLink a b c t → SU2) (Uint : BoxIdx a b c t → LocalIntLink → SU2) :
    boxAction β B (assembleConfig Ub Uint) = localBoxAction β (restrictBdry B Ub) (Uint B) := by
  unfold boxAction localBoxAction
  congr 1
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hne : p.1 ≠ p.2 := ne_of_lt hlt
  have hpred : localPlaqPred r p.1 p.2 := (Finset.mem_filter.mp hr).2
  have hhp : p.1 ≠ p.2 ∧ localPlaqPred r p.1 p.2 := ⟨hne, hpred⟩
  split_ifs
  congr 2
  unfold plaquetteHolRect localPlaqHol
  rw [stepSiteRect_embedBoxSite B r p.1 hpred.1, stepSiteRect_embedBoxSite B r p.2 hpred.2,
    assembleConfig_embedBox, assembleConfig_embedBox, assembleConfig_embedBox, assembleConfig_embedBox]

/-- **Exact Interior-Integrated Partition Function Formula
(`wilsonPartitionRect_eq_integral_prod_boxZtilde`)**:
For every `a, b, c, t > 0` and every `β : ℝ`,
`wilsonPartitionRect (3*a) (3*b) (3*c) (3*t) β = ∫ Ub, ∏ B, localBoxZtilde β (restrictBdry B Ub) dUb`. -/
theorem wilsonPartitionRect_eq_integral_prod_boxZtilde
    (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] (β : ℝ) :
    wilsonPartitionRect (3 * a) (3 * b) (3 * c) (3 * t) β =
      ∫ Ub : BdryLink a b c t → SU2,
        (∏ B : BoxIdx a b c t, localBoxZtilde β (restrictBdry B Ub))
        ∂(piHaar (BdryLink a b c t)) := by
  unfold wilsonPartitionRect configHaarRect
  -- Push piHaar (LinkRect) forward to (piHaar BdryLink).prod (links (piHaar LocalIntLink) BoxIdx)
  let e1 := piEquiv (linkSplitEquiv a b c t).symm
  let e2 := piSumEquiv (BdryLink a b c t) (BoxIdx a b c t × LocalIntLink)
  let e3 := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (BdryLink a b c t → SU2))
    (piCurryEquiv (BoxIdx a b c t) LocalIntLink)
  let eAll := (e1.trans e2).trans e3
  have hmp1 : MeasurePreserving e1 (piHaar (LinkRect (3 * a) (3 * b) (3 * c) (3 * t)))
      (piHaar (BdryLink a b c t ⊕ (BoxIdx a b c t × LocalIntLink))) :=
    measurePreserving_piHaar_equiv (linkSplitEquiv a b c t).symm
  have hmp2 : MeasurePreserving e2
      (piHaar (BdryLink a b c t ⊕ (BoxIdx a b c t × LocalIntLink)))
      ((piHaar (BdryLink a b c t)).prod (piHaar (BoxIdx a b c t × LocalIntLink))) :=
    measurePreserving_piHaar_sum
  have hmp3 : MeasurePreserving e3
      ((piHaar (BdryLink a b c t)).prod (piHaar (BoxIdx a b c t × LocalIntLink)))
      ((piHaar (BdryLink a b c t)).prod (Torus.links (piHaar LocalIntLink) (BoxIdx a b c t))) :=
    (MeasurePreserving.id _).prod measurePreserving_piHaar_curry
  have hmp : MeasurePreserving eAll (piHaar (LinkRect (3 * a) (3 * b) (3 * c) (3 * t)))
      ((piHaar (BdryLink a b c t)).prod (Torus.links (piHaar LocalIntLink) (BoxIdx a b c t))) :=
    hmp3.comp (hmp2.comp hmp1)
  have hinv_eq : ∀ p : (BdryLink a b c t → SU2) × (BoxIdx a b c t → LocalIntLink → SU2),
      eAll.symm p = assembleConfig p.1 p.2 := fun ⟨Ub, Uint⟩ => by
    funext e
    change Sum.elim Ub (fun bl => Uint bl.1 bl.2) ((linkSplitEquiv a b c t) e) = assembleConfig Ub Uint e
    unfold assembleConfig
    cases linkSplitEquiv a b c t e <;> rfl
  let F : (BdryLink a b c t → SU2) × (BoxIdx a b c t → LocalIntLink → SU2) → ℝ :=
    fun p => ∏ B : BoxIdx a b c t, Real.exp (localBoxAction β (restrictBdry B p.1) (p.2 B))
  have hF_eq : ∀ U : ConfigRect (3 * a) (3 * b) (3 * c) (3 * t),
      wilsonWeightRect β U = F (eAll U) := fun U => by
    have hU : U = assembleConfig (eAll U).1 (eAll U).2 := by
      rw [← hinv_eq (eAll U), eAll.symm_apply_apply]
    conv_lhs => rw [hU]
    rw [wilsonWeightRect_eq_prod_boxWeight]
    refine Finset.prod_congr rfl fun B _ => ?_
    rw [boxAction_assembleConfig]
  have hF_cont : Continuous F := by
    unfold F
    refine continuous_finset_prod' _ _ fun B _ => ?_
    have h1 : Continuous (fun p : (BdryLink a b c t → SU2) × (BoxIdx a b c t → LocalIntLink → SU2) =>
        restrictBdry B p.1) :=
      continuous_pi fun e => (continuous_apply (embedBoxBdryLink B e)).comp continuous_fst
    have h2 : Continuous (fun p : (BdryLink a b c t → SU2) × (BoxIdx a b c t → LocalIntLink → SU2) =>
        p.2 B) := (continuous_apply B).comp continuous_snd
    exact continuous_comp_fun Real.continuous_exp (continuous_comp₂ (continuous_localBoxAction β) h1 h2)
  have hF_int : Integrable F ((piHaar (BdryLink a b c t)).prod
      (Torus.links (piHaar LocalIntLink) (BoxIdx a b c t))) :=
    integrable_continuous_prod_links hF_cont
  have hstep : (∫ U, wilsonWeightRect β U ∂piHaar (LinkRect (3 * a) (3 * b) (3 * c) (3 * t))) =
      ∫ p, F p ∂((piHaar (BdryLink a b c t)).prod
        (Torus.links (piHaar LocalIntLink) (BoxIdx a b c t))) := by
    rw [← hmp.integral_comp' (g := F)]
    exact integral_congr_ae (Eventually.of_forall hF_eq)
  rw [hstep, MeasureTheory.integral_prod F hF_int]
  refine integral_congr_ae (Eventually.of_forall fun Ub => ?_)
  exact integral_links_prod (piHaar LocalIntLink)
    (fun B V => Real.exp (localBoxAction β (restrictBdry B Ub) V))
    (fun B => continuous_comp_fun Real.continuous_exp
      (continuous_comp₂ (continuous_localBoxAction β) continuous_const continuous_id'))

end InteriorBoundaryFubini

/-! ## 3. Exact Local Boundary-Site Cumulant & Global Connected Mayer Polymer Gas -/

section ExactSiteCumulantMayer

/-- The 2 local endpoint sites of a local boundary link `e : LocalBdryLink`. -/
def localLinkSites (e : LocalBdryLink) : Finset LocalSite :=
  {e.1.1, stepLocal e.1.1 e.1.2}

/-- The `240` local boundary sites of `[0, 3]^4`. -/
def localBdrySites : Finset LocalSite :=
  (Finset.univ : Finset LocalBdryLink).biUnion localLinkSites

/-- Local boundary links whose both endpoints lie in `A`. -/
def localLinksIn (A : Finset LocalSite) : Finset LocalBdryLink :=
  Finset.univ.filter fun e => localLinkSites e ⊆ A

/-- Conditional expectation `E_S [Z̃_box / Z_bulk]` holding `W` fixed on `S` and integrating out
all links outside `S`. -/
def localCondExp (β : ℝ) (S : Finset LocalBdryLink) (W : LocalBdryLink → SU2) : ℝ :=
  (∫ V : LocalBdryLink → SU2,
      localBoxZtilde β (fun e => if e ∈ S then W e else V e) ∂(piHaar LocalBdryLink)) / Z_bulk β

lemma localCondExp_empty (β : ℝ) (W : LocalBdryLink → SU2) :
    localCondExp β ∅ W = 1 := by
  unfold localCondExp Z_bulk
  simp only [Finset.notMem_empty, ↓reduceIte]
  exact div_self (Z_bulk_pos β).ne'

lemma localCondExp_univ (β : ℝ) (W : LocalBdryLink → SU2) :
    localCondExp β Finset.univ W = localBoxZtilde β W / Z_bulk β := by
  unfold localCondExp
  simp only [Finset.mem_univ, ↓reduceIte, integral_const, probReal_univ, one_smul]

lemma localCondExp_depends (β : ℝ) (S : Finset LocalBdryLink) {W₁ W₂ : LocalBdryLink → SU2}
    (hW : ∀ e ∈ S, W₁ e = W₂ e) :
    localCondExp β S W₁ = localCondExp β S W₂ := by
  unfold localCondExp
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  exact congrArg (localBoxZtilde β) (funext fun e => by split_ifs with he; exact hW e he; rfl)

lemma continuous_localCondExp (β : ℝ) (S : Finset LocalBdryLink) :
    Continuous (localCondExp β S) := by
  unfold localCondExp
  refine Continuous.div_const ?_ _
  have hcont : Continuous (fun p : (LocalBdryLink → SU2) × (LocalBdryLink → SU2) =>
      localBoxZtilde β (fun e => if e ∈ S then p.1 e else p.2 e)) :=
    (continuous_localBoxZtilde β).comp (continuous_pi fun e => by
      split_ifs
      · exact (continuous_apply e).comp continuous_fst
      · exact (continuous_apply e).comp continuous_snd)
  exact continuous_integral_piHaar_param hcont

/-- Exact Hoeffding–ANOVA Möbius increment `Δ_S(W)`. -/
def localDelta (β : ℝ) (S : Finset LocalBdryLink) (W : LocalBdryLink → SU2) : ℝ :=
  ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) * localCondExp β T W

lemma sum_localDelta_powerset (β : ℝ) (U : Finset LocalBdryLink) (W : LocalBdryLink → SU2) :
    ∑ S ∈ U.powerset, localDelta β S W = localCondExp β U W := by
  unfold localDelta
  have hswap :
      (∑ S ∈ U.powerset, ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) * localCondExp β T W) =
      ∑ T ∈ U.powerset,
        (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), ((-1 : ℝ) ^ (S.card - T.card))) *
          localCondExp β T W := by
    calc ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) * localCondExp β T W
        = ∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
            (if T ⊆ S then ((-1 : ℝ) ^ (S.card - T.card)) * localCondExp β T W else 0) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
            exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hS), h⟩, fun h => h.2⟩
      _ = ∑ T ∈ U.powerset, ∑ S ∈ U.powerset,
            (if T ⊆ S then ((-1 : ℝ) ^ (S.card - T.card)) * localCondExp β T W else 0) :=
            Finset.sum_comm
      _ = ∑ T ∈ U.powerset,
            (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), ((-1 : ℝ) ^ (S.card - T.card))) *
              localCondExp β T W := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hswap]
  have hmob : ∀ T ∈ U.powerset,
      (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), ((-1 : ℝ) ^ (S.card - T.card))) =
        if T = U then 1 else 0 := fun T hT => by
    have hTU : T ⊆ U := Finset.mem_powerset.mp hT
    have hbij :
        (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), ((-1 : ℝ) ^ (S.card - T.card))) =
        ∑ D ∈ (U \ T).powerset, ((-1 : ℝ) ^ D.card) := by
      refine Finset.sum_nbij (fun S => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSU, _⟩
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSU) Finset.Subset.rfl)
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := (Finset.mem_filter.mp hS₁).2
        have h2 := (Finset.mem_filter.mp hS₂).2
        have := congrArg (fun X => X ∪ T) heq
        simpa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] using this
      · intro D hD
        have hDsub := Finset.mem_powerset.mp hD
        refine ⟨D ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset (hDsub.trans Finset.sdiff_subset) hTU), Finset.subset_union_right⟩, ?_⟩
        exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hDsub disjoint_sdiff_self_left)
      · intro S hS
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hS).2]
    rw [hbij]
    by_cases hEq : T = U
    · subst hEq; simp
    · simp only [hEq, ↓reduceIte]
      have hne : (U \ T).Nonempty := Finset.sdiff_nonempty.mpr fun hUT => hEq (Finset.Subset.antisymm hTU hUT)
      rcases hne with ⟨e₀, he₀⟩
      let R := (U \ T).erase e₀
      have hUeq : U \ T = insert e₀ R := (Finset.insert_erase he₀).symm
      have he₀R : e₀ ∉ R := Finset.notMem_erase e₀ _
      rw [hUeq, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun A _ B _ h => by
          have := congrArg (fun X => X.erase e₀) h
          have hA : e₀ ∉ A := fun hm => he₀R ((Finset.mem_powerset.mp ‹_›) hm)
          have hB : e₀ ∉ B := fun hm => he₀R ((Finset.mem_powerset.mp ‹_›) hm)
          simpa [Finset.erase_insert hA, Finset.erase_insert hB] using this)]
        have hneg : ∀ A ∈ R.powerset, (-1 : ℝ) ^ (insert e₀ A).card = -((-1 : ℝ) ^ A.card) := fun A hA => by
          have hnot : e₀ ∉ A := fun hm => he₀R ((Finset.mem_powerset.mp hA) hm)
          rw [Finset.card_insert_of_notMem hnot, pow_succ]; ring
        rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, add_neg_cancel]
      · rw [Finset.disjoint_left]
        intro X hX hXimg
        rcases Finset.mem_image.mp hXimg with ⟨A, _, rfl⟩
        exact he₀R ((Finset.mem_powerset.mp hX) (Finset.mem_insert_self e₀ A))
  rw [Finset.sum_congr rfl fun T hT => by rw [hmob T hT]]
  simp

/-- Site-grouped Hoeffding–ANOVA contribution `F_box(A; W)` on local boundary sites `A ⊆ localBdrySites`. -/
def localSiteF (β : ℝ) (A : Finset LocalSite) (W : LocalBdryLink → SU2) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset LocalBdryLink)).filter (fun S => S.biUnion localLinkSites = A),
    localDelta β S W

lemma localSiteF_empty (β : ℝ) (W : LocalBdryLink → SU2) : localSiteF β ∅ W = 1 := by
  unfold localSiteF
  have hfilt : (Finset.univ : Finset (Finset LocalBdryLink)).filter
      (fun S => S.biUnion localLinkSites = ∅) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨e, he⟩
      have hm : e.1.1 ∈ S.biUnion localLinkSites :=
        Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_self _ _⟩
      rw [h] at hm; exact Finset.notMem_empty _ hm
    · rintro rfl; simp
  rw [hfilt, Finset.sum_singleton, localDelta]
  simp [localCondExp_empty]

lemma sum_localSiteF_eq (β : ℝ) (W : LocalBdryLink → SU2) :
    ∑ A ∈ localBdrySites.powerset, localSiteF β A W = localBoxZtilde β W / Z_bulk β := by
  unfold localSiteF
  rw [← Finset.sum_biUnion]
  · have hunion : localBdrySites.powerset.biUnion
        (fun A => (Finset.univ : Finset (Finset LocalBdryLink)).filter
          (fun S => S.biUnion localLinkSites = A)) = Finset.univ.powerset := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.subset_univ, iff_true]
      refine ⟨S.biUnion localLinkSites, ?_, rfl⟩
      exact Finset.biUnion_subset.mpr fun e _ => Finset.subset_biUnion_of_mem localLinkSites (Finset.mem_univ e)
    rw [hunion, sum_localDelta_powerset, localCondExp_univ]
  · intro A₁ _ A₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

lemma localSiteF_depends (β : ℝ) (A : Finset LocalSite) {W₁ W₂ : LocalBdryLink → SU2}
    (hW : ∀ e ∈ localLinksIn A, W₁ e = W₂ e) :
    localSiteF β A W₁ = localSiteF β A W₂ := by
  unfold localSiteF
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSA : S.biUnion localLinkSites = A := (Finset.mem_filter.mp hS).2
  unfold localDelta
  refine Finset.sum_congr rfl fun T hT => ?_
  congr 1
  refine localCondExp_depends β T fun e he => hW e ?_
  have heS : e ∈ S := (Finset.mem_powerset.mp hT) he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
  rw [← hSA]
  exact Finset.subset_biUnion_of_mem localLinkSites heS

lemma continuous_localSiteF (β : ℝ) (A : Finset LocalSite) :
    Continuous (localSiteF β A) := by
  unfold localSiteF
  refine continuous_finset_sum' _ _ fun S _ => ?_
  unfold localDelta
  exact continuous_finset_sum' _ _ fun T _ => continuous_const.mul (continuous_localCondExp β T)

/-- All partitions of a finite site set `A` into pairwise-disjoint nonempty blocks. -/
def sitePartitions (A : Finset LocalSite) : Finset (Finset (Finset LocalSite)) :=
  (A.powerset.filter Finset.Nonempty).powerset.filter
    (fun P => P.biUnion id = A ∧ (P : Set (Finset LocalSite)).PairwiseDisjoint id)

/-- Nontrivial partitions of `A` (at least `2` blocks, so every block has strictly smaller card). -/
def nonTrivSitePartitions (A : Finset LocalSite) : Finset (Finset (Finset LocalSite)) :=
  (sitePartitions A).filter (fun P => 2 ≤ P.card)

lemma card_lt_of_mem_nonTrivSitePartitions {A : Finset LocalSite} {P : Finset (Finset LocalSite)}
    (hP : P ∈ nonTrivSitePartitions A) {C : Finset LocalSite} (hC : C ∈ P) :
    C.card < A.card := by
  rcases Finset.mem_filter.mp hP with ⟨hPsp, hP2⟩
  rcases Finset.mem_filter.mp hPsp with ⟨hPsub, hPuni, hPdisj⟩
  have hPe : ∃ D ∈ P, D ≠ C := by
    by_contra hno; push Not at hno
    have hle1 : P.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      rw [hno x hx, hno y hy]
    omega
  rcases hPe with ⟨D, hDP, hDC⟩
  have hDne : D.Nonempty := (Finset.mem_filter.mp ((Finset.mem_powerset.mp hPsub) hDP)).2
  have hCD_disj : Disjoint C D := hPdisj hC hDP hDC.symm
  have hsub : C ∪ D ⊆ A := by
    rw [← hPuni]
    exact Finset.union_subset (Finset.subset_biUnion_of_mem id hC) (Finset.subset_biUnion_of_mem id hDP)
  have hcard : (C ∪ D).card ≤ A.card := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hCD_disj] at hcard
  have hDpos : 0 < D.card := Finset.card_pos.mpr hDne
  omega

/-- Exact finite site-cumulant `K_box(A; W)` defined by well-founded recursion on `A.card`. -/
def localCumulant (β : ℝ) (A : Finset LocalSite) (W : LocalBdryLink → SU2) : ℝ :=
  if A = ∅ then 0
  else
    localSiteF β A W -
      ∑ P ∈ (nonTrivSitePartitions A).attach,
        ∏ C ∈ P.1.attach,
          have _ : C.1.card < A.card := card_lt_of_mem_nonTrivSitePartitions P.2 C.2
          localCumulant β C.1 W
termination_by A.card

lemma localCumulant_eq (β : ℝ) {A : Finset LocalSite} (hA : A.Nonempty) (W : LocalBdryLink → SU2) :
    localCumulant β A W =
      localSiteF β A W - ∑ P ∈ nonTrivSitePartitions A, ∏ C ∈ P, localCumulant β C W := by
  rw [localCumulant]; simp only [hA.ne_empty, ↓reduceIte]
  congr 1
  rw [← Finset.sum_attach (nonTrivSitePartitions A)]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.prod_attach P.1]

lemma sum_partitions_localCumulant (β : ℝ) (A : Finset LocalSite) (W : LocalBdryLink → SU2) :
    (∑ P ∈ sitePartitions A, ∏ C ∈ P, localCumulant β C W) = localSiteF β A W := by
  by_cases hA : A = ∅
  · subst hA
    have hsp : sitePartitions ∅ = {∅} := by
      ext P
      simp only [sitePartitions, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, _, _⟩
        ext C
        simp only [Finset.notMem_empty, iff_false]
        intro hC
        have := (Finset.mem_filter.mp (hsub hC))
        rcases this.2 with ⟨x, hx⟩
        exact Finset.notMem_empty x ((Finset.mem_powerset.mp this.1) hx)
      · rintro rfl; simp
    rw [hsp, Finset.sum_singleton, Finset.prod_empty, localSiteF_empty]
  · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA
    have hsing_mem : ({A} : Finset (Finset LocalSite)) ∈ sitePartitions A := by
      simp [sitePartitions, hAne]
    have hsplit : sitePartitions A = insert {A} (nonTrivSitePartitions A) := by
      ext P
      simp only [Finset.mem_insert, nonTrivSitePartitions, Finset.mem_filter]
      constructor
      · intro hP
        by_cases h2 : 2 ≤ P.card
        · exact Or.inr ⟨hP, h2⟩
        · left
          rcases Finset.mem_filter.mp hP with ⟨_, huni, _⟩
          have hneP : P.Nonempty := by
            by_contra he
            rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.biUnion_empty] at huni
            exact hA huni.symm
          have h1 : P.card = 1 := by have := Finset.card_pos.mpr hneP; omega
          rcases Finset.card_eq_one.mp h1 with ⟨C, rfl⟩
          simp only [Finset.singleton_biUnion, id_eq] at huni
          rw [huni]
      · rintro (rfl | ⟨hP, _⟩)
        · exact hsing_mem
        · exact hP
    have hnot : ({A} : Finset (Finset LocalSite)) ∉ nonTrivSitePartitions A := by
      simp [nonTrivSitePartitions]
    rw [hsplit, Finset.sum_insert hnot, Finset.prod_singleton, localCumulant_eq β hAne W]
    ring

lemma localCumulant_depends (β : ℝ) : ∀ (n : ℕ) (A : Finset LocalSite), A.card ≤ n →
    ∀ {W₁ W₂ : LocalBdryLink → SU2}, (∀ e ∈ localLinksIn A, W₁ e = W₂ e) →
      localCumulant β A W₁ = localCumulant β A W₂ := by
  intro n
  induction n with
  | zero =>
    intro A hA W₁ W₂ _
    have h0 : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
    subst h0; simp [localCumulant]
  | succ m ih =>
    intro A hA W₁ W₂ hW
    by_cases h0 : A = ∅
    · subst h0; simp [localCumulant]
    · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp h0
      rw [localCumulant_eq β hAne W₁, localCumulant_eq β hAne W₂, localSiteF_depends β A hW]
      congr 1
      refine Finset.sum_congr rfl fun P hP => Finset.prod_congr rfl fun C hC => ?_
      have hlt : C.card < A.card := card_lt_of_mem_nonTrivSitePartitions hP hC
      have hCA : C ⊆ A := Finset.mem_powerset.mp
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hP).1).1) hC)).1
      exact ih C (by omega) fun e he => hW e (Finset.mem_filter.mpr
        ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2.trans hCA⟩)

lemma continuous_localCumulant (β : ℝ) : ∀ (n : ℕ) (A : Finset LocalSite), A.card ≤ n →
    Continuous (localCumulant β A) := by
  intro n
  induction n with
  | zero =>
    intro A hA
    have h0 : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
    subst h0
    have : localCumulant β ∅ = fun _ => 0 := by funext W; simp [localCumulant]
    rw [this]; exact continuous_const
  | succ m ih =>
    intro A hA
    by_cases h0 : A = ∅
    · subst h0
      have : localCumulant β ∅ = fun _ => 0 := by funext W; simp [localCumulant]
      rw [this]; exact continuous_const
    · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp h0
      have hfun : localCumulant β A = fun W =>
          localSiteF β A W - ∑ P ∈ nonTrivSitePartitions A, ∏ C ∈ P, localCumulant β C W := by
        funext W; exact localCumulant_eq β hAne W
      rw [hfun]
      refine (continuous_localSiteF β A).sub (continuous_finset_sum' _ _ fun P hP =>
        continuous_finset_prod' _ _ fun C hC => ?_)
      have hlt := card_lt_of_mem_nonTrivSitePartitions hP hC
      exact ih C (by omega)

/-- Family of pairwise-disjoint nonempty local boundary-site subsets of `[0, 3]^4`. -/
def localDisjointFamilies : Finset (Finset (Finset LocalSite)) :=
  (localBdrySites.powerset.filter Finset.Nonempty).powerset.filter
    (fun P => (P : Set (Finset LocalSite)).PairwiseDisjoint id)

/-- **Exact Single-Box Site-Disjoint Polymer Expansion (`localBoxZtilde_div_Zbulk_eq_sum_disjoint`)**:
For every `β : ℝ` and every local boundary configuration `W : LocalBdryLink → SU2`,
`localBoxZtilde β W / Z_bulk β = ∑_{P ∈ localDisjointFamilies} ∏_{C ∈ P} localCumulant β C W`. -/
theorem localBoxZtilde_div_Zbulk_eq_sum_disjoint (β : ℝ) (W : LocalBdryLink → SU2) :
    localBoxZtilde β W / Z_bulk β =
      ∑ P ∈ localDisjointFamilies, ∏ C ∈ P, localCumulant β C W := by
  rw [← sum_localSiteF_eq β W]
  simp_rw [← sum_partitions_localCumulant β _ W]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext P
    simp only [Finset.mem_biUnion, Finset.mem_powerset, sitePartitions, localDisjointFamilies,
      Finset.mem_filter]
    constructor
    · rintro ⟨A, hA, hPsub, _, hPdisj⟩
      refine ⟨fun C hC => ?_, hPdisj⟩
      rcases Finset.mem_filter.mp (hPsub hC) with ⟨hCA, hCne⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hCA).trans hA), hCne⟩
    · rintro ⟨hPsub, hPdisj⟩
      refine ⟨P.biUnion id, Finset.biUnion_subset.mpr fun C hC =>
        Finset.mem_powerset.mp (Finset.mem_filter.mp (hPsub hC)).1,
        fun C hC => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hC),
          (Finset.mem_filter.mp (hPsub hC)).2⟩, rfl, hPdisj⟩
  · intro A₁ _ A₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

/-! ### Global Connected Mayer Polymers on `SiteRect (3*a) (3*b) (3*c) (3*t)` -/

/-- A nonempty local boundary-site cluster inside `[0, 3]^4`. -/
@[ext]
structure LocalCluster where
  val : Finset LocalSite
  prop : val ⊆ localBdrySites ∧ val.Nonempty

instance : Finite LocalCluster :=
  Finite.of_injective LocalCluster.val (fun _ _ h => LocalCluster.ext h)

noncomputable instance : Fintype LocalCluster := Fintype.ofFinite LocalCluster

/-- A box-indexed local boundary-site atom `(B, C)` on the stride-3 torus. -/
abbrev BoxAtom (a b c t : ℕ) : Type := BoxIdx a b c t × LocalCluster

/-- Torus site support of a box atom `(B, C)`. -/
def atomSupp {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (p : BoxAtom a b c t) : Finset (SiteRect (3 * a) (3 * b) (3 * c) (3 * t)) :=
  p.2.1.image (embedBoxSite p.1)

lemma atomSupp_nonempty {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (p : BoxAtom a b c t) : (atomSupp p).Nonempty :=
  p.2.2.2.image _

/-- Same-box disjointness predicate for a finite set of box atoms `M`. -/
def atomsSameBoxDisj {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (M : Finset (BoxAtom a b c t)) : Prop :=
  ∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.1 = p₂.1 → p₁ ≠ p₂ → Disjoint p₁.2.1 p₂.2.1

/-- Site-overlap connectivity of a nonempty finite set of box atoms `γ`. -/
def atomsConnected {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (γ : Finset (BoxAtom a b c t)) : Prop :=
  γ.Nonempty ∧
  ∀ γ₁ γ₂ : Finset (BoxAtom a b c t),
    γ = γ₁ ∪ γ₂ → γ₁.Nonempty → γ₂.Nonempty →
      ¬ Disjoint (γ₁.biUnion atomSupp) (γ₂.biUnion atomSupp)

/-- Concrete Mayer polymer type: finite sets of box atoms. -/
abbrev MayerPolymer (a b c t : ℕ) : Type := Finset (BoxAtom a b c t)

/-- Concrete site support of a Mayer polymer `γ`. -/
def mayerSupp {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (γ : MayerPolymer a b c t) : Finset (SiteRect (3 * a) (3 * b) (3 * c) (3 * t)) :=
  γ.biUnion atomSupp

/-- Concrete finite universe of connected, same-box-disjoint Mayer polymers. -/
def mayerUniverse (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] :
    Finset (MayerPolymer a b c t) :=
  Finset.univ.filter fun γ => atomsSameBoxDisj γ ∧ atomsConnected γ

/-- Concrete real Mayer polymer weight `w_β(γ) = ∫ ∏_{(B, C) ∈ γ} K_box(C; Ub|_B) dUb`. -/
def mayerWeight {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (γ : MayerPolymer a b c t) : ℝ :=
  ∫ Ub : BdryLink a b c t → SU2,
    (∏ p ∈ γ, localCumulant β p.2.1 (restrictBdry p.1 Ub)) ∂(piHaar (BdryLink a b c t))

/-- Every concrete Mayer polymer in `mayerUniverse` has nonempty site support (`mayer_hne`). -/
theorem mayer_hne (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] :
    ∀ γ ∈ mayerUniverse a b c t, (mayerSupp γ).Nonempty := by
  intro γ hγ
  rcases (Finset.mem_filter.mp hγ).2.2.1 with ⟨p, hp⟩
  rcases atomSupp_nonempty p with ⟨x, hx⟩
  exact ⟨x, Finset.mem_biUnion.mpr ⟨p, hp, hx⟩⟩

/-- Torus boundary links whose both endpoints lie in a site subset `A`. -/
def bdryLinksIn {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (A : Finset (SiteRect (3 * a) (3 * b) (3 * c) (3 * t))) : Finset (BdryLink a b c t) :=
  Finset.univ.filter fun e => e.1.1 ∈ A ∧ stepSiteRect e.1.1 e.1.2 ∈ A

lemma bdryLinksIn_disjoint {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    {A₁ A₂ : Finset (SiteRect (3 * a) (3 * b) (3 * c) (3 * t))} (hdisj : Disjoint A₁ A₂) :
    Disjoint (bdryLinksIn A₁) (bdryLinksIn A₂) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1

lemma atomCumulant_depends {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (p : BoxAtom a b c t) {Ub₁ Ub₂ : BdryLink a b c t → SU2}
    (hUb : ∀ e ∈ bdryLinksIn (atomSupp p), Ub₁ e = Ub₂ e) :
    localCumulant β p.2.1 (restrictBdry p.1 Ub₁) = localCumulant β p.2.1 (restrictBdry p.1 Ub₂) := by
  refine localCumulant_depends β p.2.1.card p.2.1 le_rfl fun le hle => ?_
  have hsub : localLinkSites le ⊆ p.2.1 := (Finset.mem_filter.mp hle).2
  have he_lt : (localCoord le.1.1 le.1.2).val < 3 := by
    have h := le.2; unfold isLocalBdryLink at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  refine hUb (embedBoxBdryLink p.1 le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
  · exact Finset.mem_image.mpr ⟨le.1.1, hsub (Finset.mem_insert_self _ _), rfl⟩
  · change stepSiteRect (embedBoxSite p.1 le.1.1) le.1.2 ∈ atomSupp p
    rw [stepSiteRect_embedBoxSite p.1 le.1.1 le.1.2 he_lt]
    exact Finset.mem_image.mpr ⟨stepLocal le.1.1 le.1.2,
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), rfl⟩

lemma mayerPolymer_depends {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (γ : MayerPolymer a b c t) {Ub₁ Ub₂ : BdryLink a b c t → SU2}
    (hUb : ∀ e ∈ bdryLinksIn (mayerSupp γ), Ub₁ e = Ub₂ e) :
    (∏ p ∈ γ, localCumulant β p.2.1 (restrictBdry p.1 Ub₁)) =
      (∏ p ∈ γ, localCumulant β p.2.1 (restrictBdry p.1 Ub₂)) := by
  refine Finset.prod_congr rfl fun p hp => atomCumulant_depends β p fun e he => hUb e ?_
  rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,
    Finset.mem_biUnion.mpr ⟨p, hp, h1⟩, Finset.mem_biUnion.mpr ⟨p, hp, h2⟩⟩

lemma continuous_mayerPolymer_integrand {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (γ : MayerPolymer a b c t) :
    Continuous (fun Ub : BdryLink a b c t → SU2 =>
      ∏ p ∈ γ, localCumulant β p.2.1 (restrictBdry p.1 Ub)) :=
  continuous_finset_prod' γ _ fun p _ =>
    (continuous_localCumulant β p.2.1.card p.2.1 le_rfl).comp
      (continuous_pi fun le => continuous_apply (embedBoxBdryLink p.1 le))

/-- Site-overlap adjacency on a finite set of box atoms `M`. -/
private def atomAdj {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (M : Finset (BoxAtom a b c t)) (p q : BoxAtom a b c t) : Prop :=
  p ∈ M ∧ q ∈ M ∧ (atomSupp p ∩ atomSupp q).Nonempty

private lemma atomAdj_symm {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (M : Finset (BoxAtom a b c t)) {p q : BoxAtom a b c t} (h : atomAdj M p q) :
    atomAdj M q p :=
  ⟨h.2.1, h.1, Finset.inter_comm (atomSupp p) (atomSupp q) ▸ h.2.2⟩

/-- Connected component of `p ∈ M` under site-overlap reachability. -/
private def atomComp {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (M : Finset (BoxAtom a b c t)) (p : BoxAtom a b c t) : MayerPolymer a b c t :=
  M.filter fun q => Relation.ReflTransGen (atomAdj M) p q

/-- Set of connected components of a valid atom family `M`. -/
private def atomComps {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (M : Finset (BoxAtom a b c t)) : Finset (MayerPolymer a b c t) :=
  M.image (atomComp M)

private lemma atomComp_eq_of_reach {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (M : Finset (BoxAtom a b c t)) {p q : BoxAtom a b c t}
    (hr : Relation.ReflTransGen (atomAdj M) p q) :
    atomComp M p = atomComp M q := by
  have hsym : Relation.ReflTransGen (atomAdj M) q p := by
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (atomAdj_symm M hab)) ih
  ext r
  simp only [atomComp, Finset.mem_filter]
  exact ⟨fun ⟨hm, hpr⟩ => ⟨hm, hsym.trans hpr⟩, fun ⟨hm, hqr⟩ => ⟨hm, hr.trans hqr⟩⟩

private lemma atomComp_mem_universe {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    {M : Finset (BoxAtom a b c t)} (hM : atomsSameBoxDisj M) {p : BoxAtom a b c t} (hp : p ∈ M) :
    atomComp M p ∈ mayerUniverse a b c t := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ hB hne
    exact hM q₁ (Finset.mem_filter.mp hq₁).1 q₂ (Finset.mem_filter.mp hq₂).1 hB hne
  · exact ⟨p, Finset.mem_filter.mpr ⟨hp, Relation.ReflTransGen.refl⟩⟩
  · intro γ₁ γ₂ hU hne₁ hne₂ hdisj
    -- p belongs to γ₁ or γ₂; WLOG pick a vertex in the other part and trace the ReflTransGen path
    have hp_mem : p ∈ atomComp M p := Finset.mem_filter.mpr ⟨hp, Relation.ReflTransGen.refl⟩
    have hcross : ∀ {u v : BoxAtom a b c t}, u ∈ γ₁ → v ∈ γ₂ →
        Relation.ReflTransGen (atomAdj M) u v → False := by
      intro u v hu hv hpath
      -- Walk along hpath from u ∈ γ₁ to v ∈ γ₂
      have hsub : ∀ w, Relation.ReflTransGen (atomAdj M) u w → w ∈ γ₁ ∨ w ∈ γ₂ := fun w hr => by
        have hpw : Relation.ReflTransGen (atomAdj M) p w := by
          have hpu : u ∈ atomComp M p := hU ▸ Finset.mem_union_left γ₂ hu
          exact (Finset.mem_filter.mp hpu).2.trans hr
        have hwM : w ∈ M := by
          cases hr with
          | refl => exact (Finset.mem_filter.mp (hU ▸ Finset.mem_union_left γ₂ hu)).1
          | tail _ hstep => exact hstep.2.1
        have hw : w ∈ atomComp M p := Finset.mem_filter.mpr ⟨hwM, hpw⟩
        exact Finset.mem_union.mp (hU ▸ hw)
      have hstay : ∀ w, Relation.ReflTransGen (atomAdj M) u w → w ∈ γ₁ := by
        intro w hr
        induction hr with
        | refl => exact hu
        | @tail b c hrb hbc ih =>
          rcases hsub c (hrb.tail hbc) with hc1 | hc2
          · exact hc1
          · exfalso
            rcases hbc.2.2 with ⟨x, hx⟩
            rcases Finset.mem_inter.mp hx with ⟨hxb, hxc⟩
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_biUnion.mpr ⟨b, ih, hxb⟩)
              (Finset.mem_biUnion.mpr ⟨c, hc2, hxc⟩)
      have hv1 : v ∈ γ₁ := hstay v hpath
      rcases atomSupp_nonempty v with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_biUnion.mpr ⟨v, hv1, hx⟩) (Finset.mem_biUnion.mpr ⟨v, hv, hx⟩)
    rcases hne₁ with ⟨u, hu⟩
    rcases hne₂ with ⟨v, hv⟩
    have hpu : Relation.ReflTransGen (atomAdj M) p u :=
      (Finset.mem_filter.mp (hU ▸ Finset.mem_union_left γ₂ hu)).2
    have hpv : Relation.ReflTransGen (atomAdj M) p v :=
      (Finset.mem_filter.mp (hU ▸ Finset.mem_union_right γ₁ hv)).2
    have hsym : ∀ {x y : BoxAtom a b c t},
        Relation.ReflTransGen (atomAdj M) x y → Relation.ReflTransGen (atomAdj M) y x := fun h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih => exact (Relation.ReflTransGen.single (atomAdj_symm M hxy)).trans ih
    exact hcross hu hv ((hsym hpu).trans hpv)

private lemma atomComps_biUnion {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (M : Finset (BoxAtom a b c t)) : (atomComps M).biUnion id = M := by
  ext p
  simp only [atomComps, Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨γ, ⟨q, _, rfl⟩, hpγ⟩
    exact (Finset.mem_filter.mp hpγ).1
  · intro hp
    exact ⟨atomComp M p, ⟨p, hp, rfl⟩, Finset.mem_filter.mpr ⟨hp, Relation.ReflTransGen.refl⟩⟩

private lemma atomComps_compat {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (M : Finset (BoxAtom a b c t)) :
    PolymerCompat (overlap (@mayerSupp a b c t _ _ _ _)) (atomComps M) := by
  intro γ₁ h₁ γ₂ h₂ hne hover
  rcases Finset.mem_image.mp h₁ with ⟨p₁, hp₁, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨p₂, hp₂, rfl⟩
  rcases hover with ⟨x, hx⟩
  rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
  rcases Finset.mem_biUnion.mp hx1 with ⟨q₁, hq₁, hxq1⟩
  rcases Finset.mem_biUnion.mp hx2 with ⟨q₂, hq₂, hxq2⟩
  have h1 := Finset.mem_filter.mp hq₁
  have h2 := Finset.mem_filter.mp hq₂
  have hadj : atomAdj M q₁ q₂ := ⟨h1.1, h2.1, ⟨x, Finset.mem_inter.mpr ⟨hxq1, hxq2⟩⟩⟩
  have heq : atomComp M p₁ = atomComp M p₂ := by
    rw [atomComp_eq_of_reach M h1.2, atomComp_eq_of_reach M (Relation.ReflTransGen.single hadj),
      ← atomComp_eq_of_reach M h2.2]
  exact hne heq

private lemma atomComps_of_compat_biUnion {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (S : Finset (MayerPolymer a b c t))
    (hS : S ∈ (mayerUniverse a b c t).powerset.filter
      (PolymerCompat (overlap (@mayerSupp a b c t _ _ _ _)))) :
    atomComps (S.biUnion id) = S := by
  rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
  have hSsub := Finset.mem_powerset.mp hSp
  set M := S.biUnion id
  have hcomp_eq : ∀ γ ∈ S, ∀ p ∈ γ, atomComp M p = γ := by
    intro γ hγ p hp
    have hγU := Finset.mem_filter.mp (hSsub hγ)
    have hsub : atomComp M p ⊆ γ := by
      intro q hq
      have hreach := (Finset.mem_filter.mp hq).2
      have hstay : ∀ r, Relation.ReflTransGen (atomAdj M) p r → r ∈ γ := by
        intro r hr
        induction hr with
        | refl => exact hp
        | @tail u v _ huv ih =>
          rcases Finset.mem_biUnion.mp huv.2.1 with ⟨γ', hγ', hvγ'⟩
          by_cases hEq : γ = γ'
          · exact hEq ▸ hvγ'
          · exfalso
            rcases huv.2.2 with ⟨x, hx⟩
            rcases Finset.mem_inter.mp hx with ⟨hxu, hxv⟩
            exact hSc γ hγ γ' hγ' hEq ⟨x, Finset.mem_inter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨u, ih, hxu⟩, Finset.mem_biUnion.mpr ⟨v, hvγ', hxv⟩⟩⟩
      exact hstay q hreach
    refine Finset.Subset.antisymm hsub ?_
    -- If γ \ atomComp M p were nonempty, it would split γ into two site-disjoint nonempty parts!
    by_contra hnot
    have hne2 : (γ \ atomComp M p).Nonempty := Finset.sdiff_nonempty.mpr hnot
    have hne1 : (atomComp M p).Nonempty := ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hp⟩, Relation.ReflTransGen.refl⟩⟩
    have hunion : γ = atomComp M p ∪ (γ \ atomComp M p) := (Finset.union_sdiff_of_subset hsub).symm
    refine hγU.2.2.2 (atomComp M p) (γ \ atomComp M p) hunion hne1 hne2 ?_
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_biUnion.mp hx1 with ⟨u, hu, hxu⟩
    rcases Finset.mem_biUnion.mp hx2 with ⟨v, hv, hxv⟩
    rcases Finset.mem_sdiff.mp hv with ⟨hvγ, hvnot⟩
    have huM := Finset.mem_filter.mp hu
    have hvM : v ∈ M := Finset.mem_biUnion.mpr ⟨γ, hγ, hvγ⟩
    have hadj : atomAdj M u v := ⟨huM.1, hvM, ⟨x, Finset.mem_inter.mpr ⟨hxu, hxv⟩⟩⟩
    exact hvnot (Finset.mem_filter.mpr ⟨hvM, huM.2.tail hadj⟩)
  ext γ
  simp only [atomComps, Finset.mem_image]
  constructor
  · rintro ⟨p, hpM, rfl⟩
    rcases Finset.mem_biUnion.mp hpM with ⟨γ', hγ', hpγ'⟩
    rw [hcomp_eq γ' hγ' p hpγ']
    exact hγ'
  · intro hγ
    rcases (Finset.mem_filter.mp (hSsub hγ)).2.2.1 with ⟨p, hp⟩
    exact ⟨p, Finset.mem_biUnion.mpr ⟨γ, hγ, hp⟩, hcomp_eq γ hγ p hp⟩

/-- **Exact Concrete Mayer Polymer Representation of Literal 4D Wilson `SU(2)` (`mayer_hZ`)**:
For EVERY `a, b, c, t ≥ 2` and EVERY coupling `β : ℝ`, the literal 4D Wilson partition function
equals `(Z_bulk β)^(a*b*c*t)` times the concrete Mayer polymer partition function
`polymerZ (overlap mayerSupp) (fun γ => (mayerWeight β γ : ℂ)) (mayerUniverse a b c t)`. -/
theorem mayer_hZ (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (_ha : 2 ≤ a) (_hb : 2 ≤ b) (_hc : 2 ≤ c) (_ht : 2 ≤ t) (β : ℝ) :
    (wilsonPartitionRect (3 * a) (3 * b) (3 * c) (3 * t) β : ℂ) =
      ((Z_bulk β ^ (a * b * c * t) : ℝ) : ℂ) *
        polymerZ (overlap (@mayerSupp a b c t _ _ _ _))
          (fun γ => (mayerWeight β γ : ℂ)) (mayerUniverse a b c t) := by
  -- Prove the real-valued equality first, then cast to ℂ
  have hreal :
      wilsonPartitionRect (3 * a) (3 * b) (3 * c) (3 * t) β / Z_bulk β ^ (a * b * c * t) =
      ∑ S ∈ (mayerUniverse a b c t).powerset.filter
        (PolymerCompat (overlap (@mayerSupp a b c t _ _ _ _))),
        ∏ γ ∈ S, mayerWeight β γ := by
    rw [wilsonPartitionRect_eq_integral_prod_boxZtilde]
    have hcard : Fintype.card (BoxIdx a b c t) = a * b * c * t := by
      simp [BoxIdx, mul_assoc]
    have hZne : Z_bulk β ^ (a * b * c * t) ≠ 0 := (pow_pos (Z_bulk_pos β) _).ne'
    have hdiv_in :
        (∫ Ub : BdryLink a b c t → SU2,
          (∏ B : BoxIdx a b c t, localBoxZtilde β (restrictBdry B Ub)) ∂(piHaar (BdryLink a b c t))) /
        Z_bulk β ^ (a * b * c * t) =
        ∫ Ub : BdryLink a b c t → SU2,
          (∏ B : BoxIdx a b c t, (localBoxZtilde β (restrictBdry B Ub) / Z_bulk β))
          ∂(piHaar (BdryLink a b c t)) := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun Ub => ?_)
      dsimp only
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard]
    rw [hdiv_in]
    -- Expand each box via localBoxZtilde_div_Zbulk_eq_sum_disjoint
    have hexpand : ∀ Ub : BdryLink a b c t → SU2,
        (∏ B : BoxIdx a b c t, (localBoxZtilde β (restrictBdry B Ub) / Z_bulk β)) =
        ∑ M ∈ (Finset.univ : Finset (Finset (BoxAtom a b c t))).filter atomsSameBoxDisj,
          ∏ p ∈ M, localCumulant β p.2.1 (restrictBdry p.1 Ub) := fun Ub => by
      simp_rw [localBoxZtilde_div_Zbulk_eq_sum_disjoint, ← Finset.sum_coe_sort localDisjointFamilies]
      rw [Fintype.prod_sum]
      -- Biject (f : BoxIdx → localDisjointFamilies) with valid atom families M
      let toM : (BoxIdx a b c t → { P // P ∈ localDisjointFamilies }) → Finset (BoxAtom a b c t) :=
        fun f => Finset.univ.biUnion fun B => (f B).1.attach.image fun C =>
          (B, ⟨C.1, by
            have hmem := (Finset.mem_powerset.mp (Finset.mem_filter.mp (f B).2).1) C.2
            exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩⟩)
      refine Finset.sum_nbij toM ?_ ?_ ?_ ?_
      · intro f _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro p₁ hp₁ p₂ hp₂ hB hne
        rcases Finset.mem_biUnion.mp hp₁ with ⟨B₁, _, h1⟩
        rcases Finset.mem_biUnion.mp hp₂ with ⟨B₂, _, h2⟩
        rcases Finset.mem_image.mp h1 with ⟨C₁, _, hC1⟩
        rcases Finset.mem_image.mp h2 with ⟨C₂, _, hC2⟩
        subst hC1; subst hC2
        dsimp only at hB
        subst hB
        have hdisj := (Finset.mem_filter.mp (f B₁).2).2
        have hCne : C₁.1 ≠ C₂.1 := fun h => hne (Prod.ext rfl (LocalCluster.ext h))
        exact hdisj C₁.2 C₂.2 hCne
      · intro f₁ _ f₂ _ heq
        funext B
        apply Subtype.ext
        ext C
        have hiff : (∃ h : C ⊆ localBdrySites ∧ C.Nonempty, (B, ⟨C, h⟩) ∈ toM f₁) ↔
            (∃ h : C ⊆ localBdrySites ∧ C.Nonempty, (B, ⟨C, h⟩) ∈ toM f₂) := by rw [heq]
        have hmem_iff : ∀ f : BoxIdx a b c t → { P // P ∈ localDisjointFamilies },
            (∃ h : C ⊆ localBdrySites ∧ C.Nonempty, (B, ⟨C, h⟩) ∈ toM f) ↔ C ∈ (f B).1 := fun f => by
          constructor
          · rintro ⟨h, hm⟩
            rcases Finset.mem_biUnion.mp hm with ⟨B', _, h'⟩
            rcases Finset.mem_image.mp h' with ⟨C', _, hEq⟩
            have hBB' : B' = B := congrArg Prod.fst hEq
            have hCC' : C'.1 = C := congrArg (fun x => x.2.1) hEq
            subst hBB'; subst hCC'; exact C'.2
          · intro hC
            have hmem := (Finset.mem_powerset.mp (Finset.mem_filter.mp (f B).2).1) hC
            refine ⟨⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1,
              (Finset.mem_filter.mp hmem).2⟩, ?_⟩
            exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ B,
              Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩⟩
        rwa [← hmem_iff f₁, ← hmem_iff f₂]
      · intro M hM
        have hdisjM := (Finset.mem_filter.mp hM).2
        let f : BoxIdx a b c t → { P // P ∈ localDisjointFamilies } := fun B =>
          ⟨(M.filter (fun p => p.1 = B)).image (fun p => p.2.1), by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
            · intro C hC
              rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr p.2.2.1, p.2.2.2⟩
            · intro C₁ hC₁ C₂ hC₂ hCne
              rcases Finset.mem_image.mp hC₁ with ⟨p₁, hp₁, rfl⟩
              rcases Finset.mem_image.mp hC₂ with ⟨p₂, hp₂, rfl⟩
              rcases Finset.mem_filter.mp hp₁ with ⟨hp1M, hp1B⟩
              rcases Finset.mem_filter.mp hp₂ with ⟨hp2M, hp2B⟩
              exact hdisjM p₁ hp1M p₂ hp2M (hp1B.trans hp2B.symm)
                (fun h => hCne (congrArg (fun x => x.2.1) h))⟩
        refine ⟨f, Finset.mem_univ _, ?_⟩
        ext ⟨B, C⟩
        simp only [toM, f, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Prod.mk.injEq]
        constructor
        · rintro ⟨B', ⟨C', hC'⟩, rfl, hEq⟩
          rcases Finset.mem_image.mp hC' with ⟨p, hp, hpC⟩
          rcases Finset.mem_filter.mp hp with ⟨hpM, hpB⟩
          have hp_eq : p = (B', C) := Prod.ext hpB (LocalCluster.ext (hpC.trans (congrArg LocalCluster.val hEq)))
          rwa [← hp_eq]
        · intro hMmem
          have hCimg : C.1 ∈ (M.filter (fun p => p.1 = B)).image (fun p => p.2.1) :=
            Finset.mem_image.mpr ⟨(B, C), Finset.mem_filter.mpr ⟨hMmem, rfl⟩, rfl⟩
          exact ⟨B, ⟨C.1, hCimg⟩, rfl, rfl⟩
      · intro f _
        dsimp only [toM]
        rw [Finset.prod_biUnion]
        · refine Finset.prod_congr rfl fun B _ => ?_
          rw [Finset.prod_image]
          · exact (Finset.prod_attach (f B).1 (fun C => localCumulant β C (restrictBdry B Ub))).symm
          · intro C₁ _ C₂ _ heq
            exact Subtype.ext (congrArg (fun x => x.2.1) heq)
        · intro B₁ _ B₂ _ hBne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
          exact hBne (congrArg Prod.fst hEq).symm
    simp_rw [hexpand]
    rw [integral_finset_sum_pi]
    · -- Biject valid atom families M with compatible connected polymer sets S
      refine (Finset.sum_nbij (fun S => S.biUnion id) ?_ ?_ ?_ ?_).symm
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
        have hSsub := Finset.mem_powerset.mp hSp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro p₁ hp₁ p₂ hp₂ hB hne
        rcases Finset.mem_biUnion.mp hp₁ with ⟨γ₁, hγ₁, hp1γ⟩
        rcases Finset.mem_biUnion.mp hp₂ with ⟨γ₂, hγ₂, hp2γ⟩
        by_cases hEq : γ₁ = γ₂
        · subst hEq
          exact (Finset.mem_filter.mp (hSsub hγ₁)).2.1 p₁ hp1γ p₂ hp2γ hB hne
        · have hdisj_supp : Disjoint (mayerSupp γ₁) (mayerSupp γ₂) := by
            rw [Finset.disjoint_iff_inter_eq_empty]
            exact Finset.not_nonempty_iff_eq_empty.mp (hSc γ₁ hγ₁ γ₂ hγ₂ hEq)
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          have hx1 : embedBoxSite p₁.1 r ∈ mayerSupp γ₁ :=
            Finset.mem_biUnion.mpr ⟨p₁, hp1γ, Finset.mem_image.mpr ⟨r, hr1, rfl⟩⟩
          have hx2 : embedBoxSite p₁.1 r ∈ mayerSupp γ₂ :=
            Finset.mem_biUnion.mpr ⟨p₂, hp2γ, Finset.mem_image.mpr ⟨r, hr2, hB.symm ▸ rfl⟩⟩
          exact Finset.disjoint_left.mp hdisj_supp hx1 hx2
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := atomComps_of_compat_biUnion S₁ hS₁
        have h2 := atomComps_of_compat_biUnion S₂ hS₂
        dsimp only at heq
        rw [← h1, ← h2, heq]
      · intro M hM
        have hdisjM := (Finset.mem_filter.mp hM).2
        refine ⟨atomComps M, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, atomComps_compat M⟩,
          atomComps_biUnion M⟩
        intro γ hγ
        unfold atomComps at hγ
        rcases Finset.mem_image.mp hγ with ⟨p, hp, rfl⟩
        exact atomComp_mem_universe hdisjM hp
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
        have hSsub := Finset.mem_powerset.mp hSp
        have hSdisj : (S : Set (MayerPolymer a b c t)).PairwiseDisjoint mayerSupp := by
          intro γ₁ hγ₁ γ₂ hγ₂ hne
          change Disjoint (mayerSupp γ₁) (mayerSupp γ₂)
          rw [Finset.disjoint_iff_inter_eq_empty]
          exact Finset.not_nonempty_iff_eq_empty.mp (hSc γ₁ hγ₁ γ₂ hγ₂ hne)
        have hSdisj_atom : (S : Set (MayerPolymer a b c t)).PairwiseDisjoint id := by
          intro γ₁ hγ₁ γ₂ hγ₂ hne
          change Disjoint γ₁ γ₂
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases atomSupp_nonempty p with ⟨x, hx⟩
          exact Finset.disjoint_left.mp (hSdisj hγ₁ hγ₂ hne)
            (Finset.mem_biUnion.mpr ⟨p, hp1, hx⟩) (Finset.mem_biUnion.mpr ⟨p, hp2, hx⟩)
        have hprod_eq : ∀ Ub : BdryLink a b c t → SU2,
            (∏ p ∈ S.biUnion id, localCumulant β p.2.1 (restrictBdry p.1 Ub)) =
            ∏ γ ∈ S, ∏ p ∈ γ, localCumulant β p.2.1 (restrictBdry p.1 Ub) := fun Ub =>
          Finset.prod_biUnion hSdisj_atom
        simp_rw [hprod_eq]
        exact (integral_piHaar_finset_prod_of_disjoint S (fun γ => bdryLinksIn (mayerSupp γ))
          (fun γ₁ h1 γ₂ h2 hne => bdryLinksIn_disjoint (hSdisj h1 h2 hne))
          (fun γ Ub => ∏ p ∈ γ, localCumulant β p.2.1 (restrictBdry p.1 Ub))
          (fun γ _ => continuous_mayerPolymer_integrand β γ)
          (fun γ _ Ub₁ Ub₂ h => mayerPolymer_depends β γ h)).symm
    · intro M _
      exact integrable_continuous_pi (continuous_mayerPolymer_integrand β M)
  have hreal_mul : wilsonPartitionRect (3 * a) (3 * b) (3 * c) (3 * t) β =
      Z_bulk β ^ (a * b * c * t) *
        ∑ S ∈ (mayerUniverse a b c t).powerset.filter
          (PolymerCompat (overlap (@mayerSupp a b c t _ _ _ _))),
          ∏ γ ∈ S, mayerWeight β γ := by
    have hZne : Z_bulk β ^ (a * b * c * t) ≠ 0 := (pow_pos (Z_bulk_pos β) _).ne'
    rw [← hreal, mul_div_cancel₀ _ hZne]
  rw [hreal_mul, Complex.ofReal_mul]
  congr 1
  unfold polymerZ
  push_cast
  rfl

end ExactSiteCumulantMayer

/-! ## 4. Exact 2-to-1 Sub-Wrapping Möbius Cluster Matching (`mayer_hmatch`) -/

section SubWrappingMobiusMatch

/-- Trivial small-`ζ` Kotecký–Preiss bound for any finite polymer system with nonempty supports. -/
private lemma exists_small_kp_and_path {V Γ : Type*} [Fintype V] [DecidableEq V] [DecidableEq Γ]
    (supp : Γ → Finset V) (U : Finset Γ) (w : Γ → ℂ) (hne : ∀ γ ∈ U, (supp γ).Nonempty) :
    ∃ δ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ →
      KPCond supp U (scaleW supp w ζ) (fun _ => 1) ∧
      ∀ (B : Finset V) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        ‖polymerZ (overlap supp) (fun γ => (t : ℂ) * scaleW supp w ζ γ) (inside supp U B) - 1‖ < 1 := by
  let M_kp : ℝ := ∑ γ ∈ U, ‖w γ‖ * Real.exp ((supp γ).card : ℝ)
  let M_z : ℝ := ∑ S ∈ U.powerset, ∏ γ ∈ S, ‖w γ‖
  have hM_kp_nn : 0 ≤ M_kp := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hM_z_ge1 : 1 ≤ M_z := by
    have hmem : (∅ : Finset Γ) ∈ U.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    simpa using Finset.single_le_sum (f := fun S => ∏ γ ∈ S, ‖w γ‖)
      (fun S _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) hmem
  let δ : ℝ := min (1 / (2 * M_z)) (min 1 (1 / (M_kp + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  refine ⟨δ, hδ_pos, fun ζ hζ => ?_⟩
  have hζ1 : ‖ζ‖ ≤ 1 := hζ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hζ_kp : ‖ζ‖ < 1 / (M_kp + 1) := lt_of_lt_of_le hζ ((min_le_right _ _).trans (min_le_right _ _))
  have hζ_z : ‖ζ‖ < 1 / (2 * M_z) := lt_of_lt_of_le hζ (min_le_left _ _)
  refine ⟨⟨hne, fun _ => zero_le_one, fun x => ?_⟩, fun B t ht => ?_⟩
  · calc ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
            ‖scaleW supp w ζ γ‖ * Real.exp (∑ _y ∈ supp γ, (1 : ℝ))
        ≤ ∑ γ ∈ U, ‖ζ‖ * (‖w γ‖ * Real.exp ((supp γ).card : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity) |> le_trans (Finset.sum_le_sum fun γ hγ => ?_)
          have hγU : γ ∈ U := (Finset.mem_filter.mp hγ).1
          have hcard1 : 1 ≤ (supp γ).card := Finset.card_pos.mpr (hne γ hγU)
          simp only [scaleW, norm_mul, norm_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hpow : ‖ζ‖ ^ (supp γ).card ≤ ‖ζ‖ := by
            simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg _) hζ1 hcard1
          have hnn : 0 ≤ ‖w γ‖ * Real.exp ((supp γ).card : ℝ) := by positivity
          calc ‖ζ‖ ^ (supp γ).card * ‖w γ‖ * Real.exp ((supp γ).card : ℝ)
              = ‖ζ‖ ^ (supp γ).card * (‖w γ‖ * Real.exp ((supp γ).card : ℝ)) := by ring
            _ ≤ ‖ζ‖ * (‖w γ‖ * Real.exp ((supp γ).card : ℝ)) := mul_le_mul_of_nonneg_right hpow hnn
      _ = ‖ζ‖ * M_kp := by rw [← Finset.mul_sum]
      _ ≤ (1 / (M_kp + 1)) * M_kp := mul_le_mul_of_nonneg_right hζ_kp.le hM_kp_nn
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
      _ ≤ Real.exp 1 - 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
  · have hsplit_empty :
        polymerZ (overlap supp) (fun γ => (t : ℂ) * scaleW supp w ζ γ) (inside supp U B) - 1 =
        ∑ S ∈ ((inside supp U B).powerset.filter (PolymerCompat (overlap supp))).erase ∅,
          ∏ γ ∈ S, ((t : ℂ) * scaleW supp w ζ γ) := by
      unfold polymerZ
      have hmem : (∅ : Finset Γ) ∈ (inside supp U B).powerset.filter (PolymerCompat (overlap supp)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
          fun _ h1 => False.elim (Finset.notMem_empty _ h1)⟩
      rw [← Finset.add_sum_erase _ _ hmem, Finset.prod_empty, add_sub_cancel_left]
    rw [hsplit_empty]
    have hlt1 : M_z * ‖ζ‖ < 1 := by
      have h2 := mul_lt_mul_of_pos_left hζ_z (by linarith : (0 : ℝ) < M_z)
      have hcalc : M_z * (1 / (2 * M_z)) = 1 / 2 := by field_simp [(by linarith : M_z ≠ 0)]
      linarith
    calc ‖∑ S ∈ ((inside supp U B).powerset.filter (PolymerCompat (overlap supp))).erase ∅,
            ∏ γ ∈ S, ((t : ℂ) * scaleW supp w ζ γ)‖
        ≤ ∑ S ∈ ((inside supp U B).powerset.filter (PolymerCompat (overlap supp))).erase ∅,
            ‖∏ γ ∈ S, ((t : ℂ) * scaleW supp w ζ γ)‖ := norm_sum_le _ _
      _ ≤ ∑ S ∈ ((inside supp U B).powerset.filter (PolymerCompat (overlap supp))).erase ∅,
            (∏ γ ∈ S, ‖w γ‖) * ‖ζ‖ := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hS)
          have hSsub : S ⊆ U := (Finset.mem_powerset.mp (Finset.mem_filter.mp
            (Finset.mem_of_mem_erase hS)).1).trans (inside_subset _ _ _)
          rw [norm_prod]
          calc ∏ γ ∈ S, ‖(t : ℂ) * scaleW supp w ζ γ‖
              ≤ ∏ γ ∈ S, (‖ζ‖ ^ (supp γ).card * ‖w γ‖) := by
                gcongr with γ _
                rw [norm_mul, scaleW, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
                exact mul_le_of_le_one_left (by positivity) ht.2
            _ = ‖ζ‖ ^ (∑ γ ∈ S, (supp γ).card) * (∏ γ ∈ S, ‖w γ‖) := by
                rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            _ ≤ ‖ζ‖ * (∏ γ ∈ S, ‖w γ‖) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                rcases hSne with ⟨γ₀, hγ₀⟩
                have h1le : 1 ≤ ∑ γ ∈ S, (supp γ).card :=
                  (Nat.succ_le_of_lt (Finset.card_pos.mpr (hne γ₀ (hSsub hγ₀)))).trans
                    (Finset.single_le_sum (f := fun γ => (supp γ).card) (fun _ _ => Nat.zero_le _) hγ₀)
                simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg _) hζ1 h1le
            _ = (∏ γ ∈ S, ‖w γ‖) * ‖ζ‖ := mul_comm _ _
      _ ≤ M_z * ‖ζ‖ := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp (Finset.mem_filter.mp
              (Finset.mem_of_mem_erase hS)).1).trans (inside_subset _ _ _)))
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ < 1 := hlt1

/-- **Local Isomorphism Invariance of `kpCluster`**:
If an injection `φ : V₁ → V₂` and a bijection `ψ` between `inside U₁ A₁` and `inside U₂ A₂`
preserve polymer supports (`supp₂ (ψ γ) = (supp₁ γ).image φ`) and weights (`w₂ (ψ γ) = w₁ γ`),
then `kpCluster` agrees identically for small `ζ`. -/
private lemma kpCluster_eq_of_local_iso
    {V₁ Γ₁ V₂ Γ₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq Γ₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq Γ₂]
    {supp₁ : Γ₁ → Finset V₁} {U₁ : Finset Γ₁} {w₁ : Γ₁ → ℂ}
    {supp₂ : Γ₂ → Finset V₂} {U₂ : Finset Γ₂} {w₂ : Γ₂ → ℂ}
    {A₁ : Finset V₁} {A₂ : Finset V₂}
    (φ : V₁ → V₂) (hφ_inj : ∀ x ∈ A₁, ∀ y ∈ A₁, φ x = φ y → x = y) (hφ_img : A₁.image φ = A₂)
    (ψ : Γ₁ → Γ₂)
    (hψ_mem : ∀ γ ∈ inside supp₁ U₁ A₁, ψ γ ∈ inside supp₂ U₂ A₂)
    (hψ_inj : ∀ γ₁ ∈ inside supp₁ U₁ A₁, ∀ γ₂ ∈ inside supp₁ U₁ A₁, ψ γ₁ = ψ γ₂ → γ₁ = γ₂)
    (hψ_surj : ∀ γ₂ ∈ inside supp₂ U₂ A₂, ∃ γ₁ ∈ inside supp₁ U₁ A₁, ψ γ₁ = γ₂)
    (hψ_supp : ∀ γ ∈ inside supp₁ U₁ A₁, supp₂ (ψ γ) = (supp₁ γ).image φ)
    (hψ_w : ∀ γ ∈ inside supp₁ U₁ A₁, w₂ (ψ γ) = w₁ γ)
    {ζ : ℂ}
    (hKP₁ : KPCond supp₁ U₁ (scaleW supp₁ w₁ ζ) (fun _ => 1))
    (hKP₂ : KPCond supp₂ U₂ (scaleW supp₂ w₂ ζ) (fun _ => 1))
    (hpath₁ : ∀ B ∈ A₁.powerset, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖polymerZ (overlap supp₁) (fun γ => (t : ℂ) * scaleW supp₁ w₁ ζ γ) (inside supp₁ U₁ B) - 1‖ < 1)
    (hpath₂ : ∀ B ∈ A₂.powerset, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖polymerZ (overlap supp₂) (fun γ => (t : ℂ) * scaleW supp₂ w₂ ζ γ) (inside supp₂ U₂ B) - 1‖ < 1) :
    kpCluster supp₁ (scaleW supp₁ w₁ ζ) U₁ A₁ = kpCluster supp₂ (scaleW supp₂ w₂ ζ) U₂ A₂ := by
  unfold kpCluster
  refine Finset.sum_nbij (fun B => B.image φ) ?_ ?_ ?_ ?_
  · intro B hB
    rw [← hφ_img]
    exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hB))
  · intro B₁ hB₁ B₂ hB₂ heq
    have h1 := Finset.mem_powerset.mp hB₁; have h2 := Finset.mem_powerset.mp hB₂
    dsimp only at heq
    ext x
    constructor
    · intro hx
      have hm : φ x ∈ B₂.image φ := heq ▸ Finset.mem_image_of_mem φ hx
      rcases Finset.mem_image.mp hm with ⟨y, hy, hyx⟩
      rwa [hφ_inj y (h2 hy) x (h1 hx) hyx] at hy
    · intro hx
      have hm : φ x ∈ B₁.image φ := heq.symm ▸ Finset.mem_image_of_mem φ hx
      rcases Finset.mem_image.mp hm with ⟨y, hy, hyx⟩
      rwa [hφ_inj y (h1 hy) x (h2 hx) hyx] at hy
  · intro B₂ hB₂
    have hsub := Finset.mem_powerset.mp hB₂
    let B₁ := A₁.filter (fun x => φ x ∈ B₂)
    refine ⟨B₁, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext y
    simp only [B₁, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
    · intro hy
      have hyA : y ∈ A₁.image φ := hφ_img.symm ▸ hsub hy
      rcases Finset.mem_image.mp hyA with ⟨x, hxA, rfl⟩
      exact ⟨x, ⟨hxA, hy⟩, rfl⟩
  · intro B hB
    have hBA : B ⊆ A₁ := Finset.mem_powerset.mp hB
    have hcardA : A₂.card = A₁.card := by
      rw [← hφ_img]; exact Finset.card_image_of_injOn hφ_inj
    have hcardB : (B.image φ).card = B.card :=
      Finset.card_image_of_injOn (fun x hx y hy h => hφ_inj x (hBA hx) y (hBA hy) h)
    rw [hcardA, hcardB]
    congr 1
    rw [kpLog_eq_clog_of_path hKP₁ (inside_subset _ _ _) (hpath₁ B hB),
        kpLog_eq_clog_of_path hKP₂ (inside_subset _ _ _)
          (hpath₂ (B.image φ) (Finset.mem_powerset.mpr (hφ_img ▸ Finset.image_subset_image hBA)))]
    congr 1
    -- Show polymerZ (inside U₁ B) = polymerZ (inside U₂ (B.image φ))
    unfold polymerZ
    have hψB : ∀ γ ∈ inside supp₁ U₁ B, ψ γ ∈ inside supp₂ U₂ (B.image φ) := fun γ hγ => by
      have hγA : γ ∈ inside supp₁ U₁ A₁ :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2.trans hBA⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hψ_mem γ hγA)).1, ?_⟩
      rw [hψ_supp γ hγA]
      exact Finset.image_subset_image (Finset.mem_filter.mp hγ).2
    refine Finset.sum_nbij (fun S => S.image ψ) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
      have hSsub := Finset.mem_powerset.mp hSp
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro γ' hγ'
        rcases Finset.mem_image.mp hγ' with ⟨γ, hγS, rfl⟩
        exact hψB γ (hSsub hγS)
      · intro g₁ hg₁ g₂ hg₂ hne hover
        rcases Finset.mem_image.mp hg₁ with ⟨γ₁, hγ₁, rfl⟩
        rcases Finset.mem_image.mp hg₂ with ⟨γ₂, hγ₂, rfl⟩
        have h1A : γ₁ ∈ inside supp₁ U₁ A₁ :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hSsub hγ₁)).1,
            (Finset.mem_filter.mp (hSsub hγ₁)).2.trans hBA⟩
        have h2A : γ₂ ∈ inside supp₁ U₁ A₁ :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hSsub hγ₂)).1,
            (Finset.mem_filter.mp (hSsub hγ₂)).2.trans hBA⟩
        rw [overlap, hψ_supp γ₁ h1A, hψ_supp γ₂ h2A] at hover
        rcases hover with ⟨y, hy⟩
        rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
        rcases Finset.mem_image.mp hy1 with ⟨x₁, hx1, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨x₂, hx2, hx21⟩
        have hx12 : x₂ = x₁ :=
          hφ_inj x₂ ((Finset.mem_filter.mp h2A).2 hx2) x₁ ((Finset.mem_filter.mp h1A).2 hx1) hx21
        exact hSc γ₁ hγ₁ γ₂ hγ₂ (fun h => hne (h ▸ rfl))
          ⟨x₁, Finset.mem_inter.mpr ⟨hx1, hx12 ▸ hx2⟩⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      dsimp only at heq
      ext γ
      constructor
      · intro hγ
        have hγA : γ ∈ inside supp₁ U₁ A₁ :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (h1 hγ)).1, (Finset.mem_filter.mp (h1 hγ)).2.trans hBA⟩
        have hm : ψ γ ∈ S₂.image ψ := heq ▸ Finset.mem_image_of_mem ψ hγ
        rcases Finset.mem_image.mp hm with ⟨γ', hγ', hEq⟩
        have hγ'A : γ' ∈ inside supp₁ U₁ A₁ :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (h2 hγ')).1, (Finset.mem_filter.mp (h2 hγ')).2.trans hBA⟩
        rwa [hψ_inj γ' hγ'A γ hγA hEq] at hγ'
      · intro hγ
        have hγA : γ ∈ inside supp₁ U₁ A₁ :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (h2 hγ)).1, (Finset.mem_filter.mp (h2 hγ)).2.trans hBA⟩
        have hm : ψ γ ∈ S₁.image ψ := heq.symm ▸ Finset.mem_image_of_mem ψ hγ
        rcases Finset.mem_image.mp hm with ⟨γ', hγ', hEq⟩
        have hγ'A : γ' ∈ inside supp₁ U₁ A₁ :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (h1 hγ')).1, (Finset.mem_filter.mp (h1 hγ')).2.trans hBA⟩
        rwa [hψ_inj γ' hγ'A γ hγA hEq] at hγ'
    · intro S₂ hS₂
      rcases Finset.mem_filter.mp hS₂ with ⟨hS2p, hS2c⟩
      have hS2sub := Finset.mem_powerset.mp hS2p
      let S₁ := (inside supp₁ U₁ B).filter (fun γ => ψ γ ∈ S₂)
      have hS1_img : S₁.image ψ = S₂ := by
        ext g
        simp only [S₁, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨γ, ⟨_, hg⟩, rfl⟩; exact hg
        · intro hg
          have hgA : g ∈ inside supp₂ U₂ A₂ :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hS2sub hg)).1,
              (Finset.mem_filter.mp (hS2sub hg)).2.trans (hφ_img ▸ Finset.image_subset_image hBA)⟩
          rcases hψ_surj g hgA with ⟨γ, hγA, rfl⟩
          have hγB : γ ∈ inside supp₁ U₁ B := by
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγA).1, fun x hx => ?_⟩
            have hfx : φ x ∈ B.image φ :=
              (Finset.mem_filter.mp (hS2sub hg)).2 (hψ_supp γ hγA ▸ Finset.mem_image_of_mem φ hx)
            rcases Finset.mem_image.mp hfx with ⟨y, hyB, hyx⟩
            rwa [hφ_inj y (hBA hyB) x ((Finset.mem_filter.mp hγA).2 hx) hyx] at hyB
          exact ⟨γ, ⟨hγB, hg⟩, rfl⟩
      refine ⟨S₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩, hS1_img⟩
      intro γ₁ h1 γ₂ h2 hne hover
      have h1A : γ₁ ∈ inside supp₁ U₁ A₁ :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.trans hBA⟩
      have h2A : γ₂ ∈ inside supp₁ U₁ A₁ :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.trans hBA⟩
      have hψne : ψ γ₁ ≠ ψ γ₂ := fun h => hne (hψ_inj γ₁ h1A γ₂ h2A h)
      rcases hover with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
      exact hS2c (ψ γ₁) (Finset.mem_filter.mp h1).2 (ψ γ₂) (Finset.mem_filter.mp h2).2 hψne
        ⟨φ x, Finset.mem_inter.mpr ⟨hψ_supp γ₁ h1A ▸ Finset.mem_image_of_mem φ hx1,
          hψ_supp γ₂ h2A ▸ Finset.mem_image_of_mem φ hx2⟩⟩
    · intro S hS
      have hSsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun γ hγ => ?_
        have hγA : γ ∈ inside supp₁ U₁ A₁ :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hSsub hγ)).1,
            (Finset.mem_filter.mp (hSsub hγ)).2.trans hBA⟩
        unfold scaleW
        rw [hψ_supp γ hγA, hψ_w γ hγA]
        congr 2
        exact (Finset.card_image_of_injOn (fun x hx y hy h =>
          hφ_inj x ((Finset.mem_filter.mp hγA).2 hx) y ((Finset.mem_filter.mp hγA).2 hy) h)).symm
      · intro γ₁ h1 γ₂ h2 heq
        have h1A : γ₁ ∈ inside supp₁ U₁ A₁ :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hSsub h1)).1,
            (Finset.mem_filter.mp (hSsub h1)).2.trans hBA⟩
        have h2A : γ₂ ∈ inside supp₁ U₁ A₁ :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hSsub h2)).1,
            (Finset.mem_filter.mp (hSsub h2)).2.trans hBA⟩
        exact hψ_inj γ₁ h1A γ₂ h2A heq

/-- Temporal box shift by `s : Fin T` on `Fin T`, `Fin (3 * T)`, `SiteRect`, `BoxIdx`, and `MayerPolymer`. -/
def shiftBoxT {T : ℕ} [NeZero T] (s : Fin T) : Fin T ≃ Fin T where
  toFun b := ⟨(b.val + s.val) % T, Nat.mod_lt _ (NeZero.pos T)⟩
  invFun b := ⟨(b.val + (T - s.val)) % T, Nat.mod_lt _ (NeZero.pos T)⟩
  left_inv b := by
    apply Fin.ext; dsimp only
    have hT := NeZero.pos T; have hb := b.isLt; have hs := s.isLt
    rw [Nat.mod_add_mod, show b.val + s.val + (T - s.val) = b.val + T by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  right_inv b := by
    apply Fin.ext; dsimp only
    have hT := NeZero.pos T; have hb := b.isLt; have hs := s.isLt
    rw [Nat.mod_add_mod, show b.val + (T - s.val) + s.val = b.val + T by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]

def shiftSiteCoordT {T : ℕ} [NeZero T] (s : Fin T) : Fin (3 * T) ≃ Fin (3 * T) where
  toFun x := ⟨(x.val + 3 * s.val) % (3 * T), Nat.mod_lt _ (by have := NeZero.pos T; omega)⟩
  invFun x := ⟨(x.val + 3 * (T - s.val)) % (3 * T), Nat.mod_lt _ (by have := NeZero.pos T; omega)⟩
  left_inv x := by
    apply Fin.ext; dsimp only
    have hT := NeZero.pos T; have hx := x.isLt; have hs := s.isLt
    rw [Nat.mod_add_mod, show x.val + 3 * s.val + 3 * (T - s.val) = x.val + 3 * T by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  right_inv x := by
    apply Fin.ext; dsimp only
    have hT := NeZero.pos T; have hx := x.isLt; have hs := s.isLt
    rw [Nat.mod_add_mod, show x.val + 3 * (T - s.val) + 3 * s.val = x.val + 3 * T by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx]

def shiftSiteT {a b c T : ℕ} [NeZero T] (s : Fin T) :
    SiteRect (3 * a) (3 * b) (3 * c) (3 * T) ≃ SiteRect (3 * a) (3 * b) (3 * c) (3 * T) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (shiftSiteCoordT s)))

def shiftBoxIdxT {a b c T : ℕ} [NeZero T] (s : Fin T) :
    BoxIdx a b c T ≃ BoxIdx a b c T :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (shiftBoxT s)))

lemma shiftSiteCoordT_embed {T : ℕ} [NeZero T] (s : Fin T) (bi : Fin T) (r : Fin 4) :
    shiftSiteCoordT s (embedBoxCoord bi r) = embedBoxCoord (shiftBoxT s bi) r := by
  apply Fin.ext
  have hT := NeZero.pos T; have hb := bi.isLt; have hs := s.isLt
  simp only [shiftSiteCoordT, shiftBoxT, embedBoxCoord, Equiv.coe_fn_mk]
  rw [Nat.mod_add_mod]
  have hmul : 3 * ((bi.val + s.val) % T) % (3 * T) = (3 * (bi.val + s.val)) % (3 * T) := by
    rw [← Nat.mul_mod_mul_left, Nat.mod_mod]
  rw [Nat.add_mod (3 * ((bi.val + s.val) % T)), hmul, ← Nat.add_mod]
  congr 1; ring

lemma shiftSiteT_embedBoxSite {a b c T : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero T]
    (s : Fin T) (B : BoxIdx a b c T) (r : LocalSite) :
    shiftSiteT s (embedBoxSite B r) = embedBoxSite (shiftBoxIdxT s B) r := by
  simp [shiftSiteT, shiftBoxIdxT, embedBoxSite, shiftSiteCoordT_embed]

lemma shiftSiteCoordT_mod3 {T : ℕ} [NeZero T] (s : Fin T) (x : Fin (3 * T)) :
    (shiftSiteCoordT s x).val % 3 = x.val % 3 := by
  change (x.val + 3 * s.val) % (3 * T) % 3 = x.val % 3
  have hT := NeZero.pos T; have hx := x.isLt; have hs := s.isLt
  by_cases hlt : x.val + 3 * s.val < 3 * T
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hsub : x.val + 3 * s.val = (x.val + 3 * s.val - 3 * T) + 3 * T := by omega
    have hlt2 : x.val + 3 * s.val - 3 * T < 3 * T := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]; omega

def shiftBdryLinkT {a b c T : ℕ} [NeZero T] (s : Fin T) :
    BdryLink a b c T ≃ BdryLink a b c T where
  toFun e := ⟨(shiftSiteT s e.1.1, e.1.2), by
    have he := e.2
    rw [← Bool.not_eq_true] at he ⊢
    intro ht; apply he
    rw [isIntLink_iff] at ht ⊢
    intro α hα
    have h := ht α hα
    fin_cases α
    · simpa [siteCoordVal, shiftSiteT] using h
    · simpa [siteCoordVal, shiftSiteT] using h
    · simpa [siteCoordVal, shiftSiteT] using h
    · simpa [siteCoordVal, shiftSiteT, shiftSiteCoordT_mod3] using h⟩
  invFun e := ⟨((shiftSiteT s).symm e.1.1, e.1.2), by
    have he := e.2
    rw [← Bool.not_eq_true] at he ⊢
    intro ht; apply he
    rw [isIntLink_iff] at ht ⊢
    intro α hα
    have h := ht α hα
    have hmod_inv : ∀ x : Fin (3 * T), ((shiftSiteCoordT s).symm x).val % 3 = x.val % 3 := fun x => by
      have := shiftSiteCoordT_mod3 s ((shiftSiteCoordT s).symm x)
      rw [(shiftSiteCoordT s).apply_symm_apply] at this
      exact this.symm
    fin_cases α
    · simpa [siteCoordVal, shiftSiteT] using h
    · simpa [siteCoordVal, shiftSiteT] using h
    · simpa [siteCoordVal, shiftSiteT] using h
    · simpa [siteCoordVal, shiftSiteT, hmod_inv] using h⟩
  left_inv e := Subtype.ext (Prod.ext ((shiftSiteT s).symm_apply_apply _) rfl)
  right_inv e := Subtype.ext (Prod.ext ((shiftSiteT s).apply_symm_apply _) rfl)

def shiftAtomT {a b c T : ℕ} [NeZero T] (s : Fin T) :
    BoxAtom a b c T ≃ BoxAtom a b c T :=
  Equiv.prodCongr (shiftBoxIdxT s) (Equiv.refl _)

def shiftPolymerT {a b c T : ℕ} [NeZero T] (s : Fin T) (γ : MayerPolymer a b c T) :
    MayerPolymer a b c T :=
  γ.image (shiftAtomT s)

lemma shiftPolymerT_supp {a b c T : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero T]
    (s : Fin T) (γ : MayerPolymer a b c T) :
    mayerSupp (shiftPolymerT s γ) = (mayerSupp γ).image (shiftSiteT s) := by
  ext x
  simp only [mayerSupp, shiftPolymerT, atomSupp, shiftAtomT, Finset.mem_biUnion, Finset.mem_image,
    Equiv.prodCongr_apply]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, r, hr, rfl⟩
    exact ⟨embedBoxSite p.1 r, ⟨p, hp, r, hr, rfl⟩, shiftSiteT_embedBoxSite s p.1 r⟩
  · rintro ⟨_, ⟨p, hp, r, hr, rfl⟩, rfl⟩
    exact ⟨(shiftBoxIdxT s p.1, p.2), ⟨p, hp, rfl⟩, r, hr, (shiftSiteT_embedBoxSite s p.1 r).symm⟩

lemma shiftPolymerT_mem_universe {a b c T : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero T]
    (s : Fin T) {γ : MayerPolymer a b c T} (hγ : γ ∈ mayerUniverse a b c T) :
    shiftPolymerT s γ ∈ mayerUniverse a b c T := by
  rcases Finset.mem_filter.mp hγ with ⟨_, hdisj, hne, hconn⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hne.image _, ?_⟩
  · intro q₁ h1 q₂ h2 hB hne'
    rcases Finset.mem_image.mp h1 with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p₂, hp₂, rfl⟩
    have hB' : p₁.1 = p₂.1 := (shiftBoxIdxT s).injective hB
    exact hdisj p₁ hp₁ p₂ hp₂ hB' (fun h => hne' (h ▸ rfl))
  · intro γ₁ γ₂ hU h1 h2 hdisj'
    let δ₁ := γ₁.image (shiftAtomT s).symm
    let δ₂ := γ₂.image (shiftAtomT s).symm
    have hγeq : γ = δ₁ ∪ δ₂ := by
      ext p
      simp only [δ₁, δ₂, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hp
        have hm : shiftAtomT s p ∈ γ₁ ∪ γ₂ := hU ▸ Finset.mem_image_of_mem _ hp
        rcases Finset.mem_union.mp hm with h | h
        · exact Or.inl ⟨shiftAtomT s p, h, (shiftAtomT s).symm_apply_apply p⟩
        · exact Or.inr ⟨shiftAtomT s p, h, (shiftAtomT s).symm_apply_apply p⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
        · have hm : q ∈ shiftPolymerT s γ := hU.symm ▸ Finset.mem_union_left γ₂ hq
          rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
          simpa using hp
        · have hm : q ∈ shiftPolymerT s γ := hU.symm ▸ Finset.mem_union_right γ₁ hq
          rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
          simpa using hp
    refine hconn δ₁ δ₂ hγeq (h1.image _) (h2.image _) ?_
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_biUnion.mp hx1 with ⟨p₁, hp₁, hxp1⟩
    rcases Finset.mem_biUnion.mp hx2 with ⟨p₂, hp₂, hxp2⟩
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, rfl⟩
    rcases Finset.mem_image.mp hxp1 with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hxp2 with ⟨r₂, hr₂, hx21⟩
    have hx_in1 : shiftSiteT s (embedBoxSite ((shiftAtomT s).symm q₁).1 r₁) ∈ γ₁.biUnion atomSupp := by
      rw [shiftSiteT_embedBoxSite]
      exact Finset.mem_biUnion.mpr ⟨q₁, hq₁, Finset.mem_image.mpr ⟨r₁, hr₁, by simp [shiftAtomT]⟩⟩
    have hx_in2 : shiftSiteT s (embedBoxSite ((shiftAtomT s).symm q₁).1 r₁) ∈ γ₂.biUnion atomSupp := by
      rw [← hx21, shiftSiteT_embedBoxSite]
      exact Finset.mem_biUnion.mpr ⟨q₂, hq₂, Finset.mem_image.mpr ⟨r₂, hr₂, by simp [shiftAtomT]⟩⟩
    exact Finset.disjoint_left.mp hdisj' hx_in1 hx_in2

lemma shiftPolymerT_weight {a b c T : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero T]
    (β : ℝ) (s : Fin T) (γ : MayerPolymer a b c T) :
    mayerWeight β (shiftPolymerT s γ) = mayerWeight β γ := by
  unfold mayerWeight
  have hmp := measurePreserving_piHaar_equiv (shiftBdryLinkT (a := a) (b := b) (c := c) s)
  rw [← hmp.integral_comp' (g := fun Ub => ∏ p ∈ γ, localCumulant β p.2.1 (restrictBdry p.1 Ub))]
  refine integral_congr_ae (Eventually.of_forall fun Ub => ?_)
  dsimp only
  unfold shiftPolymerT
  rw [Finset.prod_image (g := shiftAtomT s) (fun p₁ _ p₂ _ h => (shiftAtomT s).injective h)]
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1; funext le
  simp only [restrictBdry, piEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, shiftAtomT,
    Equiv.prodCongr_apply]
  congr 1; apply Subtype.ext
  exact Prod.ext (shiftSiteT_embedBoxSite s p.1 le.1.1).symm rfl

/-- Temporal box slice `τ(x) = x.2.2.2 / 3 : Fin T` of a torus site `x`. -/
def siteTimeBox {a b c T : ℕ} (x : SiteRect (3 * a) (3 * b) (3 * c) (3 * T)) : Fin T :=
  ⟨x.2.2.2.val / 3, by have := x.2.2.2.isLt; omega⟩

lemma siteTimeBox_shift {a b c T : ℕ} [NeZero T] (s : Fin T)
    (x : SiteRect (3 * a) (3 * b) (3 * c) (3 * T)) :
    siteTimeBox (shiftSiteT s x) = shiftBoxT s (siteTimeBox x) := by
  apply Fin.ext
  change (x.2.2.2.val + 3 * s.val) % (3 * T) / 3 = (x.2.2.2.val / 3 + s.val) % T
  have hT := NeZero.pos T; have hx := x.2.2.2.isLt; have hs := s.isLt
  by_cases hlt : x.2.2.2.val + 3 * s.val < 3 * T
  · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : x.2.2.2.val / 3 + s.val < T)]
    omega
  · have hlt1 : x.2.2.2.val + 3 * s.val - 3 * T < 3 * T := by omega
    have hlt2 : x.2.2.2.val / 3 + s.val - T < T := by omega
    have h1 : (x.2.2.2.val + 3 * s.val) % (3 * T) = x.2.2.2.val + 3 * s.val - 3 * T := by
      conv_lhs => rw [show x.2.2.2.val + 3 * s.val = (x.2.2.2.val + 3 * s.val - 3 * T) + 3 * T by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    have h2 : (x.2.2.2.val / 3 + s.val) % T = x.2.2.2.val / 3 + s.val - T := by
      conv_lhs => rw [show x.2.2.2.val / 3 + s.val = (x.2.2.2.val / 3 + s.val - T) + T by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [h1, h2]; omega

lemma siteTimeBox_embedBoxSite {a b c T : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero T]
    (B : BoxIdx a b c T) (r : LocalSite) :
    siteTimeBox (embedBoxSite B r) = B.2.2.2 ∨ siteTimeBox (embedBoxSite B r) = finSuccMod B.2.2.2 := by
  have hT := NeZero.pos T; have hb := B.2.2.2.isLt; have hr := r.2.2.2.isLt
  by_cases hr3 : r.2.2.2.val < 3
  · left; apply Fin.ext
    simp only [siteTimeBox, embedBoxSite]
    rw [embedBoxCoord_fin3 B.2.2.2 hr3]; omega
  · right; apply Fin.ext
    simp only [siteTimeBox, embedBoxSite, embedBoxCoord, finSuccMod]
    have hr_eq : r.2.2.2.val = 3 := by omega
    rw [hr_eq]
    by_cases hlast : B.2.2.2.val + 1 = T
    · rw [show 3 * B.2.2.2.val + 3 = 3 * T by omega, hlast, Nat.mod_self, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : 3 * B.2.2.2.val + 3 < 3 * T),
        Nat.mod_eq_of_lt (by omega : B.2.2.2.val + 1 < T)]
      omega

/-- Circular-arc connectivity of a subset `I ⊆ Fin T`: no nontrivial cut with no adjacent edge. -/
def isCircularArc {T : ℕ} [NeZero T] (I : Finset (Fin T)) : Prop :=
  I.Nonempty ∧
  ∀ I₁ I₂ : Finset (Fin T), I = I₁ ∪ I₂ → Disjoint I₁ I₂ → I₁.Nonempty → I₂.Nonempty →
    ∃ b ∈ I₁, finSuccMod b ∈ I₂ ∨ finPredMod b ∈ I₂

/-- If `A.image siteTimeBox` is NOT a circular arc (or `A = ∅`), then `kpCluster ... A = 0`. -/
private lemma kpCluster_eq_zero_of_not_arc {a b c T : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero T]
    (β : ℝ) {ζ : ℂ}
    (hKP : KPCond (@mayerSupp a b c T _ _ _ _) (mayerUniverse a b c T)
      (scaleW (@mayerSupp a b c T _ _ _ _) (fun γ => (mayerWeight β γ : ℂ)) ζ) (fun _ => 1))
    {A : Finset (SiteRect (3 * a) (3 * b) (3 * c) (3 * T))}
    (hnot : ¬ isCircularArc (A.image siteTimeBox)) :
    kpCluster (@mayerSupp a b c T _ _ _ _)
      (scaleW (@mayerSupp a b c T _ _ _ _) (fun γ => (mayerWeight β γ : ℂ)) ζ)
      (mayerUniverse a b c T) A = 0 := by
  by_cases hA0 : A = ∅
  · subst hA0
    unfold kpCluster
    have hinside0 : inside (@mayerSupp a b c T _ _ _ _) (mayerUniverse a b c T) ∅ = ∅ := by
      ext γ
      simp only [inside, Finset.mem_filter, Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
      intro hγ
      exact (mayer_hne a b c T γ hγ).ne_empty
    simp [hinside0, kpLog, avoid, polymerZ]
  · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA0
    have hIne : (A.image siteTimeBox).Nonempty := hAne.image _
    unfold isCircularArc at hnot
    push Not at hnot
    rcases hnot hIne with ⟨I₁, I₂, hIeq, hIdisj, hI1ne, hI2ne, hnoedge⟩
    let A₁ := A.filter (fun x => siteTimeBox x ∈ I₁)
    let A₂ := A.filter (fun x => siteTimeBox x ∈ I₂)
    have hAeq : A = A₁ ∪ A₂ := by
      ext x
      simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        have hmx : siteTimeBox x ∈ I₁ ∪ I₂ := hIeq ▸ Finset.mem_image_of_mem _ hx
        rcases Finset.mem_union.mp hmx with h1 | h2
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, h2⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hAdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact Finset.disjoint_left.mp hIdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hA1ne : A₁.Nonempty := by
      rcases hI1ne with ⟨b₀, hb₀⟩
      have hm : b₀ ∈ A.image siteTimeBox := hIeq.symm ▸ Finset.mem_union_left I₂ hb₀
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hb₀⟩⟩
    have hA2ne : A₂.Nonempty := by
      rcases hI2ne with ⟨b₀, hb₀⟩
      have hm : b₀ ∈ A.image siteTimeBox := hIeq.symm ▸ Finset.mem_union_right I₁ hb₀
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hb₀⟩⟩
    refine kpCluster_eq_zero_of_disconnected hKP Finset.Subset.rfl hAeq hAdisj hA1ne hA2ne ?_
    intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hγU, hγA⟩
    -- Every atom in γ lies entirely in A₁ or entirely in A₂ (because its τ values are adjacent!)
    have hatom_split : ∀ p ∈ γ, atomSupp p ⊆ A₁ ∨ atomSupp p ⊆ A₂ := fun p hp => by
      have hpA : atomSupp p ⊆ A := (Finset.subset_biUnion_of_mem atomSupp hp).trans hγA
      by_contra hboth; push Not at hboth
      rcases Finset.not_subset.mp hboth.1 with ⟨x, hx, hxn1⟩
      rcases Finset.not_subset.mp hboth.2 with ⟨y, hy, hyn2⟩
      have hx2 : x ∈ A₂ := by
        rcases Finset.mem_union.mp (hAeq ▸ hpA hx) with h1 | h2
        · exact False.elim (hxn1 h1)
        · exact h2
      have hy1 : y ∈ A₁ := by
        rcases Finset.mem_union.mp (hAeq ▸ hpA hy) with h1 | h2
        · exact h1
        · exact False.elim (hyn2 h2)
      rcases Finset.mem_image.mp hx with ⟨rx, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨ry, _, rfl⟩
      have htx2 : siteTimeBox (embedBoxSite p.1 rx) ∈ I₂ := (Finset.mem_filter.mp hx2).2
      have hty1 : siteTimeBox (embedBoxSite p.1 ry) ∈ I₁ := (Finset.mem_filter.mp hy1).2
      rcases siteTimeBox_embedBoxSite p.1 rx with hx0 | hx1 <;>
      rcases siteTimeBox_embedBoxSite p.1 ry with hy0 | hy1'
      · rw [hx0] at htx2; rw [hy0] at hty1
        exact Finset.disjoint_left.mp hIdisj hty1 htx2
      · rw [hx0] at htx2; rw [hy1'] at hty1
        have hpred : finPredMod (finSuccMod p.1.2.2.2) = p.1.2.2.2 := finPredMod_finSuccMod _
        exact (hnoedge (finSuccMod p.1.2.2.2) hty1).2 (hpred.symm ▸ htx2)
      · rw [hx1] at htx2; rw [hy0] at hty1
        exact (hnoedge p.1.2.2.2 hty1).1 htx2
      · rw [hx1] at htx2; rw [hy1'] at hty1
        exact Finset.disjoint_left.mp hIdisj hty1 htx2
    -- Split γ into γ₁ = atoms in A₁ and γ₂ = atoms in A₂; connectivity forces one to be empty!
    let γ₁ := γ.filter (fun p => atomSupp p ⊆ A₁)
    let γ₂ := γ.filter (fun p => atomSupp p ⊆ A₂)
    have hγeq : γ = γ₁ ∪ γ₂ := by
      ext p
      simp only [γ₁, γ₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hp => (hatom_split p hp).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩),
        fun h => h.elim And.left And.left⟩
    have hγdisj : Disjoint (γ₁.biUnion atomSupp) (γ₂.biUnion atomSupp) :=
      hAdisj.mono
        (Finset.biUnion_subset.mpr fun p hp => (Finset.mem_filter.mp hp).2)
        (Finset.biUnion_subset.mpr fun p hp => (Finset.mem_filter.mp hp).2)
    by_cases h1 : γ₁.Nonempty
    · by_cases h2 : γ₂.Nonempty
      · exact False.elim ((Finset.mem_filter.mp hγU).2.2.2 γ₁ γ₂ hγeq h1 h2 hγdisj)
      · left
        have h2e : γ₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
        rw [hγeq, h2e, Finset.union_empty]
        exact Finset.biUnion_subset.mpr fun p hp => (Finset.mem_filter.mp hp).2
    · right
      have h1e : γ₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
      rw [hγeq, h1e, Finset.empty_union]
      exact Finset.biUnion_subset.mpr fun p hp => (Finset.mem_filter.mp hp).2

/-- Every circular arc `I ⊆ Fin T` with `I.card < t ≤ T` has a UNIQUE start `s ∈ I` with
`finPredMod s ∉ I`, and every `b ∈ I` satisfies `((shiftBoxT s).symm b).val < t - 1` (in fact `< I.card`). -/
private lemma circularArc_unique_start {T t : ℕ} [NeZero T] (htT : t ≤ T)
    {I : Finset (Fin T)} (harc : isCircularArc I) (hcard : I.card < t) :
    ∃! s : Fin T, s ∈ I ∧ finPredMod s ∉ I := by
  have hnot_univ : I ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hcard; omega
  -- Existence: there is b₀ ∈ I and c₀ ∉ I; walk backward from b₀ to hit the boundary!
  have hex : ∃ s ∈ I, finPredMod s ∉ I := by
    by_contra hall; push Not at hall
    -- If I is closed under finPredMod and nonempty, it contains all of Fin T!
    rcases harc.1 with ⟨b₀, hb₀⟩
    have hiter : ∀ k : ℕ, (finPredMod^[k] b₀) ∈ I := fun k => by
      induction k with
      | zero => simpa using hb₀
      | succ k ih => rw [Function.iterate_succ_apply']; exact hall _ ih
    have hpred_val : ∀ k : ℕ, (finPredMod^[k] b₀).val = (b₀.val + k * (T - 1)) % T := by
      intro k
      induction k with
      | zero => simp [Nat.mod_eq_of_lt b₀.isLt]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change ((finPredMod^[k] b₀).val + T - 1) % T = (b₀.val + (k + 1) * (T - 1)) % T
        rw [ih]
        have hT := NeZero.pos T
        rw [Nat.add_sub_assoc hT, Nat.mod_add_mod, add_mul, one_mul, add_assoc]
    have hall_in : I = Finset.univ := by
      ext c
      simp only [Finset.mem_univ, iff_true]
      let k := (b₀.val + T - c.val) % T
      have hT := NeZero.pos T; have hb := b₀.isLt; have hc := c.isLt
      have hmod : (finPredMod^[k] b₀) = c := by
        apply Fin.ext; rw [hpred_val]
        have hk : k < T := Nat.mod_lt _ hT
        have hkT : k * (T - 1) + k = k * T := by
          have hT1 : T = (T - 1) + 1 := by omega
          conv_rhs => rw [hT1, mul_add, mul_one]
        have hmod1 : (b₀.val + k * (T - 1)) % T = (b₀.val + T - k) % T := by
          have hsum : (b₀.val + T - k) + k * T = (b₀.val + k * (T - 1)) + T := by
            have := hkT; omega
          have hm := congrArg (· % T) hsum
          rw [Nat.add_mul_mod_self_right, Nat.add_mod_right] at hm
          exact hm.symm
        rw [hmod1]
        by_cases hcb : c.val ≤ b₀.val
        · have hkeq : k = b₀.val - c.val := by
            dsimp only [k]
            rw [show b₀.val + T - c.val = (b₀.val - c.val) + T by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hkeq, show b₀.val + T - (b₀.val - c.val) = c.val + T by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hc]
        · have hkeq : k = b₀.val + T - c.val := by
            dsimp only [k]; exact Nat.mod_eq_of_lt (by omega)
          rw [hkeq, show b₀.val + T - (b₀.val + T - c.val) = c.val by omega, Nat.mod_eq_of_lt hc]
      rw [← hmod]; exact hiter k
    exact hnot_univ hall_in
  rcases hex with ⟨s, hsI, hsPred⟩
  refine ⟨s, ⟨hsI, hsPred⟩, fun s' ⟨hs'I, hs'Pred⟩ => ?_⟩
  -- Uniqueness: if s' ≠ s, the forward run from s inside I splits I from s' with no adjacent edge!
  by_contra hne
  -- Let run(s) = {shiftBoxT s k | ∀ j ≤ k, shiftBoxT s j ∈ I}
  let I₁ := I.filter fun b => ∀ (j : ℕ) (hj : j ≤ ((shiftBoxT s).symm b).val),
    shiftBoxT s ⟨j, lt_of_le_of_lt hj ((shiftBoxT s).symm b).isLt⟩ ∈ I
  let I₂ := I \ I₁
  have hs1 : s ∈ I₁ := by
    refine Finset.mem_filter.mpr ⟨hsI, fun j hj => ?_⟩
    have h0 : ((shiftBoxT s).symm s).val = 0 := by
      have : (shiftBoxT s).symm s = ⟨0, NeZero.pos T⟩ := by
        apply (shiftBoxT s).injective; rw [(shiftBoxT s).apply_symm_apply]
        apply Fin.ext; simp [shiftBoxT, Nat.mod_eq_of_lt s.isLt]
      rw [this]
    have hj0 : j = 0 := by omega
    subst hj0
    convert hsI using 1
    apply Fin.ext; simp [shiftBoxT, Nat.mod_eq_of_lt s.isLt]
  have hs'2 : s' ∈ I₂ := by
    refine Finset.mem_sdiff.mpr ⟨hs'I, fun h1 => ?_⟩
    have hfor := (Finset.mem_filter.mp h1).2
    set d := ((shiftBoxT s).symm s').val
    have hd_pos : 0 < d := by
      by_contra h0; push Not at h0
      have hd0 : d = 0 := by omega
      have : (shiftBoxT s).symm s' = ⟨0, NeZero.pos T⟩ := Fin.ext hd0
      have heq : s' = s := by
        calc s' = shiftBoxT s ((shiftBoxT s).symm s') := ((shiftBoxT s).apply_symm_apply s').symm
          _ = shiftBoxT s ⟨0, NeZero.pos T⟩ := by rw [this]
          _ = s := by apply Fin.ext; simp [shiftBoxT, Nat.mod_eq_of_lt s.isLt]
      exact hne heq
    have hprev := hfor (d - 1) (by omega)
    have hpred_eq : finPredMod s' = shiftBoxT s ⟨d - 1, by
        have := ((shiftBoxT s).symm s').isLt; omega⟩ := by
      apply (shiftBoxT s).symm.injective
      rw [(shiftBoxT s).symm_apply_apply]
      apply Fin.ext
      have hT := NeZero.pos T; have hs'lt := s'.isLt; have hslt := s.isLt
      have hss' : s' = shiftBoxT s ⟨d, ((shiftBoxT s).symm s').isLt⟩ := by
        simp [d]
      have hdlt : d < T := ((shiftBoxT s).symm s').isLt
      conv_lhs => rw [hss']
      simp only [shiftBoxT, finPredMod, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      have h1_ : ((d + s.val) % T + T - 1) % T = (d - 1 + s.val) % T := by
        by_cases hlt : d + s.val < T
        · rw [Nat.mod_eq_of_lt hlt, show d + s.val + T - 1 = (d - 1 + s.val) + T by omega,
            Nat.add_mod_right]
        · rw [show d + s.val = (d + s.val - T) + T by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : d + s.val - T < T)]
          have : d + s.val - T + T - 1 = d - 1 + s.val := by omega
          rw [this]
      rw [h1_, Nat.mod_add_mod, show d - 1 + s.val + (T - s.val) = (d - 1) + T by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hs'Pred (hpred_eq ▸ hprev)
  have hsplit_I : I = I₁ ∪ I₂ := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have hdisj_I : Disjoint I₁ I₂ := disjoint_sdiff_self_right
  rcases harc.2 I₁ I₂ hsplit_I hdisj_I ⟨s, hs1⟩ ⟨s', hs'2⟩ with ⟨b, hb1, hsucc | hpred⟩
  · -- finSuccMod b ∈ I₂, so b ∈ I₁ ⇒ finSuccMod b would be in I₁ unless ((shiftBoxT s).symm b).val = T - 1
    rcases Finset.mem_sdiff.mp hsucc with ⟨hsuccI, hsucc_not1⟩
    set k := ((shiftBoxT s).symm b).val
    have hklt : k < T := ((shiftBoxT s).symm b).isLt
    by_cases hklast : k + 1 = T
    · -- Then finSuccMod b = s ∈ I₁, contradiction!
      have heq : finSuccMod b = s := by
        have hb_eq : b = shiftBoxT s ⟨k, hklt⟩ := by
          simp [k]
        conv_lhs => rw [hb_eq]
        apply Fin.ext
        simp only [finSuccMod, shiftBoxT, Equiv.coe_fn_mk]
        rw [Nat.mod_add_mod, show k + s.val + 1 = s.val + T by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
      exact hsucc_not1 (heq ▸ hs1)
    · -- Otherwise (shiftBoxT s).symm (finSuccMod b) = k + 1, so finSuccMod b ∈ I₁!
      have hsucc_k1 : ((shiftBoxT s).symm (finSuccMod b)).val = k + 1 := by
        have hb_eq : b = shiftBoxT s ⟨k, hklt⟩ := by
          simp [k]
        conv_lhs => rw [hb_eq]
        simp only [shiftBoxT, finSuccMod, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod,
          show k + s.val + (1 + (T - s.val)) = (k + 1) + T by have := s.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine hsucc_not1 (Finset.mem_filter.mpr ⟨hsuccI, fun j hj => ?_⟩)
      rw [hsucc_k1] at hj
      by_cases hjk : j ≤ k
      · exact (Finset.mem_filter.mp hb1).2 j hjk
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        have heq : shiftBoxT s ⟨k + 1, by omega⟩ = finSuccMod b := by
          apply (shiftBoxT s).symm.injective
          rw [(shiftBoxT s).symm_apply_apply]
          exact Fin.ext hsucc_k1.symm
        rwa [heq]
  · -- finPredMod b ∈ I₂; since b ∈ I₁, either b = s (finPredMod s ∉ I!) or finPredMod b ∈ I₁!
    rcases Finset.mem_sdiff.mp hpred with ⟨hpredI, hpred_not1⟩
    set k := ((shiftBoxT s).symm b).val
    by_cases hk0 : k = 0
    · have hbs : b = s := by
        calc b = shiftBoxT s ((shiftBoxT s).symm b) := ((shiftBoxT s).apply_symm_apply b).symm
          _ = shiftBoxT s ⟨0, NeZero.pos T⟩ := by rw [show (shiftBoxT s).symm b = ⟨0, NeZero.pos T⟩ from Fin.ext hk0]
          _ = s := by apply Fin.ext; simp [shiftBoxT, Nat.mod_eq_of_lt s.isLt]
      exact hsPred (hbs ▸ hpredI)
    · have hpred_k1 : ((shiftBoxT s).symm (finPredMod b)).val = k - 1 := by
        have hklt : k < T := ((shiftBoxT s).symm b).isLt
        have hb_eq : b = shiftBoxT s ⟨k, hklt⟩ := by
          simp [k]
        conv_lhs => rw [hb_eq]
        have hT := NeZero.pos T; have hslt := s.isLt
        simp only [shiftBoxT, finPredMod, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        have h1_ : ((k + s.val) % T + T - 1) % T = (k - 1 + s.val) % T := by
          by_cases hlt : k + s.val < T
          · rw [Nat.mod_eq_of_lt hlt, show k + s.val + T - 1 = (k - 1 + s.val) + T by omega,
              Nat.add_mod_right]
          · rw [show k + s.val = (k + s.val - T) + T by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : k + s.val - T < T)]
            have : k + s.val - T + T - 1 = k - 1 + s.val := by omega
            rw [this]
        rw [h1_, Nat.mod_add_mod, show k - 1 + s.val + (T - s.val) = (k - 1) + T by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine hpred_not1 (Finset.mem_filter.mpr ⟨hpredI, fun j hj => ?_⟩)
      rw [hpred_k1] at hj
      exact (Finset.mem_filter.mp hb1).2 j (by omega)

/-- If `I ⊆ Fin T` is a circular arc with `0 ∈ I`, `finPredMod 0 ∉ I`, and `I.card < t ≤ T`,
then every `b ∈ I` satisfies `b.val < I.card` (hence `b.val < t - 1`). -/
private lemma circularArc_canonical_lt {T t : ℕ} [NeZero T] (htT : t ≤ T)
    {I : Finset (Fin T)} (harc : isCircularArc I) (hcard : I.card < t)
    (h0 : ⟨0, NeZero.pos T⟩ ∈ I) (hpred0 : finPredMod ⟨0, NeZero.pos T⟩ ∉ I) :
    ∀ b ∈ I, b.val < I.card := by
  -- Every b ∈ I has {0, 1, ..., b} ⊆ I, otherwise I splits at the first gap < b!
  have hdown : ∀ b ∈ I, ∀ (j : ℕ) (hj : j ≤ b.val), ⟨j, lt_of_le_of_lt hj b.isLt⟩ ∈ I := by
    by_contra hnot; push Not at hnot
    -- Let I₁ = {b ∈ I | ∀ j ≤ b.val, j ∈ I}, I₂ = I \ I₁
    let I₁ := I.filter fun b => ∀ (j : ℕ) (hj : j ≤ b.val), ⟨j, lt_of_le_of_lt hj b.isLt⟩ ∈ I
    let I₂ := I \ I₁
    have h01 : ⟨0, NeZero.pos T⟩ ∈ I₁ := by
      refine Finset.mem_filter.mpr ⟨h0, fun j hj => ?_⟩
      dsimp only at hj
      have : j = 0 := by omega
      subst this; exact h0
    rcases hnot with ⟨b₀, hb₀I, j₀, hj₀le, hj₀not⟩
    have hb02 : b₀ ∈ I₂ := Finset.mem_sdiff.mpr ⟨hb₀I, fun h => hj₀not ((Finset.mem_filter.mp h).2 j₀ hj₀le)⟩
    rcases harc.2 I₁ I₂ (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
        disjoint_sdiff_self_right ⟨_, h01⟩ ⟨b₀, hb02⟩ with ⟨b, hb1, hsucc | hpred⟩
    · rcases Finset.mem_sdiff.mp hsucc with ⟨hsuccI, hsucc_not1⟩
      by_cases hlast : b.val + 1 = T
      · have heq : finSuccMod b = ⟨0, NeZero.pos T⟩ := by
          apply Fin.ext; simp [finSuccMod, hlast]
        exact hsucc_not1 (heq ▸ h01)
      · have hval : (finSuccMod b).val = b.val + 1 := by
          simp [finSuccMod, Nat.mod_eq_of_lt (by omega : b.val + 1 < T)]
        refine hsucc_not1 (Finset.mem_filter.mpr ⟨hsuccI, fun j hj => ?_⟩)
        rw [hval] at hj
        by_cases hjb : j ≤ b.val
        · exact (Finset.mem_filter.mp hb1).2 j hjb
        · have hjeq : j = b.val + 1 := by omega
          subst hjeq; convert hsuccI using 1; exact Fin.ext hval.symm
    · rcases Finset.mem_sdiff.mp hpred with ⟨hpredI, hpred_not1⟩
      by_cases hb0 : b.val = 0
      · have : b = ⟨0, NeZero.pos T⟩ := Fin.ext hb0
        exact hpred0 (this ▸ hpredI)
      · have hval : (finPredMod b).val = b.val - 1 := by
          simp only [finPredMod]
          have := b.isLt
          rw [show b.val + T - 1 = (b.val - 1) + T by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        refine hpred_not1 (Finset.mem_filter.mpr ⟨hpredI, fun j hj => ?_⟩)
        rw [hval] at hj
        exact (Finset.mem_filter.mp hb1).2 j (by omega)
  intro b hb
  have hsub : (Finset.range (b.val + 1)).attach.image
      (fun j => (⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (Nat.succ_le_of_lt b.isLt)⟩ : Fin T)) ⊆ I := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
    exact hdown b hb j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range] at hle
  omega

/-- Canonical site embedding from `(9*t)³ × (3*t)` into `(9*t)³ × (6*t)`. -/
def embedSite12 (t : ℕ) [NeZero t] :
    SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * t) →
    SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * (2 * t)) :=
  fun x => (x.1, x.2.1, x.2.2.1, ⟨x.2.2.2.val, by have := x.2.2.2.isLt; omega⟩)

lemma embedSite12_injective (t : ℕ) [NeZero t] : Function.Injective (embedSite12 t) := by
  intro x y h
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  simp only [embedSite12, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 (Fin.ext h.2.2.2)))

/-- Box-time embedding from `Fin t` into `Fin (2 * t)` sending `t - 1 ↦ 2 * t - 1` and `b < t - 1 ↦ b`. -/
def embedBoxT12 (t : ℕ) [NeZero t] (b : Fin t) : Fin (2 * t) :=
  if b.val + 1 = t then ⟨2 * t - 1, by have := NeZero.pos t; omega⟩
  else ⟨b.val, by have := b.isLt; omega⟩

def embedBoxIdx12 (t : ℕ) [NeZero t] (B : BoxIdx (3 * t) (3 * t) (3 * t) t) :
    BoxIdx (3 * t) (3 * t) (3 * t) (2 * t) :=
  (B.1, B.2.1, B.2.2.1, embedBoxT12 t B.2.2.2)

lemma embedBoxT12_injective (t : ℕ) [NeZero t] : Function.Injective (embedBoxT12 t) := by
  intro b₁ b₂ h
  unfold embedBoxT12 at h
  have h1 := b₁.isLt; have h2 := b₂.isLt
  split_ifs at h with c1 c2
  · exact Fin.ext (by omega)
  · simp only [Fin.mk.injEq] at h; omega
  · simp only [Fin.mk.injEq] at h; omega
  · simp only [Fin.mk.injEq] at h; exact Fin.ext h

lemma embedBoxCoord_embed12 (t : ℕ) [NeZero t] (ht : 2 ≤ t)
    (b : Fin t) (r : Fin 4) (hsite : (embedBoxCoord b r).val < 3 * (t - 1)) :
    ⟨(embedBoxCoord b r).val, by have := (embedBoxCoord b r).isLt; omega⟩ =
      embedBoxCoord (embedBoxT12 t b) r := by
  apply Fin.ext
  simp only [embedBoxCoord, embedBoxT12]
  have hb := b.isLt; have hr := r.isLt
  simp only [embedBoxCoord] at hsite
  by_cases hlast : b.val + 1 = t
  · simp only [hlast, ↓reduceIte]
    have hr3 : r.val = 3 := by
      by_contra hne
      have hlt : 3 * b.val + r.val < 3 * t := by omega
      rw [Nat.mod_eq_of_lt hlt] at hsite; omega
    rw [hr3, show 3 * b.val + 3 = 3 * t by omega, Nat.mod_self,
      show 3 * (2 * t - 1) + 3 = 3 * (2 * t) by omega, Nat.mod_self]
  · simp only [hlast, ↓reduceIte]
    have hlt1 : 3 * b.val + r.val < 3 * t := by omega
    have hlt2 : 3 * b.val + r.val < 3 * (2 * t) := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]

/-- Canonical sub-wrapping arc set on `V₁` (`A.card < t`, circular arc starting at `0`). -/
def isCanonicalArc1 (t : ℕ) [NeZero t]
    (A : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * t))) : Prop :=
  A.card < t ∧ isCircularArc (A.image siteTimeBox) ∧
  (⟨0, NeZero.pos t⟩ : Fin t) ∈ A.image siteTimeBox ∧
  finPredMod (⟨0, NeZero.pos t⟩ : Fin t) ∉ A.image siteTimeBox

/-- Canonical sub-wrapping arc set on `V₂` (`A.card < t`, circular arc starting at `0`). -/
def isCanonicalArc2 (t : ℕ) [NeZero t]
    (A : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * (2 * t)))) : Prop :=
  A.card < t ∧ isCircularArc (A.image siteTimeBox) ∧
  (⟨0, by have := NeZero.pos t; omega⟩ : Fin (2 * t)) ∈ A.image siteTimeBox ∧
  finPredMod (⟨0, by have := NeZero.pos t; omega⟩ : Fin (2 * t)) ∉ A.image siteTimeBox

lemma canonicalArc1_time_lt (t : ℕ) [NeZero t]
    {A : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * t))}
    (hc : isCanonicalArc1 t A) :
    ∀ x ∈ A, x.2.2.2.val < 3 * (t - 1) := by
  intro x hx
  have hIcard : (A.image siteTimeBox).card < t :=
    lt_of_le_of_lt Finset.card_image_le hc.1
  have hlt := circularArc_canonical_lt le_rfl hc.2.1 hIcard hc.2.2.1 hc.2.2.2
    (siteTimeBox x) (Finset.mem_image_of_mem _ hx)
  dsimp only [siteTimeBox] at hlt
  omega

/-- Local weight preservation under `embedBoxIdx12` for polymers supported in `x₃ < 3 * (t - 1)`. -/
private lemma mayerWeight_embed12 (t : ℕ) [NeZero t] (ht : 2 ≤ t) (β : ℝ)
    (γ : MayerPolymer (3 * t) (3 * t) (3 * t) t)
    (hsub : ∀ x ∈ mayerSupp γ, x.2.2.2.val < 3 * (t - 1)) :
    mayerWeight β (γ.image fun p => (embedBoxIdx12 t p.1, p.2)) = mayerWeight β γ := by
  have : NeZero (3 * t) := ⟨by have := NeZero.ne t; omega⟩
  have : NeZero (2 * t) := ⟨by have := NeZero.ne t; omega⟩
  -- Both integrals depend ONLY on boundary links inside mayerSupp γ (resp. its image under embedSite12)!
  -- Construct an explicit partial bijection on BdryLink mapping bdryLinksIn (mayerSupp γ) to
  -- bdryLinksIn ((mayerSupp γ).image (embedSite12 t))!
  let A₁ := mayerSupp γ
  let A₂ := A₁.image (embedSite12 t)
  let L₁ := bdryLinksIn A₁
  let L₂ := bdryLinksIn A₂
  have hlink_map : ∀ e ∈ L₁,
      let e2 : LinkRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * (2 * t)) :=
        (embedSite12 t e.1.1, e.1.2)
      isIntLink e2 = false := fun e _ => by
    have he := e.2
    rw [← Bool.not_eq_true] at he ⊢
    intro h; apply he
    rw [isIntLink_iff] at h ⊢
    intro α hα
    have h' := h α hα
    fin_cases α <;> simpa [siteCoordVal, embedSite12] using h'
  let fL : { e : BdryLink (3 * t) (3 * t) (3 * t) t // e ∈ L₁ } →
      { e : BdryLink (3 * t) (3 * t) (3 * t) (2 * t) // e ∈ L₂ } := fun ⟨e, he⟩ =>
    ⟨⟨(embedSite12 t e.1.1, e.1.2), hlink_map e he⟩, by
      rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ h1, ?_⟩
      have hstep : stepSiteRect (embedSite12 t e.1.1) e.1.2 = embedSite12 t (stepSiteRect e.1.1 e.1.2) := by
        have hlt := hsub _ h1
        rcases e with ⟨⟨⟨x0, x1, x2, x3⟩, μ⟩, _⟩
        fin_cases μ
        · rfl
        · rfl
        · rfl
        · simp only [stepSiteRect, embedSite12, finSuccMod, Prod.mk.injEq, true_and]
          apply Fin.ext
          change (x3.val + 1) % (3 * (2 * t)) = (x3.val + 1) % (3 * t)
          have hlt' : x3.val < 3 * (t - 1) := hlt
          rw [Nat.mod_eq_of_lt (by omega : x3.val + 1 < 3 * (2 * t)),
            Nat.mod_eq_of_lt (by omega : x3.val + 1 < 3 * t)]
      rw [hstep]
      exact Finset.mem_image_of_mem _ h2⟩
  have hfL_bij : Function.Bijective fL := by
    refine ⟨?_, ?_⟩
    · intro ⟨e₁, _⟩ ⟨e₂, _⟩ h
      have h1 := congrArg (fun x => x.1.1) h
      simp only [fL, Prod.mk.injEq] at h1
      exact Subtype.ext (Subtype.ext (Prod.ext (embedSite12_injective t h1.1) h1.2))
    · intro ⟨e₂, he₂⟩
      rcases Finset.mem_filter.mp he₂ with ⟨_, h1, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨x, hx, hxe⟩
      have hbd1 : isIntLink (x, e₂.1.2) = false := by
        have he := e₂.2
        rw [← Bool.not_eq_true] at he ⊢
        intro h; apply he
        rw [isIntLink_iff] at h ⊢
        intro α hα
        have h' := h α hα
        rw [← hxe]
        fin_cases α <;> simpa [siteCoordVal, embedSite12] using h'
      have hmem1 : (⟨(x, e₂.1.2), hbd1⟩ : BdryLink (3 * t) (3 * t) (3 * t) t) ∈ L₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, ?_⟩
        rcases Finset.mem_image.mp h2 with ⟨y, hy, hye⟩
        have hlt : x.2.2.2.val < 3 * (t - 1) := hsub x hx
        have hstep : stepSiteRect (embedSite12 t x) e₂.1.2 = embedSite12 t (stepSiteRect x e₂.1.2) := by
          rcases x with ⟨x0, x1, x2, x3⟩; rcases e₂ with ⟨⟨_, μ⟩, _⟩
          fin_cases μ <;> try rfl
          simp only [stepSiteRect, embedSite12, finSuccMod, Prod.mk.injEq, true_and]
          apply Fin.ext
          change (x3.val + 1) % (3 * (2 * t)) = (x3.val + 1) % (3 * t)
          have hlt' : x3.val < 3 * (t - 1) := hlt
          rw [Nat.mod_eq_of_lt (by omega : x3.val + 1 < 3 * (2 * t)),
            Nat.mod_eq_of_lt (by omega : x3.val + 1 < 3 * t)]
        have hy_eq : stepSiteRect x e₂.1.2 = y := by
          apply embedSite12_injective t
          rw [← hstep, hxe, hye]
        rwa [hy_eq]
      refine ⟨⟨⟨(x, e₂.1.2), hbd1⟩, hmem1⟩, Subtype.ext (Subtype.ext (Prod.ext hxe rfl))⟩
  let eL : { e // e ∈ L₁ } ≃ { e // e ∈ L₂ } := Equiv.ofBijective fL hfL_bij
  -- Factor both integrals onto {e // e ∈ L₁} and {e // e ∈ L₂} using piSumEquiv!
  let γ₂ := γ.image fun p => (embedBoxIdx12 t p.1, p.2)
  have hγ₂_supp : mayerSupp γ₂ = A₂ := by
    ext y
    simp only [mayerSupp, γ₂, A₂, A₁, atomSupp, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, r, hr, rfl⟩
      have hlt : (embedBoxSite p.1 r).2.2.2.val < 3 * (t - 1) :=
        hsub _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩)
      refine ⟨embedBoxSite p.1 r, ⟨p, hp, r, hr, rfl⟩, ?_⟩
      simp only [embedSite12, embedBoxSite, embedBoxIdx12, Prod.mk.injEq, true_and]
      exact embedBoxCoord_embed12 t ht p.1.2.2.2 r.2.2.2 hlt
    · rintro ⟨_, ⟨p, hp, r, hr, rfl⟩, rfl⟩
      have hlt : (embedBoxSite p.1 r).2.2.2.val < 3 * (t - 1) :=
        hsub _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩)
      refine ⟨(embedBoxIdx12 t p.1, p.2), ⟨p, hp, rfl⟩, r, hr, ?_⟩
      simp only [embedSite12, embedBoxSite, embedBoxIdx12, Prod.mk.injEq, true_and]
      exact (embedBoxCoord_embed12 t ht p.1.2.2.2 r.2.2.2 hlt).symm
  -- Helper: marginalize integral of a function depending only on L ⊆ E
  have hmarg : ∀ {E : Type} [Fintype E] [DecidableEq E] (L : Finset E) (F : (E → SU2) → ℝ),
      (∀ U₁ U₂, (∀ e ∈ L, U₁ e = U₂ e) → F U₁ = F U₂) →
      ∫ U, F U ∂(piHaar E) =
        ∫ U₁ : { e // e ∈ L } → SU2, F (fun e => if h : e ∈ L then U₁ ⟨e, h⟩ else 1)
          ∂(piHaar { e // e ∈ L }) := by
    intro E _ _ L F hdep
    let σ : { e // e ∈ L } ⊕ { e // e ∉ L } ≃ E :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun e => if h : e ∈ L then Sum.inl ⟨e, h⟩ else Sum.inr ⟨e, h⟩
        left_inv := fun x => by cases x with | inl a => simp [a.2] | inr b => simp [b.2]
        right_inv := fun e => by by_cases h : e ∈ L <;> simp [h] }
    let e_meas : (E → SU2) ≃ᵐ ({ e // e ∈ L } → SU2) × ({ e // e ∉ L } → SU2) :=
      (piEquiv σ).trans (piSumEquiv { e // e ∈ L } { e // e ∉ L })
    have hmp : MeasurePreserving e_meas (piHaar E)
        ((piHaar { e // e ∈ L }).prod (piHaar { e // e ∉ L })) :=
      (measurePreserving_piHaar_sum (E₁ := { e // e ∈ L }) (E₂ := { e // e ∉ L })).comp
        (measurePreserving_piHaar_equiv σ)
    let F₁ : ({ e // e ∈ L } → SU2) → ℝ := fun U₁ => F (fun e => if h : e ∈ L then U₁ ⟨e, h⟩ else 1)
    have h := hmp.integral_comp' (g := fun p : ({ e // e ∈ L } → SU2) × ({ e // e ∉ L } → SU2) => F₁ p.1 * (1 : ℝ))
    rw [integral_prod_mul (f := F₁) (g := fun _ : { e // e ∉ L } → SU2 => (1 : ℝ))] at h
    simp only [integral_const, probReal_univ, one_smul, mul_one] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    refine hdep U _ fun e he => ?_
    simp [e_meas, piEquiv, piSumEquiv, σ, he]
  unfold mayerWeight
  have hL2 := hmarg (E := BdryLink (3 * t) (3 * t) (3 * t) (2 * t)) L₂
    (fun Ub => ∏ p ∈ γ₂, localCumulant β p.2.1 (restrictBdry p.1 Ub))
    (fun U₁ U₂ h => mayerPolymer_depends β γ₂ (by rwa [hγ₂_supp]))
  have hL1 := hmarg (E := BdryLink (3 * t) (3 * t) (3 * t) t) L₁
    (fun Ub => ∏ p ∈ γ, localCumulant β p.2.1 (restrictBdry p.1 Ub))
    (fun U₁ U₂ h => mayerPolymer_depends β γ h)
  change (∫ Ub, ∏ p ∈ γ₂, localCumulant β p.2.1 (restrictBdry p.1 Ub) ∂_) =
    ∫ Ub, ∏ p ∈ γ, localCumulant β p.2.1 (restrictBdry p.1 Ub) ∂_
  rw [hL2, hL1]
  have hmpL := measurePreserving_piHaar_equiv eL
  rw [← hmpL.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
  dsimp only [γ₂]
  rw [Finset.prod_image (fun p₁ _ p₂ _ h => by
    simp only [Prod.mk.injEq] at h
    have hB : p₁.1 = p₂.1 := by
      rcases p₁ with ⟨⟨a1, b1, c1, t1⟩, C1⟩; rcases p₂ with ⟨⟨a2, b2, c2, t2⟩, C2⟩
      simp only [embedBoxIdx12, Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (Prod.ext h.1.2.1 (Prod.ext h.1.2.2.1 (embedBoxT12_injective t h.1.2.2.2)))
    exact Prod.ext hB h.2)]
  refine Finset.prod_congr rfl fun p hp => ?_
  refine localCumulant_depends β p.2.1.card p.2.1 le_rfl fun le hle => ?_
  have hsub_le : localLinkSites le ⊆ p.2.1 := (Finset.mem_filter.mp hle).2
  have he_lt : (localCoord le.1.1 le.1.2).val < 3 := by
    have h := le.2; unfold isLocalBdryLink at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  have hmem1 : embedBoxBdryLink p.1 le ∈ L₁ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨le.1.1, hsub_le (Finset.mem_insert_self _ _), rfl⟩⟩
    · change stepSiteRect (embedBoxSite p.1 le.1.1) le.1.2 ∈ A₁
      rw [stepSiteRect_embedBoxSite p.1 le.1.1 le.1.2 he_lt]
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr
        ⟨stepLocal le.1.1 le.1.2, hsub_le (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), rfl⟩⟩
  have hsite_lt : (embedBoxSite p.1 le.1.1).2.2.2.val < 3 * (t - 1) :=
    hsub _ (Finset.mem_filter.mp hmem1).2.1
  have hlink_eq : embedBoxBdryLink (embedBoxIdx12 t p.1) le = (eL ⟨embedBoxBdryLink p.1 le, hmem1⟩).1 := by
    apply Subtype.ext
    simp only [eL, Equiv.ofBijective_apply, fL, embedBoxBdryLink, embedBoxIdx12, embedSite12,
      embedBoxSite, Prod.mk.injEq, true_and, and_true]
    exact (embedBoxCoord_embed12 t ht p.1.2.2.2 le.1.1.2.2.2 hsite_lt).symm
  have hmem2 : embedBoxBdryLink (embedBoxIdx12 t p.1) le ∈ L₂ := by
    rw [hlink_eq]; exact (eL ⟨embedBoxBdryLink p.1 le, hmem1⟩).2
  simp only [restrictBdry, piEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hmem1, hmem2, ↓reduceDIte]
  congr 1; exact Subtype.ext hlink_eq

private lemma disjoint_image_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨b, hb, hba⟩
  exact Finset.disjoint_left.mp h ha (hf hba ▸ hb)

private lemma mem_image_iff_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s : Finset α} {a : α} :
    f a ∈ s.image f ↔ a ∈ s :=
  ⟨fun h => by rcases Finset.mem_image.mp h with ⟨x, hx, hxe⟩; rwa [← hf hxe],
   Finset.mem_image_of_mem f⟩

/-- **Exact 2-to-1 Sub-Wrapping Möbius Cluster Identity (`mayer_hmatch`)**:
For EVERY `t ≥ 2` and EVERY coupling `β : ℝ`, there exists `δ₀ > 0` such that for all `‖ζ‖ < δ₀`,
`2 * ∑_{|A| < t} Φ₁(ζ, A) = 1 * ∑_{|A| < t} Φ₂(ζ, A)`. -/
theorem mayer_hmatch (t : ℕ) [NeZero t] (ht : 2 ≤ t) (β : ℝ) :
    have : NeZero (3 * (3 * t)) := ⟨by have := NeZero.ne t; omega⟩
    have : NeZero (3 * t) := ⟨by have := NeZero.ne t; omega⟩
    have : NeZero (3 * (2 * t)) := ⟨by have := NeZero.ne t; omega⟩
    have : NeZero (2 * t) := ⟨by have := NeZero.ne t; omega⟩
    ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
      (2 : ℂ) * ∑ A ∈ (Finset.univ : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * t))).powerset.filter (fun A => A.card < t),
            kpCluster (@mayerSupp (3 * t) (3 * t) (3 * t) t _ _ _ _)
              (scaleW (@mayerSupp (3 * t) (3 * t) (3 * t) t _ _ _ _)
                (fun γ => (mayerWeight β γ : ℂ)) ζ)
              (mayerUniverse (3 * t) (3 * t) (3 * t) t) A =
      (1 : ℂ) * ∑ A ∈ (Finset.univ : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * (2 * t)))).powerset.filter (fun A => A.card < t),
            kpCluster (@mayerSupp (3 * t) (3 * t) (3 * t) (2 * t) _ _ _ _)
              (scaleW (@mayerSupp (3 * t) (3 * t) (3 * t) (2 * t) _ _ _ _)
                (fun γ => (mayerWeight β γ : ℂ)) ζ)
              (mayerUniverse (3 * t) (3 * t) (3 * t) (2 * t)) A := by
  have : NeZero (3 * t) := ⟨by have := NeZero.ne t; omega⟩
  have : NeZero (2 * t) := ⟨by have := NeZero.ne t; omega⟩
  have : NeZero (3 * (3 * t)) := ⟨by have := NeZero.ne t; omega⟩
  have : NeZero (3 * (2 * t)) := ⟨by have := NeZero.ne t; omega⟩
  let V₁ := SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * t)
  let V₂ := SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * (2 * t))
  let U₁ := mayerUniverse (3 * t) (3 * t) (3 * t) t
  let U₂ := mayerUniverse (3 * t) (3 * t) (3 * t) (2 * t)
  let supp₁ := @mayerSupp (3 * t) (3 * t) (3 * t) t _ _ _ _
  let supp₂ := @mayerSupp (3 * t) (3 * t) (3 * t) (2 * t) _ _ _ _
  let w₁ : MayerPolymer (3 * t) (3 * t) (3 * t) t → ℂ := fun γ => (mayerWeight β γ : ℂ)
  let w₂ : MayerPolymer (3 * t) (3 * t) (3 * t) (2 * t) → ℂ := fun γ => (mayerWeight β γ : ℂ)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_small_kp_and_path supp₁ U₁ w₁ (mayer_hne (3 * t) (3 * t) (3 * t) t)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_small_kp_and_path supp₂ U₂ w₂ (mayer_hne (3 * t) (3 * t) (3 * t) (2 * t))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ζ hζ => ?_⟩
  obtain ⟨hKP₁, hpath₁⟩ := hδ₁ ζ (lt_of_lt_of_le hζ (min_le_left _ _))
  obtain ⟨hKP₂, hpath₂⟩ := hδ₂ ζ (lt_of_lt_of_le hζ (min_le_right _ _))
  -- Step 1: On any T ≥ t, restrict sum over |A| < t to circular arcs, then factor as T * ∑_{canonical A₀} Φ(A₀)
  have hfactor : ∀ (T : ℕ) [NeZero T], t ≤ T →
      ∀ (hKP : KPCond (@mayerSupp (3 * t) (3 * t) (3 * t) T _ _ _ _)
          (mayerUniverse (3 * t) (3 * t) (3 * t) T)
          (scaleW (@mayerSupp (3 * t) (3 * t) (3 * t) T _ _ _ _) (fun γ => (mayerWeight β γ : ℂ)) ζ)
          (fun _ => 1))
        (hpath : ∀ (B : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * T))) (s : ℝ),
          s ∈ Icc (0 : ℝ) 1 →
          ‖polymerZ (overlap (@mayerSupp (3 * t) (3 * t) (3 * t) T _ _ _ _))
              (fun γ => (s : ℂ) * scaleW (@mayerSupp (3 * t) (3 * t) (3 * t) T _ _ _ _)
                (fun γ => (mayerWeight β γ : ℂ)) ζ γ)
              (inside (@mayerSupp (3 * t) (3 * t) (3 * t) T _ _ _ _)
                (mayerUniverse (3 * t) (3 * t) (3 * t) T) B) - 1‖ < 1),
      (∑ A ∈ (Finset.univ : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * T))).powerset.filter (fun A => A.card < t),
          kpCluster (@mayerSupp (3 * t) (3 * t) (3 * t) T _ _ _ _)
            (scaleW (@mayerSupp (3 * t) (3 * t) (3 * t) T _ _ _ _) (fun γ => (mayerWeight β γ : ℂ)) ζ)
            (mayerUniverse (3 * t) (3 * t) (3 * t) T) A) =
      (T : ℂ) *
        ∑ A₀ ∈ (Finset.univ : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * T))).powerset.filter
          (fun A => A.card < t ∧ isCircularArc (A.image siteTimeBox) ∧
            (⟨0, NeZero.pos T⟩ : Fin T) ∈ A.image siteTimeBox ∧
            finPredMod (⟨0, NeZero.pos T⟩ : Fin T) ∉ A.image siteTimeBox),
          kpCluster (@mayerSupp (3 * t) (3 * t) (3 * t) T _ _ _ _)
            (scaleW (@mayerSupp (3 * t) (3 * t) (3 * t) T _ _ _ _) (fun γ => (mayerWeight β γ : ℂ)) ζ)
            (mayerUniverse (3 * t) (3 * t) (3 * t) T) A₀ := by
    intro T _ htT hKP hpath
    let U := mayerUniverse (3 * t) (3 * t) (3 * t) T
    let supp := @mayerSupp (3 * t) (3 * t) (3 * t) T _ _ _ _
    let w : MayerPolymer (3 * t) (3 * t) (3 * t) T → ℂ := fun γ => (mayerWeight β γ : ℂ)
    let AllLt := (Finset.univ : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * T))).powerset.filter
      (fun A => A.card < t)
    let Arcs := AllLt.filter (fun A => isCircularArc (A.image siteTimeBox))
    let Canon := (Finset.univ : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * T))).powerset.filter
      (fun A => A.card < t ∧ isCircularArc (A.image siteTimeBox) ∧
        (⟨0, NeZero.pos T⟩ : Fin T) ∈ A.image siteTimeBox ∧
        finPredMod (⟨0, NeZero.pos T⟩ : Fin T) ∉ A.image siteTimeBox)
    -- Drop non-arcs (zero by kpCluster_eq_zero_of_not_arc)
    have hdrop : ∑ A ∈ AllLt, kpCluster supp (scaleW supp w ζ) U A =
        ∑ A ∈ Arcs, kpCluster supp (scaleW supp w ζ) U A := by
      rw [← Finset.sum_filter_add_sum_filter_not AllLt (fun A => isCircularArc (A.image siteTimeBox))]
      have hzero : ∑ A ∈ AllLt.filter (fun A => ¬ isCircularArc (A.image siteTimeBox)),
          kpCluster supp (scaleW supp w ζ) U A = 0 :=
        Finset.sum_eq_zero fun A hA => kpCluster_eq_zero_of_not_arc β hKP (Finset.mem_filter.mp hA).2
      rw [hzero, add_zero]
    rw [hdrop]
    -- Shift invariance of kpCluster under shiftSiteT s
    have hshift_kp : ∀ (s : Fin T) (A₀ : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * T))),
        kpCluster supp (scaleW supp w ζ) U (A₀.image (shiftSiteT s)) =
          kpCluster supp (scaleW supp w ζ) U A₀ := fun s A₀ => by
      symm
      refine kpCluster_eq_of_local_iso (shiftSiteT s)
        (fun x _ y _ h => (shiftSiteT s).injective h) rfl
        (shiftPolymerT s)
        (fun γ hγ => by
          rcases Finset.mem_filter.mp hγ with ⟨hγU, hγA⟩
          refine Finset.mem_filter.mpr ⟨shiftPolymerT_mem_universe s hγU, ?_⟩
          rw [shiftPolymerT_supp]
          exact Finset.image_subset_image hγA)
        (fun γ₁ _ γ₂ _ h => by
          have := congrArg (Finset.image (shiftAtomT s).symm) h
          simpa [shiftPolymerT, Finset.image_image] using this)
        (fun γ₂ hγ₂ => by
          rcases Finset.mem_filter.mp hγ₂ with ⟨hγ2U, hγ2A⟩
          let γ₁ := shiftPolymerT (⟨(T - s.val) % T, Nat.mod_lt _ (NeZero.pos T)⟩ : Fin T) γ₂
          have hshift_inv : shiftPolymerT s γ₁ = γ₂ := by
            ext p
            simp only [γ₁, shiftPolymerT, Finset.mem_image]
            constructor
            · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
              have heq : shiftAtomT s (shiftAtomT ⟨(T - s.val) % T, Nat.mod_lt _ (NeZero.pos T)⟩ r) = r := by
                rcases r with ⟨⟨a0, b0, c0, t0⟩, C⟩
                refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl
                apply Fin.ext
                simp only [shiftAtomT, shiftBoxIdxT, shiftBoxT, Equiv.prodCongr_apply, Prod.map_apply,
                  Equiv.refl_apply, Equiv.coe_fn_mk]
                have hT := NeZero.pos T; have ht0 := t0.isLt; have hs := s.isLt
                have hs0 : ((T - s.val) % T + s.val) % T = 0 := by
                  rw [Nat.mod_add_mod, show T - s.val + s.val = T by omega, Nat.mod_self]
                rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod t0.val, hs0, add_zero, Nat.mod_mod,
                  Nat.mod_eq_of_lt ht0]
              rwa [heq]
            · intro hp
              refine ⟨shiftAtomT ⟨(T - s.val) % T, Nat.mod_lt _ (NeZero.pos T)⟩ p, ⟨p, hp, rfl⟩, ?_⟩
              rcases p with ⟨⟨a0, b0, c0, t0⟩, C⟩
              refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl
              apply Fin.ext
              simp only [shiftAtomT, shiftBoxIdxT, shiftBoxT, Equiv.prodCongr_apply, Prod.map_apply,
                Equiv.refl_apply, Equiv.coe_fn_mk]
              have hT := NeZero.pos T; have ht0 := t0.isLt; have hs := s.isLt
              have hs0 : ((T - s.val) % T + s.val) % T = 0 := by
                rw [Nat.mod_add_mod, show T - s.val + s.val = T by omega, Nat.mod_self]
              rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod t0.val, hs0, add_zero, Nat.mod_mod,
                Nat.mod_eq_of_lt ht0]
          refine ⟨γ₁, Finset.mem_filter.mpr ⟨shiftPolymerT_mem_universe _ hγ2U, ?_⟩, hshift_inv⟩
          intro x hx
          have hfx : shiftSiteT s x ∈ A₀.image (shiftSiteT s) := by
            apply hγ2A
            rw [← hshift_inv, shiftPolymerT_supp]
            exact Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.mp hfx with ⟨y, hy, hyx⟩
          rwa [(shiftSiteT s).injective hyx] at hy)
        (fun γ _ => shiftPolymerT_supp s γ)
        (fun γ _ => by simp [w, shiftPolymerT_weight])
        hKP hKP (fun B _ s hs => hpath B s hs) (fun B _ s hs => hpath B s hs)
    -- Helper: shifting circular arcs preserves circular-arc property
    have hshift_arc : ∀ (s : Fin T) (I : Finset (Fin T)),
        isCircularArc (I.image (shiftBoxT s)) ↔ isCircularArc I := by
      have hsucc_shift : ∀ (s b : Fin T), finSuccMod (shiftBoxT s b) = shiftBoxT s (finSuccMod b) := by
        intro s b; apply Fin.ext
        simp only [finSuccMod, shiftBoxT, Equiv.coe_fn_mk]
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; ring
      have hpred_shift : ∀ (s b : Fin T), finPredMod (shiftBoxT s b) = shiftBoxT s (finPredMod b) := by
        intro s b
        have h1 : finSuccMod (finPredMod (shiftBoxT s b)) = shiftBoxT s b := finSuccMod_finPredMod _
        have h2 : finSuccMod (shiftBoxT s (finPredMod b)) = shiftBoxT s b := by
          rw [hsucc_shift, finSuccMod_finPredMod]
        have := congrArg finPredMod (h1.trans h2.symm)
        rwa [finPredMod_finSuccMod, finPredMod_finSuccMod] at this
      intro s I
      constructor
      · rintro ⟨hne, hcut⟩
        refine ⟨(Finset.image_nonempty.mp hne), fun I₁ I₂ hI hdisj h1 h2 => ?_⟩
        have hU : I.image (shiftBoxT s) = I₁.image (shiftBoxT s) ∪ I₂.image (shiftBoxT s) := by
          rw [hI, Finset.image_union]
        have hD : Disjoint (I₁.image (shiftBoxT s)) (I₂.image (shiftBoxT s)) :=
          disjoint_image_of_inj (shiftBoxT s).injective hdisj
        rcases hcut _ _ hU hD (h1.image _) (h2.image _) with ⟨b', hb', hsp⟩
        rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
        refine ⟨b, hb, ?_⟩
        rcases hsp with hs' | hp'
        · left; rw [hsucc_shift] at hs'
          rcases Finset.mem_image.mp hs' with ⟨c, hc, hce⟩
          rwa [(shiftBoxT s).injective hce] at hc
        · right; rw [hpred_shift] at hp'
          rcases Finset.mem_image.mp hp' with ⟨c, hc, hce⟩
          rwa [(shiftBoxT s).injective hce] at hc
      · rintro ⟨hne, hcut⟩
        refine ⟨hne.image _, fun J₁ J₂ hJ hdisj h1 h2 => ?_⟩
        let I₁ := J₁.image (shiftBoxT s).symm
        let I₂ := J₂.image (shiftBoxT s).symm
        have hU : I = I₁ ∪ I₂ := by
          have := congrArg (Finset.image (shiftBoxT s).symm) hJ
          simpa [I₁, I₂, Finset.image_union, Finset.image_image] using this
        have hD : Disjoint I₁ I₂ := disjoint_image_of_inj (shiftBoxT s).symm.injective hdisj
        rcases hcut I₁ I₂ hU hD (h1.image _) (h2.image _) with ⟨b, hb, hsp⟩
        rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
        refine ⟨b', hb', ?_⟩
        rcases hsp with hs' | hp'
        · left
          rcases Finset.mem_image.mp hs' with ⟨c', hc', hce⟩
          have heq : finSuccMod b' = c' := by
            apply (shiftBoxT s).symm.injective
            rw [hce]
            have h1_ := hsucc_shift s ((shiftBoxT s).symm b')
            rw [(shiftBoxT s).apply_symm_apply] at h1_
            exact (shiftBoxT s).symm_apply_eq.mpr h1_
          rwa [heq]
        · right
          rcases Finset.mem_image.mp hp' with ⟨c', hc', hce⟩
          have heq : finPredMod b' = c' := by
            apply (shiftBoxT s).symm.injective
            rw [hce]
            have h1_ := hpred_shift s ((shiftBoxT s).symm b')
            rw [(shiftBoxT s).apply_symm_apply] at h1_
            exact (shiftBoxT s).symm_apply_eq.mpr h1_
          rwa [heq]
    -- Biject Fin T ×ˢ Canon with Arcs via (s, A₀) ↦ A₀.image (shiftSiteT s)
    have hbij : (∑ p ∈ (Finset.univ : Finset (Fin T)) ×ˢ Canon,
        kpCluster supp (scaleW supp w ζ) U p.2) =
        ∑ A ∈ Arcs, kpCluster supp (scaleW supp w ζ) U A := by
      refine Finset.sum_nbij (fun p => p.2.image (shiftSiteT p.1)) ?_ ?_ ?_ ?_
      · intro ⟨s, A₀⟩ hp
        have hA0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        have himg_tb : (A₀.image (shiftSiteT s)).image siteTimeBox =
            (A₀.image siteTimeBox).image (shiftBoxT s) := by
          rw [Finset.image_image, Finset.image_image]; congr 1; funext x; exact siteTimeBox_shift s x
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ (shiftSiteT s).injective]; exact hA0.1
        · rw [himg_tb, hshift_arc]; exact hA0.2.1
      · intro ⟨s₁, A₁⟩ hp₁ ⟨s₂, A₂⟩ hp₂ heq
        have hA1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
        have hA2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
        -- Both s₁ and s₂ are the unique start of (A₁.image (shiftSiteT s₁)).image siteTimeBox!
        have hstart : ∀ (s : Fin T) (A₀ : Finset (SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * T))),
            (⟨0, NeZero.pos T⟩ : Fin T) ∈ A₀.image siteTimeBox →
            finPredMod (⟨0, NeZero.pos T⟩ : Fin T) ∉ A₀.image siteTimeBox →
            s ∈ (A₀.image (shiftSiteT s)).image siteTimeBox ∧
            finPredMod s ∉ (A₀.image (shiftSiteT s)).image siteTimeBox := by
          intro s A₀ h0 hnp0
          have himg_tb : (A₀.image (shiftSiteT s)).image siteTimeBox =
              (A₀.image siteTimeBox).image (shiftBoxT s) := by
            rw [Finset.image_image, Finset.image_image]; congr 1; funext x; exact siteTimeBox_shift s x
          rw [himg_tb]
          have hs0 : shiftBoxT s ⟨0, NeZero.pos T⟩ = s := by
            apply Fin.ext; simp [shiftBoxT, Nat.mod_eq_of_lt s.isLt]
          have hspred : shiftBoxT s (finPredMod ⟨0, NeZero.pos T⟩) = finPredMod s := by
            have hT := NeZero.pos T; have hs := s.isLt
            apply Fin.ext; simp only [shiftBoxT, finPredMod, Equiv.coe_fn_mk]
            rw [Nat.mod_add_mod]
            congr 1; omega
          have hsmem : s ∈ (A₀.image siteTimeBox).image (shiftBoxT s) := by
            have hm := Finset.mem_image_of_mem (shiftBoxT s) h0
            rwa [hs0] at hm
          refine ⟨hsmem, fun hmem => ?_⟩
          rcases Finset.mem_image.mp hmem with ⟨b, hb, hbe⟩
          rw [← hspred] at hbe
          exact hnp0 ((shiftBoxT s).injective hbe ▸ hb)
        have h1s := hstart s₁ A₁ hA1.2.2.1 hA1.2.2.2
        have h2s := hstart s₂ A₂ hA2.2.2.1 hA2.2.2.2
        dsimp only at heq
        rw [← heq] at h2s
        have harc1 : isCircularArc ((A₁.image (shiftSiteT s₁)).image siteTimeBox) := by
          have himg_tb : (A₁.image (shiftSiteT s₁)).image siteTimeBox =
              (A₁.image siteTimeBox).image (shiftBoxT s₁) := by
            rw [Finset.image_image, Finset.image_image]; congr 1; funext x; exact siteTimeBox_shift s₁ x
          rw [himg_tb, hshift_arc]; exact hA1.2.1
        have hcard1 : ((A₁.image (shiftSiteT s₁)).image siteTimeBox).card < t := by
          refine lt_of_le_of_lt Finset.card_image_le ?_
          rw [Finset.card_image_of_injective _ (shiftSiteT s₁).injective]; exact hA1.1
        obtain ⟨s₀, _, huniq⟩ := circularArc_unique_start htT harc1 hcard1
        have hs12 : s₁ = s₂ := (huniq s₁ h1s).trans (huniq s₂ h2s).symm
        subst hs12
        have hA12 : A₁ = A₂ := by
          have := congrArg (Finset.image (shiftSiteT s₁).symm) heq
          simpa [Finset.image_image] using this
        exact Prod.ext rfl hA12
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAlt, harcA⟩
        have hAcard : A.card < t := (Finset.mem_filter.mp hAlt).2
        have hIcard : (A.image siteTimeBox).card < t := lt_of_le_of_lt Finset.card_image_le hAcard
        obtain ⟨s, ⟨hsI, hsPred⟩, _⟩ := circularArc_unique_start htT harcA hIcard
        let A₀ := A.image (shiftSiteT s).symm
        have hA0_img : A₀.image (shiftSiteT s) = A := by simp [A₀, Finset.image_image]
        have hA0_tb : A₀.image siteTimeBox = (A.image siteTimeBox).image (shiftBoxT s).symm := by
          ext b; simp only [A₀, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨siteTimeBox x, ⟨x, hx, rfl⟩, ?_⟩
            apply (shiftBoxT s).injective
            rw [(shiftBoxT s).apply_symm_apply, ← siteTimeBox_shift, (shiftSiteT s).apply_symm_apply]
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨(shiftSiteT s).symm x, ⟨x, hx, rfl⟩, ?_⟩
            apply (shiftBoxT s).injective
            rw [(shiftBoxT s).apply_symm_apply, ← siteTimeBox_shift, (shiftSiteT s).apply_symm_apply]
        have hs0 : (shiftBoxT s).symm s = ⟨0, NeZero.pos T⟩ := by
          apply (shiftBoxT s).injective; rw [(shiftBoxT s).apply_symm_apply]
          apply Fin.ext; simp [shiftBoxT, Nat.mod_eq_of_lt s.isLt]
        have hspred : (shiftBoxT s).symm (finPredMod s) = finPredMod ⟨0, NeZero.pos T⟩ := by
          apply (shiftBoxT s).injective; rw [(shiftBoxT s).apply_symm_apply]
          have hT := NeZero.pos T; have hs := s.isLt
          apply Fin.ext; simp only [shiftBoxT, finPredMod, Equiv.coe_fn_mk]
          rw [Nat.mod_add_mod]; congr 1; omega
        have hA0_canon : A₀ ∈ Canon := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_, ?_, ?_⟩
          · rw [Finset.card_image_of_injective _ (shiftSiteT s).symm.injective]; exact hAcard
          · rw [← hshift_arc s (A₀.image siteTimeBox)]
            have : (A₀.image siteTimeBox).image (shiftBoxT s) = A.image siteTimeBox := by
              rw [hA0_tb, Finset.image_image]; simp
            rwa [this]
          · rw [hA0_tb, ← hs0]; exact Finset.mem_image_of_mem _ hsI
          · rw [hA0_tb]; intro hmem
            rcases Finset.mem_image.mp hmem with ⟨b, hb, hbe⟩
            rw [← hspred] at hbe
            exact hsPred ((shiftBoxT s).symm.injective hbe ▸ hb)
        exact ⟨(s, A₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hA0_canon⟩, hA0_img⟩
      · intro ⟨s, A₀⟩ _
        exact (hshift_kp s A₀).symm
    rw [← hbij, Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hfactor t le_rfl hKP₁ hpath₁, hfactor (2 * t) (by omega) hKP₂ hpath₂]
  -- Now biject Canon₁ with Canon₂ via A₀ ↦ A₀.image (embedSite12 t) and show equal kpCluster!
  let Canon₁ := (Finset.univ : Finset V₁).powerset.filter
    (fun A => A.card < t ∧ isCircularArc (A.image siteTimeBox) ∧
      (⟨0, NeZero.pos t⟩ : Fin t) ∈ A.image siteTimeBox ∧
      finPredMod (⟨0, NeZero.pos t⟩ : Fin t) ∉ A.image siteTimeBox)
  let Canon₂ := (Finset.univ : Finset V₂).powerset.filter
    (fun A => A.card < t ∧ isCircularArc (A.image siteTimeBox) ∧
      (⟨0, by have := NeZero.pos t; omega⟩ : Fin (2 * t)) ∈ A.image siteTimeBox ∧
      finPredMod (⟨0, by have := NeZero.pos t; omega⟩ : Fin (2 * t)) ∉ A.image siteTimeBox)
  have hcanon_sum_eq :
      (∑ A₀ ∈ Canon₁, kpCluster supp₁ (scaleW supp₁ w₁ ζ) U₁ A₀) =
      ∑ A₀ ∈ Canon₂, kpCluster supp₂ (scaleW supp₂ w₂ ζ) U₂ A₀ := by
    refine Finset.sum_nbij (fun A₀ => A₀.image (embedSite12 t)) ?_ ?_ ?_ ?_
    · intro A₀ hA0
      have hc := (Finset.mem_filter.mp hA0).2
      have hlt : ∀ x ∈ A₀, x.2.2.2.val < 3 * (t - 1) := canonicalArc1_time_lt t hc
      have htb_lt : ∀ b ∈ A₀.image siteTimeBox, b.val < t - 1 := fun b hb => by
        rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
        have := hlt x hx; dsimp only [siteTimeBox]; omega
      let embT : Fin t → Fin (2 * t) := fun b => ⟨b.val, by have := b.isLt; omega⟩
      have himg_tb : (A₀.image (embedSite12 t)).image siteTimeBox = (A₀.image siteTimeBox).image embT := by
        ext c; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨siteTimeBox x, ⟨x, hx, rfl⟩, Fin.ext rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨embedSite12 t x, ⟨x, hx, rfl⟩, Fin.ext rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (embedSite12_injective t)]; exact hc.1
      · rw [himg_tb]
        refine ⟨hc.2.1.1.image _, fun J₁ J₂ hJ hdisj h1 h2 => ?_⟩
        let I₁ := (A₀.image siteTimeBox).filter (fun b => embT b ∈ J₁)
        let I₂ := (A₀.image siteTimeBox).filter (fun b => embT b ∈ J₂)
        have hIeq : A₀.image siteTimeBox = I₁ ∪ I₂ := by
          ext b; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hb
            rcases Finset.mem_union.mp (hJ ▸ Finset.mem_image_of_mem embT hb) with h | h
            · exact Or.inl ⟨hb, h⟩
            · exact Or.inr ⟨hb, h⟩
          · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
        have hIdisj : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun _ _ h1' h2' =>
          Finset.disjoint_left.mp hdisj h1' h2'
        have hI1ne : I₁.Nonempty := by
          rcases h1 with ⟨c, hc1⟩
          rcases Finset.mem_image.mp (hJ.symm ▸ Finset.mem_union_left J₂ hc1) with ⟨b, hb, rfl⟩
          exact ⟨b, Finset.mem_filter.mpr ⟨hb, hc1⟩⟩
        have hI2ne : I₂.Nonempty := by
          rcases h2 with ⟨c, hc2⟩
          rcases Finset.mem_image.mp (hJ.symm ▸ Finset.mem_union_right J₁ hc2) with ⟨b, hb, rfl⟩
          exact ⟨b, Finset.mem_filter.mpr ⟨hb, hc2⟩⟩
        rcases hc.2.1.2 I₁ I₂ hIeq hIdisj hI1ne hI2ne with ⟨b, hb1, hs | hp⟩
        · have hbA : b ∈ A₀.image siteTimeBox := (Finset.mem_filter.mp hb1).1
          have hblt := htb_lt b hbA
          have hsucc_eq : finSuccMod (embT b) = embT (finSuccMod b) := by
            apply Fin.ext; simp only [finSuccMod, embT]
            rw [Nat.mod_eq_of_lt (by omega : b.val + 1 < 2 * t),
              Nat.mod_eq_of_lt (by omega : b.val + 1 < t)]
          exact ⟨embT b, (Finset.mem_filter.mp hb1).2, Or.inl (hsucc_eq ▸ (Finset.mem_filter.mp hs).2)⟩
        · have hbA : b ∈ A₀.image siteTimeBox := (Finset.mem_filter.mp hb1).1
          have hb_ne0 : b.val ≠ 0 := by
            intro h0
            have hbe : b = ⟨0, NeZero.pos t⟩ := Fin.ext h0
            exact hc.2.2.2 (hbe ▸ (Finset.mem_filter.mp hp).1)
          have hblt := htb_lt b hbA
          have hpred_eq : finPredMod (embT b) = embT (finPredMod b) := by
            apply Fin.ext; simp only [finPredMod, embT]
            rw [show b.val + 2 * t - 1 = (b.val - 1) + 2 * t by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : b.val - 1 < 2 * t),
              show b.val + t - 1 = (b.val - 1) + t by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : b.val - 1 < t)]
          exact ⟨embT b, (Finset.mem_filter.mp hb1).2, Or.inr (hpred_eq ▸ (Finset.mem_filter.mp hp).2)⟩
      · rw [himg_tb]
        exact Finset.mem_image.mpr ⟨⟨0, NeZero.pos t⟩, hc.2.2.1, Fin.ext rfl⟩
      · rw [himg_tb]; intro hmem
        rcases Finset.mem_image.mp hmem with ⟨b, hb, hbe⟩
        have hblt := htb_lt b hb
        have hv := congrArg Fin.val hbe
        simp only [embT, finPredMod] at hv
        rw [Nat.mod_eq_of_lt (by omega : 0 + 2 * t - 1 < 2 * t)] at hv
        omega
    · intro A₁ _ A₂ _ heq
      ext x
      have := congrArg (fun S => embedSite12 t x ∈ S) heq
      simpa [mem_image_iff_of_inj (embedSite12_injective t)] using this
    · intro A₂ hA2
      have hc2 := (Finset.mem_filter.mp hA2).2
      have hIcard2 : (A₂.image siteTimeBox).card < t := lt_of_le_of_lt Finset.card_image_le hc2.1
      have hlt2 : ∀ x ∈ A₂, x.2.2.2.val < 3 * (t - 1) := fun x hx => by
        have h := circularArc_canonical_lt (by omega : t ≤ 2 * t) hc2.2.1 hIcard2 hc2.2.2.1 hc2.2.2.2
          (siteTimeBox x) (Finset.mem_image_of_mem _ hx)
        dsimp only [siteTimeBox] at h; omega
      let A₁ : Finset V₁ := A₂.attach.image fun x =>
        (x.1.1, x.1.2.1, x.1.2.2.1, ⟨x.1.2.2.2.val, by have := hlt2 x.1 x.2; omega⟩)
      have hA1_img : A₁.image (embedSite12 t) = A₂ := by
        ext y; simp only [A₁, embedSite12, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩; exact hz
        · intro hy; exact ⟨(y.1, y.2.1, y.2.2.1, ⟨y.2.2.2.val, by have := hlt2 y hy; omega⟩),
            ⟨⟨y, hy⟩, rfl⟩, by rcases y with ⟨y0, y1, y2, y3⟩; rfl⟩
      have hA1_canon : A₁ ∈ Canon₁ := by
        let embT : Fin t → Fin (2 * t) := fun b => ⟨b.val, by have := b.isLt; omega⟩
        have himg_tb : A₂.image siteTimeBox = (A₁.image siteTimeBox).image embT := by
          rw [← hA1_img]
          ext c; simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨siteTimeBox x, ⟨x, hx, rfl⟩, Fin.ext rfl⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨embedSite12 t x, ⟨x, hx, rfl⟩, Fin.ext rfl⟩
        have htb1_lt : ∀ b ∈ A₁.image siteTimeBox, b.val < t - 1 := fun b hb => by
          rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
          have hx2 : embedSite12 t x ∈ A₂ := hA1_img ▸ Finset.mem_image_of_mem _ hx
          have := hlt2 _ hx2; dsimp only [siteTimeBox, embedSite12] at this ⊢; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_, ?_, ?_⟩
        · have := hc2.1; rw [← hA1_img, Finset.card_image_of_injective _ (embedSite12_injective t)] at this; exact this
        · refine ⟨Finset.image_nonempty.mp (himg_tb ▸ hc2.2.1.1), fun I₁ I₂ hI hdisj h1 h2 => ?_⟩
          have hU : A₂.image siteTimeBox = I₁.image embT ∪ I₂.image embT := by
            rw [himg_tb, hI, Finset.image_union]
          have hD : Disjoint (I₁.image embT) (I₂.image embT) :=
            disjoint_image_of_inj (f := embT) (fun x y h => Fin.ext (by simpa [embT] using congrArg Fin.val h)) hdisj
          rcases hc2.2.1.2 _ _ hU hD (h1.image _) (h2.image _) with ⟨c, hc1, hs | hp⟩
          · rcases Finset.mem_image.mp hc1 with ⟨b, hb1, rfl⟩
            have hblt := htb1_lt b (hI.symm ▸ Finset.mem_union_left I₂ hb1)
            have hsucc_eq : finSuccMod (embT b) = embT (finSuccMod b) := by
              apply Fin.ext; simp only [finSuccMod, embT]
              rw [Nat.mod_eq_of_lt (by omega : b.val + 1 < 2 * t), Nat.mod_eq_of_lt (by omega : b.val + 1 < t)]
            rw [hsucc_eq] at hs
            rcases Finset.mem_image.mp hs with ⟨b', hb2, hbe⟩
            have hbb' : b' = finSuccMod b := Fin.ext (by simpa [embT] using congrArg Fin.val hbe)
            exact ⟨b, hb1, Or.inl (hbb' ▸ hb2)⟩
          · rcases Finset.mem_image.mp hc1 with ⟨b, hb1, rfl⟩
            have hb_ne0 : b.val ≠ 0 := by
              intro h0
              have hbe : embT b = ⟨0, by have := NeZero.pos t; omega⟩ := Fin.ext h0
              exact hc2.2.2.2 (hbe ▸ hU.symm ▸ Finset.mem_union_right _ hp)
            have hblt := htb1_lt b (hI.symm ▸ Finset.mem_union_left I₂ hb1)
            have hpred_eq : finPredMod (embT b) = embT (finPredMod b) := by
              apply Fin.ext; simp only [finPredMod, embT]
              rw [show b.val + 2 * t - 1 = (b.val - 1) + 2 * t by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : b.val - 1 < 2 * t),
                show b.val + t - 1 = (b.val - 1) + t by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : b.val - 1 < t)]
            rw [hpred_eq] at hp
            rcases Finset.mem_image.mp hp with ⟨b', hb2, hbe⟩
            have hbb' : b' = finPredMod b := Fin.ext (by simpa [embT] using congrArg Fin.val hbe)
            exact ⟨b, hb1, Or.inr (hbb' ▸ hb2)⟩
        · rcases Finset.mem_image.mp (himg_tb ▸ hc2.2.2.1) with ⟨b, hb, hbe⟩
          have : b = ⟨0, NeZero.pos t⟩ := Fin.ext (by simpa [embT] using congrArg Fin.val hbe)
          rwa [← this]
        · intro hmem
          have hblt := htb1_lt _ hmem
          simp only [finPredMod] at hblt
          rw [Nat.mod_eq_of_lt (by omega : 0 + t - 1 < t)] at hblt
          omega
      exact ⟨A₁, hA1_canon, hA1_img⟩
    · -- Prove kpCluster₁(A₀) = kpCluster₂(A₀.image embedSite12) via kpCluster_eq_of_local_iso!
      intro A₀ hA0
      have hc := (Finset.mem_filter.mp hA0).2
      have hlt : ∀ x ∈ A₀, x.2.2.2.val < 3 * (t - 1) := canonicalArc1_time_lt t hc
      let ψ : MayerPolymer (3 * t) (3 * t) (3 * t) t → MayerPolymer (3 * t) (3 * t) (3 * t) (2 * t) :=
        fun γ => γ.image fun p => (embedBoxIdx12 t p.1, p.2)
      have hψ_supp : ∀ γ ∈ inside supp₁ U₁ A₀, supp₂ (ψ γ) = (supp₁ γ).image (embedSite12 t) := fun γ hγ => by
        have hγA : supp₁ γ ⊆ A₀ := (Finset.mem_filter.mp hγ).2
        ext y
        simp only [supp₂, supp₁, ψ, mayerSupp, atomSupp, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, r, hr, rfl⟩
          have hx_lt := hlt _ (hγA (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩))
          refine ⟨embedBoxSite p.1 r, ⟨p, hp, r, hr, rfl⟩, ?_⟩
          simp only [embedSite12, embedBoxSite, embedBoxIdx12, Prod.mk.injEq, true_and]
          exact embedBoxCoord_embed12 t ht p.1.2.2.2 r.2.2.2 hx_lt
        · rintro ⟨_, ⟨p, hp, r, hr, rfl⟩, rfl⟩
          have hx_lt := hlt _ (hγA (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩))
          refine ⟨(embedBoxIdx12 t p.1, p.2), ⟨p, hp, rfl⟩, r, hr, ?_⟩
          simp only [embedSite12, embedBoxSite, embedBoxIdx12, Prod.mk.injEq, true_and]
          exact (embedBoxCoord_embed12 t ht p.1.2.2.2 r.2.2.2 hx_lt).symm
      have hψ_inj_atom : Function.Injective (fun p : BoxAtom (3 * t) (3 * t) (3 * t) t =>
          (embedBoxIdx12 t p.1, p.2)) := fun p₁ p₂ h => by
        simp only [Prod.mk.injEq] at h
        rcases p₁ with ⟨⟨a1, b1, c1, t1⟩, C1⟩; rcases p₂ with ⟨⟨a2, b2, c2, t2⟩, C2⟩
        simp only [embedBoxIdx12, Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.1 (Prod.ext h.1.2.1 (Prod.ext h.1.2.2.1 (embedBoxT12_injective t h.1.2.2.2)))) h.2
      refine kpCluster_eq_of_local_iso (embedSite12 t)
        (fun x _ y _ h => embedSite12_injective t h) rfl ψ ?_ ?_ ?_ hψ_supp ?_ hKP₁ hKP₂
        (fun B _ s hs => hpath₁ B s hs) (fun B _ s hs => hpath₂ B s hs)
      · intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγU, hγA⟩
        rcases Finset.mem_filter.mp hγU with ⟨_, hdisj, hne, hconn⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hne.image _, ?_⟩, ?_⟩
        · intro q₁ h1 q₂ h2 hB hne'
          rcases Finset.mem_image.mp h1 with ⟨p₁, hp₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨p₂, hp₂, rfl⟩
          have hB' : p₁.1 = p₂.1 := by
            rcases p₁ with ⟨⟨a1, b1, c1, t1⟩, C1⟩; rcases p₂ with ⟨⟨a2, b2, c2, t2⟩, C2⟩
            simp only [embedBoxIdx12, Prod.mk.injEq] at hB
            exact Prod.ext hB.1 (Prod.ext hB.2.1 (Prod.ext hB.2.2.1 (embedBoxT12_injective t hB.2.2.2)))
          exact hdisj p₁ hp₁ p₂ hp₂ hB' (fun h => hne' (h ▸ rfl))
        · intro δ₁ δ₂ hU h1 h2 hdisj'
          let γ₁ := γ.filter fun p => (embedBoxIdx12 t p.1, p.2) ∈ δ₁
          let γ₂ := γ.filter fun p => (embedBoxIdx12 t p.1, p.2) ∈ δ₂
          have hγeq : γ = γ₁ ∪ γ₂ := by
            ext p; simp only [γ₁, γ₂, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hp
              have hm : (embedBoxIdx12 t p.1, p.2) ∈ ψ γ := Finset.mem_image_of_mem _ hp
              rw [hU] at hm
              rcases Finset.mem_union.mp hm with h | h
              · exact Or.inl ⟨hp, h⟩
              · exact Or.inr ⟨hp, h⟩
            · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
          have h1ne : γ₁.Nonempty := by
            rcases h1 with ⟨q, hq⟩
            rcases Finset.mem_image.mp (hU.symm ▸ Finset.mem_union_left δ₂ hq) with ⟨p, hp, rfl⟩
            exact ⟨p, Finset.mem_filter.mpr ⟨hp, hq⟩⟩
          have h2ne : γ₂.Nonempty := by
            rcases h2 with ⟨q, hq⟩
            rcases Finset.mem_image.mp (hU.symm ▸ Finset.mem_union_right δ₁ hq) with ⟨p, hp, rfl⟩
            exact ⟨p, Finset.mem_filter.mpr ⟨hp, hq⟩⟩
          refine hconn γ₁ γ₂ hγeq h1ne h2ne ?_
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_biUnion.mp hx1 with ⟨p₁, hp₁, hxp1⟩
          rcases Finset.mem_biUnion.mp hx2 with ⟨p₂, hp₂, hxp2⟩
          rcases Finset.mem_image.mp hxp1 with ⟨r₁, hr₁, rfl⟩
          rcases Finset.mem_image.mp hxp2 with ⟨r₂, hr₂, hx21⟩
          have hx_lt := hlt _ (hγA (Finset.mem_biUnion.mpr ⟨p₁, (Finset.mem_filter.mp hp₁).1,
            Finset.mem_image.mpr ⟨r₁, hr₁, rfl⟩⟩))
          have hy1 : embedSite12 t (embedBoxSite p₁.1 r₁) ∈ δ₁.biUnion atomSupp := by
            refine Finset.mem_biUnion.mpr ⟨(embedBoxIdx12 t p₁.1, p₁.2), (Finset.mem_filter.mp hp₁).2,
              Finset.mem_image.mpr ⟨r₁, hr₁, ?_⟩⟩
            simp only [embedSite12, embedBoxSite, embedBoxIdx12, Prod.mk.injEq, true_and]
            exact (embedBoxCoord_embed12 t ht p₁.1.2.2.2 r₁.2.2.2 hx_lt).symm
          have hy2 : embedSite12 t (embedBoxSite p₁.1 r₁) ∈ δ₂.biUnion atomSupp := by
            rw [← hx21]
            refine Finset.mem_biUnion.mpr ⟨(embedBoxIdx12 t p₂.1, p₂.2), (Finset.mem_filter.mp hp₂).2,
              Finset.mem_image.mpr ⟨r₂, hr₂, ?_⟩⟩
            simp only [embedSite12, embedBoxSite, embedBoxIdx12, Prod.mk.injEq, true_and]
            exact (embedBoxCoord_embed12 t ht p₂.1.2.2.2 r₂.2.2.2
              (by have h := congrArg (fun z => z.2.2.2.val) hx21; dsimp only [embedBoxSite] at h; rw [h]; exact hx_lt)).symm
          exact Finset.disjoint_left.mp hdisj' hy1 hy2
        · rw [hψ_supp γ hγ]; exact Finset.image_subset_image hγA
      · intro γ₁ _ γ₂ _ h
        ext p
        have := congrArg (fun S => (embedBoxIdx12 t p.1, p.2) ∈ S) h
        simpa [ψ, mem_image_iff_of_inj hψ_inj_atom] using this
      · -- Surjectivity of ψ on inside U₂ (A₀.image embedSite12)
        intro γ₂ hγ₂
        rcases Finset.mem_filter.mp hγ₂ with ⟨hγ2U, hγ2A⟩
        -- Every atom q = (B₂, C) ∈ γ₂ has B₂.2.2.2 ∈ {0, ..., t-2, 2*t-1}, so it has a unique preimage B₁!
        have hq_range : ∀ q ∈ γ₂, q.1.2.2.2.val < t - 1 ∨ q.1.2.2.2.val = 2 * t - 1 := fun q hq => by
          rcases q.2.2.2 with ⟨r, hr⟩
          have hx2 : embedBoxSite q.1 r ∈ A₀.image (embedSite12 t) :=
            hγ2A (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩)
          rcases Finset.mem_image.mp hx2 with ⟨x, hx0, hxe⟩
          have hx_lt := hlt x hx0
          have hval : (embedBoxCoord q.1.2.2.2 r.2.2.2).val < 3 * (t - 1) := by
            have := congrArg (fun z => z.2.2.2.val) hxe
            simpa [embedSite12, embedBoxSite] using this ▸ hx_lt
          rcases siteTimeBox_embedBoxSite q.1 r with ht0 | ht1
          · left
            have h0 : (siteTimeBox (embedBoxSite q.1 r)).val < t - 1 := by
              simp only [siteTimeBox, embedBoxSite]; omega
            rw [ht0] at h0; exact h0
          · have h1 : (finSuccMod q.1.2.2.2).val < t - 1 := by
              rw [← ht1]; simp only [siteTimeBox, embedBoxSite]; omega
            simp only [finSuccMod] at h1
            have hqlt := q.1.2.2.2.isLt
            by_cases hlast : q.1.2.2.2.val + 1 = 2 * t
            · right; omega
            · rw [Nat.mod_eq_of_lt (by omega : q.1.2.2.2.val + 1 < 2 * t)] at h1
              left; omega
        let preB : { q : BoxAtom (3 * t) (3 * t) (3 * t) (2 * t) // q ∈ γ₂ } →
            BoxAtom (3 * t) (3 * t) (3 * t) t := fun ⟨q, hq⟩ =>
          let b₁ : Fin t :=
            if h : q.1.2.2.2.val < t - 1 then ⟨q.1.2.2.2.val, by omega⟩
            else ⟨t - 1, by omega⟩
          ((q.1.1, q.1.2.1, q.1.2.2.1, b₁), q.2)
        have hpre_eq : ∀ q : { q // q ∈ γ₂ }, (embedBoxIdx12 t (preB q).1, (preB q).2) = q.1 := by
          intro ⟨q, hq⟩
          refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl
          apply Fin.ext
          rcases hq_range q hq with hlt_q | hlast_q
          · simp only [preB, embedBoxIdx12, embedBoxT12, hlt_q, ↓reduceDIte]
            simp only [show ¬(q.1.2.2.2.val + 1 = t) by omega, ↓reduceIte]
          · simp only [preB, embedBoxIdx12, embedBoxT12, show ¬(q.1.2.2.2.val < t - 1) by omega, ↓reduceDIte]
            simp only [show t - 1 + 1 = t by omega, ↓reduceIte]; omega
        let γ₁ : MayerPolymer (3 * t) (3 * t) (3 * t) t := γ₂.attach.image preB
        have hψγ₁ : ψ γ₁ = γ₂ := by
          ext q
          simp only [ψ, γ₁, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨_, ⟨⟨r, hr⟩, rfl⟩, rfl⟩; rw [hpre_eq ⟨r, hr⟩]; exact hr
          · intro hq; exact ⟨preB ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, hpre_eq ⟨q, hq⟩⟩
        -- Verify γ₁ ∈ inside U₁ A₀!
        have hγ₁_supp : supp₁ γ₁ ⊆ A₀ := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
          rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, _, rfl⟩
          rcases Finset.mem_image.mp hxp with ⟨r, hr, rfl⟩
          have hy2 : embedBoxSite q.1 r ∈ A₀.image (embedSite12 t) :=
            hγ2A (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩)
          rcases Finset.mem_image.mp hy2 with ⟨y, hy0, hye⟩
          have hy_lt := hlt y hy0
          -- Show embedSite12 t (embedBoxSite (preB ⟨q, hq⟩).1 r) = embedBoxSite q.1 r!
          have heq_site : embedSite12 t (embedBoxSite (preB ⟨q, hq⟩).1 r) = embedBoxSite q.1 r := by
            have h1_ := hpre_eq ⟨q, hq⟩
            have hB2 : embedBoxIdx12 t (preB ⟨q, hq⟩).1 = q.1 := congrArg Prod.fst h1_
            rw [← hB2]
            simp only [embedSite12, embedBoxSite, embedBoxIdx12, Prod.mk.injEq, true_and]
            -- Check that (embedBoxCoord b₁ r₃).val < 3 * (t - 1) follows from (embedBoxCoord q₃ r₃).val < 3*(t-1)
            have hq3_lt : (embedBoxCoord q.1.2.2.2 r.2.2.2).val < 3 * (t - 1) := by
              have := congrArg (fun z => z.2.2.2.val) hye
              simpa [embedSite12, embedBoxSite] using this ▸ hy_lt
            have hb1_lt : (embedBoxCoord (preB ⟨q, hq⟩).1.2.2.2 r.2.2.2).val < 3 * (t - 1) := by
              rcases hq_range q hq with hlt_q | hlast_q
              · simp only [preB, hlt_q, ↓reduceDIte, embedBoxCoord] at hq3_lt ⊢
                have hrlt := r.2.2.2.isLt
                rw [Nat.mod_eq_of_lt (by omega : 3 * q.1.2.2.2.val + r.2.2.2.val < 3 * (2 * t))] at hq3_lt
                rw [Nat.mod_eq_of_lt (by omega : 3 * q.1.2.2.2.val + r.2.2.2.val < 3 * t)]
                exact hq3_lt
              · simp only [preB, show ¬(q.1.2.2.2.val < t - 1) by omega, ↓reduceDIte, embedBoxCoord] at hq3_lt ⊢
                have hr3 : r.2.2.2.val = 3 := by
                  by_contra hne; have hrlt := r.2.2.2.isLt
                  rw [Nat.mod_eq_of_lt (by omega : 3 * q.1.2.2.2.val + r.2.2.2.val < 3 * (2 * t))] at hq3_lt
                  omega
                rw [hr3, show 3 * (t - 1) + 3 = 3 * t by omega, Nat.mod_self]
                omega
            exact embedBoxCoord_embed12 t ht (preB ⟨q, hq⟩).1.2.2.2 r.2.2.2 hb1_lt
          have hxy : embedBoxSite (preB ⟨q, hq⟩).1 r = y := embedSite12_injective t (heq_site.trans hye.symm)
          rwa [hxy]
        have hγ₁U : γ₁ ∈ U₁ := by
          rcases Finset.mem_filter.mp hγ2U with ⟨_, hdisj2, hne2, hconn2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro p₁ hp₁ p₂ hp₂ hB hne'
            have h1 : (embedBoxIdx12 t p₁.1, p₁.2) ∈ γ₂ := hψγ₁ ▸ Finset.mem_image_of_mem _ hp₁
            have h2 : (embedBoxIdx12 t p₂.1, p₂.2) ∈ γ₂ := hψγ₁ ▸ Finset.mem_image_of_mem _ hp₂
            exact hdisj2 _ h1 _ h2 (by rw [hB]) (fun h => hne' (hψ_inj_atom h))
          · rcases hne2 with ⟨q, hq⟩
            exact ⟨preB ⟨q, hq⟩, Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩⟩
          · intro δ₁ δ₂ hU h1 h2 hdisj'
            refine hconn2 (ψ δ₁) (ψ δ₂)
              (by rw [← hψγ₁, hU]; dsimp only [ψ]; exact Finset.image_union δ₁ δ₂)
              (h1.image _) (h2.image _) ?_
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            rcases Finset.mem_biUnion.mp hy1 with ⟨q₁, hq₁, hyq1⟩
            rcases Finset.mem_biUnion.mp hy2 with ⟨q₂, hq₂, hyq2⟩
            rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
            rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
            rcases Finset.mem_image.mp hyq1 with ⟨r₁, hr₁, rfl⟩
            rcases Finset.mem_image.mp hyq2 with ⟨r₂, hr₂, hy21⟩
            have hx1_lt := hlt _ (hγ₁_supp (Finset.mem_biUnion.mpr ⟨p₁, hU.symm ▸ Finset.mem_union_left δ₂ hp₁,
              Finset.mem_image.mpr ⟨r₁, hr₁, rfl⟩⟩))
            have hx2_lt := hlt _ (hγ₁_supp (Finset.mem_biUnion.mpr ⟨p₂, hU.symm ▸ Finset.mem_union_right δ₁ hp₂,
              Finset.mem_image.mpr ⟨r₂, hr₂, rfl⟩⟩))
            have he1 : embedSite12 t (embedBoxSite p₁.1 r₁) = embedBoxSite (embedBoxIdx12 t p₁.1) r₁ := by
              simp only [embedSite12, embedBoxSite, embedBoxIdx12, Prod.mk.injEq, true_and]
              exact embedBoxCoord_embed12 t ht p₁.1.2.2.2 r₁.2.2.2 hx1_lt
            have he2 : embedSite12 t (embedBoxSite p₂.1 r₂) = embedBoxSite (embedBoxIdx12 t p₂.1) r₂ := by
              simp only [embedSite12, embedBoxSite, embedBoxIdx12, Prod.mk.injEq, true_and]
              exact embedBoxCoord_embed12 t ht p₂.1.2.2.2 r₂.2.2.2 hx2_lt
            have hx12 : embedBoxSite p₁.1 r₁ = embedBoxSite p₂.1 r₂ :=
              embedSite12_injective t (he1.trans (hy21.symm.trans he2.symm))
            exact Finset.disjoint_left.mp hdisj'
              (Finset.mem_biUnion.mpr ⟨p₁, hp₁, Finset.mem_image.mpr ⟨r₁, hr₁, rfl⟩⟩)
              (Finset.mem_biUnion.mpr ⟨p₂, hp₂, Finset.mem_image.mpr ⟨r₂, hr₂, hx12.symm⟩⟩)
        exact ⟨γ₁, Finset.mem_filter.mpr ⟨hγ₁U, hγ₁_supp⟩, hψγ₁⟩
      · intro γ hγ
        have hγA : supp₁ γ ⊆ A₀ := (Finset.mem_filter.mp hγ).2
        simp only [w₁, w₂, ψ]
        congr 1
        exact mayerWeight_embed12 t ht β γ (fun x hx => hlt x (hγA hx))
  rw [hcanon_sum_eq]
  push_cast; ring

end SubWrappingMobiusMatch

/-! ## 5. Concrete `Stride3PolymerRep` & Literal 4D Wilson `SU(2)` Bridge at `β = 51/50` -/

section ConcreteWilson102Bridge

/-- **Concrete Stride-3 `L = 4` Polymer Representation Builder (`concreteStride3PolymerRep`)**:
Instantiates `Stride3PolymerRep` directly from the literal Mayer polymer gas
`(mayerUniverse, mayerSupp, mayerWeight, Z_bulk)` with **ZERO** structural axioms — requiring
**ONLY** the two vertex-typed contraction bounds (`hcontract₁`, `hcontract₂`) on the concrete
Mayer weights `mayerWeight β`. -/
def concreteStride3PolymerRep (β c4 c3 c2 a_kp ρ_max : ℝ) (t : ℕ) [NeZero t] (ht : 2 ≤ t)
    (hcontract₁ :
      haveI : NeZero (3 * t) := ⟨by have := NeZero.ne t; omega⟩
      ∀ x : SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * t),
        ∑ γ ∈ (mayerUniverse (3 * t) (3 * t) (3 * t) t).filter (fun γ => x ∈ mayerSupp γ),
          ‖(mayerWeight β γ : ℂ)‖ *
            Real.exp (∑ y ∈ mayerSupp γ, (typedCredit c4 c3 c2 (torusVertType y) + a_kp)) ≤
          ρ_max * (Real.exp (typedCredit c4 c3 c2 (torusVertType x)) - 1))
    (hcontract₂ :
      haveI : NeZero (3 * t) := ⟨by have := NeZero.ne t; omega⟩
      haveI : NeZero (2 * t) := ⟨by have := NeZero.ne t; omega⟩
      ∀ x : SiteRect (3 * (3 * t)) (3 * (3 * t)) (3 * (3 * t)) (3 * (2 * t)),
        ∑ γ ∈ (mayerUniverse (3 * t) (3 * t) (3 * t) (2 * t)).filter (fun γ => x ∈ mayerSupp γ),
          ‖(mayerWeight β γ : ℂ)‖ *
            Real.exp (∑ y ∈ mayerSupp γ, (typedCredit c4 c3 c2 (torusVertType y) + a_kp)) ≤
          ρ_max * (Real.exp (typedCredit c4 c3 c2 (torusVertType x)) - 1)) :
    Stride3PolymerRep β c4 c3 c2 a_kp ρ_max t :=
  have : NeZero (3 * t) := ⟨by have := NeZero.ne t; omega⟩
  have : NeZero (2 * t) := ⟨by have := NeZero.ne t; omega⟩
  { Γ₁ := MayerPolymer (3 * t) (3 * t) (3 * t) t
    Γ₂ := MayerPolymer (3 * t) (3 * t) (3 * t) (2 * t)
    supp₁ := mayerSupp
    supp₂ := mayerSupp
    U₁ := mayerUniverse (3 * t) (3 * t) (3 * t) t
    U₂ := mayerUniverse (3 * t) (3 * t) (3 * t) (2 * t)
    w₁ := mayerWeight β
    w₂ := mayerWeight β
    Z_bulk := Z_bulk β
    Z_bulk_pos := Z_bulk_pos β
    hne₁ := mayer_hne (3 * t) (3 * t) (3 * t) t
    hne₂ := mayer_hne (3 * t) (3 * t) (3 * t) (2 * t)
    hZ₁ := mayer_hZ (3 * t) (3 * t) (3 * t) t (by omega) (by omega) (by omega) ht β
    hZ₂ := mayer_hZ (3 * t) (3 * t) (3 * t) (2 * t) (by omega) (by omega) (by omega) (by omega) β
    hcontract₁ := hcontract₁
    hcontract₂ := hcontract₂
    hmatch := mayer_hmatch t ht β }

/-- **Main Concrete 4D Wilson `SU(2)` Transfer-Gap Theorem at `β = 51/50 = 1.02`
(`wilson_102_transferGap_of_mayer_contraction`)**:
Discharges EVERY geometric, Haar-integration, Fubini, cumulant-factorization, and 2-to-1
sub-wrapping Möbius cluster identity unconditionally inside Lean 4's kernel, reducing the
literal 4D Wilson `SU(2)` volume-uniform `TransferGap` and `SelectedSectorGap` at `β = 51/50`
to the **SINGLE** concrete vertex-typed contraction inequality on `mayerWeight (51/50)`. -/
theorem wilson_102_transferGap_of_mayer_contraction
    {ρ_max : ℝ} (hρ : ρ_max ≤ 1)
    (hcontract₁ :
      haveI : NeZero (3 * certBoxScale102) := ⟨by unfold certBoxScale102; omega⟩
      ∀ x : SiteRect (3 * (3 * certBoxScale102)) (3 * (3 * certBoxScale102))
          (3 * (3 * certBoxScale102)) (3 * certBoxScale102),
        ∑ γ ∈ (mayerUniverse (3 * certBoxScale102) (3 * certBoxScale102)
            (3 * certBoxScale102) certBoxScale102).filter (fun γ => x ∈ mayerSupp γ),
          ‖(mayerWeight (51 / 50) γ : ℂ)‖ *
            Real.exp (∑ y ∈ mayerSupp γ, (typedCredit certC4 certC3 certC2 (torusVertType y) + certAKP)) ≤
          ρ_max * (Real.exp (typedCredit certC4 certC3 certC2 (torusVertType x)) - 1))
    (hcontract₂ :
      haveI : NeZero (3 * certBoxScale102) := ⟨by unfold certBoxScale102; omega⟩
      haveI : NeZero (2 * certBoxScale102) := ⟨by unfold certBoxScale102; omega⟩
      ∀ x : SiteRect (3 * (3 * certBoxScale102)) (3 * (3 * certBoxScale102))
          (3 * (3 * certBoxScale102)) (3 * (2 * certBoxScale102)),
        ∑ γ ∈ (mayerUniverse (3 * certBoxScale102) (3 * certBoxScale102)
            (3 * certBoxScale102) (2 * certBoxScale102)).filter (fun γ => x ∈ mayerSupp γ),
          ‖(mayerWeight (51 / 50) γ : ℂ)‖ *
            Real.exp (∑ y ∈ mayerSupp γ, (typedCredit certC4 certC3 certC2 (torusVertType y) + certAKP)) ≤
          ρ_max * (Real.exp (typedCredit certC4 certC3 certC2 (torusVertType x)) - 1)) :
    rectDefect (3 * certBoxScale102) (51 / 50) ≤ 1 / 1000 ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      TransferGap (wilsonPhysTransfer n n n (51 / 50)) (wilsonPhysVac n n n (51 / 50))
        (wilsonTopEig n n n (51 / 50)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      SelectedSectorGap (wilsonPhysTransfer n n n (51 / 50)) (fluxSector n n n e)
        (wilsonTopEig n n n (51 / 50)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) :=
  wilson_102_transferGap_of_stride3_rep hρ
    (concreteStride3PolymerRep (51 / 50) certC4 certC3 certC2 certAKP ρ_max certBoxScale102
      (by unfold certBoxScale102; omega) hcontract₁ hcontract₂)

end ConcreteWilson102Bridge

end SU2Separation
