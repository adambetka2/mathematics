module

public import ym_mass_gap.scale_anomaly.landau_shield
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exact Four-Dimensional Infinite-Temperature Bulk Heat-Capacity Cancellation

On the symmetric periodic 4-torus `(2n)⁴` (`n ≥ 2`), the raw total energy variance
`VarianceShield.energyVar A ν (rung (k + 1)) 0` scales extensively as `(6 * rung k)⁴ ∝ 81ᵏ`,
forcing `VarianceShield.reading_slope_of_real_var` to blow up as `O(9ᵏ)` even at zero coupling `b = 0`.

Here we prove unconditionally for **every** compact topological group `G`, **every** probability
measure `ν` on `G`, **every** plaquette-and-link action `A : Torus.Action G`, and **every**
symmetric torus half-side `n ≥ 2` (`2n ≥ 4`):

1. **`energyMean_at_zero_exact_volume_law` & `energyVar_at_zero_exact_volume_law`**:
   There exist lattice-size-independent constants `localHaarSiteMean A ν` and `localHaarVar A ν`
   (defined on a single `4⁴ × 4` reference link patch) such that for **every** `n ≥ 2`:
   ```
     energyMean A ν n 0 = ((2 * n : ℕ) : ℝ) ^ 4 * localHaarSiteMean A ν
     energyVar  A ν n 0 = ((2 * n : ℕ) : ℝ) ^ 4 * localHaarVar A ν
   ```
2. **`scaleHeatDefect_at_zero_eq_zero`**:
   For **every** rung `k : ℕ`,
   ```
     scaleHeatDefect A ν k 0 = 81 * energyVar A ν (rung k) 0 - energyVar A ν (rung (k + 1)) 0 = 0
   ```
   identically! Thus `scaleHeatDefect` cancels the `O(81ᵏ)` four-dimensional Haar heat capacity to
   **exact zero** across all triadic scales `k ∈ ℕ`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Classical
open MeasureTheory Set Real Topology Filter Finset BigOperators
open YMMassGap.Torus YMMassGap.MasterAssembly.VarianceShield

namespace YMMassGap.ScaleAnomaly

/-! ## 1. Product-Measure Reindexing, Marginal Projection, & Disjoint-Support Independence -/

section ProductMeasureLemmas

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsProbabilityMeasure ν]

omit [CompactSpace G] [BorelSpace G] in
/-- Reindexing coordinates by `φ : I₁ ≃ I₂` preserves expectations under `links ν`. -/
theorem links_integral_equiv {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂]
    (φ : I₁ ≃ I₂) (F : (I₂ → G) → ℝ) :
    (∫ U : I₁ → G, F (fun i => U (φ.symm i)) ∂links ν I₁) =
      ∫ W : I₂ → G, F W ∂links ν I₂ := by
  have hmp := measurePreserving_arrowCongr' (fun _ : I₁ => ν) (fun _ : I₂ => ν)
    φ (MeasurableEquiv.refl G) fun _ => MeasurePreserving.id ν
  exact hmp.integral_comp' F

omit [CompactSpace G] [BorelSpace G] in
private lemma prob_integral_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    (∫ _x : α, c ∂μ) = c := by
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma integrable_and_integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    have ha : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))
    exact ⟨ha.add hs_int, by rw [integral_add ha hs_int, hs_eq]⟩

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (integrable_and_integral_finset_sum_real s hf).2

omit [CompactSpace G] [BorelSpace G] in
/-- **Product-Measure Marginal Invariance Under Any Index Embedding**:
For any injection `emb : J ↪ I` between finite index types and any observable `F : (J → G) → ℝ`,
pulling back `F` along `fun U => U ∘ emb` under `links ν I` has the exact same expectation as `F`
under `links ν J` (completely independent of the ambient index set `I`). -/
theorem links_integral_comp_emb {J I : Type} [Fintype J] [Fintype I]
    (emb : J ↪ I) (F : (J → G) → ℝ) :
    (∫ U : I → G, F (fun j => U (emb j)) ∂links ν I) = ∫ V : J → G, F V ∂links ν J := by
  let p : I → Prop := fun i => i ∈ Set.range emb
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => G) p
  have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : I => ν) p
  let eRange : J ≃ {i : I // p i} := Equiv.ofInjective emb emb.injective
  let proj : ({i : I // p i} → G) → (J → G) := fun u j => u (eRange.symm.symm j)
  have h1 :
      (∫ U : I → G, F (fun j => U (emb j)) ∂links ν I) =
        ∫ U : I → G, (fun q : ({i : I // p i} → G) × ({i : I // ¬ p i} → G) =>
          F (proj q.1) * (1 : ℝ)) (eSplit U) ∂(Measure.pi fun _ : I => ν) := by
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [proj, eRange, eSplit, Equiv.symm_symm]
    rw [mul_one]
    congr 1
  rw [h1, hmp1.integral_comp' (fun q => F (proj q.1) * (1 : ℝ))]
  refine Eq.trans (integral_prod_mul (L := ℝ) (fun u => F (proj u)) (fun _ => (1 : ℝ))) ?_
  rw [prob_integral_const _ (1 : ℝ), mul_one]
  have h2 := (measurePreserving_arrowCongr' (fun _ : {i : I // p i} => ν) (fun _ : J => ν)
    eRange.symm (MeasurableEquiv.refl G) fun _ => MeasurePreserving.id ν).integral_comp' F
  convert h2 using 2
  · congr 1
    exact Subsingleton.elim _ _
  · rfl

omit [CompactSpace G] [BorelSpace G] in
/-- **Disjoint-Support Independence Under `links ν I`**:
If `f₀` depends only on coordinates satisfying `p : I → Prop` and `g₀` depends only on coordinates
satisfying `¬ p`, then `∫ f₀(U|_p) * g₀(U|_{¬p}) = (∫ f₀(U|_p)) * (∫ g₀(U|_{¬p}))`. -/
theorem links_integral_mul_disjoint {I : Type} [Fintype I] (p : I → Prop)
    (f₀ : ({i : I // p i} → G) → ℝ) (g₀ : ({i : I // ¬ p i} → G) → ℝ) :
    (∫ U : I → G, f₀ (fun i => U i.1) * g₀ (fun i => U i.1) ∂links ν I) =
      (∫ U : I → G, f₀ (fun i => U i.1) ∂links ν I) *
        (∫ U : I → G, g₀ (fun i => U i.1) ∂links ν I) := by
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => G) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : I => ν) p
  have h1 : (∫ U : I → G, f₀ (fun i => U i.1) * g₀ (fun i => U i.1) ∂links ν I) =
      (∫ u, f₀ u ∂Measure.pi fun _ : {i : I // p i} => ν) *
        (∫ w, g₀ w ∂Measure.pi fun _ : {i : I // ¬ p i} => ν) := by
    have heq : (∫ U : I → G, f₀ (fun i => U i.1) * g₀ (fun i => U i.1) ∂links ν I) =
        ∫ U : I → G, (fun q : ({i : I // p i} → G) × ({i : I // ¬ p i} → G) =>
          f₀ q.1 * g₀ q.2) (eSplit U) ∂(Measure.pi fun _ : I => ν) := rfl
    rw [heq, hmp.integral_comp' (fun q => f₀ q.1 * g₀ q.2)]
    exact integral_prod_mul f₀ g₀
  have h2 : (∫ U : I → G, f₀ (fun i => U i.1) ∂links ν I) =
      ∫ u, f₀ u ∂Measure.pi fun _ : {i : I // p i} => ν := by
    have heq : (∫ U : I → G, f₀ (fun i => U i.1) ∂links ν I) =
        ∫ U : I → G, (fun q : ({i : I // p i} → G) × ({i : I // ¬ p i} → G) =>
          f₀ q.1 * (1 : ℝ)) (eSplit U) ∂(Measure.pi fun _ : I => ν) := by
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      simp [eSplit]
    rw [heq, hmp.integral_comp' (fun q => f₀ q.1 * (1 : ℝ))]
    refine Eq.trans (integral_prod_mul (L := ℝ) f₀ (fun _ => (1 : ℝ))) ?_
    rw [prob_integral_const _ (1 : ℝ), mul_one]
  have h3 : (∫ U : I → G, g₀ (fun i => U i.1) ∂links ν I) =
      ∫ w, g₀ w ∂Measure.pi fun _ : {i : I // ¬ p i} => ν := by
    have heq : (∫ U : I → G, g₀ (fun i => U i.1) ∂links ν I) =
        ∫ U : I → G, (fun q : ({i : I // p i} → G) × ({i : I // ¬ p i} → G) =>
          (1 : ℝ) * g₀ q.2) (eSplit U) ∂(Measure.pi fun _ : I => ν) := by
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      simp [eSplit]
    rw [heq, hmp.integral_comp' (fun q => (1 : ℝ) * g₀ q.2)]
    refine Eq.trans (integral_prod_mul (L := ℝ) (fun _ => (1 : ℝ)) g₀) ?_
    rw [prob_integral_const _ (1 : ℝ), one_mul]
  rw [h1, h2, h3]

end ProductMeasureLemmas

/-! ## 2. Additive `ZMod N` 4-Torus Representation & Local `4⁴ × 4` Patch Model -/

section ZModTorusCovariance

/-- Additive 4D periodic site type `(Fin 4 → ZMod N)`. -/
abbrev ZSites (N : ℕ) := Fin 4 → ZMod N

/-- Unit shift in direction `i : Fin 4` on `ZSites N`. -/
def zshift (N : ℕ) (i : Fin 4) (p : ZSites N) : ZSites N :=
  p + Pi.single i 1

/-- Canonical equivalence `ZMod N ≃ Fin N` for `[NeZero N]`. -/
def zmodToFin (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.1 : ZMod N)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)

lemma zmodToFin_add_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (x : ZMod N) :
    zmodToFin N (x + 1) = finRotate N (zmodToFin N x) := by
  have : Fact (1 < N) := ⟨by omega⟩
  rw [← succ_rotate]
  apply Fin.ext
  change (x + 1).val = (finSuccMod (zmodToFin N x)).1
  rw [ZMod.val_add, ZMod.val_one]
  rfl

/-- Equivalence `ZSites N ≃ Sites N N N N` intertwining `zshift N` with `Torus.shift N N N N`. -/
def zsitesEquivSites (N : ℕ) [NeZero N] : ZSites N ≃ Sites N N N N where
  toFun p := (zmodToFin N (p 0), zmodToFin N (p 1), zmodToFin N (p 2), zmodToFin N (p 3))
  invFun s := ![(zmodToFin N).symm s.1, (zmodToFin N).symm s.2.1,
                (zmodToFin N).symm s.2.2.1, (zmodToFin N).symm s.2.2.2]
  left_inv p := by
    funext i
    fin_cases i <;> simp
  right_inv s := by
    rcases s with ⟨s0, s1, s2, s3⟩
    simp

lemma zsitesEquivSites_shift {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin 4) (p : ZSites N) :
    zsitesEquivSites N (zshift N i p) = shift N N N N i (zsitesEquivSites N p) := by
  fin_cases i <;>
    simp [zsitesEquivSites, zshift, shift, Pi.single_eq_same, zmodToFin_add_one hN]

/-- Reference `4⁴ × 4` link patch `(Fin 4 → Fin 4) × Fin 4` (modeling coordinates `{-1, 0, 1, 2}⁴`). -/
abbrev PatchSites := Fin 4 → Fin 4
abbrev PatchLinks := PatchSites × Fin 4

/-- `3⁴ = 81` local offset displacements `{-1, 0, 1}⁴` encoded as `Fin 4 → Fin 3`. -/
abbrev LocalOffsets := Fin 4 → Fin 3

def patchOrigin : PatchSites := fun _ => 1

def offsetToPatch (δ : LocalOffsets) : PatchSites := fun r => ⟨(δ r).1, by omega⟩

def patchStep (v : PatchSites) (h : ∀ r, (v r).1 ≤ 2) (i : Fin 4) : PatchSites :=
  fun r => if r = i then ⟨(v r).1 + 1, by have := h r; omega⟩ else v r

lemma patchOrigin_le (r : Fin 4) : (patchOrigin r).1 ≤ 2 := by
  change (1 : ℕ) ≤ 2; omega

lemma offsetToPatch_le (δ : LocalOffsets) (r : Fin 4) : (offsetToPatch δ r).1 ≤ 2 := by
  have := (δ r).2
  change (δ r).1 ≤ 2
  omega

/-- Injection of `PatchSites` into `ZSites N` for any `N ≥ 4`: sends `k ∈ {0,1,2,3}` to `k - 1 ∈ ZMod N`. -/
def patchToZSites (N : ℕ) (v : PatchSites) : ZSites N :=
  fun r => ((v r).1 : ZMod N) - 1

lemma patchToZSites_injective {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    Function.Injective (patchToZSites N) := by
  intro v w hvw
  funext r
  have hr := congrFun hvw r
  dsimp only [patchToZSites] at hr
  have hcast : ((v r).1 : ZMod N) = ((w r).1 : ZMod N) := sub_left_inj.mp hr
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (v r).2 hN),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (w r).2 hN)] at hval
  exact Fin.ext hval

def patchLinkEmb {N : ℕ} [NeZero N] (hN : 4 ≤ N) : PatchLinks ↪ ZSites N × Fin 4 where
  toFun q := (patchToZSites N q.1, q.2)
  inj' := by
    rintro ⟨v1, i1⟩ ⟨v2, i2⟩ h
    obtain ⟨hv, hi⟩ := Prod.mk.inj h
    exact Prod.ext (patchToZSites_injective hN hv) hi

lemma patchToZSites_origin (N : ℕ) : patchToZSites N patchOrigin = 0 := by
  funext r
  simp [patchToZSites, patchOrigin]

lemma patchToZSites_step (N : ℕ) (v : PatchSites) (hv : ∀ r, (v r).1 ≤ 2) (i : Fin 4) :
    patchToZSites N (patchStep v hv i) = zshift N i (patchToZSites N v) := by
  funext r
  unfold patchToZSites patchStep zshift
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte, Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
    ring
  · simp [hri]

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Single-site energy contribution at `p : ZSites N`. -/
def zSiteEnergy (A : Action G) (N : ℕ) (U : ZSites N × Fin 4 → G) (p : ZSites N) : ℝ :=
  (∑ i : Fin 4, ∑ j : Fin 4, A.E (hol (zshift N) U p i j)) / 2 +
    ∑ i : Fin 4, A.link (U (p, i))

lemma sum_zSiteEnergy_eq_energy (A : Action G) (N : ℕ) [NeZero N]
    (U : ZSites N × Fin 4 → G) :
    (∑ p : ZSites N, zSiteEnergy A N U p) = energy A (zshift N) U := by
  unfold zSiteEnergy energy
  rw [Finset.sum_add_distrib, ← Finset.sum_div]

/-- Local patch observable reading the site energy at `v : PatchSites` (`∀ r, (v r).1 ≤ 2`). -/
def patchSiteEnergy (A : Action G) (v : PatchSites) (hv : ∀ r, (v r).1 ≤ 2)
    (V : PatchLinks → G) : ℝ :=
  let vStep (i : Fin 4) := patchStep v hv i
  (∑ i : Fin 4, ∑ j : Fin 4,
      A.E (V (v, i) * V (vStep i, j) * (V (vStep j, i))⁻¹ * (V (v, j))⁻¹)) / 2 +
    ∑ i : Fin 4, A.link (V (v, i))

lemma zSiteEnergy_eq_patch {N : ℕ} [NeZero N] (hN : 4 ≤ N) (A : Action G)
    (v : PatchSites) (hv : ∀ r, (v r).1 ≤ 2) (U : ZSites N × Fin 4 → G) :
    zSiteEnergy A N U (patchToZSites N v) =
      patchSiteEnergy A v hv (fun q => U (patchLinkEmb hN q)) := by
  unfold zSiteEnergy patchSiteEnergy hol patchLinkEmb
  dsimp only
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← patchToZSites_step N v hv i, ← patchToZSites_step N v hv j]
  rfl

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Lattice-size-independent single-site Haar mean energy. -/
def localHaarSiteMean (A : Action G) (ν : Measure G) : ℝ :=
  ∫ V : PatchLinks → G, patchSiteEnergy A patchOrigin patchOrigin_le V ∂links ν PatchLinks

/-- Lattice-size-independent local specific-heat density (`∑_{δ ∈ {-1,0,1}⁴} Cov_Haar(E_0, E_δ)`). -/
def localHaarVar (A : Action G) (ν : Measure G) : ℝ :=
  ∑ δ : LocalOffsets,
    ∫ V : PatchLinks → G,
      (patchSiteEnergy A patchOrigin patchOrigin_le V - localHaarSiteMean A ν) *
        (patchSiteEnergy A (offsetToPatch δ) (offsetToPatch_le δ) V - localHaarSiteMean A ν)
      ∂links ν PatchLinks

section FixedProbability

variable {ν : Measure G} [IsProbabilityMeasure ν]

/-- Translation of link configurations on `ZSites N × Fin 4` by `a : ZSites N`. -/
def zTransEquiv (N : ℕ) (a : ZSites N) : ZSites N × Fin 4 ≃ ZSites N × Fin 4 :=
  (Equiv.addLeft a).prodCongr (Equiv.refl (Fin 4))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma zSiteEnergy_translate (A : Action G) (N : ℕ) (a p : ZSites N) (U : ZSites N × Fin 4 → G) :
    zSiteEnergy A N U (a + p) = zSiteEnergy A N (fun q => U (zTransEquiv N a q)) p := by
  have heq (x : ZSites N) (i : Fin 4) : U (zTransEquiv N a (x, i)) = U (a + x, i) := rfl
  unfold zSiteEnergy hol zshift
  simp only [heq, add_assoc]

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma zSiteEnergy_mean_eq_local {N : ℕ} [NeZero N] (hN : 4 ≤ N) (A : Action G) (p : ZSites N) :
    (∫ U, zSiteEnergy A N U p ∂links ν (ZSites N × Fin 4)) = localHaarSiteMean A ν := by
  have htrans : (∫ U, zSiteEnergy A N U p ∂links ν (ZSites N × Fin 4)) =
      ∫ U, zSiteEnergy A N U 0 ∂links ν (ZSites N × Fin 4) := by
    rw [← links_integral_equiv (ν := ν) (zTransEquiv N (-p)) (fun W => zSiteEnergy A N W 0)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    have htr := zSiteEnergy_translate A N p 0 U
    rw [add_zero] at htr
    rw [htr]
    congr 1
    funext q
    rcases q with ⟨x, i⟩
    change U (p + x, i) = U (- -p + x, i)
    rw [neg_neg]
  rw [htrans, ← patchToZSites_origin N]
  have hpatch : (fun U : ZSites N × Fin 4 → G => zSiteEnergy A N U (patchToZSites N patchOrigin)) =
      fun U => patchSiteEnergy A patchOrigin patchOrigin_le (fun q => U (patchLinkEmb hN q)) :=
    funext fun U => zSiteEnergy_eq_patch hN A patchOrigin patchOrigin_le U
  rw [hpatch]
  exact links_integral_comp_emb (ν := ν) (patchLinkEmb hN)
    (patchSiteEnergy A patchOrigin patchOrigin_le)

/-- Outside the 81 local offsets `d = patchToZSites N (offsetToPatch δ)`, the centered site
energies at `0` and `d` depend on disjoint link coordinates, so their Haar covariance is `0`. -/
lemma zSiteEnergy_cov_zero_outside {N : ℕ} [NeZero N] (hN : 4 ≤ N) (A : Action G) (d : ZSites N)
    (hout : d ∉ Set.range (fun δ : LocalOffsets => patchToZSites N (offsetToPatch δ))) :
    (∫ U, (zSiteEnergy A N U 0 - localHaarSiteMean A ν) *
        (zSiteEnergy A N U d - localHaarSiteMean A ν) ∂links ν (ZSites N × Fin 4)) = 0 := by
  have hex_r : ∃ r : Fin 4, 3 ≤ (d r + 1).val := by
    by_contra! hall
    apply hout
    refine ⟨fun r => ⟨(d r + 1).val, hall r⟩, ?_⟩
    funext r
    dsimp only [patchToZSites, offsetToPatch]
    rw [ZMod.natCast_zmod_val (d r + 1)]
    ring
  rcases hex_r with ⟨r, hr3⟩
  let P : ZSites N × Fin 4 → Prop := fun q => q.1 r = 0 ∨ q.1 r = 1
  have : Fact (1 < N) := ⟨by omega⟩
  have hdisj_d0 : ¬ (d r = 0 ∨ d r = 1) := by
    rintro (h0 | h1)
    · rw [h0, zero_add, ZMod.val_one] at hr3
      omega
    · rw [h1] at hr3
      have h11 : (1 : ZMod N) + 1 = ((2 : ℕ) : ZMod N) := by norm_num
      rw [h11, ZMod.val_natCast_of_lt (by omega)] at hr3
      omega
  have hdisj_d1 : ¬ (d r + 1 = 0 ∨ d r + 1 = 1) := by
    rintro (h0 | h1)
    · rw [h0, ZMod.val_zero] at hr3
      omega
    · rw [h1, ZMod.val_one] at hr3
      omega
  have h0_link (i : Fin 4) : P (0, i) := Or.inl rfl
  have h0_step (i j : Fin 4) : P (zshift N i 0, j) := by
    dsimp only [P, zshift]
    by_cases hri : r = i
    · subst hri; exact Or.inr (by simp)
    · exact Or.inl (by simp [hri])
  have hd_link (i : Fin 4) : ¬ P (d, i) := hdisj_d0
  have hd_step (i j : Fin 4) : ¬ P (zshift N i d, j) := by
    dsimp only [P, zshift]
    by_cases hri : r = i
    · subst hri
      simpa only [Pi.add_apply, Pi.single_eq_same] using hdisj_d1
    · simpa only [Pi.add_apply, Pi.single_eq_of_ne hri, add_zero] using hdisj_d0
  let f₀ : ({q : ZSites N × Fin 4 // P q} → G) → ℝ := fun u =>
    ((∑ i : Fin 4, ∑ j : Fin 4,
        A.E (u ⟨(0, i), h0_link i⟩ * u ⟨(zshift N i 0, j), h0_step i j⟩ *
          (u ⟨(zshift N j 0, i), h0_step j i⟩)⁻¹ * (u ⟨(0, j), h0_link j⟩)⁻¹)) / 2 +
      ∑ i : Fin 4, A.link (u ⟨(0, i), h0_link i⟩)) - localHaarSiteMean A ν
  let g₀ : ({q : ZSites N × Fin 4 // ¬ P q} → G) → ℝ := fun w =>
    ((∑ i : Fin 4, ∑ j : Fin 4,
        A.E (w ⟨(d, i), hd_link i⟩ * w ⟨(zshift N i d, j), hd_step i j⟩ *
          (w ⟨(zshift N j d, i), hd_step j i⟩)⁻¹ * (w ⟨(d, j), hd_link j⟩)⁻¹)) / 2 +
      ∑ i : Fin 4, A.link (w ⟨(d, i), hd_link i⟩)) - localHaarSiteMean A ν
  have hf_eq (U : ZSites N × Fin 4 → G) :
      zSiteEnergy A N U 0 - localHaarSiteMean A ν = f₀ (fun q => U q.1) := rfl
  have hg_eq (U : ZSites N × Fin 4 → G) :
      zSiteEnergy A N U d - localHaarSiteMean A ν = g₀ (fun q => U q.1) := rfl
  simp_rw [hf_eq, hg_eq]
  rw [links_integral_mul_disjoint (ν := ν) P f₀ g₀]
  have hm0 : (∫ U, f₀ (fun q => U q.1) ∂links ν (ZSites N × Fin 4)) = 0 := by
    simp_rw [← hf_eq]
    have hint : Integrable (fun U => zSiteEnergy A N U 0) (links ν (ZSites N × Fin 4)) := by
      have hc : Continuous (fun U => zSiteEnergy A N U 0) := by
        unfold zSiteEnergy hol; have := A.cont; have := A.link_cont; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hconst : (∫ _U : ZSites N × Fin 4 → G, localHaarSiteMean A ν
        ∂links ν (ZSites N × Fin 4)) = localHaarSiteMean A ν :=
      prob_integral_const _ _
    rw [integral_sub hint (integrable_const _), zSiteEnergy_mean_eq_local hN A 0, hconst, sub_self]
  rw [hm0, zero_mul]

lemma card_zsites_real (N : ℕ) [NeZero N] : (Fintype.card (ZSites N) : ℝ) = (N : ℝ) ^ 4 := by
  have hc : Fintype.card (ZSites N) = N ^ 4 := by
    rw [Fintype.card_pi]
    simp [ZMod.card]
  exact_mod_cast hc

/-- Exact variance of `energy A (zshift N)` on `ZSites N` for any `N ≥ 4`:
equals `(N : ℝ)⁴ * localHaarVar A ν`. -/
lemma zsites_energy_var_exact {N : ℕ} [NeZero N] (hN : 4 ≤ N) (A : Action G) :
    (∫ U, (energy A (zshift N) U - (N : ℝ) ^ 4 * localHaarSiteMean A ν) ^ 2
        ∂links ν (ZSites N × Fin 4)) =
      (N : ℝ) ^ 4 * localHaarVar A ν := by
  have hcard := card_zsites_real N
  let cSite (U : ZSites N × Fin 4 → G) (p : ZSites N) : ℝ :=
    zSiteEnergy A N U p - localHaarSiteMean A ν
  have hc_cont (p : ZSites N) : Continuous (fun U => cSite U p) := by
    dsimp only [cSite]
    unfold zSiteEnergy hol
    have := A.cont; have := A.link_cont
    fun_prop
  have hsum_c (U : ZSites N × Fin 4 → G) :
      energy A (zshift N) U - (N : ℝ) ^ 4 * localHaarSiteMean A ν =
        ∑ p : ZSites N, cSite U p := by
    dsimp only [cSite]
    rw [Finset.sum_sub_distrib, sum_zSiteEnergy_eq_energy, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  have hsq_sum (U : ZSites N × Fin 4 → G) :
      (energy A (zshift N) U - (N : ℝ) ^ 4 * localHaarSiteMean A ν) ^ 2 =
        ∑ p : ZSites N, ∑ q : ZSites N, cSite U p * cSite U q := by
    rw [hsum_c, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hsq_sum]
  have hint_prod (p q : ZSites N) :
      Integrable (fun U => cSite U p * cSite U q) (links ν (ZSites N × Fin 4)) :=
    ((hc_cont p).mul (hc_cont q)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum_real Finset.univ (f := fun p U => ∑ q : ZSites N, cSite U p * cSite U q)
    fun p _ => (integrable_and_integral_finset_sum_real Finset.univ
      (f := fun q U => cSite U p * cSite U q) fun q _ => hint_prod p q).1]
  have hp_eq (p : ZSites N) :
      (∫ U, (∑ q : ZSites N, cSite U p * cSite U q) ∂links ν (ZSites N × Fin 4)) =
        localHaarVar A ν := by
    rw [integral_finset_sum_real Finset.univ (f := fun q U => cSite U p * cSite U q)
      fun q _ => hint_prod p q]
    rw [← Fintype.sum_equiv (Equiv.addLeft p)
      (fun d => ∫ U, cSite U p * cSite U (Equiv.addLeft p d) ∂links ν (ZSites N × Fin 4))
      (fun q => ∫ U, cSite U p * cSite U q ∂links ν (ZSites N × Fin 4))
      (fun _ => rfl)]
    have hterm_trans (d : ZSites N) :
        (∫ U, cSite U p * cSite U (Equiv.addLeft p d) ∂links ν (ZSites N × Fin 4)) =
          ∫ U, cSite U 0 * cSite U d ∂links ν (ZSites N × Fin 4) := by
      rw [← links_integral_equiv (ν := ν) (zTransEquiv N (-p))
        (fun W => cSite W 0 * cSite W d)]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only [cSite]
      have hp0 : p = p + 0 := (add_zero p).symm
      have hpd : Equiv.addLeft p d = p + d := rfl
      have htr0 := zSiteEnergy_translate A N p 0 U
      rw [add_zero] at htr0
      have htrd := zSiteEnergy_translate A N p d U
      rw [hpd, htr0, htrd]
      have heqU : (fun q => U (zTransEquiv N p q)) =
          fun q => U ((zTransEquiv N (-p)).symm q) := by
        funext q
        rcases q with ⟨x, i⟩
        change U (p + x, i) = U (- -p + x, i)
        rw [neg_neg]
      rw [heqU]
    simp_rw [hterm_trans]
    let embOff : LocalOffsets ↪ ZSites N :=
      { toFun := fun δ => patchToZSites N (offsetToPatch δ)
        inj' := fun δ₁ δ₂ h => by
          have hv := patchToZSites_injective hN h
          funext r
          have hr : offsetToPatch δ₁ r = offsetToPatch δ₂ r := congrFun hv r
          have hval : (offsetToPatch δ₁ r).1 = (offsetToPatch δ₂ r).1 := congrArg Fin.val hr
          exact Fin.ext hval }
    have hrestrict :
        (∑ d : ZSites N, ∫ U, cSite U 0 * cSite U d ∂links ν (ZSites N × Fin 4)) =
          ∑ d ∈ Finset.univ.map embOff,
            ∫ U, cSite U 0 * cSite U d ∂links ν (ZSites N × Fin 4) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd_not => ?_
      have hout : d ∉ Set.range (fun δ : LocalOffsets => patchToZSites N (offsetToPatch δ)) := by
        rintro ⟨δ, rfl⟩
        exact hd_not (Finset.mem_map.mpr ⟨δ, Finset.mem_univ δ, rfl⟩)
      exact zSiteEnergy_cov_zero_outside hN A d hout
    rw [hrestrict, Finset.sum_map]
    unfold localHaarVar
    refine Finset.sum_congr rfl fun δ _ => ?_
    have hpatch_prod :
        (fun U : ZSites N × Fin 4 → G => cSite U 0 * cSite U (embOff δ)) =
          fun U =>
            ((patchSiteEnergy A patchOrigin patchOrigin_le (fun q => U (patchLinkEmb hN q)) -
                localHaarSiteMean A ν) *
              (patchSiteEnergy A (offsetToPatch δ) (offsetToPatch_le δ)
                (fun q => U (patchLinkEmb hN q)) - localHaarSiteMean A ν)) := by
      funext U
      have hemb : embOff δ = patchToZSites N (offsetToPatch δ) := rfl
      dsimp only [cSite]
      rw [hemb, ← patchToZSites_origin N,
        zSiteEnergy_eq_patch hN A patchOrigin patchOrigin_le U,
        zSiteEnergy_eq_patch hN A (offsetToPatch δ) (offsetToPatch_le δ) U]
    rw [hpatch_prod]
    exact links_integral_comp_emb (ν := ν) (patchLinkEmb hN)
      (fun V => (patchSiteEnergy A patchOrigin patchOrigin_le V - localHaarSiteMean A ν) *
        (patchSiteEnergy A (offsetToPatch δ) (offsetToPatch_le δ) V - localHaarSiteMean A ν))
  simp_rw [hp_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-- Equivalence `(ZSites N × Fin 4) ≃ (Sites N N N N × Fin 4)` transporting `zshift N` to `shift N N N N`. -/
def zlinksEquivSites (N : ℕ) [NeZero N] : (ZSites N × Fin 4) ≃ (Sites N N N N × Fin 4) :=
  (zsitesEquivSites N).prodCongr (Equiv.refl (Fin 4))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
lemma torus_at_zero_eq_one (A : Action G) (n : ℕ) :
    torus (A.at 0) ν (2 * n) (2 * n) (2 * n) (2 * n) = 1 := by
  rw [torus_at_eq A n 0]
  have heq : (fun U => exp (-(0 * total A n U))) = fun _ => (1 : ℝ) := by
    funext U
    rw [zero_mul, neg_zero, Real.exp_zero]
  rw [heq]
  exact prob_integral_const (torusLaw ν n) 1

/-- **Exact 4D Infinite-Temperature Mean Energy Volume Law (`n ≥ 2`)**:
For every compact topological group `G`, probability measure `ν`, action `A : Action G`, and
symmetric torus half-side `n ≥ 2`,
`energyMean A ν n 0 = ((2 * n : ℕ) : ℝ) ^ 4 * localHaarSiteMean A ν`. -/
theorem energyMean_at_zero_exact_volume_law {n : ℕ} (hn : 2 ≤ n) (A : Action G) :
    energyMean A ν n 0 = ((2 * n : ℕ) : ℝ) ^ 4 * localHaarSiteMean A ν := by
  have hN : 4 ≤ 2 * n := by omega
  have hN2 : 2 ≤ 2 * n := by omega
  have : NeZero (2 * n) := ⟨by omega⟩
  unfold energyMean energyFirstMoment
  rw [torus_at_zero_eq_one (ν := ν) A n, div_one]
  have h1 : (fun U => total A n U * exp (-(0 * total A n U))) = total A n := by
    funext U
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one]
  rw [h1]
  rw [← links_integral_equiv (ν := ν) (zlinksEquivSites (2 * n)) (total A n)]
  have heq : (fun U : ZSites (2 * n) × Fin 4 → G =>
      total A n (fun i => U ((zlinksEquivSites (2 * n)).symm i))) =
      energy A (zshift (2 * n)) := by
    funext U
    exact energy_congr A (zsitesEquivSites (2 * n)) (Equiv.refl (Fin 4))
      (fun i p => zsitesEquivSites_shift hN2 i p) U
  rw [heq]
  have hsum_fn : energy A (zshift (2 * n)) =
      fun U => ∑ p : ZSites (2 * n), zSiteEnergy A (2 * n) U p :=
    funext fun U => (sum_zSiteEnergy_eq_energy A (2 * n) U).symm
  rw [hsum_fn]
  rw [integral_finset_sum_real Finset.univ (f := fun p U => zSiteEnergy A (2 * n) U p) fun p _ => by
    have hc : Continuous (fun U => zSiteEnergy A (2 * n) U p) := by
      unfold zSiteEnergy hol; have := A.cont; have := A.link_cont; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  simp_rw [zSiteEnergy_mean_eq_local (ν := ν) hN A]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_zsites_real (2 * n)]

/-- **Exact 4D Infinite-Temperature Heat-Capacity Volume Law (`n ≥ 2`)**:
For every compact topological group `G`, probability measure `ν`, action `A : Action G`, and
symmetric torus half-side `n ≥ 2`,
`energyVar A ν n 0 = ((2 * n : ℕ) : ℝ) ^ 4 * localHaarVar A ν`. -/
theorem energyVar_at_zero_exact_volume_law {n : ℕ} (hn : 2 ≤ n) (A : Action G) :
    energyVar A ν n 0 = ((2 * n : ℕ) : ℝ) ^ 4 * localHaarVar A ν := by
  have hN : 4 ≤ 2 * n := by omega
  have hN2 : 2 ≤ 2 * n := by omega
  have : NeZero (2 * n) := ⟨by omega⟩
  unfold energyVar
  rw [torus_at_zero_eq_one (ν := ν) A n, div_one,
      energyMean_at_zero_exact_volume_law (ν := ν) hn A]
  have h1 : (fun U => (total A n U - ((2 * n : ℕ) : ℝ) ^ 4 * localHaarSiteMean A ν) ^ 2 *
      exp (-(0 * total A n U))) =
      fun U => (total A n U - ((2 * n : ℕ) : ℝ) ^ 4 * localHaarSiteMean A ν) ^ 2 := by
    funext U
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one]
  rw [h1]
  rw [← links_integral_equiv (ν := ν) (zlinksEquivSites (2 * n))
    (fun W => (total A n W - ((2 * n : ℕ) : ℝ) ^ 4 * localHaarSiteMean A ν) ^ 2)]
  have heq : (fun U : ZSites (2 * n) × Fin 4 → G =>
      (total A n (fun i => U ((zlinksEquivSites (2 * n)).symm i)) -
        ((2 * n : ℕ) : ℝ) ^ 4 * localHaarSiteMean A ν) ^ 2) =
      fun U => (energy A (zshift (2 * n)) U -
        ((2 * n : ℕ) : ℝ) ^ 4 * localHaarSiteMean A ν) ^ 2 := by
    funext U
    congr 2
    exact energy_congr A (zsitesEquivSites (2 * n)) (Equiv.refl (Fin 4))
      (fun i p => zsitesEquivSites_shift hN2 i p) U
  rw [heq]
  exact zsites_energy_var_exact (ν := ν) hN A

/-- **Exact Four-Dimensional Zero-Coupling Scale-Anomaly Cancellation (`Δ𝒞_k(0) = 0`)**:
For EVERY compact topological group `G`, probability measure `ν`, plaquette-and-link action
`A : Torus.Action G`, and EVERY triadic rung `k : ℕ`,
`scaleHeatDefect A ν k 0 = 0` identically!
Whereas `energyVar A ν (rung (k + 1)) 0 = (6 * rung k)⁴ * localHaarVar A ν` diverges as `81ᵏ`,
`scaleHeatDefect` cancels that four-dimensional bulk heat capacity to exact zero at every scale. -/
theorem scaleHeatDefect_at_zero_eq_zero (A : Action G) (k : ℕ) :
    scaleHeatDefect A ν k 0 = 0 := by
  have hk1 : 2 ≤ rung k := by have := rung_ge k; omega
  have hk2 : 2 ≤ rung (k + 1) := by have := rung_ge (k + 1); omega
  unfold scaleHeatDefect
  rw [energyVar_at_zero_exact_volume_law (ν := ν) hk1 A,
      energyVar_at_zero_exact_volume_law (ν := ν) hk2 A]
  have hnext : ((2 * rung (k + 1) : ℕ) : ℝ) = 3 * ((2 * rung k : ℕ) : ℝ) := by
    unfold rung
    push_cast
    ring
  rw [hnext]
  ring

end FixedProbability

end ZModTorusCovariance

end YMMassGap.ScaleAnomaly
