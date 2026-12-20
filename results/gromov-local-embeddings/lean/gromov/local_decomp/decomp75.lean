module

public import gromov.local_decomp.local_embed
public import gromov.local_decomp.conf_open
public import gromov.colors
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
Gromov 75 (p. 68) weighted pullback metric decompositions `g = ∑ ψ_ν^2 f_ν*δ`
on smooth manifolds and local Euclidean balls:

1. **Colored subordinate covers & squared-sum-1 gluing** (`exists_cover_sub`,
   `refine_cover_pos`, `decomp75_glue_colored`): glues any patchwise `m`-term
   weighted pullback decomposition into a global `(n + 1) * m`-term decomposition
   using the `(n + 1)`-colored cover refinement and normalized squared weights
   `τ_i = ρ_i / √(∑_k ρ_k^2)`.
2. **Global `(n + 1)`-term decompositions from regular flat germs**:
   - `decomp75_of_flat_germ`: any `RegularFlatGerm n q` yields an `(n + 1)`-term
     global decomposition of every smooth Riemannian metric on any smooth `n`-manifold
     into `ℝ^q`.
   - `decomp75_one` (`2` terms in `ℝ²`), `decomp75_two` (`3` terms in `ℝ⁴`),
     `decomp75_free` (`n + 1` terms in `ℝ^{s_n + n}`), and
     `decomp75_of_sharp_flat_germ` (`n + 1` terms in `ℝ^{s_n + 1}`).
3. **1-term open-cone conformal decompositions in `ℝ^{s_n}`** (`decomp75_conformal_open`,
   `decomp75_conformal_open_goodSet`): from the sharp conformal openness engine
   (`ConfOpen`), near every conformal pullback `e^{-2u} X*δ` of a generic immersion
   `X : M → ℝ^{s_n}`, every Whitney-close smooth metric admits a 1-term global
   weighted pullback decomposition `h = ψ^2 Y*δ` in `ℝ^{s_n}`.
4. **Unconditional explicit rank-1 decompositions (`q_ν = 1`, all `n ≥ 1`)**:
   - `local_decomp75_rank_one`: every smooth Riemannian metric germ at `0 ∈ ℝⁿ`
     decomposes locally into `n²` rank-1 weighted pullbacks (`ℝ¹`).
   - `decomp75_rank_one`: every smooth Riemannian metric on any smooth `n`-manifold
     decomposes globally into `(n + 1) * n²` rank-1 weighted pullbacks (`ℝ¹`).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Metric Set Topology
open Gromov Gromov.Targets Gromov.Nash Gromov.Patching
open Gromov.LocalDecomp.LocalEmbed Gromov.LocalDecomp.ConfRule Gromov.LocalDecomp.ConfOpen

namespace Gromov.LocalDecomp.Decomp75

-- ============================================================================
-- Section 1: Colored Subordinate Covers & Squared-Sum-1 Partition Gluing
-- ============================================================================

/-- A smooth Riemannian metric tensor on a manifold `M`: smooth symmetric 2-tensor
that is positive definite in every chart. -/
def RiemannianTensor {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (g : Tensors n M) : Prop :=
  SmoothTensor g ∧
    ∀ (c : Chart n M), ∀ x ∈ c.val.target, ∀ v : R n, v ≠ 0 →
      0 < ∑ i : Fin n, ∑ j : Fin n, v i * v j * g c x i j

/-- Build a `Cover n M` whose outer compact sets `C.L i` are subordinate to a given
family of open coordinate neighborhoods `U x ⊆ (chartAt (R n) x).source`. -/
lemma exists_cover_sub {n : ℕ} {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M]
    (U : M → Set M) (hU_open : ∀ x, IsOpen (U x)) (hU_mem : ∀ x, x ∈ U x)
    (hU_sub : ∀ x, U x ⊆ (chartAt (R n) x).source) :
    ∃ (C : Cover n M) (u : ℕ → M),
      (∀ i, C.chart i = ⟨chartAt (R n) (u i), chart_mem_atlas _ _⟩) ∧
      ∀ i, C.L i ⊆ U (u i) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  choose D hd hx hs using fun x : M =>
    exists_compact_subset (hU_open x) (hU_mem x)
  obtain ⟨S, hS, he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x => interior (D x)) (fun _ => isOpen_interior)
  have hc : ∀ p : M, ∃ x ∈ S, p ∈ interior (D x) := by
    intro p
    have hh := he ▸ (mem_iUnion.mpr ⟨p, hx p⟩ : p ∈ ⋃ i, interior (D i))
    obtain ⟨x, hx'⟩ := mem_iUnion.mp hh
    obtain ⟨hxS, hpx⟩ := mem_iUnion.mp hx'
    exact ⟨x, hxS, hpx⟩
  obtain ⟨w, hw, _⟩ := hc (Classical.arbitrary M)
  obtain ⟨u, hu⟩ := hS.exists_eq_range ⟨w, hw⟩
  have hcov : ⋃ i, interior (D (u i)) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨x, hx', hp⟩ := hc p
    rw [hu] at hx'
    obtain ⟨i, rfl⟩ := hx'
    exact mem_iUnion.mpr ⟨i, hp⟩
  obtain ⟨V, ho, hv, hl, hsub⟩ := precise_refinement _ (fun _ => isOpen_interior) hcov
  obtain ⟨W, hwc, hwo, hws⟩ := exists_iUnion_eq_closure_subset ho hl.point_finite hv
  have hvd (i : ℕ) : closure (V i) ⊆ D (u i) :=
    closure_minimal ((hsub i).trans interior_subset) (hd _).isClosed
  have hvk (i : ℕ) := (hd _).of_isClosed_subset isClosed_closure (hvd i)
  refine ⟨⟨fun i => ⟨chartAt (R n) (u i), chart_mem_atlas _ _⟩,
    fun i => closure (W i), fun i => closure (V i), ?_, hvk, ?_, ?_, hl.closure, ?_⟩,
    u, fun _ => rfl, fun i => (hvd i).trans (hs _)⟩
  · intro i
    exact (hvk i).of_isClosed_subset isClosed_closure ((hws i).trans subset_closure)
  · intro i
    exact (hws i).trans (interior_maximal subset_closure (ho i))
  · exact fun i => (hvd i).trans ((hs _).trans (hU_sub _))
  · intro p
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hwc.symm ▸ mem_univ p : p ∈ ⋃ i, W i)
    exact ⟨i, interior_maximal subset_closure (hwo i) hi⟩

/-- Cover refinement recording also that every nonempty patch carries a positive color
`1 ≤ color i ≤ n + 1`. -/
structure RefinementPos {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (C D : Cover n M) : Prop where
  ref : Refinement C D
  pos : ∀ i, (D.L i).Nonempty → 1 ≤ color i

/-- Every `Cover n M` admits a colored refinement with colors in `{1, …, n + 1}`. -/
lemma refine_cover_pos {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (C : Cover n M) : ∃ D : Cover n M, RefinementPos C D := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨ρ, hρ⟩ := C.split
  obtain ⟨z, hz⟩ := untie hρ
  have hu : ⋃ i, ranked ρ z i = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨A, hA, hc, h⟩ := front_cover ρ z hz p
    exact mem_iUnion.mpr ⟨Encodable.encode A, by simpa [ranked, color, names_encode, hA, hc]⟩
  have hf := ranked_finite ρ z
  obtain ⟨V, hv, hvo, hi⟩ := exists_iUnion_eq_closure_subset (ranked_open ρ z) hf.point_finite hu
  have hl : LocallyFinite V := hf.subset fun i => subset_closure.trans (hi i)
  obtain ⟨W, hw, hwo, hj⟩ := exists_iUnion_eq_closure_subset hvo hl.point_finite hv
  have sub (i) := (hi i).trans (ranked_inside hρ z i)
  have hc (i) := (C.compact _).of_isClosed_subset isClosed_closure (sub i)
  let D : Cover n M :=
    ⟨C.chart ∘ parent, fun i => closure (W i), fun i => closure (V i),
      fun i => (hc i).of_isClosed_subset isClosed_closure ((hj i).trans subset_closure),
      hc, fun i => (hj i).trans (interior_maximal subset_closure (hvo i)),
      fun i => (sub i).trans (C.small_inside _), hl.closure, by
        intro p
        obtain ⟨i, hp⟩ := mem_iUnion.mp (hw.symm ▸ mem_univ p : p ∈ ⋃ i, W i)
        exact ⟨i, interior_maximal subset_closure (hwo i) hp⟩⟩
  refine ⟨D, ⟨fun _ => rfl, sub, ?_, fun {i j} hij he => (ranked_sep hij he ρ z).mono (hi i) (hi j)⟩, ?_⟩
  · rintro i ⟨p, hp⟩
    exact (hi i hp).2.2.1
  · rintro i ⟨p, hp⟩
    exact Finset.Nonempty.card_pos (hi i hp).2.1

lemma metric_germ {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {f g : M → R q} {c : Chart n M} {x : R n}
    (he : localMap f c =ᶠ[𝓝 x] localMap g c) :
    metric f c x = metric g c x := by
  funext i j
  simp only [metric, partialMap, he.fderiv_eq]

/-- Chart-invariance of weighted pullback sums: if a smooth symmetric 2-tensor `g` agrees
with `∑ μ, a μ • metric (F μ)` in chart `d` at `d(c⁻¹(x))`, then it agrees in chart `c` at `x`. -/
lemma pullback_sum_chart_eq {n q m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ, R n) ∞ M]
    {g : Tensors n M} (hg : SmoothTensor g)
    {F : Fin m → M → R q} (hF : ∀ μ, SmoothMap n (F μ))
    {c d : Chart n M} {x : R n} (ho : x ∈ overlap c d)
    (a : Fin m → ℝ)
    (hEq : g d (d.val (c.val.symm x)) = ∑ μ : Fin m, a μ • metric (F μ) d (d.val (c.val.symm x))) :
    g c x = ∑ μ : Fin m, a μ • metric (F μ) c x := by
  funext i l
  rw [hg.2.2 c d x ho.1 ho.2 i l]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hEq_ab (u v : Fin n) :
      g d (d.val (c.val.symm x)) u v =
        ∑ μ : Fin m, a μ * metric (F μ) d (d.val (c.val.symm x)) u v := by
    have h := congrFun (congrFun hEq u) v
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  simp_rw [hEq_ab, metric_change ho (hF _) i l]
  have hL :
      ∑ u : Fin n, ∑ v : Fin n, J c d x i u * J c d x l v *
          ∑ μ : Fin m, a μ * metric (F μ) d (d.val (c.val.symm x)) u v =
      ∑ μ : Fin m, a μ * ∑ u : Fin n, ∑ v : Fin n,
          J c d x i u * J c d x l v * metric (F μ) d (d.val (c.val.symm x)) u v := by
    calc
      ∑ u, ∑ v, J c d x i u * J c d x l v *
          ∑ μ, a μ * metric (F μ) d (d.val (c.val.symm x)) u v
        = ∑ u, ∑ v, ∑ μ, a μ * (J c d x i u * J c d x l v *
            metric (F μ) d (d.val (c.val.symm x)) u v) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by ring
      _ = ∑ u, ∑ μ, ∑ v, a μ * (J c d x i u * J c d x l v *
            metric (F μ) d (d.val (c.val.symm x)) u v) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ μ, ∑ u, ∑ v, a μ * (J c d x i u * J c d x l v *
            metric (F μ) d (d.val (c.val.symm x)) u v) := Finset.sum_comm
      _ = ∑ μ, a μ * ∑ u, ∑ v,
            J c d x i u * J c d x l v * metric (F μ) d (d.val (c.val.symm x)) u v := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
  exact hL

/-- Master colored gluing lemma for Gromov 75: given a cover `C` and patchwise `m`-term
smooth weighted pullback decompositions on each `C.K j` with target dimension `q`,
produces a global `P`-term decomposition (for any `e : Fin (n + 1) × Fin m ≃ Fin P`)
using the `(n + 1)`-colored refinement and normalized squared weights `τ_i^2`. -/
lemma decomp75_glue_colored {n q m P : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (C : Cover n M) (g : Tensors n M)
    (e : Fin (n + 1) × Fin m ≃ Fin P)
    (φ : ℕ → Fin m → M → ℝ) (F : ℕ → Fin m → M → R q)
    (hφ : ∀ j μ, SmoothScalar n (φ j μ))
    (hF : ∀ j μ, SmoothMap n (F j μ))
    (hloc : ∀ j (c : Chart n M) (x : R n), x ∈ c.val.target → c.val.symm x ∈ C.K j →
      g c x = ∑ μ : Fin m, (φ j μ (c.val.symm x)) ^ 2 • metric (F j μ) c x) :
    WeightedPullbackDecomp M g P (fun _ => q) := by
  obtain ⟨D, H⟩ := refine_cover_pos C
  obtain ⟨ρ, hρ⟩ := D.split
  let sumSq : M → ℝ := fun p => ∑ i ∈ ρ.fintsupport p, (ρ i p) ^ 2
  have hsumSq_pos : ∀ p : M, 0 < sumSq p := by
    intro p
    have hnn : ∀ i ∈ ρ.fintsupport p, 0 ≤ (ρ i p) ^ 2 := fun _ _ => sq_nonneg _
    have hge : 0 ≤ sumSq p := Finset.sum_nonneg hnn
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp heq.symm
      have h1 : ∑ i ∈ ρ.fintsupport p, ρ i p = 1 :=
        ρ.sum_finsupport' _ (mem_univ p) (ρ.finsupport_subset_fintsupport _)
      have h0 : ∑ i ∈ ρ.fintsupport p, ρ i p = 0 :=
        Finset.sum_eq_zero fun i hi => sq_eq_zero_iff.mp (hall i hi)
      linarith
  have hsumSq_sm : SmoothScalar n sumSq := by
    intro c x
    have hnear := sum_near ρ (c.val.symm.continuousAt x.property)
      (fun i y => (ρ i (c.val.symm y)) ^ 2) fun i _ =>
        Eventually.of_forall fun y hi => by
          have hz : ρ i (c.val.symm y) = 0 := (absent hi).eq_of_nhds
          simp [hz]
    have hsm : ContDiffAt ℝ ∞
        (fun y => ∑ i ∈ ρ.fintsupport (c.val.symm x.val), (ρ i (c.val.symm y)) ^ 2) x.val :=
      ContDiffAt.sum fun i _ => (scalar_of_smooth (ρ i).contMDiff c x).pow 2
    exact hsm.congr_of_eventuallyEq hnear
  let tau : ℕ → M → ℝ := fun i p => ρ i p / Real.sqrt (sumSq p)
  have htau_sm : ∀ i, SmoothScalar n (tau i) := fun i c x =>
    (scalar_of_smooth (ρ i).contMDiff c x).div
      ((hsumSq_sm c x).sqrt (hsumSq_pos (c.val.symm x.val)).ne')
      (Real.sqrt_pos.mpr (hsumSq_pos _)).ne'
  have htau_zero : ∀ {i : ℕ} {p : M}, i ∉ ρ.fintsupport p → tau i p = 0 := fun {i p} hi => by
    have hz : ρ i p = 0 := (absent hi).eq_of_nhds
    simp [tau, hz]
  have htau_sum_sq : ∀ p : M, ∑ i ∈ ρ.fintsupport p, (tau i p) ^ 2 = 1 := fun p => by
    simp only [tau, div_pow, Real.sq_sqrt (hsumSq_pos p).le, ← Finset.sum_div]
    exact div_self (hsumSq_pos p).ne'
  choose χ hχ_sm hχ_one hχ_zero using fun i => D.cutoff i
  let ψPair : Fin (n + 1) → Fin m → M → ℝ := fun ν μ p =>
    ∑ i ∈ ρ.fintsupport p, if color i = ν.val + 1 then tau i p * φ (parent i) μ p else 0
  let piece : Fin m → ℕ → M → R q := fun μ i p => χ i p • F (parent i) μ p
  let fPair : Fin (n + 1) → Fin m → M → R q := fun ν μ =>
    batch D (ν.val + 1) (piece μ)
  have hψPair_sm : ∀ ν μ, SmoothScalar n (ψPair ν μ) := by
    intro ν μ c x
    have hnear := sum_near ρ (c.val.symm.continuousAt x.property)
      (fun i y => if color i = ν.val + 1 then
        tau i (c.val.symm y) * φ (parent i) μ (c.val.symm y) else 0)
      fun i _ => Eventually.of_forall fun y hi => by
        simp [htau_zero hi]
    have hsm : ContDiffAt ℝ ∞
        (fun y => ∑ i ∈ ρ.fintsupport (c.val.symm x.val),
          if color i = ν.val + 1 then
            tau i (c.val.symm y) * φ (parent i) μ (c.val.symm y) else 0) x.val := by
      refine ContDiffAt.sum fun i _ => ?_
      by_cases hc : color i = ν.val + 1
      · simp only [hc, ↓reduceIte]
        exact (htau_sm i c x).mul (hφ (parent i) μ c x)
      · simp only [hc, ↓reduceIte]
        exact contDiffAt_const
    exact hsm.congr_of_eventuallyEq hnear
  have hpiece_sm : ∀ μ i, SmoothMap n (piece μ i) := by
    intro μ i c
    apply (onPatch_iff c.val.open_target _).mp
    intro x
    exact (hχ_sm i c x).smul (patch_of_map (hF (parent i) μ) c x)
  have hpiece_off : ∀ μ i, ∀ p ∉ D.L i, piece μ i p = 0 := fun μ i p hp => by
    simp [piece, hχ_zero i p hp]
  have hfPair_sm : ∀ ν μ, SmoothMap n (fPair ν μ) := fun ν μ =>
    batch_smooth H.ref (hpiece_sm μ) (hpiece_off μ) (ν.val + 1)
  let ψ : Fin P → M → ℝ := fun idx => ψPair (e.symm idx).1 (e.symm idx).2
  let f : Fin P → M → R q := fun idx => fPair (e.symm idx).1 (e.symm idx).2
  refine ⟨ψ, f, fun idx => hψPair_sm _ _, fun idx => hfPair_sm _ _, fun c x hx => ?_⟩
  let p : M := c.val.symm x
  have hreidx :
      ∑ idx : Fin P, (ψ idx p) ^ 2 • metric (f idx) c x =
      ∑ ν : Fin (n + 1), ∑ μ : Fin m, (ψPair ν μ p) ^ 2 • metric (fPair ν μ) c x := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e.symm _ _ fun idx => rfl
  rw [hreidx]
  have hcolor_step : ∀ ν : Fin (n + 1),
      ∑ μ : Fin m, (ψPair ν μ p) ^ 2 • metric (fPair ν μ) c x =
        (∑ k ∈ ρ.fintsupport p, if color k = ν.val + 1 then (tau k p) ^ 2 else 0) • g c x := by
    intro ν
    by_cases hact : ∃ i, Active D (ν.val + 1) p i
    · obtain ⟨i, hi⟩ := hact
      have hψ_eq : ∀ μ : Fin m, ψPair ν μ p = tau i p * φ (parent i) μ p := by
        intro μ
        unfold ψPair
        rw [Finset.sum_eq_single i]
        · simp [hi.1]
        · intro j hj hji
          exact ite_eq_right fun hc => hji (unique_active H.ref ⟨hc, large_of_mem hρ hj⟩ hi)
        · intro hni
          simp [htau_zero hni]
      have hwt_eq :
          (∑ k ∈ ρ.fintsupport p, if color k = ν.val + 1 then (tau k p) ^ 2 else 0) =
            (tau i p) ^ 2 := by
        rw [Finset.sum_eq_single i]
        · simp [hi.1]
        · intro j hj hji
          exact ite_eq_right fun hc => hji (unique_active H.ref ⟨hc, large_of_mem hρ hj⟩ hi)
        · intro hni
          simp [htau_zero hni]
      rw [hwt_eq]
      by_cases hmem : i ∈ ρ.fintsupport p
      · have hpK : p ∈ D.K i := interior_subset (hρ.mem hmem)
        have hpCK : p ∈ C.K (parent i) := H.ref.inside i hi.2
        have hmet_eq : ∀ μ : Fin m, metric (fPair ν μ) c x = metric (F (parent i) μ) c x := by
          intro μ
          have hbg : fPair ν μ =ᶠ[𝓝 p] piece μ i := batch_germ H.ref hi (hpiece_off μ)
          have hch : piece μ i =ᶠ[𝓝 p] F (parent i) μ := by
            filter_upwards [hχ_one i p hpK] with y hy
            simp [piece, hy]
          exact metric_germ (local_congr hx (hbg.trans hch))
        calc
          ∑ μ : Fin m, (ψPair ν μ p) ^ 2 • metric (fPair ν μ) c x
            = ∑ μ : Fin m, ((tau i p) ^ 2 * (φ (parent i) μ p) ^ 2) • metric (F (parent i) μ) c x := by
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [hψ_eq μ, mul_pow, hmet_eq μ]
          _ = (tau i p) ^ 2 • ∑ μ : Fin m, (φ (parent i) μ p) ^ 2 • metric (F (parent i) μ) c x := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun μ _ => mul_smul _ _ _
          _ = (tau i p) ^ 2 • g c x := by rw [← hloc (parent i) c x hx hpCK]
      · have hz : tau i p = 0 := htau_zero hmem
        simp [hψ_eq, hz]
    · have hψ0 : ∀ μ, ψPair ν μ p = 0 := fun μ =>
        Finset.sum_eq_zero fun k hk => ite_eq_right fun hc => hact ⟨k, hc, large_of_mem hρ hk⟩
      have hwt0 : (∑ k ∈ ρ.fintsupport p, if color k = ν.val + 1 then (tau k p) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => ite_eq_right fun hc => hact ⟨k, hc, large_of_mem hρ hk⟩
      simp [hψ0, hwt0]
  simp_rw [hcolor_step]
  rw [← Finset.sum_smul, Finset.sum_comm]
  have hinner : ∀ k ∈ ρ.fintsupport p,
      (∑ ν : Fin (n + 1), if color k = ν.val + 1 then (tau k p) ^ 2 else 0) = (tau k p) ^ 2 := by
    intro k hk
    have hne : (D.L k).Nonempty := ⟨p, large_of_mem hρ hk⟩
    have hlo : 1 ≤ color k := H.pos k hne
    have hhi : color k ≤ n + 1 := H.ref.height k hne
    let ν₀ : Fin (n + 1) := ⟨color k - 1, by omega⟩
    rw [Finset.sum_eq_single ν₀]
    · have heq : color k = ν₀.val + 1 := by dsimp only [ν₀]; omega
      simp [heq]
    · intro ν _ hν
      exact ite_eq_right fun hc => hν (Fin.ext (by dsimp only [ν₀]; omega))
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl hinner, htau_sum_sq p, one_smul]

/-- Explicit equivalence `Fin k × Fin 1 ≃ Fin k`. -/
def finProdOneEquiv (k : ℕ) : Fin k × Fin 1 ≃ Fin k where
  toFun := Prod.fst
  invFun := fun i => (i, 0)
  left_inv := fun ⟨_, j⟩ => by fin_cases j; rfl
  right_inv := fun _ => rfl

/-- Helper: extend a smooth Euclidean map `Φ : ℝⁿ → ℝ^q` shifted by `y₀ = d(p₀)` to a
global smooth map on `M` supported in `C.L j` and agreeing with `Φ(d(·) - y₀)` near `C.K j`. -/
lemma extend_shifted_map {n q : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (C : Cover n M) (j : ℕ) (y₀ : R n) (Φ : R n → R q) (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ F : M → R q, SmoothMap n F ∧
      ∀ p ∈ C.K j, metric F (C.chart j) ((C.chart j).val p) =
        phi Φ ((C.chart j).val p - y₀) := by
  let d := C.chart j
  obtain ⟨χ, hχ_sm, hχ_one, hχ_zero⟩ := C.cutoff j
  let F : M → R q := fun p => χ p • Φ (d.val p - y₀)
  have hF_zero : ∀ p ∉ C.L j, F p = 0 := fun p hp => by simp [F, hχ_zero p hp]
  have hF_sm : SmoothMap n F := by
    refine extend_local d (C.large j).isClosed (C.inside j) hF_zero fun x => ?_
    have heq : localMap F d =ᶠ[𝓝 x.val] fun y => χ (d.val.symm y) • Φ (y - y₀) := by
      filter_upwards [d.val.eventually_right_inverse x.property] with y hy
      simp [localMap, F, hy]
    have hsm : ContDiffAt ℝ ∞ (fun y => χ (d.val.symm y) • Φ (y - y₀)) x.val :=
      (hχ_sm d x).smul (hΦ.contDiffAt.comp x.val (contDiffAt_id.sub contDiffAt_const))
    exact hsm.congr_of_eventuallyEq heq
  refine ⟨F, hF_sm, fun p hp => ?_⟩
  have hps : p ∈ d.val.source := C.small_inside j hp
  have hpt : d.val p ∈ d.val.target := d.val.map_source hps
  have heq : localMap F d =ᶠ[𝓝 (d.val p)] fun y => Φ (y - y₀) := by
    filter_upwards [d.val.eventually_right_inverse hpt,
      (hχ_one p hp).filter_mono (d.val.tendsto_symm hps)] with y hy hy1
    change χ (d.val.symm y) = 1 at hy1
    simp [localMap, F, hy, hy1]
  have hshift_deriv : fderiv ℝ (fun y => Φ (y - y₀)) (d.val p) = fderiv ℝ Φ (d.val p - y₀) := by
    have hsub : HasFDerivAt (fun y : R n => y - y₀) (ContinuousLinearMap.id ℝ (R n)) (d.val p) :=
      (hasFDerivAt_id (d.val p)).sub_const y₀
    have hcomp := (hΦ.differentiable (by simp) (d.val p - y₀)).hasFDerivAt.comp (d.val p) hsub
    change fderiv ℝ (Φ ∘ fun y => y - y₀) (d.val p) = fderiv ℝ Φ (d.val p - y₀)
    simpa using hcomp.fderiv
  funext a b
  rw [phi, pair_eq]
  change ∑ r, fderiv ℝ (localMap F d) (d.val p) (basisVector a) r *
      fderiv ℝ (localMap F d) (d.val p) (basisVector b) r =
    ∑ r, fderiv ℝ Φ (d.val p - y₀) (basisVector a) r *
      fderiv ℝ Φ (d.val p - y₀) (basisVector b) r
  rw [heq.fderiv_eq, hshift_deriv]

-- ============================================================================
-- Section 2: Global `(n + 1)`-Term Decompositions from Regular Flat Germs
-- ============================================================================

/-- Gromov 75 from a regular flat germ: if `RegularFlatGerm n q` holds, then EVERY smooth
Riemannian metric `g` on EVERY smooth `n`-manifold `M` (with no curvature assumptions)
admits a global `(n + 1)`-term weighted pullback decomposition `g = ∑_{ν=0}^n ψ_ν^2 f_ν*δ`
with maps `f_ν : M → ℝ^q`. -/
theorem decomp75_of_flat_germ {n q : ℕ}
    {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (hgerm : RegularFlatGerm n q) {g : Tensors n M} (hg : RiemannianTensor g) :
    WeightedPullbackDecomp M g (n + 1) (fun _ => q) := by
  have hloc_embed : ∀ p₀ : M, ∃ (r : ℝ) (Φ : R n → R q),
      0 < r ∧ ContDiff ℝ ∞ Φ ∧
      ∀ z ∈ ball (0 : R n) r,
        phi Φ z = g ⟨chartAt (R n) p₀, chart_mem_atlas _ _⟩ (chartAt (R n) p₀ p₀ + z) := by
    intro p₀
    let c₀ : Chart n M := ⟨chartAt (R n) p₀, chart_mem_atlas _ _⟩
    let y₀ : R n := c₀.val p₀
    have hy₀ : y₀ ∈ c₀.val.target := c₀.val.map_source (mem_chart_source (R n) p₀)
    let g₀ : R n → Mat n := fun z => g c₀ (y₀ + z)
    have hg₀ : RiemannianAt g₀ 0 := by
      let W : Set (R n) := (fun z => y₀ + z) ⁻¹' c₀.val.target
      have hW_open : IsOpen W := c₀.val.open_target.preimage (continuous_const.add continuous_id)
      have h0W : (0 : R n) ∈ W := by simpa [W] using hy₀
      refine ⟨⟨⟨W, hW_open, h0W, ?_⟩, ?_⟩, ?_⟩
      · exact (hg.1.1 c₀).comp (contDiff_const.add contDiff_id).contDiffOn (fun z hz => hz)
      · filter_upwards [hW_open.eventually_mem h0W] with z hz
        exact hg.1.2.1 c₀ (y₀ + z) hz
      · intro v hv
        simpa [g₀] using hg.2 c₀ y₀ hy₀ v hv
    obtain ⟨r, hr, Φ, hΦ, _, _, hphi⟩ := local_isometric_embedding_of_flat_germ hgerm hg₀
    exact ⟨r, Φ, hr, hΦ, hphi⟩
  choose r Φ hr hΦ hphi using hloc_embed
  let U : M → Set M := fun p₀ =>
    (chartAt (R n) p₀).source ∩ (chartAt (R n) p₀) ⁻¹' ball (chartAt (R n) p₀ p₀) (r p₀)
  have hU_open : ∀ p₀, IsOpen (U p₀) := fun p₀ =>
    (chartAt (R n) p₀).continuousOn.isOpen_inter_preimage (chartAt (R n) p₀).open_source isOpen_ball
  have hU_mem : ∀ p₀, p₀ ∈ U p₀ := fun p₀ =>
    ⟨mem_chart_source (R n) p₀, Metric.mem_ball_self (hr p₀)⟩
  have hU_sub : ∀ p₀, U p₀ ⊆ (chartAt (R n) p₀).source := fun _ => Set.inter_subset_left
  obtain ⟨C, u, hchart, hLsub⟩ := exists_cover_sub U hU_open hU_mem hU_sub
  choose F hF_sm hF_met using fun j =>
    extend_shifted_map C j (chartAt (R n) (u j) (u j)) (Φ (u j)) (hΦ (u j))
  refine decomp75_glue_colored C g (finProdOneEquiv (n + 1))
    (fun _ _ _ => (1 : ℝ)) (fun j _ => F j)
    (fun _ _ _ _ => contDiffAt_const) (fun j _ => hF_sm j) ?_
  intro j c x hx hpK
  have ho : x ∈ overlap c (C.chart j) := ⟨hx, C.small_inside j hpK⟩
  refine pullback_sum_chart_eq hg.1 (fun _ => hF_sm j) ho (fun _ => (1 : ℝ) ^ 2) ?_
  simp only [one_pow, one_smul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hpL : c.val.symm x ∈ C.L j := interior_subset (C.nested j hpK)
  have hpU : c.val.symm x ∈ U (u j) := hLsub j hpL
  have hdist : (chartAt (R n) (u j)) (c.val.symm x) - chartAt (R n) (u j) (u j) ∈
      ball (0 : R n) (r (u j)) := by
    simpa [Metric.mem_ball, dist_eq_norm, U] using hpU.2
  have hmet := hF_met j (c.val.symm x) hpK
  rw [hmet, hchart j, hphi (u j) _ hdist, add_sub_cancel]

/-- Unconditional 1D Gromov 75 decomposition: every smooth Riemannian metric on any smooth
1-manifold decomposes globally into `2` weighted pullbacks into `ℝ²` (`s₁ + 1`). -/
theorem decomp75_one {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R 1) M] [IsManifold 𝓘(ℝ, R 1) ∞ M]
    {g : Tensors 1 M} (hg : RiemannianTensor g) :
    WeightedPullbackDecomp M g 2 (fun _ => 2) :=
  decomp75_of_flat_germ regularFlatGerm_one hg

/-- Unconditional 2D Gromov 75 decomposition: every smooth Riemannian metric on any smooth
surface (including degenerate/sign-changing Gaussian curvature) decomposes globally into
`3` weighted pullbacks into `ℝ⁴` (`s₂ + 1`). -/
theorem decomp75_two {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R 2) M] [IsManifold 𝓘(ℝ, R 2) ∞ M]
    {g : Tensors 2 M} (hg : RiemannianTensor g) :
    WeightedPullbackDecomp M g 3 (fun _ => 4) :=
  decomp75_of_flat_germ FlatGermTwo.regularFlatGerm_two hg

/-- Unconditional `n`-dimensional Gromov 75 decomposition via free flat germs: every smooth
Riemannian metric on any smooth `n`-manifold decomposes globally into `n + 1` weighted
pullbacks into `ℝ^{s_n + n}`. -/
theorem decomp75_free {n : ℕ} {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {g : Tensors n M} (hg : RiemannianTensor g) :
    WeightedPullbackDecomp M g (n + 1) (fun _ => slots n + n) :=
  decomp75_of_flat_germ (FreeFlatGerm.regularFlatGerm_free n) hg

/-- Conditional sharp Gromov 75 decomposition: assuming `RegularFlatGerm n (slots n + 1)`,
every smooth Riemannian metric on any smooth `n`-manifold decomposes globally into `n + 1`
weighted pullbacks into `ℝ^{s_n + 1}`. -/
theorem decomp75_of_sharp_flat_germ {n : ℕ} {M : Type} [Nonempty M] [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ, R n) ∞ M]
    (hgerm : RegularFlatGerm n (slots n + 1)) {g : Tensors n M} (hg : RiemannianTensor g) :
    WeightedPullbackDecomp M g (n + 1) (fun _ => slots n + 1) :=
  decomp75_of_flat_germ hgerm hg

-- ============================================================================
-- Section 3: 1-Term Global Open-Cone Conformal Decomposition in `ℝ^{s_n}`
-- ============================================================================

/-- Gromov 75 open-cone 1-term decomposition from sharp conformal openness (`ConfOpen`):
for EVERY `n ≥ 1` and smooth `n`-manifold `M`, there is a relatively generic family `U`
of smooth immersions `M → ℝ^{s_n}` such that near every conformal pullback `e^{-2u} X*δ`
(`X ∈ U`), every Whitney-close smooth 2-tensor `h` admits a 1-term global weighted
pullback decomposition `h = ψ^2 Y*δ` into `ℝ^{s_n}`. -/
theorem decomp75_conformal_open {n : ℕ} (hn : 1 ≤ n)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] :
    ∃ U : Set (M → R (slots n)), RelativeGeneric n U ∧
      ∀ X ∈ U, ∀ u : M → ℝ, SmoothScalar n u →
        ∃ w : Window n M, ∀ h : Tensors n M, SmoothTensor h →
          Close w (conformalMetric X u) h →
          WeightedPullbackDecomp M h 1 (fun _ => slots n) := by
  have hns : n ≤ slots n := by
    unfold slots
    have : 2 * n ≤ n * (n + 1) := by nlinarith
    omega
  have hgen := (conformal_sharp_threshold hn hns).mpr le_rfl
  obtain ⟨U, hrel, _, hopen⟩ := hgen M
  obtain ⟨C⟩ := Cover.exists_cover n M
  let v0 : Window n M := C.window 0 (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨U, hrel, fun X hX u hu => ?_⟩
  obtain ⟨w, hw⟩ := hopen X hX u hu v0 v0
  refine ⟨w, fun h hh hclose => ?_⟩
  obtain ⟨Y, u', hYU, hu', _, _, hmet⟩ := hw h hh hclose
  refine ⟨fun _ p => Real.exp (-u' p), fun _ => Y, ?_, fun _ => (hrel.1 Y hYU).1, ?_⟩
  · intro _ c x
    exact Real.contDiff_exp.contDiffAt.comp x.val (hu' c x).neg
  · intro c x hx
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hsq : (Real.exp (-u' (c.val.symm x))) ^ 2 = Real.exp (-2 * u' (c.val.symm x)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hsq]
    exact (hmet c hx).symm

/-- Full Whitney-`GoodSet` 1-term open-cone decomposition whenever `slots n ≤ q` and `2 * n ≤ q`
(in particular at the sharp threshold `q = slots n` for all `n ≥ 3`). -/
theorem decomp75_conformal_open_goodSet {n q : ℕ} (hn : 1 ≤ n) (hq : slots n ≤ q)
    (h2n : 2 * n ≤ q)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] :
    ∃ U : Set (M → R q), GoodSet n U ∧
      ∀ X ∈ U, ∀ u : M → ℝ, SmoothScalar n u →
        ∃ w : Window n M, ∀ h : Tensors n M, SmoothTensor h →
          Close w (conformalMetric X u) h →
          WeightedPullbackDecomp M h 1 (fun _ => q) := by
  obtain ⟨U, hU, _, hopen⟩ := conformal_goodSet_of_two_mul_le hn hq h2n M
  obtain ⟨C⟩ := Cover.exists_cover n M
  let v0 : Window n M := C.window 0 (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨U, hU, fun X hX u hu => ?_⟩
  obtain ⟨w, hw⟩ := hopen X hX u hu v0 v0
  refine ⟨w, fun h hh hclose => ?_⟩
  obtain ⟨Y, u', hYU, hu', _, _, hmet⟩ := hw h hh hclose
  refine ⟨fun _ p => Real.exp (-u' p), fun _ => Y, ?_, fun _ => (hU.1 Y hYU).1, ?_⟩
  · intro _ c x
    exact Real.contDiff_exp.contDiffAt.comp x.val (hu' c x).neg
  · intro c x hx
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hsq : (Real.exp (-u' (c.val.symm x))) ^ 2 = Real.exp (-2 * u' (c.val.symm x)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hsq]
    exact (hmet c hx).symm

-- ============================================================================
-- Section 4: Unconditional Explicit Rank-1 Local & Global Decompositions
-- ============================================================================

section RankOne

/-- Rank-1 covector basis indexed by `(i, j) : Fin n × Fin n`:
- `i = j`: `e_i`
- `i < j`: `e_i + e_j`
- `j < i`: `e_i - e_j`. -/
def rankOneVec {n : ℕ} (i j : Fin n) : Fin n → ℝ :=
  if i = j then basisVector i
  else if i < j then basisVector i + basisVector j
  else basisVector i - basisVector j

/-- Explicit symmetric-matrix weight coefficient for `rankOneVec i j`:
- `i = j`: `M i i - (n - 1) / n`
- `i < j`: `1 / (2n) + M i j / 2`
- `j < i`: `1 / (2n) - M i j / 2`. -/
def rankOneCoeff {n : ℕ} (M : Mat n) (i j : Fin n) : ℝ :=
  if i = j then M i i - ((n : ℝ) - 1) / (n : ℝ)
  else if i < j then 1 / (2 * (n : ℝ)) + M i j / 2
  else 1 / (2 * (n : ℝ)) - M i j / 2

lemma rankOneCoeff_flat {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    1 / (2 * (n : ℝ)) ≤ rankOneCoeff (Torus.flatMetric n) i j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases h1 : i = j
  · subst h1
    simp only [rankOneCoeff, Torus.flatMetric, ↓reduceIte]
    have hval : (1 : ℝ) - ((n : ℝ) - 1) / (n : ℝ) = 1 / (n : ℝ) := by field_simp; ring
    rw [hval]
    exact one_div_le_one_div_of_le hn_pos (by linarith)
  · by_cases h2 : i < j <;>
      simp [rankOneCoeff, Torus.flatMetric, h1, h2]

lemma rankOneVec_sq_eq {n : ℕ} (i j a : Fin n) :
    rankOneVec i j a * rankOneVec i j a =
      if i = j then (if a = i then 1 else 0)
      else (if a = i ∨ a = j then 1 else 0) := by
  by_cases h1 : i = j
  · subst h1
    by_cases ha : a = i <;> simp [rankOneVec, basisVector, ha]
  · by_cases h2 : i < j
    · by_cases hai : a = i
      · subst hai; simp [rankOneVec, basisVector, h1, h2]
      · by_cases haj : a = j
        · subst haj; simp [rankOneVec, basisVector, h1, h2, Ne.symm h1]
        · simp [rankOneVec, basisVector, h1, h2, hai, haj]
    · by_cases hai : a = i
      · subst hai; simp [rankOneVec, basisVector, h1, h2]
      · by_cases haj : a = j
        · subst haj; simp [rankOneVec, basisVector, h1, h2, Ne.symm h1]
        · simp [rankOneVec, basisVector, h1, h2, hai, haj]

lemma rankOneVec_mul_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    rankOneVec i j a * rankOneVec i j b =
      if i = j then 0
      else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then
        (if i < j then 1 else -1)
      else 0 := by
  by_cases h1 : i = j
  · subst h1
    by_cases ha : a = i
    · subst ha; simp [rankOneVec, basisVector, Ne.symm hab]
    · simp [rankOneVec, basisVector, Pi.single_apply, ha]
  · by_cases h2 : i < j
    · by_cases ha : a = i
      · subst ha
        by_cases hb : b = j
        · subst hb; simp [rankOneVec, basisVector, h1, h2, Ne.symm hab]
        · simp [rankOneVec, basisVector, h1, h2, hb, Ne.symm hb, hab, Ne.symm hab]
      · by_cases ha' : a = j
        · subst ha'
          by_cases hb : b = i
          · subst hb; simp [rankOneVec, basisVector, h1, h2, hab]
          · simp [rankOneVec, basisVector, h1, h2, ha, hb, Ne.symm hb, hab, Ne.symm hab]
        · simp [rankOneVec, basisVector, Pi.single_apply, h1, h2, ha, ha', Ne.symm ha, Ne.symm ha']
    · by_cases ha : a = i
      · subst ha
        by_cases hb : b = j
        · subst hb; simp [rankOneVec, basisVector, h1, h2, Ne.symm hab]
        · simp [rankOneVec, basisVector, h1, h2, hb, Ne.symm hb, hab, Ne.symm hab]
      · by_cases ha' : a = j
        · subst ha'
          by_cases hb : b = i
          · subst hb; simp [rankOneVec, basisVector, h1, h2, hab]
          · simp [rankOneVec, basisVector, h1, h2, ha, hb, Ne.symm hb, hab, Ne.symm hab]
        · simp [rankOneVec, basisVector, Pi.single_apply, h1, h2, ha, ha', Ne.symm ha, Ne.symm ha']

/-- Exact rank-1 algebraic decomposition identity: for any `n > 0` and any symmetric
`n × n` matrix `M`, `∑_{i,j} rankOneCoeff M i j * (rankOneVec i j ⊗ rankOneVec i j) = M`. -/
lemma sum_rankOne_eq {n : ℕ} (hn : 0 < n) {M : Mat n} (hM : ∀ a b, M a b = M b a)
    (a b : Fin n) :
    ∑ i : Fin n, ∑ j : Fin n,
        rankOneCoeff M i j * (rankOneVec i j a * rankOneVec i j b) = M a b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hab : a = b
  · subst hab
    simp_rw [rankOneVec_sq_eq]
    have hsplit : ∀ i : Fin n,
        ∑ j : Fin n, rankOneCoeff M i j *
            (if i = j then (if a = i then (1 : ℝ) else 0)
             else if a = i ∨ a = j then 1 else 0) =
          if i = a then
            (M a a - ((n : ℝ) - 1) / (n : ℝ)) +
              ∑ j ∈ Finset.univ.erase a, rankOneCoeff M a j
          else rankOneCoeff M i a := by
      intro i
      by_cases hia : i = a
      · rw [hia, ite_eq_left rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp [rankOneCoeff]
      · rw [ite_eq_right hia, Finset.sum_eq_single a]
        · simp [hia]
        · intro j _ hja
          by_cases hij : i = j
          · simp [hij, Ne.symm hja]
          · simp [hij, Ne.symm hia, Ne.symm hja]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hsplit]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_left rfl]
    have herase : ∑ i ∈ Finset.univ.erase a,
        (if i = a then (M a a - ((n : ℝ) - 1) / (n : ℝ)) +
          ∑ j ∈ Finset.univ.erase a, rankOneCoeff M a j
        else rankOneCoeff M i a) =
        ∑ i ∈ Finset.univ.erase a, rankOneCoeff M i a := by
      refine Finset.sum_congr rfl fun i hi => ?_
      exact ite_eq_right (Finset.ne_of_mem_erase hi)
    rw [herase, add_assoc, ← Finset.sum_add_distrib]
    have hpair : ∀ k ∈ Finset.univ.erase a,
        rankOneCoeff M a k + rankOneCoeff M k a = 1 / (n : ℝ) := by
      intro k hk
      have hka : k ≠ a := Finset.ne_of_mem_erase hk
      have hak : a ≠ k := Ne.symm hka
      unfold rankOneCoeff
      rcases lt_or_gt_of_ne hak with hlt | hgt
      · have hnot : ¬ k < a := not_lt.mpr hlt.le
        rw [ite_eq_right hak, ite_eq_left hlt, ite_eq_right hka, ite_eq_right hnot, hM k a]
        field_simp; ring
      · have hnot : ¬ a < k := not_lt.mpr hgt.le
        rw [ite_eq_right hak, ite_eq_right hnot, ite_eq_right hka, ite_eq_left hgt, hM k a]
        field_simp; ring
    rw [Finset.sum_congr rfl hpair, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp; ring
  · simp_rw [rankOneVec_mul_ne hab]
    have hrow : ∀ i : Fin n,
        ∑ j : Fin n, rankOneCoeff M i j *
            (if i = j then (0 : ℝ)
             else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then if i < j then 1 else -1 else 0) =
          if i = a then rankOneCoeff M a b * (if a < b then 1 else -1)
          else if i = b then rankOneCoeff M b a * (if b < a then 1 else -1)
          else 0 := by
      intro i
      by_cases hia : i = a
      · rw [hia, ite_eq_left rfl, Finset.sum_eq_single b]
        · simp [hab]
        · intro j _ hjb
          by_cases hij : a = j
          · simp [hij]
          · simp [hij, hjb, hab]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · by_cases hib : i = b
        · rw [hib, ite_eq_right (Ne.symm hab), ite_eq_left rfl, Finset.sum_eq_single a]
          · simp [Ne.symm hab]
          · intro j _ hja
            by_cases hij : b = j
            · simp [hij]
            · simp [hij, hja, Ne.symm hab]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · rw [ite_eq_right hia, ite_eq_right hib]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hij : i = j <;> simp [hij, hia, hib]
    simp_rw [hrow]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_left rfl]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_right (Ne.symm hab), ite_eq_left rfl]
      unfold rankOneCoeff
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hnot : ¬ b < a := not_lt.mpr hlt.le
        rw [ite_eq_right hab, ite_eq_left hlt, ite_eq_right (Ne.symm hab), ite_eq_right hnot,
          ite_eq_left hlt, ite_eq_right hnot, hM b a]
        ring
      · have hnot : ¬ a < b := not_lt.mpr hgt.le
        rw [ite_eq_right hab, ite_eq_right hnot, ite_eq_right (Ne.symm hab), ite_eq_left hgt,
          ite_eq_right hnot, ite_eq_left hgt, hM b a]
        ring
    · intro i hi hib
      have hia : i ≠ a := Finset.ne_of_mem_erase hi
      simp [hia, hib]
    · intro hnb; exact (hnb hb_mem).elim

/-- Unconditional local rank-1 Gromov 75 decomposition: for ALL `n ≥ 1` and EVERY smooth
Riemannian metric germ `g` near `0 ∈ ℝⁿ`, `g` decomposes on a neighborhood of `0` into
`n²` rank-1 weighted pullbacks `g = ∑_{ν=0}^{n²-1} ψ_ν^2 (f_ν)*δ` with `f_ν : ℝⁿ → ℝ¹`. -/
theorem local_decomp75_rank_one {n : ℕ} (hn : 1 ≤ n) {g : R n → Mat n} (hg : RiemannianAt g 0) :
    LocalWeightedPullbackDecomp g (n * n) (fun _ => 1) := by
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  obtain ⟨⟨U, hU_open, h0U, hg_sm⟩, hg_sym⟩ := hg.1
  have hsym0 : ∀ i j, g 0 i j = g 0 j i := hg_sym.self_of_nhds
  obtain ⟨A, hA⟩ := exists_congruence_flat hsym0 hg.2
  let M : R n → Mat n := fun x i j =>
    ∑ a : Fin n, ∑ b : Fin n, A (basisVector i) a * A (basisVector j) b * g x a b
  have hM_sm : ContDiffOn ℝ ∞ M U := by
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    exact contDiffOn_const.mul ((contDiffOn_pi.mp ((contDiffOn_pi.mp hg_sm) a)) b)
  have hM0 : M 0 = Torus.flatMetric n := funext fun i => funext fun j => hA i j
  have hM_cont : ContinuousAt M 0 := (hM_sm.contDiffAt (hU_open.mem_nhds h0U)).continuousAt
  have hcoeff_ev : ∀ i j : Fin n,
      ∀ᶠ x in 𝓝 (0 : R n), 1 / (4 * (n : ℝ)) < rankOneCoeff (M x) i j := by
    intro i j
    have hcont_c : ContinuousAt (fun x => rankOneCoeff (M x) i j) 0 := by
      unfold rankOneCoeff
      split_ifs
      · exact (((continuous_apply i).comp (continuous_apply i)).continuousAt.comp hM_cont).sub
          continuousAt_const
      · exact continuousAt_const.add
          ((((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hM_cont).div_const 2)
      · exact continuousAt_const.sub
          ((((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hM_cont).div_const 2)
    have hlt0 : 1 / (4 * (n : ℝ)) < rankOneCoeff (M 0) i j := by
      rw [hM0]
      have hle := rankOneCoeff_flat hn0 i j
      have hstrict : (1 : ℝ) / (4 * (n : ℝ)) < 1 / (2 * (n : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact hstrict.trans_le hle
    exact hcont_c.eventually (Ioi_mem_nhds hlt0)
  have hall_ev : ∀ᶠ x in 𝓝 (0 : R n),
      x ∈ U ∧ (∀ a b, g x a b = g x b a) ∧
        ∀ i j : Fin n, 1 / (4 * (n : ℝ)) < rankOneCoeff (M x) i j := by
    have hfin : ∀ᶠ x in 𝓝 (0 : R n), ∀ i j : Fin n, 1 / (4 * (n : ℝ)) < rankOneCoeff (M x) i j :=
      (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hcoeff_ev i j)
    exact ((hU_open.eventually_mem h0U).and hg_sym).and hfin |>.mono fun x hx =>
      ⟨hx.1.1, hx.1.2, hx.2⟩
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.eventually_nhds_iff_ball.mp hall_ev
  let r : ℝ := R₀ / 3
  have hr_pos : 0 < r := by positivity
  let χ : ContDiffBump (0 : R n) :=
    { rIn := r
      rOut := 2 * r
      rIn_pos := hr_pos
      rIn_lt_rOut := by linarith }
  let c0 : ℝ := 1 / (4 * (n : ℝ))
  have hc0_pos : 0 < c0 := by positivity
  let W : Fin n → Fin n → R n → ℝ := fun i j x =>
    χ x * rankOneCoeff (M x) i j + (1 - χ x) * c0
  have hW_pos : ∀ i j x, 0 < W i j x := by
    intro i j x
    by_cases hx : x ∈ ball (0 : R n) (2 * r)
    · have hxR : x ∈ ball (0 : R n) R₀ := Metric.ball_subset_ball (by dsimp only [r]; linarith) hx
      have hgt : c0 < rankOneCoeff (M x) i j := (hR₀_sub x hxR).2.2 i j
      have hχ0 : 0 ≤ χ x := χ.nonneg' x
      have hχ1 : χ x ≤ 1 := χ.le_one
      dsimp only [W]
      nlinarith
    · have hχ0 : χ x = 0 := χ.zero_of_le_dist (by simpa [Metric.mem_ball] using hx)
      simp [W, hχ0, hc0_pos]
  have hW_sm : ∀ i j, ContDiff ℝ ∞ (W i j) := by
    intro i j
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball (0 : R n) R₀
    · have hMx : ContDiffAt ℝ ∞ M x :=
        hM_sm.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy => (hR₀_sub y hy).1)
      have hcoeff_sm : ContDiffAt ℝ ∞ (fun y => rankOneCoeff (M y) i j) x := by
        unfold rankOneCoeff
        split_ifs
        · exact ((contDiffAt_pi.mp ((contDiffAt_pi.mp hMx) i)) i).sub contDiffAt_const
        · exact contDiffAt_const.add
            (((contDiffAt_pi.mp ((contDiffAt_pi.mp hMx) i)) j).div_const 2)
        · exact contDiffAt_const.sub
            (((contDiffAt_pi.mp ((contDiffAt_pi.mp hMx) i)) j).div_const 2)
      exact (χ.contDiff.contDiffAt.mul hcoeff_sm).add
        ((contDiffAt_const.sub χ.contDiff.contDiffAt).mul contDiffAt_const)
    · have hdist : 2 * r < dist x (0 : R n) := by
        have hle : R₀ ≤ dist x (0 : R n) := by simpa [Metric.mem_ball] using hx
        dsimp only [r]; linarith
      have heq : W i j =ᶠ[𝓝 x] fun _ => c0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
          (Ioi_mem_nhds hdist)] with y hy
        have hχ0 : χ y = 0 := χ.zero_of_le_dist (le_of_lt hy)
        simp [W, hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  let ψPair : Fin n → Fin n → R n → ℝ := fun i j x => Real.sqrt (W i j x)
  have hψPair_sm : ∀ i j, ContDiff ℝ ∞ (ψPair i j) := fun i j =>
    contDiff_iff_contDiffAt.mpr fun x =>
      (hW_sm i j).contDiffAt.sqrt (hW_pos i j x).ne'
  let linMap : Fin n → Fin n → (R n →L[ℝ] R 1) := fun i j =>
    LinearMap.toContinuousLinearMap
      { toFun := fun v _ => ∑ k : Fin n, rankOneVec i j k * A.symm v k
        map_add' := fun v w => by
          funext _; simp [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          funext _; simp [map_smul, Finset.mul_sum, mul_left_comm] }
  let fPair : Fin n → Fin n → R n → R 1 := fun i j x => linMap i j x
  have hfPair_sm : ∀ i j, ContDiff ℝ ∞ (fPair i j) := fun i j => (linMap i j).contDiff
  have hphi_pair : ∀ i j x a b,
      phi (fPair i j) x a b =
        (∑ k : Fin n, rankOneVec i j k * A.symm (basisVector a) k) *
        (∑ l : Fin n, rankOneVec i j l * A.symm (basisVector b) l) := by
    intro i j x a b
    rw [phi, pair_eq, Fin.sum_univ_one]
    have hfd : fderiv ℝ (fPair i j) x = linMap i j := (linMap i j).fderiv
    rw [hfd]
    rfl
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  refine ⟨r, hr_pos,
    fun ν => ψPair (e.symm ν).1 (e.symm ν).2,
    fun ν => fPair (e.symm ν).1 (e.symm ν).2,
    fun ν => hψPair_sm _ _, fun ν => hfPair_sm _ _, fun x hx => ?_⟩
  have hxR : x ∈ ball (0 : R n) R₀ := Metric.ball_subset_ball (by dsimp only [r]; linarith) hx
  have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hMsym : ∀ k l, M x k l = M x l k := fun k l => by
    dsimp only [M]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [(hR₀_sub x hxR).2.1 b a]; ring
  have hAA : ∀ (a c : Fin n),
      ∑ k : Fin n, A.symm (basisVector a) k * A (basisVector k) c = if c = a then 1 else 0 := by
    intro a c
    have h1 := congrFun (A.apply_symm_apply (basisVector a)) c
    have hlin : A (A.symm (basisVector a)) c =
        ∑ k : Fin n, A.symm (basisVector a) k * A (basisVector k) c := by
      have hdecomp : A.symm (basisVector a) = ∑ k : Fin n, A.symm (basisVector a) k • basisVector k := by
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVector, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hdecomp]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hlin, h1]
    simp [basisVector, Pi.single_apply]
  funext a b
  rw [Finset.sum_apply, Finset.sum_apply]
  have hreidx :
      ∑ ν : Fin (n * n), ((ψPair (e.symm ν).1 (e.symm ν).2 x) ^ 2 •
        phi (fPair (e.symm ν).1 (e.symm ν).2) x) a b =
      ∑ i : Fin n, ∑ j : Fin n,
        rankOneCoeff (M x) i j * phi (fPair i j) x a b := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e.symm _ _ fun ν => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ψPair]
    rw [Real.sq_sqrt (hW_pos _ _ x).le]
    simp only [W, hχ1, one_mul, sub_self, zero_mul, add_zero]
  rw [hreidx]
  simp_rw [hphi_pair]
  have hswap :
      ∑ i : Fin n, ∑ j : Fin n, rankOneCoeff (M x) i j *
          ((∑ k : Fin n, rankOneVec i j k * A.symm (basisVector a) k) *
           (∑ l : Fin n, rankOneVec i j l * A.symm (basisVector b) l)) =
      ∑ k : Fin n, ∑ l : Fin n,
          (∑ i : Fin n, ∑ j : Fin n, rankOneCoeff (M x) i j * (rankOneVec i j k * rankOneVec i j l)) *
            (A.symm (basisVector a) k * A.symm (basisVector b) l) := by
    calc
      ∑ i, ∑ j, rankOneCoeff (M x) i j *
          ((∑ k, rankOneVec i j k * A.symm (basisVector a) k) *
           (∑ l, rankOneVec i j l * A.symm (basisVector b) l))
        = ∑ i, ∑ j, ∑ k, ∑ l,
            rankOneCoeff (M x) i j * (rankOneVec i j k * rankOneVec i j l) *
              (A.symm (basisVector a) k * A.symm (basisVector b) l) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ i, ∑ k, ∑ j, ∑ l,
            rankOneCoeff (M x) i j * (rankOneVec i j k * rankOneVec i j l) *
              (A.symm (basisVector a) k * A.symm (basisVector b) l) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l,
            rankOneCoeff (M x) i j * (rankOneVec i j k * rankOneVec i j l) *
              (A.symm (basisVector a) k * A.symm (basisVector b) l) := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j,
            rankOneCoeff (M x) i j * (rankOneVec i j k * rankOneVec i j l) *
              (A.symm (basisVector a) k * A.symm (basisVector b) l) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j,
            rankOneCoeff (M x) i j * (rankOneVec i j k * rankOneVec i j l) *
              (A.symm (basisVector a) k * A.symm (basisVector b) l) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ l,
            (∑ i, ∑ j, rankOneCoeff (M x) i j * (rankOneVec i j k * rankOneVec i j l)) *
              (A.symm (basisVector a) k * A.symm (basisVector b) l) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
  rw [hswap]
  simp_rw [sum_rankOne_eq hn0 hMsym]
  symm
  calc
    ∑ k : Fin n, ∑ l : Fin n, M x k l * (A.symm (basisVector a) k * A.symm (basisVector b) l)
      = ∑ c : Fin n, ∑ d : Fin n,
          (∑ k : Fin n, A.symm (basisVector a) k * A (basisVector k) c) *
          (∑ l : Fin n, A.symm (basisVector b) l * A (basisVector l) d) * g x c d := by
        calc
          ∑ k, ∑ l, M x k l * (A.symm (basisVector a) k * A.symm (basisVector b) l)
            = ∑ k, ∑ l, ∑ c, ∑ d,
                (A.symm (basisVector a) k * A (basisVector k) c) *
                (A.symm (basisVector b) l * A (basisVector l) d) * g x c d := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              dsimp only [M]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun d _ => by ring
          _ = ∑ k, ∑ c, ∑ l, ∑ d,
                (A.symm (basisVector a) k * A (basisVector k) c) *
                (A.symm (basisVector b) l * A (basisVector l) d) * g x c d :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c, ∑ k, ∑ l, ∑ d,
                (A.symm (basisVector a) k * A (basisVector k) c) *
                (A.symm (basisVector b) l * A (basisVector l) d) * g x c d := Finset.sum_comm
          _ = ∑ c, ∑ k, ∑ d, ∑ l,
                (A.symm (basisVector a) k * A (basisVector k) c) *
                (A.symm (basisVector b) l * A (basisVector l) d) * g x c d :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c, ∑ d, ∑ k, ∑ l,
                (A.symm (basisVector a) k * A (basisVector k) c) *
                (A.symm (basisVector b) l * A (basisVector l) d) * g x c d :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c, ∑ d,
                (∑ k, A.symm (basisVector a) k * A (basisVector k) c) *
                (∑ l, A.symm (basisVector b) l * A (basisVector l) d) * g x c d := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ c : Fin n, ∑ d : Fin n,
          (if c = a then (1 : ℝ) else 0) * (if d = b then (1 : ℝ) else 0) * g x c d := by
        simp_rw [hAA]
    _ = g x a b := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro d _ hdb; simp [hdb]
          · intro hb; exact (hb (Finset.mem_univ _)).elim
        · intro c _ hca
          exact Finset.sum_eq_zero fun d _ => by simp [hca]
        · intro ha; exact (ha (Finset.mem_univ _)).elim

/-- Unconditional global rank-1 Gromov 75 decomposition: for ALL `n ≥ 1` and EVERY smooth
Riemannian metric `g` on EVERY smooth `n`-manifold `M`, `g` admits a global
`(n + 1) * n²`-term rank-1 weighted pullback decomposition `g = ∑ ψ_ν^2 f_ν*δ` with
scalar maps `f_ν : M → ℝ¹`. -/
theorem decomp75_rank_one {n : ℕ} (hn : 1 ≤ n)
    {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {g : Tensors n M} (hg : RiemannianTensor g) :
    WeightedPullbackDecomp M g ((n + 1) * (n * n)) (fun _ => 1) := by
  have hloc_decomp : ∀ p₀ : M, ∃ (r : ℝ) (ψ : Fin (n * n) → R n → ℝ) (Φ : Fin (n * n) → R n → R 1),
      0 < r ∧ (∀ μ, ContDiff ℝ ∞ (ψ μ)) ∧ (∀ μ, ContDiff ℝ ∞ (Φ μ)) ∧
      ∀ z ∈ ball (0 : R n) r,
        g ⟨chartAt (R n) p₀, chart_mem_atlas _ _⟩ (chartAt (R n) p₀ p₀ + z) =
          ∑ μ : Fin (n * n), (ψ μ z) ^ 2 • phi (Φ μ) z := by
    intro p₀
    let c₀ : Chart n M := ⟨chartAt (R n) p₀, chart_mem_atlas _ _⟩
    let y₀ : R n := c₀.val p₀
    have hy₀ : y₀ ∈ c₀.val.target := c₀.val.map_source (mem_chart_source (R n) p₀)
    let g₀ : R n → Mat n := fun z => g c₀ (y₀ + z)
    have hg₀ : RiemannianAt g₀ 0 := by
      let W : Set (R n) := (fun z => y₀ + z) ⁻¹' c₀.val.target
      have hW_open : IsOpen W := c₀.val.open_target.preimage (continuous_const.add continuous_id)
      have h0W : (0 : R n) ∈ W := by simpa [W] using hy₀
      refine ⟨⟨⟨W, hW_open, h0W, ?_⟩, ?_⟩, ?_⟩
      · exact (hg.1.1 c₀).comp (contDiff_const.add contDiff_id).contDiffOn (fun z hz => hz)
      · filter_upwards [hW_open.eventually_mem h0W] with z hz
        exact hg.1.2.1 c₀ (y₀ + z) hz
      · intro v hv
        simpa [g₀] using hg.2 c₀ y₀ hy₀ v hv
    obtain ⟨r, hr, ψ, Φ, hψ, hΦ, heq⟩ := local_decomp75_rank_one hn hg₀
    exact ⟨r, ψ, Φ, hr, hψ, hΦ, heq⟩
  choose r ψLoc Φ hr hψLoc hΦ hEqLoc using hloc_decomp
  let U : M → Set M := fun p₀ =>
    (chartAt (R n) p₀).source ∩ (chartAt (R n) p₀) ⁻¹' ball (chartAt (R n) p₀ p₀) (r p₀)
  have hU_open : ∀ p₀, IsOpen (U p₀) := fun p₀ =>
    (chartAt (R n) p₀).continuousOn.isOpen_inter_preimage (chartAt (R n) p₀).open_source isOpen_ball
  have hU_mem : ∀ p₀, p₀ ∈ U p₀ := fun p₀ =>
    ⟨mem_chart_source (R n) p₀, Metric.mem_ball_self (hr p₀)⟩
  have hU_sub : ∀ p₀, U p₀ ⊆ (chartAt (R n) p₀).source := fun _ => Set.inter_subset_left
  obtain ⟨C, u, hchart, hLsub⟩ := exists_cover_sub U hU_open hU_mem hU_sub
  choose F hF_sm hF_met using fun j μ =>
    extend_shifted_map C j (chartAt (R n) (u j) (u j)) (Φ (u j) μ) (hΦ (u j) μ)
  choose χC hχC_sm hχC_one hχC_zero using fun j => C.cutoff j
  let φ : ℕ → Fin (n * n) → M → ℝ := fun j μ p =>
    χC j p * ψLoc (u j) μ ((C.chart j).val p - chartAt (R n) (u j) (u j))
  have hφ_sm : ∀ j μ, SmoothScalar n (φ j μ) := by
    intro j μ
    refine extend_local_scalar (C.chart j) (C.large j).isClosed (C.inside j)
      (fun p hp => by simp [φ, hχC_zero j p hp]) fun x => ?_
    have heq : (φ j μ ∘ (C.chart j).val.symm) =ᶠ[𝓝 x.val]
        fun y => χC j ((C.chart j).val.symm y) *
          ψLoc (u j) μ (y - chartAt (R n) (u j) (u j)) := by
      filter_upwards [(C.chart j).val.eventually_right_inverse x.property] with y hy
      simp [φ, hy]
    have hsm : ContDiffAt ℝ ∞
        (fun y => χC j ((C.chart j).val.symm y) *
          ψLoc (u j) μ (y - chartAt (R n) (u j) (u j))) x.val :=
      (hχC_sm j (C.chart j) x).mul
        ((hψLoc (u j) μ).contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const))
    exact hsm.congr_of_eventuallyEq heq
  refine decomp75_glue_colored C g finProdFinEquiv φ F hφ_sm hF_sm ?_
  intro j c x hx hpK
  have ho : x ∈ overlap c (C.chart j) := ⟨hx, C.small_inside j hpK⟩
  refine pullback_sum_chart_eq hg.1 (hF_sm j) ho (fun μ => (φ j μ (c.val.symm x)) ^ 2) ?_
  have hpL : c.val.symm x ∈ C.L j := interior_subset (C.nested j hpK)
  have hpU : c.val.symm x ∈ U (u j) := hLsub j hpL
  have hdist : (chartAt (R n) (u j)) (c.val.symm x) - chartAt (R n) (u j) (u j) ∈
      ball (0 : R n) (r (u j)) := by
    simpa [Metric.mem_ball, dist_eq_norm, U] using hpU.2
  have hχ1 : χC j (c.val.symm x) = 1 := (hχC_one j (c.val.symm x) hpK).self_of_nhds
  have heq := hEqLoc (u j) _ hdist
  rw [add_sub_cancel] at heq
  rw [hchart j]
  rw [heq]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hmet := hF_met j μ (c.val.symm x) hpK
  rw [hchart j] at hmet
  rw [hmet]
  simp only [φ, hχ1, one_mul, hchart j]

end RankOne

-- ============================================================================
-- Section 5: Sharp Rank-1 Gromov 75 Decompositions (`s_n` local, `(n+1) s_n` global)
-- ============================================================================

section SharpRankOne

/-- Upper-triangular index pairs `(i, j)` with `i ≤ j`; cardinality equals `slots n = n(n+1)/2`. -/
abbrev UpperPair (n : ℕ) := { p : Fin n × Fin n // p.1 ≤ p.2 }

lemma card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = slots n := by
  let sLe : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≤ p.2
  let sGe : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 ≤ p.1
  have hcard : Fintype.card (UpperPair n) = sLe.card := Fintype.card_subtype _
  have hswap : sLe.card = sGe.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [sLe, sGe, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [sLe, sGe, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact hp
  have hunion : sLe ∪ sGe = Finset.univ := by
    ext p
    simp only [sLe, sGe, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total p.1 p.2
  have hinter : sLe ∩ sGe = Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) := by
    ext p
    simp only [sLe, sGe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_antisymm_iff.symm
  have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
    have hbij : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card =
        (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _
        exact ⟨(i, i), by simp, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter sLe sGe
  rw [hunion, hinter, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← hswap] at hsum
  rw [hcard]
  unfold slots
  have hmul : n * (n + 1) = n * n + n := by ring
  omega

/-- The `s_n`-element rank-1 spanning vectors: `e_i` on the diagonal and `e_i + e_j` for `i < j`. -/
def sharpRankOneVec {n : ℕ} (p : UpperPair n) : R n :=
  if p.val.1 = p.val.2 then basisVector p.val.1
  else basisVector p.val.1 + basisVector p.val.2

/-- Exact coordinates of a symmetric matrix `M` in the `s_n`-element basis `{v_p ⊗ v_p}`. -/
def sharpRankOneCoeff {n : ℕ} (M : Mat n) (p : UpperPair n) : ℝ :=
  if p.val.1 = p.val.2 then M p.val.1 p.val.1 - ∑ j ∈ Finset.univ.erase p.val.1, M p.val.1 j
  else M p.val.1 p.val.2

/-- Exact `s_n`-term rank-1 basis identity: for every symmetric matrix `M : Mat n`,
`∑_{i ≤ j} sharpRankOneCoeff M (i, j) * (v_{i,j} ⊗ v_{i,j}) = M`. -/
lemma sum_sharpRankOne_eq {n : ℕ} {M : Mat n} (hM : ∀ a b, M a b = M b a) (a b : Fin n) :
    ∑ p : UpperPair n, sharpRankOneCoeff M p * (sharpRankOneVec p a * sharpRankOneVec p b) = M a b := by
  by_cases hab : a = b
  · subst hab
    let diagA : UpperPair n := ⟨(a, a), le_rfl⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ diagA)]
    have hdiag_val : sharpRankOneCoeff M diagA * (sharpRankOneVec diagA a * sharpRankOneVec diagA a) =
        M a a - ∑ j ∈ Finset.univ.erase a, M a j := by
      simp [diagA, sharpRankOneCoeff, sharpRankOneVec, basisVector]
    rw [hdiag_val]
    -- The remaining nonzero terms in `univ.erase diagA` correspond bijectively to `j ∈ univ.erase a`.
    let pairOf (j : Fin n) : UpperPair n :=
      if h : a ≤ j then ⟨(a, j), h⟩ else ⟨(j, a), le_of_not_ge h⟩
    have hrest :
        ∑ p ∈ Finset.univ.erase diagA,
          sharpRankOneCoeff M p * (sharpRankOneVec p a * sharpRankOneVec p a) =
        ∑ j ∈ Finset.univ.erase a, M a j := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase diagA)
        (fun p : UpperPair n => p.val.1 = a ∨ p.val.2 = a)]
      have hzero :
          ∑ p ∈ (Finset.univ.erase diagA).filter (fun p : UpperPair n => ¬(p.val.1 = a ∨ p.val.2 = a)),
            sharpRankOneCoeff M p * (sharpRankOneVec p a * sharpRankOneVec p a) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hnot := (Finset.mem_filter.mp hp).2
        push Not at hnot
        have hvec0 : sharpRankOneVec p a = 0 := by
          unfold sharpRankOneVec
          split_ifs <;> simp [basisVector, Ne.symm hnot.1, Ne.symm hnot.2]
        rw [hvec0, zero_mul, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun p _ => if p.val.1 = a then p.val.2 else p.val.1) ?_ ?_ ?_ ?_
      · intro p hp
        have ⟨hpe, hor⟩ := Finset.mem_filter.mp hp
        have hpne : p ≠ diagA := Finset.ne_of_mem_erase hpe
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        split_ifs with h1
        · intro h2; apply hpne; exact Subtype.ext (Prod.ext h1 h2)
        · intro h2; exact h1 h2
      · intro p₁ hp₁ p₂ hp₂ heq
        have ⟨hp₁e, hor₁⟩ := Finset.mem_filter.mp hp₁
        have ⟨hp₂e, hor₂⟩ := Finset.mem_filter.mp hp₂
        have hne₁ : p₁.val.1 ≠ p₁.val.2 := by
          intro h; apply Finset.ne_of_mem_erase hp₁e
          rcases hor₁ with h1 | h2
          · exact Subtype.ext (Prod.ext h1 (h.symm.trans h1))
          · exact Subtype.ext (Prod.ext (h.trans h2) h2)
        have hne₂ : p₂.val.1 ≠ p₂.val.2 := by
          intro h; apply Finset.ne_of_mem_erase hp₂e
          rcases hor₂ with h1 | h2
          · exact Subtype.ext (Prod.ext h1 (h.symm.trans h1))
          · exact Subtype.ext (Prod.ext (h.trans h2) h2)
        have hlt₁ : p₁.val.1 < p₁.val.2 := lt_of_le_of_ne p₁.property hne₁
        have hlt₂ : p₂.val.1 < p₂.val.2 := lt_of_le_of_ne p₂.property hne₂
        by_cases h1 : p₁.val.1 = a <;> by_cases h2 : p₂.val.1 = a
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
        · simp only [h1, h2, ↓reduceIte] at heq
          exfalso
          have h2b : p₂.val.2 = a := hor₂.resolve_left h2
          rw [h1] at hlt₁; rw [h2b] at hlt₂; rw [← heq] at hlt₂
          exact lt_asymm hlt₁ hlt₂
        · simp only [h1, h2, ↓reduceIte] at heq
          exfalso
          have h1b : p₁.val.2 = a := hor₁.resolve_left h1
          rw [h1b] at hlt₁; rw [h2] at hlt₂; rw [heq] at hlt₁
          exact lt_asymm hlt₁ hlt₂
        · simp only [h1, h2, ↓reduceIte] at heq
          have h1b : p₁.val.2 = a := hor₁.resolve_left h1
          have h2b : p₂.val.2 = a := hor₂.resolve_left h2
          exact Subtype.ext (Prod.ext heq (h1b.trans h2b.symm))
      · intro j hj
        have hja : j ≠ a := Finset.ne_of_mem_erase hj
        refine ⟨pairOf j, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_erase]
          dsimp only [pairOf]
          split_ifs with haj
          · refine ⟨⟨?_, Finset.mem_univ _⟩, Or.inl rfl⟩
            intro heq; exact hja (congrArg (fun p : UpperPair n => p.val.2) heq)
          · refine ⟨⟨?_, Finset.mem_univ _⟩, Or.inr rfl⟩
            intro heq; exact hja (congrArg (fun p : UpperPair n => p.val.1) heq)
        · dsimp only [pairOf]
          by_cases haj : a ≤ j
          · simp [haj]
          · simp [haj, hja]
      · intro p hp
        have ⟨hpe, hor⟩ := Finset.mem_filter.mp hp
        have hne : p.val.1 ≠ p.val.2 := by
          intro h; apply Finset.ne_of_mem_erase hpe
          rcases hor with h1 | h2
          · exact Subtype.ext (Prod.ext h1 (h.symm.trans h1))
          · exact Subtype.ext (Prod.ext (h.trans h2) h2)
        have hvec : sharpRankOneVec p a = 1 := by
          unfold sharpRankOneVec
          rw [ite_eq_right hne]
          rcases hor with h1 | h2
          · have h2ne : p.val.2 ≠ a := fun h => hne (h1.trans h.symm)
            simp [basisVector, h1, Ne.symm h2ne]
          · have h1ne : p.val.1 ≠ a := fun h => hne (h.trans h2.symm)
            simp [basisVector, h2, Ne.symm h1ne]
        rw [hvec, mul_one, mul_one]
        unfold sharpRankOneCoeff
        rw [ite_eq_right hne]
        split_ifs with h1
        · rw [h1]
        · have h2 : p.val.2 = a := hor.resolve_left h1
          rw [h2, hM]
    rw [hrest]; ring
  · -- Off-diagonal `a ≠ b`: only `p₀ = (min a b, max a b)` survives!
    let p₀ : UpperPair n := ⟨(min a b, max a b), min_le_max⟩
    have hp₀_ne : p₀.val.1 ≠ p₀.val.2 := by
      dsimp only [p₀]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hab
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact Ne.symm hab
    rw [Finset.sum_eq_single p₀]
    · have hvec_a : sharpRankOneVec p₀ a = 1 := by
        unfold sharpRankOneVec
        rw [ite_eq_right hp₀_ne]
        dsimp only [p₀]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          simp [basisVector, hab]
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          simp [basisVector, hab]
      have hvec_b : sharpRankOneVec p₀ b = 1 := by
        unfold sharpRankOneVec
        rw [ite_eq_right hp₀_ne]
        dsimp only [p₀]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          simp [basisVector, Ne.symm hab]
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          simp [basisVector, Ne.symm hab]
      rw [hvec_a, hvec_b, mul_one, mul_one]
      unfold sharpRankOneCoeff
      rw [ite_eq_right hp₀_ne]
      dsimp only [p₀]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      · rw [min_eq_right hgt.le, max_eq_left hgt.le, hM]
    · intro p _ hpne
      have h0 : sharpRankOneVec p a * sharpRankOneVec p b = 0 := by
        unfold sharpRankOneVec
        by_cases h12 : p.val.1 = p.val.2
        · rw [ite_eq_left h12]
          by_cases ha : a = p.val.1
          · have hb : b ≠ p.val.1 := fun h => hab (ha.trans h.symm)
            simp [basisVector, Pi.single_apply, hb]
          · simp [basisVector, Pi.single_apply, ha]
        · rw [ite_eq_right h12]
          by_cases ha : a = p.val.1 ∨ a = p.val.2
          · by_cases hb : b = p.val.1 ∨ b = p.val.2
            · exfalso; apply hpne
              have hltp : p.val.1 < p.val.2 := lt_of_le_of_ne p.property h12
              rcases ha with rfl | rfl <;> rcases hb with h | h
              · exact absurd h.symm hab
              · subst h; exact Subtype.ext (Prod.ext (min_eq_left hltp.le).symm (max_eq_right hltp.le).symm)
              · subst h; exact Subtype.ext (Prod.ext (min_eq_right hltp.le).symm (max_eq_left hltp.le).symm)
              · exact absurd h.symm hab
            · push Not at hb
              have hvb : (basisVector p.val.1 + basisVector p.val.2) b = 0 := by
                simp [basisVector, hb.1, hb.2]
              rw [hvb, mul_zero]
          · push Not at ha
            have hva : (basisVector p.val.1 + basisVector p.val.2) a = 0 := by
              simp [basisVector, ha.1, ha.2]
            rw [hva, zero_mul]
      rw [h0, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Explicit rational congruence `B = I + (1 / (4n)) J` with inverse `B⁻¹ = I - (1 / (5n)) J`,
mapping `I_n` to `Bᵀ B = I_n + (9 / (16n)) J_n` whose EVERY `sharpRankOneCoeff` is `≥ 9 / (16n)`. -/
def sharpCong {n : ℕ} (hn : 0 < n) : R n ≃L[ℝ] R n :=
  let hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let fwd : R n →ₗ[ℝ] R n :=
    { toFun := fun v i => v i + (1 / (4 * (n : ℝ))) * ∑ k : Fin n, v k
      map_add' := fun u v => by
        funext i; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c v => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring }
  let inv : R n →ₗ[ℝ] R n :=
    { toFun := fun v i => v i - (1 / (5 * (n : ℝ))) * ∑ k : Fin n, v k
      map_add' := fun u v => by
        funext i; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c v => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := fwd
      invFun := inv
      left_inv := fun v => by
        funext i
        change (v i + (1 / (4 * (n : ℝ))) * ∑ k : Fin n, v k) -
          (1 / (5 * (n : ℝ))) * ∑ j : Fin n, (v j + (1 / (4 * (n : ℝ))) * ∑ k : Fin n, v k) = v i
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
        ring
      right_inv := fun v => by
        funext i
        change (v i - (1 / (5 * (n : ℝ))) * ∑ k : Fin n, v k) +
          (1 / (4 * (n : ℝ))) * ∑ j : Fin n, (v j - (1 / (5 * (n : ℝ))) * ∑ k : Fin n, v k) = v i
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
        ring }

lemma sharpCong_gram {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    ∑ k : Fin n, sharpCong hn (basisVector i) k * sharpCong hn (basisVector j) k =
      (if i = j then (1 : ℝ) else 0) + 9 / (16 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heval (a k : Fin n) :
      sharpCong hn (basisVector a) k = (if k = a then (1 : ℝ) else 0) + 1 / (4 * (n : ℝ)) := by
    change basisVector a k + (1 / (4 * (n : ℝ))) * ∑ l : Fin n, basisVector a l = _
    have hsum : ∑ l : Fin n, basisVector a l = 1 := by
      rw [Finset.sum_eq_single a]
      · simp [basisVector]
      · intro l _ hla; simp [basisVector, hla]
      · intro ha; exact (ha (Finset.mem_univ _)).elim
    rw [hsum, mul_one]
    simp [basisVector, Pi.single_apply]
  simp_rw [heval]
  have hexp : ∀ k : Fin n,
      ((if k = i then (1 : ℝ) else 0) + 1 / (4 * (n : ℝ))) *
        ((if k = j then (1 : ℝ) else 0) + 1 / (4 * (n : ℝ))) =
      ((if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) +
      (1 / (4 * (n : ℝ))) * (if k = i then (1 : ℝ) else 0) +
      (1 / (4 * (n : ℝ))) * (if k = j then (1 : ℝ) else 0) +
      (1 / (4 * (n : ℝ))) ^ 2 := fun k => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ k : Fin n, (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have h2 (a : Fin n) : ∑ k : Fin n, (if k = a then (1 : ℝ) else 0) = 1 := by simp
  rw [h1, h2 i, h2 j]
  field_simp [hn_pos.ne']
  ring

lemma sharpRankOneCoeff_target_ge {n : ℕ} (hn : 0 < n) (p : UpperPair n) :
    9 / (16 * (n : ℝ)) ≤
      sharpRankOneCoeff (fun i j => (if i = j then (1 : ℝ) else 0) + 9 / (16 * (n : ℝ))) p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold sharpRankOneCoeff
  split_ifs with h
  · have hsum : ∑ j ∈ Finset.univ.erase p.val.1,
        ((if p.val.1 = j then (1 : ℝ) else 0) + 9 / (16 * (n : ℝ))) =
        ((n : ℝ) - 1) * (9 / (16 * (n : ℝ))) := by
      have hcongr : ∀ j ∈ Finset.univ.erase p.val.1,
          ((if p.val.1 = j then (1 : ℝ) else 0) + 9 / (16 * (n : ℝ))) = 9 / (16 * (n : ℝ)) := by
        intro j hj; simp [Ne.symm (Finset.ne_of_mem_erase hj)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hsum]
    simp only [↓reduceIte]
    have hdiff : (1 + 9 / (16 * (n : ℝ)) - ((n : ℝ) - 1) * (9 / (16 * (n : ℝ)))) - 9 / (16 * (n : ℝ)) =
        (7 * (n : ℝ) + 9) / (16 * (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    have hnn : 0 ≤ (7 * (n : ℝ) + 9) / (16 * (n : ℝ)) := by positivity
    linarith
  · simp [h]

/-- **Sharp local rank-1 Gromov 75 decomposition** (`s_n = n(n+1)/2` terms, cutting `n²` nearly
in half and attaining the exact linear-map basis minimum): for ALL `n ≥ 1` and EVERY smooth
Riemannian metric germ `g` near `0 ∈ ℝⁿ`, `g` decomposes locally into `slots n` rank-1 weighted
pullbacks `g = ∑_{ν=0}^{s_n-1} ψ_ν² (f_ν)*δ` with `f_ν : ℝⁿ → ℝ¹`. -/
theorem local_decomp75_rank_one_sharp {n : ℕ} (hn : 1 ≤ n) {g : R n → Mat n} (hg : RiemannianAt g 0) :
    LocalWeightedPullbackDecomp g (slots n) (fun _ => 1) := by
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  obtain ⟨⟨U, hU_open, h0U, hg_sm⟩, hg_sym⟩ := hg.1
  have hsym0 : ∀ i j, g 0 i j = g 0 j i := hg_sym.self_of_nhds
  obtain ⟨A₀, hA₀⟩ := exists_congruence_flat hsym0 hg.2
  -- Compose `A = A₀ ∘ sharpCong hn0` so `Aᵀ g(0) A = I_n + (9 / (16n)) J_n`.
  let A : R n ≃L[ℝ] R n := (sharpCong hn0).trans A₀
  let M : R n → Mat n := fun x i j =>
    ∑ a : Fin n, ∑ b : Fin n, A (basisVector i) a * A (basisVector j) b * g x a b
  have hM_sm : ContDiffOn ℝ ∞ M U := by
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    exact contDiffOn_const.mul ((contDiffOn_pi.mp ((contDiffOn_pi.mp hg_sm) a)) b)
  have hM0 : M 0 = fun i j => (if i = j then (1 : ℝ) else 0) + 9 / (16 * (n : ℝ)) := by
    funext i j
    have hA_expand (v : R n) (a : Fin n) :
        A v a = ∑ k : Fin n, sharpCong hn0 v k * A₀ (basisVector k) a := by
      have hdecomp : sharpCong hn0 v = ∑ k : Fin n, sharpCong hn0 v k • basisVector k := by
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVector, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change A₀ (sharpCong hn0 v) a = _
      conv_lhs => rw [hdecomp]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [M]
    simp_rw [hA_expand]
    calc
      ∑ a : Fin n, ∑ b : Fin n,
          (∑ k : Fin n, sharpCong hn0 (basisVector i) k * A₀ (basisVector k) a) *
          (∑ l : Fin n, sharpCong hn0 (basisVector j) l * A₀ (basisVector l) b) * g 0 a b
        = ∑ k : Fin n, ∑ l : Fin n,
            sharpCong hn0 (basisVector i) k * sharpCong hn0 (basisVector j) l *
            (∑ a : Fin n, ∑ b : Fin n, A₀ (basisVector k) a * A₀ (basisVector l) b * g 0 a b) := by
          calc
            _ = ∑ a, ∑ b, ∑ k, ∑ l,
                  (sharpCong hn0 (basisVector i) k * sharpCong hn0 (basisVector j) l) *
                  (A₀ (basisVector k) a * A₀ (basisVector l) b * g 0 a b) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun l _ => by ring
            _ = ∑ a, ∑ k, ∑ b, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k, ∑ a, ∑ b, ∑ l, _ := Finset.sum_comm
            _ = ∑ k, ∑ a, ∑ l, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ a, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
      _ = ∑ k : Fin n, ∑ l : Fin n,
            sharpCong hn0 (basisVector i) k * sharpCong hn0 (basisVector j) l *
            Torus.flatMetric n k l := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [hA₀ k l]
      _ = ∑ k : Fin n, sharpCong hn0 (basisVector i) k * sharpCong hn0 (basisVector j) k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp [Torus.flatMetric]
          · intro l _ hlk; simp [Torus.flatMetric, Ne.symm hlk]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
      _ = (if i = j then (1 : ℝ) else 0) + 9 / (16 * (n : ℝ)) := sharpCong_gram hn0 i j
  have hM_cont : ContinuousAt M 0 := (hM_sm.contDiffAt (hU_open.mem_nhds h0U)).continuousAt
  let c0 : ℝ := 9 / (32 * (n : ℝ))
  have hc0_pos : 0 < c0 := by positivity
  have hcoeff_ev : ∀ p : UpperPair n, ∀ᶠ x in 𝓝 (0 : R n), c0 < sharpRankOneCoeff (M x) p := by
    intro p
    have hcont_c : ContinuousAt (fun x => sharpRankOneCoeff (M x) p) 0 := by
      have hM_cd : ContDiffAt ℝ ∞ M 0 := hM_sm.contDiffAt (hU_open.mem_nhds h0U)
      have hM_entry (a b : Fin n) : ContDiffAt ℝ ∞ (fun x => M x a b) 0 :=
        ((contDiff_apply ℝ (fun _ : Fin n => ℝ) b).comp
          (contDiff_apply ℝ (fun _ : Fin n => Fin n → ℝ) a)).contDiffAt.comp 0 hM_cd
      have hcd_c : ContDiffAt ℝ ∞ (fun x => sharpRankOneCoeff (M x) p) 0 := by
        unfold sharpRankOneCoeff
        split_ifs
        · exact (hM_entry p.val.1 p.val.1).sub (ContDiffAt.sum fun j _ => hM_entry p.val.1 j)
        · exact hM_entry p.val.1 p.val.2
      exact hcd_c.continuousAt
    have hlt0 : c0 < sharpRankOneCoeff (M 0) p := by
      rw [hM0]
      have hstrict : c0 < 9 / (16 * (n : ℝ)) := by
        dsimp only [c0]
        have : (9 : ℝ) / (32 * (n : ℝ)) = (1 / 2) * (9 / (16 * (n : ℝ))) := by ring
        rw [this]
        have hpos : (0 : ℝ) < 9 / (16 * (n : ℝ)) := by positivity
        linarith
      exact hstrict.trans_le (sharpRankOneCoeff_target_ge hn0 p)
    exact hcont_c.eventually (Ioi_mem_nhds hlt0)
  have hall_ev : ∀ᶠ x in 𝓝 (0 : R n),
      x ∈ U ∧ (∀ a b, g x a b = g x b a) ∧ ∀ p : UpperPair n, c0 < sharpRankOneCoeff (M x) p := by
    have hfin : ∀ᶠ x in 𝓝 (0 : R n), ∀ p : UpperPair n, c0 < sharpRankOneCoeff (M x) p :=
      Filter.eventually_all.mpr hcoeff_ev
    exact ((hU_open.eventually_mem h0U).and hg_sym).and hfin |>.mono fun x hx =>
      ⟨hx.1.1, hx.1.2, hx.2⟩
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.eventually_nhds_iff_ball.mp hall_ev
  let r : ℝ := R₀ / 3
  have hr_pos : 0 < r := by positivity
  let χ : ContDiffBump (0 : R n) := ⟨r, 2 * r, hr_pos, by linarith⟩
  let W : UpperPair n → R n → ℝ := fun p x => χ x * sharpRankOneCoeff (M x) p + (1 - χ x) * c0
  have hW_pos : ∀ p x, 0 < W p x := by
    intro p x
    by_cases hx : x ∈ ball (0 : R n) (2 * r)
    · have hxR : x ∈ ball (0 : R n) R₀ := Metric.ball_subset_ball (by dsimp only [r]; linarith) hx
      have hgt : c0 < sharpRankOneCoeff (M x) p := (hR₀_sub x hxR).2.2 p
      have hχ0 : 0 ≤ χ x := χ.nonneg' x
      have hχ1 : χ x ≤ 1 := χ.le_one
      dsimp only [W]; nlinarith
    · have hχ0 : χ x = 0 := χ.zero_of_le_dist (by simpa [Metric.mem_ball] using hx)
      simp [W, hχ0, hc0_pos]
  have hW_sm : ∀ p, ContDiff ℝ ∞ (W p) := by
    intro p
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball (0 : R n) R₀
    · have hMx : ContDiffAt ℝ ∞ M x :=
        hM_sm.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy => (hR₀_sub y hy).1)
      have hcoeff_sm : ContDiffAt ℝ ∞ (fun y => sharpRankOneCoeff (M y) p) x := by
        unfold sharpRankOneCoeff
        split_ifs
        · exact ((contDiffAt_pi.mp ((contDiffAt_pi.mp hMx) p.val.1)) p.val.1).sub
            (ContDiffAt.sum fun j _ => (contDiffAt_pi.mp ((contDiffAt_pi.mp hMx) p.val.1)) j)
        · exact (contDiffAt_pi.mp ((contDiffAt_pi.mp hMx) p.val.1)) p.val.2
      exact (χ.contDiff.contDiffAt.mul hcoeff_sm).add
        ((contDiffAt_const.sub χ.contDiff.contDiffAt).mul contDiffAt_const)
    · have hdist : 2 * r < dist x (0 : R n) := by
        have hle : R₀ ≤ dist x (0 : R n) := by simpa [Metric.mem_ball] using hx
        dsimp only [r]; linarith
      have heq : W p =ᶠ[𝓝 x] fun _ => c0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
          (Ioi_mem_nhds hdist)] with y hy
        have hχ0 : χ y = 0 := χ.zero_of_le_dist (le_of_lt hy)
        simp [W, hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  let ψPair : UpperPair n → R n → ℝ := fun p x => Real.sqrt (W p x)
  have hψPair_sm : ∀ p, ContDiff ℝ ∞ (ψPair p) := fun p =>
    contDiff_iff_contDiffAt.mpr fun x => (hW_sm p).contDiffAt.sqrt (hW_pos p x).ne'
  let linMap : UpperPair n → (R n →L[ℝ] R 1) := fun p =>
    LinearMap.toContinuousLinearMap
      { toFun := fun v _ => ∑ k : Fin n, sharpRankOneVec p k * A.symm v k
        map_add' := fun v w => by funext _; simp [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by funext _; simp [map_smul, Finset.mul_sum, mul_left_comm] }
  let fPair : UpperPair n → R n → R 1 := fun p x => linMap p x
  have hfPair_sm : ∀ p, ContDiff ℝ ∞ (fPair p) := fun p => (linMap p).contDiff
  have hphi_pair : ∀ p x a b,
      phi (fPair p) x a b =
        (∑ k : Fin n, sharpRankOneVec p k * A.symm (basisVector a) k) *
        (∑ l : Fin n, sharpRankOneVec p l * A.symm (basisVector b) l) := by
    intro p x a b
    rw [phi, pair_eq, Fin.sum_univ_one]
    have hfd : fderiv ℝ (fPair p) x = linMap p := (linMap p).fderiv
    rw [hfd]; rfl
  let e : UpperPair n ≃ Fin (slots n) := Fintype.equivFinOfCardEq (card_upperPair n)
  refine ⟨r, hr_pos, fun ν => ψPair (e.symm ν), fun ν => fPair (e.symm ν),
    fun ν => hψPair_sm _, fun ν => hfPair_sm _, fun x hx => ?_⟩
  have hxR : x ∈ ball (0 : R n) R₀ := Metric.ball_subset_ball (by dsimp only [r]; linarith) hx
  have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hMsym : ∀ k l, M x k l = M x l k := fun k l => by
    dsimp only [M]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [(hR₀_sub x hxR).2.1 b a]; ring
  have hAA : ∀ (a c : Fin n),
      ∑ k : Fin n, A.symm (basisVector a) k * A (basisVector k) c = if c = a then 1 else 0 := by
    intro a c
    have h1 := congrFun (A.apply_symm_apply (basisVector a)) c
    have hlin : A (A.symm (basisVector a)) c =
        ∑ k : Fin n, A.symm (basisVector a) k * A (basisVector k) c := by
      have hdecomp : A.symm (basisVector a) = ∑ k : Fin n, A.symm (basisVector a) k • basisVector k := by
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVector, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hdecomp]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hlin, h1]
    simp [basisVector, Pi.single_apply]
  funext a b
  rw [Finset.sum_apply, Finset.sum_apply]
  have hreidx :
      ∑ ν : Fin (slots n), ((ψPair (e.symm ν) x) ^ 2 • phi (fPair (e.symm ν)) x) a b =
      ∑ p : UpperPair n, sharpRankOneCoeff (M x) p * phi (fPair p) x a b := by
    refine Fintype.sum_equiv e.symm _ _ fun ν => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ψPair]
    rw [Real.sq_sqrt (hW_pos _ x).le]
    simp only [W, hχ1, one_mul, sub_self, zero_mul, add_zero]
  rw [hreidx]
  simp_rw [hphi_pair]
  have hswap :
      ∑ p : UpperPair n, sharpRankOneCoeff (M x) p *
          ((∑ k : Fin n, sharpRankOneVec p k * A.symm (basisVector a) k) *
           (∑ l : Fin n, sharpRankOneVec p l * A.symm (basisVector b) l)) =
      ∑ k : Fin n, ∑ l : Fin n,
          (∑ p : UpperPair n, sharpRankOneCoeff (M x) p * (sharpRankOneVec p k * sharpRankOneVec p l)) *
            (A.symm (basisVector a) k * A.symm (basisVector b) l) := by
    calc
      _ = ∑ p, ∑ k, ∑ l,
            sharpRankOneCoeff (M x) p * (sharpRankOneVec p k * sharpRankOneVec p l) *
              (A.symm (basisVector a) k * A.symm (basisVector b) l) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k, ∑ p, ∑ l, _ := Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ p, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
  rw [hswap]
  simp_rw [sum_sharpRankOne_eq hMsym]
  symm
  calc
    ∑ k : Fin n, ∑ l : Fin n, M x k l * (A.symm (basisVector a) k * A.symm (basisVector b) l)
      = ∑ c : Fin n, ∑ d : Fin n,
          (∑ k : Fin n, A.symm (basisVector a) k * A (basisVector k) c) *
          (∑ l : Fin n, A.symm (basisVector b) l * A (basisVector l) d) * g x c d := by
        calc
          _ = ∑ k, ∑ l, ∑ c, ∑ d,
                (A.symm (basisVector a) k * A (basisVector k) c) *
                (A.symm (basisVector b) l * A (basisVector l) d) * g x c d := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              dsimp only [M]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun d _ => by ring
          _ = ∑ k, ∑ c, ∑ l, ∑ d, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c, ∑ k, ∑ l, ∑ d, _ := Finset.sum_comm
          _ = ∑ c, ∑ k, ∑ d, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c, ∑ d, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ c : Fin n, ∑ d : Fin n,
          (if c = a then (1 : ℝ) else 0) * (if d = b then (1 : ℝ) else 0) * g x c d := by
        simp_rw [hAA]
    _ = g x a b := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro d _ hdb; simp [hdb]
          · intro hb; exact (hb (Finset.mem_univ _)).elim
        · intro c _ hca
          exact Finset.sum_eq_zero fun d _ => by simp [hca]
        · intro ha; exact (ha (Finset.mem_univ _)).elim

/-- **Sharp global rank-1 Gromov 75 decomposition** (`(n + 1) * s_n` terms, cutting `(n + 1) n²`
nearly in half): for ALL `n ≥ 1` and EVERY smooth Riemannian metric `g` on EVERY smooth
`n`-manifold `M`, `g` admits a global `(n + 1) * slots n`-term rank-1 weighted pullback
decomposition `g = ∑ ψ_ν² (f_ν)*δ` with scalar maps `f_ν : M → ℝ¹`. -/
theorem decomp75_rank_one_sharp {n : ℕ} (hn : 1 ≤ n)
    {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {g : Tensors n M} (hg : RiemannianTensor g) :
    WeightedPullbackDecomp M g ((n + 1) * slots n) (fun _ => 1) := by
  have hloc_decomp : ∀ p₀ : M, ∃ (r : ℝ) (ψ : Fin (slots n) → R n → ℝ) (Φ : Fin (slots n) → R n → R 1),
      0 < r ∧ (∀ μ, ContDiff ℝ ∞ (ψ μ)) ∧ (∀ μ, ContDiff ℝ ∞ (Φ μ)) ∧
      ∀ z ∈ ball (0 : R n) r,
        g ⟨chartAt (R n) p₀, chart_mem_atlas _ _⟩ (chartAt (R n) p₀ p₀ + z) =
          ∑ μ : Fin (slots n), (ψ μ z) ^ 2 • phi (Φ μ) z := by
    intro p₀
    let c₀ : Chart n M := ⟨chartAt (R n) p₀, chart_mem_atlas _ _⟩
    let y₀ : R n := c₀.val p₀
    have hy₀ : y₀ ∈ c₀.val.target := c₀.val.map_source (mem_chart_source (R n) p₀)
    let g₀ : R n → Mat n := fun z => g c₀ (y₀ + z)
    have hg₀ : RiemannianAt g₀ 0 := by
      let W : Set (R n) := (fun z => y₀ + z) ⁻¹' c₀.val.target
      have hW_open : IsOpen W := c₀.val.open_target.preimage (continuous_const.add continuous_id)
      have h0W : (0 : R n) ∈ W := by simpa [W] using hy₀
      refine ⟨⟨⟨W, hW_open, h0W, ?_⟩, ?_⟩, ?_⟩
      · exact (hg.1.1 c₀).comp (contDiff_const.add contDiff_id).contDiffOn (fun z hz => hz)
      · filter_upwards [hW_open.eventually_mem h0W] with z hz
        exact hg.1.2.1 c₀ (y₀ + z) hz
      · intro v hv
        simpa [g₀] using hg.2 c₀ y₀ hy₀ v hv
    obtain ⟨r, hr, ψ, Φ, hψ, hΦ, heq⟩ := local_decomp75_rank_one_sharp hn hg₀
    exact ⟨r, ψ, Φ, hr, hψ, hΦ, heq⟩
  choose r ψLoc Φ hr hψLoc hΦ hEqLoc using hloc_decomp
  let U : M → Set M := fun p₀ =>
    (chartAt (R n) p₀).source ∩ (chartAt (R n) p₀) ⁻¹' ball (chartAt (R n) p₀ p₀) (r p₀)
  have hU_open : ∀ p₀, IsOpen (U p₀) := fun p₀ =>
    (chartAt (R n) p₀).continuousOn.isOpen_inter_preimage (chartAt (R n) p₀).open_source isOpen_ball
  have hU_mem : ∀ p₀, p₀ ∈ U p₀ := fun p₀ =>
    ⟨mem_chart_source (R n) p₀, Metric.mem_ball_self (hr p₀)⟩
  have hU_sub : ∀ p₀, U p₀ ⊆ (chartAt (R n) p₀).source := fun _ => Set.inter_subset_left
  obtain ⟨C, u, hchart, hLsub⟩ := exists_cover_sub U hU_open hU_mem hU_sub
  choose F hF_sm hF_met using fun j μ =>
    extend_shifted_map C j (chartAt (R n) (u j) (u j)) (Φ (u j) μ) (hΦ (u j) μ)
  choose χC hχC_sm hχC_one hχC_zero using fun j => C.cutoff j
  let φ : ℕ → Fin (slots n) → M → ℝ := fun j μ p =>
    χC j p * ψLoc (u j) μ ((C.chart j).val p - chartAt (R n) (u j) (u j))
  have hφ_sm : ∀ j μ, SmoothScalar n (φ j μ) := by
    intro j μ
    refine extend_local_scalar (C.chart j) (C.large j).isClosed (C.inside j)
      (fun p hp => by simp [φ, hχC_zero j p hp]) fun x => ?_
    have heq : (φ j μ ∘ (C.chart j).val.symm) =ᶠ[𝓝 x.val]
        fun y => χC j ((C.chart j).val.symm y) *
          ψLoc (u j) μ (y - chartAt (R n) (u j) (u j)) := by
      filter_upwards [(C.chart j).val.eventually_right_inverse x.property] with y hy
      simp [φ, hy]
    have hsm : ContDiffAt ℝ ∞
        (fun y => χC j ((C.chart j).val.symm y) *
          ψLoc (u j) μ (y - chartAt (R n) (u j) (u j))) x.val :=
      (hχC_sm j (C.chart j) x).mul
        ((hψLoc (u j) μ).contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const))
    exact hsm.congr_of_eventuallyEq heq
  refine decomp75_glue_colored C g finProdFinEquiv φ F hφ_sm hF_sm ?_
  intro j c x hx hpK
  have ho : x ∈ overlap c (C.chart j) := ⟨hx, C.small_inside j hpK⟩
  refine pullback_sum_chart_eq hg.1 (hF_sm j) ho (fun μ => (φ j μ (c.val.symm x)) ^ 2) ?_
  have hpL : c.val.symm x ∈ C.L j := interior_subset (C.nested j hpK)
  have hpU : c.val.symm x ∈ U (u j) := hLsub j hpL
  have hdist : (chartAt (R n) (u j)) (c.val.symm x) - chartAt (R n) (u j) (u j) ∈
      ball (0 : R n) (r (u j)) := by
    simpa [Metric.mem_ball, dist_eq_norm, U] using hpU.2
  have hχ1 : χC j (c.val.symm x) = 1 := (hχC_one j (c.val.symm x) hpK).self_of_nhds
  have heq := hEqLoc (u j) _ hdist
  rw [add_sub_cancel] at heq
  rw [hchart j]
  rw [heq]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hmet := hF_met j μ (c.val.symm x) hpK
  rw [hchart j] at hmet
  rw [hmet]
  simp only [φ, hχ1, one_mul, hchart j]

end SharpRankOne

end Gromov.LocalDecomp.Decomp75
end
