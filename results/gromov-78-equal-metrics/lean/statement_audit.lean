import gromov.equal_metrics.statement
import gromov.atlas

/-!
Independent audit of the new definitions in `Gromov.EqualMetrics.Statement` against Mathlib.
Run BEFORE proving the main theorems:
  `lake env lean --root=78-metrics/lean 78-metrics/lean/statement_audit.lean`
No proof module from `78-equal-metrics` or `lorentzian-lifting` is imported here.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Topology Set Matrix Gromov Gromov.Targets Gromov.Lorentz Gromov.EqualMetrics

namespace EqualMetricsStatementAudit

variable {n n₀ q k : ℕ} {M M₀ : Type}
  [TopologicalSpace M] [ChartedSpace (R n) M]
  [TopologicalSpace M₀] [ChartedSpace (R n₀) M₀]

/-! ### 1. Faà di Bruno jet action `jetComp` and `OmegaInvLoc` -/

/-- `jetComp` agrees with actual Mathlib composition of smooth maps via `iteratedFDeriv_comp`. -/
theorem jetComp_eq_jet_comp {g : R n → R q} {f : R n → R n} {x : R n}
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    jetComp (jet k g (f x)) (jet k f x) = jet k (g ∘ f) x := by
  funext i
  change (towerToSeries (jet k g (f x))).taylorComp (towerToSeries (jet k f x)) i.val =
    iteratedFDeriv ℝ i.val (g ∘ f) x
  rw [iteratedFDeriv_comp hg hf (by simp)]
  simp only [FormalMultilinearSeries.taylorComp]
  refine Finset.sum_congr rfl fun c _ => ?_
  ext v
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  have hcl : c.length ≤ k := c.length_le.trans (Nat.lt_succ_iff.mp i.isLt)
  have hcp : ∀ j, c.partSize j ≤ k := fun j => (c.partSize_le j).trans (Nat.lt_succ_iff.mp i.isLt)
  simp only [towerToSeries, hcl, hcp, ↓reduceDIte, jet, ftaylorSeries]

/-- `jetComp` with the identity jet `jet k id 0` is the identity on ALL of `Tower n k (R q)`. -/
theorem jetComp_id (z : Tower n k (R q)) :
    jetComp z (jet k (id : R n → R n) 0) = z := by
  funext i
  change (towerToSeries z).taylorComp (towerToSeries (jet k (id : R n → R n) 0)) i.val = z i
  simp only [FormalMultilinearSeries.taylorComp]
  have hid_ge2 : ∀ m : ℕ, 2 ≤ m → iteratedFDeriv ℝ m (id : R n → R n) 0 = 0 := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 2 + d = (d + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right]
    have hf : fderiv ℝ (id : R n → R n) = fun _ => ContinuousLinearMap.id ℝ (R n) :=
      funext fun _ => fderiv_id
    rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]
    simp
  have hterm : ∀ c : OrderedFinpartition i.val,
      (towerToSeries z).compAlongOrderedFinpartition
        (towerToSeries (jet k (id : R n → R n) 0)) c =
      if ∀ j : Fin c.length, c.partSize j = 1 then
        (towerToSeries z).compAlongOrderedFinpartition
          (towerToSeries (jet k (id : R n → R n) 0)) c
      else 0 := by
    intro c
    split_ifs with h1
    · rfl
    · push Not at h1
      obtain ⟨j, hj⟩ := h1
      have hpos : 0 < c.partSize j := c.partSize_pos j
      have hge2 : 2 ≤ c.partSize j := by omega
      refine ContinuousMultilinearMap.ext fun v => ?_
      simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply, zero_apply]
      have hzero : towerToSeries (jet k (id : R n → R n) 0) (c.partSize j)
          (v ∘ c.emb j) = 0 := by
        have hle : c.partSize j ≤ k := (c.partSize_le j).trans (Nat.lt_succ_iff.mp i.isLt)
        simp only [towerToSeries, hle, ↓reduceDIte, jet, hid_ge2 _ hge2, zero_apply]
      exact (towerToSeries z c.length).map_coord_zero
        (m := fun l => towerToSeries (jet k (id : R n → R n) 0) (c.partSize l) (v ∘ c.emb l)) j hzero
  let atomic : OrderedFinpartition i.val := OrderedFinpartition.atomic i.val
  have hatomic_unique : ∀ c : OrderedFinpartition i.val,
      (∀ j : Fin c.length, c.partSize j = 1) → c = atomic := by
    intro c hc
    have hsurj_e : Function.Surjective (fun j : Fin c.length => c.emb j ⟨0, c.partSize_pos j⟩) := by
      intro x
      obtain ⟨j, r, hr⟩ := c.cover x
      have hr0 : r = ⟨0, c.partSize_pos j⟩ := Fin.ext (by have := r.isLt; have := hc j; omega)
      exact ⟨j, by simpa [hr0] using hr⟩
    have hlen_ge : i.val ≤ c.length := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj_e
    have hlen : c.length = i.val := le_antisymm c.length_le hlen_ge
    have hemb_strict : StrictMono (fun j : Fin c.length => c.emb j ⟨0, c.partSize_pos j⟩) := by
      have hp := c.parts_strictMono
      have hfn : (fun j : Fin c.length => c.emb j ⟨c.partSize j - 1, Nat.sub_one_lt_of_lt (c.partSize_pos j)⟩) =
          (fun j : Fin c.length => c.emb j ⟨0, c.partSize_pos j⟩) := by
        funext j; congr 1; apply Fin.ext; simp [hc j]
      rwa [hfn] at hp
    have hemb_eq : ∀ a : Fin c.length, (c.emb a ⟨0, c.partSize_pos a⟩).val = a.val := by
      let e : Fin i.val → Fin i.val := fun x =>
        c.emb ⟨x.val, by omega⟩ ⟨0, c.partSize_pos _⟩
      have he : StrictMono e := fun a b hab => hemb_strict hab
      have hbij : Function.Bijective e := ⟨he.injective, Finite.injective_iff_surjective.mp he.injective⟩
      have hle_id : ∀ x : Fin i.val, x.val ≤ (e x).val := fun x => he.id_le x
      have hsum_eq : ∑ x : Fin i.val, (e x).val = ∑ x : Fin i.val, x.val :=
        Fintype.sum_bijective e hbij _ _ (fun _ => rfl)
      have heq_all : ∀ x : Fin i.val, (e x).val = x.val := by
        intro x
        have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
          (f := fun y : Fin i.val => y.val) (g := fun y : Fin i.val => (e y).val)
          (fun y _ => hle_id y)).mp hsum_eq.symm
        exact (h x (Finset.mem_univ x)).symm
      intro a
      exact heq_all ⟨a.val, by omega⟩
    cases c with
    | mk clen cps cpos cemb cemb_s cparts cdisj ccov =>
      dsimp only at hlen hc hemb_eq
      subst hlen
      have hps_eq : cps = fun _ => 1 := funext hc
      subst hps_eq
      have hemb_fn : cemb = fun m _ => m := by
        funext m r
        have hr0 : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := r.isLt; exact Nat.lt_one_iff.mp this)
        subst hr0
        exact Fin.ext (hemb_eq m)
      subst hemb_fn
      rfl
  rw [Finset.sum_eq_single_of_mem atomic (Finset.mem_univ atomic)]
  · refine ContinuousMultilinearMap.ext fun v => ?_
    simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
    have hle : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    have harg : (fun j : Fin i.val =>
        towerToSeries (jet k (id : R n → R n) 0) (atomic.partSize j) (v ∘ atomic.emb j)) =
        fun j : Fin i.val => v j := by
      funext j
      have hle1 : 1 ≤ k := by have := j.isLt; omega
      change towerToSeries (jet k (id : R n → R n) 0) 1 (v ∘ atomic.emb j) = v j
      simp only [towerToSeries, hle1, ↓reduceDIte, jet, iteratedFDeriv_one_apply, fderiv_id,
        ContinuousLinearMap.id_apply, atomic, OrderedFinpartition.atomic_emb]
      rfl
    change (towerToSeries z i.val)
      (fun j : Fin i.val =>
        towerToSeries (jet k (id : R n → R n) 0) (atomic.partSize j) (v ∘ atomic.emb j)) =
      z i v
    rw [harg]
    simp only [towerToSeries, hle, ↓reduceDIte]
  · intro c _ hne
    rw [hterm c, ite_eq_right]
    intro hall
    exact hne (hatomic_unique c hall)

/-- `z ↦ jetComp z ψ` is continuous on `Tower n k (R q)` for every fixed `ψ`. -/
theorem jetComp_continuous (ψ : Tower n k (R n)) :
    Continuous (fun z : Tower n k (R q) => jetComp z ψ) := by
  refine continuous_pi fun i => ?_
  change Continuous (fun z : Tower n k (R q) =>
    ∑ c : OrderedFinpartition i.val,
      (towerToSeries z).compAlongOrderedFinpartition (towerToSeries ψ) c)
  have hsum : ∀ (s : Finset (OrderedFinpartition i.val)),
      Continuous (fun z : Tower n k (R q) =>
        ∑ c ∈ s, (towerToSeries z).compAlongOrderedFinpartition (towerToSeries ψ) c) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert c s hcs ih =>
      simp_rw [Finset.sum_insert hcs]
      refine Continuous.add ?_ ih
      let B := c.compAlongOrderedFinpartitionL ℝ (R n) (R n) (R q)
      have hcl : c.length ≤ k := c.length_le.trans (Nat.lt_succ_iff.mp i.isLt)
      have hproj : Continuous (fun z : Tower n k (R q) => towerToSeries z c.length) := by
        simp only [towerToSeries, hcl, ↓reduceDIte]
        exact continuous_apply (⟨c.length, Nat.lt_succ_of_le hcl⟩ : Fin (k + 1))
      have hconst : Continuous (fun _ : Tower n k (R q) =>
          fun j : Fin c.length => towerToSeries ψ (c.partSize j)) := continuous_const
      exact B.continuous_uncurry_of_multilinear.comp (hproj.prodMk hconst)
  exact hsum Finset.univ

/-- `OmegaInvLoc S` is OPEN in `Tower n k (R q)` and contains `S.domain`. -/
theorem omegaInvLoc_isOpen_and_contains {η : Sig q} (S : MachineSig (n := n) η k) :
    IsOpen (OmegaInvLoc S) ∧ S.domain ⊆ OmegaInvLoc S := by
  constructor
  · have heq : OmegaInvLoc S =
        ⋃ (φ : {φ : OpenPartialHomeomorph (R n) (R n) //
            (0 : R n) ∈ φ.source ∧ φ 0 = 0 ∧
            ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target}),
          (fun z : Tower n k (R q) => jetComp z (jet k φ.val.symm 0)) ⁻¹' S.domain := by
      ext z
      simp [OmegaInvLoc, Set.mem_iUnion, Subtype.exists, and_assoc]
    rw [heq]
    refine isOpen_iUnion fun φ => S.isOpen.preimage (jetComp_continuous _)
  · intro z hz
    refine ⟨OpenPartialHomeomorph.refl (R n), trivial, rfl, contDiffOn_id, contDiffOn_id, ?_⟩
    simpa [jetComp_id] using hz

section ManifoldOmegaAudit
variable [IsManifold 𝓘(ℝ, R n) ∞ M]

private lemma mem_contDiffGroupoid_iff {e : OpenPartialHomeomorph (R n) (R n)} :
    e ∈ contDiffGroupoid ∞ 𝓘(ℝ, R n) ↔
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]

/-- Helper: chart-to-chart transition centered at 0 as an `OpenPartialHomeomorph`. -/
private def centeredMaxTransition (c d : OpenPartialHomeomorph M (R n)) {x : R n} :
    OpenPartialHomeomorph (R n) (R n) :=
  let shiftX := (Homeomorph.addRight x).toOpenPartialHomeomorph
  let shiftY := (Homeomorph.addRight (-d (c.symm x))).toOpenPartialHomeomorph
  ((shiftX.trans c.symm).trans d).trans shiftY

/-- Exact equivalence between `RegularInv` and existence of a smooth chart in Mathlib's
`IsManifold.maximalAtlas` around every point y ∈ U where the k-jet lies in `S.domain`. -/
theorem regularInv_iff_maximalAtlas {η : Sig q} (S : MachineSig (n := n) η k)
    {U : Set M} {X : M → R q} (hX : SmoothMap n X) :
    RegularInv S U X ↔
      ∀ y ∈ U, ∃ d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M,
        y ∈ d.source ∧ jet k (X ∘ d.symm) (d y) ∈ S.domain := by
  constructor
  · intro hreg y hyU
    let c : Chart n M := ⟨chartAt (R n) y, chart_mem_atlas _ _⟩
    have hyc : y ∈ c.val.source := mem_chart_source _ _
    have hxc : c.val y ∈ c.val.target := c.val.map_source hyc
    have hsymm : c.val.symm (c.val y) = y := c.val.left_inv hyc
    obtain ⟨φ, h0src, h0val, hφsm, hφinv, hmem⟩ := hreg c (c.val y) hxc (by rwa [hsymm])
    let shiftNeg := (Homeomorph.addRight (-c.val y)).toOpenPartialHomeomorph
    let d : OpenPartialHomeomorph M (R n) := (c.val.trans shiftNeg).trans φ
    have hd_mem : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := by
      have hshift_mem : shiftNeg ∈ contDiffGroupoid ∞ 𝓘(ℝ, R n) := by
        rw [mem_contDiffGroupoid_iff]
        exact ⟨(contDiff_id.add contDiff_const).contDiffOn,
          (contDiff_id.sub contDiff_const).contDiffOn⟩
      have hφ_mem : φ ∈ contDiffGroupoid ∞ 𝓘(ℝ, R n) :=
        mem_contDiffGroupoid_iff.mpr ⟨hφsm, hφinv⟩
      let ψ : OpenPartialHomeomorph (R n) (R n) := shiftNeg.trans φ
      have hψ_mem : ψ ∈ contDiffGroupoid ∞ 𝓘(ℝ, R n) :=
        (contDiffGroupoid ∞ 𝓘(ℝ, R n)).trans hshift_mem hφ_mem
      have hc_max : c.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M :=
        IsManifold.subset_maximalAtlas c.property
      have hd_eq : d = c.val.trans ψ := OpenPartialHomeomorph.trans_assoc _ _ _
      rw [hd_eq]
      refine mem_maximalAtlas_iff.mpr fun e he => ?_
      have hce := mem_maximalAtlas_iff.mp hc_max e he
      constructor
      · have h1 : (c.val.trans ψ).symm.trans e = ψ.symm.trans (c.val.symm.trans e) := by
          rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
        rw [h1]
        exact (contDiffGroupoid ∞ 𝓘(ℝ, R n)).trans ((contDiffGroupoid ∞ 𝓘(ℝ, R n)).symm hψ_mem) hce.1
      · have h2 : e.symm.trans (c.val.trans ψ) = (e.symm.trans c.val).trans ψ := by
          rw [OpenPartialHomeomorph.trans_assoc]
        rw [h2]
        exact (contDiffGroupoid ∞ 𝓘(ℝ, R n)).trans hce.2 hψ_mem
    have hyd : y ∈ d.source := by
      simp [d, shiftNeg, hyc, h0src]
    have hdy : d y = 0 := by
      simp [d, shiftNeg, h0val]
    refine ⟨d, hd_mem, hyd, ?_⟩
    rw [hdy]
    have h0tgt : (0 : R n) ∈ φ.target := by rw [← h0val]; exact φ.map_source h0src
    have hφsymm0 : φ.symm 0 = 0 := by
      conv_lhs => rw [← h0val]
      exact φ.left_inv h0src
    have hX0 : ContDiffAt ℝ ∞ (localMap X c) (0 + c.val y) := by
      simpa using patch_of_map hX c ⟨c.val y, hxc⟩
    have hXshift : ContDiffAt ℝ ∞ (fun u => localMap X c (u + c.val y)) 0 :=
      ContDiffAt.comp (g := localMap X c) (f := fun u : R n => u + c.val y) 0
        hX0 (contDiffAt_id.add contDiffAt_const)
    have hjet_shift : jet k (localMap X c) (c.val y) =
        jet k (fun u => localMap X c (u + c.val y)) 0 := by
      funext i
      simp only [jet, iteratedFDeriv_comp_add_right, zero_add]
    have hφsymm_at0 : ContDiffAt ℝ ∞ φ.symm 0 :=
      (hφinv 0 h0tgt).contDiffAt (φ.open_target.mem_nhds h0tgt)
    have hcomp_eq : ((fun u => localMap X c (u + c.val y)) ∘ φ.symm) =ᶠ[𝓝 (0 : R n)]
        (X ∘ d.symm) := by
      filter_upwards [φ.open_target.mem_nhds h0tgt] with w hw
      simp only [Function.comp_apply, localMap, d, shiftNeg, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_apply]
      change X (c.val.symm (φ.symm w + c.val y)) = X (c.val.symm ((Homeomorph.addRight (-c.val y)).symm (φ.symm w)))
      simp [Homeomorph.addRight]
    have hjet_eq : jet k (X ∘ d.symm) 0 = jetComp (jet k (localMap X c) (c.val y)) (jet k φ.symm 0) := by
      have hj := jetComp_eq_jet_comp (k := k) (by simpa [hφsymm0] using hXshift) hφsymm_at0
      rw [hφsymm0] at hj
      rw [hjet_shift, hj]
      funext i
      exact (hcomp_eq.symm.iteratedFDeriv ℝ i.val).eq_of_nhds
    rw [hjet_eq]
    exact hmem
  · intro hmax c x hx hyU
    obtain ⟨d, hd_max, hdy, hdjet⟩ := hmax (c.val.symm x) hyU
    let y : R n := d (c.val.symm x)
    let φ := centeredMaxTransition c.val d (x := x)
    have hc_max : c.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := IsManifold.subset_maximalAtlas c.property
    have h0src : (0 : R n) ∈ φ.source := by simp [φ, centeredMaxTransition, hx, hdy]
    have h0val : φ 0 = 0 := by simp [φ, centeredMaxTransition]
    have hcompat_cd := StructureGroupoid.compatible_of_mem_maximalAtlas hc_max hd_max
    have hcompat_dc := StructureGroupoid.compatible_of_mem_maximalAtlas hd_max hc_max
    have hadd_symm (a w : R n) :
        (Homeomorph.addRight a).toOpenPartialHomeomorph.symm w = w - a := by
      change (Homeomorph.addRight a).symm w = w - a
      simp [Homeomorph.addRight, sub_eq_add_neg]
    have hφsm : ContDiffOn ℝ ∞ φ φ.source := by
      intro u hu
      have hu1 : u + x ∈ c.val.target := by simpa [φ, centeredMaxTransition] using hu.1.1.2
      have hu2 : c.val.symm (u + x) ∈ d.source := by simpa [φ, centeredMaxTransition] using hu.1.2
      have hcd : ContDiffAt ℝ ∞ (d ∘ c.val.symm) (u + x) := by
        have htr := (mem_contDiffGroupoid_iff.mp hcompat_cd).1
        have hmem : u + x ∈ (c.val.symm.trans d).source := ⟨hu1, hu2⟩
        exact (htr (u + x) hmem).contDiffAt ((c.val.symm.trans d).open_source.mem_nhds hmem)
      exact ((hcd.comp u (contDiffAt_id.add contDiffAt_const)).add contDiffAt_const).contDiffWithinAt
    have hφinv : ContDiffOn ℝ ∞ φ.symm φ.target := by
      intro v hv
      have hv_pair : v + y ∈ d.target ∧ d.symm (v + y) ∈ c.val.source := by
        have h1 := hv.2
        simpa [φ, centeredMaxTransition, y, Homeomorph.addRight] using h1
      have hv1 : v + y ∈ d.target := hv_pair.1
      have hv2 : d.symm (v + y) ∈ c.val.source := hv_pair.2
      have hdc : ContDiffAt ℝ ∞ (c.val ∘ d.symm) (v + y) := by
        have htr := (mem_contDiffGroupoid_iff.mp hcompat_dc).1
        have hmem : v + y ∈ (d.symm.trans c.val).source := ⟨hv1, hv2⟩
        exact (htr (v + y) hmem).contDiffAt ((d.symm.trans c.val).open_source.mem_nhds hmem)
      have h1 : ContDiffAt ℝ ∞ (fun w => c.val (d.symm (w + y)) - x) v :=
        (hdc.comp v (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const
      refine h1.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hv
      filter_upwards with w
      simp only [φ, centeredMaxTransition, y, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.symm_symm, hadd_symm, sub_neg_eq_add]
    refine ⟨φ, h0src, h0val, hφsm, hφinv, ?_⟩
    have h0tgt : (0 : R n) ∈ φ.target := by rw [← h0val]; exact φ.map_source h0src
    have hφsymm0 : φ.symm 0 = 0 := by
      conv_lhs => rw [← h0val]
      exact φ.left_inv h0src
    have hX0 : ContDiffAt ℝ ∞ (localMap X c) (0 + x) := by
      simpa using patch_of_map hX c ⟨x, hx⟩
    have hXshift : ContDiffAt ℝ ∞ (fun u => localMap X c (u + x)) 0 :=
      ContDiffAt.comp (g := localMap X c) (f := fun u : R n => u + x) 0
        hX0 (contDiffAt_id.add contDiffAt_const)
    have hjet_shift : jet k (localMap X c) x = jet k (fun u => localMap X c (u + x)) 0 := by
      funext i
      simp only [jet, iteratedFDeriv_comp_add_right, zero_add]
    have hφsymm_at0 : ContDiffAt ℝ ∞ φ.symm 0 :=
      (hφinv 0 h0tgt).contDiffAt (φ.open_target.mem_nhds h0tgt)
    have hj := jetComp_eq_jet_comp (k := k) (by simpa [hφsymm0] using hXshift) hφsymm_at0
    rw [hφsymm0] at hj
    rw [hjet_shift, hj]
    have hcomp_eq : ((fun u => localMap X c (u + x)) ∘ φ.symm) =ᶠ[𝓝 (0 : R n)]
        fun w => (X ∘ d.symm) (w + y) := by
      filter_upwards [φ.open_target.mem_nhds h0tgt] with w hw
      have hw2 : d.symm (w + y) ∈ c.val.source := by
        have h1 := hw.2
        simpa [φ, centeredMaxTransition, y, Homeomorph.addRight] using h1.2
      simp only [Function.comp_apply, localMap, φ, centeredMaxTransition, y,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_apply,
        OpenPartialHomeomorph.symm_symm, hadd_symm, sub_neg_eq_add]
      rw [sub_add_cancel, c.val.left_inv hw2]
    have hjet_eq : jet k ((fun u => localMap X c (u + x)) ∘ φ.symm) 0 =
        jet k (X ∘ d.symm) y := by
      funext i
      have h1 : iteratedFDeriv ℝ i.val ((fun u => localMap X c (u + x)) ∘ φ.symm) 0 =
          iteratedFDeriv ℝ i.val (fun w => (X ∘ d.symm) (w + y)) 0 :=
        (hcomp_eq.iteratedFDeriv ℝ i.val).eq_of_nhds
      simp only [jet, h1, iteratedFDeriv_comp_add_right, zero_add]
    rw [hjet_eq]
    exact hdjet

/-- `ClassInv S` is genuinely invariant under Mathlib's `Diffeomorph` group `Diff(M)`. -/
theorem classInv_diffeomorph_invariant {η : Sig q} (S : MachineSig (n := n) η k)
    (Φ : Diffeomorph 𝓘(ℝ, R n) 𝓘(ℝ, R n) M M ∞) (X : M → R q) :
    X ∈ ClassInv S ↔ (X ∘ Φ) ∈ ClassInv S := by
  have hfwd : ∀ (Ψ : Diffeomorph 𝓘(ℝ, R n) 𝓘(ℝ, R n) M M ∞) (f : M → R q),
      f ∈ ClassInv S → (f ∘ Ψ) ∈ ClassInv S := by
    intro Ψ f ⟨hf_sm, hf_reg⟩
    have hfΨ_sm : SmoothMap n (f ∘ Ψ) := by
      have h1 (g : M → R q) : SmoothMap n g ↔ ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ g := by
        constructor
        · intro h p
          let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
          have hp : p ∈ d.val.source := mem_chart_source _ _
          have hd : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d.val p :=
            contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hp
          have hf := contMDiffAt_iff_contDiffAt.mpr
            (show ContDiffAt ℝ ∞ (localMap g d) (d.val p) from
              patch_of_map h d ⟨_, d.val.map_source hp⟩)
          apply (hf.comp p hd).congr_of_eventuallyEq
          filter_upwards [d.val.open_source.mem_nhds hp] with u hu
          exact congrArg g (d.val.left_inv hu).symm
        · intro h d u hu
          exact (contMDiffAt_iff_contDiffAt.mp
            ((h (d.val.symm u)).comp u (inv_chart (c := d) hu))).contDiffWithinAt
      exact (h1 _).mpr (((h1 _).mp hf_sm).comp Ψ.contMDiff)
    refine ⟨hfΨ_sm, (regularInv_iff_maximalAtlas S hfΨ_sm).mpr fun y _ => ?_⟩
    obtain ⟨d, hd_max, hdy, hdjet⟩ := (regularInv_iff_maximalAtlas S hf_sm).mp hf_reg (Ψ y) trivial
    let d' : OpenPartialHomeomorph M (R n) := Ψ.toHomeomorph.toOpenPartialHomeomorph.trans d
    have hd'_max : d' ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := by
      refine mem_maximalAtlas_iff.mpr fun e he => ?_
      have he_max : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := IsManifold.subset_maximalAtlas he
      have hd_sm : ContMDiffOn 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d' d'.source := by
        intro z hz
        have h1 := (contMDiffAt_of_mem_maximalAtlas hd_max hz.2).comp z (Ψ.contMDiff z)
        exact h1.contMDiffWithinAt
      have hd_inv : ContMDiffOn 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d'.symm d'.target := by
        intro w hw
        have h1 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d.symm w :=
          contMDiffAt_symm_of_mem_maximalAtlas hd_max hw.1
        exact (Ψ.symm.contMDiff (d.symm w) |>.comp w h1).contMDiffWithinAt
      rw [mem_contDiffGroupoid_iff, mem_contDiffGroupoid_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro w hw
        have he_sm : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ e (d'.symm w) :=
          contMDiffAt_of_mem_maximalAtlas he_max hw.2
        have hcomp : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ (e ∘ d'.symm) w :=
          he_sm.comp w ((hd_inv w hw.1).contMDiffAt (d'.open_target.mem_nhds hw.1))
        exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt
      · intro u hu
        have he_inv : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ e.symm u :=
          contMDiffAt_symm_of_mem_maximalAtlas he_max hu.1
        have hcomp : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ (d' ∘ e.symm) u :=
          ((hd_sm (e.symm u) hu.2).contMDiffAt (d'.open_source.mem_nhds hu.2)).comp u he_inv
        exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt
      · intro u hu
        have he_inv : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ e.symm u :=
          contMDiffAt_symm_of_mem_maximalAtlas he_max hu.1
        have hcomp : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ (d' ∘ e.symm) u :=
          ((hd_sm (e.symm u) hu.2).contMDiffAt (d'.open_source.mem_nhds hu.2)).comp u he_inv
        exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt
      · intro w hw
        have he_sm : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ e (d'.symm w) :=
          contMDiffAt_of_mem_maximalAtlas he_max hw.2
        have hcomp : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ (e ∘ d'.symm) w :=
          he_sm.comp w ((hd_inv w hw.1).contMDiffAt (d'.open_target.mem_nhds hw.1))
        exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt
    refine ⟨d', hd'_max, ⟨trivial, hdy⟩, ?_⟩
    have hcomp : ((f ∘ Ψ) ∘ d'.symm) = f ∘ d.symm := by
      funext w
      simp [d', OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    rw [hcomp]
    exact hdjet
  constructor
  · exact hfwd Φ X
  · intro h
    have heq : (X ∘ Φ) ∘ Φ.symm = X := by funext p; simp
    simpa [heq] using hfwd Φ.symm (X ∘ Φ) h

/-- Every `ClassOfSig C S` is contained in `ClassInv S`. -/
theorem classOfSig_subset_classInv {η : Sig q} (C : Cover n M) (S : MachineSig (n := n) η k) :
    ClassOfSig C S ⊆ ClassInv S := by
  intro X ⟨hX, hreg⟩
  refine ⟨hX, (regularInv_iff_maximalAtlas S hX).mpr fun y _ => ?_⟩
  obtain ⟨i, hi⟩ := C.covers y
  exact ⟨(C.chart i).val, IsManifold.subset_maximalAtlas (C.chart i).property,
    C.small_inside i (interior_subset hi), hreg i y (interior_subset hi) trivial⟩

end ManifoldOmegaAudit

/-! ### 2. Submersions, isotropic maps, and equal-metric equivalence -/

section SubmersionAudit
variable [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R n₀) ∞ M₀]

/-- `IsSubmersion` matches Mathlib's `ContMDiff` + surjective `mfderiv`. -/
theorem isSubmersion_iff_mfderiv {p : M → M₀} :
    IsSubmersion (n := n) (n₀ := n₀) p ↔
      ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R n₀) ∞ p ∧
      ∀ y : M, Function.Surjective (mfderiv 𝓘(ℝ, R n) 𝓘(ℝ, R n₀) p y) := by
  constructor
  · rintro ⟨hsm, hsurj⟩
    refine ⟨hsm, fun y => ?_⟩
    have hd := (hsm y).mdifferentiableAt (by simp)
    let c : Chart n M := ⟨chartAt (R n) y, chart_mem_atlas _ _⟩
    let d : Chart n₀ M₀ := ⟨chartAt (R n₀) (p y), chart_mem_atlas _ _⟩
    have hy : y ∈ c.val.source := mem_chart_source _ _
    have hpy : p y ∈ d.val.source := mem_chart_source _ _
    rw [mfderiv, ite_eq_left hd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    have hs : Function.Surjective (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, R n) 𝓘(ℝ, R n₀) y p)
        (extChartAt 𝓘(ℝ, R n) y y)) := by
      have hmem : c.val y ∈ c.val.target := c.val.map_source hy
      have hsymm : p (c.val.symm (c.val y)) ∈ d.val.source := by rwa [c.val.left_inv hy]
      simpa [writtenInExtChartAt, extChartAt, c, d] using hsurj c d (c.val y) hmem hsymm
    exact (tangentSpaceCastModel 𝓘(ℝ, R n₀) (p y)).symm.surjective.comp
      (hs.comp (tangentSpaceCastModel 𝓘(ℝ, R n) y).surjective)
  · rintro ⟨hsm, hmf⟩
    refine ⟨hsm, fun c d x hx hpy => ?_⟩
    let y := c.val.symm x
    let c₀ : Chart n M := ⟨chartAt (R n) y, chart_mem_atlas _ _⟩
    let d₀ : Chart n₀ M₀ := ⟨chartAt (R n₀) (p y), chart_mem_atlas _ _⟩
    have hy₀ : y ∈ c₀.val.source := mem_chart_source _ _
    have hpy₀ : p y ∈ d₀.val.source := mem_chart_source _ _
    have hsurj_mf := hmf y
    rw [mfderiv, ite_eq_left ((hsm y).mdifferentiableAt (by simp)),
      modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hsurj_mf
    have hsurj₀ : Function.Surjective (fderiv ℝ (d₀.val ∘ p ∘ c₀.val.symm) (c₀.val y)) := by
      intro w
      obtain ⟨v, hv⟩ := hsurj_mf ((tangentSpaceCastModel 𝓘(ℝ, R n₀) (p y)).symm w)
      refine ⟨(tangentSpaceCastModel 𝓘(ℝ, R n) y) v, ?_⟩
      have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ, R n₀) (p y)) hv
      simpa [writtenInExtChartAt, extChartAt, c₀, d₀] using h1
    have hcd_eq : (d.val ∘ p ∘ c.val.symm) =ᶠ[𝓝 x]
        (d.val ∘ d₀.val.symm) ∘ (d₀.val ∘ p ∘ c₀.val.symm) ∘ (c₀.val ∘ c.val.symm) := by
      have hopen1 : IsOpen ((c.val.symm.trans c₀.val).source) := (c.val.symm.trans c₀.val).open_source
      have hmem1 : x ∈ (c.val.symm.trans c₀.val).source := ⟨hx, hy₀⟩
      have hcont : ContinuousAt (p ∘ c.val.symm) x :=
        (hsm y).continuousAt.comp (c.val.symm.continuousAt hx)
      have hopen2 : (p ∘ c.val.symm) ⁻¹' d₀.val.source ∈ 𝓝 x :=
        hcont.preimage_mem_nhds (d₀.val.open_source.mem_nhds hpy₀)
      filter_upwards [hopen1.mem_nhds hmem1, hopen2] with z hz1 hz2
      simp only [Function.comp_apply]
      have hc0 : c₀.val.symm (c₀.val (c.val.symm z)) = c.val.symm z := c₀.val.left_inv hz1.2
      have hd0 : d₀.val.symm (d₀.val (p (c.val.symm z))) = p (c.val.symm z) := d₀.val.left_inv hz2
      rw [hc0, hd0]
    have hdiff_c : DifferentiableAt ℝ (c₀.val ∘ c.val.symm) x :=
      (change_smooth (c := c) (d := c₀) ⟨hx, hy₀⟩).differentiableAt (by simp)
    have hdiff_p : DifferentiableAt ℝ (d₀.val ∘ p ∘ c₀.val.symm) (c₀.val y) := by
      have h1 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n₀) ∞ (d₀.val ∘ p ∘ c₀.val.symm) (c₀.val y) := by
        have ha : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ c₀.val.symm (c₀.val y) :=
          inv_chart (c := c₀) (c₀.val.map_source hy₀)
        have hb : ContMDiffAt 𝓘(ℝ, R n₀) 𝓘(ℝ, R n₀) ∞ d₀.val (p y) :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d₀.property) hpy₀
        have hbp : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n₀) ∞ (d₀.val ∘ p) (c₀.val.symm (c₀.val y)) := by
          rw [c₀.val.left_inv hy₀]
          exact hb.comp y (hsm y)
        exact hbp.comp (c₀.val y) ha
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    have hval1 : (c₀.val ∘ c.val.symm) x = c₀.val y := rfl
    have hval2 : ((d₀.val ∘ p ∘ c₀.val.symm) ∘ (c₀.val ∘ c.val.symm)) x = d₀.val (p y) := by
      simp [Function.comp_apply, c₀.val.left_inv hy₀, y]
    have hmem_d0 : d₀.val (p y) ∈ overlap d₀ d :=
      ⟨d₀.val.map_source hpy₀, show d₀.val.symm (d₀.val (p y)) ∈ d.val.source by
        rwa [d₀.val.left_inv hpy₀]⟩
    have hdiff_d : DifferentiableAt ℝ (d.val ∘ d₀.val.symm)
        (((d₀.val ∘ p ∘ c₀.val.symm) ∘ (c₀.val ∘ c.val.symm)) x) := by
      rw [hval2]
      exact (change_smooth (c := d₀) (d := d) hmem_d0).differentiableAt (by simp)
    rw [hcd_eq.fderiv_eq, fderiv_comp x hdiff_d (hdiff_p.comp x hdiff_c),
      fderiv_comp x hdiff_p hdiff_c]
    have hsurj_c : Function.Surjective (fderiv ℝ (c₀.val ∘ c.val.symm) x) := by
      have hinj := change_injective (c := c) (d := c₀) ⟨hx, hy₀⟩
      exact LinearMap.surjective_of_injective (f := (fderiv ℝ (c₀.val ∘ c.val.symm) x).toLinearMap) hinj
    have hsurj_d : Function.Surjective (fderiv ℝ (d.val ∘ d₀.val.symm) (d₀.val (p y))) := by
      have hinj := change_injective (c := d₀) (d := d) hmem_d0
      exact LinearMap.surjective_of_injective
        (f := (fderiv ℝ (d.val ∘ d₀.val.symm) (d₀.val (p y))).toLinearMap) hinj
    rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp, hval1, hval2]
    exact hsurj_d.comp (hsurj₀.comp hsurj_c)

end SubmersionAudit

/-- Coordinate projection `R n → R (n - 1)` is a smooth submersion. -/
theorem proj_isSubmersion {hn : 0 < n} :
    IsSubmersion (n := n) (n₀ := n - 1)
      (fun x : R n => fun i : Fin (n - 1) => x ⟨i.val, by omega⟩) := by
  let L : R n →L[ℝ] R (n - 1) := ContinuousLinearMap.pi fun i : Fin (n - 1) =>
    ContinuousLinearMap.proj ⟨i.val, by omega⟩
  refine ⟨L.contDiff.contMDiff, fun c d x _ _ w => ?_⟩
  have hc : c.val = OpenPartialHomeomorph.refl (R n) := Set.mem_singleton_iff.mp c.property
  have hd : d.val = OpenPartialHomeomorph.refl (R (n - 1)) := Set.mem_singleton_iff.mp d.property
  have hcomp : (d.val ∘ (fun y : R n => fun i : Fin (n - 1) => y ⟨i.val, by omega⟩) ∘ c.val.symm) = L := by
    funext y i; simp [hc, hd, L, ContinuousLinearMap.pi_apply]
  rw [hcomp, L.fderiv]
  refine ⟨fun j => if h : j.val < n - 1 then w ⟨j.val, h⟩ else 0, ?_⟩
  funext i
  simp [L, ContinuousLinearMap.pi_apply, i.isLt]

/-- Equivalence between isotropic maps into ℝ^{q, q} and equal-metric pairs (Gromov 78). -/
theorem isIsotropic_iff_equalMetric {f₁ f₂ : M → R q}
    (hf₁ : SmoothMap n f₁) (hf₂ : SmoothMap n f₂) :
    IsIsotropic (n := n) (splitSig q) univ (pairMap f₁ f₂) ↔ EqualMetric (n := n) f₁ f₂ := by
  have hpair (c : Chart n M) (x : R n) (hx : x ∈ c.val.target) (i j : Fin n) :
      metricSig (splitSig q) (pairMap f₁ f₂) c x i j = metric f₁ c x i j - metric f₂ c x i j := by
    have hdp : ∀ m (r : Fin (q + q)),
        partialMap (pairMap f₁ f₂) c x m r =
          if h : r.val < q then partialMap f₁ c x m ⟨r.val, h⟩
          else partialMap f₂ c x m ⟨r.val - q, by omega⟩ := by
      intro m r
      unfold partialMap
      have hcomp : localMap (pairMap f₁ f₂) c =
          fun y (s : Fin (q + q)) =>
            if h : s.val < q then localMap f₁ c y ⟨s.val, h⟩
            else localMap f₂ c y ⟨s.val - q, by omega⟩ := rfl
      rw [hcomp, fderiv_pi]
      · simp only [ContinuousLinearMap.pi_apply]
        split_ifs with h
        · have e := fderiv_pi (φ := fun (s : Fin q) y => localMap f₁ c y s)
            (fun s => ((contDiffAt_pi.mp (patch_of_map hf₁ c ⟨_, hx⟩)) s).differentiableAt (by simp))
          exact (congrFun (congrArg (fun L => L (basisVector m)) e) ⟨r.val, h⟩).symm
        · have e := fderiv_pi (φ := fun (s : Fin q) y => localMap f₂ c y s)
            (fun s => ((contDiffAt_pi.mp (patch_of_map hf₂ c ⟨_, hx⟩)) s).differentiableAt (by simp))
          exact (congrFun (congrArg (fun L => L (basisVector m)) e) ⟨r.val - q, by omega⟩).symm
      · intro s
        split_ifs with h
        · exact ((contDiffAt_pi.mp (patch_of_map hf₁ c ⟨_, hx⟩)) ⟨s.val, h⟩).differentiableAt (by simp)
        · exact ((contDiffAt_pi.mp (patch_of_map hf₂ c ⟨_, hx⟩)) ⟨s.val - q, by omega⟩).differentiableAt (by simp)
    simp only [metricSig, hdp, splitSig, stdSig]
    rw [Fin.sum_univ_add]
    have h1 : (∑ r : Fin q,
        (if (Fin.castAdd q r).val < q then (1 : ℝ) else -1) *
          (if h : (Fin.castAdd q r).val < q then partialMap f₁ c x i ⟨(Fin.castAdd q r).val, h⟩
            else partialMap f₂ c x i ⟨(Fin.castAdd q r).val - q, by omega⟩) *
          (if h : (Fin.castAdd q r).val < q then partialMap f₁ c x j ⟨(Fin.castAdd q r).val, h⟩
            else partialMap f₂ c x j ⟨(Fin.castAdd q r).val - q, by omega⟩)) =
        metric f₁ c x i j :=
      Finset.sum_congr rfl fun r _ => by simp [Fin.is_lt]
    have h2 : (∑ r : Fin q,
        (if (Fin.natAdd q r).val < q then (1 : ℝ) else -1) *
          (if h : (Fin.natAdd q r).val < q then partialMap f₁ c x i ⟨(Fin.natAdd q r).val, h⟩
            else partialMap f₂ c x i ⟨(Fin.natAdd q r).val - q, by omega⟩) *
          (if h : (Fin.natAdd q r).val < q then partialMap f₁ c x j ⟨(Fin.natAdd q r).val, h⟩
            else partialMap f₂ c x j ⟨(Fin.natAdd q r).val - q, by omega⟩)) =
        -metric f₂ c x i j := by
      unfold metric
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hlt : ¬ (q + r.val < q) := by omega
      simp only [Fin.val_natAdd, hlt, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
      ring
    rw [h1, h2, sub_eq_add_neg]
  constructor
  · intro hiso c x hx
    funext i j
    have h0 := congrFun (congrFun (hiso c x hx trivial) i) j
    rw [hpair c x hx i j] at h0
    exact sub_eq_zero.mp h0
  · intro heq c x hx _
    funext i j
    rw [hpair c x hx i j, congrFun (congrFun (heq c hx) i) j, sub_self]
    rfl

/-! ### 3. Compactness of standard cubes, vertical shift diffeomorphisms, and dimension checks -/

theorem stdCube_isCompact (n k : ℕ) : IsCompact (stdCube n k) := by
  have heq : stdCube n k = Set.univ.pi (fun i : Fin n =>
      if i.val < k then Set.Icc (0 : ℝ) 1 else {(0 : ℝ)}) := by
    ext x
    simp only [stdCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩ i
      split_ifs with hi
      · exact h1 i hi
      · exact h2 i (Nat.le_of_not_lt hi)
    · intro h
      exact ⟨fun i hi => by simpa [hi] using h i,
        fun i hi => by simpa [Nat.not_lt.mpr hi] using h i⟩
  rw [heq]
  refine isCompact_univ_pi fun i => ?_
  split_ifs
  · exact isCompact_Icc
  · exact isCompact_singleton

/-- Every vertical shift defines a smooth Mathlib `Diffeomorph` preserving the first `n - 1` coords. -/
theorem verticalShift_diffeomorph {hn : 0 < n} {h : R n → R n} (hv : IsVerticalShift hn h) :
    ∃ Φ : Diffeomorph 𝓘(ℝ, R n) 𝓘(ℝ, R n) (R n) (R n) ∞,
      (∀ x, Φ x = h x) ∧
      ∀ x (i : Fin (n - 1)), Φ x ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩ := by
  obtain ⟨φ, hφ, hform, hbij, hinv⟩ := hv
  have hsm : ContDiff ℝ ∞ h := by
    refine contDiff_pi.mpr fun i => ?_
    have heq : (fun x => h x i) = fun x => if i.val + 1 = n then x i + φ x else x i :=
      funext fun x => congrFun (hform x) i
    rw [heq]
    split_ifs
    · exact (contDiff_apply ℝ _ i).add hφ
    · exact contDiff_apply ℝ _ i
  let e := Equiv.ofBijective h hbij
  have he_symm : (e.symm : R n → R n) = Function.invFun h := by
    funext y
    apply hbij.injective
    have h1 : h (e.symm y) = y := e.apply_symm_apply y
    have h2 : h (Function.invFun h y) = y := Function.invFun_eq (hbij.surjective y)
    exact h1.trans h2.symm
  have hsm_inv : ContDiff ℝ ∞ (e.symm : R n → R n) := by rw [he_symm]; exact hinv
  refine ⟨⟨e, hsm.contMDiff, hsm_inv.contMDiff⟩, fun _ => rfl, fun x i => ?_⟩
  change h x ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩
  rw [hform x]
  have hne : i.val + 1 ≠ n := by omega
  simp [hne]

/-- `openSlab n` is open in `R n` and contains unbounded fibers along `x_{n-1}`. -/
theorem openSlab_isOpen (n : ℕ) :
    IsOpen (openSlab n) ∧
    ∀ (_hn : 0 < n) (t : ℝ),
      (fun i : Fin n => if i.val + 1 = n then t else (1 / 2 : ℝ)) ∈ openSlab n := by
  constructor
  · have heq : openSlab n =
        ⋂ (i : Fin n), if i.val + 1 < n then (fun x : R n => x i) ⁻¹' Set.Ioo (0 : ℝ) 1 else Set.univ := by
      ext x
      simp only [openSlab, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hx i
        split_ifs with hi
        · exact hx i hi
        · trivial
      · intro hx i hi
        have := hx i
        simpa [hi] using this
    rw [heq]
    refine isOpen_iInter_of_finite fun i => ?_
    split_ifs
    · exact isOpen_Ioo.preimage (continuous_apply i)
    · exact isOpen_univ
  · intro hn t i hi
    have hne : i.val + 1 ≠ n := Nat.ne_of_lt hi
    simp [hne]
    norm_num

/-- Sanity checks on the exact dimension thresholds `s_n`, `2q > s_n`, and `2q ≤ s_n + n`. -/
theorem dimension_thresholds_check :
    slots 1 = 1 ∧ slots 2 = 3 ∧ slots 3 = 6 ∧ slots 4 = 10 ∧
    (slots 1 < 2 * 1 ∧ 2 * 1 ≤ slots 1 + 1) ∧
    (slots 2 < 2 * 2 ∧ 2 * 2 ≤ slots 2 + 2) ∧
    (2 * 3 = slots 2 + 2 + 1) ∧
    (slots 3 < 2 * 4 ∧ 2 * 4 ≤ slots 3 + 3) ∧
    (slots 4 < 2 * 6 ∧ 2 * 7 ≤ slots 4 + 4) := by
  unfold slots
  omega

end EqualMetricsStatementAudit

#print axioms EqualMetricsStatementAudit.jetComp_eq_jet_comp
#print axioms EqualMetricsStatementAudit.jetComp_id
#print axioms EqualMetricsStatementAudit.jetComp_continuous
#print axioms EqualMetricsStatementAudit.omegaInvLoc_isOpen_and_contains
#print axioms EqualMetricsStatementAudit.regularInv_iff_maximalAtlas
#print axioms EqualMetricsStatementAudit.classInv_diffeomorph_invariant
#print axioms EqualMetricsStatementAudit.classOfSig_subset_classInv
#print axioms EqualMetricsStatementAudit.isSubmersion_iff_mfderiv
#print axioms EqualMetricsStatementAudit.proj_isSubmersion
#print axioms EqualMetricsStatementAudit.isIsotropic_iff_equalMetric
#print axioms EqualMetricsStatementAudit.stdCube_isCompact
#print axioms EqualMetricsStatementAudit.verticalShift_diffeomorph
#print axioms EqualMetricsStatementAudit.openSlab_isOpen
#print axioms EqualMetricsStatementAudit.dimension_thresholds_check
