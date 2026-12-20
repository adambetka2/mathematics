module

public import gromov.equal_metrics.statement
public import gromov.lorentz.lifting_sig
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

/-!
Objective 3A: Upgrade of the regular jet locus in Lifting to a `Diff(M)`-invariant open jet
relation `Ω_inv`, its Whitney openness and density (`GoodSet n (ClassInv S)`), and full
parametric microflexibility (`liftsInvParam` and `LiftsInv S`).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Metric Gromov.Targets Gromov.Nash Gromov.Lifting
  Gromov.Patching Gromov.Universal Gromov.Lorentz

namespace Gromov.EqualMetrics

/-! ### 1. Faà di Bruno jet action `jetComp` and open `DiffJet`-invariant locus `OmegaInvLoc` -/

section JetAction

variable {n q k : ℕ}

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

end JetAction

/-! ### 2. Maximal-atlas characterization, `Diff(M)`-invariance, and `GoodSet n (ClassInv S)` -/

section ManifoldInv

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  [IsManifold 𝓘(ℝ, R n) ∞ M]

lemma mem_contDiffGroupoid_iff {e : OpenPartialHomeomorph (R n) (R n)} :
    e ∈ contDiffGroupoid ∞ 𝓘(ℝ, R n) ↔
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]

private def centeredMaxTransition (c d : OpenPartialHomeomorph M (R n)) {x : R n} :
    OpenPartialHomeomorph (R n) (R n) :=
  let shiftX := (Homeomorph.addRight x).toOpenPartialHomeomorph
  let shiftY := (Homeomorph.addRight (-d (c.symm x))).toOpenPartialHomeomorph
  ((shiftX.trans c.symm).trans d).trans shiftY

/-- Pointwise maximal-atlas extraction from `OmegaInvLoc S` in a single chart. -/
lemma maximalAtlas_of_mem_omegaInvLoc {η : Sig q} (S : MachineSig (n := n) η k)
    {X : M → R q} {c : Chart n M} {y : M}
    (hyc : y ∈ c.val.source)
    (hXc : ContDiffAt ℝ ∞ (localMap X c) (c.val y))
    (hmem : jet k (localMap X c) (c.val y) ∈ OmegaInvLoc S) :
    ∃ d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M,
      y ∈ d.source ∧ jet k (X ∘ d.symm) (d y) ∈ S.domain := by
  obtain ⟨φ, h0src, h0val, hφsm, hφinv, hdom⟩ := hmem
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
  have hyd : y ∈ d.source := by simp [d, shiftNeg, hyc, h0src]
  have hdy : d y = 0 := by simp [d, shiftNeg, h0val]
  refine ⟨d, hd_mem, hyd, ?_⟩
  rw [hdy]
  have h0tgt : (0 : R n) ∈ φ.target := by rw [← h0val]; exact φ.map_source h0src
  have hφsymm0 : φ.symm 0 = 0 := by
    conv_lhs => rw [← h0val]
    exact φ.left_inv h0src
  have hX0 : ContDiffAt ℝ ∞ (localMap X c) (0 + c.val y) := by simpa using hXc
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
  exact hdom

/-- Maximal-atlas equivalence for `RegularInv S U X` when `X` is smooth on `U`. -/
theorem regularInv_iff_maximalAtlas_on {η : Sig q} (S : MachineSig (n := n) η k)
    {U : Set M} {X : M → R q}
    (hX : ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ U → ContDiffAt ℝ ∞ (localMap X c) x) :
    RegularInv S U X ↔
      ∀ y ∈ U, ∃ d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M,
        y ∈ d.source ∧ jet k (X ∘ d.symm) (d y) ∈ S.domain := by
  constructor
  · intro hreg y hyU
    let c : Chart n M := ⟨chartAt (R n) y, chart_mem_atlas _ _⟩
    have hyc : y ∈ c.val.source := mem_chart_source _ _
    have hxc : c.val y ∈ c.val.target := c.val.map_source hyc
    have hsymm : c.val.symm (c.val y) = y := c.val.left_inv hyc
    exact maximalAtlas_of_mem_omegaInvLoc S hyc (hX c (c.val y) hxc (by rwa [hsymm]))
      (hreg c (c.val y) hxc (by rwa [hsymm]))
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
      have hdc : ContDiffAt ℝ ∞ (c.val ∘ d.symm) (v + y) := by
        have htr := (mem_contDiffGroupoid_iff.mp hcompat_dc).1
        have hmem : v + y ∈ (d.symm.trans c.val).source := ⟨hv_pair.1, hv_pair.2⟩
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
    have hX0 : ContDiffAt ℝ ∞ (localMap X c) (0 + x) := by simpa using hX c x hx hyU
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

theorem regularInv_iff_maximalAtlas {η : Sig q} (S : MachineSig (n := n) η k)
    {U : Set M} {X : M → R q} (hX : SmoothMap n X) :
    RegularInv S U X ↔
      ∀ y ∈ U, ∃ d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M,
        y ∈ d.source ∧ jet k (X ∘ d.symm) (d y) ∈ S.domain :=
  regularInv_iff_maximalAtlas_on S fun c x hx _ => patch_of_map hX c ⟨x, hx⟩

lemma smoothMap_iff_contMDiff {g : M → R q} :
    SmoothMap n g ↔ ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ g := by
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

/-- Pullback of a maximal-atlas chart by a global diffeomorphism stays in the maximal atlas. -/
lemma diffeomorph_trans_mem_maximalAtlas
    (Φ : Diffeomorph 𝓘(ℝ, R n) 𝓘(ℝ, R n) M M ∞)
    {d : OpenPartialHomeomorph M (R n)}
    (hd_max : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M) :
    Φ.toHomeomorph.toOpenPartialHomeomorph.trans d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := by
  let d' : OpenPartialHomeomorph M (R n) := Φ.toHomeomorph.toOpenPartialHomeomorph.trans d
  refine mem_maximalAtlas_iff.mpr fun e he => ?_
  have he_max : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := IsManifold.subset_maximalAtlas he
  have hd_sm : ContMDiffOn 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d' d'.source := by
    intro z hz
    exact ((contMDiffAt_of_mem_maximalAtlas hd_max hz.2).comp z (Φ.contMDiff z)).contMDiffWithinAt
  have hd_inv : ContMDiffOn 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d'.symm d'.target := by
    intro w hw
    have h1 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d.symm w :=
      contMDiffAt_symm_of_mem_maximalAtlas hd_max hw.1
    exact ((Φ.symm.contMDiff (d.symm w)).comp w h1).contMDiffWithinAt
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

/-- `RegularInv` on an arbitrary subset `U` is invariant under precomposition by any `Diffeomorph`. -/
theorem regularInv_comp_diffeomorph {η : Sig q} (S : MachineSig (n := n) η k)
    (Φ : Diffeomorph 𝓘(ℝ, R n) 𝓘(ℝ, R n) M M ∞) {U : Set M} {X : M → R q}
    (hX : SmoothMap n X) (hreg : RegularInv S U X) :
    RegularInv S (Φ ⁻¹' U) (X ∘ Φ) := by
  have hXΦ : SmoothMap n (X ∘ Φ) :=
    smoothMap_iff_contMDiff.mpr ((smoothMap_iff_contMDiff.mp hX).comp Φ.contMDiff)
  rw [regularInv_iff_maximalAtlas S hXΦ]
  intro y hy
  obtain ⟨d, hd_max, hdy, hdjet⟩ := (regularInv_iff_maximalAtlas S hX).mp hreg (Φ y) hy
  let d' : OpenPartialHomeomorph M (R n) := Φ.toHomeomorph.toOpenPartialHomeomorph.trans d
  refine ⟨d', diffeomorph_trans_mem_maximalAtlas Φ hd_max, ⟨trivial, hdy⟩, ?_⟩
  have hcomp : ((X ∘ Φ) ∘ d'.symm) = X ∘ d.symm := by
    funext w
    simp [d', OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  rw [hcomp]
  exact hdjet

theorem classInv_diffeomorph_invariant {η : Sig q} (S : MachineSig (n := n) η k)
    (Φ : Diffeomorph 𝓘(ℝ, R n) 𝓘(ℝ, R n) M M ∞) (X : M → R q) :
    X ∈ ClassInv S ↔ (X ∘ Φ) ∈ ClassInv S := by
  have hfwd : ∀ (Ψ : Diffeomorph 𝓘(ℝ, R n) 𝓘(ℝ, R n) M M ∞) (f : M → R q),
      f ∈ ClassInv S → (f ∘ Ψ) ∈ ClassInv S := fun Ψ f ⟨hf_sm, hf_reg⟩ =>
    ⟨smoothMap_iff_contMDiff.mpr ((smoothMap_iff_contMDiff.mp hf_sm).comp Ψ.contMDiff),
      by simpa using regularInv_comp_diffeomorph S Ψ hf_sm hf_reg⟩
  constructor
  · exact hfwd Φ X
  · intro h
    have heq : (X ∘ Φ) ∘ Φ.symm = X := by funext p; simp
    simpa [heq] using hfwd Φ.symm (X ∘ Φ) h

theorem classOfSig_subset_classInv {η : Sig q} (C : Cover n M) (S : MachineSig (n := n) η k) :
    ClassOfSig C S ⊆ ClassInv S := by
  intro X ⟨hX, hreg⟩
  refine ⟨hX, (regularInv_iff_maximalAtlas S hX).mpr fun y _ => ?_⟩
  obtain ⟨i, hi⟩ := C.covers y
  exact ⟨(C.chart i).val, IsManifold.subset_maximalAtlas (C.chart i).property,
    C.small_inside i (interior_subset hi), hreg i y (interior_subset hi) trivial⟩

/-- Every map in `ClassInv (fromPlanSig η hη hA)` is an immersion. -/
theorem classInv_immersive {η : Sig q} (hη : IsUnitSig η)
    {A : Plan.System n q} {b : RingX n q} (hA : Plan.Inverts A b)
    {X : M → R q} (hX : X ∈ ClassInv (fromPlanSig η hη hA)) :
    Immersion n X := by
  refine ⟨hX.1, fun c x hx => ?_⟩
  obtain ⟨d, hd_max, hdy, hdom⟩ :=
    (regularInv_iff_maximalAtlas _ hX.1).mp hX.2 (c.val.symm x) trivial
  have hX_md : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ X := smoothMap_iff_contMDiff.mp hX.1
  have hXd_sm : ContDiffOn ℝ ∞ (X ∘ d.symm) d.target := by
    intro w hw
    have h1 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d.symm w :=
      contMDiffAt_symm_of_mem_maximalAtlas hd_max hw
    exact (contMDiffAt_iff_contDiffAt.mp ((hX_md (d.symm w)).comp w h1)).contDiffWithinAt
  have hdy_tgt : d (c.val.symm x) ∈ d.target := d.map_source hdy
  have hjet_cont : ContinuousOn (jet (Expr.budget A b) (X ∘ d.symm)) d.target := by
    refine continuousOn_pi.mpr fun j => ?_
    exact (hXd_sm.continuousOn_iteratedFDerivWithin (by simp) d.open_target.uniqueDiffOn).congr
      fun w hw => (iteratedFDerivWithin_of_isOpen j.val d.open_target hw).symm
  let V : Set (R n) := d.target ∩ jet (Expr.budget A b) (X ∘ d.symm) ⁻¹' (fromPlanSig η hη hA).domain
  have hV_open : IsOpen V :=
    hjet_cont.isOpen_inter_preimage d.open_target (fromPlanSig η hη hA).isOpen
  have hV_mem : d (c.val.symm x) ∈ V := ⟨hdy_tgt, hdom⟩
  have hfits : Fits V (X ∘ d.symm) b (Expr.budget A b) := fun w hw => by
    have hmem : jet (Expr.budget A b) (X ∘ d.symm) w ∈ (fromPlanSig η hη hA).domain := hw.2
    simpa [fromPlanSig, fromPlan, fromMachineSig, domain] using hmem
  have hinj_d : Function.Injective (fderiv ℝ (X ∘ d.symm) (d (c.val.symm x))) :=
    fits_immersion hA hV_open ((onPatch_iff hV_open _).mpr (hXd_sm.mono inter_subset_left)) hfits _ hV_mem
  have hc_max : c.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := IsManifold.subset_maximalAtlas c.property
  have hcompat_cd := StructureGroupoid.compatible_of_mem_maximalAtlas hc_max hd_max
  have hcompat_dc := StructureGroupoid.compatible_of_mem_maximalAtlas hd_max hc_max
  have hcd_mem : x ∈ (c.val.symm.trans d).source := ⟨hx, hdy⟩
  have hdc_mem : d (c.val.symm x) ∈ (d.symm.trans c.val).source := by
    refine ⟨hdy_tgt, ?_⟩
    change d.symm (d (c.val.symm x)) ∈ c.val.source
    rw [d.left_inv hdy]
    exact c.val.map_target hx
  have hcd_sm : ContDiffAt ℝ ∞ (d ∘ c.val.symm) x :=
    ((mem_contDiffGroupoid_iff.mp hcompat_cd).1 x hcd_mem).contDiffAt
      ((c.val.symm.trans d).open_source.mem_nhds hcd_mem)
  have hdc_sm : ContDiffAt ℝ ∞ (c.val ∘ d.symm) (d (c.val.symm x)) :=
    ((mem_contDiffGroupoid_iff.mp hcompat_dc).1 _ hdc_mem).contDiffAt
      ((d.symm.trans c.val).open_source.mem_nhds hdc_mem)
  have hcd_inj : Function.Injective (fderiv ℝ (d ∘ c.val.symm) x) := by
    have heq : (c.val ∘ d.symm) ∘ (d ∘ c.val.symm) =ᶠ[𝓝 x] id := by
      filter_upwards [(c.val.symm.trans d).open_source.mem_nhds hcd_mem] with w hw
      have hw1 : w ∈ c.val.target := hw.1
      have hw2 : c.val.symm w ∈ d.source := hw.2
      simp only [Function.comp_apply, id_eq]
      rw [d.left_inv hw2, c.val.right_inv hw1]
    have hfd := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x (hdc_sm.differentiableAt (by simp)) (hcd_sm.differentiableAt (by simp)),
      fderiv_id] at hfd
    intro u v huv
    have hh (w : R n) := DFunLike.congr_fun hfd w
    exact (hh u).symm.trans ((congrArg (fderiv ℝ (c.val ∘ d.symm) (d (c.val.symm x))) huv).trans (hh v))
  have hloc_eq : localMap X c =ᶠ[𝓝 x] (X ∘ d.symm) ∘ (d ∘ c.val.symm) := by
    filter_upwards [(c.val.symm.trans d).open_source.mem_nhds hcd_mem] with w hw
    have hw2 : c.val.symm w ∈ d.source := hw.2
    simp only [localMap, Function.comp_apply]
    rw [d.left_inv hw2]
  rw [hloc_eq.fderiv_eq,
    fderiv_comp x ((hXd_sm _ hdy_tgt).contDiffAt (d.open_target.mem_nhds hdy_tgt) |>.differentiableAt (by simp))
      (hcd_sm.differentiableAt (by simp))]
  exact hinj_d.comp hcd_inj

/-- `ClassInv S` is open in the strong Whitney topology on any manifold with a `Cover`. -/
theorem classInv_strong_open {η : Sig q} (C : Cover n M) (S : MachineSig (n := n) η k) :
    ∀ X ∈ ClassInv S, ∃ w : Window n M, ∀ Y, SmoothMap n Y →
      Close w (localMap X) (localMap Y) → Y ∈ ClassInv S := by
  have : ProperSpace (Tower n k (R q)) := FiniteDimensional.proper ℝ _
  intro X ⟨hX, hreg⟩
  have heps : ∀ i : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ C.K i, ∀ z : Tower n k (R q),
        ‖jet k (localMap X (C.chart i)) ((C.chart i).val p) - z‖ < ε → z ∈ OmegaInvLoc S := by
    intro i
    let Kimg : Set (R n) := (C.chart i).val '' C.K i
    have hKimg : IsCompact Kimg :=
      (C.compact i).image_of_continuousOn ((C.chart i).val.continuousOn.mono (C.small_inside i))
    have hKsub : Kimg ⊆ (C.chart i).val.target := by
      rintro _ ⟨p, hp, rfl⟩
      exact (C.chart i).val.map_source (C.small_inside i hp)
    have hjet_cont : ContinuousOn (jet k (localMap X (C.chart i))) Kimg := by
      refine continuousOn_pi.mpr fun j => ?_
      exact (((hX (C.chart i)).continuousOn_iteratedFDerivWithin (by simp)
        (C.chart i).val.open_target.uniqueDiffOn).mono hKsub).congr fun w hw =>
          (iteratedFDerivWithin_of_isOpen j.val (C.chart i).val.open_target (hKsub hw)).symm
    have hJcomp : IsCompact (jet k (localMap X (C.chart i)) '' Kimg) :=
      hKimg.image_of_continuousOn hjet_cont
    have hJsub : jet k (localMap X (C.chart i)) '' Kimg ⊆ OmegaInvLoc S := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact hreg (C.chart i) _ ((C.chart i).val.map_source (C.small_inside i hp)) trivial
    obtain ⟨r, hr, hrsub⟩ := hJcomp.exists_cthickening_subset_open
      (omegaInvLoc_isOpen_and_contains S).1 hJsub
    refine ⟨r, hr, fun p hp z hz => hrsub ?_⟩
    apply closedBall_subset_cthickening
      (mem_image_of_mem (jet k (localMap X (C.chart i))) (mem_image_of_mem (C.chart i).val hp)) r
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub]
    exact hz.le
  choose ε hε_pos hε using heps
  refine ⟨⟨k, C.chart, C.K, C.compact, C.small_inside, C.small_finite, ε, hε_pos⟩, ?_⟩
  intro Y hY hcl
  refine ⟨hY, (regularInv_iff_maximalAtlas S hY).mpr fun y _ => ?_⟩
  obtain ⟨i, hi⟩ := C.covers y
  have hyK : y ∈ C.K i := interior_subset hi
  have hmem : jet k (localMap Y (C.chart i)) ((C.chart i).val y) ∈ OmegaInvLoc S :=
    hε i y hyK _ (hcl i y hyK)
  exact maximalAtlas_of_mem_omegaInvLoc S (C.small_inside i hyK)
    (patch_of_map hY (C.chart i) ⟨_, (C.chart i).val.map_source (C.small_inside i hyK)⟩) hmem

/-- `GoodSet n (ClassInv (fromPlanSig η hη hA))` on any second-countable T2 smooth manifold. -/
theorem classInv_goodSet {η : Sig q} (hη : IsUnitSig η)
    {C : Cover n M} {A : Plan.System n q} {b : RingX n q}
    (hA : Plan.Inverts A b) (hU : GoodSet n (C.admissible b (Expr.budget A b))) :
    GoodSet n (ClassInv (M := M) (fromPlanSig η hη hA)) := by
  refine ⟨fun _ h => classInv_immersive hη hA h, classInv_strong_open C _, fun X hX w => ?_⟩
  obtain ⟨Y, hY, hcl⟩ := hU.2.2 X hX w
  have hYsig : Y ∈ ClassOfSig C (fromPlanSig η hη hA) := by
    rwa [classOfSig_fromPlanSig]
  exact ⟨Y, classOfSig_subset_classInv C _ hYsig, hcl⟩

end ManifoldInv

/-! ### 3. Maximal-atlas local repair and finite-cover lifting -/

section MaxChartLifting

variable {n q k : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
  [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]

/-- Place a local Euclidean perturbation `v : R n → R q` into `M` using any maximal-atlas chart `d`. -/
def placeMax (d : OpenPartialHomeomorph M (R n)) (v : R n → R q) (y : M) : R q :=
  open Classical in if y ∈ d.source then v (d y) else 0

omit [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma support_placeMax {d : OpenPartialHomeomorph M (R n)} {L : Set M} {v : R n → R q}
    (hd : L ⊆ d.source) (hv : Off (d '' L) v) {y : M} (hy : y ∉ L) :
    placeMax d v y = 0 := by
  classical
  unfold placeMax
  split
  · rename_i h
    apply hv
    rintro ⟨z, hz, he⟩
    exact hy (d.injOn (hd hz) h he ▸ hz)
  · rfl

omit [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma placeMax_germ {d : OpenPartialHomeomorph M (R n)} {x : R n}
    (hx : x ∈ d.target) (v : R n → R q) :
    (placeMax d v) ∘ d.symm =ᶠ[𝓝 x] v := by
  classical
  filter_upwards [d.open_target.eventually_mem hx] with y hy
  simp [placeMax, d.map_target hy, d.right_inv hy]

lemma maps_placeMax {d : OpenPartialHomeomorph M (R n)}
    (hd_max : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M)
    {U L : Set M} {v : P → R n → R q} (hL : IsClosed L) (hd : L ⊆ d.source)
    (hv : ∀ a x, Family v a x) (ho : ∀ a, Off (d '' L) (v a)) :
    Maps n U (fun a => placeMax d (v a)) := by
  classical
  intro c x hx _ a
  by_cases hy : c.val.symm x ∈ L
  · have hmem : x ∈ (c.val.symm.trans d).source := ⟨hx, hd hy⟩
    have hc_max : c.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := IsManifold.subset_maximalAtlas c.property
    have hcompat := StructureGroupoid.compatible_of_mem_maximalAtlas hc_max hd_max
    have hu : Reg (d ∘ c.val.symm) x := by
      filter_upwards [(c.val.symm.trans d).open_source.eventually_mem hmem] with y hmy
      exact ((mem_contDiffGroupoid_iff.mp hcompat).1 y hmy).contDiffAt
        ((c.val.symm.trans d).open_source.mem_nhds hmy)
    refine ((hv a (d (c.val.symm x))).pull hu rfl).congr ?_
    filter_upwards [(c.val.symm.trans d).open_source.eventually_mem hmem] with y hmy
    intro b
    have hmy2 : c.val.symm y ∈ d.source := hmy.2
    simp only [localMap, placeMax, Function.comp_apply, hmy2, ↓reduceIte]
  · refine (Family.const (v := (0 : R n → R q)) (Reg.of_global contDiff_const)).congr ?_
    filter_upwards [(c.val.symm.continuousAt hx).eventually
      (hL.isOpen_compl.eventually_mem hy)] with y he
    exact fun b => (support_placeMax hd (ho b) he).symm

/-- Family smoothness of `a ↦ Y a ∘ d.symm` in any maximal-atlas chart `d`. -/
lemma maps_in_maxChart {U : Set M} {Y : P → M → R q} (hY : Maps n U Y)
    {d : OpenPartialHomeomorph M (R n)} (hd_max : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M)
    {a : P} {x : R n} (hx : x ∈ d.target) (hU : d.symm x ∈ U) :
    Family (fun b => Y b ∘ d.symm) a x := by
  let c : Chart n M := ⟨chartAt (R n) (d.symm x), chart_mem_atlas _ _⟩
  have hmem : x ∈ (d.symm.trans c.val).source := ⟨hx, mem_chart_source _ _⟩
  have hc_max : c.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := IsManifold.subset_maximalAtlas c.property
  have hcompat := StructureGroupoid.compatible_of_mem_maximalAtlas hd_max hc_max
  have hu : Reg (c.val ∘ d.symm) x := by
    filter_upwards [(d.symm.trans c.val).open_source.eventually_mem hmem] with y hmy
    exact ((mem_contDiffGroupoid_iff.mp hcompat).1 y hmy).contDiffAt
      ((d.symm.trans c.val).open_source.mem_nhds hmy)
  have hcx : c.val (d.symm x) ∈ c.val.target := c.val.map_source (mem_chart_source _ _)
  have hcU : c.val.symm (c.val (d.symm x)) ∈ U := by rwa [c.val.left_inv (mem_chart_source _ _)]
  refine ((hY c (c.val (d.symm x)) hcx hcU a).pull hu rfl).congr ?_
  filter_upwards [(d.symm.trans c.val).open_source.eventually_mem hmem] with y hmy
  intro b
  have hmy2 : d.symm y ∈ c.val.source := hmy.2
  simp only [localMap, Function.comp_apply, c.val.left_inv hmy2]

/-- Equality of `phiSig η` in any maximal-atlas chart `d` implies equality of `metricSig η` in any chart `c`. -/
lemma metricSig_eq_of_maxChart {η : Sig q} {f₁ f₂ : M → R q}
    {c : Chart n M} {d : OpenPartialHomeomorph M (R n)}
    (hd_max : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M)
    {x : R n} (hx : x ∈ c.val.target) (hdy : c.val.symm x ∈ d.source)
    (hf₁ : ContDiffAt ℝ ∞ (f₁ ∘ d.symm) (d (c.val.symm x)))
    (hf₂ : ContDiffAt ℝ ∞ (f₂ ∘ d.symm) (d (c.val.symm x)))
    (heq : phiSig η (f₁ ∘ d.symm) (d (c.val.symm x)) =
           phiSig η (f₂ ∘ d.symm) (d (c.val.symm x))) :
    metricSig η f₁ c x = metricSig η f₂ c x := by
  have hc_max : c.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := IsManifold.subset_maximalAtlas c.property
  have hcompat := StructureGroupoid.compatible_of_mem_maximalAtlas hc_max hd_max
  have hmem : x ∈ (c.val.symm.trans d).source := ⟨hx, hdy⟩
  have hcd_sm : ContDiffAt ℝ ∞ (d ∘ c.val.symm) x :=
    ((mem_contDiffGroupoid_iff.mp hcompat).1 x hmem).contDiffAt
      ((c.val.symm.trans d).open_source.mem_nhds hmem)
  have hpull (f : M → R q) (hf : ContDiffAt ℝ ∞ (f ∘ d.symm) (d (c.val.symm x))) (i j : Fin n) :
      metricSig η f c x i j =
        ∑ a, ∑ b,
          (fderiv ℝ (d ∘ c.val.symm) x (basisVector i) a) *
          (fderiv ℝ (d ∘ c.val.symm) x (basisVector j) b) *
          phiSig η (f ∘ d.symm) (d (c.val.symm x)) a b := by
    have hloc : localMap f c =ᶠ[𝓝 x] (f ∘ d.symm) ∘ (d ∘ c.val.symm) := by
      filter_upwards [(c.val.symm.trans d).open_source.eventually_mem hmem] with w hw
      have hw2 : c.val.symm w ∈ d.source := hw.2
      simp only [localMap, Function.comp_apply]
      rw [d.left_inv hw2]
    have hpart (l : Fin n) (r : Fin q) :
        partialMap f c x l r =
          ∑ a, fderiv ℝ (d ∘ c.val.symm) x (basisVector l) a *
            (fderiv ℝ (f ∘ d.symm) (d (c.val.symm x)) (basisVector a) r) := by
      unfold partialMap
      rw [hloc.fderiv_eq, fderiv_comp x (hf.differentiableAt (by simp))
        (hcd_sm.differentiableAt (by simp)), ContinuousLinearMap.comp_apply]
      conv_lhs => rw [← basis_sum (fderiv ℝ (d ∘ c.val.symm) x (basisVector l))]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    simp only [metricSig, hpart, phiSig]
    have hinner (r : Fin q) :
        η r * (∑ a, fderiv ℝ (d ∘ c.val.symm) x (basisVector i) a *
            fderiv ℝ (f ∘ d.symm) (d (c.val.symm x)) (basisVector a) r) *
          (∑ b, fderiv ℝ (d ∘ c.val.symm) x (basisVector j) b *
            fderiv ℝ (f ∘ d.symm) (d (c.val.symm x)) (basisVector b) r) =
        ∑ a, ∑ b, fderiv ℝ (d ∘ c.val.symm) x (basisVector i) a *
          fderiv ℝ (d ∘ c.val.symm) x (basisVector j) b *
          (η r * fderiv ℝ (f ∘ d.symm) (d (c.val.symm x)) (basisVector a) r *
            fderiv ℝ (f ∘ d.symm) (d (c.val.symm x)) (basisVector b) r) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
  funext i j
  rw [hpull f₁ hf₁ i j, hpull f₂ hf₂ i j, heq]

/-- Single maximal-atlas chart repair for a parametric metric family `g : P → Tensors n M`
solved at `t = 0` by `X p`. -/
theorem repairMaxChart [T2Space M] [CompactSpace P]
    {η : Sig q} {S : MachineSig (n := n) η k}
    {U K L : Set M} {g : P → Tensors n M}
    {X : P → M → R q} {Y : Time × P → M → R q}
    (hU : IsOpen U) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hLU : L ⊆ U)
    (d : OpenPartialHomeomorph M (R n)) (hd_max : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M)
    (hd : L ⊆ d.source)
    (hfit_X : ∀ p, ∀ y ∈ L, jet k (X p ∘ d.symm) (d y) ∈ S.domain)
    (hX : Maps n U X) (hg0 : ∀ p, SolvesSig η U (g p) (X p))
    (hY : Maps n U Y) (h0 : ∀ p, Y (0, p) = X p)
    (he : ∀ a, SolvesSig η (U \ K) (g a.2) (Y a)) :
    ∃ (r : Clip) (Z : Time × P → M → R q), Maps n U Z ∧
      (∀ a, SolvesSig η U (g a.2) (Z a)) ∧
      (∀ a, EqOn (Z a) (Y (r.re a)) Lᶜ) ∧
      (∀ a, Y (r.re a) = X a.2 → Z a = X a.2) := by
  classical
  have hc := (hKL.trans interior_subset).trans hd
  have hw : d '' K ⊆ interior (d '' L) :=
    (image_mono hKL).trans (interior_maximal (image_mono interior_subset)
      (d.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hd)))
  let f : Time × P → R n → R q := fun a => Y a ∘ d.symm
  let A : Set (R n) := d.target ∩ d.symm ⁻¹' U
  have hA : IsOpen A := d.symm.isOpen_inter_preimage hU
  have hsub : d '' L ⊆ A := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨d.map_source (hd hy), ?_⟩
    change d.symm (d y) ∈ U
    rw [d.left_inv (hd hy)]
    exact hLU hy
  let b : Time × P → R n → Mat n := fun a y =>
    if y ∈ A then phiSig η (X a.2 ∘ d.symm) y else phiSig η (f a) y
  have hf : On (d '' L) f := fun a y hy =>
    maps_in_maxChart hY hd_max (hsub hy).1 (hsub hy).2
  have hb : On (d '' L) b := by
    intro a y hy
    have hXf : Family (fun a' : Time × P => X a'.2 ∘ d.symm) a y :=
      (maps_in_maxChart hX hd_max (hsub hy).1 (hsub hy).2).reparam continuous_snd.continuousAt rfl
    refine (Family.metricSig (η := η) hXf).congr ?_
    filter_upwards [hA.eventually_mem (hsub hy)] with z hz
    intro w
    simp [b, hz]
  have hfit : ∀ p, ∀ x ∈ d '' L, jet k (f (0, p)) x ∈ S.domain := by
    rintro p _ ⟨y, hy, rfl⟩
    simp only [f, h0]
    exact hfit_X p y hy
  have hs : ∀ a, ∀ y ∈ d '' L, ∀ᶠ z in 𝓝 y, ∀ i l, b a z i l = b a z l i := by
    intro a y hy
    filter_upwards [hA.eventually_mem (hsub hy)] with z hz i l
    simp only [b, hz, ↓reduceIte, phiSig]
    refine Finset.sum_congr rfl fun r _ => by ring
  have ho : ∀ a, ∀ y ∉ d '' K, b a y = phiSig η (f a) y := by
    intro a y hy
    unfold b
    split
    · rename_i h
      have hnotK : d.symm y ∉ K := fun h' => hy ⟨_, h', d.right_inv h.1⟩
      -- Both `X a.2` and `Y a` solve `g a.2` at `d.symm y ∈ U \ K`, so their `phiSig` agree in chart `d`!
      let c : Chart n M := ⟨chartAt (R n) (d.symm y), chart_mem_atlas _ _⟩
      have hcy : d.symm y ∈ c.val.source := mem_chart_source _ _
      have hctgt : c.val (d.symm y) ∈ c.val.target := c.val.map_source hcy
      have hcsymm : c.val.symm (c.val (d.symm y)) = d.symm y := c.val.left_inv hcy
      have hmeq : metricSig η (X a.2) c (c.val (d.symm y)) =
          metricSig η (Y a) c (c.val (d.symm y)) := by
        rw [hg0 a.2 c _ hctgt (by rw [hcsymm]; exact h.2),
            he a c _ hctgt ⟨by rw [hcsymm]; exact h.2, by rw [hcsymm]; exact hnotK⟩]
      -- Pull back from `c` to `d` via `c ∘ d.symm`
      have hc_max : c.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M := IsManifold.subset_maximalAtlas c.property
      have hcompat := StructureGroupoid.compatible_of_mem_maximalAtlas hd_max hc_max
      have hmem_dc : y ∈ (d.symm.trans c.val).source := ⟨h.1, hcy⟩
      have hdc_sm : ContDiffAt ℝ ∞ (c.val ∘ d.symm) y :=
        ((mem_contDiffGroupoid_iff.mp hcompat).1 y hmem_dc).contDiffAt
          ((d.symm.trans c.val).open_source.mem_nhds hmem_dc)
      have hpull_dc (F : M → R q) (hFc : ContDiffAt ℝ ∞ (localMap F c) (c.val (d.symm y))) (i j : Fin n) :
          phiSig η (F ∘ d.symm) y i j =
            ∑ u, ∑ v,
              fderiv ℝ (c.val ∘ d.symm) y (basisVector i) u *
              fderiv ℝ (c.val ∘ d.symm) y (basisVector j) v *
              metricSig η F c (c.val (d.symm y)) u v := by
        have hloc : F ∘ d.symm =ᶠ[𝓝 y] (localMap F c) ∘ (c.val ∘ d.symm) := by
          filter_upwards [(d.symm.trans c.val).open_source.eventually_mem hmem_dc] with w hw
          have hw2 : d.symm w ∈ c.val.source := hw.2
          simp only [localMap, Function.comp_apply, c.val.left_inv hw2]
        have hpart (l : Fin n) (r : Fin q) :
            fderiv ℝ (F ∘ d.symm) y (basisVector l) r =
              ∑ u, fderiv ℝ (c.val ∘ d.symm) y (basisVector l) u *
                partialMap F c (c.val (d.symm y)) u r := by
          rw [hloc.fderiv_eq, fderiv_comp y (hFc.differentiableAt (by simp))
            (hdc_sm.differentiableAt (by simp)), ContinuousLinearMap.comp_apply]
          conv_lhs => rw [← basis_sum (fderiv ℝ (c.val ∘ d.symm) y (basisVector l))]
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, partialMap]
          rfl
        simp only [phiSig, hpart, metricSig]
        have hinner (r : Fin q) :
            η r * (∑ u, fderiv ℝ (c.val ∘ d.symm) y (basisVector i) u *
                partialMap F c (c.val (d.symm y)) u r) *
              (∑ v, fderiv ℝ (c.val ∘ d.symm) y (basisVector j) v *
                partialMap F c (c.val (d.symm y)) v r) =
            ∑ u, ∑ v, fderiv ℝ (c.val ∘ d.symm) y (basisVector i) u *
              fderiv ℝ (c.val ∘ d.symm) y (basisVector j) v *
              (η r * partialMap F c (c.val (d.symm y)) u r *
                partialMap F c (c.val (d.symm y)) v r) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.mul_sum]
      funext i j
      rw [hpull_dc (X a.2) (hX c _ hctgt (by rw [hcsymm]; exact h.2) a.2).atPt i j,
          hpull_dc (Y a) (hY c _ hctgt (by rw [hcsymm]; exact h.2) a).atPt i j, hmeq]
    · rfl
  have hstat_eq (a : Time × P) (hYX : Y a = X a.2) : b a = phiSig η (f a) := by
    funext y
    unfold b f
    split
    · rw [hYX]
    · rfl
  obtain ⟨r, u, hu, huo, hue, hfix⟩ := local_inverseSig S
    (hK.image_of_continuousOn (d.continuousOn.mono hc))
    (hL.image_of_continuousOn (d.continuousOn.mono hd)) hw hf hb hfit hs ho
    (fun p => hstat_eq (0, p) (h0 p))
  let Z : Time × P → M → R q := fun a => Y (r.re a) + placeMax d (u a)
  have hz : Maps n U Z := (hY.reparam r.continuous).add (maps_placeMax hd_max hL.isClosed hd hu huo)
  have hoff (a) : EqOn (Z a) (Y (r.re a)) Lᶜ := fun y hy =>
    add_eq_left.mpr (support_placeMax hd (huo a) hy)
  refine ⟨r, Z, hz, ?_, hoff, ?_⟩
  · intro a c x hx hy
    by_cases hw' : c.val.symm x ∈ L
    · have hdx : d (c.val.symm x) ∈ A := hsub ⟨_, hw', rfl⟩
      have h1 : Z a ∘ d.symm =ᶠ[𝓝 (d (c.val.symm x))] f (r.re a) + u a :=
        (EventuallyEq.refl _ (f (r.re a))).add (placeMax_germ hdx.1 (u a))
      have hphi_eq : phiSig η (Z a ∘ d.symm) (d (c.val.symm x)) =
          phiSig η (X a.2 ∘ d.symm) (d (c.val.symm x)) := by
        have h3 : phiSig η (Z a ∘ d.symm) (d (c.val.symm x)) =
            phiSig η (f (r.re a) + u a) (d (c.val.symm x)) := by
          simp only [phiSig_eq_pairSig, pairSig, h1.fderiv_eq]
        rw [h3, hue]
        simp [b, hdx, Clip.re]
      have hZ_d : ContDiffAt ℝ ∞ (Z a ∘ d.symm) (d (c.val.symm x)) :=
        (maps_in_maxChart hz hd_max hdx.1 hdx.2 (a := a)).atPt
      have hX_d : ContDiffAt ℝ ∞ (X a.2 ∘ d.symm) (d (c.val.symm x)) :=
        (maps_in_maxChart hX hd_max hdx.1 hdx.2 (a := a.2)).atPt
      exact (metricSig_eq_of_maxChart hd_max hx (hd hw') hZ_d hX_d hphi_eq).trans (hg0 a.2 c x hx hy)
    · have h1 : Z a =ᶠ[𝓝 (c.val.symm x)] Y (r.re a) :=
        (hL.isClosed.isOpen_compl.eventually_mem hw').mono fun _ h => hoff a h
      exact (metricSig_congr hx h1).trans
        (he (r.re a) c x hx ⟨hy, fun h => hw' (interior_subset (hKL h))⟩)
  · intro a hYX
    have hu' := hfix a (hstat_eq (r.re a) hYX)
    funext y
    simp [Z, hu', placeMax, hYX]

/-- Parametric carried state for finite-cover lifting without regularity clipping yet. -/
def CarriedParam {η : Sig q} (U V : Set M) (g : P → Tensors n M)
    (X : P → M → R q) (H : Time × P → M → R q) (A : Set M) : Prop :=
  ∃ (Y : Time × P → M → R q) (W D : Set M) (s : Clip),
    IsOpen W ∧ A ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧
    Maps n U Y ∧ (∀ a, SolvesSig η U (g a.2) (Y a)) ∧ (∀ p, Y (0, p) = X p) ∧
    (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧ (∀ a, EqOn (Y a) (H (s.re a)) W) ∧
    (∀ p, (∀ t, EqOn (H (t, p)) (X p) V) → ∀ t, Y (t, p) = X p)

/-- Lifting step over a single compact piece `B ⊆ V ∩ d.source` with uniform `S.domain` regularity. -/
lemma carriedParam_step [T2Space M] [SecondCountableTopology M] [CompactSpace P]
    {η : Sig q} {S : MachineSig (n := n) η k}
    {U V A B : Set M} {g : P → Tensors n M}
    {X : P → M → R q} {H : Time × P → M → R q}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hX : Maps n U X) (hg0 : ∀ p, SolvesSig η U (g p) (X p))
    (hH : Maps n V H) (hHsol : ∀ a, SolvesSig η V (g a.2) (H a))
    (hH0 : ∀ p, EqOn (H (0, p)) (X p) V)
    (hA : IsCompact A) (prev : CarriedParam (η := η) U V g X H A)
    (hB : IsCompact B)
    (d : OpenPartialHomeomorph M (R n)) (hd_max : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M)
    (O_d : Set M) (hOd_open : IsOpen O_d) (hBOd : B ⊆ V ∩ O_d)
    (hOd_src : O_d ⊆ d.source)
    (hfit_Od : ∀ p, ∀ y ∈ O_d, jet k (X p ∘ d.symm) (d y) ∈ S.domain) :
    CarriedParam (η := η) U V g X H (A ∪ B) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨Y, W, D, s, hW, ha, hw, hD, hd, hY, hy, h0, hout, hold, hstat⟩ := prev
  have hv : IsOpen (V ∩ O_d) := hV.inter hOd_open
  obtain ⟨F, hF, hbf, hfv⟩ := exists_compact_between hB hv hBOd
  obtain ⟨χ, hχ, hχ₀, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, R n) (n := ⊤) hB.isClosed hbf
  let O := V ∩ interior {y | χ y = 1}
  have hO : IsOpen O := hV.inter isOpen_interior
  have hb : B ⊆ O := subset_inter (hBOd.trans inter_subset_left)
    (subset_interior_iff_mem_nhdsSet.mpr hχ)
  have hov : W ∪ O ⊆ V := union_subset hw inter_subset_left
  have hwo := hW.union hO
  let E := F \ (W ∪ O)
  have hE : IsCompact E := hF.diff hwo
  have he : E ⊆ (V ∩ O_d) \ (A ∪ B) :=
    fun _ h => ⟨hfv h.1, fun j => h.2 (union_subset_union ha hb j)⟩
  obtain ⟨L, hL, hel, hl⟩ := exists_compact_between hE
    (hv.sdiff (hA.union hB).isClosed) he
  have hlv : L ⊆ V := fun _ h => (hl h).1.1
  let Z := blend χ Y (H ∘ s.re)
  have hZ : Maps n U Z := maps_blend χ.contMDiff hF.isClosed (hfv.trans inter_subset_left)
    hχ₀ hY (hH.reparam s.continuous)
  have out (a) : EqOn (Z a) (Y a) Fᶜ := fun y h => by simp [Z, blend, hχ₀ y h]
  have agree (a) : EqOn (Z a) (H (s.re a)) (W ∪ O) := by
    rintro y (h | h)
    · simp [Z, blend, hold a h]
    · have h1 : χ y = 1 := interior_subset h.2
      simp only [Z, blend, Function.comp_apply, h1, one_smul, add_sub_cancel]
  have zero (a) (h : Y a = X a.2) (e : EqOn (H (s.re a)) (X a.2) V) : Z a = X a.2 := by
    funext y
    by_cases hf : y ∈ F
    · simp [Z, blend, h, e (hfv hf).1]
    · exact (out a hf).trans (congrFun h y)
  have hz0 (p : P) : Z (0, p) = X p := zero _ (h0 p) (by rw [s.start]; exact hH0 p)
  have hz (a) : SolvesSig η (U \ E) (g a.2) (Z a) := by
    intro c x hx ht
    by_cases hm : c.val.symm x ∈ W ∪ O
    · have e := (agree a).eventuallyEq_of_mem (hwo.mem_nhds hm)
      exact (metricSig_congr hx e).trans (hHsol (s.re a) c x hx (hov hm))
    · have hf : c.val.symm x ∉ F := fun h => ht.2 ⟨h, hm⟩
      have e := (out a).eventuallyEq_of_mem (hF.isClosed.isOpen_compl.mem_nhds hf)
      exact (metricSig_congr hx e).trans (hy a c x hx ht.1)
  obtain ⟨r, R, hR, hr, hro, hr0⟩ := repairMaxChart hU hE hL hel (hlv.trans hVU)
    d hd_max (fun y hy => hOd_src (hl hy).1.2) (fun p y hy => hfit_Od p y (hl hy).1.2)
    hX hg0 hZ hz0 hz
  refine ⟨R, (W ∪ O) \ L, D ∪ F ∪ L, s.thenDo r, hwo.sdiff hL.isClosed,
    fun _ h => ⟨union_subset_union ha hb h, fun j => (hl j).2 h⟩,
    fun _ h => hov h.1, (hD.union hF).union hL,
    union_subset (union_subset hd (hfv.trans inter_subset_left)) hlv, hR, hr, ?_, ?_, ?_, ?_⟩
  · intro p
    exact hr0 (0, p) (by rw [r.start]; exact hz0 p)
  · intro a y h
    have h₁ : y ∉ L := fun e => h (Or.inr e)
    have h₂ : y ∉ F := fun e => h (Or.inl (Or.inr e))
    have h₃ : y ∉ D := fun e => h (Or.inl (Or.inl e))
    exact (hro a h₁).trans ((out _ h₂).trans (hout _ h₃))
  · exact fun a _ h => (hro a h.2).trans (agree _ h.1)
  · intro p e t
    exact hr0 (t, p) (zero _ (hstat p e _) (e _))

/-- Finite-cover spatial lifting when every `y ∈ K` has a uniform-in-`P` maximal-atlas chart in `S.domain`. -/
theorem liftingMaxCover [T2Space M] [SecondCountableTopology M] [CompactSpace P]
    {η : Sig q} {S : MachineSig (n := n) η k}
    {U V K : Set M} {g : P → Tensors n M}
    {X : P → M → R q} {H : Time × P → M → R q}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) (hVU : V ⊆ U)
    (hX : Maps n U X) (hg0 : ∀ p, SolvesSig η U (g p) (X p))
    (hH : Maps n V H) (hHsol : ∀ a, SolvesSig η V (g a.2) (H a))
    (hH0 : ∀ p, EqOn (H (0, p)) (X p) V)
    (hcov : ∀ y ∈ K, ∃ d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M,
      ∃ O_d, IsOpen O_d ∧ y ∈ O_d ∧ O_d ⊆ d.source ∧
      ∀ p, ∀ z ∈ O_d, jet k (X p ∘ d.symm) (d z) ∈ S.domain) :
    CarriedParam (η := η) U V g X H K := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let R := CarriedParam (η := η) U V g X H
  have empty : R ∅ := by
    refine ⟨X ∘ Prod.snd, ∅, ∅, ⟨id, continuous_id, Eventually.of_forall fun _ => rfl⟩,
      isOpen_empty, Subset.rfl, empty_subset _, isCompact_empty, empty_subset _,
      hX.reparam continuous_snd, fun a => hg0 a.2,
      fun _ => rfl, fun _ _ _ => rfl, fun _ _ h => False.elim h, fun _ _ _ => rfl⟩
  let extend := fun B : Set M => ∀ A, IsCompact A → R A →
    ∃ D, IsCompact D ∧ A ∪ B ⊆ D ∧ R D
  have e : extend K := by
    refine hK.induction_on (p := extend) ?_ ?_ ?_ ?_
    · exact fun A hA h => ⟨A, hA, union_subset Subset.rfl (empty_subset _), h⟩
    · exact fun _ _ h e A hA ha => by
        obtain ⟨D, hD, hs, hr⟩ := e A hA ha
        exact ⟨D, hD, (union_subset_union Subset.rfl h).trans hs, hr⟩
    · intro B E eb ee A hA ha
      obtain ⟨D, hD, h1, hd⟩ := eb A hA ha
      obtain ⟨F, hF, h2, hf⟩ := ee D hD hd
      exact ⟨F, hF, by rw [← union_assoc]; exact (union_subset_union h1 Subset.rfl).trans h2, hf⟩
    · intro y hy
      obtain ⟨d, hd_max, O_d, hOd_open, hyOd, hOd_src, hfit_Od⟩ := hcov y hy
      obtain ⟨B, hB, hb, hv⟩ := exists_compact_subset (hV.inter hOd_open)
        (show y ∈ V ∩ O_d from ⟨hKV hy, hyOd⟩)
      exact ⟨B, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hb),
        fun A hA ha => ⟨A ∪ B, hA.union hB, Subset.rfl,
          carriedParam_step hU hV hVU hX hg0 hH hHsol hH0 hA ha hB d hd_max O_d hOd_open hv hOd_src hfit_Od⟩⟩
  obtain ⟨D, _, hs, Y, W, F, s, hW, hd, rest⟩ := e ∅ isCompact_empty empty
  exact ⟨Y, W, F, s, hW, subset_union_right.trans (hs.trans hd), rest⟩

end MaxChartLifting

/-! ### 4. Stability of `RegularInv`, parameter-partition diagonal lifting, and `LiftsInv` -/

section ParametricMicroflexibility

variable {n q k : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
  [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]

/-- Stability of `RegularInv S U (Y (t, p))` near `t = 0` when `Y (t, p) = X p` outside compact `D ⊆ U`. -/
lemma stableInv [T2Space M] [CompactSpace P]
    {η : Sig q} {S : MachineSig (n := n) η k}
    {U D : Set M} {X : P → M → R q} {Y : Time × P → M → R q}
    (hXreg : ∀ p, RegularInv S U (X p))
    (hY : Maps n U Y) (h0 : ∀ p, Y (0, p) = X p)
    (hD : IsCompact D) (hDU : D ⊆ U) (ho : ∀ a, EqOn (Y a) (X a.2) Dᶜ) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, RegularInv S U (Y (t, p)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  have hcov_fin : ∃ (N : ℕ) (cs : Fin N → Chart n M) (Bs : Fin N → Set M),
      (∀ i, IsCompact (Bs i)) ∧ (∀ i, Bs i ⊆ (cs i).val.source ∩ D) ∧
      D ⊆ ⋃ i, Bs i := by
    have hloc : ∀ y ∈ D, ∃ (c : Chart n M) (B : Set M),
        IsCompact B ∧ y ∈ interior B ∧ B ⊆ c.val.source := by
      intro y _
      let c : Chart n M := ⟨chartAt (R n) y, chart_mem_atlas _ _⟩
      obtain ⟨B, hB, hb, hsub⟩ := exists_compact_subset c.val.open_source (mem_chart_source _ _)
      exact ⟨c, B, hB, hb, hsub⟩
    choose c B hBc hBi hBsub using fun y : D => hloc y.val y.property
    obtain ⟨s, hs⟩ := hD.elim_finite_subcover (fun y : D => interior (B y)) (fun _ => isOpen_interior)
      fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hBi ⟨y, hy⟩⟩
    classical
    let e := s.equivFin
    refine ⟨s.card, fun i => c (e.symm i).val, fun i => B (e.symm i).val ∩ D,
      fun i => (hBc _).inter_right hD.isClosed,
      fun i => inter_subset_inter_left D (hBsub _), fun y hy => ?_⟩
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.mp (hs hy)
    refine mem_iUnion.mpr ⟨e ⟨u, hu⟩, ?_⟩
    have hsymm : (e.symm (e ⟨u, hu⟩)).val = u := by simp
    rw [hsymm]
    exact ⟨interior_subset hyu, hy⟩
  obtain ⟨N, cs, Bs, hBs_comp, hBs_sub, hD_cov⟩ := hcov_fin
  have hopen_om : IsOpen (OmegaInvLoc S) := (omegaInvLoc_isOpen_and_contains S).1
  have he : ∀ᶠ t in 𝓝 (0 : Time), ∀ i : Fin N, ∀ p, ∀ y ∈ Bs i,
      jet k (localMap (Y (t, p)) (cs i)) ((cs i).val y) ∈ OmegaInvLoc S := by
    have he' : ∀ᶠ t in 𝓝 (0 : Time), ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ p, ∀ y ∈ Bs i,
        jet k (localMap (Y (t, p)) (cs i)) ((cs i).val y) ∈ OmegaInvLoc S := by
      refine (Finset.eventually_all Finset.univ).mpr fun i _ => ?_
      let Kimg := (cs i).val '' Bs i
      have hKimg : IsCompact Kimg :=
        (hBs_comp i).image_of_continuousOn ((cs i).val.continuousOn.mono ((hBs_sub i).trans inter_subset_left))
      have hstep : ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ Kimg,
          jet k (localMap (Y (t, p)) (cs i)) x ∈ OmegaInvLoc S := by
        refine over_set (B := fun z => jet k (localMap (Y z.1) (cs i)) z.2 ∈ OmegaInvLoc S) hKimg ?_
        rintro p _ ⟨y, hy, rfl⟩
        have hysrc : y ∈ (cs i).val.source := (hBs_sub i hy).1
        have hyU : y ∈ U := hDU (hBs_sub i hy).2
        have hxtgt : (cs i).val y ∈ (cs i).val.target := (cs i).val.map_source hysrc
        have hxsymm : (cs i).val.symm ((cs i).val y) ∈ U := by rwa [(cs i).val.left_inv hysrc]
        have hu := (hY (cs i) _ hxtgt hxsymm (0, p)).jets k
        apply hu.eventually
        apply hopen_om.eventually_mem
        dsimp only
        rw [h0]
        exact hXreg p (cs i) _ hxtgt hxsymm
      filter_upwards [hstep] with t ht p y hy
      exact ht p _ ⟨y, hy, rfl⟩
    filter_upwards [he'] with t ht i p y hy
    exact ht i (Finset.mem_univ i) p y hy
  filter_upwards [he] with t ht p
  rw [regularInv_iff_maximalAtlas_on S (fun c x hx hy => (hY c x hx hy (t, p)).atPt)]
  intro y hyU
  by_cases hyD : y ∈ D
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hD_cov hyD)
    have hysrc : y ∈ (cs i).val.source := (hBs_sub i hi).1
    have hxtgt : (cs i).val y ∈ (cs i).val.target := (cs i).val.map_source hysrc
    have hxsymm : (cs i).val.symm ((cs i).val y) ∈ U := by rwa [(cs i).val.left_inv hysrc]
    exact maximalAtlas_of_mem_omegaInvLoc S hysrc (hY (cs i) _ hxtgt hxsymm (t, p)).atPt (ht i p y hi)
  · -- Outside compact D, `Y (t, p) =ᶠ[𝓝 y] X p`, so the k-jet matches `X p`!
    let c : Chart n M := ⟨chartAt (R n) y, chart_mem_atlas _ _⟩
    have hyc : y ∈ c.val.source := mem_chart_source _ _
    have hxtgt : c.val y ∈ c.val.target := c.val.map_source hyc
    have hxsymm : c.val.symm (c.val y) ∈ U := by rwa [c.val.left_inv hyc]
    have heq : localMap (Y (t, p)) c =ᶠ[𝓝 (c.val y)] localMap (X p) c := by
      apply local_congr hxtgt
      rw [c.val.left_inv hyc]
      exact (ho (t, p)).eventuallyEq_of_mem (hD.isClosed.isOpen_compl.mem_nhds hyD)
    have hj : jet k (localMap (Y (t, p)) c) (c.val y) = jet k (localMap (X p) c) (c.val y) :=
      funext fun _ => (heq.iteratedFDeriv ℝ _).eq_of_nhds
    have hmem : jet k (localMap (Y (t, p)) c) (c.val y) ∈ OmegaInvLoc S := by
      rw [hj]
      exact hXreg p c _ hxtgt hxsymm
    exact maximalAtlas_of_mem_omegaInvLoc S hyc (hY c _ hxtgt hxsymm (t, p)).atPt hmem

private def mulTime (t : Time) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : Time :=
  ⟨t.val * r, ⟨mul_nonneg t.property.1 hr.1,
    (mul_le_mul t.property.2 hr.2 hr.1 zero_le_one).trans (by norm_num)⟩⟩

private def addClampTime (a b : Time) : Time :=
  ⟨min 1 (a.val + b.val), ⟨le_min zero_le_one (add_nonneg a.property.1 b.property.1), min_le_left _ _⟩⟩

private lemma clip_time_zero' (s : Clip) : s.time 0 = 0 :=
  congrArg Prod.fst (s.start (a := ()))

private lemma family_congr_param {n : ℕ} {Q F : Type} [TopologicalSpace Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Q → R n → F} {p : Q} {x : R n}
    (hf : Family f p x) (heq : ∀ᶠ b in 𝓝 p, f b = g b) : Family g p x := by
  have hev : ∀ᶠ z : Q × R n in 𝓝 (p, x), f z.1 = g z.1 :=
    (continuousAt_fst : ContinuousAt Prod.fst (p, x)).eventually heq
  refine ⟨(hf.reg.and hev).mono fun z ⟨hr, he⟩ => he ▸ hr, fun j => ?_⟩
  exact (hf.joint j).congr (hev.mono fun z he => by simp [he])

/-- Full parametric microflexibility for the `Diff(M)`-invariant locus `OmegaInvLoc S`,
allowing the metric `g : P → Tensors n M` to depend on the compact parameter `p ∈ P`. -/
theorem liftsInvParam [T2Space M] [SecondCountableTopology M] [T2Space P] [CompactSpace P]
    {η : Sig q} (S : MachineSig (n := n) η k)
    (U V K : Set M) (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) (hVU : V ⊆ U)
    (g : P → Tensors n M) (X : P → M → R q) (H : Time × P → M → R q)
    (hXmaps : Maps n U X) (hXsol : ∀ p, SolvesSig η U (g p) (X p))
    (hXreg : ∀ p, RegularInv S U (X p))
    (hHmaps : Maps n V H) (hHsol : ∀ a, SolvesSig η V (g a.2) (H a))
    (hH0 : ∀ p, EqOn (H (0, p)) (X p) V) :
    ∃ (Y : Time × P → M → R q) (W D : Set M) (ε : Time),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧ 0 < ε ∧
      Maps n U Y ∧ (∀ a, SolvesSig η U (g a.2) (Y a) ∧ RegularInv S U (Y a)) ∧
      (∀ p, Y (0, p) = X p) ∧
      (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧ (∀ t ≤ ε, ∀ p, EqOn (Y (t, p)) (H (t, p)) W) ∧
      (∀ p, (∀ t, EqOn (H (t, p)) (X p) V) → ∀ t, Y (t, p) = X p) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  -- Step 1: For each (p, y) ∈ P × K, find open O_P ∋ p, maximal-atlas chart d, and open O_M ∋ y
  -- with `jet k (X p' ∘ d.symm) (d z) ∈ S.domain` on O_P × O_M.
  have hlocal_py : ∀ (p : P), ∀ y ∈ K,
      ∃ (O_P : Set P) (d : OpenPartialHomeomorph M (R n)) (O_M : Set M),
        IsOpen O_P ∧ p ∈ O_P ∧
        d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M ∧
        IsOpen O_M ∧ y ∈ O_M ∧ O_M ⊆ d.source ∩ U ∧
        ∀ p' ∈ O_P, ∀ z ∈ O_M, jet k (X p' ∘ d.symm) (d z) ∈ S.domain := by
    intro p y hy
    obtain ⟨d, hd_max, hyd, hdom⟩ :=
      (regularInv_iff_maximalAtlas_on S (fun c x hx hu => (hXmaps c x hx hu p).atPt)).mp
        (hXreg p) y (hVU (hKV hy))
    have hdx_tgt : d y ∈ d.target := d.map_source hyd
    have hdx_U : d.symm (d y) ∈ U := by rw [d.left_inv hyd]; exact hVU (hKV hy)
    have hcont_jet : ContinuousAt (fun z : P × R n => jet k (X z.1 ∘ d.symm) z.2) (p, d y) :=
      (maps_in_maxChart hXmaps hd_max hdx_tgt hdx_U (a := p)).jets k
    have hcont_prod : ContinuousAt (fun z : P × M => (z.1, d z.2)) (p, y) :=
      continuousAt_fst.prodMk ((d.continuousAt hyd).comp continuousAt_snd)
    have hcont_tot : ContinuousAt (fun z : P × M => jet k (X z.1 ∘ d.symm) (d z.2)) (p, y) :=
      ContinuousAt.comp (g := fun z : P × R n => jet k (X z.1 ∘ d.symm) z.2)
        (f := fun z : P × M => (z.1, d z.2)) hcont_jet hcont_prod
    have hnhds : {z : P × M | jet k (X z.1 ∘ d.symm) (d z.2) ∈ S.domain} ∈ 𝓝 (p, y) :=
      hcont_tot.preimage_mem_nhds (S.isOpen.mem_nhds hdom)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨sP, hsP, sM, hsM, hsub⟩ := hnhds
    obtain ⟨O_P, hOP_sub, hOP_open, hpOP⟩ := mem_nhds_iff.mp hsP
    obtain ⟨O_M', hOM_sub, hOM_open, hyOM⟩ := mem_nhds_iff.mp hsM
    let O_M := O_M' ∩ (d.source ∩ U)
    refine ⟨O_P, d, O_M, hOP_open, hpOP, hd_max,
      hOM_open.inter (d.open_source.inter hU), ⟨hyOM, hyd, hVU (hKV hy)⟩, inter_subset_right,
      fun p' hp' z hz => hsub (show (p', z) ∈ sP ×ˢ sM from ⟨hOP_sub hp', hOM_sub hz.1⟩)⟩
  -- Step 2: For each p ∈ P, compact K is covered by finitely many (d_m, O_m), yielding one open O_p ∋ p.
  have hcover_p : ∀ p : P,
      ∃ (O_p : Set P) (M_p : ℕ)
        (ds : Fin M_p → OpenPartialHomeomorph M (R n))
        (OMs : Fin M_p → Set M) (BMs : Fin M_p → Set M),
        IsOpen O_p ∧ p ∈ O_p ∧
        (∀ m, ds m ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M) ∧
        (∀ m, IsOpen (OMs m) ∧ IsCompact (BMs m) ∧ BMs m ⊆ OMs m ∧ OMs m ⊆ (ds m).source ∩ U) ∧
        K ⊆ ⋃ m, interior (BMs m) ∧
        ∀ p' ∈ O_p, ∀ m, ∀ z ∈ OMs m, jet k (X p' ∘ (ds m).symm) (ds m z) ∈ S.domain := by
    intro p
    choose OP d OM hOP_open hpOP hd_max hOM_open hyOM hOM_sub hdom using
      fun y : K => hlocal_py p y.val y.property
    have hshrink : ∀ y : K, ∃ BM, IsCompact BM ∧ y.val ∈ interior BM ∧ BM ⊆ OM y :=
      fun y => exists_compact_subset (hOM_open y) (hyOM y)
    choose BM hBM_comp hBM_int hBM_sub using hshrink
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y : K => interior (BM y)) (fun _ => isOpen_interior)
      fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hBM_int ⟨y, hy⟩⟩
    classical
    let e := s.equivFin
    let O_p : Set P := ⋂ y ∈ s, OP y
    refine ⟨O_p, s.card, fun m => d (e.symm m).val, fun m => OM (e.symm m).val,
      fun m => BM (e.symm m).val,
      isOpen_biInter_finset fun y _ => hOP_open y,
      mem_iInter₂.mpr fun y _ => hpOP y,
      fun m => hd_max _,
      fun m => ⟨hOM_open _, hBM_comp _, hBM_sub _, hOM_sub _⟩,
      fun y hy => ?_,
      fun p' hp' m z hz => hdom _ p' (mem_iInter₂.mp hp' _ (e.symm m).property) z hz⟩
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.mp (hs hy)
    refine mem_iUnion.mpr ⟨e ⟨u, hu⟩, ?_⟩
    have hsymm : (e.symm (e ⟨u, hu⟩)).val = u := by simp
    dsimp only
    rwa [hsymm]
  choose Op Mp ds OMs BMs hOp_open hpOp hds_max hOMs hKcov hOp_dom using hcover_p
  -- Step 3: Compact P is covered by finitely many Op p_i (i : Fin N).
  obtain ⟨sP, hsP⟩ := isCompact_univ.elim_finite_subcover Op hOp_open
    fun p _ => mem_iUnion.mpr ⟨p, hpOp p⟩
  classical
  let eP := sP.equivFin
  let N : ℕ := sP.card
  let pOf : Fin N → P := fun i => (eP.symm i).val
  let Ocov : Fin N → Set P := fun i => Op (pOf i)
  have hOcov_open : ∀ i, IsOpen (Ocov i) := fun i => hOp_open (pOf i)
  have hOcov_cover : (univ : Set P) ⊆ ⋃ i : Fin N, Ocov i := fun p _ => by
    obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.mp (hsP (mem_univ p))
    refine mem_iUnion.mpr ⟨eP ⟨u, hu⟩, ?_⟩
    have hsymm : pOf (eP ⟨u, hu⟩) = u := by simp [pOf]
    dsimp only [Ocov]
    rwa [hsymm]
  -- Step 4: Continuous partition of unity ρ : Fin N → C(P, ℝ) subordinate to Ocov,
  -- and compact K_i ⊆ Ocov i with tsupport (ρ i) ⊆ interior (K_i).
  obtain ⟨ρ, hρ_sub, hρ_sum, hρ_Icc, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hOcov_open isCompact_univ hOcov_cover
  have hKi_ex : ∀ i : Fin N, ∃ Ki : Set P, IsCompact Ki ∧ tsupport (ρ i) ⊆ interior Ki ∧ Ki ⊆ Ocov i :=
    fun i => exists_compact_between (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
      (hOcov_open i) (hρ_sub i)
  choose KP hKP_comp hKP_int hKP_sub using hKi_ex
  -- Cumulative partition sums τ j p = ∑_{l < j} ρ l p ∈ [0, 1]
  let τ : ℕ → P → ℝ := fun j p => ∑ l : Fin N, if l.val < j then ρ l p else 0
  have hτ_cont : ∀ j, Continuous (τ j) := by
    intro j
    have hsum : ∀ s : Finset (Fin N), Continuous (fun p : P => ∑ l ∈ s, if l.val < j then ρ l p else 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        refine Continuous.add ?_ ih
        by_cases hlj : a.val < j
        · simpa [hlj] using (ρ a).continuous
        · simpa [hlj] using continuous_const
    exact hsum Finset.univ
  have hτ_Icc : ∀ j p, τ j p ∈ Icc (0 : ℝ) 1 := by
    intro j p
    constructor
    · refine Finset.sum_nonneg fun l _ => ?_
      split_ifs
      · exact (hρ_Icc l p).1
      · exact le_refl 0
    · calc τ j p ≤ ∑ l : Fin N, ρ l p := Finset.sum_le_sum fun l _ => by
            split_ifs
            · exact le_refl _
            · exact (hρ_Icc l p).1
        _ = 1 := by
            have h := hρ_sum (mem_univ p)
            simpa [Finset.sum_apply] using h
  have hτ_zero : ∀ p, τ 0 p = 0 := fun p => by simp [τ]
  have hτ_N : ∀ p, τ N p = 1 := fun p => by
    have h := hρ_sum (mem_univ p)
    simpa [τ, Fin.is_lt, Finset.sum_apply] using h
  have hτ_succ : ∀ (j : ℕ) (hj : j < N) (p : P), τ (j + 1) p = τ j p + ρ ⟨j, hj⟩ p := by
    intro j hj p
    dsimp [τ]
    have hsplit : ∀ l : Fin N,
        (if l.val < j + 1 then ρ l p else 0) =
          (if l.val < j then ρ l p else 0) + (if l = ⟨j, hj⟩ then ρ l p else 0) := by
      intro l
      by_cases hlt : l.val < j
      · have hlt1 : l.val < j + 1 := Nat.lt_succ_of_lt hlt
        have hne : l ≠ ⟨j, hj⟩ := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
        simp [hlt, hlt1, hne]
      · by_cases heq : l = ⟨j, hj⟩
        · subst heq; simp
        · have hne_val : l.val ≠ j := fun h => heq (Fin.ext h)
          have hnot1 : ¬ l.val < j + 1 := by omega
          simp [hlt, heq, hnot1]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Step 5: Induct on j = 0 .. N to build Z_j matching H(s_j(t) * τ_j(p), p) on W_j ⊇ K!
  let Inv : ℕ → Prop := fun j =>
    ∃ (Z : Time × P → M → R q) (W D : Set M) (s : Clip),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧
      Maps n U Z ∧ (∀ a, SolvesSig η U (g a.2) (Z a)) ∧ (∀ p, Z (0, p) = X p) ∧
      (∀ a, EqOn (Z a) (X a.2) Dᶜ) ∧
      (∀ a, EqOn (Z a) (H (mulTime (s.time a.1) (τ j a.2) (hτ_Icc j a.2), a.2)) W) ∧
      (∀ p, (∀ t, EqOn (H (t, p)) (X p) V) → ∀ t, Z (t, p) = X p)
  have hInv : ∀ j, j ≤ N → Inv j := by
    intro j hjN
    induction j with
    | zero =>
      refine ⟨X ∘ Prod.snd, V, ∅, ⟨id, continuous_id, Eventually.of_forall fun _ => rfl⟩,
        hV, hKV, Subset.rfl, isCompact_empty, empty_subset _,
        hXmaps.reparam continuous_snd, fun a => hXsol a.2, fun _ => rfl,
        fun _ _ _ => rfl, ?_, fun _ _ _ => rfl⟩
      intro a y hy
      have h0t : mulTime a.1 (τ 0 a.2) (hτ_Icc 0 a.2) = 0 := Subtype.ext (by simp [mulTime, hτ_zero])
      change X a.2 y = H (mulTime a.1 (τ 0 a.2) (hτ_Icc 0 a.2), a.2) y
      rw [h0t]
      exact (hH0 a.2 hy).symm
    | succ j ih =>
      have hj : j < N := Nat.lt_of_succ_le hjN
      obtain ⟨Zj, Wj, Dj, sj, hWj, hKWj, hWjV, hDj, hDjV, hZj_maps, hZj_sol, hZj0,
        hZj_off, hZj_hold, hZj_stat⟩ := ih (Nat.le_of_lt hj)
      let i : Fin N := ⟨j, hj⟩
      let p_i : P := pOf i
      -- Substep 5a: Clip t₁ by cj so Zj (cj.time t₁, p) stays in S.domain on each compact BMs p_i m for p ∈ KP i!
      let Q := KP i
      have : CompactSpace Q := isCompact_iff_compactSpace.mp (hKP_comp i)
      have hstay : ∀ m : Fin (Mp p_i),
          ∀ᶠ t₁ in 𝓝 (0 : Time), ∀ (q : Q), ∀ z ∈ BMs p_i m,
            jet k (Zj (t₁, q.val) ∘ (ds p_i m).symm) (ds p_i m z) ∈ S.domain := by
        intro m
        let dm := ds p_i m
        let Bm := BMs p_i m
        have hBm_src : Bm ⊆ dm.source := (hOMs p_i m).2.2.1.trans ((hOMs p_i m).2.2.2.trans inter_subset_left)
        have hBm_U : Bm ⊆ U := (hOMs p_i m).2.2.1.trans ((hOMs p_i m).2.2.2.trans inter_subset_right)
        have hBimg : IsCompact (dm '' Bm) :=
          (hOMs p_i m).2.1.image_of_continuousOn (dm.continuousOn.mono hBm_src)
        have hover : ∀ᶠ t₁ in 𝓝 (0 : Time), ∀ (q : Q), ∀ x ∈ dm '' Bm,
            jet k (Zj (t₁, q.val) ∘ dm.symm) x ∈ S.domain := by
          refine over_set (P := Q)
            (B := fun w : (Time × Q) × R n => jet k (Zj (w.1.1, w.1.2.val) ∘ dm.symm) w.2 ∈ S.domain)
            hBimg ?_
          rintro q _ ⟨z, hz, rfl⟩
          have hz_tgt : dm z ∈ dm.target := dm.map_source (hBm_src hz)
          have hz_U : dm.symm (dm z) ∈ U := by rw [dm.left_inv (hBm_src hz)]; exact hBm_U hz
          have hfam : Family (fun w : Time × Q => Zj (w.1, w.2.val) ∘ dm.symm) (0, q) (dm z) :=
            (maps_in_maxChart hZj_maps (hds_max p_i m) hz_tgt hz_U (a := (0, q.val))).reparam
              (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousAt rfl
          apply (hfam.jets k).eventually
          apply S.isOpen.eventually_mem
          dsimp only
          rw [hZj0 q.val]
          exact hOp_dom p_i q.val (hKP_sub i q.property) m z ((hOMs p_i m).2.2.1 hz)
        filter_upwards [hover] with t₁ ht₁ q z hz
        exact ht₁ q _ ⟨z, hz, rfl⟩
      obtain ⟨cj, hcj⟩ := clip ((Finset.eventually_all Finset.univ).mpr fun m _ => hstay m)
      -- Substep 5b: Define X̃ on compact parameter space PQ := Time × Q, and homotopy H̃ on Wj!
      let PQ := Time × Q
      let Xtilde : PQ → M → R q := fun w => Zj (cj.time w.1, w.2.val)
      let gtilde : PQ → Tensors n M := fun w => g w.2.val
      let timeMap : Time × PQ → Time := fun a =>
        addClampTime
          (mulTime (sj.time (cj.time a.2.1)) (τ j a.2.2.val) (hτ_Icc j a.2.2.val))
          (mulTime a.1 (ρ i a.2.2.val) (hρ_Icc i a.2.2.val))
      have htimeMap_cont : Continuous timeMap := by
        refine Continuous.subtype_mk (continuous_const.min (Continuous.add ?_ ?_)) _
        · exact (continuous_subtypeVal.comp (sj.cont.comp (cj.cont.comp (continuous_fst.comp continuous_snd)))).mul
            ((hτ_cont j).comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
        · exact (continuous_subtypeVal.comp continuous_fst).mul
            ((ρ i).continuous.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
      let Htilde : Time × PQ → M → R q := fun a => H (timeMap a, a.2.2.val)
      have hXtilde_maps : Maps n U Xtilde :=
        hZj_maps.reparam ((cj.cont.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))
      have hXtilde_sol : ∀ w : PQ, SolvesSig η U (gtilde w) (Xtilde w) :=
        fun w => hZj_sol (cj.time w.1, w.2.val)
      have hHtilde_maps : Maps n Wj Htilde := fun c x hx hy a =>
        (hHmaps.reparam (htimeMap_cont.prodMk (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))))
          c x hx (hWjV hy) a
      have hHtilde_sol : ∀ a : Time × PQ, SolvesSig η Wj (gtilde a.2) (Htilde a) :=
        fun a c x hx hy => hHsol (timeMap a, a.2.2.val) c x hx (hWjV hy)
      have hHtilde0 : ∀ w : PQ, EqOn (Htilde (0, w)) (Xtilde w) Wj := by
        intro w y hy
        have htm0 : timeMap (0, w) = mulTime (sj.time (cj.time w.1)) (τ j w.2.val) (hτ_Icc j w.2.val) := by
          apply Subtype.ext
          change min 1 ((sj.time (cj.time w.1)).val * τ j w.2.val + (0 : ℝ) * ρ i w.2.val) =
            (sj.time (cj.time w.1)).val * τ j w.2.val
          rw [zero_mul, add_zero, min_eq_right]
          exact (mulTime (sj.time (cj.time w.1)) (τ j w.2.val) (hτ_Icc j w.2.val)).property.2
        change H (timeMap (0, w), w.2.val) y = Zj (cj.time w.1, w.2.val) y
        rw [htm0]
        exact (hZj_hold (cj.time w.1, w.2.val) hy).symm
      have hcov_tilde : ∀ y ∈ K, ∃ d ∈ IsManifold.maximalAtlas 𝓘(ℝ, R n) ∞ M,
          ∃ O_d, IsOpen O_d ∧ y ∈ O_d ∧ O_d ⊆ d.source ∧
          ∀ w : PQ, ∀ z ∈ O_d, jet k (Xtilde w ∘ d.symm) (d z) ∈ S.domain := by
        intro y hy
        obtain ⟨m, hm⟩ := mem_iUnion.mp (hKcov p_i hy)
        refine ⟨ds p_i m, hds_max p_i m, interior (BMs p_i m), isOpen_interior, hm,
          interior_subset.trans ((hOMs p_i m).2.2.1.trans ((hOMs p_i m).2.2.2.trans inter_subset_left)),
          fun w z hz => hcj w.1 m (Finset.mem_univ m) w.2 z (interior_subset hz)⟩
      -- Substep 5c: Apply `liftingMaxCover` on `PQ = Time × KP i`!
      obtain ⟨Ytilde, Wnext, Dnext, rj, hWnext, hKWnext, hWnextWj, hDnext, hDnextWj,
        hYtilde_maps, hYtilde_sol, hYtilde0, hYtilde_off, hYtilde_hold, hYtilde_stat⟩ :=
        liftingMaxCover hU hWj hK hKWj (hWjV.trans hVU) hXtilde_maps hXtilde_sol
          hHtilde_maps hHtilde_sol hHtilde0 hcov_tilde
      -- Substep 5d: Clip t by ej so rj.time (sj.time (cj.time (ej.time t))) = sj.time (cj.time (ej.time t))!
      have hdiag_fix : ∀ᶠ t in 𝓝 (0 : Time),
          rj.time (sj.time (cj.time t)) = sj.time (cj.time t) := by
        have hcont_sc : ContinuousAt (fun t : Time => sj.time (cj.time t)) 0 :=
          (sj.cont.comp cj.cont).continuousAt
        have hsc0 : sj.time (cj.time 0) = 0 := by rw [clip_time_zero', clip_time_zero']
        exact hcont_sc.eventually (show ∀ᶠ y in 𝓝 ((fun t : Time => sj.time (cj.time t)) 0), rj.time y = y by
          dsimp only; rw [hsc0]; exact rj.fixed)
      obtain ⟨ej, hej⟩ := clip hdiag_fix
      let snext : Clip := sj.thenDo (cj.thenDo ej)
      have hsnext_time : ∀ t, snext.time t = sj.time (cj.time (ej.time t)) := fun _ => rfl
      have hrj_snext : ∀ t, rj.time (snext.time t) = snext.time t := hej
      -- Substep 5e: Define Znext on Time × P piecewise over KP i vs (tsupport (ρ i))ᶜ!
      let Znext : Time × P → M → R q := fun a =>
        if hp : a.2 ∈ KP i then Ytilde (snext.time a.1, (ej.time a.1, ⟨a.2, hp⟩))
        else Zj (cj.time (ej.time a.1), a.2)
      -- When ρ i p = 0 and p ∈ KP i, Htilde is stationary at (t₁, ⟨p, hp⟩), so Ytilde = Zj!
      have hZnext_eq_Zj_of_rho_zero : ∀ (t : Time) (p : P), ρ i p = 0 →
          Znext (t, p) = Zj (cj.time (ej.time t), p) := by
        intro t p hρ0
        dsimp only [Znext]
        split_ifs with hp
        · apply hYtilde_stat (ej.time t, ⟨p, hp⟩)
          intro t₂ y hy
          have htm : timeMap (t₂, (ej.time t, ⟨p, hp⟩)) =
              mulTime (sj.time (cj.time (ej.time t))) (τ j p) (hτ_Icc j p) := by
            apply Subtype.ext
            change min 1 ((sj.time (cj.time (ej.time t))).val * τ j p + t₂.val * ρ i p) =
              (sj.time (cj.time (ej.time t))).val * τ j p
            rw [hρ0, mul_zero, add_zero, min_eq_right]
            exact (mulTime (sj.time (cj.time (ej.time t))) (τ j p) (hτ_Icc j p)).property.2
          change H (timeMap (t₂, (ej.time t, ⟨p, hp⟩)), p) y = Zj (cj.time (ej.time t), p) y
          rw [htm]
          exact (hZj_hold (cj.time (ej.time t), p) hy).symm
        · rfl
      have hZnext_maps : Maps n U Znext := by
        intro c x hx hy a
        by_cases hp : a.2 ∈ interior (KP i)
        · -- On the open neighborhood `Time × interior (KP i)`, Znext agrees with Ytilde!
          let eOpen : P → Q := fun p => if h : p ∈ KP i then ⟨p, h⟩ else ⟨a.2, interior_subset hp⟩
          have heOpen_cont : ContinuousAt eOpen a.2 := by
            have hval : (fun p : P => (eOpen p).val) =ᶠ[𝓝 a.2] id := by
              filter_upwards [isOpen_interior.mem_nhds hp] with p hp'
              simp [eOpen, interior_subset hp']
            have htend : Tendsto (fun p : P => (eOpen p).val) (𝓝 a.2) (𝓝 (eOpen a.2).val) := by
              have h0 : (eOpen a.2).val = a.2 := by simp [eOpen, interior_subset hp]
              rw [h0]
              exact tendsto_id.congr' hval.symm
            rw [ContinuousAt, nhds_induced, Filter.tendsto_comap_iff]
            exact htend
          have hYfam : Family (fun b : Time × Q => localMap (Ytilde (snext.time b.1, (ej.time b.1, b.2))) c)
              (a.1, eOpen a.2) x := by
            have h0 : eOpen a.2 = ⟨a.2, interior_subset hp⟩ := by simp [eOpen, interior_subset hp]
            rw [h0]
            exact (hYtilde_maps c x hx hy (snext.time a.1, (ej.time a.1, ⟨a.2, interior_subset hp⟩))).reparam
              ((snext.cont.comp continuous_fst).prodMk
                ((ej.cont.comp continuous_fst).prodMk continuous_snd)).continuousAt rfl
          have hreparam : Family (fun b : Time × P => localMap (Ytilde (snext.time b.1, (ej.time b.1, eOpen b.2))) c)
              a x :=
            hYfam.reparam (continuousAt_fst.prodMk (heOpen_cont.comp continuousAt_snd)) rfl
          refine family_congr_param hreparam ?_
          have hnhds : (univ : Set Time) ×ˢ interior (KP i) ∈ 𝓝 a :=
            prod_mem_nhds univ_mem (isOpen_interior.mem_nhds hp)
          filter_upwards [hnhds] with b hb
          have hbKP : b.2 ∈ KP i := interior_subset hb.2
          funext w
          simp [localMap, Znext, eOpen, hbKP]
        · -- Since tsupport (ρ i) ⊆ interior (KP i), a.2 lies in the open set (tsupport (ρ i))ᶜ where ρ i = 0!
          have hnot_tsupp : a.2 ∉ tsupport (ρ i) := fun h => hp (hKP_int i h)
          have hZj_fam : Family (fun b : Time × P => localMap (Zj (cj.time (ej.time b.1), b.2)) c) a x :=
            (hZj_maps c x hx hy (cj.time (ej.time a.1), a.2)).reparam
              ((cj.cont.comp (ej.cont.comp continuous_fst)).prodMk continuous_snd).continuousAt rfl
          refine family_congr_param hZj_fam ?_
          have hnhds : (univ : Set Time) ×ˢ (tsupport (ρ i))ᶜ ∈ 𝓝 a :=
            prod_mem_nhds univ_mem (isClosed_tsupport _ |>.isOpen_compl.mem_nhds hnot_tsupp)
          filter_upwards [hnhds] with b hb
          have hρ0 : ρ i b.2 = 0 := image_eq_zero_of_notMem_tsupport hb.2
          have heq := hZnext_eq_Zj_of_rho_zero b.1 b.2 hρ0
          exact congrArg (fun f => localMap f c) heq.symm
      refine ⟨Znext, Wnext, Dj ∪ Dnext, snext, hWnext, hKWnext, hWnextWj.trans hWjV,
        hDj.union hDnext, union_subset hDjV (hDnextWj.trans hWjV), hZnext_maps, ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        dsimp only [Znext]
        split_ifs with hp
        · exact hYtilde_sol (snext.time a.1, (ej.time a.1, ⟨a.2, hp⟩))
        · exact hZj_sol (cj.time (ej.time a.1), a.2)
      · intro p
        have hs0 : snext.time 0 = 0 := clip_time_zero' snext
        have he0 : ej.time 0 = 0 := clip_time_zero' ej
        have hc0 : cj.time 0 = 0 := clip_time_zero' cj
        dsimp only [Znext]
        split_ifs with hp
        · rw [hs0, he0, hYtilde0 (0, ⟨p, hp⟩)]
          change Zj (cj.time 0, p) = X p
          rw [hc0, hZj0 p]
        · rw [he0, hc0, hZj0 p]
      · intro a y hy
        have hyDj : y ∉ Dj := fun h => hy (Or.inl h)
        have hyDnext : y ∉ Dnext := fun h => hy (Or.inr h)
        dsimp only [Znext]
        split_ifs with hp
        · exact (hYtilde_off (snext.time a.1, (ej.time a.1, ⟨a.2, hp⟩)) hyDnext).trans
            (hZj_off (cj.time (ej.time a.1), a.2) hyDj)
        · exact hZj_off (cj.time (ej.time a.1), a.2) hyDj
      · intro a y hy
        dsimp only [Znext]
        split_ifs with hp
        · have hhold := hYtilde_hold (snext.time a.1, (ej.time a.1, ⟨a.2, hp⟩)) hy
          have htm : timeMap (rj.re (snext.time a.1, (ej.time a.1, ⟨a.2, hp⟩))) =
              mulTime (snext.time a.1) (τ (j + 1) a.2) (hτ_Icc (j + 1) a.2) := by
            apply Subtype.ext
            change min 1 ((sj.time (cj.time (ej.time a.1))).val * τ j a.2 +
              (rj.time (snext.time a.1)).val * ρ i a.2) = (snext.time a.1).val * τ (j + 1) a.2
            rw [hrj_snext a.1, ← hsnext_time a.1, ← mul_add, ← hτ_succ j hj a.2, min_eq_right]
            exact (mulTime (snext.time a.1) (τ (j + 1) a.2) (hτ_Icc (j + 1) a.2)).property.2
          change Ytilde (snext.time a.1, (ej.time a.1, ⟨a.2, hp⟩)) y =
            H (mulTime (snext.time a.1) (τ (j + 1) a.2) (hτ_Icc (j + 1) a.2), a.2) y
          rw [hhold]
          change H (timeMap (rj.re (snext.time a.1, (ej.time a.1, ⟨a.2, hp⟩))), a.2) y = _
          rw [htm]
        · have hρ0 : ρ i a.2 = 0 :=
            image_eq_zero_of_notMem_tsupport fun h => hp (interior_subset (hKP_int i h))
          have hτeq : τ (j + 1) a.2 = τ j a.2 := by rw [hτ_succ j hj a.2, hρ0, add_zero]
          have htm : mulTime (snext.time a.1) (τ (j + 1) a.2) (hτ_Icc (j + 1) a.2) =
              mulTime (sj.time (cj.time (ej.time a.1))) (τ j a.2) (hτ_Icc j a.2) :=
            Subtype.ext (by simp [mulTime, hsnext_time, hτeq])
          rw [htm]
          exact hZj_hold (cj.time (ej.time a.1), a.2) (hWnextWj hy)
      · intro p hstat t
        have hZjt : Zj (cj.time (ej.time t), p) = X p := hZj_stat p hstat (cj.time (ej.time t))
        dsimp only [Znext]
        split_ifs with hp
        · have hYeq : Ytilde (snext.time t, (ej.time t, ⟨p, hp⟩)) = Xtilde (ej.time t, ⟨p, hp⟩) := by
            apply hYtilde_stat (ej.time t, ⟨p, hp⟩)
            intro t₂ y hy
            change H (timeMap (t₂, (ej.time t, ⟨p, hp⟩)), p) y = Zj (cj.time (ej.time t), p) y
            rw [hZjt]
            exact hstat _ (hWjV hy)
          rw [hYeq]
          exact hZjt
        · exact hZjt
  -- Step 6: Extract ZN at j = N, clip for RegularInv stability, and intersect Clip fixed intervals!
  obtain ⟨ZN, WN, DN, sN, hWN, hKWN, hWNV, hDN, hDNV, hZN_maps, hZN_sol, hZN0,
    hZN_off, hZN_hold, hZN_stat⟩ := hInv N le_rfl
  obtain ⟨r, hr⟩ := clip (stableInv hXreg hZN_maps hZN0 hDN (hDNV.trans hVU) hZN_off)
  obtain ⟨ε, hε, ht⟩ := interval (r.fixed.and sN.fixed)
  refine ⟨ZN ∘ r.re, WN, DN, ε, hWN, hKWN, hWNV, hDN, hDNV, hε,
    hZN_maps.reparam r.continuous, fun a => ⟨hZN_sol _, hr a.1 a.2⟩, ?_, fun a => hZN_off _, ?_, ?_⟩
  · intro p
    rw [Function.comp_apply, r.start, hZN0]
  · intro t htle p y hy
    have hrt : r.time t = t := (ht t htle).1
    have hst : sN.time t = t := (ht t htle).2
    have hre : r.re (t, p) = (t, p) := by simp [Clip.re, hrt]
    change ZN (r.re (t, p)) y = H (t, p) y
    rw [hre]
    have hhold := hZN_hold (t, p) hy
    have hmul : mulTime (sN.time t) (τ N p) (hτ_Icc N p) = t :=
      Subtype.ext (by simp [mulTime, hst, hτ_N p])
    rwa [hmul] at hhold
  · exact fun p hstat t => hZN_stat p hstat (r.time t)

/-- Fixed-metric `LiftsInv` as an immediate specialization of `liftsInvParam`. -/
theorem liftsInv [T2Space M] [SecondCountableTopology M]
    {η : Sig q} (S : MachineSig (n := n) η k) : LiftsInv (M := M) S := by
  intro P _ _ _ U V K hU hV hK hKV hVU g X H hX hH hHsol hH0
  obtain ⟨Y, W, D, ε, hW, hKW, hWV, hD, hDV, hε, hYm, hYs, rest⟩ :=
    liftsInvParam S U V K hU hV hK hKV hVU (fun _ => g) X H
      hX.1 (fun p => (hX.2 p).1) (fun p => (hX.2 p).2) hH hHsol hH0
  exact ⟨Y, W, D, ε, hW, hKW, hWV, hD, hDV, hε, ⟨hYm, hYs⟩, rest⟩

end ParametricMicroflexibility

/-! ### 5. Main Objective 3A Theorem (`DiffInvariantRegularLocus`) -/

theorem diff_invariant_regular_locus : DiffInvariantRegularLocus := by
  intro n qp qm hn hq
  obtain ⟨b, _, A, hA, hcov⟩ := Plan.uniform hn hq
  let η := stdSig qp qm
  have hη : IsUnitSig η := stdSig_isUnit qp qm
  let S := fromPlanSig η hη hA
  refine ⟨Expr.budget A b, S, (omegaInvLoc_isOpen_and_contains S).1,
    (omegaInvLoc_isOpen_and_contains S).2, ?_⟩
  intro M _ _ _ _ _ _
  obtain ⟨C⟩ := Cover.exists_cover n M
  have hU : GoodSet n (C.admissible b (Expr.budget A b)) := C.goodSet hn hq hcov hA
  exact ⟨classInv_goodSet hη hA hU, classInv_diffeomorph_invariant S, liftsInv S⟩

end Gromov.EqualMetrics
end
