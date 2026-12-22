module

public import MassGap.ContinuumTarget.Labels
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology Metric
open scoped ContDiff Manifold RealInnerProductSpace
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumTarget.Assembly

theorem su2_nonabelian : ∃ v w : Vec 3, su2.bracket v w ≠ 0 := by
  refine ⟨eVec 0, eVec 1, fun h => ?_⟩
  have h2 := congrFun h 2
  simp [su2, su2Bracket, eVec] at h2

private lemma su2_bracket_e0 (v : Vec 3) :
    su2.bracket (eVec 0) v = fun i => if i = 1 then -v 2 else if i = 2 then v 1 else 0 := by
  funext i; fin_cases i <;> simp [su2, su2Bracket, eVec]

private lemma su2_bracket_e1 (v : Vec 3) :
    su2.bracket (eVec 1) v = fun i => if i = 0 then v 2 else if i = 2 then -v 0 else 0 := by
  funext i; fin_cases i <;> simp [su2, su2Bracket, eVec]

private lemma su2_bracket_e2 (v : Vec 3) :
    su2.bracket (eVec 2) v = fun i => if i = 0 then -v 1 else if i = 1 then v 0 else 0 := by
  funext i; fin_cases i <;> simp [su2, su2Bracket, eVec]

theorem su2_simple : ∀ I : Submodule ℝ (Vec 3),
    (∀ v w, w ∈ I → su2.bracket v w ∈ I) → I = ⊥ ∨ I = ⊤ := by
  intro I hI
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ v ∈ I, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨hall v, fun hv => hv ▸ I.zero_mem⟩
    obtain ⟨v, hvI, hv0⟩ := hex
    have htop_of_all : eVec 0 ∈ I → eVec 1 ∈ I → eVec 2 ∈ I → I = ⊤ := by
      intro h0 h1 h2
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hx : x = x 0 • eVec 0 + x 1 • eVec 1 + x 2 • eVec 2 := by
        funext i; fin_cases i <;> simp [eVec]
      rw [hx]
      exact I.add_mem (I.add_mem (I.smul_mem _ h0) (I.smul_mem _ h1)) (I.smul_mem _ h2)
    have htop_of_e0 : eVec 0 ∈ I → I = ⊤ := by
      intro h0
      have h1 : eVec 1 ∈ I := by
        have h := hI (eVec 2) (eVec 0) h0
        have heq : su2.bracket (eVec 2) (eVec 0) = eVec 1 := by
          funext i; fin_cases i <;> simp [su2, su2Bracket, eVec]
        rwa [heq] at h
      have h2 : eVec 2 ∈ I := by
        have h := hI (eVec 0) (eVec 1) h1
        have heq : su2.bracket (eVec 0) (eVec 1) = eVec 2 := by
          funext i; fin_cases i <;> simp [su2, su2Bracket, eVec]
        rwa [heq] at h
      exact htop_of_all h0 h1 h2
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv0; funext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
    rcases hv_ne with h0 | h1 | h2
    · have hproj : v 0 • eVec 0 ∈ I := by
        have hstep := I.add_mem hvI (hI (eVec 0) _ (hI (eVec 0) v hvI))
        have heq : v + su2.bracket (eVec 0) (su2.bracket (eVec 0) v) = v 0 • eVec 0 := by
          rw [su2_bracket_e0, su2_bracket_e0]
          funext i; fin_cases i <;> simp [eVec]
        rwa [heq] at hstep
      have he0 : eVec 0 ∈ I := by
        have h := I.smul_mem (v 0)⁻¹ hproj
        rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at h
      exact htop_of_e0 he0
    · have hproj : v 1 • eVec 1 ∈ I := by
        have hstep := I.add_mem hvI (hI (eVec 1) _ (hI (eVec 1) v hvI))
        have heq : v + su2.bracket (eVec 1) (su2.bracket (eVec 1) v) = v 1 • eVec 1 := by
          rw [su2_bracket_e1, su2_bracket_e1]
          funext i; fin_cases i <;> simp [eVec]
        rwa [heq] at hstep
      have he1 : eVec 1 ∈ I := by
        have h := I.smul_mem (v 1)⁻¹ hproj
        rwa [smul_smul, inv_mul_cancel₀ h1, one_smul] at h
      have he0 : eVec 0 ∈ I := by
        have h := hI (eVec 2) (eVec 1) he1
        have heq : su2.bracket (eVec 2) (eVec 1) = -(eVec 0) := by
          funext i; fin_cases i <;> simp [su2, su2Bracket, eVec]
        rw [heq] at h
        simpa using I.neg_mem h
      exact htop_of_e0 he0
    · have hproj : v 2 • eVec 2 ∈ I := by
        have hstep := I.add_mem hvI (hI (eVec 2) _ (hI (eVec 2) v hvI))
        have heq : v + su2.bracket (eVec 2) (su2.bracket (eVec 2) v) = v 2 • eVec 2 := by
          rw [su2_bracket_e2, su2_bracket_e2]
          funext i; fin_cases i <;> simp [eVec]
        rwa [heq] at hstep
      have he2 : eVec 2 ∈ I := by
        have h := I.smul_mem (v 2)⁻¹ hproj
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h
      have he0 : eVec 0 ∈ I := by
        have h := hI (eVec 1) (eVec 2) he2
        have heq : su2.bracket (eVec 1) (eVec 2) = eVec 0 := by
          funext i; fin_cases i <;> simp [su2, su2Bracket, eVec]
        rwa [heq] at h
      exact htop_of_e0 he0

abbrev Q4 := Quaternion ℝ
abbrev S3Q := Metric.sphere (0 : Q4) 1

lemma finrank_quaternion_eq : Module.finrank ℝ Q4 = 3 + 1 := by
  rw [Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

instance finrank_quaternion_fact : Fact (Module.finrank ℝ Q4 = 3 + 1) :=
  ⟨finrank_quaternion_eq⟩

@[ext]
structure SU2Q where
  val : S3Q

lemma q_mul_star_eq_one {q : Q4} (hq : ‖q‖ = 1) : q * star q = 1 := by
  have hnsq : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  simpa [hnsq] using Quaternion.self_mul_star q

lemma q_star_mul_eq_one {q : Q4} (hq : ‖q‖ = 1) : star q * q = 1 := by
  have hnsq : Quaternion.normSq (star q) = 1 := by
    rw [Quaternion.normSq_star, Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  simpa [hnsq, star_star] using Quaternion.self_mul_star (star q)

lemma q_inv_eq_star {q : Q4} (hq : ‖q‖ = 1) : q⁻¹ = star q := by
  have hne : q ≠ 0 := by intro h0; rw [h0, norm_zero] at hq; norm_num at hq
  exact mul_left_cancel₀ hne ((mul_inv_cancel₀ hne).trans (q_mul_star_eq_one hq).symm)

instance : Group SU2Q where
  one := ⟨⟨1, by simp⟩⟩
  mul a b := ⟨⟨a.val.1 * b.val.1, by
    rw [mem_sphere_zero_iff_norm, norm_mul,
      mem_sphere_zero_iff_norm.mp a.val.2, mem_sphere_zero_iff_norm.mp b.val.2, mul_one]⟩⟩
  inv a := ⟨⟨star a.val.1, by
    rw [mem_sphere_zero_iff_norm, Quaternion.norm_star, mem_sphere_zero_iff_norm.mp a.val.2]⟩⟩
  mul_assoc a b c := by apply SU2Q.ext; apply Subtype.ext; exact mul_assoc _ _ _
  one_mul a := by apply SU2Q.ext; apply Subtype.ext; exact one_mul _
  mul_one a := by apply SU2Q.ext; apply Subtype.ext; exact mul_one _
  inv_mul_cancel a := by
    apply SU2Q.ext; apply Subtype.ext
    exact q_star_mul_eq_one (mem_sphere_zero_iff_norm.mp a.val.2)

lemma su2Q_val_one : ((1 : SU2Q).val : Q4) = 1 := rfl
lemma su2Q_val_mul (a b : SU2Q) : ((a * b).val : Q4) = (a.val : Q4) * (b.val : Q4) := rfl
lemma su2Q_val_inv (a : SU2Q) : ((a⁻¹).val : Q4) = star (a.val : Q4) := rfl
lemma su2Q_val_inv' (a : SU2Q) : ((a⁻¹).val : Q4) = (a.val : Q4)⁻¹ :=
  (q_inv_eq_star (mem_sphere_zero_iff_norm.mp a.val.2)).symm

instance : TopologicalSpace SU2Q :=
  TopologicalSpace.induced SU2Q.val inferInstance

def su2QHomeo : SU2Q ≃ₜ S3Q where
  toFun := SU2Q.val
  invFun := SU2Q.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space SU2Q :=
  ⟨fun x y hxy => by
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (su2QHomeo.injective.ne hxy)
    exact ⟨su2QHomeo ⁻¹' u, su2QHomeo ⁻¹' v, hu.preimage su2QHomeo.continuous,
      hv.preimage su2QHomeo.continuous, hxu, hyv, huv.preimage _⟩⟩

instance : CompactSpace SU2Q := by
  have : CompactSpace S3Q := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Q4) 1)
  exact su2QHomeo.symm.compactSpace

instance : ConnectedSpace SU2Q := by
  have hrank : 1 < Module.rank ℝ Q4 := by
    have hfin : Module.rank ℝ Q4 = (Module.finrank ℝ Q4 : Cardinal) :=
      (Module.finrank_eq_rank ℝ Q4).symm
    rw [hfin, finrank_quaternion_eq]
    norm_cast
  have hconn : IsConnected (Set.univ : Set S3Q) := by
    have : ConnectedSpace S3Q :=
      isConnected_iff_connectedSpace.mp (isConnected_sphere hrank (0 : Q4) zero_le_one)
    exact isConnected_univ
  rw [connectedSpace_iff_univ]
  simpa [Set.image_univ, Set.range_eq_univ.mpr su2QHomeo.symm.surjective] using
    hconn.image su2QHomeo.symm su2QHomeo.symm.continuous.continuousOn

def eucl3Equiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Vec 3 :=
  EuclideanSpace.equiv (Fin 3) ℝ

def transportChart (φ : OpenPartialHomeomorph S3Q (EuclideanSpace ℝ (Fin 3))) :
    OpenPartialHomeomorph SU2Q (Vec 3) :=
  su2QHomeo.toOpenPartialHomeomorph ≫ₕ φ ≫ₕ eucl3Equiv.toHomeomorph.toOpenPartialHomeomorph

instance : ChartedSpace (Vec 3) SU2Q where
  atlas := transportChart '' atlas (EuclideanSpace ℝ (Fin 3)) S3Q
  chartAt x := transportChart (chartAt (EuclideanSpace ℝ (Fin 3)) x.val)
  mem_chart_source x := by
    simp [transportChart, su2QHomeo, eucl3Equiv, mem_chart_source]
  chart_mem_atlas x := ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x.val, chart_mem_atlas _ _, rfl⟩

lemma su2Q_chartAt (x : SU2Q) :
    chartAt (Vec 3) x = transportChart (chartAt (EuclideanSpace ℝ (Fin 3)) x.val) := rfl

lemma isManifold_S3Q : IsManifold (𝓡 3) ∞ S3Q :=
  (EuclideanSpace.instIsManifoldSphere (E := Q4)).of_le (by simp)

lemma contDiffOn_transport_trans {φ₁ φ₂ : OpenPartialHomeomorph S3Q (EuclideanSpace ℝ (Fin 3))}
    (hφ₁ : φ₁ ∈ atlas (EuclideanSpace ℝ (Fin 3)) S3Q)
    (hφ₂ : φ₂ ∈ atlas (EuclideanSpace ℝ (Fin 3)) S3Q) :
    ContDiffOn ℝ ∞ ((transportChart φ₁).symm ≫ₕ transportChart φ₂)
      ((transportChart φ₁).symm ≫ₕ transportChart φ₂).source := by
  have := isManifold_S3Q
  have hmem : ContDiffOn ℝ ∞ (φ₁.symm ≫ₕ φ₂) (φ₁.symm ≫ₕ φ₂).source := by
    simpa [contDiffPregroupoid] using (IsManifold.compatible_of_mem_maximalAtlas (I := 𝓡 3) (n := ∞)
      (IsManifold.subset_maximalAtlas hφ₁) (IsManifold.subset_maximalAtlas hφ₂)).1
  have hfun : ∀ v, ((transportChart φ₁).symm ≫ₕ transportChart φ₂) v =
      eucl3Equiv ((φ₁.symm ≫ₕ φ₂) (eucl3Equiv.symm v)) := fun _ => rfl
  have hsrc : ((transportChart φ₁).symm ≫ₕ transportChart φ₂).source ⊆
      eucl3Equiv.symm ⁻¹' (φ₁.symm ≫ₕ φ₂).source := by
    intro v hv
    rcases hv with ⟨hv1, hv2⟩
    refine ⟨?_, ?_⟩
    · simpa [transportChart, su2QHomeo] using hv1
    · simpa [transportChart, su2QHomeo] using hv2
  have hcomp : ContDiffOn ℝ ∞ (fun v : Vec 3 => eucl3Equiv ((φ₁.symm ≫ₕ φ₂) (eucl3Equiv.symm v)))
      (eucl3Equiv.symm ⁻¹' (φ₁.symm ≫ₕ φ₂).source) :=
    eucl3Equiv.contDiff.comp_contDiffOn (hmem.comp eucl3Equiv.symm.contDiff.contDiffOn
      (Set.mapsTo_preimage _ _))
  exact (hcomp.mono hsrc).congr fun v _ => hfun v

instance : IsManifold 𝓘(ℝ, Vec 3) ∞ SU2Q where
  compatible {e₁ e₂} he₁ he₂ := by
    rcases he₁ with ⟨φ₁, hφ₁, rfl⟩
    rcases he₂ with ⟨φ₂, hφ₂, rfl⟩
    constructor
    · simpa [contDiffPregroupoid] using contDiffOn_transport_trans hφ₁ hφ₂
    · simpa [contDiffPregroupoid] using contDiffOn_transport_trans hφ₂ hφ₁

lemma contMDiff_su2Q_val : ContMDiff 𝓘(ℝ, Vec 3) (𝓡 3) ∞ SU2Q.val := by
  have := isManifold_S3Q
  rw [contMDiff_iff]
  refine ⟨su2QHomeo.continuous, fun x y => ?_⟩
  have hmem : ContDiffOn ℝ ∞
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x.val).symm ≫ₕ chartAt (EuclideanSpace ℝ (Fin 3)) y)
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x.val).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin 3)) y).source := by
    simpa [contDiffPregroupoid] using (IsManifold.compatible_of_mem_maximalAtlas (I := 𝓡 3) (n := ∞)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x.val))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) y))).1
  have hsrc : (extChartAt 𝓘(ℝ, Vec 3) x).target ∩
      (extChartAt 𝓘(ℝ, Vec 3) x).symm ⁻¹' (SU2Q.val ⁻¹' (extChartAt (𝓡 3) y).source) ⊆
      eucl3Equiv.symm ⁻¹' ((chartAt (EuclideanSpace ℝ (Fin 3)) x.val).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin 3)) y).source := by
    intro v hv
    refine ⟨?_, ?_⟩
    · simpa [extChartAt, su2Q_chartAt, transportChart, su2QHomeo] using hv.1
    · simpa [extChartAt, su2Q_chartAt, transportChart, su2QHomeo] using hv.2
  have hcomp : ContDiffOn ℝ ∞
      (fun v : Vec 3 => ((chartAt (EuclideanSpace ℝ (Fin 3)) x.val).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin 3)) y) (eucl3Equiv.symm v))
      (eucl3Equiv.symm ⁻¹' ((chartAt (EuclideanSpace ℝ (Fin 3)) x.val).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin 3)) y).source) :=
    hmem.comp eucl3Equiv.symm.contDiff.contDiffOn (Set.mapsTo_preimage _ _)
  exact (hcomp.mono hsrc).congr fun v _ => rfl

lemma contMDiff_su2Q_mk : ContMDiff (𝓡 3) 𝓘(ℝ, Vec 3) ∞ SU2Q.mk := by
  have := isManifold_S3Q
  rw [contMDiff_iff]
  refine ⟨su2QHomeo.symm.continuous, fun x y => ?_⟩
  have hmem : ContDiffOn ℝ ∞
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm ≫ₕ chartAt (EuclideanSpace ℝ (Fin 3)) y.val)
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin 3)) y.val).source := by
    simpa [contDiffPregroupoid] using (IsManifold.compatible_of_mem_maximalAtlas (I := 𝓡 3) (n := ∞)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) y.val))).1
  have hsrc : (extChartAt (𝓡 3) x).target ∩
      (extChartAt (𝓡 3) x).symm ⁻¹' (SU2Q.mk ⁻¹' (extChartAt 𝓘(ℝ, Vec 3) y).source) ⊆
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin 3)) y.val).source := by
    intro v hv
    refine ⟨?_, ?_⟩
    · simpa [extChartAt, su2Q_chartAt, transportChart, su2QHomeo] using hv.1
    · simpa [extChartAt, su2Q_chartAt, transportChart, su2QHomeo] using hv.2
  have hcomp : ContDiffOn ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin 3) =>
        eucl3Equiv (((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm ≫ₕ
          chartAt (EuclideanSpace ℝ (Fin 3)) y.val) v))
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin 3)) y.val).source :=
    eucl3Equiv.contDiff.comp_contDiffOn hmem
  exact (hcomp.mono hsrc).congr fun v _ => rfl

def qConjCLM : Q4 →L[ℝ] Q4 :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r q => by simp }

instance : LieGroup 𝓘(ℝ, Vec 3) ∞ SU2Q where
  contMDiff_mul := by
    have := isManifold_S3Q
    have hmul_Q4 : ContMDiff (𝓘(ℝ, Q4).prod 𝓘(ℝ, Q4)) 𝓘(ℝ, Q4) ∞
        (fun p : Q4 × Q4 => p.1 * p.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
    have hcoe : ContMDiff (𝓡 3) 𝓘(ℝ, Q4) ∞ ((↑) : S3Q → Q4) := contMDiff_coe_sphere
    have hprod : ContMDiff (𝓘(ℝ, Vec 3).prod 𝓘(ℝ, Vec 3)) (𝓘(ℝ, Q4).prod 𝓘(ℝ, Q4)) ∞
        (Prod.map (fun a : SU2Q => (a.val : Q4)) (fun a : SU2Q => (a.val : Q4))) :=
      (hcoe.comp contMDiff_su2Q_val).prodMap (hcoe.comp contMDiff_su2Q_val)
    have hS3 : ContMDiff (𝓘(ℝ, Vec 3).prod 𝓘(ℝ, Vec 3)) (𝓡 3) ∞
        (fun p : SU2Q × SU2Q => (p.1 * p.2).val) :=
      ContMDiff.codRestrict_sphere (hmul_Q4.comp hprod) _
    exact contMDiff_su2Q_mk.comp hS3
  contMDiff_inv := by
    have := isManifold_S3Q
    have hcoe : ContMDiff (𝓡 3) 𝓘(ℝ, Q4) ∞ ((↑) : S3Q → Q4) := contMDiff_coe_sphere
    have hstar : ContMDiff 𝓘(ℝ, Vec 3) 𝓘(ℝ, Q4) ∞ (fun a : SU2Q => star (a.val : Q4)) :=
      qConjCLM.contDiff.contMDiff.comp (hcoe.comp contMDiff_su2Q_val)
    have hS3 : ContMDiff 𝓘(ℝ, Vec 3) (𝓡 3) ∞ (fun a : SU2Q => (a⁻¹).val) :=
      ContMDiff.codRestrict_sphere hstar _
    exact contMDiff_su2Q_mk.comp hS3

def su2Embed : Vec 3 →L[ℝ] Q4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨0, v 0 / 2, v 1 / 2, v 2 / 2⟩
      map_add' := fun u v => by ext <;> simp <;> ring
      map_smul' := fun r v => by ext <;> simp <;> ring }

def su2Proj : Q4 →L[ℝ] Vec 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ![2 * q.imI, 2 * q.imJ, 2 * q.imK]
      map_add' := fun p q => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r q => by funext i; fin_cases i <;> simp <;> ring }

lemma su2Proj_embed (v : Vec 3) : su2Proj (su2Embed v) = v := by
  funext i; fin_cases i <;> simp [su2Proj, su2Embed] <;> ring

lemma su2Embed_proj {q : Q4} (hq : q.re = 0) : su2Embed (su2Proj q) = q := by
  ext <;> simp [su2Embed, su2Proj, hq]

lemma su2Embed_star (v : Vec 3) : star (su2Embed v) = -su2Embed v := by
  ext <;> simp [su2Embed]

lemma su2Embed_bracket (u v : Vec 3) :
    su2Embed u * su2Embed v - su2Embed v * su2Embed u = su2Embed (su2.bracket u v) := by
  ext <;> simp [su2Embed, su2, su2Bracket] <;> ring

lemma su2Embed_inner (u v : Vec 3) :
    ⟪su2Embed u, su2Embed v⟫ = (1 / 4 : ℝ) * euclInner u v := by
  rw [Quaternion.inner_def]
  simp [su2Embed, euclInner, Fin.sum_univ_three]
  ring

lemma q_mul_re_comm (p q : Q4) : (p * q).re = (q * p).re := by
  simp; ring

local instance : NormedAlgebra ℚ Q4 where
  norm_smul_le r q := by
    rw [← Rat.cast_smul_eq_qsmul ℝ r q, norm_smul, Rat.norm_cast_real]

lemma norm_exp_su2Embed (v : Vec 3) : ‖NormedSpace.exp (su2Embed v)‖ = 1 := by
  have hskew : su2Embed v ∈ skewAdjoint Q4 := by
    rw [skewAdjoint.mem_iff]
    exact su2Embed_star v
  have hunit := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew
  have hmul : NormedSpace.exp (su2Embed v) * star (NormedSpace.exp (su2Embed v)) = 1 :=
    (Unitary.mem_iff.mp hunit).2
  have hnsq : Quaternion.normSq (NormedSpace.exp (su2Embed v)) = 1 := by
    rw [Quaternion.normSq_def]
    exact congrArg QuaternionAlgebra.re hmul
  rw [Quaternion.normSq_eq_norm_mul_self] at hnsq
  nlinarith [norm_nonneg (NormedSpace.exp (su2Embed v))]

def su2Exp (v : Vec 3) : SU2Q :=
  ⟨⟨NormedSpace.exp (su2Embed v), mem_sphere_zero_iff_norm.mpr (norm_exp_su2Embed v)⟩⟩

lemma su2Exp_val (v : Vec 3) : ((su2Exp v).val : Q4) = NormedSpace.exp (su2Embed v) := rfl

lemma contDiff_exp_Q4 : ContDiff ℝ ∞ (NormedSpace.exp : Q4 → Q4) :=
  contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic x).contDiffAt

lemma hasFDerivAt_exp_Q4_zero :
    HasFDerivAt (NormedSpace.exp : Q4 → Q4) (ContinuousLinearMap.id ℝ Q4) 0 := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := Q4)).hasFDerivAt
  have heq : continuousMultilinearCurryFin1 ℝ Q4 Q4 (NormedSpace.expSeries ℝ Q4 1) =
      ContinuousLinearMap.id ℝ Q4 := by
    apply ContinuousLinearMap.ext
    intro q
    change NormedSpace.expSeries ℝ Q4 1 ![q] = q
    have hvec : (![q] : Fin 1 → Q4) = fun _ => q := by funext i; fin_cases i; rfl
    rw [hvec, NormedSpace.expSeries_apply_eq]
    simp
  rwa [heq] at h

lemma su2Exp_smooth : ContMDiff 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) ∞ su2Exp := by
  have := isManifold_S3Q
  have hQ4 : ContMDiff 𝓘(ℝ, Vec 3) 𝓘(ℝ, Q4) ∞ (fun v : Vec 3 => NormedSpace.exp (su2Embed v)) :=
    (contDiff_exp_Q4.comp su2Embed.contDiff).contMDiff
  have hS3 : ContMDiff 𝓘(ℝ, Vec 3) (𝓡 3) ∞ (fun v : Vec 3 => (su2Exp v).val) :=
    ContMDiff.codRestrict_sphere hQ4 _
  exact contMDiff_su2Q_mk.comp hS3

lemma su2Exp_regular :
    Function.Bijective (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) su2Exp 0) := by
  have := isManifold_S3Q
  let coeQ : SU2Q → Q4 := fun a => (a.val : Q4)
  have hcoe : ContMDiff 𝓘(ℝ, Vec 3) 𝓘(ℝ, Q4) ∞ coeQ :=
    (contMDiff_coe_sphere (m := ∞) (n := 3) (E := Q4)).comp contMDiff_su2Q_val
  have hcomp : mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Q4) (coeQ ∘ su2Exp) 0 =
      (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Q4) coeQ (su2Exp 0)).comp
        (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) su2Exp 0) :=
    mfderiv_comp 0 ((hcoe (su2Exp 0)).mdifferentiableAt (by simp))
      ((su2Exp_smooth 0).mdifferentiableAt (by simp))
  have hfderiv : mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Q4) (coeQ ∘ su2Exp) 0 = su2Embed := by
    rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt (coeQ ∘ su2Exp) su2Embed 0 := by
      have h0 : su2Embed 0 = 0 := map_zero su2Embed
      have hc := (h0.symm ▸ hasFDerivAt_exp_Q4_zero).comp (0 : Vec 3) su2Embed.hasFDerivAt
      simpa [Function.comp_def, coeQ, su2Exp] using hc
    exact hd.fderiv
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) su2Exp 0) := by
    intro u v huv
    have h1 : mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Q4) (coeQ ∘ su2Exp) 0 u =
        mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Q4) (coeQ ∘ su2Exp) 0 v := by
      rw [hcomp]
      exact congrArg (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Q4) coeQ (su2Exp 0)) huv
    rw [hfderiv] at h1
    have h2 : su2Proj (su2Embed u) = su2Proj (su2Embed v) := congrArg su2Proj h1
    exact (su2Proj_embed u).symm.trans (h2.trans (su2Proj_embed v))
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) su2Exp 0) :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨hinj, hsurj⟩

lemma conj_pure_re (a : SU2Q) (v : Vec 3) :
    ((a.val : Q4) * su2Embed v * ((a⁻¹).val : Q4)).re = 0 := by
  rw [q_mul_re_comm, ← mul_assoc, su2Q_val_inv,
    q_star_mul_eq_one (mem_sphere_zero_iff_norm.mp a.val.2), one_mul]
  rfl

def su2Ad (a : SU2Q) : Vec 3 ≃ₗ[ℝ] Vec 3 where
  toFun v := su2Proj ((a.val : Q4) * su2Embed v * ((a⁻¹).val : Q4))
  invFun v := su2Proj (((a⁻¹).val : Q4) * su2Embed v * (a.val : Q4))
  map_add' u v := by simp [mul_add, add_mul]
  map_smul' r v := by simp
  left_inv v := by
    dsimp only
    rw [su2Embed_proj (conj_pure_re a v)]
    have hl : ((a⁻¹).val : Q4) * (a.val : Q4) = 1 :=
      q_star_mul_eq_one (mem_sphere_zero_iff_norm.mp a.val.2)
    have hcalc : ((a⁻¹).val : Q4) * ((a.val : Q4) * su2Embed v * ((a⁻¹).val : Q4)) * (a.val : Q4) =
        su2Embed v := by
      calc
        ((a⁻¹).val : Q4) * ((a.val : Q4) * su2Embed v * ((a⁻¹).val : Q4)) * (a.val : Q4)
            = (((a⁻¹).val : Q4) * (a.val : Q4)) * su2Embed v *
                (((a⁻¹).val : Q4) * (a.val : Q4)) := by simp [mul_assoc]
        _ = su2Embed v := by rw [hl, one_mul, mul_one]
    rw [hcalc, su2Proj_embed]
  right_inv v := by
    dsimp only
    have hre : (((a⁻¹).val : Q4) * su2Embed v * (a.val : Q4)).re = 0 := by
      have h := conj_pure_re a⁻¹ v
      simpa using h
    rw [su2Embed_proj hre]
    have hr : (a.val : Q4) * ((a⁻¹).val : Q4) = 1 :=
      q_mul_star_eq_one (mem_sphere_zero_iff_norm.mp a.val.2)
    have hcalc : (a.val : Q4) * (((a⁻¹).val : Q4) * su2Embed v * (a.val : Q4)) * ((a⁻¹).val : Q4) =
        su2Embed v := by
      calc
        (a.val : Q4) * (((a⁻¹).val : Q4) * su2Embed v * (a.val : Q4)) * ((a⁻¹).val : Q4)
            = ((a.val : Q4) * ((a⁻¹).val : Q4)) * su2Embed v *
                ((a.val : Q4) * ((a⁻¹).val : Q4)) := by simp [mul_assoc]
        _ = su2Embed v := by rw [hr, one_mul, mul_one]
    rw [hcalc, su2Proj_embed]

lemma su2Embed_ad (a : SU2Q) (v : Vec 3) :
    su2Embed (su2Ad a v) = (a.val : Q4) * su2Embed v * ((a⁻¹).val : Q4) :=
  su2Embed_proj (conj_pure_re a v)

def su2Gauge : ContinuumTarget.Gauge where
  d := 3
  alg := su2
  nonabelian := su2_nonabelian
  simple := su2_simple
  ca := 2
  positive := by norm_num
  casimir := YMMassGap.su2_hasAdjointCasimir
  G := SU2Q
  Exp := su2Exp
  smooth := su2Exp_smooth
  regular := su2Exp_regular
  at_zero := by
    apply SU2Q.ext; apply Subtype.ext
    change NormedSpace.exp (su2Embed 0) = 1
    rw [map_zero, NormedSpace.exp_zero]
  flow := fun v s t => by
    apply SU2Q.ext; apply Subtype.ext
    change NormedSpace.exp (su2Embed ((s + t) • v)) =
      NormedSpace.exp (su2Embed (s • v)) * NormedSpace.exp (su2Embed (t • v))
    rw [add_smul, map_add, map_smul, map_smul]
    exact NormedSpace.exp_add_of_commute ((Commute.refl (su2Embed v)).smul_left s |>.smul_right t)
  Ad := su2Ad
  action := fun a b v => by
    apply (show Function.Injective su2Embed from fun x y h => by
      simpa [su2Proj_embed] using congrArg su2Proj h)
    rw [su2Embed_ad, su2Embed_ad, su2Embed_ad, su2Q_val_mul, mul_inv_rev, su2Q_val_mul]
    simp [mul_assoc]
  conjugation := fun a v => by
    apply SU2Q.ext; apply Subtype.ext
    change NormedSpace.exp (su2Embed (su2Ad a v)) =
      (a.val : Q4) * NormedSpace.exp (su2Embed v) * ((a⁻¹).val : Q4)
    rw [su2Embed_ad]
    have ha_ne : (a.val : Q4) ≠ 0 := by
      intro h0
      have h1 := mem_sphere_zero_iff_norm.mp a.val.2
      rw [h0, norm_zero] at h1; norm_num at h1
    let u : Q4ˣ := Units.mk0 (a.val : Q4) ha_ne
    have hu_inv : (↑u⁻¹ : Q4) = ((a⁻¹).val : Q4) := by
      change (a.val : Q4)⁻¹ = ((a⁻¹).val : Q4)
      exact (su2Q_val_inv' a).symm
    rw [← hu_inv]
    exact NormedSpace.exp_units_conj u (su2Embed v)
  metric := fun a v w => by
    have h1 := su2Embed_inner (su2Ad a v) (su2Ad a w)
    have h2 := su2Embed_inner v w
    have hq : ⟪su2Embed (su2Ad a v), su2Embed (su2Ad a w)⟫ = ⟪su2Embed v, su2Embed w⟫ := by
      rw [su2Embed_ad, su2Embed_ad, Quaternion.inner_def, Quaternion.inner_def]
      simp only [star_mul, su2Q_val_inv, star_star]
      have ha_l : star (a.val : Q4) * (a.val : Q4) = 1 :=
        q_star_mul_eq_one (mem_sphere_zero_iff_norm.mp a.val.2)
      have hcalc : (a.val : Q4) * su2Embed v * star (a.val : Q4) *
          ((a.val : Q4) * (star (su2Embed w) * star (a.val : Q4))) =
          (a.val : Q4) * (su2Embed v * star (su2Embed w)) * star (a.val : Q4) := by
        calc
          (a.val : Q4) * su2Embed v * star (a.val : Q4) *
              ((a.val : Q4) * (star (su2Embed w) * star (a.val : Q4)))
              = (a.val : Q4) * su2Embed v * (star (a.val : Q4) * (a.val : Q4)) *
                  star (su2Embed w) * star (a.val : Q4) := by simp [mul_assoc]
          _ = (a.val : Q4) * (su2Embed v * star (su2Embed w)) * star (a.val : Q4) := by
                rw [ha_l, mul_one]; simp [mul_assoc]
      rw [hcalc, q_mul_re_comm, ← mul_assoc, ha_l, one_mul]
    linarith
  tangent := fun v w => by
    have hexp_pos : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • su2Embed v)) (su2Embed v) 0 := by
      have h0 : (0 : ℝ) • su2Embed v = 0 := zero_smul ℝ _
      have hd := (h0.symm ▸ hasFDerivAt_exp_Q4_zero).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).smul_const (su2Embed v))
      simpa [Function.comp_def] using hd
    have hexp_neg : HasDerivAt (fun t : ℝ => NormedSpace.exp (-(t • su2Embed v))) (-su2Embed v) 0 := by
      have h0 : -((0 : ℝ) • su2Embed v) = 0 := by simp
      have hd := (h0.symm ▸ hasFDerivAt_exp_Q4_zero).comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const (su2Embed v)).neg)
      simpa [Function.comp_def] using hd
    have hmul : HasDerivAt
        (fun t : ℝ => NormedSpace.exp (t • su2Embed v) * su2Embed w *
          NormedSpace.exp (-(t • su2Embed v)))
        (su2Embed v * su2Embed w - su2Embed w * su2Embed v) 0 := by
      have h1 := hexp_pos.mul_const (su2Embed w)
      have h2 := h1.mul hexp_neg
      have hsum : su2Embed v * su2Embed w * NormedSpace.exp (-((0 : ℝ) • su2Embed v)) +
          NormedSpace.exp ((0 : ℝ) • su2Embed v) * su2Embed w * -su2Embed v =
          su2Embed v * su2Embed w - su2Embed w * su2Embed v := by
        simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, mul_neg]
        rw [sub_eq_add_neg]
      rwa [hsum] at h2
    have hproj := su2Proj.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hmul
    have hfun : (fun t : ℝ => su2Ad (su2Exp (t • v)) w) =
        fun t : ℝ => su2Proj (NormedSpace.exp (t • su2Embed v) * su2Embed w *
          NormedSpace.exp (-(t • su2Embed v))) := by
      funext t
      change su2Proj (((su2Exp (t • v)).val : Q4) * su2Embed w * (((su2Exp (t • v))⁻¹).val : Q4)) = _
      rw [su2Q_val_inv', su2Exp_val, map_smul, ← NormedSpace.exp_neg]
    have hderiv : su2Proj (su2Embed v * su2Embed w - su2Embed w * su2Embed v) = su2.bracket v w := by
      rw [su2Embed_bracket, su2Proj_embed]
    rw [hfun]
    simpa [hderiv, Function.comp_def] using hproj

theorem nonempty_gauge : Nonempty ContinuumTarget.Gauge := ⟨su2Gauge⟩

theorem su3_nonabelian : ∃ v w : Vec 8, YMMassGap.su3.bracket v w ≠ 0 := by
  refine ⟨eVec 0, eVec 1, fun h => ?_⟩
  have h2 := congrFun h 2
  simp [YMMassGap.su3, YMMassGap.su3Bracket, YMMassGap.su3F, YMMassGap.su3CoeffInt,
    YMMassGap.su3TripleCoeff, YMMassGap.evalZ3Half, eVec, Fin.sum_univ_eight] at h2

private lemma su3_bracket_eVec (a b : Fin 8) :
    YMMassGap.su3.bracket (eVec a) (eVec b) = fun c => YMMassGap.su3F a b c := by
  funext c
  simp only [YMMassGap.su3, YMMassGap.su3Bracket]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp [eVec]
    · intro j _ hj; simp [eVec, hj]
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [eVec, hi]

private lemma su3_bracket_left_eVec (a : Fin 8) (v : Vec 8) :
    YMMassGap.su3.bracket (eVec a) v = fun c => ∑ b : Fin 8, YMMassGap.su3F a b c * v b := by
  funext c
  simp only [YMMassGap.su3, YMMassGap.su3Bracket]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun b _ => by simp [eVec]
  · intro i _ hi; refine Finset.sum_eq_zero fun b _ => by simp [eVec, hi]

private lemma su3_ad0 (v : Vec 8) :
    YMMassGap.su3.bracket (eVec 0) v =
      ![0, -v 2, v 1, -(1 / 2 : ℝ) * v 6, (1 / 2 : ℝ) * v 5,
        -(1 / 2 : ℝ) * v 4, (1 / 2 : ℝ) * v 3, 0] := by
  rw [su3_bracket_left_eVec]
  funext c
  fin_cases c <;>
    simp [Fin.sum_univ_eight, YMMassGap.su3F, YMMassGap.su3CoeffInt,
      YMMassGap.su3TripleCoeff, YMMassGap.evalZ3Half] <;> ring

private lemma su3_ad1 (v : Vec 8) :
    YMMassGap.su3.bracket (eVec 1) v =
      ![v 2, 0, -v 0, -(1 / 2 : ℝ) * v 5, -(1 / 2 : ℝ) * v 6,
        (1 / 2 : ℝ) * v 3, (1 / 2 : ℝ) * v 4, 0] := by
  rw [su3_bracket_left_eVec]
  funext c
  fin_cases c <;>
    simp [Fin.sum_univ_eight, YMMassGap.su3F, YMMassGap.su3CoeffInt,
      YMMassGap.su3TripleCoeff, YMMassGap.evalZ3Half] <;> ring

private lemma su3_ad2 (v : Vec 8) :
    YMMassGap.su3.bracket (eVec 2) v =
      ![-v 1, v 0, 0, -(1 / 2 : ℝ) * v 4, (1 / 2 : ℝ) * v 3,
        (1 / 2 : ℝ) * v 6, -(1 / 2 : ℝ) * v 5, 0] := by
  rw [su3_bracket_left_eVec]
  funext c
  fin_cases c <;>
    simp [Fin.sum_univ_eight, YMMassGap.su3F, YMMassGap.su3CoeffInt,
      YMMassGap.su3TripleCoeff, YMMassGap.evalZ3Half] <;> ring

private lemma su3_ad3 (v : Vec 8) :
    YMMassGap.su3.bracket (eVec 3) v =
      ![(1 / 2 : ℝ) * v 6, (1 / 2 : ℝ) * v 5, (1 / 2 : ℝ) * v 4, 0,
        -(1 / 2 : ℝ) * v 2 - (Real.sqrt 3 / 2) * v 7,
        -(1 / 2 : ℝ) * v 1, -(1 / 2 : ℝ) * v 0, (Real.sqrt 3 / 2) * v 4] := by
  rw [su3_bracket_left_eVec]
  funext c
  fin_cases c <;>
    simp [Fin.sum_univ_eight, YMMassGap.su3F, YMMassGap.su3CoeffInt,
      YMMassGap.su3TripleCoeff, YMMassGap.evalZ3Half] <;> ring

private lemma su3_ad4 (v : Vec 8) :
    YMMassGap.su3.bracket (eVec 4) v =
      ![-(1 / 2 : ℝ) * v 5, (1 / 2 : ℝ) * v 6, -(1 / 2 : ℝ) * v 3,
        (1 / 2 : ℝ) * v 2 + (Real.sqrt 3 / 2) * v 7, 0,
        (1 / 2 : ℝ) * v 0, -(1 / 2 : ℝ) * v 1, -(Real.sqrt 3 / 2) * v 3] := by
  rw [su3_bracket_left_eVec]
  funext c
  fin_cases c <;>
    simp [Fin.sum_univ_eight, YMMassGap.su3F, YMMassGap.su3CoeffInt,
      YMMassGap.su3TripleCoeff, YMMassGap.evalZ3Half] <;> ring

private lemma su3_ad5 (v : Vec 8) :
    YMMassGap.su3.bracket (eVec 5) v =
      ![(1 / 2 : ℝ) * v 4, -(1 / 2 : ℝ) * v 3, -(1 / 2 : ℝ) * v 6,
        (1 / 2 : ℝ) * v 1, -(1 / 2 : ℝ) * v 0, 0,
        (1 / 2 : ℝ) * v 2 - (Real.sqrt 3 / 2) * v 7, (Real.sqrt 3 / 2) * v 6] := by
  rw [su3_bracket_left_eVec]
  funext c
  fin_cases c <;>
    simp [Fin.sum_univ_eight, YMMassGap.su3F, YMMassGap.su3CoeffInt,
      YMMassGap.su3TripleCoeff, YMMassGap.evalZ3Half] <;> ring

private lemma su3_ad6 (v : Vec 8) :
    YMMassGap.su3.bracket (eVec 6) v =
      ![-(1 / 2 : ℝ) * v 3, -(1 / 2 : ℝ) * v 4, (1 / 2 : ℝ) * v 5,
        (1 / 2 : ℝ) * v 0, (1 / 2 : ℝ) * v 1,
        -(1 / 2 : ℝ) * v 2 + (Real.sqrt 3 / 2) * v 7, 0, -(Real.sqrt 3 / 2) * v 5] := by
  rw [su3_bracket_left_eVec]
  funext c
  fin_cases c <;>
    simp [Fin.sum_univ_eight, YMMassGap.su3F, YMMassGap.su3CoeffInt,
      YMMassGap.su3TripleCoeff, YMMassGap.evalZ3Half] <;> ring

private lemma su3_ad7 (v : Vec 8) :
    YMMassGap.su3.bracket (eVec 7) v =
      ![0, 0, 0, -(Real.sqrt 3 / 2) * v 4, (Real.sqrt 3 / 2) * v 3,
        -(Real.sqrt 3 / 2) * v 6, (Real.sqrt 3 / 2) * v 5, 0] := by
  rw [su3_bracket_left_eVec]
  funext c
  fin_cases c <;>
    simp [Fin.sum_univ_eight, YMMassGap.su3F, YMMassGap.su3CoeffInt,
      YMMassGap.su3TripleCoeff, YMMassGap.evalZ3Half] <;> ring

theorem su3_simple : ∀ I : Submodule ℝ (Vec 8),
    (∀ v w, w ∈ I → YMMassGap.su3.bracket v w ∈ I) → I = ⊥ ∨ I = ⊤ := by
  intro I hI
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity

    have htop_of_e2 : eVec 2 ∈ I → I = ⊤ := by
      intro h2
      have h0 : eVec 0 ∈ I := by
        have h := hI (eVec 1) (eVec 2) h2
        have heq : YMMassGap.su3.bracket (eVec 1) (eVec 2) = eVec 0 := by
          rw [su3_ad1]; funext c; fin_cases c <;> simp [eVec]
        rwa [heq] at h
      have h1 : eVec 1 ∈ I := by
        have h := hI (eVec 2) (eVec 0) h0
        have heq : YMMassGap.su3.bracket (eVec 2) (eVec 0) = eVec 1 := by
          rw [su3_ad2]; funext c; fin_cases c <;> simp [eVec]
        rwa [heq] at h
      have h4 : eVec 4 ∈ I := by
        have h := hI (eVec 3) (eVec 2) h2
        have heq : YMMassGap.su3.bracket (eVec 3) (eVec 2) = (-(1 / 2 : ℝ)) • eVec 4 := by
          rw [su3_ad3]; funext c; fin_cases c <;> simp [eVec]
        rw [heq] at h
        have h' := I.smul_mem (-2 : ℝ) h
        simpa [smul_smul] using h'
      have h3 : eVec 3 ∈ I := by
        have h := hI (eVec 2) (eVec 4) h4
        have heq : YMMassGap.su3.bracket (eVec 2) (eVec 4) = (-(1 / 2 : ℝ)) • eVec 3 := by
          rw [su3_ad2]; funext c; fin_cases c <;> simp [eVec]
        rw [heq] at h
        have h' := I.smul_mem (-2 : ℝ) h
        simpa [smul_smul] using h'
      have h6 : eVec 6 ∈ I := by
        have h := hI (eVec 5) (eVec 2) h2
        have heq : YMMassGap.su3.bracket (eVec 5) (eVec 2) = (1 / 2 : ℝ) • eVec 6 := by
          rw [su3_ad5]; funext c; fin_cases c <;> simp [eVec]
        rw [heq] at h
        have h' := I.smul_mem (2 : ℝ) h
        simpa [smul_smul] using h'
      have h5 : eVec 5 ∈ I := by
        have h := hI (eVec 2) (eVec 6) h6
        have heq : YMMassGap.su3.bracket (eVec 2) (eVec 6) = (1 / 2 : ℝ) • eVec 5 := by
          rw [su3_ad2]; funext c; fin_cases c <;> simp [eVec]
        rw [heq] at h
        have h' := I.smul_mem (2 : ℝ) h
        simpa [smul_smul] using h'
      have h7 : eVec 7 ∈ I := by
        have h34 := hI (eVec 3) (eVec 4) h4
        have heq : YMMassGap.su3.bracket (eVec 3) (eVec 4) =
            (1 / 2 : ℝ) • eVec 2 + (Real.sqrt 3 / 2) • eVec 7 := by
          rw [su3_ad3]; funext c; fin_cases c <;> simp [eVec]
        rw [heq] at h34
        have hsub : (Real.sqrt 3 / 2) • eVec 7 ∈ I := by
          have := I.sub_mem h34 (I.smul_mem (1 / 2 : ℝ) h2)
          simpa using this
        have h' := I.smul_mem (2 / Real.sqrt 3) hsub
        have hmul : (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 := by field_simp [hs3_ne]
        rwa [smul_smul, hmul, one_smul] at h'
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hx : x = ∑ i : Fin 8, x i • eVec i := by
        funext j; simp [Finset.sum_apply, eVec, Pi.single_apply]
      rw [hx]
      refine I.sum_mem fun i _ => I.smul_mem (x i) ?_
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7

    have htop_of_e1 : eVec 1 ∈ I → I = ⊤ := by
      intro h1
      have h := hI (eVec 0) (eVec 1) h1
      have heq : YMMassGap.su3.bracket (eVec 0) (eVec 1) = eVec 2 := by
        rw [su3_ad0]; funext c; fin_cases c <;> simp [eVec]
      exact htop_of_e2 (heq ▸ h)

    have hex : ∃ v ∈ I, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext v; simp only [Submodule.mem_bot]
      exact ⟨hall v, fun hv => hv ▸ I.zero_mem⟩
    obtain ⟨v, hvI, hv0⟩ := hex

    let A2 : Vec 8 := YMMassGap.su3.bracket (eVec 2) (YMMassGap.su3.bracket (eVec 2) v)
    let B2 : Vec 8 := YMMassGap.su3.bracket (eVec 7) (YMMassGap.su3.bracket (eVec 7) v)
    let AB : Vec 8 := YMMassGap.su3.bracket (eVec 2) (YMMassGap.su3.bracket (eVec 7) v)
    have hA2I : A2 ∈ I := hI (eVec 2) _ (hI (eVec 2) v hvI)
    have hB2I : B2 ∈ I := hI (eVec 7) _ (hI (eVec 7) v hvI)
    have hABI : AB ∈ I := hI (eVec 2) _ (hI (eVec 7) v hvI)
    have hP01_eq : -A2 + (1 / 3 : ℝ) • B2 = v 0 • eVec 0 + v 1 • eVec 1 := by
      funext c; dsimp [A2, B2]; rw [su3_ad2, su3_ad2, su3_ad7, su3_ad7]
      fin_cases c <;> simp [eVec] <;> (ring_nf; rw [hsq3]; ring)
    have hP34_eq : (-(2 / 3 : ℝ)) • B2 + (-(2 / Real.sqrt 3)) • AB =
        v 3 • eVec 3 + v 4 • eVec 4 := by
      funext c; dsimp [B2, AB]; rw [su3_ad7, su3_ad7, su3_ad2]
      fin_cases c <;> simp [eVec] <;> field_simp [hs3_ne] <;> (ring_nf; rw [hsq3]; ring)
    have hP56_eq : (-(2 / 3 : ℝ)) • B2 + (2 / Real.sqrt 3) • AB =
        v 5 • eVec 5 + v 6 • eVec 6 := by
      funext c; dsimp [B2, AB]; rw [su3_ad7, su3_ad7, su3_ad2]
      fin_cases c <;> simp [eVec] <;> field_simp [hs3_ne] <;> (ring_nf; rw [hsq3]; ring)
    have hP01 : v 0 • eVec 0 + v 1 • eVec 1 ∈ I :=
      hP01_eq ▸ I.add_mem (I.neg_mem hA2I) (I.smul_mem _ hB2I)
    have hP34 : v 3 • eVec 3 + v 4 • eVec 4 ∈ I :=
      hP34_eq ▸ I.add_mem (I.smul_mem _ hB2I) (I.smul_mem _ hABI)
    have hP56 : v 5 • eVec 5 + v 6 • eVec 6 ∈ I :=
      hP56_eq ▸ I.add_mem (I.smul_mem _ hB2I) (I.smul_mem _ hABI)
    by_cases h0 : v 0 ≠ 0
    · have h := hI (eVec 1) _ hP01
      have heq : YMMassGap.su3.bracket (eVec 1) (v 0 • eVec 0 + v 1 • eVec 1) =
          (-v 0) • eVec 2 := by
        rw [su3_ad1]; funext c; fin_cases c <;> simp [eVec]
      rw [heq] at h
      have he2 : eVec 2 ∈ I := by
        have h' := I.smul_mem (-v 0)⁻¹ h
        rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr h0), one_smul] at h'
      exact htop_of_e2 he2
    · by_cases h1 : v 1 ≠ 0
      · have h := hI (eVec 0) _ hP01
        have heq : YMMassGap.su3.bracket (eVec 0) (v 0 • eVec 0 + v 1 • eVec 1) =
            v 1 • eVec 2 := by
          rw [su3_ad0]; funext c; fin_cases c <;> simp [eVec]
        rw [heq] at h
        have he2 : eVec 2 ∈ I := by
          have h' := I.smul_mem (v 1)⁻¹ h
          rwa [smul_smul, inv_mul_cancel₀ h1, one_smul] at h'
        exact htop_of_e2 he2
      · by_cases h3 : v 3 ≠ 0
        · have h := hI (eVec 0) _ (hI (eVec 4) _ hP34)
          have heq : YMMassGap.su3.bracket (eVec 0)
              (YMMassGap.su3.bracket (eVec 4) (v 3 • eVec 3 + v 4 • eVec 4)) =
              (v 3 / 2) • eVec 1 := by
            rw [su3_ad4, su3_ad0]; funext c; fin_cases c <;> simp [eVec]; ring
          rw [heq] at h
          have he1 : eVec 1 ∈ I := by
            have h' := I.smul_mem (2 / v 3) h
            have hmul : (2 / v 3) * (v 3 / 2) = 1 := by field_simp [h3]
            rwa [smul_smul, hmul, one_smul] at h'
          exact htop_of_e1 he1
        · by_cases h4 : v 4 ≠ 0
          · have h := hI (eVec 0) _ (hI (eVec 3) _ hP34)
            have heq : YMMassGap.su3.bracket (eVec 0)
                (YMMassGap.su3.bracket (eVec 3) (v 3 • eVec 3 + v 4 • eVec 4)) =
                (-(v 4 / 2)) • eVec 1 := by
              rw [su3_ad3, su3_ad0]; funext c; fin_cases c <;> simp [eVec]; ring
            rw [heq] at h
            have he1 : eVec 1 ∈ I := by
              have h' := I.smul_mem (-(2 / v 4)) h
              have hmul : (-(2 / v 4)) * (-(v 4 / 2)) = 1 := by field_simp [h4]
              rwa [smul_smul, hmul, one_smul] at h'
            exact htop_of_e1 he1
          · by_cases h5 : v 5 ≠ 0
            · have h := hI (eVec 0) _ (hI (eVec 6) _ hP56)
              have heq : YMMassGap.su3.bracket (eVec 0)
                  (YMMassGap.su3.bracket (eVec 6) (v 5 • eVec 5 + v 6 • eVec 6)) =
                  (-(v 5 / 2)) • eVec 1 := by
                rw [su3_ad6, su3_ad0]; funext c; fin_cases c <;> simp [eVec]; ring
              rw [heq] at h
              have he1 : eVec 1 ∈ I := by
                have h' := I.smul_mem (-(2 / v 5)) h
                have hmul : (-(2 / v 5)) * (-(v 5 / 2)) = 1 := by field_simp [h5]
                rwa [smul_smul, hmul, one_smul] at h'
              exact htop_of_e1 he1
            · by_cases h6 : v 6 ≠ 0
              · have h := hI (eVec 0) _ (hI (eVec 5) _ hP56)
                have heq : YMMassGap.su3.bracket (eVec 0)
                    (YMMassGap.su3.bracket (eVec 5) (v 5 • eVec 5 + v 6 • eVec 6)) =
                    (v 6 / 2) • eVec 1 := by
                  rw [su3_ad5, su3_ad0]; funext c; fin_cases c <;> simp [eVec]; ring
                rw [heq] at h
                have he1 : eVec 1 ∈ I := by
                  have h' := I.smul_mem (2 / v 6) h
                  have hmul : (2 / v 6) * (v 6 / 2) = 1 := by field_simp [h6]
                  rwa [smul_smul, hmul, one_smul] at h'
                exact htop_of_e1 he1
              · push Not at h0 h1 h3 h4 h5 h6
                by_cases h2 : v 2 ≠ 0
                · have h := hI (eVec 0) v hvI
                  have heq : YMMassGap.su3.bracket (eVec 0) v = (-v 2) • eVec 1 := by
                    rw [su3_ad0]; funext c; fin_cases c <;>
                      simp [eVec, h1, h3, h4, h5, h6]
                  rw [heq] at h
                  have he1 : eVec 1 ∈ I := by
                    have h' := I.smul_mem (-v 2)⁻¹ h
                    rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr h2), one_smul] at h'
                  exact htop_of_e1 he1
                · push Not at h2
                  have h7 : v 7 ≠ 0 := by
                    intro h7
                    apply hv0; funext c
                    fin_cases c <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
                  have h := hI (eVec 0) _ (hI (eVec 3) _ (hI (eVec 3) v hvI))
                  have heq : YMMassGap.su3.bracket (eVec 0)
                      (YMMassGap.su3.bracket (eVec 3) (YMMassGap.su3.bracket (eVec 3) v)) =
                      (Real.sqrt 3 / 4 * v 7) • eVec 1 := by
                    rw [su3_ad3, su3_ad3, su3_ad0]
                    funext c; fin_cases c <;>
                      simp [eVec, h0, h1, h2, h4, h5, h6]; ring
                  rw [heq] at h
                  have he1 : eVec 1 ∈ I := by
                    have h' := I.smul_mem (4 / (Real.sqrt 3 * v 7)) h
                    have hmul : (4 / (Real.sqrt 3 * v 7)) * (Real.sqrt 3 / 4 * v 7) = 1 := by
                      field_simp [hs3_ne, h7]
                    rwa [smul_smul, hmul, one_smul] at h'
                  exact htop_of_e1 he1

end YMMassGap.ContinuumTarget.Assembly
