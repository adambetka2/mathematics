module
public import free_surfaces.proof
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module Real Matrix Veronese
local notation "I" => 𝓘(ℝ, Plane)

/-! ### Smooth diffeomorphisms, chart helpers, and orientation-reversing flips -/

lemma mem_maximalAtlas_of_contDiffOn {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold I ∞ M] (c : Chart M)
    (h1 : ∀ e ∈ atlas Plane M, ContDiffOn ℝ ∞ (c ∘ e.symm) (e.symm ≫ₕ c).source)
    (h2 : ∀ e ∈ atlas Plane M, ContDiffOn ℝ ∞ (e ∘ c.symm) (c.symm ≫ₕ e).source) :
    c ∈ IsManifold.maximalAtlas I ∞ M := by
  intro e he
  have hs1 : ContDiffOn ℝ ∞ (𝓘(ℝ, Plane) ∘ (e.symm ≫ₕ c) ∘ (𝓘(ℝ, Plane)).symm)
      ((𝓘(ℝ, Plane)).symm ⁻¹' (e.symm ≫ₕ c).source ∩ range 𝓘(ℝ, Plane)) := by
    simpa [Function.comp_def] using h1 e he
  have hs2 : ContDiffOn ℝ ∞ (𝓘(ℝ, Plane) ∘ (c.symm ≫ₕ e) ∘ (𝓘(ℝ, Plane)).symm)
      ((𝓘(ℝ, Plane)).symm ⁻¹' (c.symm ≫ₕ e).source ∩ range 𝓘(ℝ, Plane)) := by
    simpa [Function.comp_def] using h2 e he
  exact ⟨⟨hs2, hs1⟩, ⟨hs1, hs2⟩⟩

/-- A `C^∞` diffeomorphism between smooth surfaces modeled on `Plane`. -/
structure SmoothDiffeo (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Plane M] [ChartedSpace Plane N] where
  toEquiv : M ≃ N
  smooth_toFun : ContMDiff I I ∞ toEquiv
  smooth_invFun : ContMDiff I I ∞ toEquiv.symm

instance {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Plane M] [ChartedSpace Plane N] :
    CoeFun (SmoothDiffeo M N) (fun _ => M → N) where
  coe φ := φ.toEquiv

namespace SmoothDiffeo
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace Plane M] [ChartedSpace Plane N] [ChartedSpace Plane P]

def refl (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] : SmoothDiffeo M M where
  toEquiv := Equiv.refl M
  smooth_toFun := contMDiff_id
  smooth_invFun := contMDiff_id

def symm (φ : SmoothDiffeo M N) : SmoothDiffeo N M where
  toEquiv := φ.toEquiv.symm
  smooth_toFun := φ.smooth_invFun
  smooth_invFun := φ.smooth_toFun

def trans (φ : SmoothDiffeo M N) (ψ : SmoothDiffeo N P) : SmoothDiffeo M P where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  smooth_toFun := ψ.smooth_toFun.comp φ.smooth_toFun
  smooth_invFun := φ.smooth_invFun.comp ψ.smooth_invFun

@[simp] lemma refl_apply (x : M) : refl M x = x := rfl
@[simp] lemma symm_apply_apply (φ : SmoothDiffeo M N) (x : M) : φ.symm (φ x) = x :=
  φ.toEquiv.symm_apply_apply x
@[simp] lemma apply_symm_apply (φ : SmoothDiffeo M N) (y : N) : φ (φ.symm y) = y :=
  φ.toEquiv.apply_symm_apply y
@[simp] lemma trans_apply (φ : SmoothDiffeo M N) (ψ : SmoothDiffeo N P) (x : M) :
    (φ.trans ψ) x = ψ (φ x) := rfl

lemma continuous_toFun (φ : SmoothDiffeo M N) : Continuous φ :=
  φ.smooth_toFun.continuous

lemma continuous_invFun (φ : SmoothDiffeo M N) : Continuous φ.symm :=
  φ.smooth_invFun.continuous

def toHomeomorph (φ : SmoothDiffeo M N) : M ≃ₜ N where
  toEquiv := φ.toEquiv
  continuous_toFun := φ.continuous_toFun
  continuous_invFun := φ.continuous_invFun

/-- Pull back a chart on `N` along a smooth diffeomorphism `M ≃^∞ N`. -/
def pullChart (φ : SmoothDiffeo M N) (d : Chart N) : Chart M :=
  φ.toHomeomorph.toOpenPartialHomeomorph.trans d

@[simp] lemma pullChart_apply (φ : SmoothDiffeo M N) (d : Chart N) (x : M) :
    φ.pullChart d x = d (φ x) := rfl

@[simp] lemma pullChart_symm_apply (φ : SmoothDiffeo M N) (d : Chart N) (z : Plane) :
    (φ.pullChart d).symm z = φ.symm (d.symm z) := rfl

@[simp] lemma pullChart_source (φ : SmoothDiffeo M N) (d : Chart N) :
    (φ.pullChart d).source = φ ⁻¹' d.source := by
  ext x
  simp [pullChart, toHomeomorph]
  rfl

@[simp] lemma pullChart_target (φ : SmoothDiffeo M N) (d : Chart N) :
    (φ.pullChart d).target = d.target := by
  ext z
  simp [pullChart, toHomeomorph]

lemma pullChart_mem_maximalAtlas [IsManifold I ∞ M] [IsManifold I ∞ N]
    (φ : SmoothDiffeo M N) {d : Chart N} (hd : d ∈ IsManifold.maximalAtlas I ∞ N) :
    φ.pullChart d ∈ IsManifold.maximalAtlas I ∞ M := by
  apply mem_maximalAtlas_of_contDiffOn
  · intro e he z hz
    have hze : z ∈ e.target := hz.1
    have hzd : φ (e.symm z) ∈ d.source := by simpa using hz.2
    have he' : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas he
    have h1 := contMDiffAt_symm_of_mem_maximalAtlas he' hze
    have h2 := (φ.smooth_toFun (e.symm z)).comp z h1
    have h3 := (contMDiffAt_of_mem_maximalAtlas hd hzd).comp z h2
    exact (contMDiffAt_iff_contDiffAt.mp h3).contDiffWithinAt
  · intro e he z hz
    have hzd : z ∈ d.target := by simpa using hz.1
    have hze : φ.symm (d.symm z) ∈ e.source := by simpa using hz.2
    have he' : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas he
    have h1 := contMDiffAt_symm_of_mem_maximalAtlas hd hzd
    have h2 := (φ.smooth_invFun (d.symm z)).comp z h1
    have h3 := (contMDiffAt_of_mem_maximalAtlas he' hze).comp z h2
    exact (contMDiffAt_iff_contDiffAt.mp h3).contDiffWithinAt

end SmoothDiffeo

/-- A smooth surface admits an orientation-reversing self-diffeomorphism acting locally
as reflection `(x, y) ↦ (x, -y)` in some smooth spot. -/
class HasFlip (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] : Prop where
  exists_flip : ∃ (φ : SmoothDiffeo M M) (p : Spot M),
    ∀ᶠ z in 𝓝 (0 : Plane), φ (p.map z) = p.map (z.1, -z.2)

/-! ### Orthogonal 3×3 helpers and rational gnomonic transition smoothness -/

lemma orth_mul_transpose {A : Mat3} (hA : Aᵀ * A = 1) : A * Aᵀ = 1 := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, rfl⟩ := hu
  have hinv : (u : Mat3)ᵀ = (u⁻¹ : Mat3ˣ) := by
    calc (u : Mat3)ᵀ = (u : Mat3)ᵀ * ((u : Mat3) * (u⁻¹ : Mat3ˣ)) := by simp
      _ = ((u : Mat3)ᵀ * (u : Mat3)) * (u⁻¹ : Mat3ˣ) := by rw [Matrix.mul_assoc]
      _ = (u⁻¹ : Mat3ˣ) := by rw [hA, one_mul]
  rw [hinv]
  exact u.mul_inv

lemma dotProduct_three (u v : Vec3) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma orth_norm_sq {A : Mat3} (hA : Aᵀ * A = 1) (v : Vec3) :
    (Aᵀ *ᵥ v) 0 ^ 2 + (Aᵀ *ᵥ v) 1 ^ 2 + (Aᵀ *ᵥ v) 2 ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  have hdot : (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      orth_mul_transpose hA, Matrix.one_mulVec]
  simp only [dotProduct_three] at hdot
  linarith

lemma orth_mulVec_norm_sq {A : Mat3} (hA : Aᵀ * A = 1) (v : Vec3) :
    (A *ᵥ v) 0 ^ 2 + (A *ᵥ v) 1 ^ 2 + (A *ᵥ v) 2 ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  have hdot : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hA, Matrix.vecMul_one]
  simp only [dotProduct_three] at hdot
  linarith

lemma contDiff_mulVec_dir (M : Mat3) (i : Fin 3) :
    ContDiff ℝ ∞ (fun z : Plane => (M *ᵥ dir z) i) := by
  have h : (fun z : Plane => (M *ᵥ dir z) i) =
      fun z : Plane => M i 0 * 1 + M i 1 * z.1 + M i 2 * z.2 := by
    funext z
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dir]
  rw [h]
  fun_prop

lemma contDiffOn_gnomonic_transition (M : Mat3) (s : Set Plane)
    (hs : ∀ z ∈ s, (M *ᵥ dir z) 0 ≠ 0) :
    ContDiffOn ℝ ∞
      (fun z : Plane => ((M *ᵥ dir z) 1 / (M *ᵥ dir z) 0, (M *ᵥ dir z) 2 / (M *ᵥ dir z) 0)) s := by
  refine ContDiffOn.prodMk ?_ ?_
  · exact (contDiff_mulVec_dir M 1).contDiffOn.div (contDiff_mulVec_dir M 0).contDiffOn hs
  · exact (contDiff_mulVec_dir M 2).contDiffOn.div (contDiff_mulVec_dir M 0).contDiffOn hs

/-! ### 1. Concrete 2-Sphere `S2` -/

/-- The concrete unit 2-sphere in `ℝ³`. -/
def S2 : Type := {v : Vec3 // v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1}

instance : TopologicalSpace S2 := inferInstanceAs (TopologicalSpace {v : Vec3 // v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1})
instance : T2Space S2 := inferInstanceAs (T2Space {v : Vec3 // v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1})

def s2Base : S2 := ⟨![1, 0, 0], by simp⟩

instance : Nonempty S2 := ⟨s2Base⟩

lemma s2Set_isCompact : IsCompact {v : Vec3 | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1} := by
  have hclosed : IsClosed {v : Vec3 | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1} := by
    have hc : Continuous (fun v : Vec3 => v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by fun_prop
    exact isClosed_eq hc continuous_const
  have hsub : {v : Vec3 | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1} ⊆ Metric.closedBall (0 : Vec3) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    have hsq : v i ^ 2 ≤ 1 := by
      have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := hv
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact abs_le_of_sq_le_sq (by simpa using hsq) zero_le_one
  exact (isCompact_closedBall (0 : Vec3) 1).of_isClosed_subset hclosed hsub

instance : CompactSpace S2 :=
  isCompact_iff_compactSpace.mp s2Set_isCompact

lemma s2_continuous_coord (i : Fin 3) : Continuous (fun v : S2 => v.1 i) :=
  (continuous_apply i).comp continuous_subtypeVal

lemma s2_continuous_mulVec (A : Mat3) (i : Fin 3) :
    Continuous (fun v : S2 => (Aᵀ *ᵥ v.1) i) := by
  have h : (fun v : S2 => (Aᵀ *ᵥ v.1) i) =
      fun v : S2 => Aᵀ i 0 * v.1 0 + Aᵀ i 1 * v.1 1 + Aᵀ i 2 * v.1 2 := by
    funext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [h]
  exact ((continuous_const.mul (s2_continuous_coord 0)).add
    (continuous_const.mul (s2_continuous_coord 1))).add
    (continuous_const.mul (s2_continuous_coord 2))

/-- An explicit orthogonal `3 × 3` frame whose first column is `v : S2`. -/
def orthoFrame (v : S2) : Mat3 :=
  let e₁ : Vec3 :=
    if v.1 0 ^ 2 + v.1 1 ^ 2 = 0 then ![1, 0, 0]
    else
      let r := Real.sqrt (v.1 0 ^ 2 + v.1 1 ^ 2)
      ![-(v.1 1) / r, v.1 0 / r, 0]
  let e₂ : Vec3 :=
    ![v.1 1 * e₁ 2 - v.1 2 * e₁ 1,
      v.1 2 * e₁ 0 - v.1 0 * e₁ 2,
      v.1 0 * e₁ 1 - v.1 1 * e₁ 0]
  Matrix.of fun i j => ![v.1, e₁, e₂] j i

lemma orthoFrame_orth (v : S2) : (orthoFrame v)ᵀ * orthoFrame v = 1 := by
  have hv : v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 = 1 := v.2
  let e₁ : Vec3 :=
    if v.1 0 ^ 2 + v.1 1 ^ 2 = 0 then ![1, 0, 0]
    else
      let r := Real.sqrt (v.1 0 ^ 2 + v.1 1 ^ 2)
      ![-(v.1 1) / r, v.1 0 / r, 0]
  have he1_unit : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
    dsimp only [e₁]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < v.1 0 ^ 2 + v.1 1 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hsq : Real.sqrt (v.1 0 ^ 2 + v.1 1 ^ 2) ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 :=
        Real.sq_sqrt hpos.le
      have hrne : Real.sqrt (v.1 0 ^ 2 + v.1 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      field_simp [hrne]
      linarith
  have hve1 : v.1 0 * e₁ 0 + v.1 1 * e₁ 1 + v.1 2 * e₁ 2 = 0 := by
    dsimp only [e₁]
    split_ifs with h0
    · have h0' : v.1 0 = 0 := by nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
      simp [h0']
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [orthoFrame, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte]
  · change v.1 0 * v.1 0 + v.1 1 * v.1 1 + v.1 2 * v.1 2 = 1; nlinarith
  · change v.1 0 * e₁ 0 + v.1 1 * e₁ 1 + v.1 2 * e₁ 2 = 0; exact hve1
  · change v.1 0 * (v.1 1 * e₁ 2 - v.1 2 * e₁ 1) +
      v.1 1 * (v.1 2 * e₁ 0 - v.1 0 * e₁ 2) +
      v.1 2 * (v.1 0 * e₁ 1 - v.1 1 * e₁ 0) = 0; ring
  · change e₁ 0 * v.1 0 + e₁ 1 * v.1 1 + e₁ 2 * v.1 2 = 0; linarith
  · change e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2 = 1; nlinarith
  · change e₁ 0 * (v.1 1 * e₁ 2 - v.1 2 * e₁ 1) +
      e₁ 1 * (v.1 2 * e₁ 0 - v.1 0 * e₁ 2) +
      e₁ 2 * (v.1 0 * e₁ 1 - v.1 1 * e₁ 0) = 0; ring
  · change (v.1 1 * e₁ 2 - v.1 2 * e₁ 1) * v.1 0 +
      (v.1 2 * e₁ 0 - v.1 0 * e₁ 2) * v.1 1 +
      (v.1 0 * e₁ 1 - v.1 1 * e₁ 0) * v.1 2 = 0; ring
  · change (v.1 1 * e₁ 2 - v.1 2 * e₁ 1) * e₁ 0 +
      (v.1 2 * e₁ 0 - v.1 0 * e₁ 2) * e₁ 1 +
      (v.1 0 * e₁ 1 - v.1 1 * e₁ 0) * e₁ 2 = 0; ring
  · change (v.1 1 * e₁ 2 - v.1 2 * e₁ 1) * (v.1 1 * e₁ 2 - v.1 2 * e₁ 1) +
      (v.1 2 * e₁ 0 - v.1 0 * e₁ 2) * (v.1 2 * e₁ 0 - v.1 0 * e₁ 2) +
      (v.1 0 * e₁ 1 - v.1 1 * e₁ 0) * (v.1 0 * e₁ 1 - v.1 1 * e₁ 0) = 1
    have hlag :
        (v.1 1 * e₁ 2 - v.1 2 * e₁ 1) ^ 2 + (v.1 2 * e₁ 0 - v.1 0 * e₁ 2) ^ 2 +
          (v.1 0 * e₁ 1 - v.1 1 * e₁ 0) ^ 2 =
        (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) -
          (v.1 0 * e₁ 0 + v.1 1 * e₁ 1 + v.1 2 * e₁ 2) ^ 2 := by ring
    nlinarith [hlag, hv, he1_unit, hve1]

lemma orthoFrame_mulVec_e0 (v : S2) : orthoFrame v *ᵥ ![1, 0, 0] = v.1 := by
  ext i
  fin_cases i <;> simp [orthoFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma orthoFrame_transpose_mulVec (v : S2) : (orthoFrame v)ᵀ *ᵥ v.1 = ![1, 0, 0] := by
  rw [← orthoFrame_mulVec_e0 v, Matrix.mulVec_mulVec, orthoFrame_orth v, Matrix.one_mulVec]

/-- Gnomonic hemisphere chart on `S2` associated to an orthogonal matrix `A`. -/
def gnomonicInv (A : Mat3) (hA : Aᵀ * A = 1) (z : Plane) : S2 :=
  ⟨(Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ • (A *ᵥ dir z), by
    have hpos : 0 < 1 + z.1 ^ 2 + z.2 ^ 2 := by positivity
    have hsq : Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2) ^ 2 = 1 + z.1 ^ 2 + z.2 ^ 2 :=
      Real.sq_sqrt hpos.le
    have hnorm : (A *ᵥ dir z) 0 ^ 2 + (A *ᵥ dir z) 1 ^ 2 + (A *ᵥ dir z) 2 ^ 2 =
        1 + z.1 ^ 2 + z.2 ^ 2 := by
      rw [orth_mulVec_norm_sq hA (dir z)]
      simp [dir]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hsq]
    have hne : 1 + z.1 ^ 2 + z.2 ^ 2 ≠ 0 := hpos.ne'
    field_simp [hne]
    linarith⟩

def gnomonicChart (A : Mat3) (hA : Aᵀ * A = 1) : Chart S2 where
  toFun v := ((Aᵀ *ᵥ v.1) 1 / (Aᵀ *ᵥ v.1) 0, (Aᵀ *ᵥ v.1) 2 / (Aᵀ *ᵥ v.1) 0)
  invFun := gnomonicInv A hA
  source := {v : S2 | 0 < (Aᵀ *ᵥ v.1) 0}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' z _ := by
    change 0 < (Aᵀ *ᵥ ((Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ • (A *ᵥ dir z))) 0
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, dir, Matrix.cons_val_zero, mul_one]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  left_inv' v hv := by
    apply Subtype.ext
    set w := Aᵀ *ᵥ v.1
    have hw0 : 0 < w 0 := hv
    have hw0ne : w 0 ≠ 0 := hw0.ne'
    have hw_norm : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
      simpa [w] using (orth_norm_sq hA v.1).trans v.2
    have hsum : 1 + (w 1 / w 0) ^ 2 + (w 2 / w 0) ^ 2 = (w 0)⁻¹ ^ 2 := by
      field_simp [hw0ne]
      linarith
    have hsqrt : (Real.sqrt (1 + (w 1 / w 0) ^ 2 + (w 2 / w 0) ^ 2))⁻¹ = w 0 := by
      rw [hsum, Real.sqrt_sq (inv_nonneg.mpr hw0.le), inv_inv]
    change (Real.sqrt (1 + (w 1 / w 0) ^ 2 + (w 2 / w 0) ^ 2))⁻¹ •
        (A *ᵥ dir (w 1 / w 0, w 2 / w 0)) = v.1
    rw [hsqrt]
    have hdir : w 0 • dir (w 1 / w 0, w 2 / w 0) = w := by
      ext i
      fin_cases i <;> simp [dir] <;> field_simp [hw0ne]
    rw [← Matrix.mulVec_smul, hdir]
    change A *ᵥ (Aᵀ *ᵥ v.1) = v.1
    rw [Matrix.mulVec_mulVec, orth_mul_transpose hA, Matrix.one_mulVec]
  right_inv' z _ := by
    have hmul : Aᵀ *ᵥ (gnomonicInv A hA z).1 =
        (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ • dir z := by
      change Aᵀ *ᵥ ((Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ • (A *ᵥ dir z)) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
    have hsqne : Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    ext <;> simp [hmul, dir] <;> field_simp [hsqne]
  open_source := isOpen_Ioi.preimage (s2_continuous_mulVec A 0)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact (s2_continuous_mulVec A 1).continuousOn.div (s2_continuous_mulVec A 0).continuousOn
        (fun _ hv => ne_of_gt hv)
    · exact (s2_continuous_mulVec A 2).continuousOn.div (s2_continuous_mulVec A 0).continuousOn
        (fun _ hv => ne_of_gt hv)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i => ?_
    have hdir : Continuous (fun z : Plane => (A *ᵥ dir z) i) := (contDiff_mulVec_dir A i).continuous
    have hinv : Continuous (fun z : Plane => (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun z => (Real.sqrt_pos.mpr (by positivity)).ne')
    exact hinv.mul hdir

instance : ChartedSpace Plane S2 where
  atlas := {e | ∃ (A : Mat3) (hA : Aᵀ * A = 1), e = gnomonicChart A hA}
  chartAt v := gnomonicChart (orthoFrame v) (orthoFrame_orth v)
  mem_chart_source v := by
    change 0 < ((orthoFrame v)ᵀ *ᵥ v.1) 0
    rw [orthoFrame_transpose_mulVec v]
    norm_num
  chart_mem_atlas v := ⟨orthoFrame v, orthoFrame_orth v, rfl⟩

instance : IsManifold I ∞ S2 := by
  refine isManifold_of_contDiffOn I ∞ S2 ?_
  rintro e₁ e₂ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id_eq, range_id,
    inter_univ, Function.comp_id, Function.id_comp]
  have hne : ∀ z ∈ ((gnomonicChart A hA).symm ≫ₕ gnomonicChart B hB).source,
      ((Bᵀ * A) *ᵥ dir z) 0 ≠ 0 := by
    intro z hz
    have hpos : 0 < (Bᵀ *ᵥ (gnomonicInv A hA z).1) 0 := hz.2
    have hmul : (Bᵀ *ᵥ (gnomonicInv A hA z).1) 0 =
        (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ * ((Bᵀ * A) *ᵥ dir z) 0 := by
      change (Bᵀ *ᵥ ((Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ • (A *ᵥ dir z))) 0 = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      rfl
    rw [hmul] at hpos
    have hrpos : 0 < (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    exact (pos_of_mul_pos_right hpos hrpos.le).ne'
  refine (contDiffOn_gnomonic_transition (Bᵀ * A) _ hne).congr fun z _ => ?_
  have hrne : (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ ≠ 0 :=
    (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  have hmul (i : Fin 3) : (Bᵀ *ᵥ (gnomonicInv A hA z).1) i =
      (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ * ((Bᵀ * A) *ᵥ dir z) i := by
    change (Bᵀ *ᵥ ((Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ • (A *ᵥ dir z))) i = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rfl
  change ((Bᵀ *ᵥ (gnomonicInv A hA z).1) 1 / (Bᵀ *ᵥ (gnomonicInv A hA z).1) 0,
    (Bᵀ *ᵥ (gnomonicInv A hA z).1) 2 / (Bᵀ *ᵥ (gnomonicInv A hA z).1) 0) = _
  rw [hmul 0, hmul 1, hmul 2, mul_div_mul_left _ _ hrne, mul_div_mul_left _ _ hrne]

lemma isConnected_gnomonic_source (A : Mat3) (hA : Aᵀ * A = 1) :
    IsConnected (gnomonicChart A hA).source := by
  have heq : (gnomonicChart A hA).source = range (gnomonicChart A hA).symm := by
    ext v
    constructor
    · intro hv
      exact ⟨(gnomonicChart A hA) v, (gnomonicChart A hA).left_inv hv⟩
    · rintro ⟨z, rfl⟩
      exact (gnomonicChart A hA).map_target trivial
  rw [heq]
  exact isConnected_range (continuousOn_univ.mp (gnomonicChart A hA).continuousOn_invFun)

lemma isConnected_union_of_mem {α : Type} [TopologicalSpace α] {s t : Set α}
    (hs : IsConnected s) (ht : IsConnected t) {x : α} (hxs : x ∈ s) (hxt : x ∈ t) :
    IsConnected (s ∪ t) :=
  ⟨hs.nonempty.mono subset_union_left, hs.isPreconnected.union' ⟨x, hxs, hxt⟩ ht.isPreconnected⟩

instance : ConnectedSpace S2 := by
  rw [connectedSpace_iff_univ]
  let A0 : Mat3 := 1
  let A1 : Mat3 := -1
  let A2 : Mat3 := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  let A3 : Mat3 := Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]]
  let A4 : Mat3 := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  let A5 : Mat3 := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]]
  have hA0 : A0ᵀ * A0 = 1 := by simp [A0]
  have hA1 : A1ᵀ * A1 = 1 := by simp [A1]
  have hA2 : A2ᵀ * A2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A2, Matrix.mul_apply, Fin.sum_univ_three]
  have hA3 : A3ᵀ * A3 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A3, Matrix.mul_apply, Fin.sum_univ_three]
  have hA4 : A4ᵀ * A4 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A4, Matrix.mul_apply, Fin.sum_univ_three]
  have hA5 : A5ᵀ * A5 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A5, Matrix.mul_apply, Fin.sum_univ_three]
  let H0 := (gnomonicChart A0 hA0).source
  let H1 := (gnomonicChart A1 hA1).source
  let H2 := (gnomonicChart A2 hA2).source
  let H3 := (gnomonicChart A3 hA3).source
  let H4 := (gnomonicChart A4 hA4).source
  let H5 := (gnomonicChart A5 hA5).source
  have hcov : (Set.univ : Set S2) = ((((H0 ∪ H2) ∪ H1) ∪ H3) ∪ H4) ∪ H5 := by
    ext v
    simp only [mem_univ, mem_union, true_iff]
    by_cases h0 : 0 < v.1 0
    · left; left; left; left; left; simpa [H0, gnomonicChart, A0] using h0
    · by_cases h0' : v.1 0 < 0
      · left; left; left; right
        change 0 < (A1ᵀ *ᵥ v.1) 0
        simp only [A1, Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mulVec,
          Matrix.one_mulVec, Pi.neg_apply]
        linarith
      · have hv0 : v.1 0 = 0 := le_antisymm (not_lt.mp h0) (not_lt.mp h0')
        by_cases h1 : 0 < v.1 1
        · left; left; left; left; right
          change 0 < (A2ᵀ *ᵥ v.1) 0
          simpa [A2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h1
        · by_cases h1' : v.1 1 < 0
          · left; left; right
            change 0 < (A3ᵀ *ᵥ v.1) 0
            simp only [A3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, zero_mul, neg_mul, one_mul, zero_add, add_zero]
            linarith
          · have hv1 : v.1 1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h1')
            have hv2 : v.1 2 ^ 2 = 1 := by nlinarith [v.2]
            rcases lt_or_gt_of_ne (show v.1 2 ≠ 0 by intro h; rw [h] at hv2; norm_num at hv2) with h2' | h2
            · right
              change 0 < (A5ᵀ *ᵥ v.1) 0
              simp only [A5, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.tail_cons, Matrix.head_cons, zero_mul, neg_mul, one_mul, zero_add, add_zero]
              linarith
            · left; right
              change 0 < (A4ᵀ *ᵥ v.1) 0
              simpa [A4, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h2
  rw [hcov]
  have hs2 : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 + 0 ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpos2 : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  let p02 : S2 := ⟨![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0], hs2⟩
  let p12 : S2 := ⟨![-(1 / Real.sqrt 2), 1 / Real.sqrt 2, 0], by simpa using hs2⟩
  let p03 : S2 := ⟨![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0], by simpa using hs2⟩
  let p04 : S2 := ⟨![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linarith [hs2]⟩
  let p05 : S2 := ⟨![1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2)], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, neg_sq]
    linarith [hs2]⟩
  have h02 : IsConnected (H0 ∪ H2) :=
    isConnected_union_of_mem (isConnected_gnomonic_source A0 hA0)
      (isConnected_gnomonic_source A2 hA2) (x := p02)
      (by change 0 < (A0ᵀ *ᵥ p02.1) 0; simp [A0, p02])
      (by change 0 < (A2ᵀ *ᵥ p02.1) 0; simp [A2, p02, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have h021 : IsConnected ((H0 ∪ H2) ∪ H1) :=
    isConnected_union_of_mem h02 (isConnected_gnomonic_source A1 hA1) (x := p12)
      (Or.inr (by change 0 < (A2ᵀ *ᵥ p12.1) 0; simp [A2, p12, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (by
        change 0 < (A1ᵀ *ᵥ p12.1) 0
        simp [A1, p12, Matrix.neg_mulVec, Matrix.one_mulVec])
  have h0213 : IsConnected (((H0 ∪ H2) ∪ H1) ∪ H3) :=
    isConnected_union_of_mem h021 (isConnected_gnomonic_source A3 hA3) (x := p03)
      (Or.inl (Or.inl (by change 0 < (A0ᵀ *ᵥ p03.1) 0; simp [A0, p03])))
      (by
        change 0 < (A3ᵀ *ᵥ p03.1) 0
        simp [A3, p03, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have h02134 : IsConnected ((((H0 ∪ H2) ∪ H1) ∪ H3) ∪ H4) :=
    isConnected_union_of_mem h0213 (isConnected_gnomonic_source A4 hA4) (x := p04)
      (Or.inl (Or.inl (Or.inl (by change 0 < (A0ᵀ *ᵥ p04.1) 0; simp [A0, p04]))))
      (by
        change 0 < (A4ᵀ *ᵥ p04.1) 0
        simp [A4, p04, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  exact isConnected_union_of_mem h02134 (isConnected_gnomonic_source A5 hA5) (x := p05)
    (Or.inl (Or.inl (Or.inl (Or.inl (by change 0 < (A0ᵀ *ᵥ p05.1) 0; simp [A0, p05])))))
    (by
      change 0 < (A5ᵀ *ᵥ p05.1) 0
      simp [A5, p05, Matrix.mulVec, dotProduct, Fin.sum_univ_three])

theorem s2_projective : Projective S2 := by
  refine ⟨Subtype.val, fun x => ?_⟩
  refine ⟨chartAt Plane x, orthoFrame x, IsManifold.subset_maximalAtlas (chart_mem_atlas Plane x),
    mem_chart_source Plane x, ?_, orthoFrame_orth x, ?_⟩
  · change (((orthoFrame x)ᵀ *ᵥ x.1) 1 / ((orthoFrame x)ᵀ *ᵥ x.1) 0,
      ((orthoFrame x)ᵀ *ᵥ x.1) 2 / ((orthoFrame x)ᵀ *ᵥ x.1) 0) = (0, 0)
    rw [orthoFrame_transpose_mulVec x]
    simp
  · refine Filter.Eventually.of_forall fun z => ?_
    refine ⟨(Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹,
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne', rfl⟩

theorem s2_model : Model S2 := Model.line s2_projective

theorem s2_free_embedding : ∃ f : S2 → V, FreeEmbedding f := model_embedding s2_model

/-- Reflection across the `z = 0` plane on `S2`. -/
def s2FlipFun (v : S2) : S2 :=
  ⟨![v.1 0, v.1 1, -(v.1 2)], by simpa using v.2⟩

lemma s2FlipFun_invol (v : S2) : s2FlipFun (s2FlipFun v) = v := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [s2FlipFun]

lemma s2FlipFun_continuous : Continuous s2FlipFun := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact s2_continuous_coord 0
  · exact s2_continuous_coord 1
  · exact (s2_continuous_coord 2).neg

lemma s2FlipFun_contMDiff : ContMDiff I I ∞ s2FlipFun := by
  intro x
  let A := orthoFrame x
  let B := orthoFrame (s2FlipFun x)
  let J : Mat3 := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
  have hJ : ∀ v : Vec3, J *ᵥ v = ![v 0, v 1, -v 2] := fun v => by
    ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [contMDiffAt_iff]
  refine ⟨s2FlipFun_continuous.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, range_id]
  let M : Mat3 := Bᵀ * (J * A)
  let U : Set Plane := {z : Plane | (M *ᵥ dir z) 0 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (contDiff_mulVec_dir M 0).continuous
  have hmul (z : Plane) (i : Fin 3) :
      (Bᵀ *ᵥ (s2FlipFun ((chartAt Plane x).symm z)).1) i =
        (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ * (M *ᵥ dir z) i := by
    have hstep : (s2FlipFun ((chartAt Plane x).symm z)).1 =
        J *ᵥ ((Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ • (A *ᵥ dir z)) := by
      rw [hJ]; rfl
    rw [hstep, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rfl
  have hxU : chartAt Plane x x ∈ U := by
    have h0 : s2FlipFun ((chartAt Plane x).symm (chartAt Plane x x)) = s2FlipFun x := by
      rw [(chartAt Plane x).left_inv (mem_chart_source Plane x)]
    have hm0 := hmul (chartAt Plane x x) 0
    rw [h0] at hm0
    have h1 : (Bᵀ *ᵥ (s2FlipFun x).1) 0 = 1 := by
      rw [orthoFrame_transpose_mulVec (s2FlipFun x)]; rfl
    rw [h1] at hm0
    intro hz
    rw [hz, mul_zero] at hm0
    norm_num at hm0
  have hcd : ContDiffAt ℝ ∞
      (fun z : Plane => ((M *ᵥ dir z) 1 / (M *ᵥ dir z) 0,
        (M *ᵥ dir z) 2 / (M *ᵥ dir z) 0)) (chartAt Plane x x) :=
    (contDiffOn_gnomonic_transition M U (fun _ hz => hz)).contDiffAt (hU_open.mem_nhds hxU)
  have heq_at (z : Plane) :
      chartAt Plane (s2FlipFun x) (s2FlipFun ((chartAt Plane x).symm z)) =
        ((M *ᵥ dir z) 1 / (M *ᵥ dir z) 0, (M *ᵥ dir z) 2 / (M *ᵥ dir z) 0) := by
    have hrne : (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ ≠ 0 :=
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    change ((Bᵀ *ᵥ (s2FlipFun ((chartAt Plane x).symm z)).1) 1 /
        (Bᵀ *ᵥ (s2FlipFun ((chartAt Plane x).symm z)).1) 0,
      (Bᵀ *ᵥ (s2FlipFun ((chartAt Plane x).symm z)).1) 2 /
        (Bᵀ *ᵥ (s2FlipFun ((chartAt Plane x).symm z)).1) 0) = _
    rw [hmul z 0, hmul z 1, hmul z 2, mul_div_mul_left _ _ hrne, mul_div_mul_left _ _ hrne]
  exact hcd.contDiffWithinAt.congr (fun z _ => heq_at z) (heq_at _)

def s2Flip : SmoothDiffeo S2 S2 where
  toEquiv := ⟨s2FlipFun, s2FlipFun, s2FlipFun_invol, s2FlipFun_invol⟩
  smooth_toFun := s2FlipFun_contMDiff
  smooth_invFun := s2FlipFun_contMDiff

instance : HasFlip S2 := by
  refine ⟨⟨s2Flip, ⟨gnomonicChart 1 (by simp),
    IsManifold.subset_maximalAtlas ⟨1, by simp, rfl⟩, (0, 0), trivial⟩,
    Filter.Eventually.of_forall fun z => ?_⟩⟩
  apply Subtype.ext
  ext i
  change (s2FlipFun (gnomonicInv 1 (by simp) ((0 : Plane) + z))).1 i =
    (gnomonicInv 1 (by simp) ((0 : Plane) + (z.1, -z.2))).1 i
  fin_cases i <;> simp [s2FlipFun, gnomonicInv, dir]

/-! ### 2. Concrete Real Projective Plane `RP2` -/

def negS2 (v : S2) : S2 := ⟨-v.1, by simpa using v.2⟩

lemma negS2_negS2 (v : S2) : negS2 (negS2 v) = v := Subtype.ext (neg_neg v.1)

def antipodalSetoid : Setoid S2 where
  r v w := v = w ∨ v = negS2 w
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro v w (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (negS2_negS2 _).symm
      trans := by
        rintro u v w (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (negS2_negS2 _) }

/-- The concrete real projective plane `ℝP² = S² / {±1}`. -/
def RP2 : Type := Quotient antipodalSetoid

instance : TopologicalSpace RP2 := inferInstanceAs (TopologicalSpace (Quotient antipodalSetoid))

def rp2Mk (v : S2) : RP2 := Quotient.mk antipodalSetoid v

lemma rp2Mk_surjective : Function.Surjective rp2Mk := Quotient.mk_surjective
lemma rp2Mk_continuous : Continuous rp2Mk := continuous_quotient_mk'

lemma rp2_isOpen_iff (U : Set RP2) : IsOpen U ↔ IsOpen (rp2Mk ⁻¹' U) :=
  isOpen_coinduced

instance : Nonempty RP2 := ⟨rp2Mk s2Base⟩

instance : CompactSpace RP2 := by
  rw [← isCompact_univ_iff, ← rp2Mk_surjective.range_eq, ← image_univ]
  exact isCompact_univ.image rp2Mk_continuous

instance : ConnectedSpace RP2 := by
  rw [connectedSpace_iff_univ, ← rp2Mk_surjective.range_eq]
  exact isConnected_range rp2Mk_continuous

/-- Veronese embedding `⟦v⟧ ↦ v vᵀ` into `Mat3`, proving `T2Space RP2`. -/
def rp2Veronese : RP2 → Mat3 :=
  Quotient.lift (fun v : S2 => Matrix.vecMulVec v.1 v.1) (by
    rintro v w (rfl | rfl)
    · rfl
    · ext i j; simp [negS2, Matrix.vecMulVec])

lemma rp2Veronese_continuous : Continuous rp2Veronese := by
  refine continuous_quot_lift _ ?_
  refine continuous_matrix fun i j => (s2_continuous_coord i).mul (s2_continuous_coord j)

lemma rp2Veronese_injective : Function.Injective rp2Veronese := by
  intro p q hpq
  refine Quotient.inductionOn₂ p q (fun v w h => ?_) hpq
  change Matrix.vecMulVec v.1 v.1 = Matrix.vecMulVec w.1 w.1 at h
  have hv1 : v.1 ⬝ᵥ v.1 = 1 := by simpa [dotProduct_three, sq] using v.2
  have hw1 : w.1 ⬝ᵥ w.1 = 1 := by simpa [dotProduct_three, sq] using w.2
  have hmul := congrArg (fun M : Mat3 => M *ᵥ v.1) h
  have hleft : Matrix.vecMulVec v.1 v.1 *ᵥ v.1 = v.1 := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
    have : v.1 i * v.1 0 * v.1 0 + v.1 i * v.1 1 * v.1 1 + v.1 i * v.1 2 * v.1 2 =
        v.1 i * (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) := by ring
    rw [this, v.2, mul_one]
  have hright : Matrix.vecMulVec w.1 w.1 *ᵥ v.1 = (w.1 ⬝ᵥ v.1) • w.1 := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hleft, hright] at hmul
  have hsq : (w.1 ⬝ᵥ v.1) ^ 2 = 1 := by
    have hdot : v.1 ⬝ᵥ v.1 = ((w.1 ⬝ᵥ v.1) • w.1) ⬝ᵥ ((w.1 ⬝ᵥ v.1) • w.1) := by
      rw [← hmul]
    rw [hv1, smul_dotProduct, dotProduct_smul, hw1, smul_eq_mul, smul_eq_mul, mul_one] at hdot
    nlinarith
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · apply Quotient.sound
    left
    apply Subtype.ext
    simpa [hpos] using hmul
  · apply Quotient.sound
    right
    apply Subtype.ext
    simpa [hneg, negS2] using hmul

instance : T2Space RP2 :=
  T2Space.of_injective_continuous rp2Veronese_injective rp2Veronese_continuous

/-- Projective chart on `RP2` associated to an orthogonal matrix `A`. -/
def rp2ChartToFun (A : Mat3) : RP2 → Plane :=
  Quotient.lift (fun v : S2 => ((Aᵀ *ᵥ v.1) 1 / (Aᵀ *ᵥ v.1) 0, (Aᵀ *ᵥ v.1) 2 / (Aᵀ *ᵥ v.1) 0)) (by
    rintro v w (rfl | rfl)
    · rfl
    · have hneg (i : Fin 3) : (Aᵀ *ᵥ (negS2 w).1) i = -((Aᵀ *ᵥ w.1) i) := by
        change (Aᵀ *ᵥ (-w.1)) i = -((Aᵀ *ᵥ w.1) i)
        rw [Matrix.mulVec_neg]; rfl
      ext <;> simp [hneg, neg_div_neg_eq])

def rp2ChartSource (A : Mat3) : Set RP2 :=
  {p : RP2 | Quotient.lift (fun v : S2 => (Aᵀ *ᵥ v.1) 0 ≠ 0) (by
    rintro v w (rfl | rfl)
    · rfl
    · apply propext
      change (Aᵀ *ᵥ (-w.1)) 0 ≠ 0 ↔ (Aᵀ *ᵥ w.1) 0 ≠ 0
      rw [Matrix.mulVec_neg, Pi.neg_apply, neg_ne_zero]) p}

lemma isOpen_rp2ChartSource (A : Mat3) : IsOpen (rp2ChartSource A) := by
  rw [rp2_isOpen_iff]
  exact isOpen_ne.preimage (s2_continuous_mulVec A 0)

def rp2Chart (A : Mat3) (hA : Aᵀ * A = 1) : Chart RP2 where
  toFun := rp2ChartToFun A
  invFun z := rp2Mk (gnomonicInv A hA z)
  source := rp2ChartSource A
  target := Set.univ
  map_source' _ _ := trivial
  map_target' z _ := by
    change (Aᵀ *ᵥ (gnomonicInv A hA z).1) 0 ≠ 0
    exact ne_of_gt ((gnomonicChart A hA).map_target trivial)
  left_inv' p hp := by
    obtain ⟨v, rfl⟩ := rp2Mk_surjective p
    change (Aᵀ *ᵥ v.1) 0 ≠ 0 at hp
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hv' : 0 < (Aᵀ *ᵥ (negS2 v).1) 0 := by
        change 0 < (Aᵀ *ᵥ (-v.1)) 0
        rw [Matrix.mulVec_neg, Pi.neg_apply]
        linarith
      have heq : rp2Mk v = rp2Mk (negS2 v) := Quotient.sound (Or.inr (negS2_negS2 v).symm)
      rw [heq]
      change rp2Mk ((gnomonicChart A hA).symm ((gnomonicChart A hA) (negS2 v))) = rp2Mk (negS2 v)
      rw [(gnomonicChart A hA).left_inv hv']
    · change rp2Mk ((gnomonicChart A hA).symm ((gnomonicChart A hA) v)) = rp2Mk v
      rw [(gnomonicChart A hA).left_inv hgt]
  right_inv' z _ := (gnomonicChart A hA).right_inv trivial
  open_source := isOpen_rp2ChartSource A
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpen_rp2ChartSource A)]
    intro W hW
    rw [rp2_isOpen_iff]
    have hopen0 : IsOpen {v : S2 | (Aᵀ *ᵥ v.1) 0 ≠ 0} :=
      isOpen_ne.preimage (s2_continuous_mulVec A 0)
    have hcontOn : ContinuousOn
        (fun v : S2 => ((Aᵀ *ᵥ v.1) 1 / (Aᵀ *ᵥ v.1) 0, (Aᵀ *ᵥ v.1) 2 / (Aᵀ *ᵥ v.1) 0))
        {v : S2 | (Aᵀ *ᵥ v.1) 0 ≠ 0} :=
      ((s2_continuous_mulVec A 1).continuousOn.div (s2_continuous_mulVec A 0).continuousOn
        (fun _ hv => hv)).prodMk
        ((s2_continuous_mulVec A 2).continuousOn.div (s2_continuous_mulVec A 0).continuousOn
          (fun _ hv => hv))
    exact (continuousOn_open_iff hopen0).mp hcontOn W hW
  continuousOn_invFun :=
    (rp2Mk_continuous.comp (continuousOn_univ.mp (gnomonicChart A hA).continuousOn_invFun)).continuousOn

instance : ChartedSpace Plane RP2 where
  atlas := {e | ∃ (A : Mat3) (hA : Aᵀ * A = 1), e = rp2Chart A hA}
  chartAt p := rp2Chart (orthoFrame (Quotient.out p)) (orthoFrame_orth (Quotient.out p))
  mem_chart_source p := by
    set v := Quotient.out p
    have hp : rp2Mk v = p := Quotient.out_eq p
    change p ∈ rp2ChartSource (orthoFrame v)
    rw [← hp]
    change ((orthoFrame v)ᵀ *ᵥ v.1) 0 ≠ 0
    rw [orthoFrame_transpose_mulVec v]
    norm_num
  chart_mem_atlas p := ⟨orthoFrame (Quotient.out p), orthoFrame_orth (Quotient.out p), rfl⟩

instance : IsManifold I ∞ RP2 := by
  refine isManifold_of_contDiffOn I ∞ RP2 ?_
  rintro e₁ e₂ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id_eq, range_id,
    inter_univ, Function.comp_id, Function.id_comp]
  have hne : ∀ z ∈ ((rp2Chart A hA).symm ≫ₕ rp2Chart B hB).source,
      ((Bᵀ * A) *ᵥ dir z) 0 ≠ 0 := by
    intro z hz
    have hne0 : (Bᵀ *ᵥ (gnomonicInv A hA z).1) 0 ≠ 0 := hz.2
    have hmul : (Bᵀ *ᵥ (gnomonicInv A hA z).1) 0 =
        (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ * ((Bᵀ * A) *ᵥ dir z) 0 := by
      change (Bᵀ *ᵥ ((Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ • (A *ᵥ dir z))) 0 = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      rfl
    rw [hmul] at hne0
    exact right_ne_zero_of_mul hne0
  refine (contDiffOn_gnomonic_transition (Bᵀ * A) _ hne).congr fun z _ => ?_
  have hrne : (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ ≠ 0 :=
    (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  have hmul (i : Fin 3) : (Bᵀ *ᵥ (gnomonicInv A hA z).1) i =
      (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ * ((Bᵀ * A) *ᵥ dir z) i := by
    change (Bᵀ *ᵥ ((Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ • (A *ᵥ dir z))) i = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rfl
  change ((Bᵀ *ᵥ (gnomonicInv A hA z).1) 1 / (Bᵀ *ᵥ (gnomonicInv A hA z).1) 0,
    (Bᵀ *ᵥ (gnomonicInv A hA z).1) 2 / (Bᵀ *ᵥ (gnomonicInv A hA z).1) 0) = _
  rw [hmul 0, hmul 1, hmul 2, mul_div_mul_left _ _ hrne, mul_div_mul_left _ _ hrne]

theorem rp2_projective : Projective RP2 := by
  refine ⟨fun p => (Quotient.out p).1, fun x => ?_⟩
  refine ⟨chartAt Plane x, orthoFrame (Quotient.out x),
    IsManifold.subset_maximalAtlas (chart_mem_atlas Plane x), mem_chart_source Plane x, ?_,
    orthoFrame_orth (Quotient.out x), ?_⟩
  · set v := Quotient.out x
    have hx : rp2Mk v = x := Quotient.out_eq x
    change rp2ChartToFun (orthoFrame v) x = (0, 0)
    rw [← hx]
    change (((orthoFrame v)ᵀ *ᵥ v.1) 1 / ((orthoFrame v)ᵀ *ᵥ v.1) 0,
      ((orthoFrame v)ᵀ *ᵥ v.1) 2 / ((orthoFrame v)ᵀ *ᵥ v.1) 0) = (0, 0)
    rw [orthoFrame_transpose_mulVec v]
    simp
  · refine Filter.Eventually.of_forall fun z => ?_
    set u := gnomonicInv (orthoFrame (Quotient.out x)) (orthoFrame_orth (Quotient.out x)) z
    have hrel : antipodalSetoid.r (Quotient.out (rp2Mk u)) u :=
      Quotient.exact (Quotient.out_eq (rp2Mk u))
    have hrne : (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ ≠ 0 :=
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    rcases hrel with hpos | hneg
    · refine ⟨(Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹, hrne, ?_⟩
      change (Quotient.out (rp2Mk u)).1 = u.1
      rw [hpos]
    · refine ⟨-((Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹), neg_ne_zero.mpr hrne, ?_⟩
      change (Quotient.out (rp2Mk u)).1 = _
      rw [hneg]
      change -(u.1) = _
      simp [u, gnomonicInv, neg_smul]

theorem rp2_model : Model RP2 := Model.line rp2_projective

theorem rp2_free_embedding : ∃ f : RP2 → V, FreeEmbedding f := model_embedding rp2_model

/-- Reflection on `RP2` induced by `s2FlipFun`. -/
def rp2FlipFun : RP2 → RP2 :=
  Quotient.lift (fun v : S2 => rp2Mk (s2FlipFun v)) (by
    rintro v w (rfl | rfl)
    · rfl
    · apply Quotient.sound
      right
      apply Subtype.ext; ext i; fin_cases i <;> simp [s2FlipFun, negS2])

lemma rp2FlipFun_invol (p : RP2) : rp2FlipFun (rp2FlipFun p) = p :=
  Quotient.inductionOn p fun v => by
    change rp2Mk (s2FlipFun (s2FlipFun v)) = rp2Mk v
    rw [s2FlipFun_invol]

lemma rp2FlipFun_continuous : Continuous rp2FlipFun :=
  continuous_quot_lift _ (rp2Mk_continuous.comp s2FlipFun_continuous)

lemma rp2FlipFun_contMDiff : ContMDiff I I ∞ rp2FlipFun := by
  intro x
  let A := orthoFrame (Quotient.out x)
  have hA := orthoFrame_orth (Quotient.out x)
  let B := orthoFrame (Quotient.out (rp2FlipFun x))
  let J : Mat3 := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
  have hJ : ∀ v : Vec3, J *ᵥ v = ![v 0, v 1, -v 2] := fun v => by
    ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [contMDiffAt_iff]
  refine ⟨rp2FlipFun_continuous.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, range_id]
  let M : Mat3 := Bᵀ * (J * A)
  let U : Set Plane := {z : Plane | (M *ᵥ dir z) 0 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (contDiff_mulVec_dir M 0).continuous
  have hmul (z : Plane) (i : Fin 3) :
      (Bᵀ *ᵥ (s2FlipFun (gnomonicInv A hA z)).1) i =
        (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ * (M *ᵥ dir z) i := by
    have hstep : (s2FlipFun (gnomonicInv A hA z)).1 =
        J *ᵥ ((Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ • (A *ᵥ dir z)) := by
      rw [hJ]; rfl
    rw [hstep, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rfl
  have hxU : chartAt Plane x x ∈ U := by
    have hmem : rp2FlipFun ((chartAt Plane x).symm (chartAt Plane x x)) ∈
        (chartAt Plane (rp2FlipFun x)).source := by
      rw [(chartAt Plane x).left_inv (mem_chart_source Plane x)]
      exact mem_chart_source Plane (rp2FlipFun x)
    change (Bᵀ *ᵥ (s2FlipFun (gnomonicInv A hA (chartAt Plane x x))).1) 0 ≠ 0 at hmem
    rw [hmul (chartAt Plane x x) 0] at hmem
    exact right_ne_zero_of_mul hmem
  have hcd : ContDiffAt ℝ ∞
      (fun z : Plane => ((M *ᵥ dir z) 1 / (M *ᵥ dir z) 0,
        (M *ᵥ dir z) 2 / (M *ᵥ dir z) 0)) (chartAt Plane x x) :=
    (contDiffOn_gnomonic_transition M U (fun _ hz => hz)).contDiffAt (hU_open.mem_nhds hxU)
  have heq_at (z : Plane) :
      chartAt Plane (rp2FlipFun x) (rp2FlipFun ((chartAt Plane x).symm z)) =
        ((M *ᵥ dir z) 1 / (M *ᵥ dir z) 0, (M *ᵥ dir z) 2 / (M *ᵥ dir z) 0) := by
    have hrne : (Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))⁻¹ ≠ 0 :=
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    change ((Bᵀ *ᵥ (s2FlipFun (gnomonicInv A hA z)).1) 1 /
        (Bᵀ *ᵥ (s2FlipFun (gnomonicInv A hA z)).1) 0,
      (Bᵀ *ᵥ (s2FlipFun (gnomonicInv A hA z)).1) 2 /
        (Bᵀ *ᵥ (s2FlipFun (gnomonicInv A hA z)).1) 0) = _
    rw [hmul z 0, hmul z 1, hmul z 2, mul_div_mul_left _ _ hrne, mul_div_mul_left _ _ hrne]
  exact hcd.contDiffWithinAt.congr (fun z _ => heq_at z) (heq_at _)

def rp2Flip : SmoothDiffeo RP2 RP2 where
  toEquiv := ⟨rp2FlipFun, rp2FlipFun, rp2FlipFun_invol, rp2FlipFun_invol⟩
  smooth_toFun := rp2FlipFun_contMDiff
  smooth_invFun := rp2FlipFun_contMDiff

instance : HasFlip RP2 := by
  refine ⟨⟨rp2Flip, ⟨rp2Chart 1 (by simp),
    IsManifold.subset_maximalAtlas (⟨1, by simp, rfl⟩ : rp2Chart 1 (by simp) ∈ atlas Plane RP2),
    (0, 0), trivial⟩, Filter.Eventually.of_forall fun z => ?_⟩⟩
  change rp2Mk (s2FlipFun (gnomonicInv 1 (by simp) ((0 : Plane) + z))) =
    rp2Mk (gnomonicInv 1 (by simp) ((0 : Plane) + (z.1, -z.2)))
  congr 1
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [s2FlipFun, gnomonicInv, dir]

/-! ### 3. Concrete 2-Torus `T2` -/

def torusSetoid : Setoid Plane where
  r z w := ∃ k m : ℤ, w = (z.1 + 2 * π * k, z.2 + 2 * π * m)
  iseqv :=
    { refl := fun z => ⟨0, 0, by simp⟩
      symm := by
        rintro z w ⟨k, m, rfl⟩
        exact ⟨-k, -m, by ext <;> simp⟩
      trans := by
        rintro a b c ⟨k₁, m₁, rfl⟩ ⟨k₂, m₂, rfl⟩
        refine ⟨k₁ + k₂, m₁ + m₂, ?_⟩
        ext <;> simp only [Int.cast_add] <;> ring }

/-- The concrete 2-torus `ℝ² / (2πℤ)²`. -/
def T2 : Type := Quotient torusSetoid

instance : TopologicalSpace T2 := inferInstanceAs (TopologicalSpace (Quotient torusSetoid))

def t2Mk (z : Plane) : T2 := Quotient.mk torusSetoid z

lemma t2Mk_surjective : Function.Surjective t2Mk := Quotient.mk_surjective
lemma t2Mk_continuous : Continuous t2Mk := continuous_quotient_mk'

lemma t2_isOpen_iff (U : Set T2) : IsOpen U ↔ IsOpen (t2Mk ⁻¹' U) :=
  isOpen_coinduced

instance : Nonempty T2 := ⟨t2Mk (0, 0)⟩

instance : ConnectedSpace T2 := by
  rw [connectedSpace_iff_univ, ← t2Mk_surjective.range_eq]
  exact isConnected_range t2Mk_continuous

instance : CompactSpace T2 := by
  let K : Set Plane := Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcov : t2Mk '' K = Set.univ := by
    ext p
    simp only [mem_image, mem_univ, iff_true]
    refine Quotient.inductionOn p fun z => ?_
    have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
    let k : ℤ := ⌊z.1 / (2 * π)⌋
    let m : ℤ := ⌊z.2 / (2 * π)⌋
    refine ⟨(z.1 - 2 * π * k, z.2 - 2 * π * m), ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have hk : (k : ℝ) ≤ z.1 / (2 * π) := Int.floor_le _
        have := (le_div_iff₀ h2pi).mp hk
        linarith
      · have hk : z.1 / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have := (div_lt_iff₀ h2pi).mp hk
        linarith
      · have hm : (m : ℝ) ≤ z.2 / (2 * π) := Int.floor_le _
        have := (le_div_iff₀ h2pi).mp hm
        linarith
      · have hm : z.2 / (2 * π) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have := (div_lt_iff₀ h2pi).mp hm
        linarith
    · apply Quotient.sound
      exact ⟨k, m, by ext <;> simp⟩
  rw [← isCompact_univ_iff, ← hcov]
  exact hK.image t2Mk_continuous

/-- Standard embedding of `T2` into `(ℝ × ℝ) × (ℝ × ℝ)` via `(cos, sin)`, proving `T2Space T2`. -/
def t2Embed4 : T2 → (ℝ × ℝ) × (ℝ × ℝ) :=
  Quotient.lift (fun z : Plane => ((cos z.1, sin z.1), (cos z.2, sin z.2))) (by
    rintro z w ⟨k, m, rfl⟩
    have hcos (x : ℝ) (n : ℤ) : cos (x + 2 * π * n) = cos x := by
      simp [mul_comm (2 * π) (n : ℝ)]
    have hsin (x : ℝ) (n : ℤ) : sin (x + 2 * π * n) = sin x := by
      simp [mul_comm (2 * π) (n : ℝ)]
    simp [hcos, hsin])

lemma t2Embed4_continuous : Continuous t2Embed4 :=
  continuous_quot_lift _ (by fun_prop)

lemma trig_eq_exists_int {x y : ℝ} (hc : cos x = cos y) (hs : sin x = sin y) :
    ∃ k : ℤ, y = x + 2 * π * k := by
  have h1 : cos (y - x) = 1 := by
    rw [Real.cos_sub, ← hc, ← hs]
    have := Real.cos_sq_add_sin_sq x
    nlinarith
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (y - x)).mp h1
  exact ⟨k, by linarith⟩

lemma t2Embed4_injective : Function.Injective t2Embed4 := by
  intro p q hpq
  refine Quotient.inductionOn₂ p q (fun z w h => ?_) hpq
  have h1 : cos z.1 = cos w.1 := congrArg (fun t => t.1.1) h
  have h2 : sin z.1 = sin w.1 := congrArg (fun t => t.1.2) h
  have h3 : cos z.2 = cos w.2 := congrArg (fun t => t.2.1) h
  have h4 : sin z.2 = sin w.2 := congrArg (fun t => t.2.2) h
  obtain ⟨k, hk⟩ := trig_eq_exists_int h1 h2
  obtain ⟨m, hm⟩ := trig_eq_exists_int h3 h4
  exact Quotient.sound ⟨k, m, Prod.ext hk hm⟩

instance : T2Space T2 :=
  T2Space.of_injective_continuous t2Embed4_injective t2Embed4_continuous

lemma t2Mk_isOpenMap : IsOpenMap t2Mk := by
  intro U hU
  rw [t2_isOpen_iff]
  have hpre : t2Mk ⁻¹' (t2Mk '' U) =
      ⋃ (k : ℤ) (m : ℤ), (fun z : Plane => (z.1 + 2 * π * k, z.2 + 2 * π * m)) ⁻¹' U := by
    ext z
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨w, hwU, hrel⟩
      obtain ⟨k, m, hw⟩ := Quotient.exact hrel
      refine ⟨-k, -m, ?_⟩
      have heq : (z.1 + 2 * π * ((-k : ℤ) : ℝ), z.2 + 2 * π * ((-m : ℤ) : ℝ)) = w := by
        have h1 : z.1 = w.1 + 2 * π * k := congrArg Prod.fst hw
        have h2 : z.2 = w.2 + 2 * π * m := congrArg Prod.snd hw
        ext <;> simp only [Int.cast_neg] <;> linarith
      rwa [heq]
    · rintro ⟨k, m, hz⟩
      refine ⟨(z.1 + 2 * π * k, z.2 + 2 * π * m), hz, Quotient.sound ⟨-k, -m, ?_⟩⟩
      ext <;> simp only [Int.cast_neg] <;> ring
  rw [hpre]
  exact isOpen_iUnion fun k => isOpen_iUnion fun m => hU.preimage (by fun_prop)

def torusBox (a : Plane) : Set Plane :=
  Ioo (a.1 - π) (a.1 + π) ×ˢ Ioo (a.2 - π) (a.2 + π)

lemma mem_torusBox_self (a : Plane) : a ∈ torusBox a :=
  ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
   ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

lemma isOpen_torusBox (a : Plane) : IsOpen (torusBox a) :=
  isOpen_Ioo.prod isOpen_Ioo

lemma t2Mk_injOn_torusBox (a : Plane) : Set.InjOn t2Mk (torusBox a) := by
  intro z hz w hw hzw
  obtain ⟨k, m, heq⟩ := Quotient.exact hzw
  have hpi : 0 < π := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : w.1 = z.1 + 2 * π * k := congrArg Prod.fst heq
    have hlt : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
    have hk_lt : |k| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp hk_lt
  have hm0 : m = 0 := by
    have h2 : w.2 = z.2 + 2 * π * m := congrArg Prod.snd heq
    have hlt : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
    have hm_lt : |m| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp hm_lt
  rw [heq, hk0, hm0]
  simp

section TorusChart
open Classical
/-- Local translation chart on `T2` centered at `a : Plane`. -/
def torusChart (a : Plane) : Chart T2 where
  toFun p := if hp : p ∈ t2Mk '' torusBox a then Classical.choose hp else a
  invFun := t2Mk
  source := t2Mk '' torusBox a
  target := torusBox a
  map_source' p hp := by
    simp only [hp, ↓reduceDIte]
    exact (Classical.choose_spec hp).1
  map_target' z hz := ⟨z, hz, rfl⟩
  left_inv' p hp := by
    simp only [hp, ↓reduceDIte]
    exact (Classical.choose_spec hp).2
  right_inv' z hz := by
    have hmem : t2Mk z ∈ t2Mk '' torusBox a := ⟨z, hz, rfl⟩
    simp only [hmem, ↓reduceDIte]
    exact t2Mk_injOn_torusBox a (Classical.choose_spec hmem).1 hz (Classical.choose_spec hmem).2
  open_source := t2Mk_isOpenMap _ (isOpen_torusBox a)
  open_target := isOpen_torusBox a
  continuousOn_toFun := by
    rw [continuousOn_open_iff (t2Mk_isOpenMap _ (isOpen_torusBox a))]
    intro W hW
    have heq : (t2Mk '' torusBox a) ∩
        (fun p => if hp : p ∈ t2Mk '' torusBox a then Classical.choose hp else a) ⁻¹' W =
        t2Mk '' (torusBox a ∩ W) := by
      ext p
      constructor
      · rintro ⟨hp, hW'⟩
        simp only [mem_preimage, hp, ↓reduceDIte] at hW'
        exact ⟨Classical.choose hp, ⟨(Classical.choose_spec hp).1, hW'⟩, (Classical.choose_spec hp).2⟩
      · rintro ⟨z, ⟨hzB, hzW⟩, rfl⟩
        have hmem : t2Mk z ∈ t2Mk '' torusBox a := ⟨z, hzB, rfl⟩
        refine ⟨hmem, ?_⟩
        simp only [mem_preimage, hmem, ↓reduceDIte]
        have hch : Classical.choose hmem = z :=
          t2Mk_injOn_torusBox a (Classical.choose_spec hmem).1 hzB (Classical.choose_spec hmem).2
        rwa [hch]
    rw [heq]
    exact t2Mk_isOpenMap _ ((isOpen_torusBox a).inter hW)
  continuousOn_invFun := t2Mk_continuous.continuousOn
end TorusChart

instance : ChartedSpace Plane T2 where
  atlas := Set.range torusChart
  chartAt p := torusChart (Quotient.out p)
  mem_chart_source p := ⟨Quotient.out p, mem_torusBox_self _, Quotient.out_eq p⟩
  chart_mem_atlas p := ⟨Quotient.out p, rfl⟩

instance : IsManifold I ∞ T2 := by
  refine isManifold_of_contDiffOn I ∞ T2 ?_
  rintro e₁ e₂ ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id_eq, range_id,
    inter_univ, Function.comp_id, Function.id_comp]
  intro z hz
  have hz_in : t2Mk z ∈ (torusChart b).source := hz.2
  set w := torusChart b (t2Mk z)
  have hwB : w ∈ torusBox b := (torusChart b).map_source hz_in
  have hrel : torusSetoid.r z w := Quotient.exact ((torusChart b).left_inv hz_in).symm
  obtain ⟨k, m, hw_eq⟩ := hrel
  let T : Plane → Plane := fun u => (u.1 + 2 * π * k, u.2 + 2 * π * m)
  have hT_cont : Continuous T := by fun_prop
  have hT_smooth : ContDiff ℝ ∞ T := by fun_prop
  have hTz : T z ∈ torusBox b := by simpa [T, ← hw_eq] using hwB
  have hev : ∀ᶠ u in 𝓝 z, torusChart b (t2Mk u) = T u := by
    filter_upwards [(isOpen_torusBox b).preimage hT_cont |>.mem_nhds hTz] with u hu
    have hmk : t2Mk u = t2Mk (T u) := Quotient.sound ⟨k, m, rfl⟩
    rw [hmk]
    exact (torusChart b).right_inv hu
  exact (hT_smooth.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

lemma tor_add_int (z : Plane) (k m : ℤ) :
    tor (z.1 + 2 * π * k, z.2 + 2 * π * m) = tor z := by
  have hx : ∀ (n : ℤ) (a b : ℝ), tor (a + 2 * π * n, b) = tor (a, b) := by
    intro n
    refine Int.induction_on n (fun a b => by simp) ?_ ?_
    · intro n ih a b
      have h1 : tor (a + 2 * π * n, b) = tor (a + 2 * π * n + 2 * π, b) :=
        Quot.sound (r := fun u w : Plane => w = (u.1 + 2 * π, u.2) ∨ w = (u.1, u.2 + 2 * π))
          (Or.inl rfl)
      have h2 : a + 2 * π * ((n : ℤ) + 1 : ℤ) = a + 2 * π * n + 2 * π := by
        push_cast; ring
      rw [h2, ← h1]
      exact ih a b
    · intro n ih a b
      have h1 : tor (a + 2 * π * (-n - 1 : ℤ), b) = tor (a + 2 * π * (-n : ℤ), b) := by
        apply Quot.sound (r := fun u w : Plane => w = (u.1 + 2 * π, u.2) ∨ w = (u.1, u.2 + 2 * π))
        left
        refine Prod.ext ?_ rfl
        simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]; ring
      exact h1.trans (ih a b)
  have hy : ∀ (n : ℤ) (a b : ℝ), tor (a, b + 2 * π * n) = tor (a, b) := by
    intro n
    refine Int.induction_on n (fun a b => by simp) ?_ ?_
    · intro n ih a b
      have h1 : tor (a, b + 2 * π * n) = tor (a, b + 2 * π * n + 2 * π) :=
        Quot.sound (r := fun u w : Plane => w = (u.1 + 2 * π, u.2) ∨ w = (u.1, u.2 + 2 * π))
          (Or.inr rfl)
      have h2 : b + 2 * π * ((n : ℤ) + 1 : ℤ) = b + 2 * π * n + 2 * π := by
        push_cast; ring
      rw [h2, ← h1]
      exact ih a b
    · intro n ih a b
      have h1 : tor (a, b + 2 * π * (-n - 1 : ℤ)) = tor (a, b + 2 * π * (-n : ℤ)) := by
        apply Quot.sound (r := fun u w : Plane => w = (u.1 + 2 * π, u.2) ∨ w = (u.1, u.2 + 2 * π))
        right
        refine Prod.ext rfl ?_
        simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]; ring
      exact h1.trans (ih a b)
  exact (hy m (z.1 + 2 * π * k) z.2).trans (hx k z.1 z.2)

theorem t2_toric : Toric T2 := by
  let q : T2 → Torus := Quotient.lift tor (by
    rintro z w ⟨k, m, rfl⟩
    exact (tor_add_int z k m).symm)
  refine ⟨q, fun x => ⟨chartAt Plane x, IsManifold.subset_maximalAtlas (chart_mem_atlas Plane x),
    mem_chart_source Plane x, Filter.Eventually.of_forall fun _ => rfl⟩⟩

theorem t2_model : Model T2 := Model.torus t2_toric

theorem t2_free_embedding : ∃ f : T2 → V, FreeEmbedding f := model_embedding t2_model

/-- Reflection `(x, y) ↦ (x, -y)` on `T2`. -/
def t2FlipFun : T2 → T2 :=
  Quotient.lift (fun z : Plane => t2Mk (z.1, -z.2)) (by
    rintro z w ⟨k, m, rfl⟩
    apply Quotient.sound
    refine ⟨k, -m, ?_⟩
    ext
    · rfl
    · simp only [Int.cast_neg]; ring)

lemma t2FlipFun_invol (p : T2) : t2FlipFun (t2FlipFun p) = p :=
  Quotient.inductionOn p fun z => by
    change t2Mk (z.1, -(-z.2)) = t2Mk z
    simp

lemma t2FlipFun_continuous : Continuous t2FlipFun :=
  continuous_quot_lift _ (t2Mk_continuous.comp (by fun_prop))

lemma t2FlipFun_contMDiff : ContMDiff I I ∞ t2FlipFun := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨t2FlipFun_continuous.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, range_id]
  set z₀ := chartAt Plane x x
  have hmem : t2FlipFun ((chartAt Plane x).symm z₀) ∈ (chartAt Plane (t2FlipFun x)).source := by
    rw [(chartAt Plane x).left_inv (mem_chart_source Plane x)]
    exact mem_chart_source Plane (t2FlipFun x)
  set b := Quotient.out (t2FlipFun x)
  have hmem' : t2Mk (z₀.1, -z₀.2) ∈ (torusChart b).source := hmem
  set w₀ := torusChart b (t2Mk (z₀.1, -z₀.2))
  have hwB : w₀ ∈ torusBox b := (torusChart b).map_source hmem'
  have hrel : torusSetoid.r (z₀.1, -z₀.2) w₀ :=
    Quotient.exact ((torusChart b).left_inv hmem').symm
  obtain ⟨k, m, hw_eq⟩ := hrel
  let T : Plane → Plane := fun u => (u.1 + 2 * π * k, -u.2 + 2 * π * m)
  have hT_cont : Continuous T := by fun_prop
  have hT_smooth : ContDiff ℝ ∞ T := by fun_prop
  have hTz : T z₀ ∈ torusBox b := by simpa [T, ← hw_eq] using hwB
  have hev : ∀ᶠ u in 𝓝 z₀, chartAt Plane (t2FlipFun x) (t2FlipFun ((chartAt Plane x).symm u)) = T u := by
    filter_upwards [(isOpen_torusBox b).preimage hT_cont |>.mem_nhds hTz] with u hu
    have hmk : t2FlipFun (t2Mk u) = t2Mk (T u) := Quotient.sound ⟨k, m, rfl⟩
    change torusChart b (t2FlipFun (t2Mk u)) = T u
    rw [hmk]
    exact (torusChart b).right_inv hu
  exact (hT_smooth.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

def t2Flip : SmoothDiffeo T2 T2 where
  toEquiv := ⟨t2FlipFun, t2FlipFun, t2FlipFun_invol, t2FlipFun_invol⟩
  smooth_toFun := t2FlipFun_contMDiff
  smooth_invFun := t2FlipFun_contMDiff

instance : HasFlip T2 := by
  refine ⟨⟨t2Flip, ⟨torusChart (0, 0),
    IsManifold.subset_maximalAtlas (⟨(0, 0), rfl⟩ : torusChart (0, 0) ∈ atlas Plane T2),
    (0, 0), mem_torusBox_self _⟩, Filter.Eventually.of_forall fun z => ?_⟩⟩
  change t2Mk (((0 : Plane) + z).1, -((0 : Plane) + z).2) = t2Mk ((0 : Plane) + (z.1, -z.2))
  simp

end Wave3.FreeSurfaces
