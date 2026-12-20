module
public import wave3.free_surfaces.model
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

variable {F G : Plane → V} {x : Plane}

def lin (A : Mat) : V →L[ℝ] V := A.vecMulLinear.toContinuousLinearMap

lemma lin_d (hf : ContDiffAt ℝ 1 F x) (A : Mat) (v : Plane) :
    D v (lin A ∘ F) x = lin A (D v F x) := by
  unfold D
  rw [((lin A).hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

lemma lin_dd (hf : ContDiffAt ℝ ∞ F x) (A : Mat) (u v : Plane) :
    D u (D v (lin A ∘ F)) x = lin A (D u (D v F) x) := by
  have he : D v (lin A ∘ F) =ᶠ[𝓝 x] lin A ∘ D v F := by
    filter_upwards [(hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
    exact lin_d hy A v
  rw [(D_eq he u).eq_of_nhds,lin_d ((D_smooth hf v).of_le (by simp))]

lemma frame_lin (hf : ContDiffAt ℝ ∞ F x) (A : Mat) :
    frame (lin A ∘ F) x = frame F x * A := by
  unfold frame
  simp only [lin_dd hf,lin_d (hf.of_le (by simp))]
  ext i j
  fin_cases i <;> rfl

def affine (A : Mat) (v w : V) := lin A w + v

lemma frame_affine (hf : ContDiffAt ℝ ∞ F x) (A : Mat) (v : V) :
    frame (affine A v ∘ F) x = frame F x * A := by
  change frame ((lin A ∘ F) + fun _ => v) x = _
  rw [frame_add ((lin A).contDiff.contDiffAt.comp x hf) contDiffAt_const,frame_lin hf]
  have he : frame (fun _ => v) x = 0 := by
    have hu (w : Plane) : D w (fun _ => v) = fun _ => 0 := by funext y; simp [D]
    ext i j
    fin_cases i <;> simp [frame,hu] <;> simp [D]
  rw [he,add_zero]

lemma affine_smooth (A : Mat) (v : V) : ContDiff ℝ ∞ (affine A v) :=
  (lin A).contDiff.add contDiff_const

lemma Regular.aff (hf : Regular F x) {A : Mat} (ha : A.det ≠ 0) (v : V) :
    Regular (affine A v ∘ F) x := by
  refine ⟨(affine_smooth _ _).contDiffAt.comp x hf.1,?_⟩
  rw [frame_affine hf.1,Matrix.det_mul]
  exact mul_ne_zero hf.2 ha

lemma normalize (hf : Regular F 0) :
    ∃ (A : Mat) (v : V), A.det ≠ 0 ∧ affine A v (F 0) = 0 ∧
      frame (affine A v ∘ F) 0 = frame model 0 := by
  let A := (frame F 0)⁻¹ * frame model 0
  have he : frame F 0 * A = frame model 0 := by
    rw [show A = _ from rfl,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf.2),Matrix.one_mul]
  refine ⟨A,-lin A (F 0),?_,by simp [affine],by rw [frame_affine hf.1,he]⟩
  have hd := model_det
  rw [← he,Matrix.det_mul] at hd
  exact right_ne_zero_of_mul hd

lemma zero_map {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Plane →L[ℝ] W) (h : L (1,0) = 0) (k : L (0,1) = 0) : L = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change L u = 0
  calc
    _ = L (u.1 • ((1,0) : Plane) + u.2 • ((0,1) : Plane)) := by simp
    _ = 0 := by rw [map_add,map_smul,map_smul,h,k,smul_zero,smul_zero,add_zero]

lemma second_eq (hf : ContDiffAt ℝ ∞ F x) (u v : Plane) :
    D u (D v F) x = fderiv ℝ (fderiv ℝ F) x u v := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold D
  erw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

lemma flat_jet (hf : ContDiffAt ℝ ∞ F 0) (he : frame F 0 = 0) :
    fderiv ℝ F 0 = 0 ∧ fderiv ℝ (fderiv ℝ F) 0 = 0 := by
  have ht (i : Fin 5) : frame F 0 i = 0 := by rw [he]; rfl
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hh (u v : Plane) (h : D u (D v F) 0 = 0) : fderiv ℝ (fderiv ℝ F) 0 u v = 0 := by
    rw [← second_eq hf]; exact h
  refine ⟨zero_map _ (ht 0) (ht 1),zero_map _ (zero_map _ (hh _ _ (ht 2)) (hh _ _ (ht 3)))
    (zero_map _ ?_ (hh _ _ (ht 4)))⟩
  rw [hs.eq]
  exact hh _ _ (ht 3)
end Wave3.FreeSurfaces
