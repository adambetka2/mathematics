module
public import wave3.null_dust.statement
@[expose] public section
noncomputable section
namespace Wave3.Dust
open Wave3.FreeTori
open Wave3.MixedHessian (add_d sum_d)
open scoped ContDiff
variable {f g : Field} {m : Mode} {l : ℝ} {J : Type} [Fintype J]

lemma jet_add (hf : Smooth f) (hg : Smooth g) (s : Slot) (x : X) :
    jet (f+g) s x = jet f s x + jet g s x := by
  rcases s with i|⟨i,j⟩
  · rw [jet,add_d hf hg]; rfl
  · rw [jet,H,add_d hf hg,add_d (smoothD hf j) (smoothD hg j)]; rfl

lemma scaleD (hf : Smooth f) (c : ℝ) (i : I) : D (c • f) i = c • D f i := by
  funext x
  simp [D,fderiv_const_smul (hf.differentiable (by simp) x)]

lemma jet_scale (hf : Smooth f) (c : ℝ) (s : Slot) (x : X) :
    jet (c • f) s x = c * jet f s x := by
  rcases s with i|⟨i,j⟩
  · rw [jet,scaleD hf]; rfl
  · rw [jet,H,scaleD hf,scaleD (smoothD hf j)]; rfl

lemma jet_sum {F : J → Field} (hf : ∀ j, Smooth (F j)) (s : Slot) (x : X) :
    jet (fun y => ∑ j, F j y) s x = ∑ j, jet (F j) s x := by
  rcases s with i|⟨i,j⟩
  · rw [jet,sum_d hf]; rfl
  · rw [jet,H,sum_d hf,sum_d (fun k => smoothD (hf k) j)]; rfl

lemma productH (hf : Smooth f) (hg : Smooth g) (i j : I) (x : X) :
    H (f*g) i j x = H f i j x * g x + D f j x * D g i x +
      (D f i x * D g j x + f x * H g i j x) := by
  rw [H,prodD hf hg,add_d (f := D f j * g) (g := f * D g j) ((smoothD hf j).mul hg) (hf.mul (smoothD hg j)),
    prodD (smoothD hf j) hg,prodD hf (smoothD hg j)]
  rfl

def C (m : Mode) (l : ℝ) (x : X) := Real.cos (angle m l x)
def S (m : Mode) (l : ℝ) (x : X) := Real.sin (angle m l x)

lemma angle_ok (h : Smooth m.phase) (l : ℝ) : Smooth (angle m l) :=
  (h.div_const l).add contDiff_const

lemma smoothC (h : Smooth m.phase) (l : ℝ) : Smooth (C m l) := (angle_ok h l).cos
lemma smoothS (h : Smooth m.phase) (l : ℝ) : Smooth (S m l) := (angle_ok h l).sin

lemma angleD (h : Smooth m.phase) (l : ℝ) (i : I) :
    D (angle m l) i = l⁻¹ • D m.phase i := by
  funext x
  unfold angle D; simp only [div_eq_mul_inv,fderiv_add_const,
    fderiv_mul_const (h.differentiable (by simp) x)]
  simp

lemma cosD (h : Smooth m.phase) (l : ℝ) (i : I) :
    D (C m l) i = (-l⁻¹) • (S m l * D m.phase i) := by
  funext x
  unfold C D
  rw [fderiv_cos ((angle_ok h l).differentiable (by simp) x)]
  have he := congrFun (angleD h l i) x
  unfold D at he
  simp [he,S]
  ring

lemma sinD (h : Smooth m.phase) (l : ℝ) (i : I) :
    D (S m l) i = l⁻¹ • (C m l * D m.phase i) := by
  funext x
  unfold S D
  rw [fderiv_sin ((angle_ok h l).differentiable (by simp) x)]
  have he := congrFun (angleD h l i) x
  unfold D at he
  simp [he,C]
  ring

def crossTerm (v a : Field) : Slot → Field
  | .inl i => a * D v i
  | .inr (i,j) => D a j * D v i + D a i * D v j + a * H v i j

lemma cosJet (h : Smooth m.phase) (ha : Smooth f) (l : ℝ) (s : Slot) (x : X) :
    jet (f * C m l) s x = jet f s x * C m l x -
      l⁻¹ * crossTerm m.phase f s x * S m l x -
      (l⁻¹)^2 * principal m.phase s x * f x * C m l x := by
  rcases s with i|⟨i,j⟩
  · rw [jet,prodD ha (smoothC h l),cosD h]
    simp [jet,crossTerm,principal]; ring
  · rw [jet,productH ha (smoothC h l)]; simp only [H]; rw [cosD h,cosD h,
      scaleD (f := S m l * D m.phase j) ((smoothS h l).mul (smoothD h j)),prodD (smoothS h l) (smoothD h j),sinD h]
    simp [jet,crossTerm,principal,H]; ring

lemma sinJet (h : Smooth m.phase) (ha : Smooth f) (l : ℝ) (s : Slot) (x : X) :
    jet (f * S m l) s x = jet f s x * S m l x +
      l⁻¹ * crossTerm m.phase f s x * C m l x -
      (l⁻¹)^2 * principal m.phase s x * f x * S m l x := by
  rcases s with i|⟨i,j⟩
  · rw [jet,prodD ha (smoothS h l),sinD h]
    simp [jet,crossTerm,principal]; ring
  · rw [jet,productH ha (smoothS h l)]; simp only [H]; rw [sinD h,sinD h,
      scaleD (f := C m l * D m.phase j) ((smoothC h l).mul (smoothD h j)),prodD (smoothC h l) (smoothD h j),cosD h]
    simp [jet,crossTerm,principal,H]; ring
end Wave3.Dust
