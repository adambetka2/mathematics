module
public import wave3.homotopy_classes.statement
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori
open scoped ContDiff
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {f g : Space I → ℝ}

def fast (n : ℕ) (f : Space I → ℝ) (x : Space I) := f ((n:ℝ) • x)

lemma fast_ok (hf : Periodic f) (n : ℕ) : Periodic (fast n f) := by
  refine ⟨by unfold fast; exact hf.smooth.comp (f := fun x : Space I => (n:ℝ) • x) (by fun_prop), fun i x => ?_⟩
  have p : Function.Periodic f ((2*Real.pi) • e i) := hf.period i
  unfold fast
  rw [smul_add]
  simpa only [Nat.cast_smul_eq_nsmul] using p.nsmul n ((n:ℝ) • x)

lemma fast_D (hf : Periodic f) (n : ℕ) (i : I) :
    D (fast n f) i = (n:ℝ) • fast n (D f i) := by
  funext x
  let L : Space I →L[ℝ] Space I := (n:ℝ) • ContinuousLinearMap.id ℝ _
  change fderiv ℝ (f ∘ L) x (e i) = (n:ℝ) • fderiv ℝ f (L x) (e i)
  rw [fderiv_comp _ (hf.smooth.differentiable (by simp) _) (L.differentiable x),
    L.fderiv,ContinuousLinearMap.comp_apply,← map_smul]
  rfl

lemma fast_H (hf : Periodic f) (n : ℕ) (i j : I) (x : Space I) :
    H (fast n f) i j x = (n:ℝ)^2 * H f i j ((n:ℝ) • x) := by
  rw [H,fast_D hf]
  have h := (fast_ok (hf.first j) n).smooth.differentiable (by simp) x
  have e₁ (u : Space I → ℝ) (hu : DifferentiableAt ℝ u x) :
      D ((n:ℝ) • u) i x = n * D u i x := by simp [D,fderiv_const_smul hu]
  rw [e₁ _ h,fast_D (hf.first j)]
  simp [fast,H,pow_two,mul_assoc]

lemma sum_ok {F : J → Space I → ℝ} (h : ∀ j, Periodic (F j)) :
    Periodic (fun x => ∑ j, F j x) :=
  ⟨ContDiff.sum fun j _ => (h j).smooth,fun i x =>
    Finset.sum_congr rfl fun j _ => (h j).period i x⟩

lemma sum_D {F : J → Space I → ℝ} (h : ∀ j, Periodic (F j)) (i : I) :
    D (fun x => ∑ j, F j x) i = fun x => ∑ j, D (F j) i x := by
  funext x
  unfold D
  rw [fderiv_fun_sum (fun j _ => (h j).smooth.differentiable (by simp) x)]
  simp

lemma sum_entry {F : J → Space I → ℝ} (h : ∀ j, Periodic (F j)) (x : Space I) (s : Slot I) :
    entry (fun y => ∑ j, F j y) x s = ∑ j, entry (F j) x s := by
  rcases s with i|⟨i,k⟩
  · exact congrFun (sum_D h i) x
  · simp only [entry,H,sum_D h,sum_D (fun j => (h j).first k)]

def row (r : ℝ) (g f : Space I → ℝ) (x y : Space I) : Slot I → ℝ
  | .inl i => g x * D f i y + r * D g i x * f y
  | .inr (i,j) => g x * H f i j y + r * (D g i x * D f j y + D g j x * D f i y) +
    r^2 * H g i j x * f y

def weight (a : ℝ) : Slot I → ℝ
  | .inl _ => a
  | .inr _ => a^2

lemma product_entry (hg : Periodic g) (hf : Periodic f) {n : ℕ} (hn : 0 < n)
    (x : Space I) (s : Slot I) : entry (g * fast n f) x s =
    row (n:ℝ)⁻¹ g f x ((n:ℝ) • x) s * weight n s := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  rcases s with i|⟨i,j⟩
  · rw [entry,prodD hg.smooth (fast_ok hf n).smooth,fast_D hf]
    simp [row,fast,weight]; field_simp; ring
  · rw [entry,prodH hg (fast_ok hf n),fast_H hf,fast_D hf,fast_D hf]
    simp [row,fast,weight]; field_simp; ring
end Wave3.Classes
