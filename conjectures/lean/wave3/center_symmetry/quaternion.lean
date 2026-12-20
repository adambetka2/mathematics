module
public import wave3.center_symmetry.statement
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap MeasureTheory

lemma coord_le (p : SU2) (i : Fin 4) : |p.val i| ≤ 1 := by
  have h : p.val i ^ 2 ≤ 1 := by
    fin_cases i <;> linarith! [p.property,sq_nonneg (p.val 0),sq_nonneg (p.val 1),
      sq_nonneg (p.val 2),sq_nonneg (p.val 3)]
  nlinarith [sq_abs (p.val i)]

private def Small (μ : Law) (b : ℝ) (f : Obs) := Continuous f ∧ |mean μ f| ≤ b
variable {μ : Law} {f g : Obs} {a b : ℝ} {X Y : ConfigZ4 → SU2}

private lemma Small.integrable (h : Small μ a f) : Integrable f (μ : Measure ConfigZ4) :=
  h.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma Small.add (h : Small μ a f) (k : Small μ b g) : Small μ (a+b) (f+g) := by
  refine ⟨h.1.add k.1,?_⟩
  rw [mean,integral_add' h.integrable k.integrable]
  exact (abs_add_le _ _).trans (add_le_add h.2 k.2)

private lemma Small.sub (h : Small μ a f) (k : Small μ b g) : Small μ (a+b) (f-g) := by
  refine ⟨h.1.sub k.1,?_⟩
  rw [mean,integral_sub' h.integrable k.integrable]
  exact (abs_sub _ _).trans (add_le_add h.2 k.2)

private lemma continuous_coord (hx : Continuous X) (i : Fin 4) :
    Continuous (fun U => (X U).val i) :=
  (continuous_apply i).comp (continuous_subtypeVal.comp hx)

lemma mul_bound (hx : Continuous X) (hy : Continuous Y) (hg : Continuous g)
    (h : ∀ i j : Fin 4, |mean μ (fun U => (X U).val i * ((Y U).val j * g U))| ≤ b)
    (k : Fin 4) : |mean μ (fun U => (X U * Y U).val k * g U)| ≤ 4*b := by
  have s (i j : Fin 4) : Small μ b (fun U => (X U).val i * ((Y U).val j * g U)) :=
    ⟨(continuous_coord hx i).mul ((continuous_coord hy j).mul hg),h i j⟩
  change |mean μ (fun U => SU2.qmul (X U).val (Y U).val k * g U)| ≤ 4*b
  rw [show 4*b = b+b+b+b by ring]
  fin_cases k <;> simp only [SU2.qmul,sub_mul,add_mul,mul_assoc]
  · exact ((((s 0 0).sub (s 1 1)).sub (s 2 2)).sub (s 3 3)).2
  · exact ((((s 0 1).add (s 1 0)).add (s 2 3)).sub (s 3 2)).2
  · exact ((((s 0 2).sub (s 1 3)).add (s 2 0)).add (s 3 1)).2
  · exact ((((s 0 3).add (s 1 2)).sub (s 2 1)).add (s 3 0)).2

lemma inner_bound (hx : Continuous X) (hy : Continuous Y)
    (h : ∀ i : Fin 4, |mean μ (fun U => (Y U).val i * (X U).val i)| ≤ b) :
    |mean μ (fun U => 2 * SU2.inner (X U) (Y U))| ≤ 8*b := by
  have s (i : Fin 4) : Small μ b (fun U => (X U).val i * (Y U).val i) :=
    ⟨(continuous_coord hx i).mul (continuous_coord hy i),by simpa only [mul_comm] using h i⟩
  have h' : |mean μ (fun U => SU2.inner (X U) (Y U))| ≤ b+b+b+b :=
    ((((s 0).add (s 1)).add (s 2)).add (s 3)).2
  rw [mean,integral_const_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold mean at h'
  linarith
end Wave3.Center
