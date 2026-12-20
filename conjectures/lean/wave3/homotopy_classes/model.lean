module
public import wave3.homotopy_classes.calculus
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix Real Filter
open scoped ContDiff
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Space I → Mat J} {F : J → Space I → ℝ} (σ : J → Slot I)

def twist (A : Space I → Mat J) (F : J → Space I → ℝ) (n : ℕ) (i : J) (x : Space I) :=
  ∑ j, A x i j * fast n (F j) x

lemma twist_ok (ha : Formal A) (hf : ∀ i, Periodic (F i)) (n : ℕ) (i : J) :
    Periodic (twist A F n i) :=
  sum_ok (F := fun j => (fun x => A x i j) * fast n (F j))
    fun j => (ha.1 i j).mul (fast_ok (hf j) n)

def model (A : Space I → Mat J) (F : J → Space I → ℝ) (r : ℝ) (x y : Space I) : Mat J :=
  of fun i k => ∑ j, row r (fun z => A z i j) (F j) x y (σ k)

omit [Fintype I] [DecidableEq J] in
lemma zero_model (x y : Space I) : model σ A F 0 x y = A x * frame σ F y := by
  ext i k
  simp only [model,of_apply,Matrix.mul_apply,frame]
  cases σ k <;> simp [row,entry]

lemma twist_frame (ha : Formal A) (hf : ∀ i, Periodic (F i)) {n : ℕ} (hn : 0 < n)
    (x : Space I) : frame σ (twist A F n) x =
    model σ A F (n:ℝ)⁻¹ x ((n:ℝ) • x) * diagonal (fun k => weight n (σ k)) := by
  ext i k
  rw [Matrix.mul_diagonal]
  change entry (fun y => ∑ j, ((fun z => A z i j) * fast n (F j)) y) x (σ k) = _
  rw [sum_entry (fun j => (ha.1 i j).mul (fast_ok (hf j) n))]
  simp only [model,of_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => product_entry (ha.1 i j) (hf j) hn x (σ k)

lemma model_cont (ha : Formal A) (hf : ∀ i, Periodic (F i))
    {X : Type} [TopologicalSpace X] {r : X → ℝ} {x y : X → Space I}
    (hr : Continuous r) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => model σ A F (r p) (x p) (y p)) := by
  apply continuous_matrix
  intro i k
  simp only [model,of_apply]
  apply continuous_finsetSum
  intro j _
  have g := ha.1 i j
  have f := hf j
  have g₀ := g.smooth.continuous.comp hx
  have f₀ := f.smooth.continuous.comp hy
  have g₁ (a) := (g.first a).smooth.continuous.comp hx
  have f₁ (a) := (f.first a).smooth.continuous.comp hy
  have g₂ (a b) := ((g.first b).first a).smooth.continuous.comp hx
  have f₂ (a b) := ((f.first b).first a).smooth.continuous.comp hy
  rcases σ k with a|⟨a,b⟩
  · exact (g₀.mul (f₁ a)).add ((hr.mul (g₁ a)).mul f₀)
  · exact ((g₀.mul (f₂ a b)).add (hr.mul (((g₁ a).mul (f₁ b)).add
      ((g₁ b).mul (f₁ a))))).add (((hr.pow 2).mul (g₂ a b)).mul f₀)

lemma model_period (ha : Formal A) (hf : ∀ i, Periodic (F i)) (r : ℝ) (x y : Space I)
    (l : I) (n m : ℕ) :
    model σ A F r (x + (n:ℝ) • ((2*π) • e l)) (y + (m:ℝ) • ((2*π) • e l)) =
    model σ A F r x y := by
  have p {f : Space I → ℝ} (h : Periodic f) (z : Space I) (k : ℕ) :
      f (z + (k:ℝ) • ((2*π) • e l)) = f z := by
    have q : Function.Periodic f ((2*π) • e l) := h.period l
    rw [Nat.cast_smul_eq_nsmul]
    exact q.nsmul k z
  ext i k
  simp only [model,of_apply]
  apply Finset.sum_congr rfl
  intro j _
  have g := ha.1 i j
  have f := hf j
  rcases σ k with a|⟨a,b⟩
  · simp only [row,p g,p f,p (g.first a),p (f.first a)]
  · simp only [row,H,p g,p f,p (g.first a),p (f.first a),p (g.first b),p (f.first b),
      p ((g.first b).first a),p ((f.first b).first a)]
end Wave3.Classes
