module
public import wave3.quadrics.statement

@[expose] public section
noncomputable section
namespace Wave3.Quadrics
open Wave3.Weighted
variable {n : ℕ}

def X (i : Fin n) : Point n → ℝ := fun x => x i
theorem coord (i : Fin n) : X i ∈ polynomials ℝ n :=
  (polynomial_closed n).lin (ContinuousLinearMap.proj i)
theorem dx (i : Fin n) (x v : Point n) : fderiv ℝ (X i) x v = v i :=
  DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).fderiv v

variable (g : Fin n → Fin n → Point n → ℝ)

def left : Rows n → Point n → ℝ
  | .inl i => X i
  | .inr (i,j,0) => g i j * X i
  | .inr (i,j,1) => g i j * X j
  | .inr (i,j,2) => X i * X j

def right : Rows n → Point n → ℝ
  | .inl _ => 0
  | .inr (_,j,0) => (1/2 : ℝ) • X j
  | .inr (i,_,1) => (1/2 : ℝ) • X i
  | .inr (i,j,2) => (-1/2 : ℝ) • g i j

def A : Index n → Point n → ℝ
  | none => 1
  | some i => left g i

def B : Index n → Point n → ℝ
  | none => 1 - ∑ i, left g i * right g i
  | some i => right g i

theorem on_quadric : quadric (A g) (B g) := by
  intro x
  simp [Q,Fintype.sum_option,A,B,Finset.sum_apply]

variable (hg : ∀ i j, g i j ∈ polynomials ℝ n)
include hg

theorem coeffs (i : Rows n) :
    left g i ∈ polynomials ℝ n ∧ right g i ∈ polynomials ℝ n := by
  let P := polynomials ℝ n
  rcases i with i|⟨i,j,k⟩
  · exact ⟨coord i,P.zero_mem⟩
  fin_cases k
  · exact ⟨P.mul_mem (hg i j) (coord i),P.toSubmodule.smul_mem _ (coord j)⟩
  · exact ⟨P.mul_mem (hg i j) (coord j),P.toSubmodule.smul_mem _ (coord i)⟩
  · exact ⟨P.mul_mem (coord i) (coord j),P.toSubmodule.smul_mem _ (hg i j)⟩

theorem polynomial_map (i : Index n) :
    A g i ∈ polynomials ℝ n ∧ B g i ∈ polynomials ℝ n := by
  cases i with
  | some j => exact coeffs g hg j
  | none =>
    let P := polynomials ℝ n
    exact ⟨P.one_mem,P.sub_mem P.one_mem (P.sum_mem fun j _ =>
      P.mul_mem (coeffs g hg j).1 (coeffs g hg j).2)⟩

theorem entry (i j : Fin n) (x v : Point n) :
    (∑ k : Fin 3, fderiv ℝ (left g (.inr (i,j,k))) x v *
      fderiv ℝ (right g (.inr (i,j,k))) x v) = g i j x * v i * v j := by
  have di := (polynomial_closed n).smooth _ (coord i) x
  have dj := (polynomial_closed n).smooth _ (coord j) x
  have dg := (polynomial_closed n).smooth _ (hg i j) x
  rw [Fin.sum_univ_three]
  simp [left,right,(dg.hasFDerivAt.mul di.hasFDerivAt).fderiv,
    (dg.hasFDerivAt.mul dj.hasFDerivAt).fderiv,(di.hasFDerivAt.mul dj.hasFDerivAt).fderiv,
    fderiv_const_smul di, fderiv_const_smul dj, fderiv_const_smul dg, dx]
  ring

theorem pullback (x v : Point n) :
    Q (fun i => fderiv ℝ (A g i) x v) (fun i => fderiv ℝ (B g i) x v) =
      Metric g x v := by
  simp only [Q,Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,A,B]
  simp_rw [entry g hg]
  simp [left,right,Metric,Pi.one_def,Pi.zero_def]

omit hg in
theorem gromov39_quadric : AlgebraicImmersions := by
  intro m _ a ha
  refine ⟨A a,B a,polynomial_map a ha,on_quadric a,fun _ _ => rfl,?_,pullback a ha⟩
  intro x v w he
  funext i
  exact (dx i x v).symm.trans ((congrFun he (some (.inl i))).trans (dx i x w))
end Wave3.Quadrics
