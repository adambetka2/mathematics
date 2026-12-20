module
public import wave3.gauss_extension.proof
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
@[expose] public section
noncomputable section
namespace Wave3.Gauss
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Field E} {R : ℝ} {φ : X → E}

abbrev Electric (E : Type) := X → Fin 4 → E
def basis (i : Fin 4) : X := PiLp.single 2 i 1

def pairing (A : Field E) (U : Electric E) (φ : X → E) (x : X) :=
  ∑ i, ⟪U x i,fderiv ℝ φ x (basis i) + A x (basis i) (φ x)⟫

def GaussOn (A : Field E) (U : Electric E) (Ω : Set X) : Prop :=
  ∀ φ : X → E, Test φ → tsupport φ ⊆ Ω →
    Integrable (pairing A U φ) volume ∧ ∫ x, pairing A U φ x = 0

def out (R : ℝ) : Set X := {x | R < ‖x‖}
def shell (R : ℝ) : Set X := out R ∩ ball 0 (4*R)

def error (χ : X → ℝ) (U : Electric E) (x : X) : E :=
  ∑ i, fderiv ℝ χ x (basis i) • U x i

def lift (R : ℝ) (d : X → E) : Electric E :=
  fun x i => (x i * (weight R x)⁻¹) • d x

lemma pairing_lift (R : ℝ) (A : Field E) (d φ : X → E) (x : X) :
    pairing A (lift R d) φ x = ⟪d x,radial R A φ x⟫ := by
  have he : ∑ i, x i • basis i = x := by
    apply PiLp.ext
    intro j
    simp [basis,Fin.sum_univ_succ,PiLp.single_apply]
    fin_cases j <;> simp
  simp only [pairing,lift,real_inner_smul_left,mul_comm _ (weight R x)⁻¹,mul_assoc,
    ← Finset.mul_sum,radial,real_inner_smul_right]
  congr 1
  simp only [← real_inner_smul_right,← inner_sum,smul_add,Finset.sum_add_distrib]
  have hb : ∀ i, x i • (A x (basis i)) (φ x) = (A x (x i • basis i)) (φ x) :=
    fun i => by rw [map_smul]; rfl
  simp only [← map_smul,hb,← map_sum,he]
  have eh : (∑ i, A x (x i • basis i) (φ x)) = (∑ i, A x (x i • basis i)) (φ x) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]; rfl
  rw [eh,← map_sum,he]

lemma pairing_cut {χ : X → ℝ} (hc : ContDiff ℝ ∞ χ) (hφ : Test φ) (A : Field E)
    (U : Electric E) (x : X) :
    pairing A U (χ • φ) x =
      pairing A (χ • U) φ x + ⟪error χ U x,φ x⟫ := by
  have hd := ((hc.differentiable (by simp) x).hasFDerivAt.smul
    (hφ.1.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold pairing error
  rw [hd,sum_inner,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪U x i,χ x • (fderiv ℝ φ x (basis i)) + fderiv ℝ χ x (basis i) • φ x +
    A x (basis i) (χ x • φ x)⟫ = ⟪χ x • U x i,_⟫ + _
  simp only [map_smul,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

lemma cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, |χ x| ≤ 1) ∧
      (∀ x, ‖x‖ ≤ 2*R → χ x = 1) ∧ (∀ x, 3*R ≤ ‖x‖ → χ x = 0) ∧
      ∀ x, ‖fderiv ℝ χ x‖ ≤ C / R := by
  let f : ContDiffBump (0:X) := ⟨2,3,by norm_num,by norm_num⟩
  have hf : ContDiff ℝ ∞ (f : X → ℝ) := f.contDiff
  obtain ⟨C,hC⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun R hR =>
    ⟨fun x => f (R⁻¹ • x),hf.comp (f := fun x : X => R⁻¹ • x) (by fun_prop),
      fun x => (abs_of_nonneg f.nonneg).trans_le f.le_one,?_,?_,?_⟩⟩
  · intro x hx
    apply f.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (inv_mul_le_iff₀ hR).mpr (by change ‖x‖ ≤ R*2; linarith)
  · intro x hx
    apply f.zero_of_le_dist
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (le_inv_mul_iff₀ hR).mpr (by change R*3 ≤ ‖x‖; linarith)
  · intro x
    rw [fderiv_comp_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
end Wave3.Gauss
