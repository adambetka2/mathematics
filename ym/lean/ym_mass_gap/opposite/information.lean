module

public import ym_mass_gap.opposite.separator

/-! A bounded Hellinger cost on the separating slices. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus
namespace Reveal
variable {I : Type} [Fintype I]

def dist (p q : I → ℝ) := ∑ i, (√(p i) - √(q i))^2

lemma sum_dist {p q : I → ℝ} (a : ∀ i, 0 ≤ p i) (b : ∀ i, 0 ≤ q i) :
    dist p q = (∑ i, p i) + (∑ i, q i) - 2*∑ i, √(p i)*√(q i) := by
  unfold dist
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [sub_sq,Real.sq_sqrt (a i),Real.sq_sqrt (b i)]
    ring

lemma tv_sq {p q : I → ℝ} (a : ∀ i, 0 ≤ p i) (b : ∀ i, 0 ≤ q i)
    {d : ℝ} (u : ∑ i, p i = d) (v : ∑ i, q i = d) :
    (∑ i, |p i-q i|)^2 ≤ 4*d*dist p q := by
  have eq (i) : |p i-q i| = (√(p i)+√(q i))*|√(p i)-√(q i)| := by
    rw [← abs_of_nonneg (show 0 ≤ √(p i)+√(q i) by positivity),← abs_mul,← sq_sub_sq,
      Real.sq_sqrt (a i),Real.sq_sqrt (b i)]
  have l : ∑ i, (√(p i)+√(q i))^2 ≤ 4*d := by
    calc
      _ ≤ ∑ i, 2*(p i + q i) := Finset.sum_le_sum fun i _ => by
        nlinarith only [Real.sq_sqrt (a i),Real.sq_sqrt (b i),sq_nonneg (√(p i)-√(q i))]
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,u,v];ring
  simp_rw [eq]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  simp_rw [sq_abs]
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [SecondCountableTopology X] {L : X → X → ℝ}

def amplitude (μ : Measure X) (L : X → X → ℝ) := bridge μ L (fun _ => 1)
def actual (μ : Measure X) (L : X → X → ℝ) (M : Observation X I) (z : X × X) (i : I) :=
  bridge μ L (M.mask i) z
def base (μ : Measure X) (L : X → X → ℝ) (M : Observation X I) (z : X × X) (i : I) :=
  mean μ (block μ L) (M.mask i)*amplitude μ L z
def info (μ : Measure X) (L : X → X → ℝ) (M : Observation X I) :=
  ∫ z, amplitude μ L z * dist (actual μ L M z) (base μ L M z) ∂μ.prod μ

variable (M : Observation X I)

omit [SecondCountableTopology X] [IsProbabilityMeasure μ] [CompactSpace X] [OpensMeasurableSpace X] [TopologicalSpace X] in
lemma bridge_nn (l : ∀ x y, 0 ≤ L x y) {f : X → ℝ} (u : ∀ x, 0 ≤ f x) (z : X × X) :
    0 ≤ bridge μ L f z :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (u _) (mul_nonneg (l _ _) (l _ _)))
    (Real.sqrt_nonneg _)

omit [SecondCountableTopology X] in
lemma actual_sum (h : Continuous (fun p : X × X => L p.1 p.2)) (z : X × X) :
    ∑ i, actual μ L M z i = amplitude μ L z := by
  have c (x : X) : Continuous (L x) := Torus.row_cont h x
  have ci' (i) : Integrable (fun x => M.mask i x * (L z.1 x * L z.2 x)) μ :=
    ci ((M.cont i).mul ((c z.1).mul (c z.2)))
  unfold actual amplitude bridge
  rw [← Finset.sum_div,← integral_finsetSum _ (fun i _ => ci' i)]
  simp_rw [← Finset.sum_mul,M.total]

omit [SecondCountableTopology X] in
lemma base_sum (h : Continuous (fun p : X × X => L p.1 p.2)) (hp : 0 < hs μ (block μ L))
    (z : X × X) : ∑ i, base μ L M z i = amplitude μ L z := by
  unfold base
  rw [← Finset.sum_mul,total_mean M (block_cont h) hp,one_mul]

omit [SecondCountableTopology X] [IsProbabilityMeasure μ] [CompactSpace X] [OpensMeasurableSpace X] in
lemma base_nn (l : ∀ x y, 0 ≤ L x y) (z : X × X) (i : I) : 0 ≤ base μ L M z i :=
  mul_nonneg (integral_nonneg fun _ => mul_nonneg (M.nn i _)
    (div_nonneg (sq_nonneg _) (integral_nonneg fun _ => dot_nn _ _)))
    (bridge_nn l (fun _ => zero_le_one) z)

omit [SecondCountableTopology X] in
lemma dist_cont (h : Continuous (fun p : X × X => L p.1 p.2)) :
    Continuous (fun z => dist (actual μ L M z) (base μ L M z)) := by
  apply continuous_finsetSum
  intro i _
  exact (((bridge_cont h (M.cont i)).sqrt).sub
    (((bridge_cont h continuous_const).const_mul _).sqrt)).pow 2

lemma cost_info (h : Continuous (fun p : X × X => L p.1 p.2)) (l : ∀ x y, 0 ≤ L x y)
    (hp : 0 < hs μ (block μ L)) :
    cost μ L M ≤ 4 * info μ L M := by
  have ct : Continuous (fun z => (∑ i, |deviation μ L (M.mask i) z|)^2) :=
    (continuous_finsetSum _ fun i _ => (dev_cont h (M.cont i)).abs).pow 2
  have ca : Continuous (amplitude μ L) := bridge_cont h continuous_const
  unfold info cost
  rw [← integral_const_mul]
  apply integral_mono (ci ct) (ci ((ca.mul (dist_cont M h)).const_mul 4))
  intro z
  have e := tv_sq (fun i => bridge_nn (μ:=μ) l (M.nn i) z) (base_nn M l z)
    (actual_sum M h z) (base_sum M h hp z)
  simp only [Pi.mul_apply,← mul_assoc]
  simpa only [deviation,mix,neg_mul,sub_eq_add_neg,dist,actual,base,amplitude] using e

end Reveal
end YMMassGap.Opposite
