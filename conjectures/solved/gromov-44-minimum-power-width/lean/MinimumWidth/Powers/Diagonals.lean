module

public import MinimumWidth.Powers.DoubleSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open Finset ContinuousMultilinearMap

def pick (k l : ℕ) (i : Fin k) : (ℝ × ℝ) →L[ℝ] ℝ :=
  if i.val < l then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

def product (k l : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap (pick k l)

lemma product_bound (k l : ℕ) : ‖product k l‖ ≤ 1 := by
  refine (norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_mkPiAlgebra, one_mul]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [pick]
  split
  · exact ContinuousLinearMap.norm_fst_le _ _ _
  exact ContinuousLinearMap.norm_snd_le _ _ _

lemma product_apply (a b : ℕ) (x : ℝ × ℝ) :
    product (a+b) a (fun _ => x) = x.1^a * x.2^b := by
  rw [product, compContinuousLinearMap_apply, mkPiAlgebra_apply, Fin.prod_univ_add]
  have hl (i : Fin a) : pick (a+b) a (i.castAdd b) x = x.1 := by
    rw [pick, ite_eq_left (show (i.castAdd b).val < a from i.isLt)]
    rfl
  have hr (i : Fin b) : pick (a+b) a (i.natAdd a) x = x.2 := by
    rw [pick, ite_eq_right (by simp)]
    rfl
  simp only [hl, hr, prod_const, card_univ, Fintype.card_fin]

lemma diag_sum {f : ℕ × ℕ → ℝ} (h : Summable f) :
    HasSum (fun n => ∑ i ∈ antidiagonal n, f i) (∑' i, f i) := by
  have he : Summable fun i : Σ n : ℕ, ↥(antidiagonal n) => f i.2.val :=
    (HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).mpr h
  have h₀ (n : ℕ) : Summable fun i : ↥(antidiagonal n) => f i.val := (hasSum_fintype _).summable
  have ht := (he.sigma' h₀).hasSum
  rw [← he.tsum_sigma' h₀] at ht
  rw [← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f]
  convert ht using 1
  · funext n
    rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
    rfl
  rfl

def term (f : BiSeries) (x y : ℝ) (i : ℕ × ℕ) := f i.1 i.2 * y^i.2 * x^i.1

lemma term_bound {f : BiSeries} {r ε x y : ℝ}
    (hf : GeoBound f r ε) (hx : |x| < ε) (hy : |y| ≤ r) :
    Summable (fun i => ‖term f x y i‖) := by
  have hr := hf.1
  have hh := hf.2.2.choose_spec.2
  have hu : Summable fun i : ℕ × ℕ => |f i.1 i.2| * r^i.2 * |x|^i.1 := by
    apply (summable_prod_of_nonneg (by intro i; dsimp; positivity)).mpr
    refine ⟨fun n => (show Summable (fun k => |f n k| * r^k) from (hh n).1).mul_right (|x|^n), ?_⟩
    simpa only [wnorm, tsum_mul_right] using summable_wnorm_mul_pow hf hx
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hu
  intro i
  simp only [term, Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _) (abs_nonneg _)) (by positivity)

lemma sum_term {f : BiSeries} {r ε : ℝ} {x : ℝ × ℝ}
    (hf : GeoBound f r ε) (hx : |x.1| < ε) (hy : |x.2| ≤ r) :
    ∑' i, term f x.1 x.2 i = beval f x := by
  rw [(term_bound hf hx hy).of_norm.tsum_prod]
  simp only [term, beval, seval, tsum_mul_right]

def expansion (f : BiSeries) (t r : ℝ) : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ :=
  fun k => ∑ i ∈ antidiagonal k, term f t r i • product k i.1

lemma expansion_bound {f : BiSeries} {r ε t : ℝ} (hf : GeoBound f r ε) (ht : |t| < ε) :
    1 ≤ (expansion f t r).radius := by
  have hs := (diag_sum (term_bound hf ht (abs_of_pos hf.1).le)).summable
  have hc : Summable fun n => ‖expansion f t r n‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
    intro n
    unfold expansion
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (product_bound _ _)
  simpa using (expansion f t r).le_radius_of_summable (r := 1) (by simpa using hc)

lemma expansion_apply {f : BiSeries} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (k : ℕ) (x : ℝ × ℝ) :
    expansion f t r k (fun _ => (x.1/t,x.2/r)) =
      ∑ i ∈ antidiagonal k, term f x.1 x.2 i := by
  rw [expansion, _root_.sum_apply]
  apply sum_congr rfl
  rintro ⟨a,b⟩ h
  obtain rfl : a+b=k := mem_antidiagonal.mp h
  rw [_root_.smul_apply, smul_eq_mul, product_apply]
  simp only [term, div_pow]
  field_simp

end Wave3.Width.Powers
end
