module

public import ym_mass_gap.quantum_rigidity.bridge_grid
public import ym_mass_gap.quantum_rigidity.bridge_loss

/-! One-sided comparison from the longer-length tails in stress-shortening.md §4.
The adverse events can overlap. The sum of their squared kernel costs
dominates the squared deficit wherever at least one node is too large. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Finset Real
namespace YMMassGap.BridgeDeficit
open BridgeGrid BridgeLoss

def variationAt (p : ℕ) (x : ℝ) :=
  ∑ i ∈ range p, |coeff p i x - coeff p i 0|

def deficit (d a b : ℝ) := max ((1-d)*a-b) 0

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

omit [MeasurableSpace X] in
theorem pointwise (hp : 0 < p) (a : ℕ → X → ℝ) (b : X → ℝ) (x d : ℝ)
    (hd : 2*variationAt p x ≤ d) (y : X)
    (ha : ∀ i ∈ range p, 0 ≤ a i y) (hb : 0 ≤ b y) :
    deficit d (a 0 y) (b y) ^ 2 ≤
      (b y - ∑ i ∈ range p, coeff p i x * a i y)^2 +
      ∑ i ∈ range p, adverse (a i) (a 0) (1/2) y := by
  have n (i : ℕ) : 0 ≤ adverse (a i) (a 0) (1/2) y := by
    unfold adverse
    split <;> positivity
  have h0 := ha 0 (mem_range.mpr hp)
  by_cases h : ∀ i ∈ range p, |a i y| ≤ 2*a 0 y
  · have g := (abs_le.mp (good hp (fun i => a i y) x h)).1
    have le : deficit d (a 0 y) (b y) ≤ |b y - ∑ i ∈ range p, coeff p i x * a i y| := by
      apply max_le _ (abs_nonneg _)
      unfold variationAt at hd
      linarith only [g, mul_le_mul_of_nonneg_right hd h0,
        neg_le_abs (b y - ∑ i ∈ range p, coeff p i x * a i y)]
    have u := pow_le_pow_left₀ (le_max_right _ _) le 2
    rw [sq_abs] at u
    exact u.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => n i))
  push Not at h
  obtain ⟨i,hi,lt⟩ := h
  rw [abs_of_nonneg (ha i hi)] at lt
  have nd : 0 ≤ d := le_trans (by unfold variationAt; positivity) hd
  have u : deficit d (a 0 y) (b y) ≤ a i y :=
    max_le (by nlinarith only [lt,h0,hb,mul_nonneg nd h0]) (ha i hi)
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  apply le_trans _ (single_le_sum (f := fun j => adverse (a j) (a 0) (1/2) y) (fun j _ => n j) hi)
  rw [adverse, ite_eq_left (by linarith only [lt] : a 0 y < (1-1/2)*a i y)]
  exact pow_le_pow_left₀ (le_max_right _ _) u 2

theorem integral_bound (hp : 0 < p) (a : ℕ → X → ℝ) (b : X → ℝ) (x d : ℝ)
    (hd : 2*variationAt p x ≤ d) (ha : ∀ y i, i ∈ range p → 0 ≤ a i y) (hb : ∀ y, 0 ≤ b y)
    (iD : Integrable (fun y => deficit d (a 0 y) (b y) ^ 2) μ)
    (iR : Integrable (fun y => (b y - ∑ i ∈ range p, coeff p i x * a i y)^2) μ)
    (iA : ∀ i ∈ range p, Integrable (adverse (a i) (a 0) (1/2)) μ)
    {R J : ℝ} (rem : (∫ y, (b y - ∑ i ∈ range p, coeff p i x * a i y)^2 ∂μ) ≤ R^2)
    (tails : ∀ i ∈ range p, (∫ y, adverse (a i) (a 0) (1/2) y ∂μ) ≤ J^2) :
    (∫ y, deficit d (a 0 y) (b y)^2 ∂μ) ≤ R^2 + p*J^2 := by
  have i := integrable_finsetSum (μ := μ) (range p)
    (f := fun i y => adverse (a i) (a 0) (1/2) y) iA
  apply le_trans (integral_mono iD (iR.add i) (fun y => pointwise hp a b x d hd y (ha y) (hb y)))
  simp only [Pi.add_apply]
  rw [integral_add iR i, integral_finsetSum _ iA]
  apply add_le_add rem
  simpa using sum_le_sum tails

theorem compare (a b f : X → ℝ) {L d : ℝ} (ha : ∀ y, 0 < a y)
    (bound : ∀ y, (f y)^2 ≤ L^2 * (a y)^2)
    (iF : Integrable (fun y => (f y)^2) μ)
    (iG : Integrable (fun y => (f y)^2 * (b y / a y)) μ)
    (iD : Integrable (fun y => a y * deficit d (a y) (b y)) μ) :
    (1-d)*(∫ y, (f y)^2 ∂μ) - L^2*(∫ y, a y * deficit d (a y) (b y) ∂μ) ≤
      ∫ y, (f y)^2 * (b y / a y) ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (iF.const_mul _) (iD.const_mul _)]
  apply integral_mono ((iF.const_mul _).sub (iD.const_mul _)) iG
  intro y
  have a0 := ha y
  have e : (1-d)*a y - b y ≤ deficit d (a y) (b y) := le_max_left _ _
  have g : 0 ≤ deficit d (a y) (b y) := le_max_right _ _
  simp only [Pi.sub_apply, ← mul_div_assoc]
  rw [le_div_iff₀ a0]
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (f y)),
    mul_le_mul_of_nonneg_right (bound y) g]

theorem cauchy (a b : X → ℝ) (ia : Integrable (fun y => (a y)^2) μ)
    (ib : Integrable (fun y => (b y)^2) μ) (iab : Integrable (fun y => a y*b y) μ)
    {A B : ℝ} (pa : 0 < A) (pb : 0 < B)
    (ha : (∫ y, (a y)^2 ∂μ) ≤ A^2) (hb : (∫ y, (b y)^2 ∂μ) ≤ B^2) :
    (∫ y, a y*b y ∂μ) ≤ A*B := by
  have e : 2*A*B*(∫ y, a y*b y ∂μ) ≤
      B^2*(∫ y, (a y)^2 ∂μ) + A^2*(∫ y, (b y)^2 ∂μ) := by
    simp only [← integral_const_mul]
    rw [← integral_add (ia.const_mul _) (ib.const_mul _)]
    apply integral_mono (iab.const_mul _) ((ia.const_mul _).add (ib.const_mul _))
    intro y
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (B*a y - A*b y)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*A*B)
  linarith only [e,mul_le_mul_of_nonneg_left ha (sq_nonneg B),
    mul_le_mul_of_nonneg_left hb (sq_nonneg A)]

theorem loss (a b f : X → ℝ) {L d A B : ℝ} (ha : ∀ y, 0 < a y)
    (bound : ∀ y, (f y)^2 ≤ L^2 * (a y)^2)
    (iF : Integrable (fun y => (f y)^2) μ)
    (iG : Integrable (fun y => (f y)^2 * (b y / a y)) μ)
    (iD : Integrable (fun y => a y * deficit d (a y) (b y)) μ)
    (ia : Integrable (fun y => (a y)^2) μ)
    (ib : Integrable (fun y => deficit d (a y) (b y)^2) μ)
    (pa : 0 < A) (pb : 0 < B)
    (base : (∫ y, (a y)^2 ∂μ) ≤ A^2) (error : (∫ y, deficit d (a y) (b y)^2 ∂μ) ≤ B^2) :
    (1-d)*(∫ y, (f y)^2 ∂μ) - L^2*(A*B) ≤ ∫ y, (f y)^2 * (b y / a y) ∂μ :=
  le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (cauchy a (fun y => deficit d (a y) (b y)) ia ib iD pa pb base error)
    (sq_nonneg L)) _) (compare a b f ha bound iF iG iD)

end YMMassGap.BridgeDeficit
