module

public import ym_mass_gap.strand.defects

/-! A signed two-copy estimate for composing kernels with arbitrary
intermediate weights. No choice of a second eigenfunction is involved. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace YMMassGap.Strand

variable {X Y Z : Type*}

/-- Bound the antisymmetric part relative to the symmetric part of every
two-by-two minor. The constant 1 is always available for positive kernels. -/
def Cross (K : X → Y → ℝ) (r : ℝ) : Prop :=
  ∀ x x' y y', |K x y*K x' y' - K x y'*K x' y| ≤
    r*(K x y*K x' y' + K x y'*K x' y)

theorem trivial_cross {K : X → Y → ℝ} (h : ∀ x y, 0 ≤ K x y) : Cross K 1 := by
  intro x x' y y'
  rw [one_mul]
  exact abs_sub_le_iff.mpr ⟨by linarith [mul_nonneg (h x y') (h x' y)],
    by linarith [mul_nonneg (h x y) (h x' y')]⟩

private theorem combine {A B C D p q : ℝ}
    (h : |A-B| ≤ p*(A+B)) (k : |C-D| ≤ q*(C+D)) :
    A*C+B*D-(A*D+B*C) ≤ p*q*(A*C+B*D+(A*D+B*C)) := by
  have v := le_trans (le_abs_self ((A-B)*(C-D)))
    ((abs_mul _ _).le.trans (mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)))
  linarith only [v]

variable [MeasurableSpace Y] {μ : Measure Y}

private theorem half {a b c d : Y → ℝ} {p q : ℝ}
    (ac : Integrable (fun y => a y*c y) μ) (ad : Integrable (fun y => a y*d y) μ)
    (bc : Integrable (fun y => b y*c y) μ) (bd : Integrable (fun y => b y*d y) μ)
    (h : ∀ i j, |a i*b j - a j*b i| ≤ p*(a i*b j + a j*b i))
    (k : ∀ i j, |c i*d j - d i*c j| ≤ q*(c i*d j + d i*c j)) :
    (∫ y, a y*c y ∂μ)*(∫ y, b y*d y ∂μ) - (∫ y, a y*d y ∂μ)*(∫ y, b y*c y ∂μ) ≤
      p*q*((∫ y, a y*c y ∂μ)*(∫ y, b y*d y ∂μ) + (∫ y, a y*d y ∂μ)*(∫ y, b y*c y ∂μ)) := by
  let L (i j : Y) := a i*c i*(b j*d j) + b i*d i*(a j*c j)
  let R (i j : Y) := a i*d i*(b j*c j) + b i*c i*(a j*d j)
  have e (i j : Y) : L i j - R i j ≤ p*q*(L i j + R i j) := by
    unfold L R
    linarith only [combine (h i j) (k i j)]
  have l (i : Y) : Integrable (L i) μ := (bd.const_mul _).add (ac.const_mul _)
  have r (i : Y) : Integrable (R i) μ := (bc.const_mul _).add (ad.const_mul _)
  have il (i : Y) : ∫ j, L i j ∂μ =
      a i*c i*(∫ j, b j*d j ∂μ) + b i*d i*(∫ j, a j*c j ∂μ) := by
    unfold L
    rw [integral_add (bd.const_mul _) (ac.const_mul _),integral_const_mul,integral_const_mul]
  have ir (i : Y) : ∫ j, R i j ∂μ =
      a i*d i*(∫ j, b j*c j ∂μ) + b i*c i*(∫ j, a j*d j ∂μ) := by
    unfold R
    rw [integral_add (bc.const_mul _) (ad.const_mul _),integral_const_mul,integral_const_mul]
  have ll : Integrable (fun i => ∫ j, L i j ∂μ) μ := by
    simp_rw [il]
    exact (ac.mul_const _).add (bd.mul_const _)
  have rr : Integrable (fun i => ∫ j, R i j ∂μ) μ := by
    simp_rw [ir]
    exact (ad.mul_const _).add (bc.mul_const _)
  have f (i : Y) : (∫ j, L i j ∂μ) - (∫ j, R i j ∂μ) ≤
      p*q*((∫ j, L i j ∂μ) + (∫ j, R i j ∂μ)) := by
    rw [← integral_sub (l i) (r i),← integral_add (l i) (r i),← integral_const_mul]
    exact integral_mono ((l i).sub (r i)) (((l i).add (r i)).const_mul _) (e i)
  have g := integral_mono (ll.sub rr) ((ll.add rr).const_mul (p*q)) f
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub ll rr,integral_const_mul,
    integral_add ll rr] at g
  simp_rw [il,ir] at g
  rw [integral_add (ac.mul_const _) (bd.mul_const _),
    integral_add (ad.mul_const _) (bc.mul_const _)] at g
  simp only [integral_mul_const] at g
  linarith only [g]

/-- The cancellation multiplies through the actual integral. -/
theorem compose {K : X → Y → ℝ} {H : Y → Z → ℝ} {p q : ℝ}
    (h : Cross K p) (k : Cross H q)
    (hi : ∀ x z, Integrable (fun y => K x y * H y z) μ) :
    Cross (fun x z => ∫ y, K x y * H y z ∂μ) (p*q) := by
  intro x x' z z'
  rw [abs_sub_le_iff]
  constructor
  · exact half (hi x z) (hi x z') (hi x' z) (hi x' z') (h x x') (fun i j => k i j z z')
  · rw [add_comm]
    exact half (hi x z') (hi x z) (hi x' z') (hi x' z) (h x x') (fun i j => k i j z' z)

end YMMassGap.Strand

namespace YMMassGap.Strand
variable {X Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- For small antisymmetric part, one normalized row dominates every
other one. The inequality stays valid if the coefficient is negative. -/
theorem rows {K : X → Y → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (pos : ∀ x y, 0 ≤ K x y) (h : Cross K p)
    (hi : ∀ x, Integrable (K x) μ) (norm : ∀ x, ∫ y, K x y ∂μ = 1)
    (x x' : X) (y : Y) : (1-2*p)*K x' y ≤ K x y := by
  have cmp (z : Y) : (1-2*p)*K x' y * K x z ≤ K x y * K x' z := by
    have e := (abs_le.mp (h x' x y z)).2
    rcases le_total (K x' y * K x z) (K x' z * K x y) with l | l
    · nlinarith only [l,mul_nonneg hp (mul_nonneg (pos x' y) (pos x z))]
    · linarith only [e,mul_le_mul_of_nonneg_left l hp]
  have g := integral_mono ((hi x).const_mul ((1-2*p)*K x' y))
    ((hi x').const_mul (K x y)) cmp
  simpa only [integral_const_mul, norm, mul_one] using g

end YMMassGap.Strand
