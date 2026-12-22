module

public import MassGap.Turning.Angle

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
open scoped RealInnerProductSpace
namespace YMMassGap.Turning

def pair (B g : ℝ) := 3*B+g-√((3*B-g)^2+4*B*g)
def gap (B g : ℝ) := min (2*B) (pair B g)

variable {B g : ℝ}

theorem pair_root (hb : 0 < B) (hg : 0 < g) :
    pair B g ^ 2 - (6*B+2*g)*pair B g + 8*B*g = 0 := by
  have he := sq_sqrt (show 0 ≤ (3*B-g)^2+4*B*g by positivity)
  unfold pair
  linarith only [he]

theorem pair_bounds (hb : 0 < B) (hg : 0 < g) :
    0 < pair B g ∧ pair B g ≤ 6*B ∧ pair B g ≤ 2*g := by
  have he := sqrt_le_sqrt (le_add_of_nonneg_right
    (a:=(3*B-g)^2) (show 0 ≤ 4*B*g by positivity))
  rw [sqrt_sq_eq_abs] at he
  obtain ⟨hl,hr⟩ := abs_le.mp he
  have h₀ : √((3*B-g)^2+4*B*g) < 3*B+g := by
    rw [sqrt_lt (by positivity) (by positivity)]
    nlinarith
  unfold pair
  exact ⟨by linarith,by linarith,by linarith⟩

theorem positive (hb : 0 < B) (hg : 0 < g) : 0 < gap B g :=
  lt_min (by positivity) (pair_bounds hb hg).1

theorem crossover (hb : 0 < B) (hg : 0 < g) :
    pair B g ≤ 2*B ↔ g ≤ 2*B := by
  unfold pair
  have he := sq_sqrt (show 0 ≤ (3*B-g)^2+4*B*g by positivity)
  have hn := sqrt_nonneg ((3*B-g)^2+4*B*g)
  constructor
  · intro h
    by_contra! h'
    nlinarith only [he,mul_pos hb (sub_pos.mpr h'),
      mul_nonneg (show 0 ≤ √((3*B-g)^2+4*B*g)-(B+g) by linarith)
        (show 0 ≤ √((3*B-g)^2+4*B*g)+(B+g) by positivity)]
  · intro h
    by_contra! h'
    nlinarith only [he,mul_nonneg hb.le (sub_nonneg.mpr h),
      mul_pos (show 0 < B+g-√((3*B-g)^2+4*B*g) by linarith)
        (show 0 < B+g+√((3*B-g)^2+4*B*g) by positivity)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem even_floor (hb : 0 < B) (hg : 0 < g) (x p q : H)
    (hp : ⟪x,p⟫ = ‖p‖^2) (hq : ⟪x,q⟫ = ‖q‖^2)
    (angle : 3*⟪p,q⟫^2 ≤ ‖p‖^2*‖q‖^2) :
    pair B g*‖x‖^2 ≤ 6*B*‖x-p‖^2+2*g*‖x-q‖^2 := by
  obtain ⟨_,h₁,h₂⟩ := pair_bounds hb hg
  exact projection (by positivity) (by positivity) h₁ h₂
    (by linarith only [pair_root hb hg]) x p q hp hq angle

theorem all_sectors (hb : 0 < B) (hg : 0 < g) (x p q y : H)
    (hp : ⟪x,p⟫ = ‖p‖^2) (hq : ⟪x,q⟫ = ‖q‖^2)
    (angle : 3*⟪p,q⟫^2 ≤ ‖p‖^2*‖q‖^2)
    {energy : ℝ} (cost : 6*B*‖x-p‖^2+2*g*‖x-q‖^2+2*B*‖y‖^2 ≤ energy) :
    gap B g*(‖x‖^2+‖y‖^2) ≤ energy := by
  unfold gap
  linarith only [cost,even_floor hb hg x p q hp hq angle,
    mul_le_mul_of_nonneg_right (min_le_left (2*B) (pair B g)) (sq_nonneg ‖y‖),
    mul_le_mul_of_nonneg_right (min_le_right (2*B) (pair B g)) (sq_nonneg ‖x‖)]

theorem witness (hb : 0 < B) (hg : 0 < g) :
    ∃ x y : ℝ, 0 < x^2+y^2 ∧
      4*B*x-2*√2*B*y = pair B g*x ∧
      -2*√2*B*x+(2*B+2*g)*y = pair B g*y := by
  refine ⟨2*√2*B,4*B-pair B g,by positivity,by ring,?_⟩
  linarith only [pair_root hb hg,congrArg (fun z : ℝ => z*B^2) (sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]

theorem least (B g : ℝ) : gap B g = 2*B ∨ gap B g = pair B g :=
  le_total (2*B) (pair B g) |>.imp min_eq_left min_eq_right

end YMMassGap.Turning
