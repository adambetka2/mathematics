module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Spatial support for a signed stress response

* `translate_test`, `row_budget` and `sum_budget` control combinations of
  translated probes, allowing overlaps between distinct groups.
* `patch_response` gives a finite three-dimensional bound on a vector of
  responses, given bounds on sums of squares and central second differences.
* `shell_fourth` controls the spatial fourth moment by a second difference
  of the loss in time given two radial integration by parts identities.

The Wilson application and ordered limits are on paper in
`ym/notes/wightman/gtg-stress-delocalization.md`. These are upper bounds.
The lower bound on a signed response remains open.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real
open scoped InnerProductSpace
namespace YMMassGap.QuantumRigidity.GTGPacking

/-! ## Testing a sum of translates -/

section
open Finset

section Probe
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- At one time and orientation, form the optimal linear combination of
translated probes. No orthogonality of the odd probes is required. -/
theorem translate_test (w : ι → E) (x : E) {c : ℝ} (hc : 0 < c)
    (hcost : ∀ a : ι → ℝ, ‖∑ i, a i • w i‖ ^ 2 ≤ c * ∑ i, (a i)^2) :
    ∃ W ∈ Submodule.span ℝ (Set.range w),
      2 * (∑ i, ⟪w i, x⟫_ℝ^2) / c ≤ 2 * ⟪W,x⟫_ℝ^2 / ‖W‖^2 := by
  let a := fun i => ⟪w i,x⟫_ℝ
  let W := ∑ i, a i • w i
  have hw : W ∈ Submodule.span ℝ (Set.range w) := by
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  refine ⟨W,hw,?_⟩
  have h : ⟪W,x⟫_ℝ = ∑ i, a i ^ 2 := by
    simp [W,a,sum_inner,real_inner_smul_left,pow_two]
  by_cases z : W = 0
  · rw [z,inner_zero_left] at h
    change 2 * (∑ i, a i ^ 2) / c ≤ _
    rw [← h,z]
    simp
  rw [h]
  rw [div_le_div_iff₀ hc (pow_pos (norm_pos_iff.mpr z) 2)]
  have hp : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ 2 * (∑ i, a i^2) * (c * ∑ i, a i^2) :=
      mul_le_mul_of_nonneg_left (hcost a) (by positivity)
    _ = _ := by ring

/-- Adding k patch groups pays at most a factor k for their mutual overlap. -/
theorem patch_groups (w : κ → ι → E) (c : κ → ℝ)
    (hcost : ∀ j, ∀ a : ι → ℝ, ‖∑ i, a i • w j i‖ ^ 2 ≤ c j * ∑ i, (a i)^2)
    (a : ι → ℝ) :
    ‖∑ i, a i • ∑ j, w j i‖ ^ 2 ≤
      (Fintype.card κ : ℝ) * (∑ j, c j) * ∑ i, (a i)^2 := by
  simp_rw [smul_sum]
  rw [sum_comm]
  calc
    _ ≤ (∑ j, ‖∑ i, a i • w j i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Fintype.card κ : ℝ) * ∑ j, ‖∑ i, a i • w j i‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset κ)
        (fun _ => (1:ℝ)) (fun j => ‖∑ i, a i • w j i‖)
    _ ≤ (Fintype.card κ : ℝ) * ∑ j, (c j * ∑ i, (a i)^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hcost j a)) (by positivity)
    _ = _ := by rw [← sum_mul, mul_assoc]
end Probe

end

/-! ## Counting overlaps -/

section
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Overlap counting for full scores. Translation invariance makes a row budget
available by counting the shifts on which the full scores can interact. -/
theorem row_budget (z : ι → E) {c : ℝ}
    (hrow : ∀ i, ∑ j, |⟪z i,z j⟫_ℝ| ≤ c) (a : ι → ℝ) :
    ‖∑ i, a i • z i‖ ^ 2 ≤ c * ∑ i, (a i)^2 := by
  have hp (i j : ι) : 2 * ⟪a i • z i, a j • z j⟫_ℝ ≤
      (a i)^2 * |⟪z i,z j⟫_ℝ| + (a j)^2 * |⟪z j,z i⟫_ℝ| := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (z i)]
    have he := le_abs_self (a i * (a j * ⟪z i,z j⟫_ℝ))
    rw [abs_mul,abs_mul] at he
    have hu := mul_nonneg (sq_nonneg (|a i|-|a j|)) (abs_nonneg ⟪z i,z j⟫_ℝ)
    rw [sub_sq,sq_abs,sq_abs] at hu
    linarith only [he,hu]
  have hw : (∑ i, ∑ j, (a i)^2 * |⟪z i,z j⟫_ℝ|) ≤ c * ∑ i, (a i)^2 := by
    rw [mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    rw [← mul_sum, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
  have ht := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => hp i j))
  simp_rw [sum_add_distrib, ← mul_sum, ← inner_sum, ← sum_inner] at ht
  rw [real_inner_self_eq_norm_sq, sum_comm (f:=fun i j => (a j)^2 * |⟪z j,z i⟫_ℝ|)] at ht
  simp_rw [← mul_sum] at ht hw
  linarith only [ht,hw]

omit [InnerProductSpace ℝ E] in
/-- Combining patch scores with distinct translation budgets. Mutual
orthogonality of the different groups is unnecessary for this estimate. -/
theorem sum_budget (z : κ → E) (v c : κ → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hc : ∀ j, 0 ≤ c j)
    (h : ∀ j, ‖z j‖^2 ≤ v j * c j) :
    ‖∑ j, z j‖ ^ 2 ≤ (∑ j, v j) * ∑ j, c j := by
  have ht (j : κ) : ‖z j‖ ≤ √(v j) * √(c j) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (hv j),sq_sqrt (hc j)]
    exact h j
  apply (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sum_le _ _).trans (sum_le_sum (fun j _ => ht j))) 2).trans
  have hu := sum_mul_sq_le_sq_mul_sq (univ : Finset κ)
    (fun j => √(v j)) (fun j => √(c j))
  simp_rw [sq_sqrt (hv _),sq_sqrt (hc _)] at hu
  exact hu

end

/-! ## Central differences of averages -/

section
open Finset

variable {E G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup G] [Fintype ι] [Nonempty ι]

def av {X : Type*} (s : Finset X) (f : X → E) : E :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, f i

lemma av_norm {X : Type*} {s : Finset X} (hs : s.Nonempty)
    {f : X → E} {C : ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖av s f‖ ≤ C := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  rw [av,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hc]
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by simp))

lemma av_l2 {X : Type*} {s : Finset X} {r A : ℝ}
    (hr : 0 < r) (hc : (s.card : ℝ) = r^2) (ha : 0 ≤ A)
    {f : X → E} (h : ∑ i ∈ s, ‖f i‖^2 ≤ A^2) : ‖av s f‖ ≤ A / r := by
  have hsum : (∑ i ∈ s, ‖f i‖)^2 ≤ r^2 * A^2 := by
    calc
      _ ≤ (s.card : ℝ) * (∑ i ∈ s, ‖f i‖^2) := by
        simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
          (fun i => ‖f i‖)
      _ ≤ _ := by rw [hc]; exact mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have he : ‖∑ i ∈ s, f i‖ ≤ r * A := by
    apply (norm_sum_le _ _).trans
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow]
  rw [av, hc, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < r^2)]
  exact he.trans_eq (by field_simp)

def dd (f : G → E) (z y : G) : E := f y + f y - f (y + z) - f (y - z)

lemma av_dd (f : G → E) (s : Finset G) (z : G) :
    av s (dd f z) =
      av s f + av s f - av s (fun y => f (y+z)) - av s (fun y => f (y-z)) := by
  simp only [av,dd,sum_sub_distrib,sum_add_distrib,smul_sub,smul_add]

/-- The eight children of each grid point occur in four opposite pairs.
This identity also works for other equal weight symmetric stencils. -/
theorem refine_grid (f : G → E) (s t : Finset G) (z : ι → G)
    (hstep : av t f + av t f =
      av univ (fun i => av s (fun y => f (y+z i)) + av s (fun y => f (y-z i))))
    {C : ℝ} (h : ∀ i, ‖av s (dd f (z i))‖ ≤ C) :
    ‖av s f - av t f‖ ≤ C / 2 := by
  have hc := av_norm (s:=univ) (f:=fun i => av s (dd f (z i))) univ_nonempty
    (fun i _ => h i)
  have hi : av univ (fun i => av s (dd f (z i))) =
      av s f + av s f - (av t f + av t f) := by
    rw [hstep]
    simp_rw [av_dd,sub_sub]
    rw [av,card_univ,sum_sub_distrib,smul_sub,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by positivity : (Fintype.card ι : ℝ) ≠ 0)]
    simp [av]
  rw [hi,add_sub_add_comm,← two_smul ℝ,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hc
  linarith

end

/-! ## Dyadic cubes -/

section
open Finset

variable {E G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup G] [Fintype ι] [Nonempty ι]

omit [NormedSpace ℝ E] in
theorem telescope_av (a : ℕ → E) {B : ℝ} (n : ℕ)
    (h : ∀ j < n, ‖a j - a (j+1)‖ ≤ (√2)^j * B / 2) :
    ‖a 0‖ ≤ ‖a n‖ + (√2+1) * ((√2)^n-1) * B / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hv := ih (fun j hj => h j (by omega))
    have hu : ‖a n‖ ≤ ‖a n - a (n+1)‖ + ‖a (n+1)‖ := norm_le_norm_sub_add _ _
    rw [pow_succ]
    have he := congrArg (fun z : ℝ => z * (√2)^n * B)
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
    linarith only [hv,hu,h n (by omega),he]

lemma grid_size (j : ℕ) : (8:ℝ)^j = (((√2)^j)^3)^2 := by
  rw [← pow_mul, ← pow_mul, mul_comm j, pow_mul]
  congr 1
  rw [mul_comm 3, pow_mul, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- Finite, three-dimensional estimate for a vector of responses. The hypotheses
on the norms are packing inequalities at the original mark and at its central
second differences. Lattice cells only need to be disjoint at each fixed level. -/
theorem patch_response (f : G → E) (s : ℕ → Finset G) (z : ℕ → ι → G)
    (n : ℕ) {A B r : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 < r)
    (hc : ∀ j ≤ n, ((s j).card : ℝ) = r^2 * 8^j)
    (hstep : ∀ j < n, av (s (j+1)) f + av (s (j+1)) f =
      av univ (fun i => av (s j) (fun y => f (y+z j i)) +
                         av (s j) (fun y => f (y-z j i))))
    (h : ∑ y ∈ s n, ‖f y‖^2 ≤ (r * A)^2)
    (hd : ∀ j < n, ∀ i, ∑ y ∈ s j, ‖dd f (z j i) y‖^2 ≤ (r * ((2:ℝ)^j)^2 * B)^2) :
    ‖av (s 0) f‖ ≤ A / ((√2)^n)^3 + (√2+1) * ((√2)^n-1) * B / 2 := by
  have hc' : ∀ j ≤ n, ((s j).card : ℝ) = (r * ((√2)^j)^3)^2 := by
    intro j hj
    rw [hc j hj,mul_pow,← grid_size]
  have he := av_l2 (by positivity) (hc' n le_rfl) (by positivity) h
  rw [mul_div_mul_left _ _ hr.ne'] at he
  have hdiff : ∀ j < n, ‖av (s j) f - av (s (j+1)) f‖ ≤ (√2)^j * B / 2 := by
    intro j hj
    refine refine_grid _ _ _ _ (hstep j hj) (fun i => ?_)
    apply (av_l2 (by positivity) (hc' j hj.le) (by positivity) (hd j hj i)).trans_eq
    rw [div_eq_iff (by positivity : r * ((√2)^j)^3 ≠ 0)]
    have hid : (2:ℝ)^j = ((√2)^j)^2 := by
      rw [← pow_mul, mul_comm j, pow_mul, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [hid]
    ring
  have hu := telescope_av (fun j => av (s j) f) n hdiff
  exact hu.trans (add_le_add_left he _)

end

/-! ## The spherical average of a spatial difference -/

section
open Set

lemma nonneg_on_pi (f d : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x)
    (hz : f 0 = 0)
    (hd : ∀ x ∈ Icc 0 π, 0 ≤ d x) :
    ∀ x ∈ Icc 0 π, 0 ≤ f x := by
  have hm : MonotoneOn f (Icc 0 π) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 π) (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (f' := d) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => hd x (interior_subset hx))
  intro x hx
  exact hz ▸ hm (left_mem_Icc.mpr pi_pos.le) hx hx.1

theorem sinc_control (x : ℝ) (hx : 0 ≤ x) :
    3 * sin x ≤ x * (2 + cos x) := by
  by_cases hu : x ≤ π
  · have h₁ : ∀ r ∈ Icc 0 π, 0 ≤ sin r - r * cos r := by
      refine nonneg_on_pi (fun r => sin r - r * cos r)
        (fun r => r * sin r) ?_ (by simp) (fun r h => mul_nonneg h.1
          (sin_nonneg_of_nonneg_of_le_pi h.1 h.2))
      intro r
      convert (hasDerivAt_sin r).sub ((hasDerivAt_id' r).mul (hasDerivAt_cos r)) using 1
      ring
    have h₂ : ∀ r ∈ Icc 0 π, 0 ≤ 2 - 2 * cos r - r * sin r := by
      refine nonneg_on_pi (fun r => 2 - 2 * cos r - r * sin r)
        _ ?_ (by simp) h₁
      intro r
      convert (((hasDerivAt_cos r).const_mul 2).const_sub 2).sub
        ((hasDerivAt_id' r).mul (hasDerivAt_sin r)) using 1
      ring
    apply sub_nonneg.mp
    refine nonneg_on_pi (fun r => r * (2 + cos r) - 3 * sin r)
      _ ?_ (by simp) h₂ x ⟨hx,hu⟩
    intro r
    convert ((hasDerivAt_id' r).mul ((hasDerivAt_cos r).const_add 2)).sub
      ((hasDerivAt_sin r).const_mul 3) using 1
    ring
  · linarith only [hu,pi_gt_three,sin_le_one x,
      mul_le_mul_of_nonneg_left (neg_one_le_cos x) hx]

def w (r : ℝ) := if r = 0 then 0 else 1 - sin r / r

/-- r w'(r) ≤ 2 w(r) for the spherical average of the unit spatial difference. -/
theorem angular_upper {r : ℝ} (hr : 0 ≤ r) :
    1 - cos r - w r ≤ 2 * w r := by
  rcases hr.eq_or_lt with h|h
  · simp [← h,w]
  rw [w,ite_eq_right h.ne']
  field_simp
  linarith only [sinc_control r hr]

/-- Comparison with the centered finite difference at spacing two. -/
theorem finite_time_weight {E : ℝ} (he : 0 ≤ E) :
    4 * E^2 ≤ exp (2*E) - 2 + exp (-(2*E)) := by
  have h := pow_le_pow_left₀ he (self_le_sinh_iff.mpr he) 2
  rw [sinh_eq] at h
  have hz : exp E * exp (-E) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [neg_mul_eq_mul_neg,two_mul, two_mul (-E), exp_add, exp_add]
  linarith only [h,hz]

end

/-! ## Stress shell moments -/

section
open MeasureTheory

theorem w_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ w r := by
  rcases hr.eq_or_lt with h|h
  · simp [← h,w]
  rw [w,ite_eq_right h.ne',sub_nonneg]
  exact (div_le_one h).mpr (sin_le hr)

lemma drop_slope {E : ℝ} (h : 0 ≤ E) :
    0 ≤ 2*E/(exp (2*E)-1) ∧ 2*E/(exp (2*E)-1) ≤ 1 := by
  have he : 2*E ≤ exp (2*E)-1 := by linarith only [add_one_le_exp (2*E)]
  have hp := le_trans (by positivity : 0 ≤ 2*E) he
  exact ⟨div_nonneg (by positivity) hp,div_le_one_of_le₀ he hp⟩

def slope (E r : ℝ) := (2*E/(exp (2*E)-1)) * (r^2 / E^2)
def slope' (E r : ℝ) := (1 + 2*E/(exp (2*E)-1)) * (r^2 / E^2)

theorem slope_bounds {E r : ℝ} (h : 0 ≤ r) (he : r ≤ E) :
    slope E r ≤ 1 ∧ slope' E r ≤ 2 := by
  have hm := div_le_one_of_le₀ (pow_le_pow_left₀ h he 2) (sq_nonneg _)
  have hu := drop_slope (h.trans he)
  unfold slope slope'
  refine ⟨?_,?_⟩
  · exact (mul_le_of_le_one_right hu.1 hm).trans hu.2
  · exact (mul_le_of_le_one_right (by linarith only [hu] : 0 ≤ 1+2*E/(exp (2*E)-1))
      hm).trans (by linarith only [hu])

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Pointwise angular and radial control under a positive integral. -/
theorem shell_integral {r f d : X → ℝ} {a b : ℝ}
    (hr : ∀ x, 0 ≤ r x) (hf : ∀ x, 0 ≤ f x) (hd : ∀ x, d x ≤ b)
    (hi : Integrable (fun x => f x * w (r x)) μ)
    (hj : Integrable (fun x => f x * ((a + d x) * w (r x) +
      (1 - cos (r x) - w (r x)))) μ) :
    (∫ x, f x * ((a + d x) * w (r x) + (1 - cos (r x) - w (r x))) ∂μ) ≤
    (a+b+2) * ∫ x, f x * w (r x) ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono hj (hi.const_mul _) (fun x => ?_)
  dsimp only
  rw [mul_left_comm (a+b+2)]
  apply mul_le_mul_of_nonneg_left _ (hf x)
  linarith only [angular_upper (hr x),
    mul_le_mul_of_nonneg_right (hd x) (w_nonneg (hr x))]

/-- The measure includes the Laplace factor and the one-unit loss. The two
radial integration by parts identities are explicit inputs. The result uses
only the centered second time difference of the loss. -/
theorem shell_fourth {r E : X → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x, 0 ≤ r x ∧ r x ≤ E x)
    (hi : Integrable (fun x => E x * (r x)^2 * w (r x)) μ)
    (hj : Integrable (fun x => (E x)^2 * w (r x)) μ)
    (hk : Integrable (fun x => (exp (2*E x) - 2 + exp (-(2*E x))) * w (r x)) μ)
    (hu : Integrable (fun x => E x * (r x)^2 * ((9 + slope (E x) (r x)) *
      w (r x) + (1 - cos (r x) - w (r x)))) μ)
    (hv : Integrable (fun x => (E x)^2 * ((7 + slope' (E x) (r x)) *
      w (r x) + (1 - cos (r x) - w (r x)))) μ)
    (h₁ : t * (∫ x, (r x)^4 * w (r x) ∂μ) =
      ∫ x, E x * (r x)^2 * ((9 + slope (E x) (r x)) * w (r x) +
      (1 - cos (r x) - w (r x))) ∂μ)
    (h₂ : t * (∫ x, E x * (r x)^2 * w (r x) ∂μ) =
      ∫ x, (E x)^2 * ((7 + slope' (E x) (r x)) * w (r x) +
      (1 - cos (r x) - w (r x))) ∂μ) :
    t^2 * (∫ x, (r x)^4 * w (r x) ∂μ) ≤
      33 * ∫ x, (exp (2*E x) - 2 + exp (-(2*E x))) * w (r x) ∂μ := by
  have he (x : X) := (h x).1.trans (h x).2
  have hs (x : X) := slope_bounds (h x).1 (h x).2
  have h₃ := shell_integral (fun x => (h x).1)
    (fun x => mul_nonneg (he x) (sq_nonneg (r x))) (fun x => (hs x).1) hi hu
  have h₄ := shell_integral (fun x => (h x).1)
    (fun x => sq_nonneg (E x)) (fun x => (hs x).2) hj hv
  rw [← h₁] at h₃
  rw [← h₂] at h₄
  have h₅ : 4 * (∫ x, (E x)^2 * w (r x) ∂μ) ≤
      ∫ x, (exp (2*E x) - 2 + exp (-(2*E x))) * w (r x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hj.const_mul _) hk (fun x => ?_)
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (finite_time_weight (he x)) (w_nonneg (h x).1)
  linarith only [mul_le_mul_of_nonneg_left h₃ ht,h₄,h₅]

end

end YMMassGap.QuantumRigidity.GTGPacking
