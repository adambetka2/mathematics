module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Order.Filter.Curry
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Bounded replacements in stress-innovation.md §4, equations (5)–(7)

F and U k denote predictions on both pins, P the near-pin subspace.
The error in (7) is the norm of the difference of the predictions.
Extended limsups allow an unbounded error on intermediate meshes.
Each replacement can have its own bound, support and cutoff threshold.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ENNReal
namespace YMMassGap.StressReplacement

def ordered : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

def error (e : ℕ × ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun j : ℕ => limsup (fun n : ℕ => ENNReal.ofReal (e (j,n))) atTop) atTop

theorem error_eventually {e : ℕ × ℕ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (h : error e < ENNReal.ofReal δ) : ∀ᶠ i in ordered, e i < δ := by
  unfold error at h
  rw [ordered, eventually_curry_iff]
  filter_upwards [eventually_lt_of_limsup_lt h] with j hj
  filter_upwards [eventually_lt_of_limsup_lt hj] with n hn
  exact (ENNReal.ofReal_lt_ofReal_iff hd).mp hn

theorem residual_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (P : Submodule ℂ V) [P.HasOrthogonalProjection] (F U : V) :
    ‖F - P.starProjection F‖ ≤ ‖F-U‖ + ‖U - P.starProjection U‖ := by
  have h := Pᗮ.norm_starProjection_apply_le (F-U)
  rw [P.starProjection_orthogonal, map_sub] at h
  change ‖(F - P.starProjection F) - (U - P.starProjection U)‖ ≤ ‖F-U‖ at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left h _)

/-- The last inequality of (5), with support ratio s/T bounded by C/R.
For fixed physical support s/h this follows from 2T = Rh. -/
theorem bounded_limit {R L ratio d : ℕ × ℕ → ℝ} {b C : ℝ}
    (trace : Tendsto (fun i => L i / R i) ordered (𝓝 0))
    (bounds : ∀ᶠ i in ordered, 0 ≤ L i ∧ ratio i ≤ C / R i ∧
      0 ≤ d i ∧ d i ^ 2 ≤ 4 * b^2 * ratio i * L i) :
    Tendsto d ordered (𝓝 0) := by
  have h := trace.const_mul (4 * b^2 * C)
  rw [mul_zero] at h
  have sq : Tendsto (fun i => d i ^ 2) ordered (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun i => sq_nonneg _) ?_
    filter_upwards [bounds] with i hi
    apply hi.2.2.2.trans
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi.2.1 (by positivity : 0 ≤ 4*b^2)) hi.1).trans_eq
    simp only [div_eq_mul_inv]
    ring
  have t := sq.sqrt
  rw [Real.sqrt_zero] at t
  apply t.congr'
  filter_upwards [bounds] with i hi using Real.sqrt_sq hi.2.2.1

variable {E : ℕ × ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  (P : ∀ i, Submodule ℂ (E i)) [∀ i, (P i).HasOrthogonalProjection]
  (F : ∀ i, E i) (U : ℕ → ∀ i, E i)

/-- Choose k after fixing the tolerance, before choosing the period or mesh. -/
theorem replacement
    (approx : Tendsto (fun k => error (fun i => ‖F i - U k i‖)) atTop (𝓝 0))
    (fixed : ∀ k, Tendsto (fun i => ‖U k i - (P i).starProjection (U k i)‖) ordered (𝓝 0)) :
    Tendsto (fun i => ‖F i - (P i).starProjection (F i)‖) ordered (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (norm_nonneg _)
  · intro δ hd
    have half := half_pos hd
    obtain ⟨k,hk⟩ := (approx.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr half))).exists
    filter_upwards [error_eventually half hk, (fixed k).eventually (gt_mem_nhds half)]
      with i hi hj
    exact (residual_bound (P i) (F i) (U k i)).trans_lt
      ((add_lt_add hi hj).trans_eq (add_halves δ))

/-- The sublinear log trace (6) and reflected approximation (7) remove
the far pin, assuming the bounded-mark estimate (5) for each k. -/
theorem remove_far_pin {R L : ℕ × ℕ → ℝ}
    (trace : Tendsto (fun i => L i / R i) ordered (𝓝 0))
    (approx : Tendsto (fun k => error (fun i => ‖F i - U k i‖)) atTop (𝓝 0))
    (finite : ∀ k, ∃ (b C : ℝ) (ratio : ℕ × ℕ → ℝ), ∀ᶠ i in ordered,
      0 ≤ L i ∧ ratio i ≤ C / R i ∧
      ‖U k i - (P i).starProjection (U k i)‖^2 ≤ 4 * b^2 * ratio i * L i) :
    Tendsto (fun i => ‖F i - (P i).starProjection (F i)‖) ordered (𝓝 0) := by
  apply replacement P F U approx
  intro k
  obtain ⟨b,C,r,h⟩ := finite k
  apply bounded_limit (ratio := r) (C := C) (b := b) trace
  filter_upwards [h] with i hi using ⟨hi.1,hi.2.1,norm_nonneg _,hi.2.2⟩

end YMMassGap.StressReplacement
