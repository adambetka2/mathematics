module

public import MassGap.ContinuumTarget.Fields

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Gromov.Physics
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

theorem cone_norm {x : X} (hx : 0 ≤ mink x x) : ‖x‖ ≤ |x 0| := by
  norm_num [mink, sign, Fin.sum_univ_four] at hx
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← sq_le_sq]
  fin_cases i <;> norm_num <;>
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

theorem causal_bound {x y : X} (h : 0 ≤ mink (x-y) (x-y)) :
    ‖x‖ ≤ |x 0| + 2 * ‖y‖ := by
  calc
    ‖x‖ ≤ ‖x-y‖ + ‖y‖ := norm_le_norm_sub_add _ _
    _ ≤ |(x-y) 0| + ‖y‖ := add_le_add_left (cone_norm h) _
    _ ≤ |x 0| + 2 * ‖y‖ := by
      have e := norm_le_pi_norm y 0
      have u := norm_sub_le (x 0) (y 0)
      simp only [Pi.sub_apply, Real.norm_eq_abs] at e u ⊢
      linarith only [e,u]

def Plateau (χ : Cutoff) (q : Test) (m : ℝ) : Prop :=
  ∀ x : X, ‖x‖ ≤ |x 0| + m → q x = (χ.time (x 0) : ℂ)

theorem reference_plateau (χ : Cutoff) (m : ℝ) :
    ∀ᶠ R in atTop, Plateau χ (χ.test R) m := by
  obtain ⟨T,hT⟩ := χ.compact_time.isCompact.isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (T+m)] with R hR hm
  intro x hx
  rw [χ.shape R hR x]
  by_cases hz : χ.time (x 0) = 0
  · simp [hz]
  have hu : |x 0| ≤ T := by
    rw [← Real.norm_eq_abs]
    exact hT _ (subset_closure hz)
  have hr : 0 < R := zero_lt_one.trans_le hR
  have he : ‖fun i : Fin 3 => x i.succ / R‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [norm_div,Real.norm_of_nonneg hr.le,div_le_iff₀ hr,one_mul]
    exact (norm_le_pi_norm x i.succ).trans (hx.trans ((add_le_add_left hu m).trans hm))
  rw [χ.plateau _ he]
  simp

theorem spacelike_of_plateau {χ : Cutoff} {a b f : Test} {m R : ℝ}
    (ha : Plateau χ a m) (hb : Plateau χ b m)
    (hf : ∀ y ∈ tsupport f, ‖y‖ ≤ R) (hR : 2*R < m) : Spacelike (a-b) f := by
  have hsub : tsupport (a-b : Test) ⊆ {x : X | |x 0| + m ≤ ‖x‖} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) continuous_norm)
    intro x hx
    change |x 0| + m ≤ ‖x‖
    by_contra! h
    change (a-b) x ≠ 0 at hx
    exact hx (by rw [sub_apply, ha _ h.le, hb _ h.le, sub_self])
  intro x hx y hy
  by_contra! h
  have hu : |x 0| + m ≤ ‖x‖ := hsub hx
  linarith only [hu,causal_bound h,hf y hy,hR]

structure Profiles where
  χ : ℕ → Cutoff
  q : ℕ → Test
  margin : ℕ → ℝ
  grows : Tendsto margin atTop atTop
  plateau : ∀ j, Plateau (χ j) (q j) (margin j)

theorem Profiles.causal (P : Profiles) {f : Test} (hf : HasCompactSupport f) :
    ∀ᶠ j in atTop, ∀ᶠ R in atTop, Spacelike (P.q j - (P.χ j).test R) f := by
  obtain ⟨A,hA⟩ := hf.isCompact.isBounded.exists_norm_le
  filter_upwards [P.grows.eventually (eventually_gt_atTop (2*A))] with j hj
  filter_upwards [reference_plateau (P.χ j) (P.margin j)] with R hR
  exact spacelike_of_plateau (P.plateau j) hR hA hj

end YMMassGap.AxisContinuum
