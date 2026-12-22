module

public import MassGap.WeakCoupling.BlockStepBox

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.CoarseFlux

namespace YMMassGap.WeakCoupling

def aim (y : Fin 3 → ℝ) : SU2 :=
  if h : √(∑ b, y b ^ 2) = 0 then 1 else
    ⟨![0, y 0 / √(∑ b, y b ^ 2), y 1 / √(∑ b, y b ^ 2), y 2 / √(∑ b, y b ^ 2)], by
      have s : √(∑ b, y b ^ 2) ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_three]
      simp only [Matrix.cons_val]
      field_simp
      linarith⟩

lemma aim_coord (u : SU2) (y : Fin 3 → ℝ) (i : Fin 4) :
    ∑ b, y b * (u * unit b).1 i = √(∑ b, y b ^ 2) * (u * aim y).1 i := by
  have key : ∀ (b : Fin 3), (u * unit b).1 i = SU2.qmul u.1 (su2ExpAxis b (π / 2)).1 i := fun _ => rfl
  by_cases h : √(∑ b, y b ^ 2) = 0
  · have z : ∀ b, y b = 0 := fun b => by
      have n : ∑ b, y b ^ 2 = 0 := (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h
      exact pow_eq_zero_iff two_ne_zero |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp n b (Finset.mem_univ b))
    simp [z]
  · have e : (u * aim y).1 i = SU2.qmul u.1 ![0, y 0 / √(∑ b, y b ^ 2), y 1 / √(∑ b, y b ^ 2),
        y 2 / √(∑ b, y b ^ 2)] i := by
      unfold aim
      rw [dite_eq_right h]
      rfl
    rw [e, Fin.sum_univ_three, key, key, key]
    generalize √(∑ b, y b ^ 2) = r at h
    fin_cases i <;>
      simp [SU2.qmul, su2ExpAxis, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> field_simp <;> ring

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma LinearIn.combine {e : Link4 L T} {f : Config4 L T → ℝ} (h : LinearIn e f) (U : Config4 L T)
    (y : Fin 3 → ℝ) : ∑ b, y b * WeakCoupling.shift e b f U =
      √(∑ b, y b ^ 2) * f (Function.update U e (U e * aim y)) := by
  obtain ⟨c, hc⟩ := h U
  unfold WeakCoupling.shift
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, ← aim_coord, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem second_block_le (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {p : Fin 4 × Fin 4}
    (hp : p.1 ≠ p.2) (e e' : Link4 L T) (U : Config4 L T) (y z : Fin 3 → ℝ) :
    |∑ a, ∑ b, second e' b e a x p U * y a * z b| ≤
      if e ∈ links x p ∧ e' ∈ links x p then √(∑ a, y a ^ 2) * √(∑ b, z b ^ 2) else 0 := by
  unfold second
  split_ifs with h
  · have e1 : ∑ a, ∑ b, shift e' b (shift e a (trace x p)) U * y a * z b =
        √(∑ b, z b ^ 2) * (√(∑ a, y a ^ 2) * trace x p (Function.update
          (Function.update U e' (U e' * aim z)) e (Function.update U e' (U e' * aim z) e * aim y))) := by
      rw [← (trace_linearIn hL hT hp h.1).combine, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have k := ((trace_linearIn hL hT hp h.2).shift (e' := e) a).combine U z
      rw [mul_left_comm, ← k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e1, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_trace_le _ _ _)
  · simp

lemma plaquetteAction_D1 (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {p : Fin 4 × Fin 4}
    (hp : p.1 ≠ p.2) (i : Direction L T) :
    (plaquetteAction x p).D1 i = fun U => -1 * first i.1 i.2 x p U := by
  have d := (plaquetteAction x p).h1 i
  rw [plaquetteAction_S] at d
  have c := link_add (link_const (e := i.1) (a := i.2) (L := L) (T := T) 1)
    (link_scale (-1) (trace_hasDeriv hL hT x hp i.1 i.2))
  have same : (fun U : Config4 L T => 1 + -1 * trace x p U) =
      fun U => 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2) := funext fun U => by
    unfold trace; ring
  rw [same] at c
  rw [link_unique d c]
  funext U
  ring

lemma plaquetteAction_D2 (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {p : Fin 4 × Fin 4}
    (hp : p.1 ≠ p.2) (i j : Direction L T) (U : Config4 L T) :
    (plaquetteAction x p).D2 i j U = -second i.1 i.2 j.1 j.2 x p U := by
  have d := (plaquetteAction x p).h2 i j
  rw [plaquetteAction_D1 hL hT x hp j] at d
  rw [link_unique d (link_scale (-1) (first_hasDeriv hL hT x hp j.1 j.2 i.1 i.2))]
  ring

theorem plaquette_block_le (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {p : Fin 4 × Fin 4}
    (hp : p.1 ≠ p.2) (e e' : Link4 L T) (U : Config4 L T) (y z : Fin 3 → ℝ) :
    |∑ a, ∑ b, (plaquetteAction x p).bend U (e, a) (e', b) * y a * z b| ≤
      if e ∈ links x p ∧ e' ∈ links x p then √(∑ a, y a ^ 2) * √(∑ b, z b ^ 2) else 0 := by
  have h1 := second_block_le hL hT x hp e e' U y z
  have h2 := second_block_le hL hT x hp e' e U z y
  have swap : ∑ a, ∑ b, second e b e' a x p U * z a * y b =
      ∑ a, ∑ b, second e a e' b x p U * y a * z b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [swap] at h2
  have split : ∑ a, ∑ b, (plaquetteAction x p).bend U (e, a) (e', b) * y a * z b =
      -(1 / 2) * ∑ a, ∑ b, second e' b e a x p U * y a * z b +
        -(1 / 2) * ∑ a, ∑ b, second e a e' b x p U * y a * z b := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold SmoothAction.bend
    rw [plaquetteAction_D2 hL hT x hp, plaquetteAction_D2 hL hT x hp]
    ring
  rw [split]
  simp only [and_comm (a := e' ∈ links x p), mul_comm √(∑ b, z b ^ 2)] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma stiffness_offset {A B : SmoothAction L T} {r : ℝ} (same : ∀ U, A.S U = B.S U + r)
    (U : Config4 L T) (v : Direction L T → ℝ) : A.stiffness U v = B.stiffness U v := by
  have d1 : A.D1 = B.D1 := funext fun i => by
    have h := A.h1 i
    rw [funext same] at h
    rw [link_unique h (link_add (B.h1 i) (link_const r))]
    simp only [add_zero]
  have d2 : A.D2 = B.D2 := funext fun i => funext fun j => by
    have h := A.h2 i j
    rw [d1] at h
    exact link_unique h (B.h2 i j)
  unfold SmoothAction.stiffness SmoothAction.bend
  rw [d2]

def pinAction (V : Config4 L T) (c : Link4 L T) : SmoothAction (2 * L) (2 * T) :=
  actionOf (fun U => 1 - SU2.normTrace ((V c)⁻¹ * coarseStraightMap4 U c))
    (smooth_defect (smooth_product (smooth_fixed 4 (V c)⁻¹) (smooth_product
      (smooth_link 4 (liftCorner4 c.1, c.2)) (smooth_link 4 (stepSite4 (liftCorner4 c.1) c.2, c.2)))))

lemma pinAction_S (V : Config4 L T) (c : Link4 L T) : (pinAction V c).S = fun U =>
    1 - SU2.normTrace ((V c)⁻¹ * coarseStraightMap4 U c) := actionOf_S _

lemma pinAction_free (V : Config4 L T) (c : Link4 L T) {e : Link4 (2 * L) (2 * T)}
    (h1 : e ≠ (liftCorner4 c.1, c.2)) (h2 : e ≠ far c) : FreeOf e (pinAction V c).S := by
  intro U g
  rw [pinAction_S]
  unfold far at h2
  simp only [coarseStraightMap4, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]

theorem blockAction_stiffness (β lam : ℝ) (V : Config4 L T) (U : Fine L T)
    (v : Direction (2 * L) (2 * T) → ℝ) : (blockAction β lam V).stiffness U v =
      β * ∑ x, ∑ p ∈ plaqPairs4, (plaquetteAction x p).stiffness U v +
        lam * ∑ c, (pinAction V c).stiffness U v := by
  have same : ∀ W, (blockAction β lam V).S W =
      (((SmoothAction.sum Finset.univ fun x : Site4 (2 * L) (2 * T) => SmoothAction.sum plaqPairs4
        fun p => plaquetteAction x p).scale β).add
          ((SmoothAction.sum Finset.univ (pinAction V)).scale lam)).S W +
        (-(β * ∑ _x : Site4 (2 * L) (2 * T), ∑ _p ∈ plaqPairs4, (1 : ℝ)) -
          lam * ∑ _c : Link4 L T, (1 : ℝ)) := by
    intro W
    change _ = β * (∑ x, ∑ p ∈ plaqPairs4, (plaquetteAction x p).S W) +
      lam * (∑ c, (pinAction V c).S W) + _
    rw [blockAction_S]
    simp_rw [plaquetteAction_S, pinAction_S, Finset.sum_sub_distrib]
    unfold wilsonAction4
    ring
  rw [stiffness_offset same, SmoothAction.stiffness_add, SmoothAction.stiffness_scale,
    SmoothAction.stiffness_scale, SmoothAction.stiffness_sum, SmoothAction.stiffness_sum]
  simp_rw [SmoothAction.stiffness_sum]

end YMMassGap.WeakCoupling
