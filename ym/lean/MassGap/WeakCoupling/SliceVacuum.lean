module

public import MassGap.WeakCoupling.SliceGap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

attribute [local irreducible] cubeLinks cubeFaces freeLinks

lemma unit_trace (a b : Fin 3) :
    SU2.normTrace (unit a * unit b) = if a = b then -1 else 0 := by
  change SU2.qmul (su2ExpAxis a (π / 2)).1 (su2ExpAxis b (π / 2)).1 0 = _
  fin_cases a <;> fin_cases b <;>
    simp [SU2.qmul, su2ExpAxis, Real.cos_pi_div_two, Real.sin_pi_div_two]

lemma unit_inverse_trace (a b : Fin 3) :
    SU2.normTrace (unit a * (unit b)⁻¹) = if a = b then 1 else 0 := by
  change SU2.qmul (su2ExpAxis a (π / 2)).1 (SU2.qconj (su2ExpAxis b (π / 2)).1) 0 = _
  fin_cases a <;> fin_cases b <;>
    simp [SU2.qmul, SU2.qconj, su2ExpAxis, Real.cos_pi_div_two, Real.sin_pi_div_two]

def orientation (x : Site4 L T) (p : Fin 4 × Fin 4) (e : Link4 L T) : ℝ :=
  if e = (x, p.1) ∨ e = (stepSite4 x p.1, p.2) then 1
  else if e = (stepSite4 x p.2, p.1) ∨ e = (x, p.2) then -1 else 0

lemma vacuum_second (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {p : Fin 4 × Fin 4} (hp : p.1 ≠ p.2)
    (e e' : Link4 L T) (a b : Fin 3) : second e' b e a x p (fun _ => 1) =
      if a = b then -(orientation x p e * orientation x p e') else 0 := by
  have s1 : stepSite4 x p.1 ≠ x := stepSite4_ne_self hL hT x p.1
  have s2 : stepSite4 x p.2 ≠ x := stepSite4_ne_self hL hT x p.2
  have n12 : ((x, p.1) : Link4 L T) ≠ (stepSite4 x p.1, p.2) := fun h => hp (Prod.ext_iff.mp h).2
  have n13 : ((x, p.1) : Link4 L T) ≠ (stepSite4 x p.2, p.1) := fun h => s2 (Prod.ext_iff.mp h).1.symm
  have n14 : ((x, p.1) : Link4 L T) ≠ (x, p.2) := fun h => hp (Prod.ext_iff.mp h).2
  have n23 : ((stepSite4 x p.1, p.2) : Link4 L T) ≠ (stepSite4 x p.2, p.1) := fun h =>
    hp (Prod.ext_iff.mp h).2.symm
  have n24 : ((stepSite4 x p.1, p.2) : Link4 L T) ≠ (x, p.2) := fun h => s1 (Prod.ext_iff.mp h).1
  have n34 : ((stepSite4 x p.2, p.1) : Link4 L T) ≠ (x, p.2) := fun h => hp (Prod.ext_iff.mp h).2
  have absent : ∀ {d : Link4 L T}, d ∉ links x p → orientation x p d = 0 := by
    intro d h
    simp only [links, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    unfold orientation
    rw [ite_eq_right (not_or.mpr ⟨h.1, h.2.1⟩), ite_eq_right (not_or.mpr ⟨h.2.2.1, h.2.2.2⟩)]
  by_cases h : e ∈ links x p
  · by_cases h' : e' ∈ links x p
    · have o1 : orientation x p (x, p.1) = 1 := ite_eq_left (Or.inl rfl)
      have o2 : orientation x p (stepSite4 x p.1, p.2) = 1 := ite_eq_left (Or.inr rfl)
      have o3 : orientation x p (stepSite4 x p.2, p.1) = -1 :=
        (ite_eq_right (not_or.mpr ⟨n13.symm, n23.symm⟩)).trans (ite_eq_left (Or.inl rfl))
      have o4 : orientation x p (x, p.2) = -1 :=
        (ite_eq_right (not_or.mpr ⟨n14.symm, n24.symm⟩)).trans (ite_eq_left (Or.inr rfl))
      have flip : ∀ g k : SU2, SU2.normTrace (g⁻¹ * k⁻¹) = SU2.normTrace (k * g) := fun g k => by
        rw [← mul_inv_rev, SU2.normTrace_inv]
      unfold second
      rw [ite_eq_left ⟨h, h'⟩]
      unfold shift trace plaquetteHol4
      simp only [links, Finset.mem_insert, Finset.mem_singleton] at h h'
      rcases h with rfl | rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl | rfl <;>
        simp only [o1, o2, o3, o4, Function.update_self, Function.update_of_ne, ne_eq, n12, n13, n14,
          n23, n24, n34, n12.symm, n13.symm, n14.symm, n23.symm, n24.symm, n34.symm,
          not_false_eq_true, one_mul, mul_one, inv_one, flip, unit_trace, unit_inverse_trace,
          SU2.normTrace_inv, eq_comm (a := b) (b := a)] <;>
        split_ifs <;> norm_num
    · rw [absent h', mul_zero, neg_zero, ite_self]
      exact ite_eq_right fun k => h' k.2
  · rw [absent h, zero_mul, neg_zero, ite_self]
    exact ite_eq_right fun k => h k.1

theorem vacuum_plaquette (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {p : Fin 4 × Fin 4}
    (hp : p.1 ≠ p.2) (v : Direction L T → ℝ) : (plaquetteAction x p).stiffness (fun _ => 1) v =
      ∑ a, (∑ e, orientation x p e * v (e, a)) ^ 2 := by
  have d1 : ∀ (e : Link4 L T) (a : Fin 3),
      (plaquetteAction x p).D1 (e, a) = fun U => 0 + -1 * first e a x p U := by
    intro e a
    have d := (plaquetteAction x p).h1 (e, a)
    rw [plaquetteAction_S, show (fun U : Config4 L T => 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)) =
      fun U => 1 + -1 * trace x p U from funext fun U => by unfold trace; ring] at d
    exact link_unique d (link_add (link_const 1) (link_scale (-1) (trace_hasDeriv hL hT x hp e a)))
  have d2 : ∀ (e' e : Link4 L T) (b a : Fin 3) (U : Config4 L T),
      (plaquetteAction x p).D2 (e', b) (e, a) U = 0 + -1 * second e' b e a x p U := by
    intro e' e b a U
    have d := (plaquetteAction x p).h2 (e', b) (e, a)
    rw [d1 e a] at d
    exact congrFun (link_unique d (link_add (link_const 0)
      (link_scale (-1) (first_hasDeriv hL hT x hp e a e' b)))) U
  have entry : ∀ (e e' : Link4 L T) (a b : Fin 3),
      (plaquetteAction x p).bend (fun _ => 1) (e, a) (e', b) =
        if a = b then orientation x p e * orientation x p e' else 0 := by
    intro e e' a b
    unfold SmoothAction.bend
    rw [d2, d2, vacuum_second hL hT x hp, vacuum_second hL hT x hp]
    by_cases h : a = b
    · subst h; simp only [ite_true]; ring
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
  unfold SmoothAction.stiffness
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp only [entry, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a)]
  ring

lemma vacuum_face {s : Site4 8 1} (h : Low s) {p : Fin 4 × Fin 4} (hp : p ∈ spacePairs)
    (v : Direction 8 1 → ℝ) : 0 ≤ (plaquetteAction s p).stiffness (fun _ => 1) v := by
  let x : Site4 8 2 := (0, 0, 0, 0)
  have inj := placeLink_injective le_rfl x
  have ne : p.1 ≠ p.2 := by revert p; decide
  have pulled := SmoothAction.pull_stiffness inj (plaquette_pull x h hp) (fun _ => 1)
    (Function.extend (carry (placeLink x)) v 0)
  have same : (fun j => Function.extend (carry (placeLink x)) v 0 (carry (placeLink x) j)) = v :=
    funext fun j => (carry_injective inj).extend_apply _ _ _
  rw [same] at pulled
  change _ = (plaquetteAction s p).stiffness (fun _ => 1) v at pulled
  rw [← pulled, vacuum_plaquette (by norm_num) le_rfl _ ne]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vacuum_resting (δ : ℝ) (v : Direction 8 1 → ℝ) :
    2 * ∑ e ∈ cubeLinks, ∑ a, v (e, a) ^ 2 ≤
      ∑ e ∈ cubeLinks, 2 * SU2.normTrace ((fun _ => 1 : Config4 8 1) e) * ∑ a, v (e, a) ^ 2 +
        2 * ∑ q ∈ cubeFaces, (plaquetteAction q.1 q.2).stiffness (fun _ => 1) v +
        δ * (∑ e ∈ cubeLinks, ∑ a, v (e, a) ^ 2) *
          -∑ i ∈ freeSpace, ∑ k ∈ freeSpace,
            (0 : Direction 8 1 → Direction 8 1 → ℝ) i k * (sliceAction 8 1).D2 i k (fun _ => 1) := by
  have faces : 0 ≤ ∑ q ∈ cubeFaces, (plaquetteAction q.1 q.2).stiffness (fun _ => 1) v :=
    Finset.sum_nonneg fun q hq => vacuum_face (within_low (cube_within (mem_cubeFaces.mp hq).2.1))
      (mem_cubeFaces.mp hq).1 v
  simp only [SU2.normTrace_one, Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, mul_zero,
    add_zero, mul_one]
  rw [← Finset.mul_sum]
  linarith

end YMMassGap.WeakCoupling
