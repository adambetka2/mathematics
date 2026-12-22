module

public import MassGap.ScaleAnomaly.CoarseFlux

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

def unit (a : Fin 3) : SU2 := su2ExpAxis a (π / 2)

lemma mul_exp_coord (u : SU2) (a : Fin 3) (s : ℝ) (i : Fin 4) :
    (u * su2ExpAxis a s).1 i = Real.cos s * u.1 i + Real.sin s * (u * unit a).1 i := by
  change SU2.qmul u.1 (su2ExpAxis a s).1 i =
    Real.cos s * u.1 i + Real.sin s * SU2.qmul u.1 (su2ExpAxis a (π / 2)).1 i
  fin_cases a <;> fin_cases i <;>
    simp [SU2.qmul, su2ExpAxis, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring

lemma mul_unit_linear (a : Fin 3) (c : Fin 4 → ℝ) :
    ∃ d : Fin 4 → ℝ, ∀ g : SU2, ∑ i, c i * (g * unit a).1 i = ∑ i, d i * g.1 i := by
  have key : ∀ (g : SU2) (i : Fin 4), (g * unit a).1 i = SU2.qmul g.1 (su2ExpAxis a (π / 2)).1 i :=
    fun _ _ => rfl
  fin_cases a
  · refine ⟨![c 1, -c 0, -c 3, c 2], fun g => ?_⟩
    simp only [key, Fin.sum_univ_four]
    simp [SU2.qmul, su2ExpAxis, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  · refine ⟨![c 2, c 3, -c 0, -c 1], fun g => ?_⟩
    simp only [key, Fin.sum_univ_four]
    simp [SU2.qmul, su2ExpAxis, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  · refine ⟨![c 3, -c 2, c 1, -c 0], fun g => ?_⟩
    simp only [key, Fin.sum_univ_four]
    simp [SU2.qmul, su2ExpAxis, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

lemma trace_linear (P Q : SU2) :
    ∃ c : Fin 4 → ℝ, ∀ g : SU2, SU2.normTrace (P * g * Q) = ∑ i, c i * g.1 i := by
  refine ⟨![(Q * P).1 0, -(Q * P).1 1, -(Q * P).1 2, -(Q * P).1 3], fun g => ?_⟩
  rw [SU2.normTrace_mul_comm, ← mul_assoc]
  change SU2.qmul (Q * P).1 g.1 0 = _
  simp [SU2.qmul, Fin.sum_univ_four]; ring

lemma trace_inv_linear (P Q : SU2) :
    ∃ c : Fin 4 → ℝ, ∀ g : SU2, SU2.normTrace (P * g⁻¹ * Q) = ∑ i, c i * g.1 i := by
  refine ⟨![(Q * P).1 0, (Q * P).1 1, (Q * P).1 2, (Q * P).1 3], fun g => ?_⟩
  rw [SU2.normTrace_mul_comm, ← mul_assoc]
  change SU2.qmul (Q * P).1 (SU2.qconj g.1) 0 = _
  simp [SU2.qmul, SU2.qconj, Fin.sum_univ_four]

variable {L T : ℕ} [NeZero L] [NeZero T]

def shift (e : Link4 L T) (a : Fin 3) (f : Config4 L T → ℝ) (U : Config4 L T) : ℝ :=
  f (Function.update U e (U e * unit a))

def LinearIn (e : Link4 L T) (f : Config4 L T → ℝ) : Prop :=
  ∀ U, ∃ c : Fin 4 → ℝ, ∀ g : SU2, f (Function.update U e g) = ∑ i, c i * g.1 i

def FreeOf (e : Link4 L T) (f : Config4 L T → ℝ) : Prop :=
  ∀ U g, f (Function.update U e g) = f U

lemma LinearIn.exp {e : Link4 L T} {f : Config4 L T → ℝ} (h : LinearIn e f) (U : Config4 L T)
    (a : Fin 3) (s : ℝ) :
    f (Function.update U e (U e * su2ExpAxis a s)) = Real.cos s * f U + Real.sin s * shift e a f U := by
  obtain ⟨c, hc⟩ := h U
  have h0 : f U = ∑ i, c i * (U e).1 i := by simpa using hc (U e)
  rw [shift, hc, hc, h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_exp_coord]; ring

lemma LinearIn.shift_same {e : Link4 L T} {f : Config4 L T → ℝ} (h : LinearIn e f) (a : Fin 3) :
    LinearIn e (shift e a f) := by
  intro U
  obtain ⟨c, hc⟩ := h U
  obtain ⟨d, hd⟩ := mul_unit_linear a c
  refine ⟨d, fun g => ?_⟩
  rw [shift, Function.update_self, Function.update_idem, hc, hd]

lemma LinearIn.shift_other {e e' : Link4 L T} (ne : e ≠ e') {f : Config4 L T → ℝ}
    (h : LinearIn e f) (a : Fin 3) : LinearIn e (shift e' a f) := by
  intro U
  obtain ⟨c, hc⟩ := h (Function.update U e' (U e' * unit a))
  refine ⟨c, fun g => ?_⟩
  rw [shift, Function.update_of_ne ne.symm, Function.update_comm ne, hc]

lemma LinearIn.shift {e e' : Link4 L T} {f : Config4 L T → ℝ} (h : LinearIn e f) (a : Fin 3) :
    LinearIn e (WeakCoupling.shift e' a f) := by
  by_cases ne : e = e'
  · subst ne; exact h.shift_same a
  · exact h.shift_other ne a

lemma FreeOf.shift {e e' : Link4 L T} (ne : e ≠ e') {f : Config4 L T → ℝ} (h : FreeOf e f)
    (a : Fin 3) : FreeOf e (WeakCoupling.shift e' a f) := by
  intro U g
  rw [WeakCoupling.shift, WeakCoupling.shift, Function.update_of_ne ne.symm,
    Function.update_comm ne, h]

lemma continuous_shift {e : Link4 L T} {a : Fin 3} {f : Config4 L T → ℝ} (h : Continuous f) :
    Continuous (shift e a f) :=
  h.comp (continuous_id.update e ((continuous_apply e).mul continuous_const))

lemma LinearIn.hasDeriv {e : Link4 L T} {f : Config4 L T → ℝ} (h : LinearIn e f)
    (hc : Continuous f) (a : Fin 3) : HasLinkLeftDeriv e a f (WeakCoupling.shift e a f) := by
  refine ⟨hc, continuous_shift hc, fun U t => ?_⟩
  have e1 : (fun s => f (Function.update U e (U e * su2ExpAxis a s))) =
      fun s => Real.cos s * f U + Real.sin s * WeakCoupling.shift e a f U := funext fun s => h.exp U a s
  have e2 : WeakCoupling.shift e a f (Function.update U e (U e * su2ExpAxis a t)) =
      -Real.sin t * f U + Real.cos t * WeakCoupling.shift e a f U := by
    have := h.exp U a (t + π / 2)
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, ← su2ExpAxis_add] at this
    rw [← this]
    simp only [WeakCoupling.shift, unit, Function.update_self, Function.update_idem, mul_assoc]
  rw [e1, e2]
  exact ((Real.hasDerivAt_cos t).mul_const _).add ((Real.hasDerivAt_sin t).mul_const _)

lemma FreeOf.hasDeriv {e : Link4 L T} {f : Config4 L T → ℝ} (h : FreeOf e f) (hc : Continuous f)
    (a : Fin 3) : HasLinkLeftDeriv e a f (fun _ => 0) := by
  refine ⟨hc, continuous_const, fun U t => ?_⟩
  have e1 : (fun s => f (Function.update U e (U e * su2ExpAxis a s))) = fun _ => f U :=
    funext fun s => h U _
  rw [e1]; exact hasDerivAt_const _ _

def trace (x : Site4 L T) (p : Fin 4 × Fin 4) (U : Config4 L T) : ℝ :=
  SU2.normTrace (plaquetteHol4 U x p.1 p.2)

def links (x : Site4 L T) (p : Fin 4 × Fin 4) : Finset (Link4 L T) :=
  {(x, p.1), (stepSite4 x p.1, p.2), (stepSite4 x p.2, p.1), (x, p.2)}

lemma continuous_trace (x : Site4 L T) (p : Fin 4 × Fin 4) : Continuous (trace x p) :=
  SU2.continuous_normTrace.comp
    ((((continuous_apply (x, p.1)).mul (continuous_apply (stepSite4 x p.1, p.2))).mul
      (continuous_apply (stepSite4 x p.2, p.1)).inv).mul (continuous_apply (x, p.2)).inv)

lemma abs_trace_le (x : Site4 L T) (p : Fin 4 × Fin 4) (U : Config4 L T) : |trace x p U| ≤ 1 :=
  SU2.abs_normTrace_le_one _

lemma trace_free {x : Site4 L T} {p : Fin 4 × Fin 4} {e : Link4 L T} (h : e ∉ links x p) :
    FreeOf e (trace x p) := by
  simp only [links, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  intro U g
  simp only [trace, plaquetteHol4, Function.update_of_ne (Ne.symm h.1),
    Function.update_of_ne (Ne.symm h.2.1), Function.update_of_ne (Ne.symm h.2.2.1),
    Function.update_of_ne (Ne.symm h.2.2.2)]

lemma trace_linearIn (hL : 2 ≤ L) (hT : 2 ≤ T) {x : Site4 L T} {p : Fin 4 × Fin 4} (hp : p.1 ≠ p.2)
    {e : Link4 L T} (h : e ∈ links x p) : LinearIn e (trace x p) := by
  have s1 : stepSite4 x p.1 ≠ x := stepSite4_ne_self hL hT x p.1
  have s2 : stepSite4 x p.2 ≠ x := stepSite4_ne_self hL hT x p.2
  have n12 : ((x, p.1) : Link4 L T) ≠ (stepSite4 x p.1, p.2) := fun h => hp (Prod.ext_iff.mp h).2
  have n13 : ((x, p.1) : Link4 L T) ≠ (stepSite4 x p.2, p.1) := fun h => s2 (Prod.ext_iff.mp h).1.symm
  have n14 : ((x, p.1) : Link4 L T) ≠ (x, p.2) := fun h => hp (Prod.ext_iff.mp h).2
  have n23 : ((stepSite4 x p.1, p.2) : Link4 L T) ≠ (stepSite4 x p.2, p.1) := fun h =>
    hp (Prod.ext_iff.mp h).2.symm
  have n24 : ((stepSite4 x p.1, p.2) : Link4 L T) ≠ (x, p.2) := fun h => s1 (Prod.ext_iff.mp h).1
  have n34 : ((stepSite4 x p.2, p.1) : Link4 L T) ≠ (x, p.2) := fun h => hp (Prod.ext_iff.mp h).2
  intro U
  simp only [links, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨c, hc⟩ := trace_linear 1
      (U (stepSite4 x p.1, p.2) * (U (stepSite4 x p.2, p.1))⁻¹ * (U (x, p.2))⁻¹)
    refine ⟨c, fun g => ?_⟩
    rw [← hc g]
    simp only [trace, plaquetteHol4, Function.update_self, Function.update_of_ne n12.symm,
      Function.update_of_ne n13.symm, Function.update_of_ne n14.symm, one_mul, mul_assoc]
  · obtain ⟨c, hc⟩ := trace_linear (U (x, p.1)) ((U (stepSite4 x p.2, p.1))⁻¹ * (U (x, p.2))⁻¹)
    refine ⟨c, fun g => ?_⟩
    rw [← hc g]
    simp only [trace, plaquetteHol4, Function.update_self, Function.update_of_ne n12,
      Function.update_of_ne n23.symm, Function.update_of_ne n24.symm, mul_assoc]
  · obtain ⟨c, hc⟩ := trace_inv_linear (U (x, p.1) * U (stepSite4 x p.1, p.2)) (U (x, p.2))⁻¹
    refine ⟨c, fun g => ?_⟩
    rw [← hc g]
    simp only [trace, plaquetteHol4, Function.update_self, Function.update_of_ne n13,
      Function.update_of_ne n23, Function.update_of_ne n34.symm]
  · obtain ⟨c, hc⟩ := trace_inv_linear
      (U (x, p.1) * U (stepSite4 x p.1, p.2) * (U (stepSite4 x p.2, p.1))⁻¹) 1
    refine ⟨c, fun g => ?_⟩
    rw [← hc g]
    simp only [trace, plaquetteHol4, Function.update_self, Function.update_of_ne n14,
      Function.update_of_ne n24, Function.update_of_ne n34, mul_one]

def first (e : Link4 L T) (a : Fin 3) (x : Site4 L T) (p : Fin 4 × Fin 4) (U : Config4 L T) : ℝ :=
  if e ∈ links x p then shift e a (trace x p) U else 0

def second (e' : Link4 L T) (b : Fin 3) (e : Link4 L T) (a : Fin 3) (x : Site4 L T)
    (p : Fin 4 × Fin 4) (U : Config4 L T) : ℝ :=
  if e ∈ links x p ∧ e' ∈ links x p then shift e' b (shift e a (trace x p)) U else 0

lemma trace_hasDeriv (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {p : Fin 4 × Fin 4} (hp : p.1 ≠ p.2)
    (e : Link4 L T) (a : Fin 3) : HasLinkLeftDeriv e a (trace x p) (first e a x p) := by
  by_cases h : e ∈ links x p
  · have e1 : first e a x p = shift e a (trace x p) := funext fun U => ite_eq_left h
    rw [e1]; exact (trace_linearIn hL hT hp h).hasDeriv (continuous_trace x p) a
  · have e1 : first e a x p = fun _ => 0 := funext fun U => ite_eq_right h
    rw [e1]; exact (trace_free h).hasDeriv (continuous_trace x p) a

lemma first_hasDeriv (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {p : Fin 4 × Fin 4} (hp : p.1 ≠ p.2)
    (e : Link4 L T) (a : Fin 3) (e' : Link4 L T) (b : Fin 3) :
    HasLinkLeftDeriv e' b (first e a x p) (second e' b e a x p) := by
  by_cases h : e ∈ links x p
  · have e1 : first e a x p = shift e a (trace x p) := funext fun U => ite_eq_left h
    rw [e1]
    by_cases h' : e' ∈ links x p
    · have e2 : second e' b e a x p = shift e' b (shift e a (trace x p)) :=
        funext fun U => ite_eq_left ⟨h, h'⟩
      rw [e2]
      exact ((trace_linearIn hL hT hp h').shift a).hasDeriv (continuous_shift (continuous_trace x p)) b
    · have e2 : second e' b e a x p = fun _ => 0 := funext fun U => ite_eq_right fun k => h' k.2
      have ne : e' ≠ e := fun k => h' (k ▸ h)
      rw [e2]; exact ((trace_free h').shift ne a).hasDeriv (continuous_shift (continuous_trace x p)) b
  · have e1 : first e a x p = fun _ => 0 := funext fun U => ite_eq_right h
    have e2 : second e' b e a x p = fun _ => 0 := funext fun U => ite_eq_right fun k => h k.1
    rw [e1, e2]
    exact ⟨continuous_const, continuous_const, fun _ _ => hasDerivAt_const _ _⟩

lemma abs_second_le (e' : Link4 L T) (b : Fin 3) (e : Link4 L T) (a : Fin 3) (x : Site4 L T)
    (p : Fin 4 × Fin 4) (U : Config4 L T) :
    |second e' b e a x p U| ≤ if e ∈ links x p ∧ e' ∈ links x p then 1 else 0 := by
  unfold second
  split_ifs
  · exact abs_trace_le _ _ _
  · simp

def force (β : ℝ) (e : Link4 L T) (a : Fin 3) (U : Config4 L T) : ℝ :=
  β * ∑ x, ∑ p ∈ plaqPairs4, first e a x p U

lemma pair_ne {p : Fin 4 × Fin 4} (hp : p ∈ plaqPairs4) : p.1 ≠ p.2 :=
  ne_of_lt (Finset.mem_filter.mp hp).2

lemma hasDeriv_sum {ι : Type*} (s : Finset ι) {e : Link4 L T} {a : Fin 3}
    {f X : ι → Config4 L T → ℝ} (h : ∀ i ∈ s, HasLinkLeftDeriv e a (f i) (X i)) :
    HasLinkLeftDeriv e a (fun U => ∑ i ∈ s, f i U) (fun U => ∑ i ∈ s, X i U) :=
  ⟨continuous_finsetSum _ fun i hi => (h i hi).1, continuous_finsetSum _ fun i hi => (h i hi).2.1,
    fun U t => HasDerivAt.fun_sum fun i hi => (h i hi).2.2 U t⟩

lemma hasDeriv_smul (c : ℝ) {e : Link4 L T} {a : Fin 3} {f X : Config4 L T → ℝ}
    (h : HasLinkLeftDeriv e a f X) : HasLinkLeftDeriv e a (fun U => c * f U) (fun U => c * X U) :=
  ⟨continuous_const.mul h.1, continuous_const.mul h.2.1, fun U t => (h.2.2 U t).const_mul c⟩

lemma action_hasDeriv (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T) (a : Fin 3) :
    HasLinkLeftDeriv e a (wilsonAction4 β) (force β e a) :=
  hasDeriv_smul β (hasDeriv_sum _ fun x _ => hasDeriv_sum _ fun _ hp =>
    trace_hasDeriv hL hT x (pair_ne hp) e a)

lemma force_hasDeriv (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T) (a : Fin 3)
    (e' : Link4 L T) (b : Fin 3) :
    HasLinkLeftDeriv e' b (force β e a)
      (fun U => β * ∑ x, ∑ p ∈ plaqPairs4, second e' b e a x p U) :=
  hasDeriv_smul β (hasDeriv_sum _ fun x _ => hasDeriv_sum _ fun _ hp =>
    first_hasDeriv hL hT x (pair_ne hp) e a e' b)

end YMMassGap.WeakCoupling
