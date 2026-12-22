module

public import MassGap.WeakCoupling.NoiseCancellation
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma link_const {e : Link4 L T} {a : Fin 3} (r : ℝ) :
    HasLinkLeftDeriv e a (fun _ : Config4 L T => r) fun _ => 0 :=
  ⟨continuous_const, continuous_const, fun _ t => hasDerivAt_const t r⟩

lemma link_add {e : Link4 L T} {a : Fin 3} {f f' g g' : Config4 L T → ℝ}
    (hf : HasLinkLeftDeriv e a f f') (hg : HasLinkLeftDeriv e a g g') :
    HasLinkLeftDeriv e a (fun U => f U + g U) fun U => f' U + g' U :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun U t => (hf.2.2 U t).add (hg.2.2 U t)⟩

lemma link_scale {e : Link4 L T} {a : Fin 3} {f f' : Config4 L T → ℝ} (r : ℝ)
    (hf : HasLinkLeftDeriv e a f f') :
    HasLinkLeftDeriv e a (fun U => r * f U) fun U => r * f' U :=
  ⟨continuous_const.mul hf.1, continuous_const.mul hf.2.1, fun U t => (hf.2.2 U t).const_mul r⟩

lemma link_mul {e : Link4 L T} {a : Fin 3} {f f' g g' : Config4 L T → ℝ}
    (hf : HasLinkLeftDeriv e a f f') (hg : HasLinkLeftDeriv e a g g') :
    HasLinkLeftDeriv e a (fun U => f U * g U) fun U => f' U * g U + f U * g' U :=
  ⟨hf.1.mul hg.1, (hf.2.1.mul hg.1).add (hf.1.mul hg.2.1), fun U t =>
    (hf.2.2 U t).mul (hg.2.2 U t)⟩

lemma link_exp {e : Link4 L T} {a : Fin 3} {f f' : Config4 L T → ℝ}
    (hf : HasLinkLeftDeriv e a f f') :
    HasLinkLeftDeriv e a (fun U => Real.exp (f U)) fun U => f' U * Real.exp (f U) :=
  ⟨Real.continuous_exp.comp hf.1, hf.2.1.mul (Real.continuous_exp.comp hf.1), fun U t =>
    (hf.2.2 U t).exp.congr_deriv (mul_comm _ _)⟩

lemma link_unique {e : Link4 L T} {a : Fin 3} {f f' g' : Config4 L T → ℝ}
    (hf : HasLinkLeftDeriv e a f f') (hg : HasLinkLeftDeriv e a f g') : f' = g' := by
  funext U
  have h := (hf.2.2 U 0).unique (hg.2.2 U 0)
  rwa [su2ExpAxis_zero, mul_one, Function.update_eq_self] at h

lemma link_lift {e : Link4 L T} {a : Fin 3} {f f' : SU2 → ℝ} (hf : HasSU2LeftDeriv a f f') :
    HasLinkLeftDeriv e a (fun U : Config4 L T => f (U e)) fun U => f' (U e) :=
  ⟨hf.1.comp (continuous_apply e), hf.2.1.comp (continuous_apply e), fun U t => by
    simp only [Function.update_self]
    exact hf.2.2 (U e) t⟩

lemma link_far {e e' : Link4 L T} {a : Fin 3} {f : SU2 → ℝ} (hf : Continuous f) (h : e' ≠ e) :
    HasLinkLeftDeriv e a (fun U : Config4 L T => f (U e')) fun _ => 0 :=
  ⟨hf.comp (continuous_apply e'), continuous_const, fun U t => by
    simp only [Function.update_of_ne h]
    exact hasDerivAt_const t _⟩

lemma link_parts {e : Link4 L T} {a : Fin 3} {f f' g g' : Config4 L T → ℝ}
    (hf : HasLinkLeftDeriv e a f f') (hg : HasLinkLeftDeriv e a g g') :
    ∫ U, f' U * g U ∂configHaar4 L T = -∫ U, f U * g' U ∂configHaar4 L T := by
  have h := configHaar4_integral_linkLeftDeriv_eq_zero e a (link_mul hf hg)
  have i1 : Integrable (fun U => f' U * g U) (configHaar4 L T) :=
    integrable_of_continuous (hf.2.1.mul hg.1)
  have i2 : Integrable (fun U => f U * g' U) (configHaar4 L T) :=
    integrable_of_continuous (hf.1.mul hg.2.1)
  rw [integral_add i1 i2] at h
  linarith

def coordinate (e : Link4 L T) (i : Fin 4) : C(Config4 L T, ℝ) :=
  ⟨fun U => (U e).1 i, (continuous_su2_coord i).comp (continuous_apply e)⟩

variable (L T) in
def affineFields : Submodule ℝ C(Config4 L T, ℝ) :=
  Submodule.span ℝ (insert 1 (Set.range fun k : Link4 L T × Fin 4 => coordinate k.1 k.2))

variable (L T) in
def polynomials (n : ℕ) : Submodule ℝ C(Config4 L T, ℝ) := affineFields L T ^ n

instance polynomials_finite (n : ℕ) : FiniteDimensional ℝ (polynomials L T n) := by
  have h : (affineFields L T).FG :=
    Submodule.fg_span ((Set.finite_range _).insert _)
  exact Module.Finite.iff_fg.mpr (h.pow n)

lemma one_le_affine : (1 : Submodule ℝ C(Config4 L T, ℝ)) ≤ affineFields L T := by
  rw [Submodule.one_le]
  exact Submodule.subset_span (Set.mem_insert _ _)

lemma polynomials_mono : Monotone (polynomials L T) :=
  monotone_nat_of_le_succ fun n => by
    unfold polynomials
    rw [pow_succ]
    calc affineFields L T ^ n = affineFields L T ^ n * 1 := (mul_one _).symm
      _ ≤ _ := Submodule.mul_le.mpr fun p hp q hq => Submodule.mul_mem_mul hp (one_le_affine hq)

lemma one_mem_polynomials (n : ℕ) : (1 : C(Config4 L T, ℝ)) ∈ polynomials L T n := by
  have h : (1 : C(Config4 L T, ℝ)) ∈ polynomials L T 0 := by
    unfold polynomials
    rw [pow_zero]
    exact Submodule.one_le.mp le_rfl
  exact polynomials_mono (Nat.zero_le n) h

lemma mul_mem_polynomials {m n : ℕ} {p q : C(Config4 L T, ℝ)} (hp : p ∈ polynomials L T m)
    (hq : q ∈ polynomials L T n) : p * q ∈ polynomials L T (m + n) := by
  unfold polynomials at *
  rw [pow_add]
  exact Submodule.mul_mem_mul hp hq

lemma coordinate_mem (e : Link4 L T) (i : Fin 4) : coordinate e i ∈ affineFields L T :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(e, i), rfl⟩)

lemma coordinate_deriv (e : Link4 L T) (a : Fin 3) (e' : Link4 L T) (i : Fin 4) :
    ∃ q ∈ affineFields L T, HasLinkLeftDeriv e a (coordinate e' i) q := by
  by_cases h : e' = e
  · subst h
    have key : ∃ q ∈ affineFields L T, ∀ U : Config4 L T, q U = su2CoordLeftDeriv a i (U e') := by
      have pos : ∀ j, ∃ q ∈ affineFields L T, ∀ U : Config4 L T, q U = (U e').1 j := fun j =>
        ⟨coordinate e' j, coordinate_mem e' j, fun _ => rfl⟩
      have neg : ∀ j, ∃ q ∈ affineFields L T, ∀ U : Config4 L T, q U = -(U e').1 j := fun j =>
        ⟨-coordinate e' j, Submodule.neg_mem _ (coordinate_mem e' j), fun _ => rfl⟩
      fin_cases a <;> fin_cases i <;> first | exact pos _ | exact neg _
    obtain ⟨q, hq, e1⟩ := key
    refine ⟨q, hq, ?_⟩
    rw [show (q : Config4 L T → ℝ) = fun U => su2CoordLeftDeriv a i (U e') from funext e1]
    exact link_lift (hasSU2LeftDeriv_coord a i)
  · exact ⟨0, Submodule.zero_mem _, link_far (continuous_su2_coord i) h⟩

lemma affine_deriv (e : Link4 L T) (a : Fin 3) {p : C(Config4 L T, ℝ)} (hp : p ∈ affineFields L T) :
    ∃ q ∈ affineFields L T, HasLinkLeftDeriv e a p q := by
  unfold affineFields at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨k, rfl⟩
    · exact ⟨0, Submodule.zero_mem _, link_const 1⟩
    · exact coordinate_deriv e a k.1 k.2
  | zero => exact ⟨0, Submodule.zero_mem _, link_const 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', mx, dx⟩ := hx
    obtain ⟨y', my, dy⟩ := hy
    exact ⟨x' + y', Submodule.add_mem _ mx my, link_add dx dy⟩
  | smul r x _ hx =>
    obtain ⟨x', mx, dx⟩ := hx
    exact ⟨r • x', Submodule.smul_mem _ r mx, link_scale r dx⟩

theorem polynomials_deriv (e : Link4 L T) (a : Fin 3) (n : ℕ) {p : C(Config4 L T, ℝ)}
    (hp : p ∈ polynomials L T n) : ∃ q ∈ polynomials L T n, HasLinkLeftDeriv e a p q := by
  induction n generalizing p with
  | zero =>
    unfold polynomials at hp
    rw [pow_zero, Submodule.mem_one] at hp
    obtain ⟨r, rfl⟩ := hp
    exact ⟨0, Submodule.zero_mem _, link_const r⟩
  | succ n ih =>
    unfold polynomials at hp
    rw [pow_succ] at hp
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      obtain ⟨x', mx, dx⟩ := ih hx
      obtain ⟨y', my, dy⟩ := affine_deriv e a hy
      refine ⟨x' * y + x * y', ?_, link_mul dx dy⟩
      unfold polynomials
      rw [pow_succ]
      exact Submodule.add_mem _ (Submodule.mul_mem_mul mx hy) (Submodule.mul_mem_mul hx my)
    | add x _ y _ hx hy =>
      obtain ⟨x', mx, dx⟩ := hx
      obtain ⟨y', my, dy⟩ := hy
      exact ⟨x' + y', Submodule.add_mem _ mx my, link_add dx dy⟩

theorem polynomials_dense : (⨆ n, polynomials L T n).topologicalClosure = ⊤ := by
  set A : Subalgebra ℝ C(Config4 L T, ℝ) :=
    Algebra.adjoin ℝ (Set.range fun k : Link4 L T × Fin 4 => coordinate k.1 k.2) with hA
  have sep : A.SeparatesPoints := by
    intro U V h
    obtain ⟨e, he⟩ := Function.ne_iff.mp h
    obtain ⟨i, hi⟩ : ∃ i, (U e).1 i ≠ (V e).1 i := by
      by_contra hc
      push Not at hc
      exact he (Subtype.ext (funext hc))
    exact ⟨coordinate e i, ⟨coordinate e i, Algebra.subset_adjoin ⟨(e, i), rfl⟩, rfl⟩, hi⟩
  have full := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
  have le : Subalgebra.toSubmodule A ≤ ⨆ n, polynomials L T n := by
    intro p hp
    have hp' : p ∈ Algebra.adjoin ℝ
      (Set.range fun k : Link4 L T × Fin 4 => coordinate (L := L) (T := T) k.1 k.2) := hp
    rw [Submodule.mem_iSup_of_directed _ polynomials_mono.directed_le]
    clear hp
    induction hp' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨1, by unfold polynomials; rw [pow_one]; exact coordinate_mem k.1 k.2⟩
    | algebraMap r =>
      refine ⟨0, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (one_mem_polynomials 0)
    | add x y _ _ ix iy =>
      obtain ⟨m, hm⟩ := ix
      obtain ⟨n, hn⟩ := iy
      exact ⟨max m n, Submodule.add_mem _ (polynomials_mono (le_max_left m n) hm)
        (polynomials_mono (le_max_right m n) hn)⟩
    | mul x y _ _ ix iy =>
      obtain ⟨m, hm⟩ := ix
      obtain ⟨n, hn⟩ := iy
      exact ⟨m + n, mul_mem_polynomials hm hn⟩
  rw [eq_top_iff]
  intro p _
  have hp : p ∈ A.topologicalClosure := by rw [full]; trivial
  exact closure_mono (show (A : Set C(Config4 L T, ℝ)) ⊆ _ from le) hp

def LieBracket (D1 : Direction L T → Config4 L T → ℝ)
    (D2 : Direction L T → Direction L T → Config4 L T → ℝ) : Prop :=
  ∀ i j U, D2 i j U - D2 j i U =
    if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * D1 (j.1, c) U else 0

def Bracketed (f : Config4 L T → ℝ) : Prop :=
  ∃ (D1 : Direction L T → Config4 L T → ℝ) (D2 : Direction L T → Direction L T → Config4 L T → ℝ),
    (∀ i, HasLinkLeftDeriv i.1 i.2 f (D1 i)) ∧ (∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)) ∧
      LieBracket D1 D2

lemma bracketed_const (r : ℝ) : Bracketed (fun _ : Config4 L T => r) :=
  ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ => link_const r, fun _ _ => link_const 0,
    fun i j U => by simp⟩

lemma bracketed_add {f g : Config4 L T → ℝ} (hf : Bracketed f) (hg : Bracketed g) :
    Bracketed fun U => f U + g U := by
  obtain ⟨f1, f2, a1, a2, a3⟩ := hf
  obtain ⟨g1, g2, b1, b2, b3⟩ := hg
  refine ⟨fun i U => f1 i U + g1 i U, fun i j U => f2 i j U + g2 i j U,
    fun i => link_add (a1 i) (b1 i), fun i j => link_add (a2 i j) (b2 i j), fun i j U => ?_⟩
  have e : f2 i j U + g2 i j U - (f2 j i U + g2 j i U) =
    (f2 i j U - f2 j i U) + (g2 i j U - g2 j i U) := by ring
  rw [e, a3, b3]
  split_ifs
  · rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun c _ => by ring)
  · ring

lemma bracketed_mul {f g : Config4 L T → ℝ} (hf : Bracketed f) (hg : Bracketed g) :
    Bracketed fun U => f U * g U := by
  obtain ⟨f1, f2, a1, a2, a3⟩ := hf
  obtain ⟨g1, g2, b1, b2, b3⟩ := hg
  refine ⟨fun i U => f1 i U * g U + f U * g1 i U,
    fun i j U => (f2 i j U * g U + f1 j U * g1 i U) + (f1 i U * g1 j U + f U * g2 i j U),
    fun i => link_mul (a1 i) (b1 i), fun i j => link_add (link_mul (a2 i j) (b1 i))
      (link_mul (a1 i) (b2 i j)), fun i j U => ?_⟩
  have e : (f2 i j U * g U + f1 j U * g1 i U) + (f1 i U * g1 j U + f U * g2 i j U) -
      ((f2 j i U * g U + f1 i U * g1 j U) + (f1 j U * g1 i U + f U * g2 j i U)) =
    (f2 i j U - f2 j i U) * g U + f U * (g2 i j U - g2 j i U) := by ring
  rw [e, a3, b3]
  split_ifs
  · rw [mul_assoc, mul_left_comm (f U), ← mul_add, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun c _ => by ring)
  · ring

lemma bracketed_coordinate (e : Link4 L T) (k : Fin 4) :
    Bracketed (coordinate (L := L) (T := T) e k) := by
  have second : ∀ a b : Fin 3, HasSU2LeftDeriv a (su2CoordLeftDeriv b k)
      (su2LeftDeriv a (su2CoordLeftDeriv b k)) := by
    intro a b
    have h : ∃ g, HasSU2LeftDeriv a (su2CoordLeftDeriv b k) g := by
      have pos : ∀ j, ∃ g, HasSU2LeftDeriv a (fun u : SU2 => u.1 j) g := fun j =>
        ⟨_, hasSU2LeftDeriv_coord a j⟩
      have neg : ∀ j, ∃ g, HasSU2LeftDeriv a (fun u : SU2 => -u.1 j) g := fun j =>
        ⟨fun u => -su2CoordLeftDeriv a j u, (hasSU2LeftDeriv_coord a j).1.neg,
          (hasSU2LeftDeriv_coord a j).2.1.neg, fun u t => ((hasSU2LeftDeriv_coord a j).2.2 u t).neg⟩
      fin_cases b <;> fin_cases k <;> first | exact pos _ | exact neg _
    obtain ⟨g, hg⟩ := h
    rwa [show su2LeftDeriv a (su2CoordLeftDeriv b k) = g from funext hg.eq_deriv]
  refine ⟨fun i U => if e = i.1 then su2CoordLeftDeriv i.2 k (U e) else 0,
    fun i j U => if e = j.1 then if e = i.1 then su2LeftDeriv i.2 (su2CoordLeftDeriv j.2 k) (U e)
      else 0 else 0, fun i => ?_, fun i j => ?_, fun i j U => ?_⟩
  · by_cases h : e = i.1
    · simp only [h, ite_true]
      exact link_lift (hasSU2LeftDeriv_coord i.2 k)
    · simp only [h, ite_false]
      exact link_far (continuous_su2_coord k) h
  · by_cases h : e = j.1
    · by_cases h' : e = i.1
      · simp only [← h, ← h', ite_true]
        exact link_lift (second i.2 j.2)
      · simp only [h, ite_true]
        rw [h] at h'
        simp only [h', ite_false]
        exact link_far (hasSU2LeftDeriv_coord j.2 k).2.1 h'
    · simp only [h, ite_false]
      exact link_const 0
  · by_cases h : e = j.1
    · by_cases h' : e = i.1
      · simp only [← h, ← h', ite_true]
        exact su2_leftDeriv_bracket_coords i.2 j.2 k (U e)
      · have : i.1 ≠ j.1 := fun q => h' (h.trans q.symm)
        simp [h', this]
    · by_cases h' : i.1 = j.1
      · simp [h, h']
      · simp [h, h']

theorem polynomials_bracketed (n : ℕ) {p : C(Config4 L T, ℝ)} (hp : p ∈ polynomials L T n) :
    Bracketed p := by
  have base : ∀ {q : C(Config4 L T, ℝ)}, q ∈ affineFields L T → Bracketed q := by
    intro q hq
    unfold affineFields at hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨k, rfl⟩
      · exact bracketed_const 1
      · exact bracketed_coordinate k.1 k.2
    | zero => exact bracketed_const 0
    | add x y _ _ hx hy => exact bracketed_add hx hy
    | smul r x _ hx => exact bracketed_mul (bracketed_const r) hx
  induction n generalizing p with
  | zero =>
    unfold polynomials at hp
    rw [pow_zero, Submodule.mem_one] at hp
    obtain ⟨r, rfl⟩ := hp
    exact bracketed_const r
  | succ n ih =>
    unfold polynomials at hp
    rw [pow_succ] at hp
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy => exact bracketed_mul (ih hx) (base hy)
    | add x _ y _ hx hy => exact bracketed_add hx hy

instance configHaar4_positive : (configHaar4 L T).IsOpenPosMeasure := by
  unfold configHaar4 piHaar
  infer_instance

lemma zero_of_square {k : Config4 L T → ℝ} (ck : Continuous k)
    (h : ∫ U, k U * k U ∂configHaar4 L T = 0) (U : Config4 L T) : k U = 0 := by
  have c : Continuous fun U => k U * k U := ck.mul ck
  have h2 := (integral_eq_zero_iff_of_nonneg (μ := configHaar4 L T)
    (f := fun U => k U * k U) (fun U => mul_self_nonneg (k U)) (integrable_of_continuous c)).mp h
  have h3 := Measure.eq_of_ae_eq h2 c continuous_zero
  exact mul_self_eq_zero.mp (congrFun h3 U)

lemma zero_of_polynomials {k : C(Config4 L T, ℝ)}
    (h : ∀ n, ∀ p ∈ polynomials L T n, ∫ U, k U * p U ∂configHaar4 L T = 0) (U : Config4 L T) :
    k U = 0 := by
  refine zero_of_square k.continuous ?_ U
  have closed : IsClosed {q : C(Config4 L T, ℝ) | ∫ U, k U * q U ∂configHaar4 L T = 0} := by
    refine isClosed_eq ?_ continuous_const
    have e : ∀ q : C(Config4 L T, ℝ), ∫ U, k U * q U ∂configHaar4 L T =
        inner ℝ (ContinuousMap.toLp 2 (configHaar4 L T) ℝ q)
          (ContinuousMap.toLp 2 (configHaar4 L T) ℝ k) := fun q => by
      rw [ContinuousMap.inner_toLp]; rfl
    simp_rw [e]
    exact ((ContinuousMap.toLp 2 (configHaar4 L T) ℝ).continuous).inner continuous_const
  have sub : ((⨆ n, polynomials L T n : Submodule ℝ C(Config4 L T, ℝ)) : Set C(Config4 L T, ℝ)) ⊆
      {q : C(Config4 L T, ℝ) | ∫ U, k U * q U ∂configHaar4 L T = 0} := by
    intro p hp
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ polynomials_mono.directed_le).mp hp
    exact h n p hn
  have hk : k ∈ (⨆ n, polynomials L T n).topologicalClosure := by
    rw [polynomials_dense]; trivial
  exact closure_minimal sub closed hk

theorem bracket_of_deriv {f : Config4 L T → ℝ} {D1 : Direction L T → Config4 L T → ℝ}
    {D2 : Direction L T → Direction L T → Config4 L T → ℝ}
    (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 f (D1 i))
    (h2 : ∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)) : LieBracket D1 D2 := by
  intro i j
  have cb : Continuous fun U : Config4 L T =>
      if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * D1 (j.1, c) U else 0 := by
    split_ifs
    · exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
        continuous_const.mul (h1 (j.1, c)).2.1)
    · exact continuous_const
  obtain ⟨k, hk⟩ : ∃ k : C(Config4 L T, ℝ), ∀ U, k U = D2 i j U - D2 j i U -
      if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * D1 (j.1, c) U else 0 :=
    ⟨⟨_, ((h2 i j).2.1.sub (h2 j i).2.1).sub cb⟩, fun _ => rfl⟩
  have zero : ∀ U, k U = 0 := by
    refine zero_of_polynomials fun n p hp => ?_
    obtain ⟨p1, p2, a1, a2, a3⟩ := polynomials_bracketed n hp
    have swap : ∀ i j : Direction L T, ∫ U, D2 i j U * p U ∂configHaar4 L T =
        ∫ U, f U * p2 j i U ∂configHaar4 L T := fun i j => by
      rw [link_parts (h2 i j) (a1 i), link_parts (h1 j) (a2 j i), neg_neg]
    have i1 : ∀ i j : Direction L T, Integrable (fun U => D2 i j U * p U) (configHaar4 L T) :=
      fun i j => integrable_of_continuous ((h2 i j).2.1.mul p.continuous)
    have i2 : ∀ i j : Direction L T, Integrable (fun U => f U * p2 i j U) (configHaar4 L T) :=
      fun i j => integrable_of_continuous ((h1 i).1.mul (a2 i j).2.1)
    have split : ∫ U, k U * p U ∂configHaar4 L T =
        ∫ U, D2 i j U * p U ∂configHaar4 L T - ∫ U, D2 j i U * p U ∂configHaar4 L T -
          ∫ U, (if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * D1 (j.1, c) U else 0) * p U
            ∂configHaar4 L T := by
      have i3 : Integrable (fun U => D2 i j U * p U - D2 j i U * p U) (configHaar4 L T) :=
        (i1 i j).sub (i1 j i)
      have i4 : Integrable (fun U => (if i.1 = j.1 then
          2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * D1 (j.1, c) U else 0) * p U) (configHaar4 L T) :=
        integrable_of_continuous (cb.mul p.continuous)
      rw [← integral_sub (i1 i j) (i1 j i), ← integral_sub i3 i4]
      exact integral_congr_ae (Eventually.of_forall fun U => by dsimp only; rw [hk]; ring)
    have value : ∫ U, D2 i j U * p U ∂configHaar4 L T - ∫ U, D2 j i U * p U ∂configHaar4 L T =
        ∫ U, f U * (p2 j i U - p2 i j U) ∂configHaar4 L T := by
      rw [swap, swap, ← integral_sub (i2 j i) (i2 i j)]
      exact integral_congr_ae (Eventually.of_forall fun U => by dsimp only; ring)
    rw [split, value]
    by_cases h : i.1 = j.1
    · have e1 : ∀ U, f U * (p2 j i U - p2 i j U) =
          ∑ c : Fin 3, -(2 * su2Eps i.2 j.2 c) * (f U * p1 (j.1, c) U) := fun U => by
        have q := a3 i j U
        rw [ite_eq_left h] at q
        rw [show p2 j i U - p2 i j U = -(p2 i j U - p2 j i U) by ring, q, mul_neg, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      have e2 : ∀ U, (if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * D1 (j.1, c) U else 0) *
          p U = ∑ c : Fin 3, (2 * su2Eps i.2 j.2 c) * (D1 (j.1, c) U * p U) := fun U => by
        rw [ite_eq_left h, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      simp_rw [e1, e2]
      rw [integral_sum_continuous (fun (c : Fin 3) U =>
          -(2 * su2Eps i.2 j.2 c) * (f U * p1 (j.1, c) U)) fun c =>
            continuous_const.mul ((h1 i).1.mul (a1 (j.1, c)).2.1),
        integral_sum_continuous (fun (c : Fin 3) U =>
          2 * su2Eps i.2 j.2 c * (D1 (j.1, c) U * p U)) fun c =>
            continuous_const.mul ((h1 (j.1, c)).2.1.mul p.continuous), ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [integral_const_mul, integral_const_mul, link_parts (h1 (j.1, c)) (a1 (j.1, c))]
      ring
    · have e1 : ∀ U, f U * (p2 j i U - p2 i j U) = 0 := fun U => by
        have q := a3 i j U
        rw [ite_eq_right h] at q
        rw [show p2 j i U - p2 i j U = -(p2 i j U - p2 j i U) by ring, q]; ring
      simp_rw [e1, ite_eq_right h]
      simp
  intro U
  have h := zero U
  rw [hk] at h
  linarith

def Smooth : ℕ → (Config4 L T → ℝ) → Prop
  | 0, f => Continuous f
  | n + 1, f => ∃ D : Direction L T → Config4 L T → ℝ,
      (∀ i, HasLinkLeftDeriv i.1 i.2 f (D i)) ∧ ∀ i, Smooth n (D i)

lemma smooth_lower {n : ℕ} {f : Config4 L T → ℝ} (h : Smooth (n + 1) f) : Smooth n f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨D, h1, _⟩ := h
    exact (h1 (default, 0)).1
  | succ n ih =>
    obtain ⟨D, h1, h2⟩ := h
    exact ⟨D, h1, fun i => ih (h2 i)⟩

lemma smooth_deriv {n : ℕ} {f : Config4 L T → ℝ} (h : Smooth (n + 1) f) {i : Direction L T}
    {g : Config4 L T → ℝ} (hg : HasLinkLeftDeriv i.1 i.2 f g) : Smooth n g := by
  obtain ⟨D, h1, h2⟩ := h
  rw [link_unique hg (h1 i)]
  exact h2 i

lemma smooth_add {n : ℕ} {f g : Config4 L T → ℝ} (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n fun U => f U + g U := by
  induction n generalizing f g with
  | zero => exact Continuous.add hf hg
  | succ n ih =>
    obtain ⟨F, f1, f2⟩ := hf
    obtain ⟨G, g1, g2⟩ := hg
    exact ⟨_, fun i => link_add (f1 i) (g1 i), fun i => ih (f2 i) (g2 i)⟩

lemma smooth_scale {n : ℕ} {f : Config4 L T → ℝ} (r : ℝ) (hf : Smooth n f) :
    Smooth n fun U => r * f U := by
  induction n generalizing f with
  | zero => exact continuous_const.mul hf
  | succ n ih =>
    obtain ⟨F, f1, f2⟩ := hf
    exact ⟨_, fun i => link_scale r (f1 i), fun i => ih (f2 i)⟩

lemma smooth_mul {n : ℕ} {f g : Config4 L T → ℝ} (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n fun U => f U * g U := by
  induction n generalizing f g with
  | zero => exact Continuous.mul hf hg
  | succ n ih =>
    have lf := smooth_lower hf
    have lg := smooth_lower hg
    obtain ⟨F, f1, f2⟩ := hf
    obtain ⟨G, g1, g2⟩ := hg
    exact ⟨_, fun i => link_mul (f1 i) (g1 i), fun i =>
      smooth_add (ih (f2 i) lg) (ih lf (g2 i))⟩

lemma smooth_exp {n : ℕ} {f : Config4 L T → ℝ} (hf : Smooth n f) :
    Smooth n fun U => Real.exp (f U) := by
  induction n generalizing f with
  | zero => exact Real.continuous_exp.comp hf
  | succ n ih =>
    have lf := smooth_lower hf
    obtain ⟨F, f1, f2⟩ := hf
    exact ⟨_, fun i => link_exp (f1 i), fun i => smooth_mul (f2 i) (ih lf)⟩

lemma smooth_polynomial (n : ℕ) {m : ℕ} {p : C(Config4 L T, ℝ)} (hp : p ∈ polynomials L T m) :
    Smooth n p := by
  induction n generalizing p with
  | zero => exact p.continuous
  | succ n ih =>
    choose q hq h using fun i : Direction L T => polynomials_deriv i.1 i.2 m hp
    exact ⟨fun i => q i, h, fun i => ih (hq i)⟩

lemma smooth_data {f : Config4 L T → ℝ} (hf : Smooth 3 f) :
    ∃ (D1 : Direction L T → Config4 L T → ℝ) (D2 : Direction L T → Direction L T → Config4 L T → ℝ)
      (D3 : Direction L T → Direction L T → Direction L T → Config4 L T → ℝ),
      (∀ i, HasLinkLeftDeriv i.1 i.2 f (D1 i)) ∧ (∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)) ∧
        (∀ i j k, HasLinkLeftDeriv i.1 i.2 (D2 j k) (D3 i j k)) ∧ LieBracket D1 D2 ∧
          ∀ k, LieBracket (fun j => D2 j k) fun i j => D3 i j k := by
  obtain ⟨D1, h1, s1⟩ := hf
  choose D2 h2 s2 using s1
  choose D3 h3 _ using s2
  exact ⟨D1, fun i j => D2 j i, fun i j k => D3 k j i, h1, fun i j => h2 j i, fun i j k => h3 k j i,
    bracket_of_deriv h1 fun i j => h2 j i, fun k => bracket_of_deriv (h2 k) fun i j => h3 k j i⟩

end YMMassGap.WeakCoupling
