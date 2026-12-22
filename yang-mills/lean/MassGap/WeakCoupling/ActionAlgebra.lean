module

public import MassGap.WeakCoupling.UniformCoupling
public import MassGap.WeakCoupling.PlaquetteDerivatives

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {l t L T : ℕ} [NeZero l] [NeZero t] [NeZero L] [NeZero T]

namespace SmoothAction

def add (A B : SmoothAction L T) : SmoothAction L T where
  S := fun U => A.S U + B.S U
  D1 := fun i U => A.D1 i U + B.D1 i U
  D2 := fun i j U => A.D2 i j U + B.D2 i j U
  D3 := fun i j k U => A.D3 i j k U + B.D3 i j k U
  D4 := fun i j k m U => A.D4 i j k m U + B.D4 i j k m U
  h1 := fun i => link_add (A.h1 i) (B.h1 i)
  h2 := fun i j => link_add (A.h2 i j) (B.h2 i j)
  h3 := fun i j k => link_add (A.h3 i j k) (B.h3 i j k)
  h4 := fun i j k m => link_add (A.h4 i j k m) (B.h4 i j k m)
  comm := fun i j U => by
    have e : A.D2 i j U + B.D2 i j U - (A.D2 j i U + B.D2 j i U) =
      (A.D2 i j U - A.D2 j i U) + (B.D2 i j U - B.D2 j i U) := by ring
    rw [e, A.comm i j U, B.comm i j U]
    split_ifs
    · rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun c _ => by ring)
    · ring

def sum {ι : Type*} (s : Finset ι) (A : ι → SmoothAction L T) : SmoothAction L T where
  S := fun U => ∑ x ∈ s, (A x).S U
  D1 := fun i U => ∑ x ∈ s, (A x).D1 i U
  D2 := fun i j U => ∑ x ∈ s, (A x).D2 i j U
  D3 := fun i j k U => ∑ x ∈ s, (A x).D3 i j k U
  D4 := fun i j k m U => ∑ x ∈ s, (A x).D4 i j k m U
  h1 := fun i => link_sum s fun x => (A x).h1 i
  h2 := fun i j => link_sum s fun x => (A x).h2 i j
  h3 := fun i j k => link_sum s fun x => (A x).h3 i j k
  h4 := fun i j k m => link_sum s fun x => (A x).h4 i j k m
  comm := fun i j U => by
    rw [← Finset.sum_sub_distrib]
    simp_rw [(A _).comm i j U]
    split_ifs
    · rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    · exact Finset.sum_const_zero

def stiffness (A : SmoothAction L T) (U : Config4 L T) (v : Direction L T → ℝ) : ℝ :=
  ∑ j, ∑ k, A.bend U j k * v j * v k

lemma stiffness_add (A B : SmoothAction L T) (U : Config4 L T) (v : Direction L T → ℝ) :
    (A.add B).stiffness U v = A.stiffness U v + B.stiffness U v := by
  unfold stiffness
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (A.D2 k j U + B.D2 k j U + (A.D2 j k U + B.D2 j k U)) / 2 * v j * v k =
    (A.D2 k j U + A.D2 j k U) / 2 * v j * v k + (B.D2 k j U + B.D2 j k U) / 2 * v j * v k
  ring

lemma stiffness_scale (A : SmoothAction L T) (b : ℝ) (U : Config4 L T) (v : Direction L T → ℝ) :
    (A.scale b).stiffness U v = b * A.stiffness U v := by
  unfold stiffness
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scale_bend]
  ring

lemma stiffness_sum {ι : Type*} (s : Finset ι) (A : ι → SmoothAction L T) (U : Config4 L T)
    (v : Direction L T → ℝ) : (sum s A).stiffness U v = ∑ x ∈ s, (A x).stiffness U v := by
  unfold stiffness
  refine Eq.symm ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = (∑ x ∈ s, (A x).D2 k j U + ∑ x ∈ s, (A x).D2 j k U) / 2 * v j * v k
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
  rfl

lemma continuous_bend (A : SmoothAction L T) (j k : Direction L T) :
    Continuous fun U => A.bend U j k :=
  ((A.h2 k j).2.1.add (A.h2 j k).2.1).div_const 2

lemma free_D1 {A : SmoothAction L T} {e : Link4 L T} (h : FreeOf e A.S) (a : Fin 3) :
    A.D1 (e, a) = fun _ => 0 :=
  link_unique (A.h1 (e, a)) (h.hasDeriv (A.h1 (e, a)).1 a)

lemma free_D2_right {A : SmoothAction L T} {e : Link4 L T} (h : FreeOf e A.S) (i : Direction L T)
    (a : Fin 3) (U : Config4 L T) : A.D2 i (e, a) U = 0 := by
  have d := A.h2 i (e, a)
  rw [free_D1 h a] at d
  exact congrFun (link_unique d (link_const 0)) U

lemma free_D2_left {A : SmoothAction L T} {e : Link4 L T} (h : FreeOf e A.S) (i : Direction L T)
    (a : Fin 3) (U : Config4 L T) : A.D2 (e, a) i U = 0 := by
  have c := A.comm (e, a) i U
  rw [free_D2_right h i a U, sub_zero] at c
  rw [c]
  split_ifs with same
  · have z : ∀ c, A.D1 (i.1, c) U = 0 := fun c => by
      have : i.1 = e := same.symm
      rw [this, free_D1 h c]
    simp only [z, mul_zero, Finset.sum_const_zero]
  · rfl

lemma free_bend {A : SmoothAction L T} {j k : Direction L T}
    (h : FreeOf j.1 A.S ∨ FreeOf k.1 A.S) (U : Config4 L T) : A.bend U j k = 0 := by
  unfold bend
  rcases h with h | h
  · rw [show A.D2 k j U = 0 from free_D2_right h k j.2 U,
      show A.D2 j k U = 0 from free_D2_left h k j.2 U]
    norm_num
  · rw [show A.D2 k j U = 0 from free_D2_left h j k.2 U,
      show A.D2 j k U = 0 from free_D2_right h j k.2 U]
    norm_num

section Pull

variable {φ : Link4 l t → Link4 L T} {A : SmoothAction l t} {B : SmoothAction L T}

lemma pull_free (same : ∀ U, B.S U = A.S (pullLinks φ U)) {e : Link4 L T} (far : e ∉ Set.range φ) :
    FreeOf e B.S := fun U g => by rw [same, same, pullLinks_update_far far]

lemma pull_D1 (inj : Function.Injective φ) (same : ∀ U, B.S U = A.S (pullLinks φ U))
    (j : Direction l t) : B.D1 (carry φ j) = fun U => A.D1 j (pullLinks φ U) := by
  have d := B.h1 (carry φ j)
  rw [show B.S = _ from funext same] at d
  exact link_unique d (link_pull inj (A.h1 j))

lemma pull_D2 (inj : Function.Injective φ) (same : ∀ U, B.S U = A.S (pullLinks φ U))
    (i j : Direction l t) (U : Config4 L T) :
    B.D2 (carry φ i) (carry φ j) U = A.D2 i j (pullLinks φ U) := by
  have d := B.h2 (carry φ i) (carry φ j)
  rw [pull_D1 inj same j] at d
  exact congrFun (link_unique d (link_pull inj (A.h2 i j))) U

lemma pull_stiffness (inj : Function.Injective φ) (same : ∀ U, B.S U = A.S (pullLinks φ U))
    (U : Config4 L T) (v : Direction L T → ℝ) :
    B.stiffness U v = A.stiffness (pullLinks φ U) fun j => v (carry φ j) := by
  unfold stiffness
  rw [sum_carry inj _ fun j h => Finset.sum_eq_zero fun k _ => by
    rw [free_bend (Or.inl (pull_free same h))]; ring]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_carry inj _ fun k h => by rw [free_bend (Or.inr (pull_free same h))]; ring]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bend
  rw [pull_D2 inj same, pull_D2 inj same]

end Pull

end SmoothAction

def actionOf (S : Config4 L T → ℝ) (h : Smooth 4 S) : SmoothAction L T := (action_of_smooth h).choose

lemma actionOf_S {S : Config4 L T → ℝ} (h : Smooth 4 S) : (actionOf S h).S = S :=
  (action_of_smooth h).choose_spec

def SmoothEntries (n : ℕ) (g : Config4 L T → SU2) : Prop := ∀ i, Smooth n fun U => (g U).1 i

lemma smooth_link (n : ℕ) (e : Link4 L T) : SmoothEntries n fun U => U e := fun i =>
  smooth_polynomial n (m := 1) (p := coordinate e i)
    (by unfold polynomials; rw [pow_one]; exact coordinate_mem e i)

lemma smooth_inverse {n : ℕ} {g : Config4 L T → SU2} (h : SmoothEntries n g) :
    SmoothEntries n fun U => (g U)⁻¹ := by
  have neg : ∀ i, Smooth n fun U => -(g U).1 i := fun i => by
    have s := smooth_scale (-1) (h i)
    rwa [show (fun U => -1 * (g U).1 i) = fun U => -(g U).1 i from funext fun U => by ring] at s
  intro i
  fin_cases i
  · exact h 0
  · exact neg 1
  · exact neg 2
  · exact neg 3

lemma smooth_product {n : ℕ} {g k : Config4 L T → SU2} (hg : SmoothEntries n g)
    (hk : SmoothEntries n k) : SmoothEntries n fun U => g U * k U := by
  have four : ∀ (a b c d a' b' c' d' : Fin 4) (r₁ r₂ r₃ r₄ : ℝ), Smooth n fun U =>
      r₁ * ((g U).1 a * (k U).1 a') + r₂ * ((g U).1 b * (k U).1 b') +
        r₃ * ((g U).1 c * (k U).1 c') + r₄ * ((g U).1 d * (k U).1 d') :=
    fun a b c d a' b' c' d' r₁ r₂ r₃ r₄ =>
      smooth_add (smooth_add (smooth_add (smooth_scale r₁ (smooth_mul (hg a) (hk a')))
        (smooth_scale r₂ (smooth_mul (hg b) (hk b')))) (smooth_scale r₃ (smooth_mul (hg c) (hk c'))))
        (smooth_scale r₄ (smooth_mul (hg d) (hk d')))
  intro i
  fin_cases i
  · convert four 0 1 2 3 0 1 2 3 1 (-1) (-1) (-1) using 2 with U
    change SU2.qmul (g U).1 (k U).1 0 = _
    simp only [SU2.qmul]; ring
  · convert four 0 1 2 3 1 0 3 2 1 1 1 (-1) using 2 with U
    change SU2.qmul (g U).1 (k U).1 1 = _
    simp only [SU2.qmul]; ring
  · convert four 0 1 2 3 2 3 0 1 1 (-1) 1 1 using 2 with U
    change SU2.qmul (g U).1 (k U).1 2 = _
    simp only [SU2.qmul]; ring
  · convert four 0 1 2 3 3 2 1 0 1 1 (-1) 1 using 2 with U
    change SU2.qmul (g U).1 (k U).1 3 = _
    simp only [SU2.qmul]; ring

lemma smooth_defect {n : ℕ} {g : Config4 L T → SU2} (h : SmoothEntries n g) :
    Smooth n fun U => 1 - SU2.normTrace (g U) := by
  have one : Smooth n fun _ : Config4 L T => (1 : ℝ) := by
    have := smooth_polynomial n (one_mem_polynomials (L := L) (T := T) 0)
    exact this
  have s := smooth_add one (smooth_scale (-1) (h 0))
  rwa [show (fun U => 1 + -1 * (g U).1 0) = fun U => 1 - SU2.normTrace (g U) from
    funext fun U => by unfold SU2.normTrace; ring] at s

def linkAction (e : Link4 L T) : SmoothAction L T :=
  actionOf (fun U => 1 - SU2.normTrace (U e)) (smooth_defect (smooth_link 4 e))

lemma linkAction_S (e : Link4 L T) : (linkAction e).S = fun U => 1 - SU2.normTrace (U e) :=
  actionOf_S _

def plaquetteAction (x : Site4 L T) (p : Fin 4 × Fin 4) : SmoothAction L T :=
  actionOf (fun U => 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))
    (smooth_defect (smooth_product (smooth_product (smooth_product (smooth_link 4 (x, p.1))
      (smooth_link 4 (stepSite4 x p.1, p.2))) (smooth_inverse (smooth_link 4 (stepSite4 x p.2, p.1))))
      (smooth_inverse (smooth_link 4 (x, p.2)))))

lemma plaquetteAction_S (x : Site4 L T) (p : Fin 4 × Fin 4) :
    (plaquetteAction x p).S = fun U => 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2) :=
  actionOf_S _

lemma linkAction_free {e e' : Link4 L T} (h : e' ≠ e) : FreeOf e' (linkAction e).S := by
  intro U g
  simp only [linkAction_S, Function.update_of_ne h.symm]

lemma plaquetteAction_free {e : Link4 L T} {x : Site4 L T} {p : Fin 4 × Fin 4} (h : e ∉ links x p) :
    FreeOf e (plaquetteAction x p).S := by
  intro U g
  rw [plaquetteAction_S]
  exact congrArg (1 - ·) (trace_free h U g)

lemma linkAction_D1 (e : Link4 L T) (a : Fin 3) (U : Config4 L T) :
    (linkAction e).D1 (e, a) U = (U e).1 a.succ := by
  have d := (linkAction e).h1 (e, a)
  rw [linkAction_S] at d
  have c := link_add (link_const (e := e) (a := a) 1)
    (link_scale (-1) (link_lift (e := e) (L := L) (T := T) (hasSU2LeftDeriv_coord a 0)))
  rw [show (fun U : Config4 L T => 1 - SU2.normTrace (U e)) = fun U => 1 + -1 * (U e).1 0 from
    funext fun U => by unfold SU2.normTrace; ring] at d
  rw [congrFun (link_unique d c) U]
  fin_cases a <;> simp [su2CoordLeftDeriv]

lemma linkAction_D2 (e : Link4 L T) (b a : Fin 3) (U : Config4 L T) :
    (linkAction e).D2 (e, b) (e, a) U = su2CoordLeftDeriv b a.succ (U e) := by
  have d := (linkAction e).h2 (e, b) (e, a)
  rw [show (linkAction e).D1 (e, a) = fun U => (U e).1 a.succ from funext (linkAction_D1 e a)] at d
  exact congrFun (link_unique d (link_lift (hasSU2LeftDeriv_coord b a.succ))) U

lemma linkAction_D2_self (e : Link4 L T) (a : Fin 3) (U : Config4 L T) :
    (linkAction e).D2 (e, a) (e, a) U = SU2.normTrace (U e) := by
  rw [linkAction_D2]
  fin_cases a <;> simp [su2CoordLeftDeriv, SU2.normTrace]

lemma sum_on_link (e : Link4 L T) (g : Direction L T → ℝ) (h : ∀ i, i.1 ≠ e → g i = 0) :
    ∑ i, g i = ∑ a, g (e, a) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_single e (fun e' _ ne => Finset.sum_eq_zero fun a _ => h (e', a) ne)
    fun ne => absurd (Finset.mem_univ e) ne

theorem linkAction_stiffness (e : Link4 L T) (U : Config4 L T) (v : Direction L T → ℝ) :
    (linkAction e).stiffness U v = SU2.normTrace (U e) * ∑ a, v (e, a) ^ 2 := by
  unfold SmoothAction.stiffness
  rw [sum_on_link e _ fun j h => Finset.sum_eq_zero fun k _ => by
    rw [SmoothAction.free_bend (Or.inl (linkAction_free h))]; ring]
  refine (Finset.sum_congr rfl fun a _ => sum_on_link e _ fun k h => by
    rw [SmoothAction.free_bend (Or.inr (linkAction_free h))]; ring).trans ?_
  unfold SmoothAction.bend
  simp only [linkAction_D2, Fin.sum_univ_three]
  simp [su2CoordLeftDeriv, SU2.normTrace]
  ring

end YMMassGap.WeakCoupling
