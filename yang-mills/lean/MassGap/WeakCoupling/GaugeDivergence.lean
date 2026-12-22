module

public import MassGap.WeakCoupling.LinkChain

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

lemma su2Ad_eq_sum (g : SU2) (v : Fin 3 → ℝ) (a : Fin 3) :
    su2Ad g v a = ∑ b, turned g⁻¹ a b * v b := by
  have e : (g⁻¹).1 = SU2.qconj g.1 := rfl
  fin_cases a <;> simp [turned, su2Ad, e, SU2.qmul, SU2.qconj, qPureIm, Fin.sum_univ_three] <;> ring

lemma turned_inv (g : SU2) (a b : Fin 3) : turned g⁻¹ a b = turned g b a := by
  have h := su2Ad_eq_sum g (Pi.single b 1) a
  rw [Finset.sum_eq_single b (fun c _ ne => by rw [Pi.single_eq_of_ne ne, mul_zero])
    (fun n => absurd (Finset.mem_univ b) n), Pi.single_eq_same, mul_one] at h
  exact h.symm

lemma turned_orthogonal (g : SU2) (b c : Fin 3) :
    ∑ a, turned g a b * turned g a c = if b = c then 1 else 0 := by
  have h := su2Ad_eq_sum g (turned g⁻¹ b) c
  have e : su2Ad g (turned g⁻¹ b) = Pi.single b 1 := by
    unfold turned
    rw [← su2Ad_mul, mul_inv_cancel, su2Ad_one]
  rw [e] at h
  simp_rw [turned_inv] at h
  simp_rw [mul_comm (turned g _ b)]
  rw [← h, Pi.single_apply]
  simp only [eq_comm]

lemma continuous_turned (a b : Fin 3) : Continuous fun g : SU2 => turned g a b := by
  have e : (fun g : SU2 => turned g a b) = fun g => (g * su2ExpAxis a (π / 2) * g⁻¹).1 b.succ := by
    funext g
    rw [turned_formula, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, one_mul]
    fin_cases b <;> rfl
  rw [e]
  exact (continuous_su2_coord b.succ).comp ((continuous_id.mul continuous_const).mul continuous_inv)

variable {L T : ℕ} [NeZero L] [NeZero T]

def InvariantOff (C : Finset (Site4 L T)) (f : Config4 L T → ℝ) : Prop :=
  ∀ g : Site4 L T → SU2, (∀ x ∈ C, g x = 1) → ∀ U, f (gaugeTransform4 g U) = f U

def turn (U : Config4 L T) (v : Direction L T → ℝ) (x : Site4 L T) (a : Fin 3) : ℝ :=
  ∑ μ : Fin 4, (su2Ad (U (x, μ)) (fun b => v ((x, μ), b)) a - v ((backSite4 x μ, μ), a))

lemma gauge_one (U : Config4 L T) : gaugeTransform4 (fun _ => 1) U = U := by
  funext e
  unfold gaugeTransform4
  rw [one_mul, inv_one, mul_one]

lemma gauge_mul (g k : Site4 L T → SU2) (U : Config4 L T) :
    gaugeTransform4 g (gaugeTransform4 k U) = gaugeTransform4 (fun x => g x * k x) U := by
  funext e
  unfold gaugeTransform4
  group

def kick (x : Site4 L T) (a : Fin 3) (t : ℝ) : Site4 L T → SU2 :=
  fun y => if y = x then su2ExpAxis a t else 1

lemma kick_zero (x : Site4 L T) (a : Fin 3) : kick x a 0 = fun _ => 1 := by
  funext y
  unfold kick
  rw [su2ExpAxis_zero, ite_self]

lemma moves_kick (x : Site4 L T) (a : Fin 3) (U : Config4 L T) (e : Link4 L T) :
    Moves (fun t => (gaugeTransform4 (kick x a 0) U e)⁻¹ * gaugeTransform4 (kick x a t) U e)
      fun b => (if e.1 = x then turned (U e)⁻¹ a b else 0) -
        if stepSite4 e.1 e.2 = x then (Pi.single a 1 : Fin 3 → ℝ) b else 0 := by
  have first : Moves (fun t => (U e)⁻¹ * kick x a t e.1 * U e)
      (if e.1 = x then turned (U e)⁻¹ a else 0) := by
    unfold kick
    split_ifs
    · have h := moves_turned (U e)⁻¹ a
      rwa [inv_inv] at h
    · simp only [mul_one, inv_mul_cancel]
      exact Moves.one
  have second : Moves (fun t => (kick x a t (stepSite4 e.1 e.2))⁻¹)
      (-if stepSite4 e.1 e.2 = x then (Pi.single a 1 : Fin 3 → ℝ) else 0) := by
    unfold kick
    split_ifs
    · exact (moves_axis a).inv
    · exact Moves.one.inv
  have both := first.mul second
  have e1 : (fun t => (gaugeTransform4 (kick x a 0) U e)⁻¹ * gaugeTransform4 (kick x a t) U e) =
      fun t => (U e)⁻¹ * kick x a t e.1 * U e * (kick x a t (stepSite4 e.1 e.2))⁻¹ := by
    funext t
    rw [kick_zero, gauge_one]
    unfold gaugeTransform4
    group
  rw [e1]
  convert both using 1
  funext b
  rw [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  split_ifs <;> rfl

lemma turn_eq_sum (U : Config4 L T) (v : Direction L T → ℝ) (x : Site4 L T) (a : Fin 3) :
    ∑ i : Direction L T, ((if i.1.1 = x then turned (U i.1)⁻¹ a i.2 else 0) -
      if stepSite4 i.1.1 i.1.2 = x then (Pi.single a 1 : Fin 3 → ℝ) i.2 else 0) * v i =
        turn U v x a := by
  have back : ∀ (y : Site4 L T) (μ : Fin 4), stepSite4 y μ = x ↔ y = backSite4 x μ := fun y μ =>
    ⟨fun h => by rw [← h, backSite4_stepSite4], fun h => by rw [h, stepSite4_backSite4]⟩
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  unfold turn
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single x (fun y _ ne => Finset.sum_eq_zero fun b _ => by
      rw [ite_eq_right ne, zero_mul]) (fun n => absurd (Finset.mem_univ x) n), su2Ad_eq_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [ite_eq_left rfl]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [back]
    rw [Finset.sum_eq_single (backSite4 x μ) (fun y _ ne => Finset.sum_eq_zero fun b _ => by
      rw [ite_eq_right ne, zero_mul]) (fun n => absurd (Finset.mem_univ _) n),
      Finset.sum_eq_single a (fun b _ ne => by rw [ite_eq_left rfl, Pi.single_eq_of_ne ne, zero_mul])
        (fun n => absurd (Finset.mem_univ a) n), ite_eq_left rfl, Pi.single_eq_same, one_mul]

theorem turn_gradient {C : Finset (Site4 L T)} {u : Config4 L T → ℝ}
    {D : Direction L T → Config4 L T → ℝ} (h : ∀ i, HasLinkLeftDeriv i.1 i.2 u (D i))
    (inv : InvariantOff C u) (U : Config4 L T) {x : Site4 L T} (hx : x ∉ C) (a : Fin 3) :
    turn U (fun i => D i U) x a = 0 := by
  have d := chain_rule h (V := fun t => gaugeTransform4 (kick x a t) U)
    (v := fun i => (if i.1.1 = x then turned (U i.1)⁻¹ a i.2 else 0) -
      if stepSite4 i.1.1 i.1.2 = x then (Pi.single a 1 : Fin 3 → ℝ) i.2 else 0) (moves_kick x a U)
  have fixed : ∀ t, u (gaugeTransform4 (kick x a t) U) = u U := fun t =>
    inv _ (fun y hy => by
      unfold kick
      exact ite_eq_right fun e : y = x => hx (e ▸ hy)) U
  simp_rw [fixed] at d
  have z := (hasDerivAt_const (0 : ℝ) (u U)).unique d
  rw [kick_zero, gauge_one] at z
  rw [← turn_eq_sum U (fun i => D i U) x a, ← z]

theorem gauge_deriv {u : Config4 L T → ℝ} {D : Direction L T → Config4 L T → ℝ}
    (h : ∀ i, HasLinkLeftDeriv i.1 i.2 u (D i)) (g : Site4 L T → SU2) (e : Link4 L T) (a : Fin 3)
    (U : Config4 L T) (t : ℝ) :
    HasDerivAt (fun s => u (gaugeTransform4 g (push e a s U)))
      (∑ b, turned (g (stepSite4 e.1 e.2)) a b * D (e, b) (gaugeTransform4 g (push e a t U))) t := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ → Config4 L T, ∀ s, V s = gaugeTransform4 g (push e a (t + s) U) :=
    ⟨_, fun _ => rfl⟩
  have move : ∀ e', Moves (fun s => (V 0 e')⁻¹ * V s e')
      fun b => if e' = e then turned (g (stepSite4 e.1 e.2)) a b else 0 := by
    intro e'
    by_cases k : e' = e
    · subst k
      have e1 : (fun s => (V 0 e')⁻¹ * V s e') = fun s => g (stepSite4 e'.1 e'.2) * su2ExpAxis a s *
          (g (stepSite4 e'.1 e'.2))⁻¹ := by
        funext s
        rw [hV, hV, ← push_add, ← push_add, push_zero]
        generalize push e' a t U = W
        unfold gaugeTransform4 push
        rw [Function.update_self]
        group
      rw [e1]
      simp only [ite_true]
      exact moves_turned _ a
    · have e1 : (fun s => (V 0 e')⁻¹ * V s e') = fun _ => 1 := by
        funext s
        rw [hV, hV]
        unfold gaugeTransform4 push
        rw [Function.update_of_ne k, Function.update_of_ne k, inv_mul_cancel]
      rw [e1]
      simp only [k, ite_false]
      exact Moves.one
  have d := chain_rule h (v := fun i => if i.1 = e then turned (g (stepSite4 e.1 e.2)) a i.2 else 0) move
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e (fun e' _ ne => Finset.sum_eq_zero fun b _ => by
    rw [ite_eq_right ne, zero_mul]) (fun n => absurd (Finset.mem_univ e) n)] at d
  simp only [ite_true, hV, add_zero] at d
  have k := HasDerivAt.comp_sub_const (f := fun s => u (gaugeTransform4 g (push e a (t + s) U))) t t
    (by simpa using d)
  simpa using k

end YMMassGap.WeakCoupling
