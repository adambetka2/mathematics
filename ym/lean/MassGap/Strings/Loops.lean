module

public import MassGap.Lattice.Wilson4D

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Filter Topology Set

namespace YMMassGap.Strings

def betaOfUnorientedReTr (β_ch : ℝ) : ℝ := 2 * β_ch

def betaOfOrientedReTr (β_ch : ℝ) : ℝ := 4 * β_ch

def betaOfBareCoupling (g₀ : ℝ) : ℝ := 4 / g₀ ^ 2

lemma betaOfBareCoupling_pos {g₀ : ℝ} (hg : 0 < g₀) : 0 < betaOfBareCoupling g₀ := by
  unfold betaOfBareCoupling; positivity

lemma SU2.normTrace_inv (g : SU2) : SU2.normTrace g⁻¹ = SU2.normTrace g := by
  change SU2.qconj g.1 0 = g.1 0
  rfl

lemma SU2.normTrace_mul_inv (a b : SU2) :
    SU2.normTrace (a * b⁻¹) = ∑ i : Fin 4, a.1 i * b.1 i := by
  change SU2.qmul a.1 (SU2.qconj b.1) 0 = _
  rw [Fin.sum_univ_four]
  simp only [SU2.qmul, SU2.qconj, Fin.isValue]
  ring

lemma SU2.normTrace_mul_negOne (g : SU2) : SU2.normTrace (g * SU2.negOne) = -SU2.normTrace g := by
  rw [← SU2.negOne_mul_comm, SU2.normTrace_negOne_mul]

def centerElem (b : Bool) : SU2 := if b then SU2.negOne else 1

lemma centerElem_mul_comm (b : Bool) (g : SU2) : centerElem b * g = g * centerElem b := by
  cases b
  · simp [centerElem]
  · exact SU2.negOne_mul_comm g

lemma centerElem_inv (b : Bool) : (centerElem b)⁻¹ = centerElem b := by
  cases b
  · simp [centerElem]
  · exact SU2.negOne_inv

lemma centerElem_xor (a b : Bool) : centerElem (xor a b) = centerElem a * centerElem b := by
  cases a <;> cases b <;> simp [centerElem, SU2.negOne_mul_negOne]

lemma centerElem_mul_self (b : Bool) : centerElem b * centerElem b = 1 := by
  cases b <;> simp [centerElem, SU2.negOne_mul_negOne]

lemma SU2.normTrace_centerElem_mul (b : Bool) (g : SU2) :
    SU2.normTrace (centerElem b * g) = (if b then -1 else 1) * SU2.normTrace g := by
  cases b
  · simp [centerElem]
  · simp [centerElem, SU2.normTrace_negOne_mul]

lemma pathEnd4_append {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T)
    (ds₁ ds₂ : List (Fin 4 × Bool)) :
    pathEnd4 x (ds₁ ++ ds₂) = pathEnd4 (pathEnd4 x ds₁) ds₂ := by
  induction ds₁ generalizing x with
  | nil => rfl
  | cons d ds ih => exact ih (stepDir4 x d)

lemma wilsonLoopHol4_append {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (x : Site4 L T)
    (ds₁ ds₂ : List (Fin 4 × Bool)) :
    wilsonLoopHol4 U x (ds₁ ++ ds₂) =
      wilsonLoopHol4 U x ds₁ * wilsonLoopHol4 U (pathEnd4 x ds₁) ds₂ := by
  induction ds₁ generalizing x with
  | nil => simp [wilsonLoopHol4, pathEnd4]
  | cons d ds ih =>
    simp only [List.cons_append, wilsonLoopHol4, pathEnd4, ih (stepDir4 x d), mul_assoc]

def revSteps (ds : List (Fin 4 × Bool)) : List (Fin 4 × Bool) :=
  (ds.map fun d => (d.1, !d.2)).reverse

lemma stepDir4_rev {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (d : Fin 4 × Bool) :
    stepDir4 (stepDir4 x d) (d.1, !d.2) = x := by
  rcases d with ⟨μ, b⟩
  cases b
  · simp [stepDir4, stepSite4_backSite4]
  · simp [stepDir4, backSite4_stepSite4]

lemma stepHol4_rev {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (x : Site4 L T)
    (d : Fin 4 × Bool) :
    stepHol4 U (stepDir4 x d) (d.1, !d.2) = (stepHol4 U x d)⁻¹ := by
  rcases d with ⟨μ, b⟩
  cases b
  · simp [stepHol4, stepDir4]
  · simp [stepHol4, stepDir4, backSite4_stepSite4]

lemma pathEnd4_revSteps {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T)
    (ds : List (Fin 4 × Bool)) :
    pathEnd4 (pathEnd4 x ds) (revSteps ds) = x := by
  induction ds generalizing x with
  | nil => simp [revSteps, pathEnd4]
  | cons d ds ih =>
    simp only [revSteps, List.map_cons, List.reverse_cons, pathEnd4] at ih ⊢
    rw [pathEnd4_append, ih (stepDir4 x d), pathEnd4, pathEnd4, stepDir4_rev]

lemma wilsonLoopHol4_revSteps {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T)
    (x : Site4 L T) (ds : List (Fin 4 × Bool)) :
    wilsonLoopHol4 U (pathEnd4 x ds) (revSteps ds) = (wilsonLoopHol4 U x ds)⁻¹ := by
  induction ds generalizing x with
  | nil => simp [revSteps, wilsonLoopHol4, pathEnd4]
  | cons d ds ih =>
    simp only [revSteps, List.map_cons, List.reverse_cons] at ih ⊢
    rw [wilsonLoopHol4_append, pathEnd4, ih (stepDir4 x d)]
    have hend : pathEnd4 (pathEnd4 (stepDir4 x d) ds) (revSteps ds) = stepDir4 x d :=
      pathEnd4_revSteps (stepDir4 x d) ds
    rw [show pathEnd4 (pathEnd4 (stepDir4 x d) ds) (List.map (fun d => (d.1, !d.2)) ds).reverse =
        stepDir4 x d from hend]
    simp only [wilsonLoopHol4, mul_one, stepHol4_rev, mul_inv_rev]

def rectLoopSteps (R T : ℕ) : List (Fin 4 × Bool) :=
  List.replicate R (0, true) ++ List.replicate T (3, true) ++
  List.replicate R (0, false) ++ List.replicate T (3, false)

lemma pathEnd4_replicate_step {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) (n : ℕ) :
    pathEnd4 x (List.replicate n (μ, true)) = (fun y => stepSite4 y μ)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, pathEnd4, stepDir4, ↓reduceIte, Function.iterate_succ_apply]
    exact ih (stepSite4 x μ)

lemma pathEnd4_replicate_back {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) (n : ℕ) :
    pathEnd4 x (List.replicate n (μ, false)) = (fun y => backSite4 y μ)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, pathEnd4, stepDir4, Bool.false_eq_true, ↓reduceIte,
      Function.iterate_succ_apply]
    exact ih (backSite4 x μ)

lemma stepSite4_iterate_backSite4_iterate {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T)
    (μ : Fin 4) (n : ℕ) :
    (fun y => backSite4 y μ)^[n] ((fun y => stepSite4 y μ)^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', backSite4_stepSite4, ih]

lemma stepSite4_iterate_comm {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T)
    (μ ν : Fin 4) (m n : ℕ) :
    (fun y => stepSite4 y ν)^[n] ((fun y => stepSite4 y μ)^[m] x) =
      (fun y => stepSite4 y μ)^[m] ((fun y => stepSite4 y ν)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    clear ih
    induction m generalizing x with
    | zero => rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', stepSite4_comm, ihm]

lemma backSite4_stepSite4_comm {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T)
    (μ ν : Fin 4) (h : μ ≠ ν) :
    backSite4 (stepSite4 x ν) μ = stepSite4 (backSite4 x μ) ν := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> simp_all [stepSite4, backSite4]

lemma backSite4_iterate_stepSite4_iterate_comm {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T)
    (μ ν : Fin 4) (h : μ ≠ ν) (m n : ℕ) :
    (fun y => backSite4 y μ)^[m] ((fun y => stepSite4 y ν)^[n] x) =
      (fun y => stepSite4 y ν)^[n] ((fun y => backSite4 y μ)^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    clear ih
    induction n generalizing x with
    | zero => rfl
    | succ n ihn =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        backSite4_stepSite4_comm _ μ ν h, ihn]

lemma pathEnd4_rectLoopSteps {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (R T' : ℕ) :
    pathEnd4 x (rectLoopSteps R T') = x := by
  unfold rectLoopSteps
  rw [pathEnd4_append, pathEnd4_append, pathEnd4_append,
    pathEnd4_replicate_step, pathEnd4_replicate_step,
    pathEnd4_replicate_back, pathEnd4_replicate_back,
    backSite4_iterate_stepSite4_iterate_comm _ 0 3 (by decide),
    stepSite4_iterate_backSite4_iterate,
    stepSite4_iterate_backSite4_iterate]

def origin4 (L T : ℕ) [NeZero L] [NeZero T] : Site4 L T := (0, 0, 0, 0)

def rectWilsonLoop4 {L T : ℕ} [NeZero L] [NeZero T] (R T' : ℕ) (U : Config4 L T) : ℝ :=
  wilsonLoop4 U (origin4 L T) (rectLoopSteps R T')

lemma rectWilsonLoop4_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T] (R T' : ℕ)
    (g : Site4 L T → SU2) (U : Config4 L T) :
    rectWilsonLoop4 R T' (gaugeTransform4 g U) = rectWilsonLoop4 R T' U :=
  wilsonLoop4_gauge_invariant g U (origin4 L T) (rectLoopSteps R T')
    (pathEnd4_rectLoopSteps _ R T')

theorem rectWilsonLoop4_reverse_eq {L T : ℕ} [NeZero L] [NeZero T] (R T' : ℕ)
    (U : Config4 L T) :
    wilsonLoop4 U (origin4 L T) (revSteps (rectLoopSteps R T')) = rectWilsonLoop4 R T' U := by
  unfold rectWilsonLoop4 wilsonLoop4
  have hc := pathEnd4_rectLoopSteps (origin4 L T) R T'
  conv_lhs => rw [← hc]
  rw [wilsonLoopHol4_revSteps, SU2.normTrace_inv]

lemma abs_rectWilsonLoop4_le_one {L T : ℕ} [NeZero L] [NeZero T] (R T' : ℕ)
    (U : Config4 L T) : |rectWilsonLoop4 R T' U| ≤ 1 :=
  SU2.abs_normTrace_le_one _

lemma continuous_stepHol4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (d : Fin 4 × Bool) :
    Continuous (fun U : Config4 L T => stepHol4 U x d) := by
  rcases d with ⟨μ, b⟩
  cases b
  · exact (continuous_apply (backSite4 x μ, μ)).inv
  · exact continuous_apply (x, μ)

lemma continuous_wilsonLoopHol4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T)
    (ds : List (Fin 4 × Bool)) :
    Continuous (fun U : Config4 L T => wilsonLoopHol4 U x ds) := by
  induction ds generalizing x with
  | nil => exact continuous_const
  | cons d ds ih => exact (continuous_stepHol4 x d).mul (ih (stepDir4 x d))

lemma continuous_rectWilsonLoop4 {L T : ℕ} [NeZero L] [NeZero T] (R T' : ℕ) :
    Continuous (rectWilsonLoop4 (L := L) (T := T) R T') :=
  SU2.continuous_normTrace.comp (continuous_wilsonLoopHol4 (origin4 L T) (rectLoopSteps R T'))

def horizLineHol4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T)
    (x0 : Fin L) (t : Fin T) (R : ℕ) : SU2 :=
  wilsonLoopHol4 U (x0, 0, 0, t) (List.replicate R (0, true))

def vertLineHol4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T)
    (x0 : Fin L) (t : Fin T) (k : ℕ) : SU2 :=
  wilsonLoopHol4 U (x0, 0, 0, t) (List.replicate k (3, true))

lemma step0_iterate {L T : ℕ} [NeZero L] [NeZero T] (x0 : Fin L) (y z : Fin L) (t : Fin T) (R : ℕ) :
    (fun s : Site4 L T => stepSite4 s 0)^[R] (x0, y, z, t) =
      (finSuccMod^[R] x0, y, z, t) := by
  induction R generalizing x0 with
  | zero => rfl
  | succ R ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (finSuccMod x0)

lemma step3_iterate {L T : ℕ} [NeZero L] [NeZero T] (x0 y z : Fin L) (t : Fin T) (k : ℕ) :
    (fun s : Site4 L T => stepSite4 s 3)^[k] (x0, y, z, t) =
      (x0, y, z, finSuccMod^[k] t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (finSuccMod t)

lemma finSuccMod_iterate_val {n : ℕ} [NeZero n] (a : Fin n) (k : ℕ) :
    (finSuccMod^[k] a).val = (a.val + k) % n := by
  induction k generalizing a with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (finSuccMod a)]
    change ((a.val + 1) % n + k) % n = (a.val + (k + 1)) % n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 k]

lemma vertLineHol4_add {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T)
    (x0 : Fin L) (t : Fin T) (a b : ℕ) :
    vertLineHol4 U x0 t (a + b) =
      vertLineHol4 U x0 t a * vertLineHol4 U x0 (finSuccMod^[a] t) b := by
  unfold vertLineHol4
  rw [List.replicate_add, wilsonLoopHol4_append, pathEnd4_replicate_step, step3_iterate]

lemma revSteps_replicate_true (μ : Fin 4) (n : ℕ) :
    revSteps (List.replicate n (μ, true)) = List.replicate n (μ, false) := by
  unfold revSteps
  simp [List.map_replicate, List.reverse_replicate]

theorem rectWilsonLoopHol4_eq_sides {L T : ℕ} [NeZero L] [NeZero T] (R T' : ℕ)
    (U : Config4 L T) :
    wilsonLoopHol4 U (origin4 L T) (rectLoopSteps R T') =
      horizLineHol4 U 0 0 R *
      vertLineHol4 U (finSuccMod^[R] 0) 0 T' *
      (horizLineHol4 U 0 (finSuccMod^[T'] 0) R)⁻¹ *
      (vertLineHol4 U 0 0 T')⁻¹ := by
  unfold rectLoopSteps origin4 horizLineHol4 vertLineHol4
  rw [wilsonLoopHol4_append, wilsonLoopHol4_append, wilsonLoopHol4_append]
  have hp1 : pathEnd4 ((0, 0, 0, 0) : Site4 L T) (List.replicate R (0, true)) =
      (finSuccMod^[R] 0, 0, 0, 0) := by
    rw [pathEnd4_replicate_step, step0_iterate]
  have hp2 : pathEnd4 ((0, 0, 0, 0) : Site4 L T)
      (List.replicate R (0, true) ++ List.replicate T' (3, true)) =
      (finSuccMod^[R] 0, 0, 0, finSuccMod^[T'] 0) := by
    rw [pathEnd4_append, hp1, pathEnd4_replicate_step, step3_iterate]
  have hp3 : pathEnd4 ((0, 0, 0, 0) : Site4 L T)
      (List.replicate R (0, true) ++ List.replicate T' (3, true) ++
        List.replicate R (0, false)) =
      (0, 0, 0, finSuccMod^[T'] 0) := by
    rw [pathEnd4_append, hp2, pathEnd4_replicate_back]
    have hc : (fun y : Site4 L T => backSite4 y 0)^[R] (finSuccMod^[R] 0, 0, 0, finSuccMod^[T'] 0) =
        (fun y : Site4 L T => backSite4 y 0)^[R]
          ((fun y : Site4 L T => stepSite4 y 0)^[R] (0, 0, 0, finSuccMod^[T'] 0)) := by
      rw [step0_iterate]
    rw [hc, stepSite4_iterate_backSite4_iterate]
  rw [hp1, hp2, hp3]
  have hrevH : wilsonLoopHol4 U (finSuccMod^[R] 0, 0, 0, finSuccMod^[T'] 0)
      (List.replicate R (0, false)) =
      (wilsonLoopHol4 U (0, 0, 0, finSuccMod^[T'] 0) (List.replicate R (0, true)))⁻¹ := by
    have hpe : pathEnd4 ((0, 0, 0, finSuccMod^[T'] 0) : Site4 L T) (List.replicate R (0, true)) =
        (finSuccMod^[R] 0, 0, 0, finSuccMod^[T'] 0) := by
      rw [pathEnd4_replicate_step, step0_iterate]
    rw [← hpe, ← revSteps_replicate_true 0 R, wilsonLoopHol4_revSteps]
  have hrevV : wilsonLoopHol4 U (0, 0, 0, finSuccMod^[T'] 0) (List.replicate T' (3, false)) =
      (wilsonLoopHol4 U (0, 0, 0, 0) (List.replicate T' (3, true)))⁻¹ := by
    have hpe : pathEnd4 ((0, 0, 0, 0) : Site4 L T) (List.replicate T' (3, true)) =
        (0, 0, 0, finSuccMod^[T'] 0) := by
      rw [pathEnd4_replicate_step, step3_iterate]
    rw [← hpe, ← revSteps_replicate_true 3 T', wilsonLoopHol4_revSteps]
  rw [hrevH, hrevV]

lemma rectWilsonLoop4_zero_right {L T : ℕ} [NeZero L] [NeZero T] (R : ℕ) (U : Config4 L T) :
    rectWilsonLoop4 R 0 U = 1 := by
  unfold rectWilsonLoop4 wilsonLoop4
  rw [rectWilsonLoopHol4_eq_sides]
  simp only [vertLineHol4, List.replicate_zero, wilsonLoopHol4, Function.iterate_zero_apply,
    mul_one, inv_one, mul_inv_cancel]
  rfl

lemma vertLineHol4_full_eq_polyakovHol4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x0 : Fin L) :
    vertLineHol4 U x0 0 T = polyakovHol4 U (x0, 0, 0) := by
  unfold vertLineHol4 polyakovHol4
  suffices h : ∀ (k : ℕ) (hk : k ≤ T) (t0 : Fin T) (ht0 : t0.val = T - k) (acc : SU2),
      acc * wilsonLoopHol4 U (x0, 0, 0, t0) (List.replicate k (3, true)) =
        ((List.finRange T).drop (T - k)).foldl
          (fun a t => a * U ((x0, 0, 0, t), 3)) acc by
    have h0 := h T le_rfl 0 (by simp) 1
    simpa only [one_mul, Nat.sub_self, List.drop_zero] using h0
  intro k
  induction k with
  | zero =>
    intro hk t0 ht0 acc
    have hdrop : (List.finRange T).drop T = [] := List.drop_of_length_le (by simp)
    simp [wilsonLoopHol4, hdrop]
  | succ k ih =>
    intro hk t0 ht0 acc
    have hpos : T - (k + 1) < T := by omega
    have hdrop : (List.finRange T).drop (T - (k + 1)) =
        (⟨T - (k + 1), hpos⟩ : Fin T) :: (List.finRange T).drop (T - k) := by
      have hlen : T - (k + 1) < (List.finRange T).length := by simp [hpos]
      rw [List.drop_eq_getElem_cons hlen]
      have hget : (List.finRange T)[T - (k + 1)] = (⟨T - (k + 1), hpos⟩ : Fin T) := by simp
      rw [hget, show T - (k + 1) + 1 = T - k by omega]
    rw [hdrop, List.foldl_cons, List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4]
    simp only [↓reduceIte, ← mul_assoc]
    have ht0_eq : t0 = ⟨T - (k + 1), hpos⟩ := Fin.ext ht0
    rw [ht0_eq]
    have hstep : stepSite4 ((x0, 0, 0, ⟨T - (k + 1), hpos⟩) : Site4 L T) 3 =
        (x0, 0, 0, finSuccMod ⟨T - (k + 1), hpos⟩) := rfl
    rw [hstep]
    by_cases hk0 : k = 0
    · subst hk0
      have hdrop0 : (List.finRange T).drop T = [] := List.drop_of_length_le (by simp)
      simp [wilsonLoopHol4, hdrop0]
    · refine ih (by omega) (finSuccMod ⟨T - (k + 1), hpos⟩) ?_ _
      change (T - (k + 1) + 1) % T = T - k
      rw [show T - (k + 1) + 1 = T - k by omega, Nat.mod_eq_of_lt (by omega)]

theorem rectWilsonLoop4_full_wrap {L T : ℕ} [NeZero L] [NeZero T] (R : ℕ) (U : Config4 L T) :
    rectWilsonLoop4 R T U =
      SU2.normTrace ((polyakovHol4 U (0, 0, 0))⁻¹ * horizLineHol4 U 0 0 R *
        polyakovHol4 U (finSuccMod^[R] 0, 0, 0) * (horizLineHol4 U 0 0 R)⁻¹) := by
  unfold rectWilsonLoop4 wilsonLoop4
  rw [rectWilsonLoopHol4_eq_sides, vertLineHol4_full_eq_polyakovHol4,
    vertLineHol4_full_eq_polyakovHol4]
  have hwrap : finSuccMod^[T] (0 : Fin T) = 0 := by
    apply Fin.ext
    rw [finSuccMod_iterate_val]
    simp
  rw [hwrap]
  rw [show horizLineHol4 U 0 0 R * polyakovHol4 U (finSuccMod^[R] 0, 0, 0) *
      (horizLineHol4 U 0 0 R)⁻¹ * (polyakovHol4 U (0, 0, 0))⁻¹ =
      (horizLineHol4 U 0 0 R * polyakovHol4 U (finSuccMod^[R] 0, 0, 0) *
        (horizLineHol4 U 0 0 R)⁻¹) * (polyakovHol4 U (0, 0, 0))⁻¹ by group,
    SU2.normTrace_mul_comm]
  congr 1
  group

def backSiteZ4 (z : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  match μ with
  | 0 => (z.1 - 1, z.2.1, z.2.2.1, z.2.2.2)
  | 1 => (z.1, z.2.1 - 1, z.2.2.1, z.2.2.2)
  | 2 => (z.1, z.2.1, z.2.2.1 - 1, z.2.2.2)
  | 3 => (z.1, z.2.1, z.2.2.1, z.2.2.2 - 1)

def stepDirZ4 (z : SiteZ4) (d : Fin 4 × Bool) : SiteZ4 :=
  if d.2 then stepSiteZ4 z d.1 else backSiteZ4 z d.1

def stepHolZ4 (U : ConfigZ4) (z : SiteZ4) (d : Fin 4 × Bool) : SU2 :=
  if d.2 then U (z, d.1) else (U (backSiteZ4 z d.1, d.1))⁻¹

def pathEndZ4 : SiteZ4 → List (Fin 4 × Bool) → SiteZ4
  | z, [] => z
  | z, d :: ds => pathEndZ4 (stepDirZ4 z d) ds

def wilsonLoopHolZ4 (U : ConfigZ4) : SiteZ4 → List (Fin 4 × Bool) → SU2
  | _, [] => 1
  | z, d :: ds => stepHolZ4 U z d * wilsonLoopHolZ4 U (stepDirZ4 z d) ds

def rectWilsonLoopZ4 (R T' : ℕ) (U : ConfigZ4) : ℝ :=
  SU2.normTrace (wilsonLoopHolZ4 U (0, 0, 0, 0) (rectLoopSteps R T'))

lemma projPeriodic_backSiteZ4 (L T : ℕ) [NeZero L] [NeZero T] (z : SiteZ4) (μ : Fin 4) :
    projPeriodic L T (backSiteZ4 z μ) = backSite4 (projPeriodic L T z) μ := by
  have hstep := stepSite4_projPeriodic L T (backSiteZ4 z μ) μ
  have hsb : stepSiteZ4 (backSiteZ4 z μ) μ = z := by
    rcases z with ⟨x0, x1, x2, x3⟩
    fin_cases μ <;> simp [stepSiteZ4, backSiteZ4]
  rw [hsb] at hstep
  have := congrArg (fun y => backSite4 y μ) hstep
  simpa only [backSite4_stepSite4] using this.symm

lemma projPeriodic_stepDirZ4 (L T : ℕ) [NeZero L] [NeZero T] (z : SiteZ4) (d : Fin 4 × Bool) :
    projPeriodic L T (stepDirZ4 z d) = stepDir4 (projPeriodic L T z) d := by
  rcases d with ⟨μ, b⟩
  cases b
  · exact projPeriodic_backSiteZ4 L T z μ
  · exact stepSite4_projPeriodic L T z μ

lemma wilsonLoopHolZ4_pullback (L T : ℕ) [NeZero L] [NeZero T] (U : Config4 L T)
    (z : SiteZ4) (ds : List (Fin 4 × Bool)) :
    wilsonLoopHolZ4 (pullbackConfig (projPeriodic L T) U) z ds =
      wilsonLoopHol4 U (projPeriodic L T z) ds := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih =>
    simp only [wilsonLoopHolZ4, wilsonLoopHol4, ih (stepDirZ4 z d), projPeriodic_stepDirZ4]
    congr 1
    rcases d with ⟨μ, b⟩
    cases b
    · simp only [stepHolZ4, stepHol4, Bool.false_eq_true, ↓reduceIte, pullbackConfig,
        projPeriodic_backSiteZ4]
    · rfl

lemma projPeriodic_origin (L T : ℕ) [NeZero L] [NeZero T] :
    projPeriodic L T (0, 0, 0, 0) = origin4 L T := by
  simp [projPeriodic, origin4, intModFin]

theorem rectWilsonLoopZ4_pullback (L T : ℕ) [NeZero L] [NeZero T] (R T' : ℕ)
    (U : Config4 L T) :
    rectWilsonLoopZ4 R T' (pullbackConfig (projPeriodic L T) U) = rectWilsonLoop4 R T' U := by
  unfold rectWilsonLoopZ4 rectWilsonLoop4 wilsonLoop4
  rw [wilsonLoopHolZ4_pullback, projPeriodic_origin]

lemma stepHolZ4_gaugeTransformZ4 (g : SiteZ4 → SU2) (U : ConfigZ4) (z : SiteZ4)
    (d : Fin 4 × Bool) :
    stepHolZ4 (gaugeTransformZ4 g U) z d = g z * stepHolZ4 U z d * (g (stepDirZ4 z d))⁻¹ := by
  rcases d with ⟨μ, b⟩
  cases b
  · have hsb : stepSiteZ4 (backSiteZ4 z μ) μ = z := by
      rcases z with ⟨x0, x1, x2, x3⟩; fin_cases μ <;> simp [stepSiteZ4, backSiteZ4]
    simp only [stepHolZ4, stepDirZ4, Bool.false_eq_true, ↓reduceIte, gaugeTransformZ4, hsb]
    group
  · simp only [stepHolZ4, stepDirZ4, ↓reduceIte, gaugeTransformZ4]

lemma wilsonLoopHolZ4_gaugeTransformZ4 (g : SiteZ4 → SU2) (U : ConfigZ4)
    (z : SiteZ4) (ds : List (Fin 4 × Bool)) :
    wilsonLoopHolZ4 (gaugeTransformZ4 g U) z ds =
      g z * wilsonLoopHolZ4 U z ds * (g (pathEndZ4 z ds))⁻¹ := by
  induction ds generalizing z with
  | nil => simp [wilsonLoopHolZ4, pathEndZ4]
  | cons d ds ih =>
    simp only [wilsonLoopHolZ4, pathEndZ4, stepHolZ4_gaugeTransformZ4, ih (stepDirZ4 z d)]
    group

lemma pathEndZ4_append (z : SiteZ4) (ds₁ ds₂ : List (Fin 4 × Bool)) :
    pathEndZ4 z (ds₁ ++ ds₂) = pathEndZ4 (pathEndZ4 z ds₁) ds₂ := by
  induction ds₁ generalizing z with
  | nil => rfl
  | cons d ds ih => exact ih (stepDirZ4 z d)

lemma pathEndZ4_rectLoopSteps (z : SiteZ4) (R T' : ℕ) :
    pathEndZ4 z (rectLoopSteps R T') = z := by
  have hrep_step : ∀ (w : SiteZ4) (μ : Fin 4) (n : ℕ),
      pathEndZ4 w (List.replicate n (μ, true)) = (fun y => stepSiteZ4 y μ)^[n] w := by
    intro w μ n; induction n generalizing w with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, pathEndZ4, stepDirZ4] using ih (stepSiteZ4 w μ)
  have hrep_back : ∀ (w : SiteZ4) (μ : Fin 4) (n : ℕ),
      pathEndZ4 w (List.replicate n (μ, false)) = (fun y => backSiteZ4 y μ)^[n] w := by
    intro w μ n; induction n generalizing w with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, pathEndZ4, stepDirZ4] using ih (backSiteZ4 w μ)
  have h0 : ∀ (a b c d : ℤ) (n : ℕ),
      (fun y => stepSiteZ4 y 0)^[n] (a, b, c, d) = (a + n, b, c, d) := by
    intro a b c d n; induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      change (fun y => stepSiteZ4 y 0)^[n] (a + 1, b, c, d) = _
      rw [ih]; simp only [Prod.mk.injEq, and_true]; omega
  have h3 : ∀ (a b c d : ℤ) (n : ℕ),
      (fun y => stepSiteZ4 y 3)^[n] (a, b, c, d) = (a, b, c, d + n) := by
    intro a b c d n; induction n generalizing d with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      change (fun y => stepSiteZ4 y 3)^[n] (a, b, c, d + 1) = _
      rw [ih]; simp only [Prod.mk.injEq, true_and]; omega
  have hb0 : ∀ (a b c d : ℤ) (n : ℕ),
      (fun y => backSiteZ4 y 0)^[n] (a, b, c, d) = (a - n, b, c, d) := by
    intro a b c d n; induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      change (fun y => backSiteZ4 y 0)^[n] (a - 1, b, c, d) = _
      rw [ih]; simp only [Prod.mk.injEq, and_true]; omega
  have hb3 : ∀ (a b c d : ℤ) (n : ℕ),
      (fun y => backSiteZ4 y 3)^[n] (a, b, c, d) = (a, b, c, d - n) := by
    intro a b c d n; induction n generalizing d with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      change (fun y => backSiteZ4 y 3)^[n] (a, b, c, d - 1) = _
      rw [ih]; simp only [Prod.mk.injEq, true_and]; omega
  rcases z with ⟨a, b, c, d⟩
  unfold rectLoopSteps
  rw [pathEndZ4_append, pathEndZ4_append, pathEndZ4_append,
    hrep_step, hrep_step, hrep_back, hrep_back, h0, h3, hb0, hb3]
  ext <;> simp

theorem rectWilsonLoopZ4_gauge_invariant (R T' : ℕ) (g : SiteZ4 → SU2) (U : ConfigZ4) :
    rectWilsonLoopZ4 R T' (gaugeTransformZ4 g U) = rectWilsonLoopZ4 R T' U := by
  unfold rectWilsonLoopZ4
  rw [wilsonLoopHolZ4_gaugeTransformZ4, pathEndZ4_rectLoopSteps, SU2.normTrace_conj]

lemma measurable_wilsonLoopHolZ4 (z : SiteZ4) (ds : List (Fin 4 × Bool)) :
    Measurable (fun U : ConfigZ4 => wilsonLoopHolZ4 U z ds) := by
  induction ds generalizing z with
  | nil => exact measurable_const
  | cons d ds ih =>
    have hm1 : Measurable (fun U : ConfigZ4 => stepHolZ4 U z d) := by
      rcases d with ⟨μ, b⟩
      cases b
      · exact (continuous_inv (G := SU2)).measurable.comp (measurable_pi_apply _)
      · exact measurable_pi_apply _
    exact hm1.mul (ih (stepDirZ4 z d))

lemma siteZ4Norm_stepDirZ4_le (z : SiteZ4) (d : Fin 4 × Bool) :
    siteZ4Norm (stepDirZ4 z d) ≤ siteZ4Norm z + 1 := by
  rcases z with ⟨a, b, c, t⟩
  rcases d with ⟨μ, dir⟩
  cases dir <;> fin_cases μ <;> simp [stepDirZ4, stepSiteZ4, backSiteZ4, siteZ4Norm] <;> omega

lemma wilsonLoopHolZ4_dep (z : SiteZ4) (ds : List (Fin 4 × Bool)) (U V : ConfigZ4)
    (hUV : ∀ e : LinkZ4, siteZ4Norm e.1 ≤ siteZ4Norm z + ds.length → U e = V e) :
    wilsonLoopHolZ4 U z ds = wilsonLoopHolZ4 V z ds := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih =>
    simp only [wilsonLoopHolZ4]
    have hlen : (d :: ds).length = ds.length + 1 := List.length_cons
    congr 1
    · rcases d with ⟨μ, b⟩
      cases b
      · have hnorm : siteZ4Norm (backSiteZ4 z μ) ≤ siteZ4Norm z + ((μ, false) :: ds).length := by
          have := siteZ4Norm_stepDirZ4_le z (μ, false)
          simp only [stepDirZ4, Bool.false_eq_true, ↓reduceIte] at this
          rw [List.length_cons]
          omega
        simp only [stepHolZ4, Bool.false_eq_true, ↓reduceIte, hUV (backSiteZ4 z μ, μ) hnorm]
      · have hnorm : siteZ4Norm ((z, μ) : LinkZ4).1 ≤ siteZ4Norm z + ((μ, true) :: ds).length := by
          dsimp; omega
        simp only [stepHolZ4, ↓reduceIte, hUV (z, μ) hnorm]
    · refine ih (stepDirZ4 z d) fun e he => hUV e ?_
      have := siteZ4Norm_stepDirZ4_le z d
      omega

theorem rectWilsonLoopZ4_isLocalObs4 (R T' : ℕ) : IsLocalObs4 (rectWilsonLoopZ4 R T') := by
  refine ⟨2 * R + 2 * T', 1,
    SU2.continuous_normTrace.measurable.comp (measurable_wilsonLoopHolZ4 _ _),
    fun U => SU2.abs_normTrace_le_one _, fun U V hUV => ?_⟩
  unfold rectWilsonLoopZ4
  congr 1
  refine wilsonLoopHolZ4_dep (0, 0, 0, 0) (rectLoopSteps R T') U V fun e he => hUV e ?_
  have hlen : (rectLoopSteps R T').length = 2 * R + 2 * T' := by
    simp [rectLoopSteps]; omega
  have h0 : siteZ4Norm (0, 0, 0, 0) = 0 := by simp [siteZ4Norm]
  omega

def adjRectWilsonLoop4 {L T : ℕ} [NeZero L] [NeZero T] (R T' : ℕ) (U : Config4 L T) : ℝ :=
  4 * (rectWilsonLoop4 R T' U) ^ 2 - 1

def centerFlipConfig4 {L T : ℕ} (σ : Link4 L T → Bool) (U : Config4 L T) : Config4 L T :=
  fun e => centerElem (σ e) * U e

def centerFlipConfig4Equiv {L T : ℕ} (σ : Link4 L T → Bool) :
    Config4 L T ≃ᵐ Config4 L T :=
  piMulEquiv (fun e => centerElem (σ e)) (fun _ => 1)

lemma centerFlipConfig4Equiv_apply {L T : ℕ} (σ : Link4 L T → Bool) (U : Config4 L T) :
    centerFlipConfig4Equiv σ U = centerFlipConfig4 σ U := by
  funext e
  simp [centerFlipConfig4Equiv, piMulEquiv, centerFlipConfig4]

lemma centerFlipConfig4Equiv_measurePreserving {L T : ℕ} (σ : Link4 L T → Bool) :
    MeasurePreserving (centerFlipConfig4Equiv σ) (configHaar4 L T) (configHaar4 L T) :=
  measurePreserving_piHaar_mul (fun e => centerElem (σ e)) (fun _ => 1)

lemma centerFlipConfig4_measurePreserving {L T : ℕ} (σ : Link4 L T → Bool) :
    MeasurePreserving (centerFlipConfig4 σ) (configHaar4 L T) (configHaar4 L T) := by
  have heq : centerFlipConfig4 σ = centerFlipConfig4Equiv σ :=
    funext fun U => (centerFlipConfig4Equiv_apply σ U).symm
  rw [heq]
  exact centerFlipConfig4Equiv_measurePreserving σ

def pathFlipParity4 {L T : ℕ} [NeZero L] [NeZero T] (σ : Link4 L T → Bool) :
    Site4 L T → List (Fin 4 × Bool) → Bool
  | _, [] => false
  | x, d :: ds =>
      let e : Link4 L T := if d.2 then (x, d.1) else (backSite4 x d.1, d.1)
      xor (σ e) (pathFlipParity4 σ (stepDir4 x d) ds)

lemma wilsonLoopHol4_centerFlip {L T : ℕ} [NeZero L] [NeZero T]
    (σ : Link4 L T → Bool) (U : Config4 L T) (x : Site4 L T) (ds : List (Fin 4 × Bool)) :
    wilsonLoopHol4 (centerFlipConfig4 σ U) x ds =
      centerElem (pathFlipParity4 σ x ds) * wilsonLoopHol4 U x ds := by
  induction ds generalizing x with
  | nil => simp [wilsonLoopHol4, pathFlipParity4, centerElem]
  | cons d ds ih =>
    simp only [wilsonLoopHol4, pathFlipParity4, ih (stepDir4 x d)]
    have hstep : stepHol4 (centerFlipConfig4 σ U) x d =
        centerElem (σ (if d.2 then (x, d.1) else (backSite4 x d.1, d.1))) * stepHol4 U x d := by
      rcases d with ⟨μ, b⟩
      cases b
      · simp only [stepHol4, Bool.false_eq_true, ↓reduceIte, centerFlipConfig4, mul_inv_rev,
          centerElem_inv, centerElem_mul_comm]
      · rfl
    rw [hstep, centerElem_xor]
    have hcomm := centerElem_mul_comm (pathFlipParity4 σ (stepDir4 x d) ds) (stepHol4 U x d)
    calc
      centerElem (σ (if d.2 = true then (x, d.1) else (backSite4 x d.1, d.1))) * stepHol4 U x d *
          (centerElem (pathFlipParity4 σ (stepDir4 x d) ds) * wilsonLoopHol4 U (stepDir4 x d) ds)
          = centerElem (σ (if d.2 = true then (x, d.1) else (backSite4 x d.1, d.1))) *
              (stepHol4 U x d * centerElem (pathFlipParity4 σ (stepDir4 x d) ds)) *
              wilsonLoopHol4 U (stepDir4 x d) ds := by group
      _ = centerElem (σ (if d.2 = true then (x, d.1) else (backSite4 x d.1, d.1))) *
            (centerElem (pathFlipParity4 σ (stepDir4 x d) ds) * stepHol4 U x d) *
            wilsonLoopHol4 U (stepDir4 x d) ds := by rw [← hcomm]
      _ = _ := by group

theorem rectWilsonLoop4_centerFlip {L T : ℕ} [NeZero L] [NeZero T] (R T' : ℕ)
    (σ : Link4 L T → Bool) (U : Config4 L T) :
    rectWilsonLoop4 R T' (centerFlipConfig4 σ U) =
      (if pathFlipParity4 σ (origin4 L T) (rectLoopSteps R T') then -1 else 1) *
        rectWilsonLoop4 R T' U := by
  unfold rectWilsonLoop4 wilsonLoop4
  rw [wilsonLoopHol4_centerFlip, SU2.normTrace_centerElem_mul]

theorem adjRectWilsonLoop4_center_invariant {L T : ℕ} [NeZero L] [NeZero T] (R T' : ℕ)
    (σ : Link4 L T → Bool) (U : Config4 L T) :
    adjRectWilsonLoop4 R T' (centerFlipConfig4 σ U) = adjRectWilsonLoop4 R T' U := by
  unfold adjRectWilsonLoop4
  rw [rectWilsonLoop4_centerFlip]
  cases pathFlipParity4 σ (origin4 L T) (rectLoopSteps R T') <;> simp

def siteCoord4 {L T : ℕ} (x : Site4 L T) : Fin 4 → ℕ
  | 0 => x.1.val
  | 1 => x.2.1.val
  | 2 => x.2.2.1.val
  | 3 => x.2.2.2.val

def plaqTwistSign4 {L T : ℕ} (b : Fin 4 × Fin 4 → Bool) (x : Site4 L T) (p : Fin 4 × Fin 4) : ℝ :=
  if b p ∧ siteCoord4 x p.1 = 0 ∧ siteCoord4 x p.2 = 0 then -1 else 1

def wilsonTwistedAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (b : Fin 4 × Fin 4 → Bool) (β : ℝ) (U : Config4 L T) : ℝ :=
  β * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    plaqTwistSign4 b x p * SU2.normTrace (plaquetteHol4 U x p.1 p.2)

def wilsonTwistedPartition4 (L T : ℕ) [NeZero L] [NeZero T]
    (b : Fin 4 × Fin 4 → Bool) (β : ℝ) : ℝ :=
  ∫ U, Real.exp (wilsonTwistedAction4 b β U) ∂configHaar4 L T

def twist03 : Fin 4 × Fin 4 → Bool := fun p => decide (p = (0, 3))

def twistEmpty : Fin 4 × Fin 4 → Bool := fun _ => false

def wilsonSingleTwistPartition4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) : ℝ :=
  wilsonTwistedPartition4 L T twist03 β

lemma wilsonTwistedAction4_empty {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (U : Config4 L T) :
    wilsonTwistedAction4 twistEmpty β U = wilsonAction4 β U := by
  unfold wilsonTwistedAction4 wilsonAction4 plaqTwistSign4 twistEmpty
  simp

lemma wilsonTwistedPartition4_empty (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) :
    wilsonTwistedPartition4 L T twistEmpty β = wilsonPartition4 L T β := by
  unfold wilsonTwistedPartition4 wilsonPartition4 wilsonWeight4
  simp_rw [wilsonTwistedAction4_empty]

def wilsonPlaneTwistedAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (τ : Fin L × Fin T → Bool) (β : ℝ) (U : Config4 L T) : ℝ :=
  β * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    (if p = (0, 3) ∧ τ (x.1, x.2.2.2) then -1 else 1) *
      SU2.normTrace (plaquetteHol4 U x p.1 p.2)

def wilsonPlaneTwistedPartition4 (L T : ℕ) [NeZero L] [NeZero T]
    (τ : Fin L × Fin T → Bool) (β : ℝ) : ℝ :=
  ∫ U, Real.exp (wilsonPlaneTwistedAction4 τ β U) ∂configHaar4 L T

lemma wilsonPlaneTwistedAction4_false {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (U : Config4 L T) :
    wilsonPlaneTwistedAction4 (fun _ => false) β U = wilsonAction4 β U := by
  unfold wilsonPlaneTwistedAction4 wilsonAction4
  simp

lemma wilsonPlaneTwistedAction4_single00 {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (U : Config4 L T) :
    wilsonPlaneTwistedAction4 (fun q => decide (q = (0, 0))) β U =
      wilsonTwistedAction4 twist03 β U := by
  unfold wilsonPlaneTwistedAction4 wilsonTwistedAction4 plaqTwistSign4 twist03
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p = (0, 3)
  · subst hp
    by_cases hx1 : x.1 = 0 <;> by_cases hx3 : x.2.2.2 = 0 <;>
      simp [hx1, hx3, siteCoord4]
  · simp [hp]

private lemma boolSign_xor (a b : Bool) (r : ℝ) :
    (if xor a b = true then (-1 : ℝ) else 1) * r =
      (if a = true then (-1 : ℝ) else 1) * ((if b = true then (-1 : ℝ) else 1) * r) := by
  cases a <;> cases b <;> simp

lemma plaquetteHol4_centerFlip {L T : ℕ} [NeZero L] [NeZero T]
    (σ : Link4 L T → Bool) (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    plaquetteHol4 (centerFlipConfig4 σ U) x μ ν =
      centerElem (xor (xor (xor (σ (x, μ)) (σ (stepSite4 x μ, ν)))
        (σ (stepSite4 x ν, μ))) (σ (x, ν))) * plaquetteHol4 U x μ ν := by
  unfold plaquetteHol4 centerFlipConfig4
  simp only [mul_inv_rev, centerElem_inv]
  rw [centerElem_xor, centerElem_xor, centerElem_xor]
  have hc1 := centerElem_mul_comm (σ (stepSite4 x μ, ν)) (U (x, μ))
  have hc2 := centerElem_mul_comm (σ (stepSite4 x ν, μ)) (U (x, μ) * U (stepSite4 x μ, ν))
  have hc3 := centerElem_mul_comm (σ (x, ν))
    (U (x, μ) * U (stepSite4 x μ, ν) * (U (stepSite4 x ν, μ))⁻¹)
  have hc4 := centerElem_mul_comm (σ (stepSite4 x ν, μ)) (U (stepSite4 x ν, μ))⁻¹
  have hc5 := centerElem_mul_comm (σ (x, ν)) (U (x, ν))⁻¹
  rw [← hc4, ← hc5]
  calc
    centerElem (σ (x, μ)) * U (x, μ) * (centerElem (σ (stepSite4 x μ, ν)) * U (stepSite4 x μ, ν)) *
        (centerElem (σ (stepSite4 x ν, μ)) * (U (stepSite4 x ν, μ))⁻¹) *
        (centerElem (σ (x, ν)) * (U (x, ν))⁻¹)
        = (centerElem (σ (x, μ)) * (U (x, μ) * centerElem (σ (stepSite4 x μ, ν))) *
            U (stepSite4 x μ, ν)) *
          (centerElem (σ (stepSite4 x ν, μ)) * (U (stepSite4 x ν, μ))⁻¹) *
          (centerElem (σ (x, ν)) * (U (x, ν))⁻¹) := by group
    _ = (centerElem (σ (x, μ)) * centerElem (σ (stepSite4 x μ, ν)) *
            (U (x, μ) * U (stepSite4 x μ, ν))) *
          (centerElem (σ (stepSite4 x ν, μ)) * (U (stepSite4 x ν, μ))⁻¹) *
          (centerElem (σ (x, ν)) * (U (x, ν))⁻¹) := by rw [← hc1]; group
    _ = (centerElem (σ (x, μ)) * centerElem (σ (stepSite4 x μ, ν)) *
            ((U (x, μ) * U (stepSite4 x μ, ν)) * centerElem (σ (stepSite4 x ν, μ))) *
            (U (stepSite4 x ν, μ))⁻¹) *
          (centerElem (σ (x, ν)) * (U (x, ν))⁻¹) := by group
    _ = (centerElem (σ (x, μ)) * centerElem (σ (stepSite4 x μ, ν)) *
            centerElem (σ (stepSite4 x ν, μ)) *
            (U (x, μ) * U (stepSite4 x μ, ν) * (U (stepSite4 x ν, μ))⁻¹)) *
          (centerElem (σ (x, ν)) * (U (x, ν))⁻¹) := by rw [← hc2]; group
    _ = centerElem (σ (x, μ)) * centerElem (σ (stepSite4 x μ, ν)) *
          centerElem (σ (stepSite4 x ν, μ)) *
          ((U (x, μ) * U (stepSite4 x μ, ν) * (U (stepSite4 x ν, μ))⁻¹) *
            centerElem (σ (x, ν))) * (U (x, ν))⁻¹ := by group
    _ = _ := by rw [← hc3]; group

theorem wilsonPlaneTwistedPartition4_toggle_t {L T : ℕ} [NeZero L] [NeZero T]
    (_hT : 2 ≤ T) (τ : Fin L × Fin T → Bool) (a : Fin L) (b : Fin T) (β : ℝ) :
    wilsonPlaneTwistedPartition4 L T
      (fun q => xor (τ q) (xor (decide (q = (a, b))) (decide (q = (a, finPredMod b))))) β =
    wilsonPlaneTwistedPartition4 L T τ β := by
  let σ : Link4 L T → Bool := fun e => decide (e.2 = 0 ∧ e.1.1 = a ∧ e.1.2.2.2 = b)
  unfold wilsonPlaneTwistedPartition4
  rw [← (centerFlipConfig4Equiv_measurePreserving σ).integral_comp'
    (g := fun U => Real.exp (wilsonPlaneTwistedAction4 τ β U))]
  congr 1; funext U; rw [centerFlipConfig4Equiv_apply]; congr 1
  unfold wilsonPlaneTwistedAction4
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p hp => ?_
  rw [plaquetteHol4_centerFlip, SU2.normTrace_centerElem_mul]
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rcases p with ⟨μ, ν⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have hσ_not0 : ∀ (y : Site4 L T) (α : Fin 4), α ≠ 0 → σ (y, α) = false := fun y α hα => by
    simp [σ, hα]
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hν0 : ν ≠ 0 := hne.symm
    rw [hσ_not0 _ ν hν0, hσ_not0 _ ν hν0]
    simp only [Bool.xor_false]
    by_cases hν3 : ν = 3
    · subst hν3
      have h1 : σ (x, 0) = decide ((x.1, x.2.2.2) = (a, b)) := by
        simp [σ, Prod.ext_iff]
      have h2 : σ (stepSite4 x 3, 0) = decide ((x.1, x.2.2.2) = (a, finPredMod b)) := by
        simp only [σ, stepSite4, true_and, Prod.ext_iff, decide_eq_decide]
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨ha, ?_⟩
          rw [← hb, finPredMod_finSuccMod]
        · rintro ⟨ha, hb⟩
          exact ⟨ha, by rw [hb, finSuccMod_finPredMod]⟩
      rw [h1, h2]
      simp only [true_and]
      exact boolSign_xor _ _ _
    · have hst : (stepSite4 x ν).1 = x.1 ∧ (stepSite4 x ν).2.2.2 = x.2.2.2 := by
        fin_cases ν <;> first | exact absurd rfl hν0 | exact absurd rfl hν3 | exact ⟨rfl, rfl⟩
      have heq : σ (stepSite4 x ν, 0) = σ (x, 0) := by simp [σ, hst.1, hst.2]
      rw [heq, Bool.xor_self]
      have hne03 : ((0, ν) : Fin 4 × Fin 4) ≠ (0, 3) := fun h => hν3 (congrArg Prod.snd h)
      simp [hne03]
  · have hν0 : ν ≠ 0 := by
      intro h; subst h; exact absurd hlt (not_lt_of_ge (Fin.zero_le μ))
    rw [hσ_not0 _ μ hμ0, hσ_not0 _ ν hν0, hσ_not0 _ μ hμ0, hσ_not0 _ ν hν0]
    have hne03 : ((μ, ν) : Fin 4 × Fin 4) ≠ (0, 3) := fun h => hμ0 (congrArg Prod.fst h)
    simp [hne03]

theorem wilsonPlaneTwistedPartition4_toggle_x {L T : ℕ} [NeZero L] [NeZero T]
    (_hL : 2 ≤ L) (τ : Fin L × Fin T → Bool) (a : Fin L) (b : Fin T) (β : ℝ) :
    wilsonPlaneTwistedPartition4 L T
      (fun q => xor (τ q) (xor (decide (q = (a, b))) (decide (q = (finPredMod a, b))))) β =
    wilsonPlaneTwistedPartition4 L T τ β := by
  let σ : Link4 L T → Bool := fun e => decide (e.2 = 3 ∧ e.1.1 = a ∧ e.1.2.2.2 = b)
  unfold wilsonPlaneTwistedPartition4
  rw [← (centerFlipConfig4Equiv_measurePreserving σ).integral_comp'
    (g := fun U => Real.exp (wilsonPlaneTwistedAction4 τ β U))]
  congr 1; funext U; rw [centerFlipConfig4Equiv_apply]; congr 1
  unfold wilsonPlaneTwistedAction4
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p hp => ?_
  rw [plaquetteHol4_centerFlip, SU2.normTrace_centerElem_mul]
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rcases p with ⟨μ, ν⟩
  have hμ3 : μ ≠ 3 := by intro h; subst h; exact absurd hlt (not_lt_of_ge (Fin.le_last ν))
  have hσ_not3 : ∀ (y : Site4 L T) (α : Fin 4), α ≠ 3 → σ (y, α) = false := fun y α hα => by
    simp [σ, hα]
  rw [hσ_not3 _ μ hμ3, hσ_not3 _ μ hμ3]
  by_cases hν3 : ν = 3
  · subst hν3
    simp only [Bool.false_xor, Bool.xor_false]
    by_cases hμ0 : μ = 0
    · subst hμ0
      have h1 : σ (x, 3) = decide ((x.1, x.2.2.2) = (a, b)) := by
        simp [σ, Prod.ext_iff]
      have h2 : σ (stepSite4 x 0, 3) = decide ((x.1, x.2.2.2) = (finPredMod a, b)) := by
        simp only [σ, stepSite4, true_and, Prod.ext_iff, decide_eq_decide]
        constructor
        · rintro ⟨ha, hb⟩
          exact ⟨by rw [← ha, finPredMod_finSuccMod], hb⟩
        · rintro ⟨ha, hb⟩
          exact ⟨by rw [ha, finSuccMod_finPredMod], hb⟩
      rw [h1, h2]
      simp only [true_and]
      rw [Bool.xor_comm (decide ((x.1, x.2.2.2) = (finPredMod a, b)))]
      exact boolSign_xor _ _ _
    · have hst : (stepSite4 x μ).1 = x.1 ∧ (stepSite4 x μ).2.2.2 = x.2.2.2 := by
        fin_cases μ <;> first | exact absurd rfl hμ0 | exact absurd rfl hμ3 | exact ⟨rfl, rfl⟩
      have heq : σ (stepSite4 x μ, 3) = σ (x, 3) := by simp [σ, hst.1, hst.2]
      rw [heq, Bool.xor_self]
      have hne03 : ((μ, 3) : Fin 4 × Fin 4) ≠ (0, 3) := fun h => hμ0 (congrArg Prod.fst h)
      simp [hne03]
  · rw [hσ_not3 _ ν hν3, hσ_not3 _ ν hν3]
    have hne03 : ((μ, ν) : Fin 4 × Fin 4) ≠ (0, 3) := fun h => hν3 (congrArg Prod.snd h)
    simp [hne03]

def planeTwistParity {L T : ℕ} (τ : Fin L × Fin T → Bool) : Bool :=
  decide ((Finset.univ.filter fun q : Fin L × Fin T => τ q = true).card % 2 = 1)

private lemma planeTwistParity_xor_pair {L T : ℕ} (τ : Fin L × Fin T → Bool)
    {p₁ p₂ : Fin L × Fin T} (_hne : p₁ ≠ p₂) :
    planeTwistParity (fun q => xor (τ q) (xor (decide (q = p₁)) (decide (q = p₂)))) =
      planeTwistParity τ := by
  let toggle1 : (Fin L × Fin T → Bool) → Fin L × Fin T → (Fin L × Fin T → Bool) :=
    fun f p q => xor (f q) (decide (q = p))
  have h1 : ∀ (f : Fin L × Fin T → Bool) (p : Fin L × Fin T),
      planeTwistParity (toggle1 f p) = !(planeTwistParity f) := by
    intro f p
    unfold planeTwistParity toggle1
    set s := Finset.univ.filter fun q : Fin L × Fin T => f q = true
    by_cases hp : f p = true
    · have hmem : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      have heq : (Finset.univ.filter fun q : Fin L × Fin T => xor (f q) (decide (q = p)) = true) =
          s.erase p := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s]
        by_cases hqp : q = p
        · subst hqp; simp [hp]
        · simp [hqp]
      rw [heq, Finset.card_erase_of_mem hmem]
      have hpos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨p, hmem⟩
      cases hmod : s.card % 2 with
      | zero => simp [show (s.card - 1) % 2 = 1 by omega]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        simp [show (s.card - 1) % 2 = 0 by omega]
    · have hnot : p ∉ s := fun hm => hp (Finset.mem_filter.mp hm).2
      have hpf : f p = false := Bool.eq_false_iff.mpr hp
      have heq : (Finset.univ.filter fun q : Fin L × Fin T => xor (f q) (decide (q = p)) = true) =
          insert p s := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s]
        by_cases hqp : q = p
        · subst hqp; simp [hpf]
        · simp [hqp]
      rw [heq, Finset.card_insert_of_notMem hnot]
      cases hmod : s.card % 2 with
      | zero => simp [show (s.card + 1) % 2 = 1 by omega]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        simp [show (s.card + 1) % 2 = 0 by omega]
  have hcomp : (fun q => xor (τ q) (xor (decide (q = p₁)) (decide (q = p₂)))) =
      toggle1 (toggle1 τ p₁) p₂ := by
    funext q; simp [toggle1]
  rw [hcomp, h1, h1, Bool.not_not]

theorem wilsonPlaneTwistedPartition4_eq_of_parity {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (τ : Fin L × Fin T → Bool) (β : ℝ) :
    wilsonPlaneTwistedPartition4 L T τ β =
      if planeTwistParity τ then wilsonSingleTwistPartition4 L T β else wilsonPartition4 L T β := by
  have hmove_t : ∀ (τ' : Fin L × Fin T → Bool) (a : Fin L) (k : ℕ) (hk : k < T),
      wilsonPlaneTwistedPartition4 L T τ' β =
        wilsonPlaneTwistedPartition4 L T
          (fun q => xor (τ' q) (xor (decide (q = (a, ⟨k, hk⟩))) (decide (q = (a, 0))))) β := by
    intro τ' a k
    induction k generalizing τ' with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin T) = 0 := rfl
      simp [h0]
    | succ k ih =>
      intro hk
      have hstep := (wilsonPlaneTwistedPartition4_toggle_t hT τ' a ⟨k + 1, hk⟩ β).symm
      have hpred : finPredMod (⟨k + 1, hk⟩ : Fin T) = ⟨k, by omega⟩ := by
        apply Fin.ext
        simp only [finPredMod]
        rw [show k + 1 + T - 1 = k + T by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hpred] at hstep
      rw [hstep, ih _ (by omega)]
      congr 1; funext q
      cases τ' q <;> cases decide (q = (a, ⟨k + 1, hk⟩)) <;>
        cases decide (q = (a, ⟨k, by omega⟩)) <;> cases decide (q = (a, 0)) <;> rfl
  have hmove_x : ∀ (τ' : Fin L × Fin T → Bool) (k : ℕ) (hk : k < L),
      wilsonPlaneTwistedPartition4 L T τ' β =
        wilsonPlaneTwistedPartition4 L T
          (fun q => xor (τ' q) (xor (decide (q = (⟨k, hk⟩, 0))) (decide (q = (0, 0))))) β := by
    intro τ' k
    induction k generalizing τ' with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin L) = 0 := rfl
      simp [h0]
    | succ k ih =>
      intro hk
      have hstep := (wilsonPlaneTwistedPartition4_toggle_x hL τ' ⟨k + 1, hk⟩ 0 β).symm
      have hpred : finPredMod (⟨k + 1, hk⟩ : Fin L) = ⟨k, by omega⟩ := by
        apply Fin.ext
        simp only [finPredMod]
        rw [show k + 1 + L - 1 = k + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hpred] at hstep
      rw [hstep, ih _ (by omega)]
      congr 1; funext q
      cases τ' q <;> cases decide (q = (⟨k + 1, hk⟩, 0)) <;>
        cases decide (q = (⟨k, by omega⟩, 0)) <;> cases decide (q = (0, 0)) <;> rfl
  have hmove : ∀ (τ' : Fin L × Fin T → Bool) (p : Fin L × Fin T),
      wilsonPlaneTwistedPartition4 L T τ' β =
        wilsonPlaneTwistedPartition4 L T
          (fun q => xor (τ' q) (xor (decide (q = p)) (decide (q = (0, 0))))) β := by
    intro τ' ⟨a, b⟩
    rw [hmove_t τ' a b.val b.isLt, hmove_x _ a.val a.isLt]
    congr 1; funext q
    cases τ' q <;> cases decide (q = (a, b)) <;> cases decide (q = (a, 0)) <;>
      cases decide (q = (0, 0)) <;> rfl
  let offCount : (Fin L × Fin T → Bool) → ℕ :=
    fun f => (Finset.univ.filter fun q : Fin L × Fin T => q ≠ (0, 0) ∧ f q = true).card
  suffices h : ∀ (n : ℕ) (f : Fin L × Fin T → Bool), offCount f = n →
      wilsonPlaneTwistedPartition4 L T f β =
        if planeTwistParity f then wilsonSingleTwistPartition4 L T β else wilsonPartition4 L T β by
    exact h (offCount τ) τ rfl
  intro n
  induction n with
  | zero =>
    intro f h0
    have hoff : ∀ q : Fin L × Fin T, q ≠ (0, 0) → f q = false := by
      intro q hq
      by_contra hne
      have ht : f q = true := by cases hf : f q <;> simp_all
      have hmem : q ∈ Finset.univ.filter (fun q : Fin L × Fin T => q ≠ (0, 0) ∧ f q = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq, ht⟩
      have hpos : 0 < offCount f := Finset.card_pos.mpr ⟨q, hmem⟩
      omega
    cases hf0 : f (0, 0)
    · have hf_eq : f = fun _ => false := funext fun q => by
        by_cases hq : q = (0, 0)
        · subst hq; exact hf0
        · exact hoff q hq
      subst hf_eq
      have hp : planeTwistParity (L := L) (T := T) (fun _ => false) = false := by
        simp [planeTwistParity]
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      unfold wilsonPlaneTwistedPartition4 wilsonPartition4 wilsonWeight4
      simp_rw [wilsonPlaneTwistedAction4_false]
    · have hf_eq : f = fun q => decide (q = (0, 0)) := funext fun q => by
        by_cases hq : q = (0, 0)
        · subst hq; simp [hf0]
        · simp [hq, hoff q hq]
      subst hf_eq
      have hp : planeTwistParity (L := L) (T := T) (fun q => decide (q = (0, 0))) = true := by
        unfold planeTwistParity
        have hs : (Finset.univ.filter fun q : Fin L × Fin T => decide (q = (0, 0)) = true) =
            {(0, 0)} := by ext q; simp
        rw [hs]; simp
      simp only [hp, ↓reduceIte]
      unfold wilsonPlaneTwistedPartition4 wilsonSingleTwistPartition4 wilsonTwistedPartition4
      simp_rw [wilsonPlaneTwistedAction4_single00]
  | succ n ih =>
    intro f hn
    have hne_empty : (Finset.univ.filter fun q : Fin L × Fin T => q ≠ (0, 0) ∧ f q = true).Nonempty :=
      Finset.card_pos.mp (by dsimp only [offCount] at hn; omega)
    obtain ⟨p, hp_mem⟩ := hne_empty
    rcases (Finset.mem_filter.mp hp_mem).2 with ⟨hp_ne, hp_true⟩
    let f' : Fin L × Fin T → Bool :=
      fun q => xor (f q) (xor (decide (q = p)) (decide (q = (0, 0))))
    have hpar : planeTwistParity f' = planeTwistParity f :=
      planeTwistParity_xor_pair f hp_ne
    have hset : (Finset.univ.filter fun q : Fin L × Fin T => q ≠ (0, 0) ∧ f' q = true) =
        (Finset.univ.filter fun q : Fin L × Fin T => q ≠ (0, 0) ∧ f q = true).erase p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, f']
      by_cases hqp : q = p
      · subst hqp; simp [hp_ne, hp_true]
      · by_cases hq0 : q = (0, 0)
        · subst hq0; simp
        · simp [hqp, hq0]
    have hoff' : offCount f' = n := by
      dsimp only [offCount]
      rw [hset, Finset.card_erase_of_mem hp_mem]
      dsimp only [offCount] at hn
      omega
    rw [hmove f p, ih f' hoff', hpar]

theorem wilsonPlaneTwistedPartition4_two_cancel {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {p₁ p₂ : Fin L × Fin T} (hne : p₁ ≠ p₂) (β : ℝ) :
    wilsonPlaneTwistedPartition4 L T (fun q => xor (decide (q = p₁)) (decide (q = p₂))) β =
      wilsonPartition4 L T β := by
  rw [wilsonPlaneTwistedPartition4_eq_of_parity hL hT]
  have hpar : planeTwistParity (fun q : Fin L × Fin T => xor (decide (q = p₁)) (decide (q = p₂))) =
      false := by
    have h := planeTwistParity_xor_pair (fun _ : Fin L × Fin T => false) hne
    simpa [planeTwistParity] using h
  simp [hpar]

def IsPeriodicInfLimit (β : ℝ) (ω : (ConfigZ4 → ℝ) → ℝ) : Prop :=
  ∃ (L T : ℕ → ℕ) (_ : ∀ k, NeZero (L k)) (_ : ∀ k, NeZero (T k)),
    Tendsto L atTop atTop ∧
    Tendsto T atTop atTop ∧
    ∀ {F : ConfigZ4 → ℝ}, IsLocalObs4 F →
      Tendsto (fun k =>
        wilsonExpect4 (L k) (T k) β (fun U => F (pullbackConfig (projPeriodic (L k) (T k)) U)))
      atTop (𝓝 (ω F))

def IsEvenPeriodicInfLimit (β : ℝ) (ω : (ConfigZ4 → ℝ) → ℝ) : Prop :=
  ∃ (m M : ℕ → ℕ) (_ : ∀ k, NeZero (m k)) (_ : ∀ k, NeZero (M k)),
    Tendsto m atTop atTop ∧
    Tendsto M atTop atTop ∧
    ∀ {F : ConfigZ4 → ℝ}, IsLocalObs4 F →
      Tendsto (fun k =>
        wilsonExpect4 (2 * m k) (2 * M k) β
          (fun U => F (pullbackConfig (projPeriodic (2 * m k) (2 * M k)) U)))
      atTop (𝓝 (ω F))

lemma isPeriodicInfLimit_of_even {β : ℝ} {ω : (ConfigZ4 → ℝ) → ℝ}
    (h : IsEvenPeriodicInfLimit β ω) : IsPeriodicInfLimit β ω := by
  rcases h with ⟨m, M, hm0, hM0, hm, hM, hlim⟩
  refine ⟨fun k => 2 * m k, fun k => 2 * M k,
    fun k => inferInstance, fun k => inferInstance, ?_, ?_, fun hF => hlim hF⟩
  · exact tendsto_atTop_mono (fun k => by omega : ∀ k, m k ≤ 2 * m k) hm
  · exact tendsto_atTop_mono (fun k => by omega : ∀ k, M k ≤ 2 * M k) hM

theorem wilson4DInfExpect_isPeriodicInfLimit {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    IsPeriodicInfLimit β (wilson4DInfExpect β hβ) := by
  refine ⟨fun N => 2 * N + 3, fun N => 2 * (N + 2),
    fun N => ⟨by dsimp; omega⟩, fun N => ⟨by dsimp; omega⟩,
    tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N + 3) tendsto_id,
    tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * (N + 2)) tendsto_id,
    fun hF => ?_⟩
  simpa only [wilsonPeriodicBoxExpect] using (wilson4D_infinite_volume_exists hβ hF).1

def WilsonConfinementSU2 : Prop :=
  ∀ β : ℝ, 0 < β →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ ω : (ConfigZ4 → ℝ) → ℝ, IsPeriodicInfLimit β ω →
        ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
          |ω (rectWilsonLoopZ4 R T)| ≤ C * Real.exp (-c * (R : ℝ) * (T : ℝ))

end YMMassGap.Strings
end
