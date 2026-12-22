module

public import MassGap.WeakCoupling.PlaquetteDerivatives

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.CoarseFlux

namespace YMMassGap.WeakCoupling

section Counting

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma step_injective (μ : Fin 4) : Function.Injective fun x : Site4 L T => stepSite4 x μ :=
  Function.LeftInverse.injective (g := fun x => backSite4 x μ) fun x => backSite4_stepSite4 x μ

lemma sum_step_le (μ ν : Fin 4) (e : Link4 L T) :
    ∑ x : Site4 L T, (if e = (stepSite4 x μ, ν) then (1 : ℝ) else 0) ≤ if e.2 = ν then 1 else 0 := by
  by_cases h : e.2 = ν
  · rw [ite_eq_left h]
    calc ∑ x : Site4 L T, (if e = (stepSite4 x μ, ν) then (1 : ℝ) else 0)
        ≤ ∑ x : Site4 L T, if x = backSite4 e.1 μ then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs with h1 h2 h2 <;> norm_num
          exact h2 (by rw [h1, backSite4_stepSite4])
      _ = 1 := by simp
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun x _ => ite_eq_right fun k => h ?_).le
    rw [k]

lemma sum_site_le (ν : Fin 4) (e : Link4 L T) :
    ∑ x : Site4 L T, (if e = (x, ν) then (1 : ℝ) else 0) ≤ if e.2 = ν then 1 else 0 := by
  by_cases h : e.2 = ν
  · rw [ite_eq_left h]
    calc ∑ x : Site4 L T, (if e = (x, ν) then (1 : ℝ) else 0)
        ≤ ∑ x : Site4 L T, if x = e.1 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs with h1 h2 h2 <;> norm_num
          exact h2 (by rw [h1])
      _ = 1 := by simp
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun x _ => ite_eq_right fun k => h ?_).le
    rw [k]

lemma sum_mem_links_le (e : Link4 L T) :
    ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, (if e ∈ links x p then (1 : ℝ) else 0) ≤ 6 := by
  have h1 : ∀ (x : Site4 L T) (p : Fin 4 × Fin 4), (if e ∈ links x p then (1 : ℝ) else 0) ≤
      (if e = (x, p.1) then 1 else 0) + (if e = (stepSite4 x p.1, p.2) then 1 else 0) +
        (if e = (stepSite4 x p.2, p.1) then 1 else 0) + (if e = (x, p.2) then 1 else 0) := by
    intro x p
    have n : ∀ q : Prop, ∀ [Decidable q], (0 : ℝ) ≤ if q then 1 else 0 := fun q _ => by
      split_ifs <;> norm_num
    by_cases h : e ∈ links x p
    · rw [ite_eq_left h]
      simp only [links, Finset.mem_insert, Finset.mem_singleton] at h
      have a1 := n (e = (x, p.1))
      have a2 := n (e = (stepSite4 x p.1, p.2))
      have a3 := n (e = (stepSite4 x p.2, p.1))
      have a4 := n (e = (x, p.2))
      rcases h with h | h | h | h
      · have : (if e = (x, p.1) then (1 : ℝ) else 0) = 1 := ite_eq_left h
        linarith
      · have : (if e = (stepSite4 x p.1, p.2) then (1 : ℝ) else 0) = 1 := ite_eq_left h
        linarith
      · have : (if e = (stepSite4 x p.2, p.1) then (1 : ℝ) else 0) = 1 := ite_eq_left h
        linarith
      · have : (if e = (x, p.2) then (1 : ℝ) else 0) = 1 := ite_eq_left h
        linarith
    · rw [ite_eq_right h]
      have := n (e = (x, p.1)); have := n (e = (stepSite4 x p.1, p.2))
      have := n (e = (stepSite4 x p.2, p.1)); have := n (e = (x, p.2))
      linarith
  have h2 : ∀ ρ : Fin 4, ∑ p ∈ plaqPairs4, ((if ρ = p.1 then (1 : ℝ) else 0) +
      (if ρ = p.2 then 1 else 0) + (if ρ = p.1 then 1 else 0) + (if ρ = p.2 then 1 else 0)) = 6 := by
    have hpairs : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    intro ρ
    rw [hpairs]
    fin_cases ρ <;> simp <;> norm_num
  calc ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, (if e ∈ links x p then (1 : ℝ) else 0)
      ≤ ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, ((if e = (x, p.1) then (1 : ℝ) else 0) +
          (if e = (stepSite4 x p.1, p.2) then 1 else 0) +
          (if e = (stepSite4 x p.2, p.1) then 1 else 0) + (if e = (x, p.2) then 1 else 0)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => h1 x p
    _ = ∑ p ∈ plaqPairs4, (∑ x : Site4 L T, (if e = (x, p.1) then (1 : ℝ) else 0) +
          ∑ x : Site4 L T, (if e = (stepSite4 x p.1, p.2) then (1 : ℝ) else 0) +
          ∑ x : Site4 L T, (if e = (stepSite4 x p.2, p.1) then (1 : ℝ) else 0) +
          ∑ x : Site4 L T, (if e = (x, p.2) then (1 : ℝ) else 0)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => by simp only [Finset.sum_add_distrib]
    _ ≤ ∑ p ∈ plaqPairs4, ((if e.2 = p.1 then (1 : ℝ) else 0) + (if e.2 = p.2 then 1 else 0) +
          (if e.2 = p.1 then 1 else 0) + (if e.2 = p.2 then 1 else 0)) :=
        Finset.sum_le_sum fun p _ => add_le_add (add_le_add (add_le_add (sum_site_le _ _)
          (sum_step_le _ _ _)) (sum_step_le _ _ _)) (sum_site_le _ _)
    _ = 6 := h2 e.2

def touch (e' e : Link4 L T) : ℝ :=
  ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, if e ∈ links x p ∧ e' ∈ links x p then (1 : ℝ) else 0

lemma touch_nonneg (e' e : Link4 L T) : 0 ≤ touch e' e :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma touch_comm (e' e : Link4 L T) : touch e' e = touch e e' := by
  unfold touch; simp_rw [and_comm]

lemma sum_touch_le (e' : Link4 L T) : ∑ e, touch e' e ≤ 24 := by
  have card : ∀ (x : Site4 L T) (p : Fin 4 × Fin 4), ((links x p).card : ℝ) ≤ 4 := fun x p => by
    exact_mod_cast Finset.card_le_four
  calc ∑ e, touch e' e
      = ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
          ∑ e, (if e ∈ links x p ∧ e' ∈ links x p then (1 : ℝ) else 0) := by
        unfold touch
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, 4 * (if e' ∈ links x p then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => ?_
        by_cases h : e' ∈ links x p
        · simp only [h, and_true, ite_true, mul_one]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact card x p
        · simp [h]
    _ = 4 * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, (if e' ∈ links x p then (1 : ℝ) else 0) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ 24 := by linarith [sum_mem_links_le e']

end Counting

lemma schur {ι κ : Type*} [Fintype ι] [Fintype κ] {K : ι → κ → ℝ} {M : ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (row : ∀ i, ∑ j, K i j ≤ M) (col : ∀ j, ∑ i, K i j ≤ M) (v : κ → ℝ) :
    ∑ i, (∑ j, K i j * |v j|) ^ 2 ≤ M ^ 2 * ∑ j, v j ^ 2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hM : 0 ≤ M := (Finset.sum_nonneg fun j _ => hK i₀ j).trans (row i₀)
    have h1 : ∀ i, (∑ j, K i j * |v j|) ^ 2 ≤ M * ∑ j, K i j * v j ^ 2 := fun i => by
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(K i j))
        (fun j => √(K i j) * |v j|)
      have e1 : ∀ j, √(K i j) * (√(K i j) * |v j|) = K i j * |v j| := fun j => by
        rw [← mul_assoc, Real.mul_self_sqrt (hK i j)]
      have e2 : ∀ j, √(K i j) ^ 2 = K i j := fun j => Real.sq_sqrt (hK i j)
      have e3 : ∀ j, (√(K i j) * |v j|) ^ 2 = K i j * v j ^ 2 := fun j => by
        rw [mul_pow, e2, sq_abs]
      simp_rw [e1, e2, e3] at cs
      exact cs.trans (mul_le_mul_of_nonneg_right (row i)
        (Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (sq_nonneg _)))
    calc ∑ i, (∑ j, K i j * |v j|) ^ 2 ≤ ∑ i, M * ∑ j, K i j * v j ^ 2 :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = M * ∑ j, (∑ i, K i j) * v j ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ ≤ M * ∑ j, M * v j ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)) hM
      _ = M ^ 2 * ∑ j, v j ^ 2 := by rw [← Finset.mul_sum]; ring
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

section Flux

variable {L T : ℕ} [NeZero L] [NeZero T]

def far (e : Link4 L T) : Link4 (2 * L) (2 * T) := (stepSite4 (liftCorner4 e.1) e.2, e.2)

lemma lift_injective : Function.Injective (liftCorner4 (L := L) (T := T)) := by
  rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ h
  simp only [liftCorner4, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [Prod.mk.injEq]
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

lemma far_injective : Function.Injective (far (L := L) (T := T)) := by
  rintro ⟨x, μ⟩ ⟨y, ν⟩ h
  simp only [far, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  exact Prod.ext (lift_injective (step_injective μ h1)) rfl

lemma step_double {n : ℕ} [NeZero n] (a : Fin n) :
    finSuccMod (finSuccMod (⟨2 * a.val, by have := a.isLt; omega⟩ : Fin (2 * n))) =
      ⟨2 * (finSuccMod a).val, by have := (finSuccMod a).isLt; omega⟩ := by
  apply Fin.ext
  have ha := a.isLt
  have h1 : (finSuccMod (⟨2 * a.val, by omega⟩ : Fin (2 * n))).val = 2 * a.val + 1 := by
    change (2 * a.val + 1) % (2 * n) = 2 * a.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  change ((finSuccMod (⟨2 * a.val, by omega⟩ : Fin (2 * n))).val + 1) % (2 * n) =
    2 * ((a.val + 1) % n)
  rw [h1]
  by_cases hlt : a.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
  · have heq : a.val + 1 = n := by omega
    rw [heq, Nat.mod_self, show 2 * a.val + 1 + 1 = 2 * n by omega, Nat.mod_self, mul_zero]

lemma far_end (e : Link4 L T) :
    stepSite4 (far e).1 (far e).2 = liftCorner4 (stepSite4 e.1 e.2) := by
  obtain ⟨y, μ⟩ := e
  fin_cases μ <;> simp only [far, stepSite4, liftCorner4, step_double]

lemma near_ne_far (e e' : Link4 L T) : ((liftCorner4 e.1, e.2) : Link4 (2 * L) (2 * T)) ≠ far e' := by
  obtain ⟨⟨y0, y1, y2, y3⟩, μ⟩ := e
  obtain ⟨⟨z0, z1, z2, z3⟩, ν⟩ := e'
  intro h
  simp only [far, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have one : ∀ {n : ℕ} [NeZero n] (a : Fin n),
      (finSuccMod (⟨2 * a.val, by have := a.isLt; omega⟩ : Fin (2 * n))).val = 2 * a.val + 1 := by
    intro n _ a
    change (2 * a.val + 1) % (2 * n) = 2 * a.val + 1
    exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
  fin_cases μ <;> simp only [stepSite4, liftCorner4, Prod.mk.injEq] at h1
  · have := congrArg Fin.val h1.1; rw [one] at this; simp at this; omega
  · have := congrArg Fin.val h1.2.1; rw [one] at this; simp at this; omega
  · have := congrArg Fin.val h1.2.2.1; rw [one] at this; simp at this; omega
  · have := congrArg Fin.val h1.2.2.2; rw [one] at this; simp at this; omega

lemma two_le (n : ℕ) [NeZero n] : 2 ≤ 2 * n := by have := NeZero.pos n; omega

lemma pin_deriv (lam : ℝ) (V : Config4 L T) (e : Link4 L T) (a : Fin 3) (U : Fine L T) :
    HasDerivAt (fun s => pin lam coarseStraightMap4 V
      (Function.update U (far e) (U (far e) * su2ExpAxis a s)))
      (-(lam * su2Im ((V e)⁻¹ * coarseStraightMap4 U e) a)) 0 := by
  have h : ∀ e' : Link4 L T, HasDerivAt (fun s => SU2.normTrace ((V e')⁻¹ * coarseStraightMap4
      (Function.update U (far e) (U (far e) * su2ExpAxis a s)) e'))
      (if e' = e then -su2Im ((V e)⁻¹ * coarseStraightMap4 U e) a else 0) 0 := by
    intro e'
    by_cases k : e' = e
    · subst k
      rw [ite_eq_left rfl]
      have e1 : (fun s => SU2.normTrace ((V e')⁻¹ * coarseStraightMap4
          (Function.update U (far e') (U (far e') * su2ExpAxis a s)) e')) = fun s =>
          Real.cos s * SU2.normTrace ((V e')⁻¹ * coarseStraightMap4 U e') +
            Real.sin s * -su2Im ((V e')⁻¹ * coarseStraightMap4 U e') a := by
        funext s
        have e2 : coarseStraightMap4 (Function.update U (far e') (U (far e') * su2ExpAxis a s)) e' =
            coarseStraightMap4 U e' * su2ExpAxis a s := by
          have := near_ne_far e' e'
          unfold coarseStraightMap4
          rw [Function.update_of_ne this]
          change U (liftCorner4 e'.1, e'.2) * Function.update U (far e') _ (far e') = _
          rw [Function.update_self, mul_assoc]; rfl
        rw [e2, ← mul_assoc]
        set g := (V e')⁻¹ * coarseStraightMap4 U e'
        have im : su2Im g a = g.1 a.succ := by fin_cases a <;> rfl
        rw [im]
        change SU2.qmul g.1 (su2ExpAxis a s).1 0 = Real.cos s * g.1 0 + Real.sin s * -g.1 a.succ
        fin_cases a <;> simp [SU2.qmul, su2ExpAxis] <;> ring
      rw [e1]
      refine (((Real.hasDerivAt_cos 0).mul_const _).fun_add ((Real.hasDerivAt_sin 0).mul_const
        (-su2Im ((V e')⁻¹ * coarseStraightMap4 U e') a))).congr_deriv ?_
      simp
    · rw [ite_eq_right k]
      have e1 : ∀ s, coarseStraightMap4 (Function.update U (far e) (U (far e) * su2ExpAxis a s)) e' =
          coarseStraightMap4 U e' := fun s => by
        unfold coarseStraightMap4
        rw [Function.update_of_ne (near_ne_far e' e)]
        change _ * Function.update U (far e) _ (far e') = _
        rw [Function.update_of_ne fun h => k (far_injective h)]; rfl
      simp_rw [e1]; exact hasDerivAt_const _ _
  have h2 := (HasDerivAt.fun_sum fun e' (_ : e' ∈ Finset.univ) => h e').const_mul lam
  refine h2.congr_deriv ?_
  rw [Finset.sum_ite_eq' Finset.univ e]; simp

lemma tot_deriv_far {β lam : ℝ} {V : Config4 L T}
    {XS : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hS : ∀ e b, HasLinkLeftDeriv e b (tot β lam coarseStraightMap4 V) (XS e b))
    (e : Link4 L T) (a : Fin 3) (U : Fine L T) :
    XS (far e) a U = -force β (far e) a U + lam * su2Im ((V e)⁻¹ * coarseStraightMap4 U e) a := by
  have h1 := (hS (far e) a).2.2 U 0
  have h2 := (action_hasDeriv (two_le L) (two_le T) β (far e) a).2.2 U 0
  rw [su2ExpAxis_zero, mul_one, Function.update_eq_self] at h1 h2
  have h3 := h2.neg.sub (pin_deriv lam V e a U)
  have := h1.unique h3
  rw [this]; ring

def flux (ξ : Link4 L T → Fin 3 → ℝ) (e : Link4 (2 * L) (2 * T)) (b : Fin 3) (_ : Fine L T) : ℝ :=
  ∑ c : Link4 L T, if far c = e then ξ c b else 0

lemma flux_hasDeriv (ξ : Link4 L T → Fin 3 → ℝ) (e : Link4 (2 * L) (2 * T)) (b : Fin 3) :
    HasLinkLeftDeriv e b (flux ξ e b) (fun _ => 0) :=
  ⟨continuous_const, continuous_const, fun _ _ => hasDerivAt_const _ _⟩

lemma flux_far (ξ : Link4 L T → Fin 3 → ℝ) (c : Link4 L T) (b : Fin 3) (U : Fine L T) :
    flux ξ (far c) b U = ξ c b := by
  unfold flux
  simp_rw [far_injective.eq_iff]
  simp

lemma flux_energy (ξ : Link4 L T → Fin 3 → ℝ) (U : Fine L T) :
    ∑ e, ∑ b, flux ξ e b U ^ 2 = ∑ c, ∑ b, ξ c b ^ 2 := by
  classical
  have h0 : ∀ e ∉ Finset.univ.image (far (L := L) (T := T)), ∑ b, flux ξ e b U ^ 2 = 0 := by
    intro e he
    refine Finset.sum_eq_zero fun b _ => ?_
    have : flux ξ e b U = 0 := Finset.sum_eq_zero fun c _ => ite_eq_right fun h =>
      he (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, h⟩)
    rw [this]; ring
  rw [← Finset.sum_subset (Finset.subset_univ _) fun e _ he => h0 e he,
    Finset.sum_image fun _ _ _ _ h => far_injective h]
  simp_rw [flux_far]

def residual (β : ℝ) (ξ : Link4 L T → Fin 3 → ℝ) (U : Fine L T) : ℝ :=
  ∑ c, ∑ a, ξ c a * force β (far c) a U

lemma source_sub_wdiv {β lam : ℝ} {V : Config4 L T}
    {XS : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hS : ∀ e b, HasLinkLeftDeriv e b (tot β lam coarseStraightMap4 V) (XS e b))
    (ξ : Link4 L T → Fin 3 → ℝ) (U : Fine L T) :
    source lam coarseStraightMap4 V ξ U - wdiv XS (flux ξ) (fun _ _ _ => 0) U = residual β ξ U := by
  have e1 : wdiv XS (flux ξ) (fun _ _ _ => 0) U = ∑ c, ∑ a, XS (far c) a U * ξ c a := by
    unfold wdiv flux
    simp_rw [neg_zero, zero_add, Finset.mul_sum, mul_ite, mul_zero]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Link4 L T)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]; simp
  rw [e1]
  unfold source residual
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tot_deriv_far hS]; ring

def residualDeriv (β : ℝ) (ξ : Link4 L T → Fin 3 → ℝ) (e : Link4 (2 * L) (2 * T)) (b : Fin 3)
    (U : Fine L T) : ℝ :=
  ∑ c, ∑ a, ξ c a * (β * ∑ x, ∑ p ∈ plaqPairs4, second e b (far c) a x p U)

lemma residual_hasDeriv (β : ℝ) (ξ : Link4 L T → Fin 3 → ℝ) (e : Link4 (2 * L) (2 * T)) (b : Fin 3) :
    HasLinkLeftDeriv e b (residual β ξ) (residualDeriv β ξ e b) :=
  hasDeriv_sum _ fun c _ => hasDeriv_sum _ fun a _ =>
    hasDeriv_smul _ (force_hasDeriv (two_le L) (two_le T) β (far c) a e b)

lemma residual_gradient_le {β : ℝ} (hβ : 0 ≤ β) (ξ : Link4 L T → Fin 3 → ℝ) (U : Fine L T) :
    ∑ e, ∑ b, residualDeriv β ξ e b U ^ 2 ≤ (72 * β) ^ 2 * ∑ c, ∑ a, ξ c a ^ 2 := by
  have h1 : ∀ e b, |residualDeriv β ξ e b U| ≤
      ∑ j : Link4 L T × Fin 3, (β * touch e (far j.1)) * |ξ j.1 j.2| := by
    intro e b
    rw [Fintype.sum_prod_type]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, mul_comm |ξ c a|]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hβ) (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => abs_second_le ..))
  have row : ∀ i : Link4 (2 * L) (2 * T) × Fin 3,
      ∑ j : Link4 L T × Fin 3, β * touch i.1 (far j.1) ≤ 72 * β := by
    intro i
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have s : ∑ c : Link4 L T, touch i.1 (far c) ≤ 24 := by
      refine le_trans ?_ (sum_touch_le i.1)
      rw [← Finset.sum_image (f := fun e => touch i.1 e) fun _ _ _ _ h => far_injective h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => touch_nonneg _ _
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    push_cast
    nlinarith
  have col : ∀ j : Link4 L T × Fin 3,
      ∑ i : Link4 (2 * L) (2 * T) × Fin 3, β * touch i.1 (far j.1) ≤ 72 * β := by
    intro j
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have s := sum_touch_le (far j.1)
    simp_rw [touch_comm (far j.1)] at s
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    push_cast
    nlinarith
  have h2 := schur (K := fun (i : Link4 (2 * L) (2 * T) × Fin 3) (j : Link4 L T × Fin 3) =>
    β * touch i.1 (far j.1)) (fun i j => mul_nonneg hβ (touch_nonneg _ _)) row col
    (fun j => ξ j.1 j.2)
  rw [← Fintype.sum_prod_type' (f := fun e b => residualDeriv β ξ e b U ^ 2),
    ← Fintype.sum_prod_type' (f := fun c a => ξ c a ^ 2)]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h2
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h1 i.1 i.2) 2

def Pinned (g : Site4 (2 * L) (2 * T) → SU2) : Prop := ∀ y : Site4 L T, g (liftCorner4 y) = 1

def Invariant (f : Fine L T → ℝ) : Prop :=
  ∀ g : Site4 (2 * L) (2 * T) → SU2, Pinned g → ∀ U, f (gaugeTransform4 g U) = f U

lemma residual_invariant (β : ℝ) (ξ : Link4 L T → Fin 3 → ℝ) : Invariant (residual β ξ) := by
  intro g hg U
  have h : ∀ (c : Link4 L T) (a : Fin 3) (x : Site4 (2 * L) (2 * T)) (p : Fin 4 × Fin 4),
      first (far c) a x p (gaugeTransform4 g U) = first (far c) a x p U := by
    intro c a x p
    unfold first
    split_ifs with k
    · unfold shift
      have e1 : Function.update (gaugeTransform4 g U) (far c)
          (gaugeTransform4 g U (far c) * unit a) =
          gaugeTransform4 g (Function.update U (far c) (U (far c) * unit a)) := by
        funext e
        by_cases h : e = far c
        · subst h
          have e2 : g (stepSite4 (far c).1 (far c).2) = 1 := by rw [far_end]; exact hg _
          simp only [Function.update_self, gaugeTransform4, e2, inv_one, mul_one, mul_assoc]
        · simp only [Function.update_of_ne h, gaugeTransform4]
      rw [e1]
      unfold trace
      rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
    · rfl
  unfold residual force
  simp_rw [h]

end Flux

end YMMassGap.WeakCoupling
