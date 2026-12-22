module

public import MassGap.Turning.Rotor
public import MassGap.Bending.GaussCost.MatrixValley
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology Set Real MeasureTheory ProbabilityTheory
open YMMassGap.Bending.GaussCost.MatrixValley
open YMMassGap.Turning

namespace YMMassGap.Turning.SphereTensor

private lemma polyGrowth_dot3' (a : Fin 3 → ℝ) : PolyGrowth (fun v : Fin 3 → ℝ => dot3 a v) := by
  unfold dot3
  exact polyGrowth_add (polyGrowth_add (polyGrowth_const_mul _ (polyGrowth_coord 0))
    (polyGrowth_const_mul _ (polyGrowth_coord 1))) (polyGrowth_const_mul _ (polyGrowth_coord 2))

private lemma polyGrowth_normSq3' : PolyGrowth (fun v : Fin 3 → ℝ => normSq3 v) := by
  unfold normSq3 dot3
  exact polyGrowth_add (polyGrowth_add (polyGrowth_mul (polyGrowth_coord 0) (polyGrowth_coord 0))
    (polyGrowth_mul (polyGrowth_coord 1) (polyGrowth_coord 1)))
    (polyGrowth_mul (polyGrowth_coord 2) (polyGrowth_coord 2))

private lemma dot3_hasDerivAt' (a v : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => dot3 a (Function.update v k t)) (a k) (v k) := by
  fin_cases k
  · have hfun : (fun t : ℝ => dot3 a (Function.update v 0 t)) = fun t => a 0 * t + a 1 * v 1 + a 2 * v 2 := by
      funext t; simp [dot3]
    change HasDerivAt (fun t : ℝ => dot3 a (Function.update v 0 t)) (a 0) (v 0)
    rw [hfun]
    convert (((hasDerivAt_id' (v 0)).const_mul (a 0)).add_const (a 1 * v 1)).add_const (a 2 * v 2) using 1
    ring
  · have hfun : (fun t : ℝ => dot3 a (Function.update v 1 t)) = fun t => a 0 * v 0 + a 1 * t + a 2 * v 2 := by
      funext t; simp [dot3]
    change HasDerivAt (fun t : ℝ => dot3 a (Function.update v 1 t)) (a 1) (v 1)
    rw [hfun]
    convert ((hasDerivAt_const (v 1) (a 0 * v 0)).fun_add ((hasDerivAt_id' (v 1)).const_mul (a 1))).add_const (a 2 * v 2) using 1
    ring
  · have hfun : (fun t : ℝ => dot3 a (Function.update v 2 t)) = fun t => a 0 * v 0 + a 1 * v 1 + a 2 * t := by
      funext t; simp [dot3]
    change HasDerivAt (fun t : ℝ => dot3 a (Function.update v 2 t)) (a 2) (v 2)
    rw [hfun]
    convert (hasDerivAt_const (v 2) (a 0 * v 0 + a 1 * v 1)).fun_add ((hasDerivAt_id' (v 2)).const_mul (a 2)) using 1
    ring

private lemma normSq3_hasDerivAt' (v : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => normSq3 (Function.update v k t)) (2 * v k) (v k) := by
  fin_cases k
  · have hfun : (fun t : ℝ => normSq3 (Function.update v 0 t)) = fun t => t * t + v 1 * v 1 + v 2 * v 2 := by
      funext t; simp [normSq3, dot3]
    change HasDerivAt (fun t : ℝ => normSq3 (Function.update v 0 t)) (2 * v 0) (v 0)
    rw [hfun]
    convert (((hasDerivAt_id' (v 0)).fun_mul (hasDerivAt_id' (v 0))).add_const (v 1 * v 1)).add_const (v 2 * v 2) using 1
    ring
  · have hfun : (fun t : ℝ => normSq3 (Function.update v 1 t)) = fun t => v 0 * v 0 + t * t + v 2 * v 2 := by
      funext t; simp [normSq3, dot3]
    change HasDerivAt (fun t : ℝ => normSq3 (Function.update v 1 t)) (2 * v 1) (v 1)
    rw [hfun]
    convert ((hasDerivAt_const (v 1) (v 0 * v 0)).fun_add
      ((hasDerivAt_id' (v 1)).fun_mul (hasDerivAt_id' (v 1)))).add_const (v 2 * v 2) using 1
    ring
  · have hfun : (fun t : ℝ => normSq3 (Function.update v 2 t)) = fun t => v 0 * v 0 + v 1 * v 1 + t * t := by
      funext t; simp [normSq3, dot3]
    change HasDerivAt (fun t : ℝ => normSq3 (Function.update v 2 t)) (2 * v 2) (v 2)
    rw [hfun]
    convert (hasDerivAt_const (v 2) (v 0 * v 0 + v 1 * v 1)).fun_add
      ((hasDerivAt_id' (v 2)).fun_mul (hasDerivAt_id' (v 2))) using 1
    ring

private lemma gauss3_dot_ibp' (a : Fin 3 → ℝ) {F : (Fin 3 → ℝ) → ℝ} {F' : Fin 3 → (Fin 3 → ℝ) → ℝ}
    (hd : ∀ k v, HasDerivAt (fun t : ℝ => F (Function.update v k t)) (F' k v) (v k))
    (hF : PolyGrowth F) (hF' : ∀ k, PolyGrowth (F' k)) :
    ∫ v, dot3 a v * F v ∂gauss3 = ∑ k : Fin 3, a k * ∫ v, F' k v ∂gauss3 := by
  have hsplit : (fun v : Fin 3 → ℝ => dot3 a v * F v) =
      fun v => ∑ k : Fin 3, a k * (v k * F v) := by
    funext v; rw [Fin.sum_univ_three]; unfold dot3; ring
  rw [hsplit, integral_finsetSum _ fun k _ =>
    (polyGrowth_const_mul _ (polyGrowth_mul (polyGrowth_coord k) hF)).integrable]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, gaussPi_ibp k (hd k) hF.integrable
    (polyGrowth_mul (polyGrowth_coord k) hF).integrable (hF' k).integrable]

private lemma oddDoubleFact_succ (m : ℕ) :
    ((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ) =
      (2 * (m : ℝ) + 1) * ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) := by
  cases m with
  | zero => simp
  | succ k =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]
    push_cast; ring

theorem gauss3_dot_pow_even (v : Fin 3 → ℝ) : ∀ m : ℕ,
    ∫ x, (dot3 v x) ^ (2 * m) ∂gauss3 =
      ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) * (normSq3 v) ^ m
  | 0 => by simp [probReal_univ]
  | m + 1 => by
    have heq : (fun x : Fin 3 → ℝ => (dot3 v x) ^ (2 * (m + 1))) =
        fun x => dot3 v x * (dot3 v x) ^ (2 * m + 1) := by
      funext x; rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
    rw [heq, gauss3_dot_ibp' v
      (F' := fun k x => (((2 * m + 1 : ℕ) : ℝ) * v k) * (dot3 v x) ^ (2 * m))
      (fun k x => by
        convert (dot3_hasDerivAt' v x k).pow (2 * m + 1) using 1
        simp only [Function.update_eq_self, Nat.add_sub_cancel]; ring)
      (polyGrowth_pow (polyGrowth_dot3' v) (2 * m + 1))
      (fun k => polyGrowth_const_mul _ (polyGrowth_pow (polyGrowth_dot3' v) (2 * m)))]
    simp_rw [integral_const_mul, gauss3_dot_pow_even v m]
    have hsum : ∑ k : Fin 3, v k * ((((2 * m + 1 : ℕ) : ℝ) * v k) *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) * (normSq3 v) ^ m)) =
        ((2 * m + 1 : ℕ) : ℝ) * ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) *
          (normSq3 v) ^ (m + 1) := by
      rw [Fin.sum_univ_three, pow_succ]; unfold normSq3 dot3; ring
    rw [hsum]
    have hdf : ((Nat.doubleFactorial (2 * (m + 1) - 1) : ℕ) : ℝ) =
        ((2 * m + 1 : ℕ) : ℝ) * ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, oddDoubleFact_succ m]
      push_cast; ring
    rw [hdf]

theorem gauss3_normSq_pow : ∀ m : ℕ,
    ∫ x, (normSq3 x) ^ m ∂gauss3 = ((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ)
  | 0 => by simp [probReal_univ]
  | m + 1 => by
    have h := gauss3_normSq_mul_radial (G := fun x => (normSq3 x) ^ m)
      (G' := fun k x => (2 * (m : ℝ)) * x k * (normSq3 x) ^ (m - 1))
      (2 * (m : ℝ))
      (fun k x => by
        convert (normSq3_hasDerivAt' x k).pow m using 1
        simp only [Function.update_eq_self]; ring)
      (fun x => by
        have hsum : ∑ k : Fin 3, x k * (2 * (m : ℝ) * x k * (normSq3 x) ^ (m - 1)) =
            2 * (m : ℝ) * (normSq3 x) ^ (m - 1) * normSq3 x := by
          rw [Fin.sum_univ_three]; unfold normSq3 dot3; ring
        rw [hsum]
        cases m with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring)
      (polyGrowth_pow polyGrowth_normSq3' m)
      (fun k => polyGrowth_mul (polyGrowth_const_mul _ (polyGrowth_coord k))
        (polyGrowth_pow polyGrowth_normSq3' (m - 1)))
    have hlhs : (fun x : Fin 3 → ℝ => normSq3 x * (normSq3 x) ^ m) = fun x => (normSq3 x) ^ (m + 1) := by
      funext x; rw [pow_succ']
    rw [hlhs, gauss3_normSq_pow m] at h
    rw [h]
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, Nat.doubleFactorial_add_two]
    push_cast; ring

def unitDir (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun a => x a / norm3 x

lemma normSq3_unitDir {x : Fin 3 → ℝ} (hx : 0 < normSq3 x) :
    normSq3 (unitDir x) = 1 := by
  have hr : 0 < norm3 x := Real.sqrt_pos.mpr hx
  have hr2 : norm3 x ^ 2 = normSq3 x := Real.sq_sqrt hx.le
  unfold unitDir normSq3 dot3
  have h1 : (x 0 / norm3 x) * (x 0 / norm3 x) + (x 1 / norm3 x) * (x 1 / norm3 x) +
      (x 2 / norm3 x) * (x 2 / norm3 x) =
      (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) / (norm3 x ^ 2) := by field_simp [hr.ne']
  rw [h1, hr2]; unfold normSq3 dot3 at hx ⊢; exact div_self hx.ne'

lemma abs_dot3_le_norm3 (v x : Fin 3 → ℝ) :
    |dot3 v x| ≤ norm3 v * norm3 x := by
  have hcs : (dot3 v x) ^ 2 ≤ normSq3 v * normSq3 x := by
    unfold normSq3 dot3
    nlinarith [sq_nonneg (v 0 * x 1 - v 1 * x 0), sq_nonneg (v 0 * x 2 - v 2 * x 0),
      sq_nonneg (v 1 * x 2 - v 2 * x 1)]
  have hsq : (norm3 v * norm3 x) ^ 2 = normSq3 v * normSq3 x := by
    rw [mul_pow, norm3_sq, norm3_sq]
  have hnn : 0 ≤ norm3 v * norm3 x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← sq_abs] at hcs
  nlinarith [abs_nonneg (dot3 v x)]

lemma abs_dot3_unitDir_le_one {v : Fin 3 → ℝ} (hv : normSq3 v = 1) (x : Fin 3 → ℝ) :
    |dot3 v (unitDir x)| ≤ 1 := by
  by_cases h0 : norm3 x = 0
  · simp [unitDir, h0, dot3]
  · have hpos : 0 < norm3 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have hdot : dot3 v (unitDir x) = dot3 v x / norm3 x := by unfold dot3 unitDir; ring
    have hv1 : norm3 v = 1 := by unfold norm3; rw [hv, Real.sqrt_one]
    rw [hdot, abs_div, abs_of_pos hpos, div_le_one hpos]
    have := abs_dot3_le_norm3 v x
    rwa [hv1, one_mul] at this

private lemma gauss3_ae_normSq3_pos : ∀ᵐ x : Fin 3 → ℝ ∂gauss3, 0 < normSq3 x := by
  have h0 : gauss3 {x : Fin 3 → ℝ | x 0 = 0} = 0 := by
    have hset : {x : Fin 3 → ℝ | x 0 = 0} = Set.univ.pi (fun k : Fin 3 => if k = 0 then ({0} : Set ℝ) else Set.univ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro hx k; fin_cases k <;> simp [hx]
      · intro h; simpa using h 0
    rw [hset, gauss3, gaussPi, Measure.pi_pi, Fin.prod_univ_three]
    have hg0 : gauss1 {0} = 0 := by
      unfold gauss1
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0),
        Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
    simp [hg0]
  rw [ae_iff]
  have hsub : {x : Fin 3 → ℝ | ¬ 0 < normSq3 x} ⊆ {x : Fin 3 → ℝ | x 0 = 0} := fun x hx => by
    simp only [Set.mem_ofPred_eq, not_lt] at hx ⊢
    unfold normSq3 dot3 at hx
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact measure_mono_null hsub h0

private lemma gauss3_neg_measurePreserving :
    MeasurePreserving (fun x : Fin 3 → ℝ => fun a => -x a) gauss3 gauss3 := by
  have hmeas : Measurable (fun x : Fin 3 → ℝ => fun a => -x a) :=
    Measurable.of_eval fun a => (measurable_pi_apply a).neg
  refine ⟨hmeas, ?_⟩
  unfold gauss3 gaussPi
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin 3 → ℝ => fun a => -x a) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k => Neg.neg ⁻¹' s k) := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold gauss1
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs k),
    withDensity_apply _ ((hs k).preimage measurable_neg)]
  have hmp1 : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg volume
  rw [← hmp1.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
  have hneg : Neg.neg ⁻¹' (Neg.neg ⁻¹' s k) = s k := by ext t; simp
  rw [hneg]
  refine setLIntegral_congr_fun (hs k) fun t _ => ?_
  simp [gaussianPDF_def, gaussianPDFReal_def]

theorem sphere_dot_pow_odd (v : Fin 3 → ℝ) (m : ℕ) :
    ∫ x, (dot3 v (unitDir x)) ^ (2 * m + 1) ∂gauss3 = 0 := by
  let neg3 : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := fun x a => -x a
      invFun := fun x a => -x a
      left_inv := fun x => funext fun a => neg_neg _
      right_inv := fun x => funext fun a => neg_neg _
      measurable_toFun := Measurable.of_eval fun a => (measurable_pi_apply a).neg
      measurable_invFun := Measurable.of_eval fun a => (measurable_pi_apply a).neg }
  have hcomp := gauss3_neg_measurePreserving.integral_comp neg3.measurableEmbedding
    (fun x : Fin 3 → ℝ => (dot3 v (unitDir x)) ^ (2 * m + 1))
  have hodd : ∀ x : Fin 3 → ℝ,
      (dot3 v (unitDir (fun a => -x a))) ^ (2 * m + 1) = -((dot3 v (unitDir x)) ^ (2 * m + 1)) := fun x => by
    have hnorm : norm3 (fun a => -x a) = norm3 x := by
      unfold norm3 normSq3 dot3; congr 1; ring
    have hdot : dot3 v (unitDir (fun a => -x a)) = -dot3 v (unitDir x) := by
      unfold dot3 unitDir; rw [hnorm]; ring
    rw [hdot, Odd.neg_pow ⟨m, rfl⟩]
  simp_rw [hodd, integral_neg] at hcomp
  linarith

private lemma sphere_radial_step {v : Fin 3 → ℝ} (hv : normSq3 v = 1) (m j : ℕ) (hjm : j < m) :
    ∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x) ^ (m - (j + 1)) ∂gauss3 =
      (3 + 2 * (j : ℝ)) * ∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x) ^ (m - j) ∂gauss3 := by
  let d : ℕ := m - j
  have hd_pos : 1 ≤ d := by omega
  have hdm1 : m - (j + 1) = d - 1 := by omega
  rw [hdm1]

  have hreg : ∀ n : ℕ,
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      ∫ x, normSq3 x * ((dot3 v x) ^ (2 * m) / (normSq3 x + ε) ^ d) ∂gauss3 =
        (3 + 2 * (j : ℝ)) * (∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x + ε) ^ d ∂gauss3) +
        (2 * (d : ℝ)) * (∫ x, ε * (dot3 v x) ^ (2 * m) / (normSq3 x + ε) ^ (d + 1) ∂gauss3) := fun n => by
    dsimp only
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let R : (Fin 3 → ℝ) → ℝ := fun x => normSq3 x + ε
    have hR_ge : ∀ x, ε ≤ R x := fun x => by dsimp only [R]; linarith [normSq3_nonneg x]
    have hR_pos : ∀ x, 0 < R x := fun x => lt_of_lt_of_le hε (hR_ge x)
    have hpg_invR : ∀ p : ℕ, PolyGrowth (fun x : Fin 3 → ℝ => ((R x) ^ p)⁻¹) := fun p => by
      refine ⟨?_, (ε ^ p)⁻¹, by positivity, 0, fun x => ?_⟩
      · have hRc : Continuous R := by unfold R normSq3 dot3; fun_prop
        exact (hRc.pow p).inv₀ fun x => (pow_pos (hR_pos x) p).ne'
      · rw [abs_of_pos (inv_pos.mpr (pow_pos (hR_pos x) p))]
        have hle : ((R x) ^ p)⁻¹ ≤ (ε ^ p)⁻¹ :=
          inv_anti₀ (pow_pos hε p) (pow_le_pow_left₀ hε.le (hR_ge x) p)
        simp only [pow_zero]; linarith [inv_nonneg.mpr (pow_nonneg hε.le p)]
    let G : (Fin 3 → ℝ) → ℝ := fun x => (dot3 v x) ^ (2 * m) * ((R x) ^ d)⁻¹
    let G' : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k x =>
      ((2 * m : ℕ) : ℝ) * v k * (dot3 v x) ^ (2 * m - 1) * ((R x) ^ d)⁻¹ -
      (2 * (d : ℝ)) * x k * (dot3 v x) ^ (2 * m) * ((R x) ^ (d + 1))⁻¹
    have hG_pg : PolyGrowth G := polyGrowth_mul (polyGrowth_pow (polyGrowth_dot3' v) (2 * m)) (hpg_invR d)
    have hG'_pg : ∀ k : Fin 3, PolyGrowth (G' k) := fun k =>
      polyGrowth_sub
        (polyGrowth_mul (polyGrowth_const_mul _ (polyGrowth_pow (polyGrowth_dot3' v) (2 * m - 1))) (hpg_invR d))
        (polyGrowth_mul (polyGrowth_mul (polyGrowth_const_mul _ (polyGrowth_coord k))
          (polyGrowth_pow (polyGrowth_dot3' v) (2 * m))) (hpg_invR (d + 1)))
    have hterm : ∀ k : Fin 3,
        ∫ x, (x k) ^ 2 * G x ∂gauss3 = (∫ x, G x ∂gauss3) + (∫ x, x k * G' k x ∂gauss3) := fun k => by
      have hd_G : ∀ x : Fin 3 → ℝ, HasDerivAt (fun t : ℝ => G (Function.update x k t)) (G' k x) (x k) := fun x => by
        have h1 : HasDerivAt (fun t : ℝ => (dot3 v (Function.update x k t)) ^ (2 * m))
            (((2 * m : ℕ) : ℝ) * v k * (dot3 v x) ^ (2 * m - 1)) (x k) := by
          convert (dot3_hasDerivAt' v x k).pow (2 * m) using 1
          simp only [Function.update_eq_self]; ring
        have h2 : HasDerivAt (fun t : ℝ => ((R (Function.update x k t)) ^ d)⁻¹)
            (-((2 * (d : ℝ)) * x k * ((R x) ^ (d + 1))⁻¹)) (x k) := by
          have hRd : HasDerivAt (fun t : ℝ => (R (Function.update x k t)) ^ d)
              ((d : ℝ) * (R x) ^ (d - 1) * (2 * x k)) (x k) := by
            convert ((normSq3_hasDerivAt' x k).add_const ε).pow d using 1
            simp only [Function.update_eq_self]; rfl
          have hinv := hRd.inv (by rw [Function.update_eq_self]; exact (pow_pos (hR_pos x) d).ne')
          convert hinv using 1
          rw [Function.update_eq_self]
          have hp1 : (R x) ^ (d + 1) = (R x) ^ d * R x := pow_succ _ _
          have hp2 : (R x) ^ d = (R x) ^ (d - 1) * R x := by
            have : d = (d - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
          have hne : R x ≠ 0 := (hR_pos x).ne'
          rw [hp1, hp2]; field_simp [hne]
        convert h1.fun_mul h2 using 1
        simp only [Function.update_eq_self]; dsimp only [G']; ring
      have hibp := gaussPi_ibp k (F := fun x => x k * G x) (F' := fun x => G x + x k * G' k x)
        (fun x => by
          have h1 : HasDerivAt (fun t : ℝ => Function.update x k t k) 1 (x k) := by
            simpa [Function.update_self] using hasDerivAt_id' (x k)
          convert h1.fun_mul (hd_G x) using 1
          simp only [Function.update_eq_self, one_mul])
        (polyGrowth_mul (polyGrowth_coord k) hG_pg).integrable
        (polyGrowth_mul (polyGrowth_coord k) (polyGrowth_mul (polyGrowth_coord k) hG_pg)).integrable
        (polyGrowth_add hG_pg (polyGrowth_mul (polyGrowth_coord k) (hG'_pg k))).integrable
      have hl : (fun x : Fin 3 → ℝ => x k * (x k * G x)) = fun x => (x k) ^ 2 * G x := by funext x; ring
      rw [hl] at hibp
      rw [hibp, integral_add hG_pg.integrable (polyGrowth_mul (polyGrowth_coord k) (hG'_pg k)).integrable]
    have heuler : ∀ x : Fin 3 → ℝ,
        ∑ k : Fin 3, x k * G' k x =
          (2 * (j : ℝ)) * G x + (2 * (d : ℝ)) * (ε * (dot3 v x) ^ (2 * m) / (R x) ^ (d + 1)) := fun x => by
      rw [Fin.sum_univ_three]
      dsimp only [G', G]
      have hRx : (R x) ^ (d + 1) = (R x) ^ d * R x := pow_succ _ _
      have hRd_ne : (R x) ^ d ≠ 0 := (pow_pos (hR_pos x) d).ne'
      have hR_ne : R x ≠ 0 := (hR_pos x).ne'
      have hsum_v : x 0 * (((2 * m : ℕ) : ℝ) * v 0 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹) +
          x 1 * (((2 * m : ℕ) : ℝ) * v 1 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹) +
          x 2 * (((2 * m : ℕ) : ℝ) * v 2 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹) =
          (2 * (m : ℝ)) * (dot3 v x) ^ (2 * m) * ((R x) ^ d)⁻¹ := by
        have hpow : dot3 v x * (dot3 v x) ^ (2 * m - 1) = (dot3 v x) ^ (2 * m) := by
          have : 2 * m = (2 * m - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        rw [hcast]
        calc x 0 * (2 * (m : ℝ) * v 0 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹) +
              x 1 * (2 * (m : ℝ) * v 1 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹) +
              x 2 * (2 * (m : ℝ) * v 2 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹)
            = 2 * (m : ℝ) * (dot3 v x * dot3 v x ^ (2 * m - 1)) * (R x ^ d)⁻¹ := by unfold dot3; ring
          _ = 2 * (m : ℝ) * dot3 v x ^ (2 * m) * (R x ^ d)⁻¹ := by rw [hpow]
      have hsum_x : x 0 * (2 * (d : ℝ) * x 0 * dot3 v x ^ (2 * m) * (R x ^ (d + 1))⁻¹) +
          x 1 * (2 * (d : ℝ) * x 1 * dot3 v x ^ (2 * m) * (R x ^ (d + 1))⁻¹) +
          x 2 * (2 * (d : ℝ) * x 2 * dot3 v x ^ (2 * m) * (R x ^ (d + 1))⁻¹) =
          2 * (d : ℝ) * normSq3 x * dot3 v x ^ (2 * m) * (R x ^ (d + 1))⁻¹ := by
        unfold normSq3 dot3; ring
      have hsplit : (x 0 * (((2 * m : ℕ) : ℝ) * v 0 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹ -
            2 * (d : ℝ) * x 0 * dot3 v x ^ (2 * m) * (R x ^ (d + 1))⁻¹) +
          x 1 * (((2 * m : ℕ) : ℝ) * v 1 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹ -
            2 * (d : ℝ) * x 1 * dot3 v x ^ (2 * m) * (R x ^ (d + 1))⁻¹) +
          x 2 * (((2 * m : ℕ) : ℝ) * v 2 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹ -
            2 * (d : ℝ) * x 2 * dot3 v x ^ (2 * m) * (R x ^ (d + 1))⁻¹)) =
          (x 0 * (((2 * m : ℕ) : ℝ) * v 0 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹) +
            x 1 * (((2 * m : ℕ) : ℝ) * v 1 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹) +
            x 2 * (((2 * m : ℕ) : ℝ) * v 2 * dot3 v x ^ (2 * m - 1) * (R x ^ d)⁻¹)) -
          (x 0 * (2 * (d : ℝ) * x 0 * dot3 v x ^ (2 * m) * (R x ^ (d + 1))⁻¹) +
            x 1 * (2 * (d : ℝ) * x 1 * dot3 v x ^ (2 * m) * (R x ^ (d + 1))⁻¹) +
            x 2 * (2 * (d : ℝ) * x 2 * dot3 v x ^ (2 * m) * (R x ^ (d + 1))⁻¹)) := by ring
      rw [hsplit, hsum_v, hsum_x]
      have hm : (m : ℝ) = (j : ℝ) + (d : ℝ) := by
        dsimp only [d]; rw [Nat.cast_sub hjm.le]; ring
      have hnx : normSq3 x = R x - ε := by dsimp only [R]; ring
      rw [hnx, hRx, hm]
      field_simp [hRd_ne, hR_ne]
      ring
    have hsumL : ∫ x, normSq3 x * G x ∂gauss3 = ∑ k : Fin 3, ∫ x, (x k) ^ 2 * G x ∂gauss3 := by
      have heq : (fun x : Fin 3 → ℝ => normSq3 x * G x) = fun x => ∑ k : Fin 3, (x k) ^ 2 * G x := by
        funext x; rw [Fin.sum_univ_three]; unfold normSq3 dot3; ring
      rw [heq, integral_finsetSum _ fun k _ => (polyGrowth_mul (polyGrowth_pow (polyGrowth_coord k) 2) hG_pg).integrable]
    have hG_div : ∀ x : Fin 3 → ℝ, (dot3 v x) ^ (2 * m) / (normSq3 x + ε) ^ d = G x := fun x => by
      dsimp only [G, R]; rw [div_eq_mul_inv]
    simp_rw [hG_div]
    rw [hsumL]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← integral_finsetSum _ fun k _ => (polyGrowth_mul (polyGrowth_coord k) (hG'_pg k)).integrable]
    simp_rw [heuler]
    have hpg_err : PolyGrowth (fun x : Fin 3 → ℝ => ε * (dot3 v x) ^ (2 * m) / (R x) ^ (d + 1)) := by
      have : (fun x : Fin 3 → ℝ => ε * (dot3 v x) ^ (2 * m) / (R x) ^ (d + 1)) =
          fun x => ε * ((dot3 v x) ^ (2 * m) * ((R x) ^ (d + 1))⁻¹) := by funext x; ring
      rw [this]; exact polyGrowth_const_mul ε (polyGrowth_mul (polyGrowth_pow (polyGrowth_dot3' v) (2 * m)) (hpg_invR (d + 1)))
    rw [integral_add (polyGrowth_const_mul _ hG_pg).integrable (polyGrowth_const_mul _ hpg_err).integrable,
      integral_const_mul, integral_const_mul]
    simp only [Nat.cast_ofNat]
    ring

  have hbound_pow : ∀ (x : Fin 3 → ℝ), (dot3 v x) ^ (2 * m) ≤ (normSq3 x) ^ m := fun x => by
    have hv1 : norm3 v = 1 := by unfold norm3; rw [hv, Real.sqrt_one]
    have habs : |dot3 v x| ≤ norm3 x := by simpa [hv1] using abs_dot3_le_norm3 v x
    have h1 := pow_le_pow_left₀ (abs_nonneg _) habs (2 * m)
    rw [pow_mul, sq_abs, pow_mul, norm3_sq] at h1
    rwa [pow_mul]
  have hε_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

  have hlim1 : Tendsto (fun n : ℕ => ∫ x, normSq3 x * ((dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d) ∂gauss3)
      atTop (𝓝 (∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x) ^ (d - 1) ∂gauss3)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (normSq3 x) ^ (j + 1))
      (fun n => by
        have hc : Continuous (fun x : Fin 3 → ℝ => normSq3 x * ((dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d)) := by
          unfold normSq3 dot3
          refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
          have h1 : 0 < x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + 1 / ((n : ℝ) + 1) := by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          exact (pow_pos h1 d).ne'
        exact hc.aestronglyMeasurable)
      (polyGrowth_pow polyGrowth_normSq3' (j + 1)).integrable
      (fun n => ae_of_all _ fun x => by
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hnn : 0 ≤ normSq3 x * ((dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d) :=
          mul_nonneg (normSq3_nonneg x) (div_nonneg (by rw [pow_mul]; positivity) (pow_nonneg (by linarith [normSq3_nonneg x]) d))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hR : normSq3 x ≤ normSq3 x + 1 / ((n : ℝ) + 1) := by linarith
        have hratio : (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d ≤ (normSq3 x) ^ j := by
          rw [div_le_iff₀ (pow_pos (by linarith [normSq3_nonneg x]) d)]
          calc (dot3 v x) ^ (2 * m)
              ≤ (normSq3 x) ^ m := hbound_pow x
            _ = (normSq3 x) ^ j * (normSq3 x) ^ d := by rw [← pow_add]; congr 1; omega
            _ ≤ (normSq3 x) ^ j * (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normSq3_nonneg x) hR d) (pow_nonneg (normSq3_nonneg x) j)
        calc normSq3 x * ((dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d)
            ≤ normSq3 x * (normSq3 x) ^ j := mul_le_mul_of_nonneg_left hratio (normSq3_nonneg x)
          _ = (normSq3 x) ^ (j + 1) := by rw [pow_succ'])
      (by
        filter_upwards [gauss3_ae_normSq3_pos] with x hx
        have hden : Tendsto (fun n : ℕ => (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d) atTop (𝓝 ((normSq3 x) ^ d)) := by
          simpa using (tendsto_const_nhds.add hε_lim).pow d
        have hlim : Tendsto (fun n : ℕ => normSq3 x * ((dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d))
            atTop (𝓝 (normSq3 x * ((dot3 v x) ^ (2 * m) / (normSq3 x) ^ d))) := by
          simpa only [div_eq_mul_inv] using
            ((hden.inv₀ (pow_pos hx d).ne').const_mul ((dot3 v x) ^ (2 * m))).const_mul (normSq3 x)
        have heq : normSq3 x * ((dot3 v x) ^ (2 * m) / (normSq3 x) ^ d) =
            (dot3 v x) ^ (2 * m) / (normSq3 x) ^ (d - 1) := by
          have hd_eq : (normSq3 x) ^ d = (normSq3 x) ^ (d - 1) * normSq3 x := by
            have : d = (d - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
          rw [hd_eq]; field_simp [hx.ne', (pow_pos hx (d - 1)).ne']
        rwa [heq] at hlim)

  have hlim2 : Tendsto (fun n : ℕ => ∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d ∂gauss3)
      atTop (𝓝 (∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x) ^ d ∂gauss3)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (normSq3 x) ^ j)
      (fun n => by
        have hc : Continuous (fun x : Fin 3 → ℝ => (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d) := by
          unfold normSq3 dot3
          refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
          have h1 : 0 < x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + 1 / ((n : ℝ) + 1) := by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          exact (pow_pos h1 d).ne'
        exact hc.aestronglyMeasurable)
      (polyGrowth_pow polyGrowth_normSq3' j).integrable
      (fun n => ae_of_all _ fun x => by
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hnn : 0 ≤ (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d :=
          div_nonneg (by rw [pow_mul]; positivity) (pow_nonneg (by linarith [normSq3_nonneg x]) d)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, div_le_iff₀ (pow_pos (by linarith [normSq3_nonneg x]) d)]
        calc (dot3 v x) ^ (2 * m)
            ≤ (normSq3 x) ^ m := hbound_pow x
          _ = (normSq3 x) ^ j * (normSq3 x) ^ d := by rw [← pow_add]; congr 1; omega
          _ ≤ (normSq3 x) ^ j * (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normSq3_nonneg x) (by linarith) d) (pow_nonneg (normSq3_nonneg x) j))
      (by
        filter_upwards [gauss3_ae_normSq3_pos] with x hx
        have hden : Tendsto (fun n : ℕ => (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d) atTop (𝓝 ((normSq3 x) ^ d)) := by
          simpa using (tendsto_const_nhds.add hε_lim).pow d
        exact tendsto_const_nhds.div hden (pow_pos hx d).ne')

  have hlim3 : Tendsto (fun n : ℕ => ∫ x, (1 / ((n : ℝ) + 1)) * (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ (d + 1) ∂gauss3)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : Fin 3 → ℝ, (0 : ℝ) ∂gauss3 := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => (normSq3 x) ^ j)
      (fun n => by
        have hc : Continuous (fun x : Fin 3 → ℝ => (1 / ((n : ℝ) + 1)) * (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ (d + 1)) := by
          unfold normSq3 dot3
          refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
          have h1 : 0 < x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + 1 / ((n : ℝ) + 1) := by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          exact (pow_pos h1 (d + 1)).ne'
        exact hc.aestronglyMeasurable)
      (polyGrowth_pow polyGrowth_normSq3' j).integrable
      (fun n => ae_of_all _ fun x => by
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hR_pos : 0 < normSq3 x + 1 / ((n : ℝ) + 1) := by linarith [normSq3_nonneg x]
        have hnn : 0 ≤ (1 / ((n : ℝ) + 1)) * (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ (d + 1) :=
          div_nonneg (mul_nonneg hε.le (by rw [pow_mul]; positivity)) (pow_nonneg hR_pos.le _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, div_le_iff₀ (pow_pos hR_pos (d + 1)), pow_succ]
        have h1 : (dot3 v x) ^ (2 * m) ≤ (normSq3 x) ^ j * (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d := by
          calc (dot3 v x) ^ (2 * m)
              ≤ (normSq3 x) ^ m := hbound_pow x
            _ = (normSq3 x) ^ j * (normSq3 x) ^ d := by rw [← pow_add]; congr 1; omega
            _ ≤ (normSq3 x) ^ j * (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normSq3_nonneg x) (by linarith) d) (pow_nonneg (normSq3_nonneg x) j)
        have h2 : 1 / ((n : ℝ) + 1) ≤ normSq3 x + 1 / ((n : ℝ) + 1) := by linarith [normSq3_nonneg x]
        calc (1 / ((n : ℝ) + 1)) * (dot3 v x) ^ (2 * m)
            ≤ (normSq3 x + 1 / ((n : ℝ) + 1)) * ((normSq3 x) ^ j * (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d) :=
              mul_le_mul h2 h1 (by rw [pow_mul]; positivity) hR_pos.le
          _ = (normSq3 x) ^ j * ((normSq3 x + 1 / ((n : ℝ) + 1)) ^ d * (normSq3 x + 1 / ((n : ℝ) + 1))) := by ring)
      (by
        filter_upwards [gauss3_ae_normSq3_pos] with x hx
        have hnum : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * (dot3 v x) ^ (2 * m)) atTop (𝓝 0) := by
          simpa using hε_lim.mul_const ((dot3 v x) ^ (2 * m))
        have hden : Tendsto (fun n : ℕ => (normSq3 x + 1 / ((n : ℝ) + 1)) ^ (d + 1)) atTop (𝓝 ((normSq3 x) ^ (d + 1))) := by
          simpa using (tendsto_const_nhds.add hε_lim).pow (d + 1)
        simpa only [div_eq_mul_inv, zero_mul] using hnum.mul (hden.inv₀ (pow_pos hx (d + 1)).ne'))
  have hlimR : Tendsto (fun n : ℕ =>
        (3 + 2 * (j : ℝ)) * (∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d ∂gauss3) +
        (2 * (d : ℝ)) * (∫ x, (1 / ((n : ℝ) + 1)) * (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ (d + 1) ∂gauss3))
      atTop (𝓝 ((3 + 2 * (j : ℝ)) * ∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x) ^ d ∂gauss3)) := by
    simpa using (hlim2.const_mul (3 + 2 * (j : ℝ))).add (hlim3.const_mul (2 * (d : ℝ)))
  have hlim1' : Tendsto (fun n : ℕ =>
        (3 + 2 * (j : ℝ)) * (∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ d ∂gauss3) +
        (2 * (d : ℝ)) * (∫ x, (1 / ((n : ℝ) + 1)) * (dot3 v x) ^ (2 * m) / (normSq3 x + 1 / ((n : ℝ) + 1)) ^ (d + 1) ∂gauss3))
      atTop (𝓝 (∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x) ^ (d - 1) ∂gauss3)) :=
    hlim1.congr hreg
  exact tendsto_nhds_unique hlim1' hlimR

theorem sphere_dot_pow_even {v : Fin 3 → ℝ} (hv : normSq3 v = 1) (m : ℕ) :
    ∫ x, (dot3 v (unitDir x)) ^ (2 * m) ∂gauss3 = 1 / ((2 * (m : ℝ)) + 1) := by
  have hind : ∀ j ≤ m,
      ∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x) ^ (m - j) ∂gauss3 =
        ((Nat.doubleFactorial (2 * j + 1) : ℕ) : ℝ) *
          ∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x) ^ m ∂gauss3 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hkm
      have hstep := sphere_radial_step hv m k (by omega)
      rw [hstep, ih (by omega), ← mul_assoc]
      congr 1
      have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
      push_cast; ring
  have htop := hind m (le_refl m)
  simp only [Nat.sub_self, pow_zero, div_one] at htop
  rw [gauss3_dot_pow_even v m, hv, one_pow, mul_one] at htop
  have hae : ∀ᵐ x : Fin 3 → ℝ ∂gauss3,
      (dot3 v (unitDir x)) ^ (2 * m) = (dot3 v x) ^ (2 * m) / (normSq3 x) ^ m := by
    filter_upwards [gauss3_ae_normSq3_pos] with x hx
    have hdot : dot3 v (unitDir x) = dot3 v x / norm3 x := by unfold dot3 unitDir; ring
    rw [hdot, div_pow, pow_mul (norm3 x) 2 m, norm3_sq]
  rw [integral_congr_ae hae]
  have hdf := oddDoubleFact_succ m
  have hdf_pos : (0 : ℝ) < ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * m - 1)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [hdf] at htop
  have hcancel : ∫ x, (dot3 v x) ^ (2 * m) / (normSq3 x) ^ m ∂gauss3 = 1 / (2 * (m : ℝ) + 1) := by
    field_simp [h2m_pos.ne']
    nlinarith [htop, hdf_pos]
  exact hcancel

def avgTensor (k : ℕ) (α : Fin k → Fin 3) : ℝ :=
  ∫ x, (∏ j : Fin k, unitDir x (α j)) ∂gauss3

private lemma unitDir_meas (a : Fin 3) : Measurable (fun x : Fin 3 → ℝ => unitDir x a) := by
  unfold unitDir norm3 normSq3 dot3
  have hc : Continuous (fun x : Fin 3 → ℝ => Real.sqrt (x 0 * x 0 + x 1 * x 1 + x 2 * x 2)) := by fun_prop
  exact (measurable_pi_apply a).div hc.measurable

private lemma abs_unitDir_le_one (x : Fin 3 → ℝ) (a : Fin 3) : |unitDir x a| ≤ 1 := by
  by_cases h0 : norm3 x = 0
  · simp [unitDir, h0]
  · have hpos : 0 < norm3 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    unfold unitDir
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have hsq : (x a) ^ 2 ≤ normSq3 x := by
      unfold normSq3 dot3
      fin_cases a
      · show x 0 ^ 2 ≤ _; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      · show x 1 ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      · show x 2 ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rw [← norm3_sq, ← sq_abs] at hsq
    nlinarith [abs_nonneg (x a)]

private lemma prod_abs_le_one {k : ℕ} (f : Fin k → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    ∏ j : Fin k, |f j| ≤ 1 := by
  have hgen : ∀ s : Finset (Fin k), ∏ j ∈ s, |f j| ≤ 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have hnn : 0 ≤ ∏ j ∈ s, |f j| := Finset.prod_nonneg fun j _ => abs_nonneg _
      nlinarith [hf a, abs_nonneg (f a)]
  exact hgen Finset.univ

theorem sphere_tensor_avg_normSq (k : ℕ) :
    ∑ α : Fin k → Fin 3, (avgTensor k α) ^ 2 =
      if Even k then 1 / ((k : ℝ) + 1) else 0 := by
  have hint_prod : ∀ α : Fin k → Fin 3,
      Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        (∏ j : Fin k, unitDir p.1 (α j)) * (∏ j : Fin k, unitDir p.2 (α j))) (gauss3.prod gauss3) := fun α => by
    have hm1 : Measurable (fun x : Fin 3 → ℝ => ∏ j : Fin k, unitDir x (α j)) :=
      Finset.measurable_prod _ fun j _ => unitDir_meas (α j)
    refine (integrable_const (1 : ℝ)).mono' ((hm1.comp measurable_fst).mul (hm1.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun ⟨x, y⟩ => ?_)
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod]
    have h1 : ∏ j : Fin k, |unitDir x (α j)| ≤ 1 :=
      prod_abs_le_one (fun j => unitDir x (α j)) (fun j => abs_unitDir_le_one x (α j))
    have h2 : ∏ j : Fin k, |unitDir y (α j)| ≤ 1 :=
      prod_abs_le_one (fun j => unitDir y (α j)) (fun j => abs_unitDir_le_one y (α j))
    nlinarith [Finset.prod_nonneg (s := Finset.univ) (fun (j : Fin k) _ => abs_nonneg (unitDir x (α j))),
      Finset.prod_nonneg (s := Finset.univ) (fun (j : Fin k) _ => abs_nonneg (unitDir y (α j)))]
  have hterm : ∀ α : Fin k → Fin 3,
      (avgTensor k α) ^ 2 =
        ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
          (∏ j : Fin k, unitDir p.1 (α j)) * (∏ j : Fin k, unitDir p.2 (α j)) ∂(gauss3.prod gauss3) := fun α => by
    unfold avgTensor
    rw [sq, ← integral_prod_mul]
  simp_rw [hterm]
  rw [← integral_finsetSum _ fun α _ => hint_prod α]
  have hsum_dot : ∀ x y : Fin 3 → ℝ,
      ∑ α : Fin k → Fin 3, (∏ j : Fin k, unitDir x (α j)) * (∏ j : Fin k, unitDir y (α j)) =
        (dot3 (unitDir x) (unitDir y)) ^ k := fun x y => by
    have h1 : ∀ α : Fin k → Fin 3,
        (∏ j : Fin k, unitDir x (α j)) * (∏ j : Fin k, unitDir y (α j)) =
          ∏ j : Fin k, (unitDir x (α j) * unitDir y (α j)) := fun α => (Finset.prod_mul_distrib).symm
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin 3) => unitDir x a * unitDir y a)]
    simp only [Fin.sum_univ_three, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have heq_int : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        ∑ α : Fin k → Fin 3, (∏ j : Fin k, unitDir p.1 (α j)) * (∏ j : Fin k, unitDir p.2 (α j))) =
      fun p => (dot3 (unitDir p.1) (unitDir p.2)) ^ k := funext fun ⟨x, y⟩ => hsum_dot x y
  rw [heq_int]
  have hint_dot : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (dot3 (unitDir p.1) (unitDir p.2)) ^ k)
      (gauss3.prod gauss3) := by
    rw [← heq_int]
    exact integrable_finsetSum _ fun α _ => hint_prod α
  rw [integral_prod _ hint_dot]
  have hinner : ∀ᵐ x : Fin 3 → ℝ ∂gauss3,
      ∫ y, (dot3 (unitDir x) (unitDir y)) ^ k ∂gauss3 = if Even k then 1 / ((k : ℝ) + 1) else 0 := by
    filter_upwards [gauss3_ae_normSq3_pos] with x hx
    have hunit : normSq3 (unitDir x) = 1 := normSq3_unitDir hx
    by_cases hev : Even k
    · rcases hev with ⟨m, rfl⟩
      simp only [show Even (m + m) from ⟨m, rfl⟩, ↓reduceIte]
      rw [show m + m = 2 * m by omega, sphere_dot_pow_even hunit m]
      push_cast; ring
    · simp only [hev, ↓reduceIte]
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
      exact sphere_dot_pow_odd (unitDir x) m
  rw [integral_congr_ae hinner]
  simp [probReal_univ]

theorem sphere_projection_angle_bound {k : ℕ} (hk : 2 ≤ k) (P : (Fin k → Fin 3) → ℝ) (c : ℝ) :
    3 * (c * ∑ α : Fin k → Fin 3, P α * avgTensor k α) ^ 2 ≤
      (∑ α : Fin k → Fin 3, (P α) ^ 2) * c ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Fin 3)) P (avgTensor k)
  rw [sphere_tensor_avg_normSq k] at hcs
  have hle : (if Even k then 1 / ((k : ℝ) + 1) else (0 : ℝ)) ≤ 1 / 3 := by
    split_ifs with hev
    · exact Turning.overlap hk
    · norm_num
  have hP_nn : 0 ≤ ∑ α : Fin k → Fin 3, (P α) ^ 2 := Finset.sum_nonneg fun α _ => sq_nonneg _
  have h1 : (∑ α : Fin k → Fin 3, P α * avgTensor k α) ^ 2 ≤ (∑ α : Fin k → Fin 3, (P α) ^ 2) * (1 / 3) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hle hP_nn)
  rw [mul_pow]
  nlinarith [sq_nonneg c]

def Jmat : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 0 => ![ ![0, 0, 0], ![0, 0, -1], ![0, 1, 0] ]
  | 1 => ![ ![0, 0, 1], ![0, 0, 0], ![-1, 0, 0] ]
  | 2 => ![ ![0, -1, 0], ![1, 0, 0], ![0, 0, 0] ]

lemma Jmat_skew (a b c : Fin 3) : Jmat a b c = -Jmat a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Jmat]

theorem Jmat_casimir (b c : Fin 3) :
    -(∑ a : Fin 3, ∑ d : Fin 3, Jmat a b d * Jmat a d c) = if b = c then 2 else 0 := by
  fin_cases b <;> fin_cases c <;> simp [Jmat, Fin.sum_univ_three] <;> norm_num

theorem Jmat_z_sq (b c : Fin 3) :
    -(∑ d : Fin 3, Jmat 2 b d * Jmat 2 d c) = if b = c ∧ b ≠ 2 then 1 else 0 := by
  fin_cases b <;> fin_cases c <;> simp [Jmat, Fin.sum_univ_three]

def tensorInner {k : ℕ} (φ ψ : (Fin k → Fin 3) → ℝ) : ℝ :=
  ∑ α : Fin k → Fin 3, φ α * ψ α

def tensorNormSq {k : ℕ} (ψ : (Fin k → Fin 3) → ℝ) : ℝ :=
  ∑ α : Fin k → Fin 3, (ψ α) ^ 2

def Jpart (k : ℕ) (j : Fin k) (a : Fin 3) (ψ : (Fin k → Fin 3) → ℝ) : (Fin k → Fin 3) → ℝ :=
  fun α => ∑ c : Fin 3, Jmat a (α j) c * ψ (Function.update α j c)

def Jtot (k : ℕ) (a : Fin 3) (ψ : (Fin k → Fin 3) → ℝ) : (Fin k → Fin 3) → ℝ :=
  fun α => ∑ j : Fin k, Jpart k j a ψ α

def Vtrans (k : ℕ) (ψ : (Fin k → Fin 3) → ℝ) : (Fin k → Fin 3) → ℝ :=
  fun α => ∑ j : Fin k, (if α j ≠ 2 then (1 : ℝ) else 0) * ψ α

def Hrot (k : ℕ) (B g : ℝ) (ψ : (Fin k → Fin 3) → ℝ) : (Fin k → Fin 3) → ℝ :=
  fun α => B * (-(∑ a : Fin 3, Jtot k a (Jtot k a ψ) α)) + g * Vtrans k ψ α

def Qalign (k : ℕ) (ψ : (Fin k → Fin 3) → ℝ) : (Fin k → Fin 3) → ℝ :=
  fun α => if α = fun _ => 2 then ψ α else 0

lemma Jpart_skew (k : ℕ) (j : Fin k) (a : Fin 3) (φ ψ : (Fin k → Fin 3) → ℝ) :
    tensorInner (Jpart k j a φ) ψ = -tensorInner φ (Jpart k j a ψ) := by
  unfold tensorInner Jpart
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  rw [← Fintype.sum_prod_type (f := fun p : (Fin k → Fin 3) × Fin 3 =>
        Jmat a (p.1 j) p.2 * φ (Function.update p.1 j p.2) * ψ p.1),
      ← Fintype.sum_prod_type (f := fun p : (Fin k → Fin 3) × Fin 3 =>
        -(φ p.1 * (Jmat a (p.1 j) p.2 * ψ (Function.update p.1 j p.2))))]
  let swap : (Fin k → Fin 3) × Fin 3 ≃ (Fin k → Fin 3) × Fin 3 :=
    { toFun := fun p => (Function.update p.1 j p.2, p.1 j)
      invFun := fun p => (Function.update p.1 j p.2, p.1 j)
      left_inv := fun ⟨α, c⟩ => by
        ext i
        · by_cases hij : i = j
          · subst hij; simp
          · simp [Function.update_of_ne hij]
        · simp
      right_inv := fun ⟨α, c⟩ => by
        ext i
        · by_cases hij : i = j
          · subst hij; simp
          · simp [Function.update_of_ne hij]
        · simp }
  rw [← Equiv.sum_comp swap]
  refine Finset.sum_congr rfl fun ⟨α, c⟩ _ => ?_
  dsimp only [swap, Equiv.coe_fn_mk]
  have hup : Function.update (Function.update α j c) j (α j) = α := by
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij]
  rw [Function.update_self, hup, Jmat_skew a c (α j)]
  ring

theorem Jtot_skew (k : ℕ) (a : Fin 3) (φ ψ : (Fin k → Fin 3) → ℝ) :
    tensorInner (Jtot k a φ) ψ = -tensorInner φ (Jtot k a ψ) := by
  have h1 : tensorInner (Jtot k a φ) ψ = ∑ j : Fin k, tensorInner (Jpart k j a φ) ψ := by
    unfold tensorInner Jtot
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  have h2 : tensorInner φ (Jtot k a ψ) = ∑ j : Fin k, tensorInner φ (Jpart k j a ψ) := by
    unfold tensorInner Jtot
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [h1, h2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => Jpart_skew k j a φ ψ

theorem weight_zero_transverse_floor {k : ℕ} {ψ : (Fin k → Fin 3) → ℝ}
    (hwt : Jtot k 2 ψ = 0) :
    2 * tensorNormSq (fun α => ψ α - Qalign k ψ α) ≤ tensorInner ψ (Vtrans k ψ) := by

  have hsingle : ∀ (α : Fin k → Fin 3) (j₀ : Fin k),
      α j₀ ≠ 2 → (∀ j : Fin k, j ≠ j₀ → α j = 2) → ψ α = 0 := fun α j₀ hne hrest => by

    let c' : Fin 3 := if α j₀ = 0 then 1 else 0
    let β : Fin k → Fin 3 := Function.update α j₀ c'
    have hzero : Jtot k 2 ψ β = 0 := congrFun hwt β
    have hterm_other : ∀ j : Fin k, j ≠ j₀ → Jpart k j 2 ψ β = 0 := fun j hj => by
      unfold Jpart
      have hβj : β j = 2 := by dsimp only [β]; rw [Function.update_of_ne hj]; exact hrest j hj
      rw [hβj]
      refine Finset.sum_eq_zero fun c _ => ?_
      fin_cases c <;> simp [Jmat]
    have htot_eq : Jtot k 2 ψ β = Jpart k j₀ 2 ψ β := by
      unfold Jtot
      rw [Finset.sum_eq_single j₀ (fun j _ hj => hterm_other j hj) (fun h => (h (Finset.mem_univ j₀)).elim)]
    rw [htot_eq] at hzero
    unfold Jpart at hzero
    have hβ0 : β j₀ = c' := Function.update_self j₀ c' α
    rw [hβ0, Fin.sum_univ_three] at hzero
    have hup : ∀ c : Fin 3, Function.update β j₀ c = Function.update α j₀ c := fun c => by
      funext i
      by_cases hi : i = j₀
      · subst hi; simp [β]
      · simp [β, Function.update_of_ne hi]
    simp_rw [hup] at hzero
    have hα_val : α j₀ = 0 ∨ α j₀ = 1 := by
      have h3 : α j₀ = 0 ∨ α j₀ = 1 ∨ α j₀ = 2 := by
        generalize α j₀ = x; fin_cases x <;> simp
      rcases h3 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hne h).elim
    rcases hα_val with h0 | h1
    · have hc' : c' = 1 := by dsimp only [c']; simp [h0]
      rw [hc'] at hzero
      simp [Jmat] at hzero
      have hself : Function.update α j₀ 0 = α := by rw [← h0, Function.update_eq_self]
      rwa [hself] at hzero
    · have hc' : c' = 0 := by dsimp only [c']; simp [h1]
      rw [hc'] at hzero
      simp [Jmat] at hzero
      have hself : Function.update α j₀ 1 = α := by rw [← h1, Function.update_eq_self]
      rwa [hself] at hzero

  unfold tensorNormSq tensorInner Vtrans Qalign
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  by_cases hall : α = fun _ => 2
  · simp [hall]
  · simp only [hall, ↓reduceIte, sub_zero]
    have hex : ∃ j₀ : Fin k, α j₀ ≠ 2 := by
      by_contra hnone; push Not at hnone
      exact hall (funext hnone)
    rcases hex with ⟨j₀, hj₀⟩
    by_cases hsecond : ∃ j₁ : Fin k, j₁ ≠ j₀ ∧ α j₁ ≠ 2
    · rcases hsecond with ⟨j₁, hj₁_ne, hj₁⟩
      have hcount : (2 : ℝ) ≤ ∑ j : Fin k, (if α j ≠ 2 then (1 : ℝ) else 0) := by
        have hpair : ({j₀, j₁} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun j : Fin k => if α j ≠ 2 then (1 : ℝ) else 0) hpair
          (fun j _ _ => by split_ifs <;> norm_num)
        rw [Finset.sum_pair hj₁_ne.symm] at hsum_le
        simp only [hj₀, hj₁, ne_eq, not_false_eq_true, ↓reduceIte] at hsum_le
        linarith
      have hmul : ψ α * ∑ j : Fin k, (if α j ≠ 2 then (1 : ℝ) else 0) * ψ α =
          (∑ j : Fin k, (if α j ≠ 2 then (1 : ℝ) else 0)) * (ψ α) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    · push Not at hsecond
      have hψ0 : ψ α = 0 := hsingle α j₀ hj₀ hsecond
      simp [hψ0]

def pairU1 : (Fin 2 → Fin 3) → ℝ := fun α => if α 0 = 2 ∧ α 1 = 2 then 1 else 0

def pairU2 : (Fin 2 → Fin 3) → ℝ :=
  fun α => if (α 0 = 0 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 1) then 1 / Real.sqrt 2 else 0

private lemma sum_fin2_fin3 (f : (Fin 2 → Fin 3) → ℝ) :
    ∑ α : Fin 2 → Fin 3, f α =
      ∑ a : Fin 3, ∑ b : Fin 3, f ![a, b] := by
  let e : Fin 3 × Fin 3 ≃ (Fin 2 → Fin 3) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun α => (α 0, α 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun α => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl

private def pairW0 : (Fin 2 → Fin 3) → ℝ :=
  fun α => if (α 0 = 1 ∧ α 1 = 2) ∨ (α 0 = 2 ∧ α 1 = 1) then 1 else 0

private def pairW1 : (Fin 2 → Fin 3) → ℝ :=
  fun α => if (α 0 = 0 ∧ α 1 = 2) ∨ (α 0 = 2 ∧ α 1 = 0) then 1 else 0

private lemma Jtot_scale (k : ℕ) (a : Fin 3) (c : ℝ) (ψ : (Fin k → Fin 3) → ℝ) :
    Jtot k a (fun α => c * ψ α) = fun α => c * Jtot k a ψ α := by
  funext α; unfold Jtot Jpart
  simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma Jtot_pairU1_0 : Jtot 2 0 pairU1 = fun α => (-1 : ℝ) * pairW0 α := by
  funext α; have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
  rw [hα]; generalize α 0 = a; generalize α 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [Jtot, Jpart, Jmat, pairU1, pairW0, Fin.sum_univ_two, Fin.sum_univ_three]

private lemma Jtot_pairU1_1 : Jtot 2 1 pairU1 = pairW1 := by
  funext α; have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
  rw [hα]; generalize α 0 = a; generalize α 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [Jtot, Jpart, Jmat, pairU1, pairW1, Fin.sum_univ_two, Fin.sum_univ_three]

private lemma Jtot_pairU2_0 : Jtot 2 0 pairU2 = fun α => (1 / Real.sqrt 2) * pairW0 α := by
  funext α; have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
  rw [hα]; generalize α 0 = a; generalize α 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [Jtot, Jpart, Jmat, pairU2, pairW0, Fin.sum_univ_two, Fin.sum_univ_three]

private lemma Jtot_pairU2_1 : Jtot 2 1 pairU2 = fun α => (-(1 / Real.sqrt 2)) * pairW1 α := by
  funext α; have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
  rw [hα]; generalize α 0 = a; generalize α 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [Jtot, Jpart, Jmat, pairU2, pairW1, Fin.sum_univ_two, Fin.sum_univ_three]

private lemma Jtot_pairW0_0 :
    Jtot 2 0 pairW0 = fun α => (if α 0 = 2 ∧ α 1 = 2 then (2 : ℝ) else 0) -
      (if α 0 = 1 ∧ α 1 = 1 then (2 : ℝ) else 0) := by
  funext α; have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
  rw [hα]; generalize α 0 = a; generalize α 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [Jtot, Jpart, Jmat, pairW0, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num

private lemma Jtot_pairW1_1 :
    Jtot 2 1 pairW1 = fun α => (if α 0 = 0 ∧ α 1 = 0 then (2 : ℝ) else 0) -
      (if α 0 = 2 ∧ α 1 = 2 then (2 : ℝ) else 0) := by
  funext α; have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
  rw [hα]; generalize α 0 = a; generalize α 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [Jtot, Jpart, Jmat, pairW1, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num

theorem two_boson_hamiltonian_matrix (B g : ℝ) :
    tensorInner pairU1 pairU1 = 1 ∧
    tensorInner pairU2 pairU2 = 1 ∧
    tensorInner pairU1 pairU2 = 0 ∧
    Jtot 2 2 pairU1 = 0 ∧
    Jtot 2 2 pairU2 = 0 ∧
    (∀ α, Hrot 2 B g pairU1 α = 4 * B * pairU1 α - 2 * Real.sqrt 2 * B * pairU2 α) ∧
    (∀ α, Hrot 2 B g pairU2 α = -2 * Real.sqrt 2 * B * pairU1 α + (2 * B + 2 * g) * pairU2 α) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hJ2_1 : Jtot 2 2 pairU1 = 0 := by
    funext α
    have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
    rw [hα]; generalize α 0 = a; generalize α 1 = b
    fin_cases a <;> fin_cases b <;>
      simp [Jtot, Jpart, Jmat, pairU1, Fin.sum_univ_two, Fin.sum_univ_three]
  have hJ2_2 : Jtot 2 2 pairU2 = 0 := by
    funext α
    have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
    rw [hα]; generalize α 0 = a; generalize α 1 = b
    fin_cases a <;> fin_cases b <;>
      simp [Jtot, Jpart, Jmat, pairU2, Fin.sum_univ_two, Fin.sum_univ_three]
  have hJ2_0 : Jtot 2 2 (0 : (Fin 2 → Fin 3) → ℝ) = 0 := by
    funext α; simp [Jtot, Jpart]
  refine ⟨?_, ?_, ?_, hJ2_1, hJ2_2, ?_, ?_⟩
  · unfold tensorInner; rw [sum_fin2_fin3]
    simp [Fin.sum_univ_three, pairU1]
  · unfold tensorInner; rw [sum_fin2_fin3]
    simp [Fin.sum_univ_three, pairU2]
    field_simp [hs2_ne]; nlinarith [hsq2]
  · unfold tensorInner; rw [sum_fin2_fin3]
    simp [Fin.sum_univ_three, pairU1, pairU2]
  · intro α
    unfold Hrot
    rw [Fin.sum_univ_three, Jtot_pairU1_0, Jtot_pairU1_1, hJ2_1, hJ2_0,
      Jtot_scale, Jtot_pairW0_0, Jtot_pairW1_1]
    have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
    rw [hα]; generalize α 0 = a; generalize α 1 = b
    fin_cases a <;> fin_cases b <;>
      simp [Vtrans, pairU1, pairU2, Fin.sum_univ_two] <;>
      first | (ring; done) | field_simp [hs2_ne]
  · intro α
    unfold Hrot
    rw [Fin.sum_univ_three, Jtot_pairU2_0, Jtot_pairU2_1, hJ2_2, hJ2_0,
      Jtot_scale, Jtot_scale, Jtot_pairW0_0, Jtot_pairW1_1]
    have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
    rw [hα]; generalize α 0 = a; generalize α 1 = b
    fin_cases a <;> fin_cases b <;>
      simp [Vtrans, pairU1, pairU2, Fin.sum_univ_two] <;>
      first | (ring; done) | (field_simp [hs2_ne]; rw [hsq2]; ring)

end YMMassGap.Turning.SphereTensor
