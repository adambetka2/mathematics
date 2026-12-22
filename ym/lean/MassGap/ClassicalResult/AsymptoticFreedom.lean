module

public import MassGap.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Topology
open Filter Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap

section HeatKernel

variable {d : ℕ}

lemma adMat_add (L : MetricLieAlg d) (X Y : Vec d) :
    L.adMat (X + Y) = L.adMat X + L.adMat Y := by
  ext a b
  simp only [MetricLieAlg.adMat, Matrix.add_apply, L.bracket_add_left, Pi.add_apply]

lemma adMat_smul (L : MetricLieAlg d) (c : ℝ) (X : Vec d) :
    L.adMat (c • X) = c • L.adMat X := by
  ext a b
  simp only [MetricLieAlg.adMat, Matrix.smul_apply, smul_eq_mul, L.bracket_smul_left,
    Pi.smul_apply]

lemma adMat_neg (L : MetricLieAlg d) (X : Vec d) :
    L.adMat (-X) = -L.adMat X := by
  ext a b
  simp only [MetricLieAlg.adMat, Matrix.neg_apply, L.bracket_neg_left, Pi.neg_apply]

lemma adMat_sum {ι : Type*} (L : MetricLieAlg d) (s : Finset ι) (f : ι → Vec d) :
    L.adMat (∑ i ∈ s, f i) = ∑ i ∈ s, L.adMat (f i) := by
  ext a b
  simp only [MetricLieAlg.adMat, Matrix.sum_apply, L.bracket_sum_left, Finset.sum_apply]

private lemma vec_eq_sum_eVec (X : Vec d) : X = ∑ i : Fin d, X i • eVec i := by
  funext a
  simp [eVec, Pi.single_apply]

private lemma adMat_eVec_entry_cycle (L : MetricLieAlg d) (a i k : Fin d) :
    L.adMat (eVec a) k i = L.adMat (eVec i) a k := by
  have h := L.ad_invariant (eVec i) (eVec a) (eVec k)
  have h1 : euclInner (L.bracket (eVec i) (eVec a)) (eVec k) = L.bracket (eVec i) (eVec a) k := by
    simp [euclInner, eVec, Pi.single_apply]
  have h2 : euclInner (eVec a) (L.bracket (eVec i) (eVec k)) = L.bracket (eVec i) (eVec k) a := by
    simp [euclInner, eVec, Pi.single_apply]
  have hanti : L.bracket (eVec a) (eVec i) k = -L.bracket (eVec i) (eVec a) k := by
    have := congrFun (L.bracket_antisymm (eVec a) (eVec i)) k
    simpa only [Pi.neg_apply] using this
  rw [h1, h2] at h
  simp only [MetricLieAlg.adMat]
  linarith

theorem trace_adMat_sq_eq {L : MetricLieAlg d} {cA : ℝ} (hC : HasAdjointCasimir L cA)
    (X Y : Vec d) :
    Matrix.trace (L.adMat X * L.adMat Y) = -cA * euclInner X Y := by
  have hbasis : ∀ i j : Fin d,
      Matrix.trace (L.adMat (eVec i) * L.adMat (eVec j)) =
        -cA * (if i = j then (1 : ℝ) else 0) := by
    intro i j
    have hij := congrFun (congrFun hC i) j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij
    have htr : Matrix.trace (L.adMat (eVec i) * L.adMat (eVec j)) =
        -(∑ a : Fin d, ∑ k : Fin d, L.adMat (eVec a) k i * L.adMat (eVec a) k j) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
      have hskew : L.adMat (eVec j) k a = -L.adMat (eVec j) a k := by
        have hs := congrFun (congrFun (L.adMat_skew (eVec j)) a) k
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using hs
      rw [hskew, adMat_eVec_entry_cycle L a i k, adMat_eVec_entry_cycle L a j k]
      ring
    rw [htr, hij]
    ring
  have hX : L.adMat X = ∑ i : Fin d, X i • L.adMat (eVec i) := by
    conv_lhs => rw [vec_eq_sum_eVec X, adMat_sum]
    exact Finset.sum_congr rfl fun i _ => adMat_smul L (X i) (eVec i)
  have hY : L.adMat Y = ∑ j : Fin d, Y j • L.adMat (eVec j) := by
    conv_lhs => rw [vec_eq_sum_eVec Y, adMat_sum]
    exact Finset.sum_congr rfl fun j _ => adMat_smul L (Y j) (eVec j)
  rw [hX, hY, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, hbasis]
  simp only [euclInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp; ring
  · intro j _ hji
    simp [Ne.symm hji]

def ymSpin1Endo (L : MetricLieAlg d) (F : Fin 4 → Fin 4 → Vec d) :
    Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℝ :=
  fun p q => 2 * L.adMat (F p.1 q.1) p.2 q.2

lemma ymSpin1Endo_mulVec (L : MetricLieAlg d) (F : Fin 4 → Fin 4 → Vec d)
    (v : Fin 4 × Fin d → ℝ) (μ : Fin 4) (a : Fin d) :
    (ymSpin1Endo L F *ᵥ v) (μ, a) =
      2 * ∑ ν : Fin 4, L.bracket (F μ ν) (fun b => v (ν, b)) a := by
  simp only [Matrix.mulVec, dotProduct, ymSpin1Endo, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hmv := congrFun (L.adMat_mulVec (F μ ν) (fun b => v (ν, b))) a
  simp only [Matrix.mulVec, dotProduct] at hmv
  rw [← hmv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

def ymBundleCurv (r : ℕ) (L : MetricLieAlg d) (F : Fin 4 → Fin 4 → Vec d) (α β : Fin 4) :
    Matrix (Fin r × Fin d) (Fin r × Fin d) ℝ :=
  fun p q => if p.1 = q.1 then L.adMat (F α β) p.2 q.2 else 0

theorem trace_ymBundleCurv_sq (r : ℕ) (L : MetricLieAlg d) (F : Fin 4 → Fin 4 → Vec d)
    (α β : Fin 4) :
    Matrix.trace (ymBundleCurv r L F α β * ymBundleCurv r L F α β) =
      (r : ℝ) * Matrix.trace (L.adMat (F α β) * L.adMat (F α β)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ymBundleCurv, Fintype.sum_prod_type]
  have hinner : ∀ (i : Fin r) (a : Fin d),
      (∑ j : Fin r, ∑ b : Fin d,
        (if i = j then L.adMat (F α β) a b else 0) *
        (if j = i then L.adMat (F α β) b a else 0)) =
      ∑ b : Fin d, L.adMat (F α β) a b * L.adMat (F α β) b a := by
    intro i a
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ hji
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm hji]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem trace_ymSpin1Endo_sq {L : MetricLieAlg d} {cA : ℝ} (hC : HasAdjointCasimir L cA)
    {F : Fin 4 → Fin 4 → Vec d} (hskew : ∀ μ ν, F ν μ = -F μ ν) :
    Matrix.trace (ymSpin1Endo L F * ymSpin1Endo L F) =
      4 * cA * ∑ μ : Fin 4, ∑ ν : Fin 4, euclInner (F μ ν) (F μ ν) := by
  have htr : Matrix.trace (ymSpin1Endo L F * ymSpin1Endo L F) =
      4 * ∑ μ : Fin 4, ∑ ν : Fin 4, Matrix.trace (L.adMat (F μ ν) * L.adMat (F ν μ)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ymSpin1Endo, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [htr]
  have hterm : ∀ μ ν : Fin 4,
      Matrix.trace (L.adMat (F μ ν) * L.adMat (F ν μ)) = cA * euclInner (F μ ν) (F μ ν) := by
    intro μ ν
    rw [hskew μ ν, adMat_neg, Matrix.mul_neg, Matrix.trace_neg, trace_adMat_sq_eq hC]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

theorem sum_trace_adMat_sq {L : MetricLieAlg d} {cA : ℝ} (hC : HasAdjointCasimir L cA)
    (F : Fin 4 → Fin 4 → Vec d) :
    (∑ α : Fin 4, ∑ β : Fin 4, Matrix.trace (L.adMat (F α β) * L.adMat (F α β))) =
      -cA * ∑ α : Fin 4, ∑ β : Fin 4, euclInner (F α β) (F α β) := by
  simp_rw [trace_adMat_sq_eq hC, ← Finset.mul_sum]

def ymOneLoopA2 (L : MetricLieAlg d) (F : Fin 4 → Fin 4 → Vec d) : ℝ :=
  (1 / 2 : ℝ) *
    ((1 / 2 : ℝ) * Matrix.trace (ymSpin1Endo L F * ymSpin1Endo L F) +
      (1 / 12 : ℝ) * (4 - 2) *
        ∑ α : Fin 4, ∑ β : Fin 4, Matrix.trace (L.adMat (F α β) * L.adMat (F α β)))

theorem ymOneLoopA2_eq_bundle_trace (L : MetricLieAlg d) (F : Fin 4 → Fin 4 → Vec d) :
    ymOneLoopA2 L F =
      (1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * Matrix.trace (ymSpin1Endo L F * ymSpin1Endo L F) +
          (1 / 12 : ℝ) *
            ((∑ α : Fin 4, ∑ β : Fin 4,
                Matrix.trace (ymBundleCurv 4 L F α β * ymBundleCurv 4 L F α β)) -
              2 * ∑ α : Fin 4, ∑ β : Fin 4,
                Matrix.trace (ymBundleCurv 1 L F α β * ymBundleCurv 1 L F α β))) := by
  simp only [ymOneLoopA2, trace_ymBundleCurv_sq, Nat.cast_ofNat, Nat.cast_one, one_mul,
    ← Finset.mul_sum]
  ring

theorem ym_one_loop_beta0_eq {L : MetricLieAlg d} {cA : ℝ} (hC : HasAdjointCasimir L cA)
    {F : Fin 4 → Fin 4 → Vec d} (hskew : ∀ μ ν, F ν μ = -F μ ν) :
    ymOneLoopA2 L F =
      ((11 / 3 : ℝ) * cA) * ((1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, euclInner (F μ ν) (F μ ν)) := by
  unfold ymOneLoopA2
  rw [trace_ymSpin1Endo_sq hC hskew, sum_trace_adMat_sq hC]
  ring

theorem ym_one_loop_beta0_curvature {L : MetricLieAlg d} {cA : ℝ} (hC : HasAdjointCasimir L cA)
    (A : YMField 4 d) (x : Vec 4) :
    ymOneLoopA2 L (ymCurvature L A x) = ((11 / 3 : ℝ) * cA) * ymActionDensity L A x := by
  have hskew : ∀ μ ν : Fin 4, ymCurvature L A x ν μ = -ymCurvature L A x μ ν := fun μ ν => by
    dsimp only [ymCurvature]
    rw [L.bracket_antisymm (A x ν) (A x μ)]
    abel
  simpa only [ymActionDensity] using ym_one_loop_beta0_eq hC hskew

theorem ym_beta0_su2 {F : Fin 4 → Fin 4 → Vec 3} (hskew : ∀ μ ν, F ν μ = -F μ ν) :
    ymOneLoopA2 su2 F =
      (22 / 3 : ℝ) * ((1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, euclInner (F μ ν) (F μ ν)) ∧
    (0 : ℝ) < 22 / 3 := by
  refine ⟨?_, by norm_num⟩
  have h := ym_one_loop_beta0_eq su2_hasAdjointCasimir hskew
  simpa [show ((11 / 3 : ℝ) * 2) = 22 / 3 by norm_num] using h

theorem ym_beta0_su3 {F : Fin 4 → Fin 4 → Vec 8} (hskew : ∀ μ ν, F ν μ = -F μ ν) :
    ymOneLoopA2 su3 F =
      (11 : ℝ) * ((1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, euclInner (F μ ν) (F μ ν)) ∧
    (0 : ℝ) < 11 := by
  refine ⟨?_, by norm_num⟩
  have h := ym_one_loop_beta0_eq su3_hasAdjointCasimir hskew
  simpa [show ((11 / 3 : ℝ) * 3) = 11 by norm_num] using h

end HeatKernel

section RGFlow

def rgRunningCouplingSq (β₀ μ₀ g₀ μ : ℝ) : ℝ :=
  g₀ ^ 2 / (1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀))

def lambdaYM (β₀ μ g : ℝ) : ℝ :=
  μ * Real.exp (-8 * Real.pi ^ 2 / (β₀ * g ^ 2))

theorem lambdaYM_pos {β₀ μ g : ℝ} (hμ : 0 < μ) : 0 < lambdaYM β₀ μ g :=
  mul_pos hμ (Real.exp_pos _)

theorem rgRunningCouplingSq_self {β₀ μ₀ g₀ : ℝ} (hμ₀ : 0 < μ₀) :
    rgRunningCouplingSq β₀ μ₀ g₀ μ₀ = g₀ ^ 2 := by
  simp [rgRunningCouplingSq, div_self hμ₀.ne']

lemma rgDenom_eq_log_ratio {β₀ μ₀ g₀ μ : ℝ}
    (hβ : 0 < β₀) (hμ₀ : 0 < μ₀) (hg₀ : 0 < g₀) (hμ : 0 < μ) :
    1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀) =
      ((β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2) * Real.log (μ / lambdaYM β₀ μ₀ g₀) := by
  have hpi : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hβg : β₀ * g₀ ^ 2 ≠ 0 := by positivity
  have hlog : Real.log (μ / lambdaYM β₀ μ₀ g₀) =
      Real.log (μ / μ₀) + 8 * Real.pi ^ 2 / (β₀ * g₀ ^ 2) := by
    have hdiv : μ / lambdaYM β₀ μ₀ g₀ = (μ / μ₀) / Real.exp (-8 * Real.pi ^ 2 / (β₀ * g₀ ^ 2)) := by
      unfold lambdaYM
      rw [div_mul_eq_div_div]
    rw [hdiv, Real.log_div (div_pos hμ hμ₀).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlog]
  field_simp [hpi, hβg]
  ring

lemma rgDenom_pos {β₀ μ₀ g₀ μ : ℝ}
    (hβ : 0 < β₀) (hμ₀ : 0 < μ₀) (hg₀ : 0 < g₀) (hμ : lambdaYM β₀ μ₀ g₀ < μ) :
    0 < 1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀) := by
  have hΛ : 0 < lambdaYM β₀ μ₀ g₀ := lambdaYM_pos hμ₀
  have hμpos : 0 < μ := hΛ.trans hμ
  rw [rgDenom_eq_log_ratio hβ hμ₀ hg₀ hμpos]
  have hgt1 : 1 < μ / lambdaYM β₀ μ₀ g₀ := (one_lt_div hΛ).mpr hμ
  have hlogpos : 0 < Real.log (μ / lambdaYM β₀ μ₀ g₀) := Real.log_pos hgt1
  positivity

theorem rgRunningCouplingSq_eq_lambda {β₀ μ₀ g₀ μ : ℝ}
    (hβ : 0 < β₀) (hμ₀ : 0 < μ₀) (hg₀ : 0 < g₀) (hμ : 0 < μ) :
    rgRunningCouplingSq β₀ μ₀ g₀ μ =
      (8 * Real.pi ^ 2) / (β₀ * Real.log (μ / lambdaYM β₀ μ₀ g₀)) := by
  unfold rgRunningCouplingSq
  rw [rgDenom_eq_log_ratio hβ hμ₀ hg₀ hμ]
  have hg2 : g₀ ^ 2 ≠ 0 := by positivity
  have hpi : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hg2, hpi]

theorem rgRunningCouplingSq_pos {β₀ μ₀ g₀ μ : ℝ}
    (hβ : 0 < β₀) (hμ₀ : 0 < μ₀) (hg₀ : 0 < g₀) (hμ : lambdaYM β₀ μ₀ g₀ < μ) :
    0 < rgRunningCouplingSq β₀ μ₀ g₀ μ :=
  div_pos (sq_pos_of_pos hg₀) (rgDenom_pos hβ hμ₀ hg₀ hμ)

theorem rgRunningCouplingSq_hasDerivAt {β₀ μ₀ g₀ μ : ℝ}
    (hβ : 0 < β₀) (hμ₀ : 0 < μ₀) (hg₀ : 0 < g₀) (hμ : lambdaYM β₀ μ₀ g₀ < μ) :
    HasDerivAt (rgRunningCouplingSq β₀ μ₀ g₀)
      (-(β₀ / (8 * Real.pi ^ 2)) * (rgRunningCouplingSq β₀ μ₀ g₀ μ) ^ 2 / μ) μ := by
  have hΛ : 0 < lambdaYM β₀ μ₀ g₀ := lambdaYM_pos hμ₀
  have hμpos : 0 < μ := hΛ.trans hμ
  have hDpos : 0 < 1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀) :=
    rgDenom_pos hβ hμ₀ hg₀ hμ
  have hdiv : HasDerivAt (fun t : ℝ => t / μ₀) (1 / μ₀) μ :=
    (hasDerivAt_id' μ).div_const μ₀
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t / μ₀)) (μ⁻¹) μ := by
    have h := (Real.hasDerivAt_log (div_pos hμpos hμ₀).ne').comp μ hdiv
    have hval : (μ / μ₀)⁻¹ * (1 / μ₀) = μ⁻¹ := by field_simp [hμpos.ne', hμ₀.ne']
    rw [hval] at h
    exact h
  have hdenom : HasDerivAt
      (fun t : ℝ => 1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (t / μ₀))
      ((β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * μ⁻¹) μ := by
    have h := (hasDerivAt_const μ (1 : ℝ)).fun_add
      (hlog.const_mul ((β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2))
    simpa only [zero_add] using h
  have hq : HasDerivAt (rgRunningCouplingSq β₀ μ₀ g₀)
      ((0 * (1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀)) -
        g₀ ^ 2 * ((β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * μ⁻¹)) /
        (1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀)) ^ 2) μ := by
    exact (hasDerivAt_const μ (g₀ ^ 2)).fun_div hdenom hDpos.ne'
  convert hq using 1
  unfold rgRunningCouplingSq
  have hpi : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hDpos.ne', hμpos.ne', hpi]
  ring

theorem rgRunningCouplingSq_ode {β₀ μ₀ g₀ μ : ℝ}
    (hβ : 0 < β₀) (hμ₀ : 0 < μ₀) (hg₀ : 0 < g₀) (hμ : lambdaYM β₀ μ₀ g₀ < μ) :
    μ * deriv (rgRunningCouplingSq β₀ μ₀ g₀) μ =
      -(β₀ / (8 * Real.pi ^ 2)) * (rgRunningCouplingSq β₀ μ₀ g₀ μ) ^ 2 := by
  have hμpos : 0 < μ := (lambdaYM_pos hμ₀).trans hμ
  rw [(rgRunningCouplingSq_hasDerivAt hβ hμ₀ hg₀ hμ).deriv]
  field_simp [hμpos.ne']

theorem asymptotic_freedom_tendsto_zero {β₀ μ₀ g₀ : ℝ}
    (hβ : 0 < β₀) (hμ₀ : 0 < μ₀) (hg₀ : 0 < g₀) :
    Tendsto (rgRunningCouplingSq β₀ μ₀ g₀) atTop (𝓝 0) := by
  have hc : 0 < (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 := by positivity
  have hdiv : Tendsto (fun μ : ℝ => μ / μ₀) atTop atTop :=
    Filter.Tendsto.atTop_div_const hμ₀ tendsto_id
  have hlog : Tendsto (fun μ : ℝ => Real.log (μ / μ₀)) atTop atTop :=
    Real.tendsto_log_atTop.comp hdiv
  have hmul : Tendsto (fun μ : ℝ => (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀))
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc hlog
  have hdenom : Tendsto (fun μ : ℝ => 1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀))
      atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ) hmul
  have hinv : Tendsto
      (fun μ : ℝ => (1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀))⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdenom
  have hprod : Tendsto
      (fun μ : ℝ => g₀ ^ 2 * (1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀))⁻¹)
      atTop (𝓝 (g₀ ^ 2 * 0)) :=
    hinv.const_mul (g₀ ^ 2)
  rw [mul_zero] at hprod
  have heq : rgRunningCouplingSq β₀ μ₀ g₀ =
      fun μ : ℝ => g₀ ^ 2 * (1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀))⁻¹ := by
    funext μ
    exact div_eq_mul_inv _ _
  rw [heq]
  exact hprod

theorem lambdaYM_rg_invariant {β₀ μ₀ g₀ μ : ℝ}
    (hβ : 0 < β₀) (hμ₀ : 0 < μ₀) (hg₀ : 0 < g₀) (hμ : lambdaYM β₀ μ₀ g₀ < μ) :
    lambdaYM β₀ μ (Real.sqrt (rgRunningCouplingSq β₀ μ₀ g₀ μ)) = lambdaYM β₀ μ₀ g₀ := by
  have hΛ : 0 < lambdaYM β₀ μ₀ g₀ := lambdaYM_pos hμ₀
  have hμpos : 0 < μ := hΛ.trans hμ
  have hgpos : 0 < rgRunningCouplingSq β₀ μ₀ g₀ μ :=
    rgRunningCouplingSq_pos hβ hμ₀ hg₀ hμ
  have hsq : (Real.sqrt (rgRunningCouplingSq β₀ μ₀ g₀ μ)) ^ 2 =
      rgRunningCouplingSq β₀ μ₀ g₀ μ :=
    Real.sq_sqrt hgpos.le
  have hgt1 : 1 < μ / lambdaYM β₀ μ₀ g₀ := (one_lt_div hΛ).mpr hμ
  have hlogne : Real.log (μ / lambdaYM β₀ μ₀ g₀) ≠ 0 := (Real.log_pos hgt1).ne'
  have hpi : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  change μ * Real.exp (-8 * Real.pi ^ 2 /
      (β₀ * (Real.sqrt (rgRunningCouplingSq β₀ μ₀ g₀ μ)) ^ 2)) = lambdaYM β₀ μ₀ g₀
  rw [hsq, rgRunningCouplingSq_eq_lambda hβ hμ₀ hg₀ hμpos]
  have hexp_arg : -8 * Real.pi ^ 2 /
      (β₀ * (8 * Real.pi ^ 2 / (β₀ * Real.log (μ / lambdaYM β₀ μ₀ g₀)))) =
      -Real.log (μ / lambdaYM β₀ μ₀ g₀) := by
    field_simp [hβ.ne', hpi, hlogne]
  rw [hexp_arg, Real.exp_neg, Real.exp_log (div_pos hμpos hΛ)]
  field_simp [hμpos.ne', hΛ.ne']

theorem rg_landau_pole_tendsto_top {β₀ μ₀ g₀ : ℝ}
    (hβ : 0 < β₀) (hμ₀ : 0 < μ₀) (hg₀ : 0 < g₀) :
    Tendsto (rgRunningCouplingSq β₀ μ₀ g₀) (𝓝[>] (lambdaYM β₀ μ₀ g₀)) atTop := by
  set Λ := lambdaYM β₀ μ₀ g₀ with hΛdef
  have hΛ : 0 < Λ := lambdaYM_pos hμ₀
  have hD0 : 1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (Λ / μ₀) = 0 := by
    rw [rgDenom_eq_log_ratio hβ hμ₀ hg₀ hΛ, div_self hΛ.ne', Real.log_one, mul_zero]
  have hDcont : ContinuousAt
      (fun μ : ℝ => 1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀)) Λ := by
    have hdivc : ContinuousAt (fun μ : ℝ => μ / μ₀) Λ :=
      continuousAt_id.div_const μ₀
    have hlogc : ContinuousAt (fun μ : ℝ => Real.log (μ / μ₀)) Λ :=
      hdivc.log (div_pos hΛ hμ₀).ne'
    exact continuousAt_const.add (continuousAt_const.mul hlogc)
  have hDtend : Tendsto
      (fun μ : ℝ => 1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀))
      (𝓝[>] Λ) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hD0]
      exact hDcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with μ hμ
      exact rgDenom_pos hβ hμ₀ hg₀ hμ
  have hinv : Tendsto
      (fun μ : ℝ => (1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀))⁻¹)
      (𝓝[>] Λ) atTop :=
    tendsto_inv_nhdsGT_zero.comp hDtend
  have hprod := Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hg₀) hinv
  have heq : rgRunningCouplingSq β₀ μ₀ g₀ =
      fun μ : ℝ => g₀ ^ 2 * (1 + (β₀ / (8 * Real.pi ^ 2)) * g₀ ^ 2 * Real.log (μ / μ₀))⁻¹ := by
    funext μ
    exact div_eq_mul_inv _ _
  rw [heq]
  exact hprod

end RGFlow

end YMMassGap
end
