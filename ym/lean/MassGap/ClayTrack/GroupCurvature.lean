module

public import MassGap.ContinuumTarget.Labels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Filter Set
open scoped BigOperators Matrix
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget

namespace YMMassGap.ClayTrack

theorem metricLieAlg_dim_ge_three {d : ℕ} (L : MetricLieAlg d)
    (hnonab : ∃ v w : Vec d, L.bracket v w ≠ 0) : 3 ≤ d := by
  by_contra hlt
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  obtain ⟨v, w, hvw⟩ := hnonab

  have hself : ∀ x : Vec d, L.bracket x x = 0 := by
    intro x
    have h := L.bracket_antisymm x x
    funext i
    have hi := congrFun h i
    simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hbasis_orth : ∀ i j : Fin d,
      euclInner (L.bracket (eVec i) (eVec j)) (eVec i) = 0 ∧
      euclInner (L.bracket (eVec i) (eVec j)) (eVec j) = 0 := by
    intro i j
    constructor
    · have h1 := L.ad_invariant (eVec i) (eVec j) (eVec i)
      rw [hself (eVec i)] at h1
      have hz : euclInner (eVec j) (0 : Vec d) = 0 := by
        simp [euclInner]
      linarith
    · have h1 := L.ad_invariant (eVec j) (eVec i) (eVec j)
      rw [hself (eVec j)] at h1
      have hz : euclInner (eVec i) (0 : Vec d) = 0 := by
        simp [euclInner]
      have hanti : euclInner (L.bracket (eVec i) (eVec j)) (eVec j) =
          -euclInner (L.bracket (eVec j) (eVec i)) (eVec j) := by
        rw [L.bracket_antisymm (eVec i) (eVec j)]
        simp [euclInner, Finset.sum_neg_distrib]
      linarith

  have hexpand : ∀ x : Vec d, x = ∑ i : Fin d, x i • eVec i := by
    intro x; funext k
    simp [eVec, Finset.sum_apply, Pi.single_apply]
  have hbr_sum_left : ∀ (f : Fin d → Vec d) (y : Vec d),
      L.bracket (∑ i : Fin d, f i) y = ∑ i : Fin d, L.bracket (f i) y := by
    intro f y
    have hgen : ∀ s : Finset (Fin d),
        L.bracket (∑ i ∈ s, f i) y = ∑ i ∈ s, L.bracket (f i) y := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 := L.bracket_smul_left 0 (0 : Vec d) y
        simpa using h0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, L.bracket_add_left, ih]
    exact hgen Finset.univ
  have hbr_sum_right : ∀ (x : Vec d) (f : Fin d → Vec d),
      L.bracket x (∑ i : Fin d, f i) = ∑ i : Fin d, L.bracket x (f i) := by
    intro x f
    rw [L.bracket_antisymm, hbr_sum_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.bracket_antisymm x (f i)]
  rcases hd with rfl | rfl | rfl
  · apply hvw; funext i; exact Fin.elim0 i
  · apply hvw
    rw [hexpand v, hexpand w, hbr_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [L.bracket_smul_left, hbr_sum_right]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    have hij : i = j := Subsingleton.elim i j
    subst hij
    rw [L.bracket_smul_right, hself, smul_zero]
  ·
    have hzero_pair : ∀ i j : Fin 2, L.bracket (eVec i) (eVec j) = 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; exact hself _
      · obtain ⟨hi, hj⟩ := hbasis_orth i j
        have hcomp : ∀ k : Fin 2, euclInner (L.bracket (eVec i) (eVec j)) (eVec k) =
            L.bracket (eVec i) (eVec j) k := by
          intro k; simp [euclInner, eVec, Pi.single_apply]
        funext k
        rw [← hcomp k]
        by_cases hki : k = i
        · subst hki; exact hi
        · have hkj : k = j := by
            have hk2 : k.val < 2 := k.isLt
            have hi2 : i.val < 2 := i.isLt
            have hj2 : j.val < 2 := j.isLt
            have hne1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
            have hne2 : k.val ≠ i.val := fun h => hki (Fin.ext h)
            exact Fin.ext (by omega)
          subst hkj; exact hj
    apply hvw
    rw [hexpand v, hexpand w, hbr_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [L.bracket_smul_left, hbr_sum_right]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    rw [L.bracket_smul_right, hzero_pair i j, smul_zero]

theorem gauge_dim_ge_three (g : Gauge) : 3 ≤ g.d :=
  metricLieAlg_dim_ge_three g.alg g.nonabelian

def ricciForm {d : ℕ} (L : MetricLieAlg d) (v : Vec d) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (euclInner (L.bracket (eVec i) (eVec j)) v) ^ 2

theorem ricciForm_eq_of_casimir {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    (hcA : HasAdjointCasimir L cA) (v : Vec d) :
    ricciForm L v = (cA / 4) * euclInner v v := by
  unfold ricciForm
  have hterm : ∀ i j : Fin d,
      (euclInner (L.bracket (eVec i) (eVec j)) v) ^ 2 = ((L.adMat (eVec i) *ᵥ v) j) ^ 2 := by
    intro i j
    have had := L.ad_invariant (eVec i) (eVec j) v
    have hej : euclInner (eVec j) (L.bracket (eVec i) v) = L.bracket (eVec i) v j := by
      simp [euclInner, eVec, Pi.single_apply]
    have hneg : euclInner (L.bracket (eVec i) (eVec j)) v = -L.bracket (eVec i) v j := by
      linarith
    have hmv : (L.adMat (eVec i) *ᵥ v) j = L.bracket (eVec i) v j := by

      have hexp : v = ∑ k : Fin d, v k • eVec k := by
        funext k; simp [eVec, Finset.sum_apply, Pi.single_apply]
      have hbr_sum : L.bracket (eVec i) (∑ k : Fin d, v k • eVec k) =
          ∑ k : Fin d, v k • L.bracket (eVec i) (eVec k) := by
        have hgen : ∀ s : Finset (Fin d),
            L.bracket (eVec i) (∑ k ∈ s, v k • eVec k) =
            ∑ k ∈ s, v k • L.bracket (eVec i) (eVec k) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            have h0 := L.bracket_smul_right 0 (eVec i) (0 : Vec d)
            simpa using h0
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, L.bracket_add_right,
              L.bracket_smul_right, ih]
        exact hgen Finset.univ
      conv_rhs => rw [hexp, hbr_sum]
      simp [Matrix.mulVec, dotProduct, MetricLieAlg.adMat, Finset.sum_apply, eVec, mul_comm]
    rw [hneg, hmv, neg_sq]
  simp_rw [hterm]
  have hsum : ∑ i : Fin d, ∑ j : Fin d, ((L.adMat (eVec i) *ᵥ v) j) ^ 2 =
      cA * euclInner v v := by
    have hquad : ∀ i : Fin d,
        ∑ j : Fin d, ((L.adMat (eVec i) *ᵥ v) j) ^ 2 =
        dotProduct v (((L.adMat (eVec i))ᵀ * L.adMat (eVec i)) *ᵥ v) := by
      intro i
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    simp_rw [hquad]
    have hlin : ∑ i : Fin d, dotProduct v (((L.adMat (eVec i))ᵀ * L.adMat (eVec i)) *ᵥ v) =
        dotProduct v ((∑ i : Fin d, (L.adMat (eVec i))ᵀ * L.adMat (eVec i)) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hlin, hcA, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, euclInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

theorem gauge_ricci_pos (g : Gauge) {v : Vec g.d} (hv : v ≠ 0) :
    ricciForm g.alg v = (g.ca / 4) * euclInner v v ∧ 0 < ricciForm g.alg v := by
  have heq := ricciForm_eq_of_casimir g.casimir v
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnorm_pos : 0 < euclInner v v := by
    obtain ⟨i, hi⟩ : ∃ i : Fin g.d, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    unfold euclInner
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg (v k))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact mul_pos (div_pos g.positive (by norm_num)) hnorm_pos

theorem abelian_ricci_zero {d : ℕ} (L : MetricLieAlg d)
    (hab : ∀ x y, L.bracket x y = 0) (v : Vec d) :
    ricciForm L v = 0 := by
  unfold ricciForm
  simp [hab, euclInner]

def lichnerowiczGap (g : Gauge) : ℝ :=
  ((g.d : ℝ) / ((g.d : ℝ) - 1)) * (g.ca / 4)

def afBetaSlope (g : Gauge) : ℝ :=
  11 * g.ca / (48 * Real.pi ^ 2)

def hkCurvatureDrift (g : Gauge) : ℝ :=
  -(g.ca / 32)

theorem gauge_universal_nonabelian_invariants (g : Gauge) :
    3 ≤ g.d ∧
    g.ca / 4 < lichnerowiczGap g ∧
    0 < lichnerowiczGap g ∧
    0 < afBetaSlope g ∧
    hkCurvatureDrift g < 0 := by
  have hd : 3 ≤ g.d := gauge_dim_ge_three g
  have hdR : (3 : ℝ) ≤ (g.d : ℝ) := by exact_mod_cast hd
  have hca : 0 < g.ca := g.positive
  have hratio : 1 < (g.d : ℝ) / ((g.d : ℝ) - 1) := by
    rw [one_lt_div (by linarith)]
    linarith
  have hlich_gt : g.ca / 4 < lichnerowiczGap g := by
    unfold lichnerowiczGap
    nlinarith
  refine ⟨hd, hlich_gt, by linarith, ?_, ?_⟩
  · unfold afBetaSlope; positivity
  · unfold hkCurvatureDrift; linarith

lemma mul_cos_lt_sin_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    θ * Real.cos θ < Real.sin θ := by
  let h : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt h (t * Real.sin t) t := by
    intro t
    have d1 := Real.hasDerivAt_sin t
    have d2 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    convert d1.sub d2 using 1
    ring
  have hmono : StrictMonoOn h (Set.Icc 0 θ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 θ) ?_ ?_
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hpi))
  have hlt := hmono (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  dsimp only [h] at hlt
  simp only [Real.sin_zero, zero_mul, sub_self] at hlt
  linarith

theorem bernoulli_curvature_gt {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    θ / 3 < 1 / θ - Real.cos θ / Real.sin θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  let g : ℝ → ℝ := fun t => (3 - t ^ 2) * Real.sin t - 3 * t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * (Real.sin t - t * Real.cos t)) t := by
    intro t
    have d1 : HasDerivAt (fun s => 3 - s ^ 2) (-2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert (hasDerivAt_const t (3 : ℝ)).sub hp using 1; ring
    have d2 := d1.mul (Real.hasDerivAt_sin t)
    have d3 := ((hasDerivAt_id' t).const_mul (3 : ℝ)).mul (Real.hasDerivAt_cos t)
    convert d2.sub d3 using 1
    ring
  have hmono : StrictMonoOn g (Set.Icc 0 θ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 θ) ?_ ?_
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hpos := mul_cos_lt_sin_Ioo ht.1 (ht.2.trans hpi)
      exact mul_pos ht.1 (by linarith)
  have hgt := hmono (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  dsimp only [g] at hgt
  simp only [Real.sin_zero, mul_zero] at hgt
  rw [show 1 / θ - Real.cos θ / Real.sin θ = (Real.sin θ - θ * Real.cos θ) / (θ * Real.sin θ) by
    field_simp [h0.ne', hsin.ne']]
  rw [div_lt_div_iff₀ (by norm_num) (mul_pos h0 hsin)]
  nlinarith

def su2HK0 (β θ : ℝ) : ℝ :=
  (θ / Real.sin θ) * Real.exp (-(β * θ ^ 2 / 2))

def u1HK0 (β θ : ℝ) : ℝ :=
  Real.exp (-(β * θ ^ 2 / 2))

theorem u1_hk_fixed_line (β θ : ℝ) :
    (u1HK0 β θ) ^ 4 = u1HK0 (4 * β) θ := by
  unfold u1HK0
  rw [← Real.exp_natCast_mul]
  congr 1; push_cast; ring

lemma su2HK0_pos (β : ℝ) {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    0 < su2HK0 β θ := by
  unfold su2HK0
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  positivity

theorem su2_hk_ratio_strictMono (β : ℝ) :
    StrictMonoOn (fun θ => (su2HK0 β θ) ^ 4 / su2HK0 (4 * β - 1) θ) (Set.Ioo 0 Real.pi) := by
  let R : ℝ → ℝ := fun θ => (θ / Real.sin θ) ^ 3 * Real.exp (-(θ ^ 2 / 2))
  have heq : Set.EqOn (fun θ => (su2HK0 β θ) ^ 4 / su2HK0 (4 * β - 1) θ) R (Set.Ioo 0 Real.pi) := by
    intro θ hθ
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have hθ0 : θ ≠ 0 := hθ.1.ne'
    dsimp only [su2HK0, R]
    rw [mul_pow, ← Real.exp_natCast_mul]
    push_cast
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 1
    · field_simp [hsin, hθ0]
    · congr 1; ring
  have hR_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt R (R θ * (3 * (1 / θ - Real.cos θ / Real.sin θ - θ / 3))) θ := by
    intro θ hθ
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have hθ0 : θ ≠ 0 := hθ.1.ne'
    have d_q : HasDerivAt (fun s => s / Real.sin s)
        ((Real.sin θ - θ * Real.cos θ) / (Real.sin θ) ^ 2) θ := by
      have d := (hasDerivAt_id' θ).fun_div (Real.hasDerivAt_sin θ) hsin
      simpa using d
    have d_q3 : HasDerivAt (fun s => (s / Real.sin s) ^ 3)
        (3 * (θ / Real.sin θ) ^ 2 * ((Real.sin θ - θ * Real.cos θ) / (Real.sin θ) ^ 2)) θ := by
      have d := d_q.fun_pow 3
      simpa using d
    have d_exp : HasDerivAt (fun s => Real.exp (-(s ^ 2 / 2)))
        (Real.exp (-(θ ^ 2 / 2)) * (-θ)) θ := by
      have d_arg : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-θ) θ := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * θ) θ := by
          simpa using hasDerivAt_pow 2 θ
        convert (hp.div_const 2).neg using 1; ring
      exact d_arg.exp
    convert d_q3.mul d_exp using 1
    dsimp only [R]
    field_simp [hsin, hθ0]
    ring
  have hR_mono : StrictMonoOn R (Set.Ioo 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi) ?_ ?_
    · exact fun θ hθ => (hR_deriv θ hθ).continuousAt.continuousWithinAt
    · intro θ hθ
      rw [interior_Ioo] at hθ
      rw [(hR_deriv θ hθ).deriv]
      have hR_pos : 0 < R θ := by
        dsimp only [R]
        have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have h1 := hθ.1
        positivity
      have hcurv : 0 < 3 * (1 / θ - Real.cos θ / Real.sin θ - θ / 3) := by
        linarith [bernoulli_curvature_gt hθ.1 hθ.2]
      exact mul_pos hR_pos hcurv
  exact hR_mono.congr heq.symm

theorem chebyshev_strict_anti_Icc {a b : ℝ} (hab : a < b) {w r g : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc a b)) (hw_pos : ∀ t ∈ Set.Icc a b, 0 < w t)
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hr_mono : StrictMonoOn r (Set.Icc a b))
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg_anti : StrictAntiOn g (Set.Icc a b)) :
    (∫ t in a..b, w t * r t * g t) * (∫ t in a..b, w t) <
    (∫ t in a..b, w t * r t) * (∫ t in a..b, w t * g t) := by
  have hab_le : a ≤ b := hab.le

  have hIcc : ∀ f : ℝ → ℝ, ∫ t in a..b, f t = ∫ t in Set.Icc a b, f t := fun f => by
    rw [intervalIntegral.integral_of_le hab_le, MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp_rw [hIcc]
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have : IsFiniteMeasure μ := by
    dsimp only [μ]
    exact ⟨by simp [Real.volume_Icc]⟩
  have hint_w : Integrable w μ := hw_cont.integrableOn_Icc
  have hint_wr : Integrable (fun t => w t * r t) μ := (hw_cont.mul hr_cont).integrableOn_Icc
  have hint_wg : Integrable (fun t => w t * g t) μ := (hw_cont.mul hg_cont).integrableOn_Icc
  have hint_wrg : Integrable (fun t => w t * r t * g t) μ :=
    ((hw_cont.mul hr_cont).mul hg_cont).integrableOn_Icc

  let Φ : ℝ × ℝ → ℝ := fun p => w p.1 * w p.2 * (r p.1 - r p.2) * (g p.2 - g p.1)
  have hΦ_eq : ∀ p : ℝ × ℝ, Φ p =
      (w p.1 * r p.1) * (w p.2 * g p.2) - (w p.1 * r p.1 * g p.1) * w p.2 -
      w p.1 * (w p.2 * r p.2 * g p.2) + (w p.1 * g p.1) * (w p.2 * r p.2) := by
    intro p; dsimp only [Φ]; ring
  have hΦ_int : Integrable Φ (μ.prod μ) := by
    have h1 := hint_wr.mul_prod hint_wg
    have h2 := hint_wrg.mul_prod hint_w
    have h3 := hint_w.mul_prod hint_wrg
    have h4 := hint_wg.mul_prod hint_wr
    refine (((h1.sub h2).sub h3).add h4).congr (Filter.Eventually.of_forall fun p => ?_)
    exact (hΦ_eq p).symm
  have hΦ_eval : ∫ p, Φ p ∂(μ.prod μ) =
      2 * ((∫ t, w t * r t ∂μ) * (∫ t, w t * g t ∂μ) -
        (∫ t, w t * r t * g t ∂μ) * (∫ t, w t ∂μ)) := by
    have h1 := hint_wr.mul_prod hint_wg
    have h2 := hint_wrg.mul_prod hint_w
    have h3 := hint_w.mul_prod hint_wrg
    have h4 := hint_wg.mul_prod hint_wr
    have h12 : Integrable (fun p : ℝ × ℝ =>
        w p.1 * r p.1 * (w p.2 * g p.2) - w p.1 * r p.1 * g p.1 * w p.2) (μ.prod μ) := h1.sub h2
    have h123 : Integrable (fun p : ℝ × ℝ =>
        w p.1 * r p.1 * (w p.2 * g p.2) - w p.1 * r p.1 * g p.1 * w p.2 -
        w p.1 * (w p.2 * r p.2 * g p.2)) (μ.prod μ) := h12.sub h3
    rw [integral_congr_ae (Filter.Eventually.of_forall hΦ_eq),
      integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
      integral_prod_mul (f := fun t => w t * r t) (g := fun t => w t * g t),
      integral_prod_mul (f := fun t => w t * r t * g t) (g := w),
      integral_prod_mul (f := w) (g := fun t => w t * r t * g t),
      integral_prod_mul (f := fun t => w t * g t) (g := fun t => w t * r t)]
    ring

  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  let S : Set (ℝ × ℝ) := Set.Ioo a m ×ˢ Set.Ioo m b
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hΦ_nn_ae : ∀ᵐ p ∂(μ.prod μ), 0 ≤ Φ p := by
    have hmem : ∀ᵐ p ∂(μ.prod μ), p ∈ Set.Icc a b ×ˢ Set.Icc a b := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    dsimp only [Φ]
    have hw1 := (hw_pos p.1 hp1).le
    have hw2 := (hw_pos p.2 hp2).le
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · have hr := hr_mono hp1 hp2 hlt
      have hg := hg_anti hp1 hp2 hlt
      have hprod : 0 ≤ (r p.1 - r p.2) * (g p.2 - g p.1) := by nlinarith
      rw [mul_assoc (w p.1 * w p.2)]
      exact mul_nonneg (mul_nonneg hw1 hw2) hprod
    · simp [heq]
    · have hr := hr_mono hp2 hp1 hgt
      have hg := hg_anti hp2 hp1 hgt
      have hprod : 0 ≤ (r p.1 - r p.2) * (g p.2 - g p.1) := by nlinarith
      rw [mul_assoc (w p.1 * w p.2)]
      exact mul_nonneg (mul_nonneg hw1 hw2) hprod

  let δ : ℝ := (b - a) / 8
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let S' : Set (ℝ × ℝ) := Set.Icc (a + δ) (m - δ) ×ˢ Set.Icc (m + δ) (b - δ)
  have hS'_sub : S' ⊆ Set.Icc a b ×ˢ Set.Icc a b := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hS'_comp : IsCompact S' := isCompact_Icc.prod isCompact_Icc
  have hS'_ne : S'.Nonempty := ⟨(a + δ, m + δ),
    ⟨⟨le_rfl, by dsimp only [m, δ]; linarith⟩, ⟨le_rfl, by dsimp only [m, δ]; linarith⟩⟩⟩
  have hΦ_cont : ContinuousOn Φ S' := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => w p.1) S' :=
      hw_cont.comp continuousOn_fst (fun p hp => (hS'_sub hp).1)
    have h2 : ContinuousOn (fun p : ℝ × ℝ => w p.2) S' :=
      hw_cont.comp continuousOn_snd (fun p hp => (hS'_sub hp).2)
    have h3 : ContinuousOn (fun p : ℝ × ℝ => r p.1) S' :=
      hr_cont.comp continuousOn_fst (fun p hp => (hS'_sub hp).1)
    have h4 : ContinuousOn (fun p : ℝ × ℝ => r p.2) S' :=
      hr_cont.comp continuousOn_snd (fun p hp => (hS'_sub hp).2)
    have h5 : ContinuousOn (fun p : ℝ × ℝ => g p.1) S' :=
      hg_cont.comp continuousOn_fst (fun p hp => (hS'_sub hp).1)
    have h6 : ContinuousOn (fun p : ℝ × ℝ => g p.2) S' :=
      hg_cont.comp continuousOn_snd (fun p hp => (hS'_sub hp).2)
    exact ((h1.mul h2).mul (h3.sub h4)).mul (h6.sub h5)
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hS'_comp.exists_isMinOn hS'_ne hΦ_cont
  have hΦ_p₀_pos : 0 < Φ p₀ := by
    have hp1 : p₀.1 ∈ Set.Icc a b := (hS'_sub hp₀_mem).1
    have hp2 : p₀.2 ∈ Set.Icc a b := (hS'_sub hp₀_mem).2
    have hlt : p₀.1 < p₀.2 := by
      have h1 : p₀.1 ≤ m - δ := hp₀_mem.1.2
      have h2 : m + δ ≤ p₀.2 := hp₀_mem.2.1
      linarith
    have hr := hr_mono hp1 hp2 hlt
    have hg := hg_anti hp1 hp2 hlt
    have hw1 := hw_pos p₀.1 hp1
    have hw2 := hw_pos p₀.2 hp2
    dsimp only [Φ]
    have hprod : 0 < (r p₀.1 - r p₀.2) * (g p₀.2 - g p₀.1) := by nlinarith
    rw [mul_assoc (w p₀.1 * w p₀.2)]
    exact mul_pos (mul_pos hw1 hw2) hprod
  have hμS'_pos : 0 < (μ.prod μ S').toReal := by
    rw [Measure.prod_prod]
    have hsub1 : Set.Icc (a + δ) (m - δ) ⊆ Set.Icc a b := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsub2 : Set.Icc (m + δ) (b - δ) ⊆ Set.Icc a b := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hμ1 : μ (Set.Icc (a + δ) (m - δ)) = ENNReal.ofReal ((m - δ) - (a + δ)) := by
      dsimp only [μ]
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub1, Real.volume_Icc]
    have hμ2 : μ (Set.Icc (m + δ) (b - δ)) = ENNReal.ofReal ((b - δ) - (m + δ)) := by
      dsimp only [μ]
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub2, Real.volume_Icc]
    rw [hμ1, hμ2, ← ENNReal.ofReal_mul (by dsimp only [m, δ]; linarith),
      ENNReal.toReal_ofReal (by dsimp only [m, δ]; nlinarith)]
    dsimp only [m, δ]; nlinarith
  have hΦ_pos : 0 < ∫ p, Φ p ∂(μ.prod μ) := by
    have h1 : ∫ p in S', Φ p ∂(μ.prod μ) ≤ ∫ p, Φ p ∂(μ.prod μ) :=
      setIntegral_le_integral hΦ_int hΦ_nn_ae
    have h2 : Φ p₀ * (μ.prod μ S').toReal ≤ ∫ p in S', Φ p ∂(μ.prod μ) := by
      calc Φ p₀ * (μ.prod μ S').toReal
          = ∫ _ in S', Φ p₀ ∂(μ.prod μ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∫ p in S', Φ p ∂(μ.prod μ) :=
            setIntegral_mono_on (integrableOn_const (by simp)) hΦ_int.integrableOn
              (measurableSet_Icc.prod measurableSet_Icc) fun p hp => hp₀_min hp
    exact lt_of_lt_of_le (mul_pos hΦ_p₀_pos hμS'_pos) (h2.trans h1)
  linarith [hΦ_eval, hΦ_pos]

theorem su2_hk_decimation_mean_cos_lt (β : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi) :
    (∫ θ in a..b, Real.sin θ ^ 2 * (su2HK0 β θ) ^ 4 * Real.cos θ) /
      (∫ θ in a..b, Real.sin θ ^ 2 * (su2HK0 β θ) ^ 4) <
    (∫ θ in a..b, Real.sin θ ^ 2 * su2HK0 (4 * β - 1) θ * Real.cos θ) /
      (∫ θ in a..b, Real.sin θ ^ 2 * su2HK0 (4 * β - 1) θ) := by
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 Real.pi := fun θ hθ => ⟨ha.trans_le hθ.1, hθ.2.trans_lt hb⟩
  let w : ℝ → ℝ := fun θ => Real.sin θ ^ 2 * su2HK0 (4 * β - 1) θ
  let r : ℝ → ℝ := fun θ => (su2HK0 β θ) ^ 4 / su2HK0 (4 * β - 1) θ
  have hw_cont : ContinuousOn w (Set.Icc a b) := by
    unfold w su2HK0
    refine (Real.continuous_sin.continuousOn.pow 2).mul ?_
    refine (continuousOn_id.div Real.continuous_sin.continuousOn ?_).mul ?_
    · intro θ hθ; exact (Real.sin_pos_of_pos_of_lt_pi (hsub hθ).1 (hsub hθ).2).ne'
    · exact (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_id.pow 2)).div_const 2).neg)).continuousOn
  have hw_pos : ∀ θ ∈ Set.Icc a b, 0 < w θ := fun θ hθ =>
    mul_pos (pow_pos (Real.sin_pos_of_pos_of_lt_pi (hsub hθ).1 (hsub hθ).2) 2)
      (su2HK0_pos _ (hsub hθ).1 (hsub hθ).2)
  have hr_cont : ContinuousOn r (Set.Icc a b) := by
    unfold r su2HK0
    have hK : ∀ c : ℝ, ContinuousOn (fun θ => (θ / Real.sin θ) * Real.exp (-(c * θ ^ 2 / 2)))
        (Set.Icc a b) := fun c =>
      (continuousOn_id.div Real.continuous_sin.continuousOn fun θ hθ =>
        (Real.sin_pos_of_pos_of_lt_pi (hsub hθ).1 (hsub hθ).2).ne').mul
        (Real.continuous_exp.comp
          (((continuous_const.mul (continuous_id.pow 2)).div_const 2).neg)).continuousOn
    exact ((hK β).pow 4).div (hK (4 * β - 1)) fun θ hθ =>
      (su2HK0_pos _ (hsub hθ).1 (hsub hθ).2).ne'
  have hr_mono : StrictMonoOn r (Set.Icc a b) :=
    (su2_hk_ratio_strictMono β).mono hsub
  have hg_cont : ContinuousOn Real.cos (Set.Icc a b) := Real.continuous_cos.continuousOn
  have hg_anti : StrictAntiOn Real.cos (Set.Icc a b) :=
    Real.strictAntiOn_cos.mono (fun θ hθ => ⟨(hsub hθ).1.le, (hsub hθ).2.le⟩)
  have hcheb := chebyshev_strict_anti_Icc hab hw_cont hw_pos hr_cont hr_mono hg_cont hg_anti

  have hwr_eq : Set.EqOn (fun θ => w θ * r θ)
      (fun θ => Real.sin θ ^ 2 * (su2HK0 β θ) ^ 4) (Set.uIcc a b) := by
    intro θ hθ
    rw [Set.uIcc_of_le hab.le] at hθ
    dsimp only [w, r]
    have hne : su2HK0 (4 * β - 1) θ ≠ 0 := (su2HK0_pos _ (hsub hθ).1 (hsub hθ).2).ne'
    field_simp [hne]
  have hwrg_eq : Set.EqOn (fun θ => w θ * r θ * Real.cos θ)
      (fun θ => Real.sin θ ^ 2 * (su2HK0 β θ) ^ 4 * Real.cos θ) (Set.uIcc a b) := fun θ hθ => by
    have h := hwr_eq hθ
    dsimp only at h ⊢
    rw [h]
  have h1 := intervalIntegral.integral_congr (μ := volume) hwr_eq
  have h2 := intervalIntegral.integral_congr (μ := volume) hwrg_eq
  rw [h1, h2] at hcheb

  have hpos_int : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc a b) →
      (∀ θ ∈ Set.Icc a b, 0 < f θ) → 0 < ∫ θ in a..b, f θ := by
    intro f hf_c hf_p
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hf_c
    have hlow : f t₀ * (b - a) ≤ ∫ θ in a..b, f θ := by
      have hconst : ∫ _ in a..b, f t₀ = f t₀ * (b - a) := by simp [mul_comm]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
        (hf_c.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable fun θ hθ => ht₀_min hθ
    exact lt_of_lt_of_le (mul_pos (hf_p t₀ ht₀_mem) (by linarith)) hlow
  have hden2 : 0 < ∫ θ in a..b, w θ := hpos_int hw_cont hw_pos
  have hden1 : 0 < ∫ θ in a..b, Real.sin θ ^ 2 * (su2HK0 β θ) ^ 4 := by
    rw [← h1]
    refine hpos_int (hw_cont.mul hr_cont) fun θ hθ => ?_
    have hK_pos : 0 < su2HK0 β θ := su2HK0_pos β (hsub hθ).1 (hsub hθ).2
    have hKp_pos : 0 < su2HK0 (4 * β - 1) θ := su2HK0_pos _ (hsub hθ).1 (hsub hθ).2
    exact mul_pos (hw_pos θ hθ) (div_pos (pow_pos hK_pos 4) hKp_pos)
  rw [div_lt_div_iff₀ hden1 hden2]
  rw [mul_comm (∫ θ in a..b, Real.sin θ ^ 2 * (su2HK0 β θ) ^ 4)] at hcheb
  exact hcheb

theorem curvature_rg_hits_basin_finite_steps {β : ℕ → ℝ} {β_star δ : ℝ}
    (hδ : 0 < δ) (hstep : ∀ k, β_star < β k → β (k + 1) ≤ β k - δ) :
    ∃ N : ℕ, β N ≤ β_star := by
  by_contra hall
  push Not at hall
  have hlin : ∀ k : ℕ, β k ≤ β 0 - (k : ℝ) * δ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hstep k (hall k)
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((β 0 - β_star) / δ)
  have h1 : β 0 - β_star < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  linarith [hlin N, hall N]

lemma integral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, (f x) ^ 2 ∂μ) +
      2 * t * (∫ x, f x * g x ∂μ) + (∫ x, (g x) ^ 2 ∂μ) := by
    intro t
    have hpt : ∀ x, 0 ≤ (t * f x + g x) ^ 2 := fun x => sq_nonneg _
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x) + (g x) ^ 2 := by
      funext x; ring
    have h12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    have hnn : 0 ≤ ∫ x, (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x) + (g x) ^ 2) ∂μ :=
      integral_nonneg fun x => by rw [← congrFun hexp x]; exact hpt x
    rw [integral_add h12 hg2, integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  let A := ∫ x, (f x) ^ 2 ∂μ
  let B := ∫ x, f x * g x ∂μ
  let C := ∫ x, (g x) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * B + C := fun t => by
      have := hquad t; dsimp only [A, B, C] at *; rw [hA0, mul_zero, zero_add] at this; exact this
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hlin (-(|C| + 1) / (2 * B))
      have h2 : 2 * (-(|C| + 1) / (2 * B)) * B = -(|C| + 1) := by field_simp [hne]
      rw [h2] at h1
      linarith [le_abs_self C]
    change B ^ 2 ≤ A * C
    rw [hA0, hB0]; simp
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (-B / A)
    change 0 ≤ (-B / A) ^ 2 * A + 2 * (-B / A) * B + C at hmin
    have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

theorem holder_decimation_4d {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W₁ W₂ W₃ W₄ : Ω → ℝ}
    (h14 : Integrable (fun x => (W₁ x) ^ 4) μ) (h24 : Integrable (fun x => (W₂ x) ^ 4) μ)
    (h34 : Integrable (fun x => (W₃ x) ^ 4) μ) (h44 : Integrable (fun x => (W₄ x) ^ 4) μ)
    (h12 : Integrable (fun x => (W₁ x * W₂ x) ^ 2) μ)
    (h34sq : Integrable (fun x => (W₃ x * W₄ x) ^ 2) μ)
    (h1234 : Integrable (fun x => W₁ x * W₂ x * W₃ x * W₄ x) μ) :
    (∫ x, W₁ x * W₂ x * W₃ x * W₄ x ∂μ) ^ 4 ≤
      (∫ x, (W₁ x) ^ 4 ∂μ) * (∫ x, (W₂ x) ^ 4 ∂μ) *
      (∫ x, (W₃ x) ^ 4 ∂μ) * (∫ x, (W₄ x) ^ 4 ∂μ) := by
  have hcs1 : (∫ x, (W₁ x * W₂ x) * (W₃ x * W₄ x) ∂μ) ^ 2 ≤
      (∫ x, (W₁ x * W₂ x) ^ 2 ∂μ) * (∫ x, (W₃ x * W₄ x) ^ 2 ∂μ) :=
    integral_mul_sq_le h12 h34sq (by
      refine h1234.congr (Filter.Eventually.of_forall fun x => by ring))
  have h12_eq : (fun x => (W₁ x * W₂ x) ^ 2) = fun x => (W₁ x) ^ 2 * (W₂ x) ^ 2 := by
    funext x; ring
  have h34_eq : (fun x => (W₃ x * W₄ x) ^ 2) = fun x => (W₃ x) ^ 2 * (W₄ x) ^ 2 := by
    funext x; ring
  have h14_sq : (fun x => ((W₁ x) ^ 2) ^ 2) = fun x => (W₁ x) ^ 4 := by funext x; ring
  have h24_sq : (fun x => ((W₂ x) ^ 2) ^ 2) = fun x => (W₂ x) ^ 4 := by funext x; ring
  have h34_sq' : (fun x => ((W₃ x) ^ 2) ^ 2) = fun x => (W₃ x) ^ 4 := by funext x; ring
  have h44_sq : (fun x => ((W₄ x) ^ 2) ^ 2) = fun x => (W₄ x) ^ 4 := by funext x; ring
  have hcs2 : (∫ x, (W₁ x * W₂ x) ^ 2 ∂μ) ^ 2 ≤ (∫ x, (W₁ x) ^ 4 ∂μ) * (∫ x, (W₂ x) ^ 4 ∂μ) := by
    rw [h12_eq]
    have h := integral_mul_sq_le (f := fun x => (W₁ x) ^ 2) (g := fun x => (W₂ x) ^ 2)
      (by rwa [h14_sq]) (by rwa [h24_sq]) (by rwa [← h12_eq])
    rwa [h14_sq, h24_sq] at h
  have hcs3 : (∫ x, (W₃ x * W₄ x) ^ 2 ∂μ) ^ 2 ≤ (∫ x, (W₃ x) ^ 4 ∂μ) * (∫ x, (W₄ x) ^ 4 ∂μ) := by
    rw [h34_eq]
    have h := integral_mul_sq_le (f := fun x => (W₃ x) ^ 2) (g := fun x => (W₄ x) ^ 2)
      (by rwa [h34_sq']) (by rwa [h44_sq]) (by rwa [← h34_eq])
    rwa [h34_sq', h44_sq] at h
  have heq_main : (fun x => W₁ x * W₂ x * W₃ x * W₄ x) =
      fun x => (W₁ x * W₂ x) * (W₃ x * W₄ x) := by funext x; ring
  rw [heq_main]
  have hsq12_nn : 0 ≤ (∫ x, (W₁ x * W₂ x) ^ 2 ∂μ) ^ 2 := sq_nonneg _
  have hsq34_nn : 0 ≤ (∫ x, (W₃ x * W₄ x) ^ 2 ∂μ) ^ 2 := sq_nonneg _
  have hI12_nn : 0 ≤ (∫ x, (W₁ x) ^ 4 ∂μ) * (∫ x, (W₂ x) ^ 4 ∂μ) :=
    mul_nonneg (integral_nonneg fun x => by positivity) (integral_nonneg fun x => by positivity)
  calc (∫ x, (W₁ x * W₂ x) * (W₃ x * W₄ x) ∂μ) ^ 4
      = ((∫ x, (W₁ x * W₂ x) * (W₃ x * W₄ x) ∂μ) ^ 2) ^ 2 := by ring
    _ ≤ ((∫ x, (W₁ x * W₂ x) ^ 2 ∂μ) * (∫ x, (W₃ x * W₄ x) ^ 2 ∂μ)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∫ x, (W₁ x * W₂ x) ^ 2 ∂μ) ^ 2 * (∫ x, (W₃ x * W₄ x) ^ 2 ∂μ) ^ 2 := by ring
    _ ≤ ((∫ x, (W₁ x) ^ 4 ∂μ) * (∫ x, (W₂ x) ^ 4 ∂μ)) *
        ((∫ x, (W₃ x) ^ 4 ∂μ) * (∫ x, (W₄ x) ^ 4 ∂μ)) :=
        mul_le_mul hcs2 hcs3 hsq34_nn hI12_nn
    _ = (∫ x, (W₁ x) ^ 4 ∂μ) * (∫ x, (W₂ x) ^ 4 ∂μ) *
        (∫ x, (W₃ x) ^ 4 ∂μ) * (∫ x, (W₄ x) ^ 4 ∂μ) := by ring

theorem holder_decimation_4d_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W₁ W₂ W₃ W₄ : Ω → ℝ}
    (h14 : Integrable (fun x => (W₁ x) ^ 4) μ) (h24 : Integrable (fun x => (W₂ x) ^ 4) μ)
    (h34 : Integrable (fun x => (W₃ x) ^ 4) μ) (h44 : Integrable (fun x => (W₄ x) ^ 4) μ)
    (h12 : Integrable (fun x => (W₁ x * W₂ x) ^ 2) μ)
    (h34sq : Integrable (fun x => (W₃ x * W₄ x) ^ 2) μ)
    (h1234 : Integrable (fun x => W₁ x * W₂ x * W₃ x * W₄ x) μ)
    (hnn : ∀ x, 0 ≤ W₁ x * W₂ x * W₃ x * W₄ x)
    (hsym2 : ∫ x, (W₂ x) ^ 4 ∂μ = ∫ x, (W₁ x) ^ 4 ∂μ)
    (hsym3 : ∫ x, (W₃ x) ^ 4 ∂μ = ∫ x, (W₁ x) ^ 4 ∂μ)
    (hsym4 : ∫ x, (W₄ x) ^ 4 ∂μ = ∫ x, (W₁ x) ^ 4 ∂μ) :
    ∫ x, W₁ x * W₂ x * W₃ x * W₄ x ∂μ ≤ ∫ x, (W₁ x) ^ 4 ∂μ := by
  have h4 := holder_decimation_4d h14 h24 h34 h44 h12 h34sq h1234
  rw [hsym2, hsym3, hsym4] at h4
  have hrhs : (∫ x, (W₁ x) ^ 4 ∂μ) * (∫ x, (W₁ x) ^ 4 ∂μ) *
      (∫ x, (W₁ x) ^ 4 ∂μ) * (∫ x, (W₁ x) ^ 4 ∂μ) = (∫ x, (W₁ x) ^ 4 ∂μ) ^ 4 := by ring
  rw [hrhs] at h4
  have hl_nn : 0 ≤ ∫ x, W₁ x * W₂ x * W₃ x * W₄ x ∂μ := integral_nonneg hnn
  have hr_nn : 0 ≤ ∫ x, (W₁ x) ^ 4 ∂μ := integral_nonneg fun x => by positivity
  by_contra hlt
  push Not at hlt
  have hgt : (∫ x, (W₁ x) ^ 4 ∂μ) ^ 4 < (∫ x, W₁ x * W₂ x * W₃ x * W₄ x ∂μ) ^ 4 :=
    pow_lt_pow_left₀ hlt hr_nn (by decide : 4 ≠ 0)
  linarith

end YMMassGap.ClayTrack
