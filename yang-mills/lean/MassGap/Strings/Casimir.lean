module

public import MassGap.ContinuumTarget.TraceResult
public import MassGap.ContinuumTarget.WordBands
public import MassGap.Vacuum.Detector
public import MassGap.Shared.Target
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Real Filter Topology
open scoped ENNReal
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Vacuum YMMassGap.Final

namespace YMMassGap.Strings

structure CasimirData where
  c2Fund : ℝ
  c2Adj : ℝ
  hc2Fund : 0 < c2Fund
  hc2Adj : 0 < c2Adj

def casimirRatio (G : CasimirData) : ℝ := G.c2Fund / G.c2Adj

theorem casimirRatio_pos (G : CasimirData) : 0 < casimirRatio G :=
  div_pos G.hc2Fund G.hc2Adj

def CasimirData.scaleMetric (G : CasimirData) (lam : ℝ) (hlam : 0 < lam) : CasimirData where
  c2Fund := lam * G.c2Fund
  c2Adj := lam * G.c2Adj
  hc2Fund := mul_pos hlam G.hc2Fund
  hc2Adj := mul_pos hlam G.hc2Adj

def suNCasimir (N : ℕ) (hN : 2 ≤ N) : CasimirData where
  c2Fund := ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))
  c2Adj := (N : ℝ)
  hc2Fund := by
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hnum : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
    have hden : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    exact div_pos hnum hden
  hc2Adj := by
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith

theorem casimirRatio_suN (N : ℕ) (hN : 2 ≤ N) :
    casimirRatio (suNCasimir N hN) = ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  unfold casimirRatio suNCasimir
  dsimp only
  field_simp

def sp2NCasimir (N : ℕ) (hN : 1 ≤ N) : CasimirData where
  c2Fund := (2 * (N : ℝ) + 1) / 4
  c2Adj := (N : ℝ) + 1
  hc2Fund := by
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  hc2Adj := by
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith

theorem casimirRatio_sp2N (N : ℕ) (hN : 1 ≤ N) :
    casimirRatio (sp2NCasimir N hN) = (2 * (N : ℝ) + 1) / (4 * ((N : ℝ) + 1)) := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  unfold casimirRatio sp2NCasimir
  dsimp only
  field_simp

theorem casimirRatio_su2 : casimirRatio (suNCasimir 2 (by omega)) = 3 / 8 := by
  rw [casimirRatio_suN]
  norm_num

theorem casimirRatio_su3 : casimirRatio (suNCasimir 3 (by omega)) = 4 / 9 := by
  rw [casimirRatio_suN]
  norm_num

theorem casimirRatio_sp2_eq_su2 :
    casimirRatio (sp2NCasimir 1 (by omega)) = casimirRatio (suNCasimir 2 (by omega)) := by
  rw [casimirRatio_sp2N, casimirRatio_su2]
  norm_num

def eta (G : CasimirData) (m0 sigmaF : ℝ) : ℝ :=
  (m0 ^ 2 / sigmaF) * casimirRatio G

theorem eta_lie_metric_invariant (G : CasimirData) {lam : ℝ} (hlam : 0 < lam)
    (m0 sigmaF : ℝ) :
    eta (G.scaleMetric lam hlam) m0 sigmaF = eta G m0 sigmaF := by
  unfold eta casimirRatio CasimirData.scaleMetric
  dsimp only
  have hlam' : lam ≠ 0 := hlam.ne'
  have hadj : G.c2Adj ≠ 0 := G.hc2Adj.ne'
  field_simp

theorem eta_physical_scale_invariant (G : CasimirData) {lam : ℝ} (hlam : 0 < lam)
    (m0 sigmaF : ℝ) :
    eta G (m0 / lam) (sigmaF / lam ^ 2) = eta G m0 sigmaF := by
  unfold eta
  have hlam' : lam ≠ 0 := hlam.ne'
  congr 1
  field_simp

theorem su2_su3_casimir_ratio_mul (m2 s2 m3 s3 : ℝ) :
    eta (suNCasimir 2 (by omega)) m2 s2 = eta (suNCasimir 3 (by omega)) m3 s3 ↔
      27 * (m2 ^ 2 / s2) = 32 * (m3 ^ 2 / s3) := by
  unfold eta
  rw [casimirRatio_su2, casimirRatio_su3]
  constructor <;> intro h <;> linarith

theorem su2_su3_casimir_ratio {m2 s2 m3 s3 : ℝ} (_hs2 : 0 < s2) (hs3 : 0 < s3) (hm3 : 0 < m3) :
    eta (suNCasimir 2 (by omega)) m2 s2 = eta (suNCasimir 3 (by omega)) m3 s3 ↔
      (m2 ^ 2 / s2) / (m3 ^ 2 / s3) = 32 / 27 := by
  rw [su2_su3_casimir_ratio_mul]
  have h3 : 0 < m3 ^ 2 / s3 := div_pos (sq_pos_of_pos hm3) hs3
  have h3' : m3 ^ 2 / s3 ≠ 0 := h3.ne'
  rw [div_eq_iff h3']
  constructor <;> intro h <;> linarith

theorem eta_ne_of_separated_bounds {G1 G2 : CasimirData}
    {m1 s1 m2 s2 l1 u1 l2 u2 : ℝ}
    (hl1 : l1 ≤ eta G1 m1 s1) (hu1 : eta G1 m1 s1 ≤ u1)
    (hl2 : l2 ≤ eta G2 m2 s2) (hu2 : eta G2 m2 s2 ≤ u2)
    (hsep : u1 < l2 ∨ u2 < l1) :
    eta G1 m1 s1 ≠ eta G2 m2 s2 := by
  rcases hsep with h | h <;> intro heq <;> linarith

theorem casimir_refutation_of_interval_separation {m2 s2 m3 s3 l2 u2 l3 u3 : ℝ}
    (hl2 : l2 ≤ m2 ^ 2 / s2) (hu2 : m2 ^ 2 / s2 ≤ u2)
    (hl3 : l3 ≤ m3 ^ 2 / s3) (hu3 : m3 ^ 2 / s3 ≤ u3)
    (hsep : 27 * u2 < 32 * l3 ∨ 32 * u3 < 27 * l2) :
    eta (suNCasimir 2 (by omega)) m2 s2 ≠ eta (suNCasimir 3 (by omega)) m3 s3 := by
  intro heq
  have hmul := (su2_su3_casimir_ratio_mul m2 s2 m3 s3).mp heq
  rcases hsep with h | h <;> linarith

theorem two_groups_not_universality :
    ∃ (m σ : ℕ → ℝ),
      (∀ N, 2 ≤ N → 0 < m N ∧ 0 < σ N) ∧
      eta (suNCasimir 2 (by omega)) (m 2) (σ 2) =
        eta (suNCasimir 3 (by omega)) (m 3) (σ 3) ∧
      eta (suNCasimir 4 (by omega)) (m 4) (σ 4) ≠
        eta (suNCasimir 2 (by omega)) (m 2) (σ 2) := by
  refine ⟨fun N => Real.sqrt (8 * (N : ℝ) ^ 2 - 45 * (N : ℝ) + 90), fun _ => 1, ?_, ?_, ?_⟩
  · intro N _
    have hpoly : 0 < 8 * (N : ℝ) ^ 2 - 45 * (N : ℝ) + 90 := by
      nlinarith [sq_nonneg ((N : ℝ) - 45 / 16)]
    exact ⟨Real.sqrt_pos.mpr hpoly, zero_lt_one⟩
  · unfold eta
    rw [casimirRatio_su2, casimirRatio_su3]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  · unfold eta
    rw [casimirRatio_suN 4 (by omega), casimirRatio_su2]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num

def HasAreaUpperBound (W : ℝ → ℝ → ℝ) (c C : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧ ∀ R T : ℝ, 1 ≤ R → 1 ≤ T → |W R T| ≤ C * Real.exp (-c * R * T)

def HasSharpStringTension (W : ℝ → ℝ → ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧
  (∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop, 0 < W p.1 p.2) ∧
  Tendsto (fun p : ℝ × ℝ => -Real.log |W p.1 p.2| / (p.1 * p.2)) (atTop ×ˢ atTop) (𝓝 σ)

theorem stringTension_unique {W : ℝ → ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (h₁ : HasSharpStringTension W σ₁) (h₂ : HasSharpStringTension W σ₂) :
    σ₁ = σ₂ :=
  tendsto_nhds_unique h₁.2.2 h₂.2.2

private lemma tendsto_prod_mul_atTop :
    Tendsto (fun p : ℝ × ℝ => p.1 * p.2) (atTop ×ˢ atTop) atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [(eventually_ge_atTop (max 1 b)).prod_mk (eventually_ge_atTop (1 : ℝ))] with p hp
  have h1 : max 1 b ≤ p.1 := hp.1
  have h2 : 1 ≤ p.2 := hp.2
  have hb : b ≤ p.1 := (le_max_right 1 b).trans h1
  have hp1 : 0 ≤ p.1 := zero_le_one.trans ((le_max_left 1 b).trans h1)
  nlinarith

theorem stringTension_ge_of_area_upper_bound {W : ℝ → ℝ → ℝ} {σ c C : ℝ}
    (hσ : HasSharpStringTension W σ) (hb : HasAreaUpperBound W c C) :
    c ≤ σ := by
  have hlim_lower :
      Tendsto (fun p : ℝ × ℝ => c - Real.log C / (p.1 * p.2)) (atTop ×ˢ atTop) (𝓝 c) := by
    have hdiv : Tendsto (fun p : ℝ × ℝ => Real.log C / (p.1 * p.2)) (atTop ×ˢ atTop) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_prod_mul_atTop
    simpa using tendsto_const_nhds.sub hdiv
  refine le_of_tendsto_of_tendsto hlim_lower hσ.2.2 ?_
  filter_upwards [hσ.2.1,
    (eventually_ge_atTop (1 : ℝ)).prod_mk (eventually_ge_atTop (1 : ℝ))] with p hpos hge
  have hR : 1 ≤ p.1 := hge.1
  have hT : 1 ≤ p.2 := hge.2
  have hRT : 0 < p.1 * p.2 := by positivity
  have habs_pos : 0 < |W p.1 p.2| := abs_pos.mpr hpos.ne'
  have hbound : |W p.1 p.2| ≤ C * Real.exp (-c * p.1 * p.2) := hb.2.2 p.1 p.2 hR hT
  have hlog : Real.log |W p.1 p.2| ≤ Real.log C + (-c * p.1 * p.2) := by
    calc Real.log |W p.1 p.2|
        ≤ Real.log (C * Real.exp (-c * p.1 * p.2)) := Real.log_le_log habs_pos hbound
      _ = Real.log C + (-c * p.1 * p.2) := by
          rw [Real.log_mul hb.2.1.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [sub_le_iff_le_add]
  have hdiv_le : c ≤ (-Real.log |W p.1 p.2| + Real.log C) / (p.1 * p.2) := by
    rw [le_div_iff₀ hRT]
    linarith
  simpa only [add_div] using hdiv_le

theorem area_bound_not_sharp {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    let W : ℝ → ℝ → ℝ := fun R T => Real.exp (-(c + δ) * R * T)
    HasAreaUpperBound W c 1 ∧ HasSharpStringTension W (c + δ) ∧ c < c + δ := by
  intro W
  refine ⟨⟨hc, zero_lt_one, ?_⟩, ⟨by linarith, ?_, ?_⟩, by linarith⟩
  · intro R T hR hT
    rw [abs_of_pos (Real.exp_pos _), one_mul]
    have hRT : 0 < R * T := by positivity
    exact Real.exp_le_exp.mpr (by nlinarith)
  · exact Eventually.of_forall fun _ => Real.exp_pos _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).prod_mk (eventually_ge_atTop (1 : ℝ))] with p hp
    have hRT : p.1 * p.2 ≠ 0 := (mul_pos (lt_of_lt_of_le zero_lt_one hp.1)
      (lt_of_lt_of_le zero_lt_one hp.2)).ne'
    dsimp only [W]
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    rw [show -(-(c + δ) * p.1 * p.2) = (c + δ) * (p.1 * p.2) by ring,
      mul_div_cancel_right₀ _ hRT]

theorem area_bound_no_limit {c : ℝ} (hc : 0 < c) :
    let W : ℝ → ℝ → ℝ :=
      fun R T => Real.exp (-c * R * T * (2 + Real.sin (Real.log (1 + R * T))))
    HasAreaUpperBound W c 1 ∧ ¬ ∃ σ : ℝ, HasSharpStringTension W σ := by
  intro W
  refine ⟨⟨hc, zero_lt_one, ?_⟩, ?_⟩
  · intro R T hR hT
    rw [abs_of_pos (Real.exp_pos _), one_mul]
    have hsin : -1 ≤ Real.sin (Real.log (1 + R * T)) := Real.neg_one_le_sin _
    have hRT : 0 ≤ R * T := by positivity
    have hcRT : 0 ≤ c * (R * T) := mul_nonneg hc.le hRT
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rintro ⟨σ, hσ⟩
    let a : ℕ → ℝ := fun n =>
      Real.sqrt (Real.exp (Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) - 1)
    let b : ℕ → ℝ := fun n =>
      Real.sqrt (Real.exp (-(Real.pi / 2) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) - 1)
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have ha_pos : ∀ n : ℕ, 0 < Real.exp (Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) - 1 := by
      intro n
      have harg : (0 : ℝ) < Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by positivity
      linarith [Real.one_lt_exp_iff.mpr harg]
    have hb_pos : ∀ n : ℕ,
        0 < Real.exp (-(Real.pi / 2) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) - 1 := by
      intro n
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have harg : (0 : ℝ) < -(Real.pi / 2) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by nlinarith
      linarith [Real.one_lt_exp_iff.mpr harg]
    have hnat_atTop : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact h1.atTop_mul_const (by positivity)
    have ha_atTop : Tendsto a atTop atTop := by
      have h1 : Tendsto (fun n : ℕ =>
          Real.exp (Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) - 1) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ _ hnat_atTop)).atTop_add
          tendsto_const_nhds
      exact Real.tendsto_sqrt_atTop.comp h1
    have hb_atTop : Tendsto b atTop atTop := by
      have h1 : Tendsto (fun n : ℕ =>
          Real.exp (-(Real.pi / 2) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) - 1) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ _ hnat_atTop)).atTop_add
          tendsto_const_nhds
      exact Real.tendsto_sqrt_atTop.comp h1
    have hlim_a := hσ.2.2.comp (ha_atTop.prodMk ha_atTop)
    have hlim_b := hσ.2.2.comp (hb_atTop.prodMk hb_atTop)
    have hval_a : ∀ n : ℕ,
        ((fun p : ℝ × ℝ => -Real.log |W p.1 p.2| / (p.1 * p.2)) ∘ fun n => (a n, a n)) n = 3 * c := by
      intro n
      simp only [Function.comp_apply]
      have han : 0 < a n := Real.sqrt_pos.mpr (ha_pos n)
      have hmul : a n * a n = Real.exp (Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) - 1 := by
        simpa only [sq] using Real.sq_sqrt (ha_pos n).le
      have h1add : 1 + a n * a n = Real.exp (Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
        linarith
      have hsin : Real.sin (Real.log (1 + a n * a n)) = 1 := by
        rw [h1add, Real.log_exp, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      have hprod : a n * a n ≠ 0 := (mul_pos han han).ne'
      dsimp only [W]
      rw [abs_of_pos (Real.exp_pos _), Real.log_exp, hsin]
      rw [show -(-c * a n * a n * (2 + 1)) = (3 * c) * (a n * a n) by ring,
        mul_div_cancel_right₀ _ hprod]
    have hval_b : ∀ n : ℕ,
        ((fun p : ℝ × ℝ => -Real.log |W p.1 p.2| / (p.1 * p.2)) ∘ fun n => (b n, b n)) n = c := by
      intro n
      simp only [Function.comp_apply]
      have hbn : 0 < b n := Real.sqrt_pos.mpr (hb_pos n)
      have hmul : b n * b n =
          Real.exp (-(Real.pi / 2) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) - 1 := by
        simpa only [sq] using Real.sq_sqrt (hb_pos n).le
      have h1add : 1 + b n * b n =
          Real.exp (-(Real.pi / 2) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
        linarith
      have hsin : Real.sin (Real.log (1 + b n * b n)) = -1 := by
        rw [h1add, Real.log_exp, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
      have hprod : b n * b n ≠ 0 := (mul_pos hbn hbn).ne'
      dsimp only [W]
      rw [abs_of_pos (Real.exp_pos _), Real.log_exp, hsin]
      rw [show -(-c * b n * b n * (2 + -1)) = c * (b n * b n) by ring,
        mul_div_cancel_right₀ _ hprod]
    have h3c : 3 * c = σ := tendsto_nhds_unique tendsto_const_nhds (hlim_a.congr hval_a)
    have hcσ : c = σ := tendsto_nhds_unique tendsto_const_nhds (hlim_b.congr hval_b)
    linarith

theorem area_bound_superlinear {c : ℝ} (hc : 0 < c) :
    let W : ℝ → ℝ → ℝ := fun R T => Real.exp (-c * (R * T) ^ 2)
    HasAreaUpperBound W c 1 ∧
    Tendsto (fun p : ℝ × ℝ => -Real.log |W p.1 p.2| / (p.1 * p.2)) (atTop ×ˢ atTop) atTop ∧
    ¬ ∃ σ : ℝ, HasSharpStringTension W σ := by
  intro W
  have hdiv :
      Tendsto (fun p : ℝ × ℝ => -Real.log |W p.1 p.2| / (p.1 * p.2)) (atTop ×ˢ atTop) atTop := by
    refine (tendsto_prod_mul_atTop.const_mul_atTop hc).congr' ?_
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).prod_mk (eventually_ge_atTop (1 : ℝ))] with p hp
    have hRT : p.1 * p.2 ≠ 0 := (mul_pos (lt_of_lt_of_le zero_lt_one hp.1)
      (lt_of_lt_of_le zero_lt_one hp.2)).ne'
    dsimp only [W]
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    rw [show -(-c * (p.1 * p.2) ^ 2) = (c * (p.1 * p.2)) * (p.1 * p.2) by ring,
      mul_div_cancel_right₀ _ hRT]
  refine ⟨⟨hc, zero_lt_one, ?_⟩, hdiv, ?_⟩
  · intro R T hR hT
    rw [abs_of_pos (Real.exp_pos _), one_mul]
    have hRT1 : 1 ≤ R * T := by nlinarith
    have hsq : R * T ≤ (R * T) ^ 2 := by nlinarith
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rintro ⟨σ, hσ⟩
    exact not_tendsto_nhds_of_tendsto_atTop hdiv σ hσ.2.2

theorem stress_trace_adjoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : Gauge} {S : Sector H} {F : Fields g S} (T : Stress F) (f : Test) :
    ∃ f_star : Test, (∀ x, f_star x = star (f x)) ∧
      ∀ v w : F.D, inner ℂ (v : H) (T.trace f w : H) = inner ℂ (T.trace f_star v : H) (w : H) := by
  obtain ⟨f_star, hf_star, _⟩ := F.adjoint (T.B 0 0) f
  refine ⟨f_star, hf_star, fun v w => ?_⟩
  have hadj_i : ∀ i : Index,
      inner ℂ (v : H) (F.Φ (T.B i i) f w : H) = inner ℂ (F.Φ (T.B i i) f_star v : H) (w : H) := by
    intro i
    obtain ⟨fi, hfi, hi⟩ := F.adjoint (T.B i i) f
    have hfeq : fi = f_star := by
      ext x
      rw [hfi, hf_star]
    rw [← hfeq]
    exact hi v w
  unfold Stress.trace
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
    inner_sum, sum_inner, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hadj_i i]

theorem stress_connected_eq_inner_center {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : Gauge} {S : Sector H} {F : Fields g S} (T : Stress F)
    {f h f_star : Test}
    (hadj : ∀ v w : F.D,
      inner ℂ (v : H) (T.trace f w : H) = inner ℂ (T.trace f_star v : H) (w : H)) :
    T.connected f h =
      inner ℂ (S.center (T.trace f_star F.vacuum : H)) (S.center (T.trace h F.vacuum : H)) := by
  let u : H := (T.trace f_star F.vacuum : H)
  let w : H := (T.trace h F.vacuum : H)
  have h1 : inner ℂ (S.center u) (S.center w) = inner ℂ u (S.center w) := by
    rw [Sector.center, inner_sub_left, inner_smul_left, S.centered w, mul_zero, sub_zero]
  have h2 : inner ℂ u (S.center w) = inner ℂ u w - inner ℂ S.Ω w * inner ℂ u S.Ω := by
    rw [Sector.center, inner_sub_right, inner_smul_right]
  have huw : inner ℂ u w = inner ℂ S.Ω (T.trace f (T.trace h F.vacuum) : H) :=
    (hadj F.vacuum (T.trace h F.vacuum)).symm
  have huΩ : inner ℂ u S.Ω = inner ℂ S.Ω (T.trace f F.vacuum : H) :=
    (hadj F.vacuum F.vacuum).symm
  rw [h1, h2, huw, huΩ]
  unfold Stress.connected
  dsimp only [w]
  ring

theorem exists_nonzero_centered_trace {g : Gauge} {R : Reference g} (Q : Theory R) :
    ∃ h : Test, Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H) ≠ 0 := by
  obtain ⟨f, h, hconn⟩ := Q.stress.nonzero_trace Q.trace_law
  obtain ⟨f_star, _, hadj⟩ := stress_trace_adjoint Q.stress f
  refine ⟨h, fun hz => hconn ?_⟩
  rw [stress_connected_eq_inner_center Q.stress hadj, hz, inner_zero_right]

def scalarTraceEdges {g : Gauge} {R : Reference g} (Q : Theory R) : Set ℝ :=
  { e | ∃ (h : Test) (hx : Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H) ≠ 0),
      (Vacuum.detector Q.sector hx).edge = e }

def scalarTraceEdge {g : Gauge} {R : Reference g} (Q : Theory R) : ℝ :=
  sInf (scalarTraceEdges Q)

theorem scalarTraceEdges_nonempty {g : Gauge} {R : Reference g} (Q : Theory R) :
    (scalarTraceEdges Q).Nonempty := by
  obtain ⟨h, hx⟩ := exists_nonzero_centered_trace Q
  exact ⟨(Vacuum.detector Q.sector hx).edge, h, hx, rfl⟩

theorem scalarTraceEdges_bddBelow {g : Gauge} {R : Reference g} (Q : Theory R) :
    BddBelow (scalarTraceEdges Q) := by
  refine ⟨0, ?_⟩
  rintro e ⟨h, hx, rfl⟩
  exact (Vacuum.detector Q.sector hx).nonneg

theorem scalarTraceEdge_nonneg {g : Gauge} {R : Reference g} (Q : Theory R) :
    0 ≤ scalarTraceEdge Q :=
  le_csInf (scalarTraceEdges_nonempty Q) fun _ ⟨_, hx, he⟩ => he ▸ (Vacuum.detector Q.sector hx).nonneg

theorem scalarTraceEdge_le_detector {g : Gauge} {R : Reference g} (Q : Theory R)
    {h : Test} (hx : Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H) ≠ 0) :
    scalarTraceEdge Q ≤ (Vacuum.detector Q.sector hx).edge :=
  csInf_le (scalarTraceEdges_bddBelow Q) ⟨h, hx, rfl⟩

theorem global_mass_le_scalar_trace_edge {g : Gauge} {R : Reference g} (Q : Theory R) {m : ℝ}
    (hm : Final.AtMass Q m) :
    m ≤ scalarTraceEdge Q := by
  have hgap : Q.sector.HasGap m := Q.sector.gap_iff_open.mpr ⟨hm.1, hm.2.1⟩
  refine le_csInf (scalarTraceEdges_nonempty Q) ?_
  rintro e ⟨h, hx, rfl⟩
  exact le_csSup (Vacuum.bounded Q.sector hx)
    (hgap.2 _ (Q.sector.centered (Q.stress.trace h Q.fields.vacuum : Q.H)))

def HasIsolatedScalarPole (μ : Measure ℝ) (m₀ : ℝ) : Prop :=
  0 < m₀ ∧ 0 < μ {m₀} ∧ (∃ ε : ℝ, 0 < ε ∧ μ (Ioo m₀ (m₀ + ε)) = 0) ∧ μ (Iio m₀) = 0

theorem isolatedScalarPole_unique {μ : Measure ℝ} {m₁ m₂ : ℝ}
    (h₁ : HasIsolatedScalarPole μ m₁) (h₂ : HasIsolatedScalarPole μ m₂) :
    m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : ({m₁} : Set ℝ) ⊆ Iio m₂ := singleton_subset_iff.mpr hlt
    have hzero : μ {m₁} = 0 := measure_mono_null hsub h₂.2.2.2
    exact h₁.2.1.ne' hzero
  · have hsub : ({m₂} : Set ℝ) ⊆ Iio m₁ := singleton_subset_iff.mpr hgt
    have hzero : μ {m₂} = 0 := measure_mono_null hsub h₁.2.2.2
    exact h₂.2.1.ne' hzero

private lemma withDensity_singleton_zero (f : ℝ → ℝ≥0∞) (E : ℝ) :
    (volume.withDensity f) {E} = 0 := by
  rw [withDensity_apply _ (measurableSet_singleton E)]
  simp

def continuousThresholdSpectrum (m₀ α c : ℝ) (hm₀ : 0 < m₀) (hα : 0 < α) (hc : 0 < c) :
    Bending.Spectrum where
  μ := volume.withDensity fun E =>
    ENNReal.ofReal ((Ici m₀).indicator (fun x => c * Real.exp (-α * (x - m₀))) E)
  edge := m₀
  cut := 0
  cut_nonneg := le_rfl
  nonneg := hm₀.le
  lower := by
    rw [ae_iff]
    have hset : {E : ℝ | ¬ m₀ ≤ E} = Iio m₀ := by
      ext E
      simp
    rw [hset, withDensity_apply _ measurableSet_Iio]
    refine (setLIntegral_eq_zero measurableSet_Iio ?_).trans rfl
    intro E hE
    have hnot : E ∉ Ici m₀ := not_le.mpr hE
    simp [Set.indicator_of_notMem hnot]
  thick := by
    intro B hB
    have hsub : Icc m₀ B ⊆ Iic B := fun _ hx => hx.2
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [withDensity_apply _ measurableSet_Icc]
    let δ : ℝ := c * Real.exp (-α * (B - m₀))
    have hδ : 0 < δ := mul_pos hc (Real.exp_pos _)
    have hvol : 0 < volume (Icc m₀ B) := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hB)
    have hlow : ENNReal.ofReal δ * volume (Icc m₀ B) ≤
        ∫⁻ E in Icc m₀ B,
          ENNReal.ofReal ((Ici m₀).indicator (fun x => c * Real.exp (-α * (x - m₀))) E) ∂volume := by
      calc ENNReal.ofReal δ * volume (Icc m₀ B)
          = ∫⁻ _E in Icc m₀ B, ENNReal.ofReal δ ∂volume := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ E in Icc m₀ B,
              ENNReal.ofReal ((Ici m₀).indicator (fun x => c * Real.exp (-α * (x - m₀))) E)
                ∂volume := by
              refine setLIntegral_mono' measurableSet_Icc fun E hE => ?_
              rw [Set.indicator_of_mem hE.1]
              refine ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith [hE.2])) hc.le
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hvol.ne') hlow
  finite := by
    intro t ht
    let g : ℝ → ℝ := (Ici m₀).indicator (fun x => c * Real.exp (-α * (x - m₀)))
    have hg_meas : Measurable g :=
      (measurable_const.mul ((measurable_const.mul (measurable_id.sub measurable_const)).exp)).indicator
        measurableSet_Ici
    have hmeas_enn : Measurable (fun E => ENNReal.ofReal (g E)) :=
      ENNReal.measurable_ofReal.comp hg_meas
    have hnn : ∀ E, 0 ≤ g E := fun E =>
      Set.indicator_nonneg (fun _ _ => (mul_pos hc (Real.exp_pos _)).le) E
    change Integrable (fun E => Real.exp (-t * E))
      (volume.withDensity (fun E => ENNReal.ofReal (g E)))
    rw [integrable_withDensity_iff hmeas_enn
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hsimp : (fun E => Real.exp (-t * E) * (ENNReal.ofReal (g E)).toReal) =
        (Ici m₀).indicator (fun E => (c * Real.exp (α * m₀)) * Real.exp (-(t + α) * E)) := by
      ext E
      rw [ENNReal.toReal_ofReal (hnn E)]
      by_cases hE : E ∈ Ici m₀
      · simp only [g, Set.indicator_of_mem hE]
        calc Real.exp (-t * E) * (c * Real.exp (-α * (E - m₀)))
            = c * (Real.exp (-t * E) * Real.exp (-α * (E - m₀))) := by ring
          _ = c * Real.exp (-t * E + -α * (E - m₀)) := by rw [← Real.exp_add]
          _ = c * Real.exp (α * m₀ + -(t + α) * E) := by congr 2; ring
          _ = c * (Real.exp (α * m₀) * Real.exp (-(t + α) * E)) := by rw [Real.exp_add]
          _ = (c * Real.exp (α * m₀)) * Real.exp (-(t + α) * E) := by ring
      · simp [g, Set.indicator_of_notMem hE]
    rw [hsimp, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (a := -(t + α)) (by linarith) m₀).const_mul _

theorem continuous_threshold_no_particle_pole {m₀ α c : ℝ}
    (hm₀ : 0 < m₀) (hα : 0 < α) (hc : 0 < c) :
    let S := continuousThresholdSpectrum m₀ α c hm₀ hα hc
    S.edge = m₀ ∧ S.Excited ∧ (∀ E : ℝ, S.μ {E} = 0) ∧
      ¬ ∃ m : ℝ, HasIsolatedScalarPole S.μ m := by
  intro S
  refine ⟨rfl, ?_, fun E => withDensity_singleton_zero _ E, ?_⟩
  · filter_upwards [S.lower] with E hE using lt_of_lt_of_le hm₀ hE
  · rintro ⟨m, hm⟩
    have hz : S.μ {m} = 0 := withDensity_singleton_zero _ m
    exact hm.2.1.ne' hz

def spectralMoment (ρ : Measure ℝ) (k : ℤ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s ^ k ∂ρ

theorem spectralMoment_zero_pos_of_neg_pos {ρ : Measure ℝ}
    (hint0 : IntegrableOn (fun s : ℝ => s ^ (0 : ℤ)) (Ioi 0) ρ)
    (hneg : 0 < spectralMoment ρ (-1)) :
    0 < spectralMoment ρ 0 := by
  have hnonneg : 0 ≤ spectralMoment ρ 0 := by
    unfold spectralMoment
    exact setIntegral_nonneg measurableSet_Ioi fun _ _ => by simp
  refine lt_of_le_of_ne hnonneg ?_
  intro hz
  have hzero_eq : ∫ s in Ioi (0 : ℝ), (1 : ℝ) ∂ρ = 0 := by
    simpa [spectralMoment] using hz.symm
  have hμ_fin : ρ (Ioi (0 : ℝ)) < ⊤ := by
    simpa using hint0
  have hμ_zero : ρ (Ioi (0 : ℝ)) = 0 := by
    rw [setIntegral_const, smul_eq_mul, mul_one] at hzero_eq
    exact (measureReal_eq_zero_iff hμ_fin.ne).mp hzero_eq
  have hneg_zero : spectralMoment ρ (-1) = 0 := by
    unfold spectralMoment
    rw [Measure.restrict_eq_zero.mpr hμ_zero, integral_zero_measure]
  linarith

theorem moment_lower_bounds {ρ : Measure ℝ} {m₀ : ℝ}
    (hsupp : ∀ᵐ s ∂ρ.restrict (Ioi 0), m₀ ^ 2 ≤ s)
    (hint_neg : IntegrableOn (fun s : ℝ => s ^ (-1 : ℤ)) (Ioi 0) ρ)
    (hint_zero : IntegrableOn (fun s : ℝ => s ^ (0 : ℤ)) (Ioi 0) ρ)
    (hint_one : IntegrableOn (fun s : ℝ => s ^ (1 : ℤ)) (Ioi 0) ρ)
    (hMneg_pos : 0 < spectralMoment ρ (-1)) :
    m₀ ^ 2 ≤ spectralMoment ρ 0 / spectralMoment ρ (-1) ∧
    spectralMoment ρ 0 / spectralMoment ρ (-1) ≤ spectralMoment ρ 1 / spectralMoment ρ 0 := by
  have hM0_pos : 0 < spectralMoment ρ 0 :=
    spectralMoment_zero_pos_of_neg_pos hint_zero hMneg_pos
  have hpos_ae : ∀ᵐ s ∂ρ.restrict (Ioi 0), (0 : ℝ) < s :=
    ae_restrict_mem measurableSet_Ioi
  constructor
  · rw [le_div_iff₀ hMneg_pos]
    unfold spectralMoment
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_neg.const_mul (m₀ ^ 2)) hint_zero ?_
    filter_upwards [hpos_ae, hsupp] with s hs hms
    simp only [zpow_neg_one, zpow_zero]
    rw [← div_eq_mul_inv, div_le_one hs]
    exact hms
  · rw [div_le_div_iff₀ hMneg_pos hM0_pos]
    let t : ℝ := spectralMoment ρ 0 / spectralMoment ρ (-1)
    have h1_int : Integrable (fun s : ℝ => t ^ 2 * s ^ (-1 : ℤ)) (ρ.restrict (Ioi 0)) :=
      hint_neg.const_mul (t ^ 2)
    have h2_int : Integrable (fun s : ℝ => 2 * t * s ^ (0 : ℤ)) (ρ.restrict (Ioi 0)) :=
      hint_zero.const_mul (2 * t)
    have hsub_int : Integrable (fun s : ℝ => t ^ 2 * s ^ (-1 : ℤ) - 2 * t * s ^ (0 : ℤ))
        (ρ.restrict (Ioi 0)) := h1_int.sub h2_int
    have hnonneg : 0 ≤ ∫ s, (t ^ 2 * s ^ (-1 : ℤ) - 2 * t * s ^ (0 : ℤ) + s ^ (1 : ℤ))
        ∂ρ.restrict (Ioi 0) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpos_ae] with s hs
      have hsq : t ^ 2 * s ^ (-1 : ℤ) - 2 * t * s ^ (0 : ℤ) + s ^ (1 : ℤ) =
          (t - s) ^ 2 / s := by
        simp only [zpow_neg_one, zpow_zero, zpow_one]
        field_simp [hs.ne']
        ring
      rw [hsq]
      exact div_nonneg (sq_nonneg _) hs.le
    rw [integral_add hsub_int hint_one, integral_sub h1_int h2_int,
      integral_const_mul, integral_const_mul] at hnonneg
    change 0 ≤ t ^ 2 * spectralMoment ρ (-1) - 2 * t * spectralMoment ρ 0 +
      spectralMoment ρ 1 at hnonneg
    have hkey : 0 ≤ spectralMoment ρ 1 - spectralMoment ρ 0 ^ 2 / spectralMoment ρ (-1) := by
      have heq : t ^ 2 * spectralMoment ρ (-1) - 2 * t * spectralMoment ρ 0 + spectralMoment ρ 1 =
          spectralMoment ρ 1 - spectralMoment ρ 0 ^ 2 / spectralMoment ρ (-1) := by
        dsimp only [t]
        field_simp [hMneg_pos.ne']
        ring
      linarith
    have hkey' : spectralMoment ρ 0 ^ 2 / spectralMoment ρ (-1) ≤ spectralMoment ρ 1 := by
      linarith
    have hfinal := (div_le_iff₀ hMneg_pos).mp hkey'
    nlinarith

theorem moment_lower_bound_eq_iff {ρ : Measure ℝ} {m₀ : ℝ}
    (hsupp : ∀ᵐ s ∂ρ.restrict (Ioi 0), m₀ ^ 2 ≤ s)
    (hint_neg : IntegrableOn (fun s : ℝ => s ^ (-1 : ℤ)) (Ioi 0) ρ)
    (hint_zero : IntegrableOn (fun s : ℝ => s ^ (0 : ℤ)) (Ioi 0) ρ)
    (hMneg_pos : 0 < spectralMoment ρ (-1)) :
    m₀ ^ 2 = spectralMoment ρ 0 / spectralMoment ρ (-1) ↔
      ∀ᵐ s ∂ρ.restrict (Ioi 0), s = m₀ ^ 2 := by
  have hpos_ae : ∀ᵐ s ∂ρ.restrict (Ioi 0), (0 : ℝ) < s :=
    ae_restrict_mem measurableSet_Ioi
  have hdiff_int :
      Integrable (fun s : ℝ => s ^ (0 : ℤ) - m₀ ^ 2 * s ^ (-1 : ℤ)) (ρ.restrict (Ioi 0)) :=
    hint_zero.sub (hint_neg.const_mul (m₀ ^ 2))
  have hdiff_nn : 0 ≤ᵐ[ρ.restrict (Ioi 0)]
      fun s : ℝ => s ^ (0 : ℤ) - m₀ ^ 2 * s ^ (-1 : ℤ) := by
    filter_upwards [hpos_ae, hsupp] with s hs hms
    simp only [Pi.zero_apply, zpow_zero, zpow_neg_one, sub_nonneg]
    rw [← div_eq_mul_inv, div_le_one hs]
    exact hms
  have hval : ∫ s, (s ^ (0 : ℤ) - m₀ ^ 2 * s ^ (-1 : ℤ)) ∂ρ.restrict (Ioi 0) =
      spectralMoment ρ 0 - m₀ ^ 2 * spectralMoment ρ (-1) := by
    rw [integral_sub hint_zero (hint_neg.const_mul _), integral_const_mul]
    rfl
  constructor
  · intro heq
    have hz : ∫ s, (s ^ (0 : ℤ) - m₀ ^ 2 * s ^ (-1 : ℤ)) ∂ρ.restrict (Ioi 0) = 0 := by
      rw [hval, heq, div_mul_cancel₀ _ hMneg_pos.ne', sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hz
    filter_upwards [hpos_ae, hae] with s hs h0
    simp only [Pi.zero_apply, zpow_zero, zpow_neg_one, sub_eq_zero] at h0
    have hmul : s = m₀ ^ 2 := by
      have := congrArg (fun x => x * s) h0
      rw [one_mul, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one] at this
      exact this
    exact hmul
  · intro hae
    have hz : ∫ s, (s ^ (0 : ℤ) - m₀ ^ 2 * s ^ (-1 : ℤ)) ∂ρ.restrict (Ioi 0) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hpos_ae, hae] with s hs hsm
      simp only [Pi.zero_apply, zpow_zero, zpow_neg_one, hsm]
      rw [mul_inv_cancel₀ (hsm ▸ hs.ne'), sub_self]
    rw [hval, sub_eq_zero] at hz
    rw [eq_div_iff hMneg_pos.ne']
    exact hz.symm

theorem moment_cauchy_schwarz_eq_iff {ρ : Measure ℝ}
    (hint_neg : IntegrableOn (fun s : ℝ => s ^ (-1 : ℤ)) (Ioi 0) ρ)
    (hint_zero : IntegrableOn (fun s : ℝ => s ^ (0 : ℤ)) (Ioi 0) ρ)
    (hint_one : IntegrableOn (fun s : ℝ => s ^ (1 : ℤ)) (Ioi 0) ρ)
    (hMneg_pos : 0 < spectralMoment ρ (-1)) :
    spectralMoment ρ 0 / spectralMoment ρ (-1) = spectralMoment ρ 1 / spectralMoment ρ 0 ↔
      ∀ᵐ s ∂ρ.restrict (Ioi 0), s = spectralMoment ρ 0 / spectralMoment ρ (-1) := by
  have hM0_pos : 0 < spectralMoment ρ 0 :=
    spectralMoment_zero_pos_of_neg_pos hint_zero hMneg_pos
  have hpos_ae : ∀ᵐ s ∂ρ.restrict (Ioi 0), (0 : ℝ) < s :=
    ae_restrict_mem measurableSet_Ioi
  let t : ℝ := spectralMoment ρ 0 / spectralMoment ρ (-1)
  let q : ℝ → ℝ := fun s => t ^ 2 * s ^ (-1 : ℤ) - 2 * t * s ^ (0 : ℤ) + s ^ (1 : ℤ)
  have h1_int : Integrable (fun s : ℝ => t ^ 2 * s ^ (-1 : ℤ)) (ρ.restrict (Ioi 0)) :=
    hint_neg.const_mul (t ^ 2)
  have h2_int : Integrable (fun s : ℝ => 2 * t * s ^ (0 : ℤ)) (ρ.restrict (Ioi 0)) :=
    hint_zero.const_mul (2 * t)
  have hsub_int : Integrable (fun s : ℝ => t ^ 2 * s ^ (-1 : ℤ) - 2 * t * s ^ (0 : ℤ))
      (ρ.restrict (Ioi 0)) := h1_int.sub h2_int
  have hq_int : Integrable q (ρ.restrict (Ioi 0)) := hsub_int.add hint_one
  have hq_nn : 0 ≤ᵐ[ρ.restrict (Ioi 0)] q := by
    filter_upwards [hpos_ae] with s hs
    have hsq : q s = (t - s) ^ 2 / s := by
      dsimp only [q]
      simp only [zpow_neg_one, zpow_zero, zpow_one]
      field_simp [hs.ne']
      ring
    simp only [Pi.zero_apply]
    rw [hsq]
    exact div_nonneg (sq_nonneg _) hs.le
  have hq_val : ∫ s, q s ∂ρ.restrict (Ioi 0) =
      spectralMoment ρ 1 - spectralMoment ρ 0 ^ 2 / spectralMoment ρ (-1) := by
    dsimp only [q]
    rw [integral_add hsub_int hint_one, integral_sub h1_int h2_int,
      integral_const_mul, integral_const_mul]
    change t ^ 2 * spectralMoment ρ (-1) - 2 * t * spectralMoment ρ 0 + spectralMoment ρ 1 = _
    dsimp only [t]
    field_simp [hMneg_pos.ne']
    ring
  constructor
  · intro heq
    have hz : ∫ s, q s ∂ρ.restrict (Ioi 0) = 0 := by
      rw [hq_val, sub_eq_zero]
      have h1 := (div_eq_div_iff hMneg_pos.ne' hM0_pos.ne').mp heq
      rw [eq_div_iff hMneg_pos.ne']
      nlinarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hq_nn hq_int).mp hz
    filter_upwards [hpos_ae, hae] with s hs h0
    have hsq : (t - s) ^ 2 / s = 0 := by
      have : q s = (t - s) ^ 2 / s := by
        dsimp only [q]
        simp only [zpow_neg_one, zpow_zero, zpow_one]
        field_simp [hs.ne']
        ring
      rw [← this]
      exact h0
    have hts : t - s = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hsq).resolve_right hs.ne')
    linarith
  · intro hae
    have hz : ∫ s, q s ∂ρ.restrict (Ioi 0) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hpos_ae, hae] with s hs hst
      have : q s = (t - s) ^ 2 / s := by
        dsimp only [q]
        simp only [zpow_neg_one, zpow_zero, zpow_one]
        field_simp [hs.ne']
        ring
      simp only [Pi.zero_apply]
      rw [this, hst, sub_self, zero_pow two_ne_zero, zero_div]
    rw [hq_val, sub_eq_zero] at hz
    rw [div_eq_div_iff hMneg_pos.ne' hM0_pos.ne']
    have h1 := (eq_div_iff hMneg_pos.ne').mp hz
    nlinarith

private lemma dirac_restrict_Ioi_of_pos {s : ℝ} (hs : 0 < s) :
    (Measure.dirac s).restrict (Ioi (0 : ℝ)) = Measure.dirac s := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter measurableSet_Ioi),
    Measure.dirac_apply' _ hA]
  by_cases h : s ∈ A
  · simp [h, hs]
  · simp [h]

private lemma setIntegral_two_dirac {w₁ w₂ s₁ s₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (f : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), f s ∂(ENNReal.ofReal w₁ • Measure.dirac s₁ +
      ENNReal.ofReal w₂ • Measure.dirac s₂) = w₁ * f s₁ + w₂ * f s₂ := by
  have hres :
      (ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂).restrict
        (Ioi (0 : ℝ)) =
      ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂ := by
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      dirac_restrict_Ioi_of_pos hs₁, dirac_restrict_Ioi_of_pos hs₂]
  rw [hres]
  have hi1 : Integrable f (ENNReal.ofReal w₁ • Measure.dirac s₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal w₂ • Measure.dirac s₂) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]
  simp [smul_eq_mul]

theorem two_peak_matches_three_moments_any_low_mass {Mneg M0 M1 s₁ : ℝ}
    (hMneg : 0 < Mneg) (hM0 : 0 < M0) (_hM1 : 0 < M1) (hgap : M0 ^ 2 < Mneg * M1)
    (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < M0 / Mneg) :
    ∃ (w₁ w₂ s₂ : ℝ),
      0 < w₁ ∧ 0 < w₂ ∧ M0 / Mneg < s₂ ∧ s₁ < s₂ ∧
      let ρ : Measure ℝ :=
        ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂
      HasIsolatedScalarPole ρ s₁ ∧
      spectralMoment ρ (-1) = Mneg ∧
      spectralMoment ρ 0 = M0 ∧
      spectralMoment ρ 1 = M1 := by
  have hden : 0 < M0 - s₁ * Mneg := by
    have := (lt_div_iff₀ hMneg).mp hs₁_lt
    linarith
  let s₂ : ℝ := (M1 - s₁ * M0) / (M0 - s₁ * Mneg)
  have hs₂_gt : M0 / Mneg < s₂ := by
    dsimp only [s₂]
    rw [div_lt_div_iff₀ hMneg hden]
    nlinarith
  have hs₁_lt_s₂ : s₁ < s₂ := hs₁_lt.trans hs₂_gt
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans hs₁_lt_s₂
  have hsdiff : 0 < s₂ - s₁ := sub_pos.mpr hs₁_lt_s₂
  have hnum2 : 0 < M1 - s₁ * M0 := by
    have h1 : s₁ * Mneg < M0 := (lt_div_iff₀ hMneg).mp hs₁_lt
    have h2 : s₁ * M0 * Mneg < M0 ^ 2 := by nlinarith
    have h3 : s₁ * M0 * Mneg < Mneg * M1 := h2.trans hgap
    nlinarith
  have hnum1 : 0 < s₂ * M0 - M1 := by
    have heq : s₂ * M0 - M1 = s₁ * (Mneg * M1 - M0 ^ 2) / (M0 - s₁ * Mneg) := by
      dsimp only [s₂]
      field_simp [hden.ne']
      ring
    rw [heq]
    exact div_pos (mul_pos hs₁_pos (sub_pos.mpr hgap)) hden
  let w₁ : ℝ := (s₂ * M0 - M1) / (s₂ - s₁)
  let w₂ : ℝ := (M1 - s₁ * M0) / (s₂ - s₁)
  have hw₁ : 0 < w₁ := div_pos hnum1 hsdiff
  have hw₂ : 0 < w₂ := div_pos hnum2 hsdiff
  refine ⟨w₁, w₂, s₂, hw₁, hw₂, hs₂_gt, hs₁_lt_s₂, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨hs₁_pos, ?_, ⟨s₂ - s₁, hsdiff, ?_⟩, ?_⟩
    · simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton s₁), Set.indicator_of_mem (mem_singleton s₁)]
      exact lt_of_lt_of_le (by simpa using ENNReal.ofReal_pos.mpr hw₁) le_self_add
    · simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Ioo]
      simp
    · simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Iio]
      have h1 : s₁ ∉ Iio s₁ := fun h => h.ne rfl
      have h2 : s₂ ∉ Iio s₁ := fun h => hs₁_lt_s₂.not_gt h
      simp [h1, h2]
  ·
    unfold spectralMoment
    rw [setIntegral_two_dirac hw₁.le hw₂.le hs₁_pos hs₂_pos]
    simp only [zpow_neg_one]
    have hs₂_eq : s₂ * (M0 - s₁ * Mneg) = M1 - s₁ * M0 := div_mul_cancel₀ _ hden.ne'
    have hsum : w₁ * s₁⁻¹ + w₂ * s₂⁻¹ = Mneg := by
      dsimp only [w₁, w₂]
      have hkey : (s₂ * M0 - M1) * s₂ + (M1 - s₁ * M0) * s₁ =
          Mneg * (s₂ - s₁) * s₁ * s₂ := by
        nlinarith [hs₂_eq]
      field_simp [hsdiff.ne', hs₁_pos.ne', hs₂_pos.ne']
      linarith
    exact hsum
  ·
    unfold spectralMoment
    rw [setIntegral_two_dirac hw₁.le hw₂.le hs₁_pos hs₂_pos]
    simp only [zpow_zero, mul_one]
    dsimp only [w₁, w₂]
    field_simp [hsdiff.ne']
    ring
  ·
    unfold spectralMoment
    rw [setIntegral_two_dirac hw₁.le hw₂.le hs₁_pos hs₂_pos]
    simp only [zpow_one]
    dsimp only [w₁, w₂]
    field_simp [hsdiff.ne']
    ring

theorem two_peak_violates_casimir_ratio
    {Mneg2 M02 M12 Mneg3 M03 M13 σ r : ℝ}
    (hMneg2 : 0 < Mneg2) (hM02 : 0 < M02) (hM12 : 0 < M12) (hgap2 : M02 ^ 2 < Mneg2 * M12)
    (hMneg3 : 0 < Mneg3) (hM03 : 0 < M03) (hM13 : 0 < M13) (hgap3 : M03 ^ 2 < Mneg3 * M13)
    (hσ : 0 < σ)
    (_hcas : (M02 / Mneg2) / (M03 / Mneg3) = 32 / 27)
    (hr : 0 < r) (hr_ne : r ≠ 32 / 27) :
    ∃ (ρ2 ρ3 : Measure ℝ) (s₁2 s₁3 : ℝ),
      0 < s₁2 ∧ 0 < s₁3 ∧
      HasIsolatedScalarPole ρ2 s₁2 ∧ HasIsolatedScalarPole ρ3 s₁3 ∧
      spectralMoment ρ2 (-1) = Mneg2 ∧ spectralMoment ρ2 0 = M02 ∧ spectralMoment ρ2 1 = M12 ∧
      spectralMoment ρ3 (-1) = Mneg3 ∧ spectralMoment ρ3 0 = M03 ∧ spectralMoment ρ3 1 = M13 ∧
      s₁2 / s₁3 = r ∧
      eta (suNCasimir 2 (by omega)) (Real.sqrt s₁2) σ ≠
        eta (suNCasimir 3 (by omega)) (Real.sqrt s₁3) σ := by
  let a2 : ℝ := M02 / Mneg2
  let a3 : ℝ := M03 / Mneg3
  have ha2 : 0 < a2 := div_pos hM02 hMneg2
  have ha3 : 0 < a3 := div_pos hM03 hMneg3
  let s₁3 : ℝ := min (a3 / 2) (a2 / (2 * r))
  let s₁2 : ℝ := r * s₁3
  have hs₁3_pos : 0 < s₁3 := lt_min (half_pos ha3) (div_pos ha2 (by positivity))
  have hs₁3_lt : s₁3 < a3 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha3)
  have hs₁2_pos : 0 < s₁2 := mul_pos hr hs₁3_pos
  have hs₁2_lt : s₁2 < a2 := by
    have hle : s₁3 ≤ a2 / (2 * r) := min_le_right _ _
    have hmul : r * s₁3 ≤ r * (a2 / (2 * r)) := mul_le_mul_of_nonneg_left hle hr.le
    have hsimp : r * (a2 / (2 * r)) = a2 / 2 := by field_simp [hr.ne']
    linarith [half_lt_self ha2]
  obtain ⟨w₁2, w₂2, s₂2, _, _, _, _, hpole2, hm2_neg, hm2_0, hm2_1⟩ :=
    two_peak_matches_three_moments_any_low_mass hMneg2 hM02 hM12 hgap2 hs₁2_pos hs₁2_lt
  obtain ⟨w₁3, w₂3, s₂3, _, _, _, _, hpole3, hm3_neg, hm3_0, hm3_1⟩ :=
    two_peak_matches_three_moments_any_low_mass hMneg3 hM03 hM13 hgap3 hs₁3_pos hs₁3_lt
  refine ⟨ENNReal.ofReal w₁2 • Measure.dirac s₁2 + ENNReal.ofReal w₂2 • Measure.dirac s₂2,
    ENNReal.ofReal w₁3 • Measure.dirac s₁3 + ENNReal.ofReal w₂3 • Measure.dirac s₂3,
    s₁2, s₁3, hs₁2_pos, hs₁3_pos, hpole2, hpole3,
    hm2_neg, hm2_0, hm2_1, hm3_neg, hm3_0, hm3_1, ?_, ?_⟩
  · dsimp only [s₁2]
    exact mul_div_cancel_right₀ r hs₁3_pos.ne'
  · intro heq
    have hrat := (su2_su3_casimir_ratio hσ hσ (Real.sqrt_pos.mpr hs₁3_pos)).mp heq
    rw [Real.sq_sqrt hs₁2_pos.le, Real.sq_sqrt hs₁3_pos.le] at hrat
    have hsimp : (s₁2 / σ) / (s₁3 / σ) = r := by
      dsimp only [s₁2]
      field_simp [hσ.ne', hs₁3_pos.ne']
    exact hr_ne (hsimp.symm.trans hrat)

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(r * t))) (Ioi (0 : ℝ)) := by
  have hgam : Integrable ((Ioi (0 : ℝ)).indicator (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)))
      volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent ha)
  have hcomp :
      Integrable (fun t : ℝ =>
        (Ioi (0 : ℝ)).indicator (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (r * t)) volume :=
    hgam.comp_mul_left' hr.ne'
  have hscaled := hcomp.const_mul ((r ^ (a - 1))⁻¹)
  have hEq :
      (fun t : ℝ => (r ^ (a - 1))⁻¹ *
        (Ioi (0 : ℝ)).indicator (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (r * t)) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ => t ^ (a - 1) * Real.exp (-(r * t))) := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht0 : 0 < t := ht
      have hrt : r * t ∈ Ioi (0 : ℝ) := mul_pos hr ht0
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hrt, Real.mul_rpow hr.le ht0.le]
      have hrpow : r ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      field_simp [hrpow]
    · have hrt : r * t ∉ Ioi (0 : ℝ) := fun h => ht (pos_of_mul_pos_right h hr.le)
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hrt, mul_zero]
  rw [hEq, integrable_indicator_iff measurableSet_Ioi] at hscaled
  exact hscaled

private lemma indicator_Ioi_shift (s₀ : ℝ) (f : ℝ → ℝ) :
    (fun s : ℝ => (Ioi (0 : ℝ)).indicator f (s - s₀)) =
      (Ioi s₀).indicator (fun s => f (s - s₀)) := by
  ext s
  by_cases hs : s ∈ Ioi s₀
  · have hs' : s - s₀ ∈ Ioi (0 : ℝ) := sub_pos.mpr hs
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
  · have hs' : s - s₀ ∉ Ioi (0 : ℝ) := fun h => hs (sub_pos.mp h)
    rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']

theorem continuum_matches_moments_any_edge {Mneg M0 s₀ : ℝ}
    (hMneg : 0 < Mneg) (_hM0 : 0 < M0) (hs₀_nn : 0 ≤ s₀) (hs₀_lt : s₀ < M0 / Mneg) :
    ∃ ρ : Measure ℝ,
      (∀ s : ℝ, ρ {s} = 0) ∧
      (¬ ∃ m : ℝ, HasIsolatedScalarPole ρ m) ∧
      ρ (Iic s₀) = 0 ∧
      (∀ ε : ℝ, 0 < ε → 0 < ρ (Ioo s₀ (s₀ + ε))) ∧
      IntegrableOn (fun s : ℝ => s ^ (-1 : ℤ)) (Ioi 0) ρ ∧
      IntegrableOn (fun s : ℝ => s ^ (0 : ℤ)) (Ioi 0) ρ ∧
      spectralMoment ρ (-1) = Mneg ∧
      spectralMoment ρ 0 = M0 := by
  have hgap : 0 < M0 / Mneg - s₀ := sub_pos.mpr hs₀_lt
  let α : ℝ := 1 / (M0 / Mneg - s₀)
  let A : ℝ := Mneg * α
  have hα : 0 < α := div_pos one_pos hgap
  have hA : 0 < A := mul_pos hMneg hα
  let g : ℝ → ℝ := (Ioi s₀).indicator (fun s => A * s * Real.exp (-α * (s - s₀)))
  have hg_meas : Measurable g :=
    ((measurable_const.mul measurable_id).mul
      ((measurable_const.mul (measurable_id.sub measurable_const)).exp)).indicator
        measurableSet_Ioi
  have hmeas_enn : Measurable (fun s => ENNReal.ofReal (g s)) :=
    ENNReal.measurable_ofReal.comp hg_meas
  have hg_nn : ∀ s, 0 ≤ g s := fun s =>
    Set.indicator_nonneg (fun x hx => by
      have hx0 : 0 < x := lt_of_le_of_lt hs₀_nn hx
      positivity) s
  let ρ : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (g s))

  have hint_e0 : IntegrableOn (fun s : ℝ => Real.exp (-(α * (s - s₀)))) (Ioi s₀) := by
    have h0 : Integrable ((Ioi (0 : ℝ)).indicator (fun t : ℝ => Real.exp (-(α * t)))) volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      simpa [Real.rpow_zero] using integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hα
    have h1 := h0.comp_sub_right s₀
    rw [indicator_Ioi_shift, integrable_indicator_iff measurableSet_Ioi] at h1
    exact h1
  have hint_e1 : IntegrableOn (fun s : ℝ => (s - s₀) * Real.exp (-(α * (s - s₀)))) (Ioi s₀) := by
    have h0 : Integrable
        ((Ioi (0 : ℝ)).indicator (fun t : ℝ => t * Real.exp (-(α * t)))) volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      have hgam := integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (by norm_num) hα
      simpa [show (2 : ℝ) - 1 = (1 : ℝ) by norm_num, Real.rpow_one] using hgam
    have h1 := h0.comp_sub_right s₀
    rw [indicator_Ioi_shift, integrable_indicator_iff measurableSet_Ioi] at h1
    exact h1
  have hval_e0 : ∫ s in Ioi s₀, Real.exp (-(α * (s - s₀))) = 1 / α := by
    rw [← integral_indicator measurableSet_Ioi,
      ← indicator_Ioi_shift s₀ (fun t => Real.exp (-(α * t))),
      integral_sub_right_eq_self, integral_indicator measurableSet_Ioi]
    have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) zero_lt_one hα
    simpa [Real.rpow_zero, Real.Gamma_one] using hgam
  have hval_e1 : ∫ s in Ioi s₀, (s - s₀) * Real.exp (-(α * (s - s₀))) = 1 / α ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi,
      ← indicator_Ioi_shift s₀ (fun t => t * Real.exp (-(α * t))),
      integral_sub_right_eq_self, integral_indicator measurableSet_Ioi]
    have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (by norm_num) hα
    have hg2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      simp
    have h1 : (2 : ℝ) - 1 = (1 : ℝ) := by norm_num
    have h2 : (1 / α) ^ (2 : ℝ) = (1 / α) ^ (2 : ℕ) := Real.rpow_two (1 / α)
    have hgam' : ∫ t : ℝ in Ioi 0, t * Real.exp (-(α * t)) = (1 / α) ^ (2 : ℕ) := by
      simpa only [h1, Real.rpow_one, hg2, mul_one, h2] using hgam
    simpa [div_pow] using hgam'
  have hsub_s₀ : Ioi s₀ ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hs₀_nn

  have hint_neg : IntegrableOn (fun s : ℝ => s ^ (-1 : ℤ)) (Ioi 0) ρ := by
    rw [IntegrableOn, restrict_withDensity measurableSet_Ioi,
      integrable_withDensity_iff hmeas_enn
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun s : ℝ => s ^ (-1 : ℤ) * (ENNReal.ofReal (g s)).toReal) =
        (Ioi s₀).indicator (fun s => A * Real.exp (-(α * (s - s₀)))) := by
      ext s
      rw [ENNReal.toReal_ofReal (hg_nn s)]
      by_cases hs : s ∈ Ioi s₀
      · have hspos : 0 < s := lt_of_le_of_lt hs₀_nn hs
        simp only [g, Set.indicator_of_mem hs, zpow_neg_one, neg_mul]
        field_simp [hspos.ne']
      · simp [g, Set.indicator_of_notMem hs]
    change Integrable (fun s : ℝ => s ^ (-1 : ℤ) * (ENNReal.ofReal (g s)).toReal)
      (volume.restrict (Ioi 0))
    rw [heq]
    have hfull : Integrable ((Ioi s₀).indicator (fun s => A * Real.exp (-(α * (s - s₀))))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (hint_e0.const_mul A)
    exact hfull.integrableOn
  have hint_zero : IntegrableOn (fun s : ℝ => s ^ (0 : ℤ)) (Ioi 0) ρ := by
    rw [IntegrableOn, restrict_withDensity measurableSet_Ioi,
      integrable_withDensity_iff hmeas_enn
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun s : ℝ => s ^ (0 : ℤ) * (ENNReal.ofReal (g s)).toReal) =
        (Ioi s₀).indicator (fun s =>
          A * (s₀ * Real.exp (-(α * (s - s₀))) + (s - s₀) * Real.exp (-(α * (s - s₀))))) := by
      ext s
      rw [ENNReal.toReal_ofReal (hg_nn s)]
      by_cases hs : s ∈ Ioi s₀
      · simp only [g, Set.indicator_of_mem hs, zpow_zero, one_mul, neg_mul]
        ring
      · simp [g, Set.indicator_of_notMem hs]
    change Integrable (fun s : ℝ => s ^ (0 : ℤ) * (ENNReal.ofReal (g s)).toReal)
      (volume.restrict (Ioi 0))
    rw [heq]
    have hfull : Integrable ((Ioi s₀).indicator (fun s =>
        A * (s₀ * Real.exp (-(α * (s - s₀))) + (s - s₀) * Real.exp (-(α * (s - s₀)))))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr
        (((hint_e0.const_mul s₀).add hint_e1).const_mul A)
    exact hfull.integrableOn
  refine ⟨ρ, fun s => withDensity_singleton_zero _ s, ?_, ?_, ?_, hint_neg, hint_zero, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    exact hm.2.1.ne' (withDensity_singleton_zero _ m)
  · rw [withDensity_apply _ measurableSet_Iic]
    refine (setLIntegral_eq_zero measurableSet_Iic ?_).trans rfl
    intro s hs
    have hnot : s ∉ Ioi s₀ := not_lt.mpr hs
    simp [g, Set.indicator_of_notMem hnot]
  · intro ε hε
    let a' : ℝ := s₀ + ε / 4
    let b' : ℝ := s₀ + 3 * ε / 4
    have hsub' : Icc a' b' ⊆ Ioo s₀ (s₀ + ε) := fun x hx => by
      dsimp only [a', b'] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub')
    rw [withDensity_apply _ measurableSet_Icc]
    let δ : ℝ := A * a' * Real.exp (-α * (b' - s₀))
    have ha'_pos : 0 < a' := by dsimp only [a']; linarith
    have hδ : 0 < δ := by positivity
    have hvol : 0 < volume (Icc a' b') := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by dsimp only [a', b']; linarith)
    have hlow : ENNReal.ofReal δ * volume (Icc a' b') ≤
        ∫⁻ s in Icc a' b', ENNReal.ofReal (g s) ∂volume := by
      calc ENNReal.ofReal δ * volume (Icc a' b')
          = ∫⁻ _s in Icc a' b', ENNReal.ofReal δ ∂volume := by rw [setLIntegral_const]
        _ ≤ ∫⁻ s in Icc a' b', ENNReal.ofReal (g s) ∂volume := by
            refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
            have hs_gt : s ∈ Ioi s₀ := (hsub' hs).1
            have hs_pos : 0 < s := lt_of_le_of_lt hs₀_nn hs_gt
            rw [show g s = A * s * Real.exp (-α * (s - s₀)) from Set.indicator_of_mem hs_gt _]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : A * a' ≤ A * s := mul_le_mul_of_nonneg_left hs.1 hA.le
            have h2 : Real.exp (-α * (b' - s₀)) ≤ Real.exp (-α * (s - s₀)) :=
              Real.exp_le_exp.mpr (by nlinarith [hs.2])
            exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hvol.ne') hlow
  ·
    unfold spectralMoment
    dsimp only [ρ]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_enn
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
    have hcongr :
        ∫ s in Ioi (0 : ℝ), (ENNReal.ofReal (g s)).toReal • s ^ (-1 : ℤ) =
        ∫ s in Ioi s₀, A * Real.exp (-(α * (s - s₀))) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1
      ext s
      by_cases hs : s ∈ Ioi s₀
      · have hs0 : s ∈ Ioi (0 : ℝ) := hsub_s₀ hs
        rw [Set.indicator_of_mem hs0, Set.indicator_of_mem hs, ENNReal.toReal_ofReal (hg_nn s)]
        simp only [g, Set.indicator_of_mem hs, smul_eq_mul, zpow_neg_one, neg_mul]
        field_simp [hs0.ne']
      · rw [Set.indicator_of_notMem hs]
        by_cases hs0 : s ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hs0, ENNReal.toReal_ofReal (hg_nn s)]
          simp [g, Set.indicator_of_notMem hs]
        · rw [Set.indicator_of_notMem hs0]
    rw [hcongr, integral_const_mul, hval_e0]
    dsimp only [A]
    field_simp [hα.ne']
  ·
    unfold spectralMoment
    dsimp only [ρ]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_enn
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
    have hcongr :
        ∫ s in Ioi (0 : ℝ), (ENNReal.ofReal (g s)).toReal • s ^ (0 : ℤ) =
        ∫ s in Ioi s₀,
          A * (s₀ * Real.exp (-(α * (s - s₀))) + (s - s₀) * Real.exp (-(α * (s - s₀)))) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1
      ext s
      by_cases hs : s ∈ Ioi s₀
      · have hs0 : s ∈ Ioi (0 : ℝ) := hsub_s₀ hs
        rw [Set.indicator_of_mem hs0, Set.indicator_of_mem hs, ENNReal.toReal_ofReal (hg_nn s)]
        simp only [g, Set.indicator_of_mem hs, smul_eq_mul, zpow_zero, mul_one, neg_mul]
        ring
      · rw [Set.indicator_of_notMem hs]
        by_cases hs0 : s ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hs0, ENNReal.toReal_ofReal (hg_nn s)]
          simp [g, Set.indicator_of_notMem hs]
        · rw [Set.indicator_of_notMem hs0]
    rw [hcongr, integral_const_mul, integral_add (hint_e0.const_mul s₀) hint_e1,
      integral_const_mul, hval_e0, hval_e1]
    have hinvα : 1 / α = M0 / Mneg - s₀ := by
      dsimp only [α]
      rw [one_div_one_div]
    calc A * (s₀ * (1 / α) + 1 / α ^ 2)
        = (A / α) * (s₀ + 1 / α) := by field_simp [hα.ne']
      _ = Mneg * (s₀ + (M0 / Mneg - s₀)) := by
          rw [hinvα]
          dsimp only [A]
          rw [mul_div_cancel_right₀ Mneg hα.ne']
      _ = M0 := by
          rw [add_sub_cancel, mul_div_cancel₀ M0 hMneg.ne']

theorem gapless_continuum_matches_moments {Mneg M0 M1 : ℝ}
    (hMneg : 0 < Mneg) (hM0 : 0 < M0) (_hM1 : 0 < M1) (hgap : M0 ^ 2 < Mneg * M1) :
    ∃ ρ : Measure ℝ,
      (∀ s : ℝ, ρ {s} = 0) ∧
      (¬ ∃ m : ℝ, HasIsolatedScalarPole ρ m) ∧
      ρ (Iic 0) = 0 ∧
      (∀ ε : ℝ, 0 < ε → 0 < ρ (Ioo 0 ε)) ∧
      IntegrableOn (fun s : ℝ => s ^ (-1 : ℤ)) (Ioi 0) ρ ∧
      IntegrableOn (fun s : ℝ => s ^ (0 : ℤ)) (Ioi 0) ρ ∧
      IntegrableOn (fun s : ℝ => s ^ (1 : ℤ)) (Ioi 0) ρ ∧
      spectralMoment ρ (-1) = Mneg ∧
      spectralMoment ρ 0 = M0 ∧
      spectralMoment ρ 1 = M1 := by
  let r : ℝ := (Mneg * M1) / M0 ^ 2
  have hr_gt : 1 < r := (one_lt_div (sq_pos_of_pos hM0)).mpr hgap
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr_gt
  let p : ℝ := 1 / (r - 1)
  have hp : 0 < p := div_pos one_pos hr_sub
  let α : ℝ := p * Mneg / M0
  have hα : 0 < α := div_pos (mul_pos hp hMneg) hM0
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  let c : ℝ := Mneg * α ^ p / Real.Gamma p
  have hc : 0 < c := div_pos (mul_pos hMneg (Real.rpow_pos_of_pos hα p)) hGp
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun s => c * s ^ p * Real.exp (-(α * s)))
  have hg_meas : Measurable g :=
    ((measurable_const.mul (measurable_id.pow_const p)).mul
      ((measurable_const.mul measurable_id).neg.exp)).indicator measurableSet_Ioi
  have hmeas_enn : Measurable (fun s => ENNReal.ofReal (g s)) :=
    ENNReal.measurable_ofReal.comp hg_meas
  have hg_nn : ∀ s, 0 ≤ g s := fun s =>
    Set.indicator_nonneg (fun x hx => by
      have hx0 : 0 < x := hx
      positivity) s
  let ρ : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (g s))

  have hmoment_int : ∀ k : ℤ, 0 < p + (k : ℝ) + 1 →
      IntegrableOn (fun s : ℝ => s ^ k) (Ioi 0) ρ ∧
      spectralMoment ρ k = c * ((1 / α) ^ (p + (k : ℝ) + 1) * Real.Gamma (p + (k : ℝ) + 1)) := by
    intro k hk
    have hfun_eq : ∀ s ∈ Ioi (0 : ℝ),
        s ^ k * (ENNReal.ofReal (g s)).toReal =
          c * (s ^ (p + (k : ℝ) + 1 - 1) * Real.exp (-(α * s))) := by
      intro s hs
      rw [ENNReal.toReal_ofReal (hg_nn s)]
      simp only [g, Set.indicator_of_mem hs]
      have hs0 : 0 < s := hs
      rw [← Real.rpow_intCast s k, show p + (k : ℝ) + 1 - 1 = p + (k : ℝ) by ring,
        Real.rpow_add hs0]
      ring
    have hint_core :
        IntegrableOn (fun s : ℝ => c * (s ^ (p + (k : ℝ) + 1 - 1) * Real.exp (-(α * s))))
          (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi hk hα).const_mul c
    constructor
    · rw [IntegrableOn, restrict_withDensity measurableSet_Ioi,
        integrable_withDensity_iff hmeas_enn
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine hint_core.congr_fun (fun s hs => (hfun_eq s hs).symm) measurableSet_Ioi
    · unfold spectralMoment
      dsimp only [ρ]
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_enn
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
      have hcongr :
          ∫ s in Ioi (0 : ℝ), (ENNReal.ofReal (g s)).toReal • s ^ k =
          ∫ s in Ioi (0 : ℝ), c * (s ^ (p + (k : ℝ) + 1 - 1) * Real.exp (-(α * s))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        rw [smul_eq_mul, mul_comm]
        exact hfun_eq s hs
      rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hk hα]
  have hm_neg := hmoment_int (-1) (by push_cast; linarith)
  have hm_zero := hmoment_int 0 (by push_cast; linarith)
  have hm_one := hmoment_int 1 (by push_cast; linarith)
  refine ⟨ρ, fun s => withDensity_singleton_zero _ s, ?_, ?_, ?_,
    hm_neg.1, hm_zero.1, hm_one.1, ?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    exact hm.2.1.ne' (withDensity_singleton_zero _ m)
  · rw [withDensity_apply _ measurableSet_Iic]
    refine (setLIntegral_eq_zero measurableSet_Iic ?_).trans rfl
    intro s hs
    have hnot : s ∉ Ioi (0 : ℝ) := not_lt.mpr hs
    simp [g, Set.indicator_of_notMem hnot]
  · intro ε hε
    let a' : ℝ := ε / 4
    let b' : ℝ := 3 * ε / 4
    have hsub' : Icc a' b' ⊆ Ioo 0 ε := fun x hx => by
      dsimp only [a', b'] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub')
    rw [withDensity_apply _ measurableSet_Icc]
    let δ : ℝ := c * a' ^ p * Real.exp (-(α * b'))
    have ha'_pos : 0 < a' := by dsimp only [a']; linarith
    have hδ : 0 < δ := by positivity
    have hvol : 0 < volume (Icc a' b') := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by dsimp only [a', b']; linarith)
    have hlow : ENNReal.ofReal δ * volume (Icc a' b') ≤
        ∫⁻ s in Icc a' b', ENNReal.ofReal (g s) ∂volume := by
      calc ENNReal.ofReal δ * volume (Icc a' b')
          = ∫⁻ _s in Icc a' b', ENNReal.ofReal δ ∂volume := by rw [setLIntegral_const]
        _ ≤ ∫⁻ s in Icc a' b', ENNReal.ofReal (g s) ∂volume := by
            refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
            have hs0 : s ∈ Ioi (0 : ℝ) := (hsub' hs).1
            have hs_pos : 0 < s := hs0
            rw [show g s = c * s ^ p * Real.exp (-(α * s)) from Set.indicator_of_mem hs0 _]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : c * a' ^ p ≤ c * s ^ p :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha'_pos.le hs.1 hp.le) hc.le
            have h2 : Real.exp (-(α * b')) ≤ Real.exp (-(α * s)) :=
              Real.exp_le_exp.mpr (by nlinarith [hs.2])
            exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hvol.ne') hlow
  ·
    rw [hm_neg.2]
    have hpow : p + ((-1 : ℤ) : ℝ) + 1 = p := by push_cast; ring
    rw [hpow, one_div, Real.inv_rpow hα.le]
    dsimp only [c]
    have hαp : α ^ p ≠ 0 := (Real.rpow_pos_of_pos hα p).ne'
    field_simp [hGp.ne', hαp]
  ·
    rw [hm_zero.2]
    have hpow : p + ((0 : ℤ) : ℝ) + 1 = p + 1 := by push_cast; ring
    rw [hpow, one_div, Real.inv_rpow hα.le, Real.rpow_add hα, Real.rpow_one,
      Real.Gamma_add_one hp.ne']
    dsimp only [c, α]
    have hαp : (p * Mneg / M0) ^ p ≠ 0 := (Real.rpow_pos_of_pos hα p).ne'
    field_simp [hGp.ne', hαp, hp.ne', hMneg.ne', hM0.ne']
  ·
    rw [hm_one.2]
    have hpow : p + ((1 : ℤ) : ℝ) + 1 = (p + 1) + 1 := by push_cast; ring
    rw [hpow, one_div, Real.inv_rpow hα.le, Real.rpow_add hα, Real.rpow_add hα, Real.rpow_one,
      Real.Gamma_add_one (by linarith : p + 1 ≠ 0), Real.Gamma_add_one hp.ne']
    have hαp : α ^ p ≠ 0 := (Real.rpow_pos_of_pos hα p).ne'
    have hp1 : (p + 1) / p = r := by
      dsimp only [p]
      field_simp [hr_sub.ne']
      ring
    have hstep : c * (((α ^ p * α * α)⁻¹) * ((p + 1) * (p * Real.Gamma p))) =
        ((p + 1) / p) * (M0 ^ 2 / Mneg) := by
      dsimp only [c, α]
      field_simp [hGp.ne', hαp, hp.ne', hMneg.ne', hM0.ne']
    rw [hstep, hp1]
    dsimp only [r]
    field_simp [hM0.ne', hMneg.ne']

structure ConfiningSUNFamily where
  W : (N : ℕ) → 2 ≤ N → ℝ → ℝ → ℝ
  sigmaF : (N : ℕ) → 2 ≤ N → ℝ
  hasSharpTension : ∀ N hN, HasSharpStringTension (W N hN) (sigmaF N hN)
  ρScalar : (N : ℕ) → 2 ≤ N → Measure ℝ
  m0 : (N : ℕ) → 2 ≤ N → ℝ
  hasScalarPole : ∀ N hN, HasIsolatedScalarPole (ρScalar N hN) (m0 N hN)

def ScalarGlueballCasimirConjecture (F : ConfiningSUNFamily) : Prop :=
  ∃ η₀ : ℝ, ∀ (N : ℕ) (hN : 2 ≤ N),
    eta (suNCasimir N hN) (F.m0 N hN) (F.sigmaF N hN) = η₀

theorem scalarGlueballCasimirConjecture_iff_pairwise (F : ConfiningSUNFamily) :
    ScalarGlueballCasimirConjecture F ↔
      ∀ (N₁ : ℕ) (hN₁ : 2 ≤ N₁) (N₂ : ℕ) (hN₂ : 2 ≤ N₂),
        eta (suNCasimir N₁ hN₁) (F.m0 N₁ hN₁) (F.sigmaF N₁ hN₁) =
          eta (suNCasimir N₂ hN₂) (F.m0 N₂ hN₂) (F.sigmaF N₂ hN₂) := by
  constructor
  · rintro ⟨η₀, hη⟩ N₁ hN₁ N₂ hN₂
    rw [hη N₁ hN₁, hη N₂ hN₂]
  · intro hpair
    refine ⟨eta (suNCasimir 2 (by omega)) (F.m0 2 (by omega)) (F.sigmaF 2 (by omega)),
      fun N hN => hpair N hN 2 (by omega)⟩

theorem eta_decomposition (N : ℕ) (hN : 2 ≤ N) {m0 sigmaF Mneg M0 : ℝ}
    (hMneg : Mneg ≠ 0) (hM0 : M0 ≠ 0) :
    eta (suNCasimir N hN) m0 sigmaF =
      (m0 ^ 2 / (M0 / Mneg)) * ((M0 / Mneg) / sigmaF) * casimirRatio (suNCasimir N hN) := by
  unfold eta
  have hrat : M0 / Mneg ≠ 0 := div_ne_zero hM0 hMneg
  congr 1
  field_simp [hrat]

theorem eta_le_of_spectral_moments (N : ℕ) (hN : 2 ≤ N) {ρ : Measure ℝ} {m0 sigmaF : ℝ}
    (hm0 : 0 < m0) (hsigmaF : 0 < sigmaF)
    (hsupp : ∀ᵐ s ∂ρ.restrict (Ioi 0), m0 ^ 2 ≤ s)
    (hint_neg : IntegrableOn (fun s : ℝ => s ^ (-1 : ℤ)) (Ioi 0) ρ)
    (hint_zero : IntegrableOn (fun s : ℝ => s ^ (0 : ℤ)) (Ioi 0) ρ)
    (hint_one : IntegrableOn (fun s : ℝ => s ^ (1 : ℤ)) (Ioi 0) ρ)
    (hMneg_pos : 0 < spectralMoment ρ (-1)) :
    let ratio := spectralMoment ρ 0 / spectralMoment ρ (-1)
    0 < m0 ^ 2 / ratio ∧ m0 ^ 2 / ratio ≤ 1 ∧
    eta (suNCasimir N hN) m0 sigmaF ≤
      (ratio / sigmaF) * casimirRatio (suNCasimir N hN) ∧
    (eta (suNCasimir N hN) m0 sigmaF =
      (ratio / sigmaF) * casimirRatio (suNCasimir N hN) ↔
        ∀ᵐ s ∂ρ.restrict (Ioi 0), s = m0 ^ 2) := by
  intro ratio
  have hM0_pos : 0 < spectralMoment ρ 0 :=
    spectralMoment_zero_pos_of_neg_pos hint_zero hMneg_pos
  have hratio_pos : 0 < ratio := div_pos hM0_pos hMneg_pos
  have hmb := (moment_lower_bounds hsupp hint_neg hint_zero hint_one hMneg_pos).1
  have hcas : 0 < casimirRatio (suNCasimir N hN) := casimirRatio_pos _
  refine ⟨div_pos (sq_pos_of_pos hm0) hratio_pos, (div_le_one hratio_pos).mpr hmb, ?_, ?_⟩
  · unfold eta
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hmb hsigmaF.le) hcas.le
  · unfold eta
    rw [mul_left_inj' hcas.ne', div_left_inj₀ hsigmaF.ne']
    exact moment_lower_bound_eq_iff hsupp hint_neg hint_zero hMneg_pos

end YMMassGap.Strings
