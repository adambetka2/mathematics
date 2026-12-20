module

public import higher_order_pde.monge_ampere.all_points
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!
# Exact 2D Monge–Ampère / Saint-Venant Strain Potential & IFF Characterization

In dimension `n = 2`, the linearized Riemann / Saint-Venant operator on symmetric `2 × 2` matrix
fields has a single independent component:
  `-C₂(e)_{01,01} = -∂₀² e₁₁ - ∂₁² e₀₀ + 2 ∂₀ ∂₁ e₀₁`.

This module proves:
1. **Necessity (`c2_moments_zero_of_off`, `detHess_diff_moments_zero`)**:
   Every compactly supported `-C₂(e)_{01,01}` (hence every compactly supported perturbation
   `DetHess (v + vt) - DetHess v`) has vanishing affine moments
   `∫∫ f = 0`, `∫∫ x f = 0`, `∫∫ y f = 0`.
2. **Exact zero-loss tame strain potential (`strain_potential_2d`)**:
   Conversely, on any square `K = closedBall (0 : R 2) r = [-r, r]²` (`r > 0`) and for any `s : ℕ`,
   an explicit elementary iterated-integral operator constructs for every smooth `f` with `Off K f`
   and vanishing affine moments a smooth symmetric `e : R 2 → Mat 2` satisfying:
   - `Off K e`,
   - `-C₂(e)_{01,01} = f` identically on `ℝ²`,
   - zero-loss tame `C^s` estimate `Small s f B → Small s e (C * B)`.
3. **Exact IFF characterization of 2D Monge–Ampère perturbations (`monge_ampere_2d_exact_iff`)**:
   Combining `strain_potential_2d` with `monge_ampere_all_points_openness` (`n = 2, k ≥ 2`)
   gives an exact necessary-and-sufficient characterization of small compactly supported
   smooth 2D Monge–Ampère perturbations `DetHess (v + vt)_{01,01} = DetHess v_{01,01} + f`.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators ContDiff
open MeasureTheory Filter Topology Set Metric
open Gromov.Targets Gromov.Nash Gromov.Jets.RealChart
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.MongeAmpere

/-! ### 1. Basic 2D Calculus & `R 2` Coordinate Helpers -/

section Helpers2D

private abbrev pr2 (i : Fin 2) : R 2 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i

private lemma r2_eta (p : R 2) : ![p 0, p 1] = p := by
  funext i; fin_cases i <;> rfl

private lemma mem_closedBall_r2_iff {r : ℝ} (p : R 2) :
    p ∈ closedBall (0 : R 2) r ↔ |p 0| ≤ r ∧ |p 1| ≤ r := by
  rw [mem_closedBall_zero_iff]
  constructor
  · intro h
    constructor
    · exact (Real.norm_eq_abs (p 0) ▸ norm_le_pi_norm p 0).trans h
    · exact (Real.norm_eq_abs (p 1) ▸ norm_le_pi_norm p 1).trans h
  · rintro ⟨h0, h1⟩
    have hr : 0 ≤ r := (abs_nonneg (p 0)).trans h0
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
    fin_cases i
    · simpa [Real.norm_eq_abs] using h0
    · simpa [Real.norm_eq_abs] using h1

private lemma top_ne_zero_enat : (∞ : WithTop ℕ∞) ≠ 0 := by decide

private lemma hasDerivAt_slice_x (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (![t, y] : R 2)) (basisVector 0) x := by
  have h : (fun t : ℝ => (![t, y] : R 2)) = fun t => t • basisVector 0 + ![0, y] := by
    funext t i; fin_cases i <;> simp [basisVector]
  rw [h]
  simpa using ((hasDerivAt_id x).smul_const (basisVector (n := 2) 0)).add_const (![0, y] : R 2)

private lemma hasDerivAt_slice_y (x y : ℝ) :
    HasDerivAt (fun s : ℝ => (![x, s] : R 2)) (basisVector 1) y := by
  have h : (fun s : ℝ => (![x, s] : R 2)) = fun s => s • basisVector 1 + ![x, 0] := by
    funext s i; fin_cases i <;> simp [basisVector]
  rw [h]
  simpa using ((hasDerivAt_id y).smul_const (basisVector (n := 2) 1)).add_const (![x, 0] : R 2)

private lemma contDiff_slice_x (y : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => (![t, y] : R 2)) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_id
  · exact contDiff_const

private lemma contDiff_slice_y (x : ℝ) : ContDiff ℝ ∞ (fun s : ℝ => (![x, s] : R 2)) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id

private lemma d1_zero_eq_deriv {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    deriv (fun t => f ![t, y]) x = d1 0 f ![x, y] :=
  ((hf.differentiable (by simp) ![x, y]).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_slice_x x y)).deriv

private lemma d1_one_eq_deriv {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    deriv (fun s => f ![x, s]) y = d1 1 f ![x, y] :=
  ((hf.differentiable (by simp) ![x, y]).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_slice_y x y)).deriv

private lemma contDiff_d1 {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (d1 i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (basisVector i)).contDiff.comp
    (hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))

private lemma off_d1 {K : Set (R 2)} (hK : IsClosed K) {f : R 2 → ℝ} (hf : Off K f) (i : Fin 2) :
    Off K (d1 i f) := by
  intro p hp
  have hev : f =ᶠ[𝓝 p] 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hp] with q hq
    exact hf q hq
  rw [d1, hev.fderiv_eq (𝕜 := ℝ)]
  change fderiv ℝ (fun _ => (0 : ℝ)) p (basisVector i) = 0
  rw [fderiv_const_apply]; rfl

private lemma off_continuous_boundary_x {r : ℝ} (hr : 0 < r) {F : R 2 → ℝ}
    (hF : Continuous F) (hoff : Off (closedBall (0 : R 2) r) F) (x y : ℝ) (hx : r ≤ |x|) :
    F ![x, y] = 0 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · have hxr : r ≤ x := by rwa [abs_of_nonneg hx0] at hx
    have htend : Tendsto (fun n : ℕ => (![x + 1 / (n + 1 : ℝ), y] : R 2)) atTop (𝓝 ![x, y]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · exact tendsto_const_nhds
    have hev : (fun n : ℕ => F ![x + 1 / (n + 1 : ℝ), y]) = fun _ => 0 := funext fun n =>
      hoff _ fun hm => by
        have h1 := ((mem_closedBall_r2_iff _).mp hm).1
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        change |x + 1 / (n + 1 : ℝ)| ≤ r at h1
        rw [abs_of_pos (by linarith)] at h1; linarith
    have hcomp : Tendsto (fun n : ℕ => F ![x + 1 / (n + 1 : ℝ), y]) atTop (𝓝 (F ![x, y])) :=
      hF.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique hcomp (by rw [hev]; exact tendsto_const_nhds)
  · have hxr : x ≤ -r := by rw [abs_of_neg hx0] at hx; linarith
    have htend : Tendsto (fun n : ℕ => (![x - 1 / (n + 1 : ℝ), y] : R 2)) atTop (𝓝 ![x, y]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · exact tendsto_const_nhds
    have hev : (fun n : ℕ => F ![x - 1 / (n + 1 : ℝ), y]) = fun _ => 0 := funext fun n =>
      hoff _ fun hm => by
        have h1 := ((mem_closedBall_r2_iff _).mp hm).1
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        change |x - 1 / (n + 1 : ℝ)| ≤ r at h1
        rw [abs_of_neg (by linarith)] at h1; linarith
    have hcomp : Tendsto (fun n : ℕ => F ![x - 1 / (n + 1 : ℝ), y]) atTop (𝓝 (F ![x, y])) :=
      hF.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique hcomp (by rw [hev]; exact tendsto_const_nhds)

private lemma off_continuous_boundary_y {r : ℝ} (hr : 0 < r) {F : R 2 → ℝ}
    (hF : Continuous F) (hoff : Off (closedBall (0 : R 2) r) F) (x y : ℝ) (hy : r ≤ |y|) :
    F ![x, y] = 0 := by
  rcases le_or_gt 0 y with hy0 | hy0
  · have hyr : r ≤ y := by rwa [abs_of_nonneg hy0] at hy
    have htend : Tendsto (fun n : ℕ => (![x, y + 1 / (n + 1 : ℝ)] : R 2)) atTop (𝓝 ![x, y]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds
      · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hev : (fun n : ℕ => F ![x, y + 1 / (n + 1 : ℝ)]) = fun _ => 0 := funext fun n =>
      hoff _ fun hm => by
        have h1 := ((mem_closedBall_r2_iff _).mp hm).2
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        change |y + 1 / (n + 1 : ℝ)| ≤ r at h1
        rw [abs_of_pos (by linarith)] at h1; linarith
    have hcomp : Tendsto (fun n : ℕ => F ![x, y + 1 / (n + 1 : ℝ)]) atTop (𝓝 (F ![x, y])) :=
      hF.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique hcomp (by rw [hev]; exact tendsto_const_nhds)
  · have hyr : y ≤ -r := by rw [abs_of_neg hy0] at hy; linarith
    have htend : Tendsto (fun n : ℕ => (![x, y - 1 / (n + 1 : ℝ)] : R 2)) atTop (𝓝 ![x, y]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds
      · simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hev : (fun n : ℕ => F ![x, y - 1 / (n + 1 : ℝ)]) = fun _ => 0 := funext fun n =>
      hoff _ fun hm => by
        have h1 := ((mem_closedBall_r2_iff _).mp hm).2
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        change |y - 1 / (n + 1 : ℝ)| ≤ r at h1
        rw [abs_of_neg (by linarith)] at h1; linarith
    have hcomp : Tendsto (fun n : ℕ => F ![x, y - 1 / (n + 1 : ℝ)]) atTop (𝓝 (F ![x, y])) :=
      hF.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique hcomp (by rw [hev]; exact tendsto_const_nhds)

private lemma off_1d_boundary {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : Continuous g) (hoff : ∀ t, r < |t| → g t = 0) (t : ℝ) (ht : r ≤ |t|) : g t = 0 := by
  rcases le_or_gt 0 t with ht0 | ht0
  · have htr : r ≤ t := by rwa [abs_of_nonneg ht0] at ht
    have htend : Tendsto (fun n : ℕ => t + 1 / (n + 1 : ℝ)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hev : (fun n : ℕ => g (t + 1 / (n + 1 : ℝ))) = fun _ => 0 := funext fun n =>
      hoff _ (by have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
                 rw [abs_of_pos (by linarith)]; linarith)
    have hcomp : Tendsto (fun n : ℕ => g (t + 1 / (n + 1 : ℝ))) atTop (𝓝 (g t)) :=
      hg.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique hcomp (by rw [hev]; exact tendsto_const_nhds)
  · have htr : t ≤ -r := by rw [abs_of_neg ht0] at ht; linarith
    have htend : Tendsto (fun n : ℕ => t - 1 / (n + 1 : ℝ)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hev : (fun n : ℕ => g (t - 1 / (n + 1 : ℝ))) = fun _ => 0 := funext fun n =>
      hoff _ (by have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
                 rw [abs_of_neg (by linarith)]; linarith)
    have hcomp : Tendsto (fun n : ℕ => g (t - 1 / (n + 1 : ℝ))) atTop (𝓝 (g t)) :=
      hg.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique hcomp (by rw [hev]; exact tendsto_const_nhds)

private lemma small_d1 {s : ℕ} {B : ℝ} {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsm : Small (s + 1) f B) (i : Fin 2) : Small s (d1 i f) B := by
  intro p j hj
  have hcomp := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ f) (c := basisVector i) (x := p)
    (hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).contDiffAt
    (by simp : (j : WithTop ℕ∞) ≤ ∞)
  have hb : ‖basisVector i‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
    by_cases h : a = i <;> simp [basisVector, h]
  have hfd : ‖iteratedFDeriv ℝ j (fderiv ℝ f) p‖ = ‖iteratedFDeriv ℝ (j + 1) f p‖ :=
    norm_iteratedFDeriv_fderiv
  have hle : ‖iteratedFDeriv ℝ j (fderiv ℝ f) p‖ ≤ B := by
    rw [hfd]; exact hsm p (j + 1) (Nat.add_le_add_right hj 1)
  have h1 := hcomp.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [one_mul] at h1
  exact h1.trans hle

private lemma small_of_fderiv {s : ℕ} {B0 B1 : ℝ} {f : R 2 → ℝ}
    (h0 : ∀ p, ‖f p‖ ≤ B0) (h1 : Small s (fderiv ℝ f) B1) :
    Small (s + 1) f (max B0 B1) := by
  intro p j hj
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (h0 p).trans (le_max_left _ _)
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact (h1 p k (by omega)).trans (le_max_right _ _)

private lemma norm_pr2_le_one (i : Fin 2) : ‖pr2 i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simpa using norm_le_pi_norm v i

private lemma small_smul_clm {s : ℕ} {B : ℝ} {g : R 2 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hsm : Small s g B) (L : R 2 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    Small s (fun p => g p • L) B := by
  let T : ℝ →L[ℝ] (R 2 →L[ℝ] ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) L
  have hT : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
    change ‖c • L‖ ≤ 1 * ‖c‖
    rw [norm_smul, one_mul, mul_comm]
    simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg c)
  intro p j hj
  have hfn : (fun q => g q • L) = T ∘ g := rfl
  rw [hfn]
  have hcomp := T.norm_iteratedFDeriv_comp_left (x := p) hg.contDiffAt (by simp : (j : WithTop ℕ∞) ≤ ∞)
  have h1 := hcomp.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  rw [one_mul] at h1
  exact h1.trans (hsm p j hj)

private lemma small_add {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℕ} {B1 B2 : ℝ} {f g : R 2 → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h1 : Small s f B1) (h2 : Small s g B2) :
    Small s (fun p => f p + g p) (B1 + B2) := by
  intro p j hj
  have hfn : (fun q => f q + g q) = f + g := rfl
  rw [hfn, iteratedFDeriv_add_apply (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  exact (norm_add_le _ _).trans (add_le_add (h1 p j hj) (h2 p j hj))

private lemma small_sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℕ} {B1 B2 : ℝ} {f g : R 2 → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h1 : Small s f B1) (h2 : Small s g B2) :
    Small s (fun p => f p - g p) (B1 + B2) := by
  intro p j hj
  have hfn : (fun q => f q - g q) = f - g := rfl
  rw [hfn, iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  exact (norm_sub_le _ _).trans (add_le_add (h1 p j hj) (h2 p j hj))

private lemma small_neg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℕ} {B : ℝ} {f : R 2 → F} (h : Small s f B) :
    Small s (fun p => -f p) B := by
  intro p j hj
  have hfn : (fun q => -f q) = -f := rfl
  rw [hfn, iteratedFDeriv_neg_apply, norm_neg]
  exact h p j hj

private lemma small_const_mul {s : ℕ} {B : ℝ} (c : ℝ) {f : R 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (h : Small s f B) :
    Small s (fun p => c * f p) (|c| * B) := by
  intro p j hj
  have hfn : (fun q => c * f q) = c • f := rfl
  rw [hfn, iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h p j hj) (abs_nonneg c)

private lemma small_mul_le {s : ℕ} {B1 B2 : ℝ} {f g : R 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (h1 : Small s f B1) (h2 : Small s g B2) :
    Small s (fun p => f p * g p) (2 ^ s * (B1 * B2)) := by
  intro p j hj
  have hle := norm_iteratedFDeriv_mul_le hf hg p (by simp : (j : WithTop ℕ∞) ≤ ∞)
  have hsum :
      (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (j - i) g p‖) ≤
      (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B1 * B2)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmul : ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (j - i) g p‖ ≤ B1 * B2 :=
      mul_le_mul (h1 p i (hij.trans hj)) (h2 p (j - i) ((Nat.sub_le j i).trans hj))
        (norm_nonneg _) hB1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
  have hbin : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B1 * B2)) =
      2 ^ j * (B1 * B2) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ j ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hj
  exact hle.trans (hsum.trans (by rw [hbin]; exact mul_le_mul_of_nonneg_right hpow (mul_nonneg hB1 hB2)))

private lemma small_comp_coord {s : ℕ} {B : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ x : ℝ, ∀ j ≤ s, |iteratedDeriv j g x| ≤ B) (i : Fin 2) :
    Small s (fun p : R 2 => g (p i)) B := by
  intro p j hj
  have hfn : (fun q : R 2 => g (q i)) = g ∘ pr2 i := rfl
  rw [hfn, (pr2 i).iteratedFDeriv_comp_right hg p (by simp : (j : WithTop ℕ∞) ≤ ∞)]
  have hcomp := (iteratedFDeriv ℝ j g (pr2 i p)).norm_compContinuousLinearMap_le (fun _ => pr2 i)
  have hprod : (∏ _ : Fin j, ‖pr2 i‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (norm_pr2_le_one i)
  have h1d : ‖iteratedFDeriv ℝ j g (pr2 i p)‖ = |iteratedDeriv j g (p i)| := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]; rfl
  rw [h1d] at hcomp
  exact hcomp.trans ((mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans (by
    rw [mul_one]; exact hbd (p i) j hj))

private lemma small_mat2_of_entries {s : ℕ} {B : ℝ} (hB : 0 ≤ B) {e : R 2 → Mat 2}
    (he : ContDiff ℝ ∞ e)
    (hcomp : ∀ a b : Fin 2, Small s (fun p => e p a b) B) :
    Small s e B := by
  intro p j hj
  refine (iteratedFDeriv ℝ j e p).opNorm_le_bound hB fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr fun a => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr fun b => ?_
  let L : Mat 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => R 2) a)
  have heq : (iteratedFDeriv ℝ j e p m) a b = iteratedFDeriv ℝ j (fun q => e q a b) p m := by
    change L (iteratedFDeriv ℝ j e p m) = iteratedFDeriv ℝ j (L ∘ e) p m
    rw [L.iteratedFDeriv_comp_left he.contDiffAt (by simp : (j : WithTop ℕ∞) ≤ ∞)]
    rfl
  rw [heq]
  exact ((iteratedFDeriv ℝ j (fun q => e q a b) p).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (hcomp a b p j hj) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

private lemma intervalIntegral_eq_zero_of_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ uIcc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

end Helpers2D

/-! ### 2. Necessity: Vanishing of the Three Affine Moments -/

section Necessity

/-- Exact 2D scalar formula for `-C₂(e)_{01,01}` on any smooth symmetric `e : R 2 → Mat 2`. -/
lemma neg_c2_2d_eq {e : R 2 → Mat 2} (he : ContDiff ℝ ∞ e) (hsym : ∀ p, IsSymMat (e p)) (p : R 2) :
    -C2 e p 0 1 0 1 =
      -d2 0 0 (fun q => e q 1 1) p - d2 1 1 (fun q => e q 0 0) p +
        2 * d2 0 1 (fun q => e q 0 1) p := by
  have he01 : ContDiff ℝ ∞ (fun q => e q 0 1) :=
    (contDiff_apply ℝ _ 1).comp ((contDiff_apply ℝ _ 0).comp he)
  have heq10 : (fun q => e q 1 0) = (fun q => e q 0 1) := funext fun q => hsym q 1 0
  unfold C2
  rw [heq10, d2_comm he01.contDiffAt 1 0]
  ring

private lemma integral_deriv_vanish {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hoff : ∀ t, r < |t| → g t = 0) :
    ∫ t in (-r)..r, deriv g t = 0 := by
  have hgr : g r = 0 := off_1d_boundary hr hg.continuous hoff r (by rw [abs_of_pos hr])
  have hgmr : g (-r) = 0 := off_1d_boundary hr hg.continuous hoff (-r) (by rw [abs_neg, abs_of_pos hr])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hg.differentiable (by simp) t).hasDerivAt)
    ((contDiff_infty_iff_deriv.mp hg).2.continuous.intervalIntegrable (-r) r), hgr, hgmr, sub_self]

private lemma integral_mul_deriv2_vanish {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hoff : ∀ t, r < |t| → g t = 0) :
    ∫ t in (-r)..r, t * deriv (deriv g) t = 0 := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hoff' : ∀ t, r < |t| → deriv g t = 0 := fun t ht => by
    have hopen : IsOpen {u : ℝ | r < |u|} := isOpen_lt continuous_const continuous_abs
    have hev : g =ᶠ[𝓝 t] 0 := by
      filter_upwards [hopen.mem_nhds ht] with u hu; exact hoff u hu
    rw [hev.deriv_eq]
    change deriv (fun _ => (0 : ℝ)) t = 0
    exact deriv_const t 0
  have h1 : ∀ t, deriv (fun u => u * deriv g u - g u) t = t * deriv (deriv g) t := fun t => by
    have hd : HasDerivAt (fun u => u * deriv g u - g u)
        (1 * deriv g t + t * deriv (deriv g) t - deriv g t) t :=
      ((hasDerivAt_id t).mul (hg'.differentiable top_ne_zero_enat t).hasDerivAt).sub
        (hg.differentiable top_ne_zero_enat t).hasDerivAt
    simpa [one_mul, add_sub_cancel_left] using hd.deriv
  have hsub : ContDiff ℝ ∞ (fun u => u * deriv g u - g u) := (contDiff_id.mul hg').sub hg
  have hoff_sub : ∀ t, r < |t| → t * deriv g t - g t = 0 := fun t ht => by
    rw [hoff t ht, hoff' t ht, mul_zero, sub_zero]
  simp_rw [← h1]
  exact integral_deriv_vanish hr hsub hoff_sub

/-- **Necessity of the 3 affine moments for `-C₂(e)_{01,01}`**:
for any smooth symmetric `e : R 2 → Mat 2` with `Off (closedBall 0 r) e` (`r > 0`),
all three affine moments of `-C₂(e)_{01,01}` over `[-r, r]²` vanish. -/
theorem c2_moments_zero_of_off {r : ℝ} (hr : 0 < r) {e : R 2 → Mat 2}
    (he : ContDiff ℝ ∞ e) (hsym : ∀ p, IsSymMat (e p)) (hoff : Off (closedBall (0 : R 2) r) e) :
    (∫ x in (-r)..r, ∫ y in (-r)..r, (-C2 e ![x, y] 0 1 0 1)) = 0 ∧
    (∫ x in (-r)..r, ∫ y in (-r)..r, x * (-C2 e ![x, y] 0 1 0 1)) = 0 ∧
    (∫ x in (-r)..r, ∫ y in (-r)..r, y * (-C2 e ![x, y] 0 1 0 1)) = 0 := by
  let e00 : R 2 → ℝ := fun p => e p 0 0
  let e11 : R 2 → ℝ := fun p => e p 1 1
  let e01 : R 2 → ℝ := fun p => e p 0 1
  have he00 : ContDiff ℝ ∞ e00 := (contDiff_apply ℝ _ 0).comp ((contDiff_apply ℝ _ 0).comp he)
  have he11 : ContDiff ℝ ∞ e11 := (contDiff_apply ℝ _ 1).comp ((contDiff_apply ℝ _ 1).comp he)
  have he01 : ContDiff ℝ ∞ e01 := (contDiff_apply ℝ _ 1).comp ((contDiff_apply ℝ _ 0).comp he)
  have hoff00 : Off (closedBall (0 : R 2) r) e00 := fun p hp => by simp [e00, hoff p hp]
  have hoff11 : Off (closedBall (0 : R 2) r) e11 := fun p hp => by simp [e11, hoff p hp]
  have hoff01 : Off (closedBall (0 : R 2) r) e01 := fun p hp => by simp [e01, hoff p hp]
  have hd00_cd : ContDiff ℝ ∞ (d2 0 0 e11) := contDiff_d1 (contDiff_d1 he11 0) 0
  have hd11_cd : ContDiff ℝ ∞ (d2 1 1 e00) := contDiff_d1 (contDiff_d1 he00 1) 1
  have hd01_cd : ContDiff ℝ ∞ (d2 0 1 e01) := contDiff_d1 (contDiff_d1 he01 1) 0
  have hfubini (F : R 2 → ℝ) (hF : Continuous F) :
      (∫ x in (-r)..r, ∫ y in (-r)..r, F ![x, y]) =
      (∫ y in (-r)..r, ∫ x in (-r)..r, F ![x, y]) := by
    have hcont2 : Continuous (fun q : ℝ × ℝ => F ![q.1, q.2]) :=
      hF.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
    have hint : IntegrableOn (fun q : ℝ × ℝ => F ![q.1, q.2]) (Ioc (-r) r ×ˢ Ioc (-r) r)
        (volume.prod volume) :=
      (hcont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    simp_rw [intervalIntegral.integral_of_le (show -r ≤ r by linarith)]
    rw [← MeasureTheory.integral_prod (f := fun q : ℝ × ℝ => F ![q.1, q.2])
          (by rwa [Measure.prod_restrict]),
        ← MeasureTheory.integral_prod_symm (f := fun q : ℝ × ℝ => F ![q.1, q.2])
          (by rwa [Measure.prod_restrict])]
  have hsplit (w : ℝ → ℝ → ℝ) (hw : Continuous (fun q : ℝ × ℝ => w q.1 q.2)) :
      (∫ x in (-r)..r, ∫ y in (-r)..r, w x y * (-C2 e ![x, y] 0 1 0 1)) =
        -(∫ x in (-r)..r, ∫ y in (-r)..r, w x y * d2 0 0 e11 ![x, y]) -
        (∫ x in (-r)..r, ∫ y in (-r)..r, w x y * d2 1 1 e00 ![x, y]) +
        2 * (∫ x in (-r)..r, ∫ y in (-r)..r, w x y * d2 0 1 e01 ![x, y]) := by
    have hpt (x y : ℝ) : w x y * (-C2 e ![x, y] 0 1 0 1) =
        -(w x y * d2 0 0 e11 ![x, y]) - (w x y * d2 1 1 e00 ![x, y]) +
          2 * (w x y * d2 0 1 e01 ![x, y]) := by
      rw [neg_c2_2d_eq he hsym]; ring
    simp_rw [hpt]
    have hci (G : R 2 → ℝ) (hG : Continuous G) (x : ℝ) :
        IntervalIntegrable (fun y => w x y * G ![x, y]) volume (-r) r :=
      ((hw.comp (continuous_const.prodMk continuous_id)).mul
        (hG.comp (contDiff_slice_y x).continuous)).intervalIntegrable (-r) r
    have hco (G : R 2 → ℝ) (hG : Continuous G) :
        IntervalIntegrable (fun x => ∫ y in (-r)..r, w x y * G ![x, y]) volume (-r) r := by
      have hcont : Continuous (fun x => ∫ y in (-r)..r, w x y * G ![x, y]) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hw.mul (hG.comp (continuous_pi fun i => by fin_cases i <;>
            [exact continuous_fst; exact continuous_snd]))) (-r) r
      exact hcont.intervalIntegrable (-r) r
    have hinner (x : ℝ) :
        (∫ y in (-r)..r, -(w x y * d2 0 0 e11 ![x, y]) - (w x y * d2 1 1 e00 ![x, y]) +
            2 * (w x y * d2 0 1 e01 ![x, y])) =
        -(∫ y in (-r)..r, w x y * d2 0 0 e11 ![x, y]) -
          (∫ y in (-r)..r, w x y * d2 1 1 e00 ![x, y]) +
          2 * (∫ y in (-r)..r, w x y * d2 0 1 e01 ![x, y]) := by
      have hi1 : IntervalIntegrable (fun y => -(w x y * d2 0 0 e11 ![x, y])) volume (-r) r :=
        (hci _ hd00_cd.continuous x).neg
      have hi2 : IntervalIntegrable (fun y => w x y * d2 1 1 e00 ![x, y]) volume (-r) r :=
        hci _ hd11_cd.continuous x
      have hi3 : IntervalIntegrable (fun y => 2 * (w x y * d2 0 1 e01 ![x, y])) volume (-r) r :=
        (hci _ hd01_cd.continuous x).const_mul 2
      have hi12 : IntervalIntegrable (fun y => -(w x y * d2 0 0 e11 ![x, y]) - w x y * d2 1 1 e00 ![x, y]) volume (-r) r :=
        hi1.sub hi2
      rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    have ho1 : IntervalIntegrable (fun x => -(∫ y in (-r)..r, w x y * d2 0 0 e11 ![x, y])) volume (-r) r :=
      (hco _ hd00_cd.continuous).neg
    have ho2 : IntervalIntegrable (fun x => ∫ y in (-r)..r, w x y * d2 1 1 e00 ![x, y]) volume (-r) r :=
      hco _ hd11_cd.continuous
    have ho3 : IntervalIntegrable (fun x => 2 * ∫ y in (-r)..r, w x y * d2 0 1 e01 ![x, y]) volume (-r) r :=
      (hco _ hd01_cd.continuous).const_mul 2
    have ho12 : IntervalIntegrable (fun x => -(∫ y in (-r)..r, w x y * d2 0 0 e11 ![x, y]) -
        ∫ y in (-r)..r, w x y * d2 1 1 e00 ![x, y]) volume (-r) r := ho1.sub ho2
    rw [intervalIntegral.integral_add ho12 ho3, intervalIntegral.integral_sub ho1 ho2,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hslice_off_x {g : R 2 → ℝ} (hg : Off (closedBall (0 : R 2) r) g) (y : ℝ) :
      ∀ x, r < |x| → g ![x, y] = 0 := fun x hx =>
    hg ![x, y] (fun hmem => not_le_of_gt hx ((mem_closedBall_r2_iff ![x, y]).mp hmem).1)
  have hslice_off_y {g : R 2 → ℝ} (hg : Off (closedBall (0 : R 2) r) g) (x : ℝ) :
      ∀ y, r < |y| → g ![x, y] = 0 := fun y hy =>
    hg ![x, y] (fun hmem => not_le_of_gt hy ((mem_closedBall_r2_iff ![x, y]).mp hmem).2)
  have h00_x (y : ℝ) : ∫ x in (-r)..r, d2 0 0 e11 ![x, y] = 0 := by
    have heq : (fun x => d2 0 0 e11 ![x, y]) = deriv (fun x => d1 0 e11 ![x, y]) :=
      funext fun x => (d1_zero_eq_deriv (contDiff_d1 he11 0) x y).symm
    rw [heq]
    exact integral_deriv_vanish hr ((contDiff_d1 he11 0).comp (contDiff_slice_x y))
      (hslice_off_x (off_d1 isClosed_closedBall hoff11 0) y)
  have h00_xx (y : ℝ) : ∫ x in (-r)..r, x * d2 0 0 e11 ![x, y] = 0 := by
    have heq : ∀ x, d2 0 0 e11 ![x, y] = deriv (deriv (fun x => e11 ![x, y])) x := fun x => by
      have h1 : deriv (fun u => e11 ![u, y]) = fun u => d1 0 e11 ![u, y] :=
        funext fun u => d1_zero_eq_deriv he11 u y
      rw [h1]; exact (d1_zero_eq_deriv (contDiff_d1 he11 0) x y).symm
    simp_rw [heq]
    exact integral_mul_deriv2_vanish hr (he11.comp (contDiff_slice_x y)) (hslice_off_x hoff11 y)
  have h11_y (x : ℝ) : ∫ y in (-r)..r, d2 1 1 e00 ![x, y] = 0 := by
    have heq : (fun y => d2 1 1 e00 ![x, y]) = deriv (fun y => d1 1 e00 ![x, y]) :=
      funext fun y => (d1_one_eq_deriv (contDiff_d1 he00 1) x y).symm
    rw [heq]
    exact integral_deriv_vanish hr ((contDiff_d1 he00 1).comp (contDiff_slice_y x))
      (hslice_off_y (off_d1 isClosed_closedBall hoff00 1) x)
  have h11_yy (x : ℝ) : ∫ y in (-r)..r, y * d2 1 1 e00 ![x, y] = 0 := by
    have heq : ∀ y, d2 1 1 e00 ![x, y] = deriv (deriv (fun y => e00 ![x, y])) y := fun y => by
      have h1 : deriv (fun s => e00 ![x, s]) = fun s => d1 1 e00 ![x, s] :=
        funext fun s => d1_one_eq_deriv he00 x s
      rw [h1]; exact (d1_one_eq_deriv (contDiff_d1 he00 1) x y).symm
    simp_rw [heq]
    exact integral_mul_deriv2_vanish hr (he00.comp (contDiff_slice_y x)) (hslice_off_y hoff00 x)
  have h01_x (y : ℝ) : ∫ x in (-r)..r, d2 0 1 e01 ![x, y] = 0 := by
    have heq : (fun x => d2 0 1 e01 ![x, y]) = deriv (fun x => d1 1 e01 ![x, y]) :=
      funext fun x => (d1_zero_eq_deriv (contDiff_d1 he01 1) x y).symm
    rw [heq]
    exact integral_deriv_vanish hr ((contDiff_d1 he01 1).comp (contDiff_slice_x y))
      (hslice_off_x (off_d1 isClosed_closedBall hoff01 1) y)
  have h01_y (x : ℝ) : ∫ y in (-r)..r, d2 0 1 e01 ![x, y] = 0 := by
    have heq : (fun y => d2 0 1 e01 ![x, y]) = deriv (fun y => d1 0 e01 ![x, y]) :=
      funext fun y => by
        rw [d2_comm he01.contDiffAt 0 1]
        exact (d1_one_eq_deriv (contDiff_d1 he01 0) x y).symm
    rw [heq]
    exact integral_deriv_vanish hr ((contDiff_d1 he01 0).comp (contDiff_slice_y x))
      (hslice_off_y (off_d1 isClosed_closedBall hoff01 0) x)
  refine ⟨?_, ?_, ?_⟩
  · have hs := hsplit (fun _ _ => 1) continuous_const
    simp only [one_mul] at hs
    rw [hs, hfubini (d2 0 0 e11) hd00_cd.continuous, hfubini (d2 0 1 e01) hd01_cd.continuous]
    simp [h00_x, h11_y, h01_x]
  · have hs := hsplit (fun x _ => x) continuous_fst
    rw [hs]
    have h1 : (∫ x in (-r)..r, ∫ y in (-r)..r, x * d2 0 0 e11 ![x, y]) = 0 := by
      have hf1 := hfubini (fun p => p 0 * d2 0 0 e11 p) ((continuous_apply 0).mul hd00_cd.continuous)
      change (∫ x in (-r)..r, ∫ y in (-r)..r, x * d2 0 0 e11 ![x, y]) =
        ∫ y in (-r)..r, ∫ x in (-r)..r, x * d2 0 0 e11 ![x, y] at hf1
      rw [hf1]; simp [h00_xx]
    have h2 : (∫ x in (-r)..r, ∫ y in (-r)..r, x * d2 1 1 e00 ![x, y]) = 0 := by
      simp [intervalIntegral.integral_const_mul, h11_y]
    have h3 : (∫ x in (-r)..r, ∫ y in (-r)..r, x * d2 0 1 e01 ![x, y]) = 0 := by
      simp [intervalIntegral.integral_const_mul, h01_y]
    rw [h1, h2, h3]; ring
  · have hs := hsplit (fun _ y => y) continuous_snd
    rw [hs]
    have h1 : (∫ x in (-r)..r, ∫ y in (-r)..r, y * d2 0 0 e11 ![x, y]) = 0 := by
      have hf1 := hfubini (fun p => p 1 * d2 0 0 e11 p) ((continuous_apply 1).mul hd00_cd.continuous)
      change (∫ x in (-r)..r, ∫ y in (-r)..r, y * d2 0 0 e11 ![x, y]) =
        ∫ y in (-r)..r, ∫ x in (-r)..r, y * d2 0 0 e11 ![x, y] at hf1
      rw [hf1]; simp [intervalIntegral.integral_const_mul, h00_x]
    have h2 : (∫ x in (-r)..r, ∫ y in (-r)..r, y * d2 1 1 e00 ![x, y]) = 0 := by
      simp [h11_yy]
    have h3 : (∫ x in (-r)..r, ∫ y in (-r)..r, y * d2 0 1 e01 ![x, y]) = 0 := by
      have hf1 := hfubini (fun p => p 1 * d2 0 1 e01 p) ((continuous_apply 1).mul hd01_cd.continuous)
      change (∫ x in (-r)..r, ∫ y in (-r)..r, y * d2 0 1 e01 ![x, y]) =
        ∫ y in (-r)..r, ∫ x in (-r)..r, y * d2 0 1 e01 ![x, y] at hf1
      rw [hf1]; simp [intervalIntegral.integral_const_mul, h01_x]
    rw [h1, h2, h3]; ring

/-- **Nonlinear necessity**: every compactly supported smooth 2D Monge–Ampère perturbation
`DetHess (v + vt)_{01,01} - DetHess v_{01,01}` (`Off (closedBall 0 r) vt`) has vanishing
three affine moments over `[-r, r]²`. -/
theorem detHess_diff_moments_zero {k : ℕ} {r : ℝ} (hr : 0 < r)
    {v vt : R 2 → R k} (hv : ContDiff ℝ ∞ v) (hvt : ContDiff ℝ ∞ vt)
    (hoff : Off (closedBall (0 : R 2) r) vt) :
    let δf : R 2 → ℝ := fun p => DetHess (v + vt) p 0 1 0 1 - DetHess v p 0 1 0 1
    (∫ x in (-r)..r, ∫ y in (-r)..r, δf ![x, y]) = 0 ∧
    (∫ x in (-r)..r, ∫ y in (-r)..r, x * δf ![x, y]) = 0 ∧
    (∫ x in (-r)..r, ∫ y in (-r)..r, y * δf ![x, y]) = 0 := by
  obtain ⟨⟨e, he, hsym, he_off, he_eq⟩, _⟩ :=
    detHess_diff_compact_compatible isClosed_closedBall hv hvt hoff
  have hpt (p : R 2) : DetHess (v + vt) p 0 1 0 1 - DetHess v p 0 1 0 1 = -C2 e p 0 1 0 1 := by
    have h := congrFun he_eq p
    exact congrFun (congrFun (congrFun (congrFun h 0) 1) 0) 1
  simpa only [hpt] using c2_moments_zero_of_off hr he hsym he_off

end Necessity

/-! ### 3. Elementary Iterated-Integral Primitives with Zero-Loss Tame `C^s` Bounds -/

section Primitives

/-- Partial primitive in the `y`-coordinate: `intY r F ![x, y] = ∫ s in (-r)..y, F ![x, s]`. -/
def intY (r : ℝ) (F : R 2 → ℝ) (p : R 2) : ℝ :=
  ∫ s in (-r)..(p 1), F ![p 0, s]

private lemma intY_off {r : ℝ} (hr : 0 < r) {F : R 2 → ℝ}
    (hF : Continuous F) (hoff : Off (closedBall (0 : R 2) r) F)
    (hzero : ∀ x, ∫ s in (-r)..r, F ![x, s] = 0) :
    Off (closedBall (0 : R 2) r) (intY r F) := by
  intro p hp
  rw [mem_closedBall_r2_iff, not_and_or, not_le, not_le] at hp
  unfold intY
  rcases hp with hx | hy
  · refine intervalIntegral_eq_zero_of_eq_zero fun s _ => ?_
    exact hoff ![p 0, s] fun hm => not_le_of_gt hx ((mem_closedBall_r2_iff ![p 0, s]).mp hm).1
  · rcases lt_or_ge (p 1) (-r) with hlt | hge
    · refine intervalIntegral_eq_zero_of_eq_zero fun s hs => ?_
      have hs1 : s ≤ -r := by rw [uIcc_of_ge hlt.le] at hs; exact hs.2
      exact off_continuous_boundary_y hr hF hoff (p 0) s (by rw [abs_of_neg (by linarith)]; linarith)
    · have hgt : r < p 1 := by
        rcases lt_or_ge (p 1) 0 with hneg | hnn
        · rw [abs_of_neg hneg] at hy; linarith
        · rwa [abs_of_nonneg hnn] at hy
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hF.comp (contDiff_slice_y (p 0)).continuous).intervalIntegrable (μ := volume) (-r) r)
        ((hF.comp (contDiff_slice_y (p 0)).continuous).intervalIntegrable (μ := volume) r (p 1))
      dsimp only [Function.comp_def] at hsplit
      rw [← hsplit, hzero (p 0), zero_add]
      refine intervalIntegral_eq_zero_of_eq_zero fun s hs => ?_
      have hs1 : r ≤ s := by rw [uIcc_of_le hgt.le] at hs; exact hs.1
      exact off_continuous_boundary_y hr hF hoff (p 0) s (by rw [abs_of_pos (by linarith)]; exact hs1)

private lemma intY_hasFDerivAt (r : ℝ) {F : R 2 → ℝ} (hF : ContDiff ℝ ∞ F) (p : R 2) :
    HasFDerivAt (intY r F) ((intY r (d1 0 F) p) • pr2 0 + (F p) • pr2 1) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let L : R 2 →L[ℝ] ℝ := (intY r (d1 0 F) p) • pr2 0 + (F p) • pr2 1
  let rad : ℝ := |p 0| + |p 1| + |r| + 2
  let K : Set (R 2) := closedBall (0 : R 2) rad
  have hK : IsCompact K := isCompact_closedBall 0 rad
  have hucF : UniformContinuousOn F K := hK.uniformContinuousOn_of_continuous hF.continuous.continuousOn
  have hucD : UniformContinuousOn (d1 0 F) K :=
    hK.uniformContinuousOn_of_continuous (contDiff_d1 hF 0).continuous.continuousOn
  have hc1 : 0 < c / 2 := half_pos hc
  have hc2 : 0 < c / (2 * (|p 1 + r| + 1)) := by positivity
  obtain ⟨δ1, hδ1, hF_uc⟩ := Metric.uniformContinuousOn_iff.mp hucF (c / 2) hc1
  obtain ⟨δ2, hδ2, hD_uc⟩ := Metric.uniformContinuousOn_iff.mp hucD (c / (2 * (|p 1 + r| + 1))) hc2
  let δ : ℝ := min 1 (min δ1 δ2)
  have hδ : 0 < δ := lt_min one_pos (lt_min hδ1 hδ2)
  filter_upwards [Metric.ball_mem_nhds (0 : R 2) hδ] with h hh
  have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh1 : ‖h‖ < 1 := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hhδ1 : ‖h‖ < δ1 := lt_of_lt_of_le hh_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hhδ2 : ‖h‖ < δ2 := lt_of_lt_of_le hh_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hh0 : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 0
  have hh1' : |h 1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hF.continuous.comp (contDiff_slice_y (p 0 + h 0)).continuous).intervalIntegrable (μ := volume) (-r) (p 1))
    ((hF.continuous.comp (contDiff_slice_y (p 0 + h 0)).continuous).intervalIntegrable (μ := volume) (p 1) (p 1 + h 1))
  have hdiff_eq :
      intY r F (p + h) - intY r F p - L h =
        (∫ s in (-r)..(p 1), (F ![p 0 + h 0, s] - F ![p 0, s] - d1 0 F ![p 0, s] * h 0)) +
        (∫ s in (p 1)..(p 1 + h 1), (F ![p 0 + h 0, s] - F p)) := by
    have h1 : intY r F (p + h) =
        (∫ s in (-r)..(p 1), F ![p 0 + h 0, s]) + ∫ s in (p 1)..(p 1 + h 1), F ![p 0 + h 0, s] := by
      unfold intY; simpa [Pi.add_apply] using hsplit.symm
    have h2 : L h = (∫ s in (-r)..(p 1), d1 0 F ![p 0, s] * h 0) +
        (∫ _ in (p 1)..(p 1 + h 1), F p) := by
      simp only [L, pr2, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, intY, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, add_sub_cancel_left]
      ring
    rw [h1, h2]
    have hiA : IntervalIntegrable (fun s => F ![p 0 + h 0, s]) volume (-r) (p 1) :=
      (hF.continuous.comp (contDiff_slice_y (p 0 + h 0)).continuous).intervalIntegrable (-r) (p 1)
    have hiB : IntervalIntegrable (fun s => F ![p 0, s]) volume (-r) (p 1) :=
      (hF.continuous.comp (contDiff_slice_y (p 0)).continuous).intervalIntegrable (-r) (p 1)
    have hiC : IntervalIntegrable (fun s => d1 0 F ![p 0, s] * h 0) volume (-r) (p 1) :=
      (((contDiff_d1 hF 0).continuous.comp (contDiff_slice_y (p 0)).continuous).mul
        continuous_const).intervalIntegrable (-r) (p 1)
    have hiD : IntervalIntegrable (fun s => F ![p 0 + h 0, s]) volume (p 1) (p 1 + h 1) :=
      (hF.continuous.comp (contDiff_slice_y (p 0 + h 0)).continuous).intervalIntegrable (p 1) (p 1 + h 1)
    rw [intervalIntegral.integral_sub (hiA.sub hiB) hiC, intervalIntegral.integral_sub hiA hiB,
      intervalIntegral.integral_sub hiD intervalIntegrable_const]
    unfold intY; ring
  rw [hdiff_eq]
  -- Bound Term 1 by `(c / 2) * ‖h‖`:
  have hterm1 : ‖∫ s in (-r)..(p 1), (F ![p 0 + h 0, s] - F ![p 0, s] - d1 0 F ![p 0, s] * h 0)‖ ≤
      (c / 2) * ‖h‖ := by
    have hbd1 : ∀ s ∈ uIoc (-r) (p 1),
        ‖F ![p 0 + h 0, s] - F ![p 0, s] - d1 0 F ![p 0, s] * h 0‖ ≤
          (c / (2 * (|p 1 + r| + 1))) * |h 0| := fun s hs => by
      have hs_le : |s| ≤ |p 1| + |r| := by
        have hu := uIoc_subset_uIcc hs
        rcases le_total (-r) (p 1) with hle | hle
        · rw [uIcc_of_le hle] at hu
          exact abs_le.mpr ⟨by linarith [le_abs_self r, abs_nonneg (p 1), hu.1],
            by linarith [le_abs_self (p 1), abs_nonneg r, hu.2]⟩
        · rw [uIcc_of_ge hle] at hu
          exact abs_le.mpr ⟨by linarith [neg_abs_le (p 1), abs_nonneg r, hu.1],
            by linarith [neg_abs_le r, abs_nonneg (p 1), hu.2]⟩
      have hftc : F ![p 0 + h 0, s] - F ![p 0, s] =
          ∫ u in (0 : ℝ)..(h 0), d1 0 F ![p 0 + u, s] := by
        have hhas : ∀ u ∈ uIcc (0 : ℝ) (h 0),
            HasDerivAt (fun t => F ![p 0 + t, s]) (d1 0 F ![p 0 + u, s]) u := fun u _ => by
          have h1 := ((hF.differentiable (by simp) ![p 0 + u, s]).hasFDerivAt.comp_hasDerivAt (p 0 + u)
            (hasDerivAt_slice_x (p 0 + u) s)).comp u ((hasDerivAt_id u).const_add (p 0))
          simpa [Function.comp_def, d1] using h1
        have hint : IntervalIntegrable (fun u => d1 0 F ![p 0 + u, s]) volume 0 (h 0) :=
          (((contDiff_d1 hF 0).continuous.comp (contDiff_slice_x s).continuous).comp
            (continuous_const.add continuous_id)).intervalIntegrable 0 (h 0)
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint).symm
      have hsub_eq : F ![p 0 + h 0, s] - F ![p 0, s] - d1 0 F ![p 0, s] * h 0 =
          ∫ u in (0 : ℝ)..(h 0), (d1 0 F ![p 0 + u, s] - d1 0 F ![p 0, s]) := by
        have hint : IntervalIntegrable (fun u => d1 0 F ![p 0 + u, s]) volume 0 (h 0) :=
          (((contDiff_d1 hF 0).continuous.comp (contDiff_slice_x s).continuous).comp
            (continuous_const.add continuous_id)).intervalIntegrable (μ := volume) 0 (h 0)
        rw [hftc, intervalIntegral.integral_sub hint intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      rw [hsub_eq]
      have hin : ∀ u ∈ uIoc (0 : ℝ) (h 0),
          ‖d1 0 F ![p 0 + u, s] - d1 0 F ![p 0, s]‖ ≤ c / (2 * (|p 1 + r| + 1)) := fun u hu => by
        have hu_le : |u| ≤ |h 0| := by
          have hu' := uIoc_subset_uIcc hu
          rcases le_total 0 (h 0) with h0 | h0
          · rw [uIcc_of_le h0] at hu'; rw [abs_of_nonneg hu'.1, abs_of_nonneg h0]; exact hu'.2
          · rw [uIcc_of_ge h0] at hu'; rw [abs_of_nonpos hu'.2, abs_of_nonpos h0]; linarith [hu'.1]
        have hq1 : (![p 0 + u, s] : R 2) ∈ K := (mem_closedBall_r2_iff _).mpr
          ⟨by simp only [Matrix.cons_val_zero]; linarith [abs_add_le (p 0) u, abs_nonneg (p 1), abs_nonneg r],
           by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [abs_nonneg (p 0)]⟩
        have hq2 : (![p 0, s] : R 2) ∈ K := (mem_closedBall_r2_iff _).mpr
          ⟨by simp only [Matrix.cons_val_zero]; linarith [abs_nonneg (p 1), abs_nonneg r],
           by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [abs_nonneg (p 0)]⟩
        have hdist : dist (![p 0 + u, s] : R 2) ![p 0, s] < δ2 := by
          rw [dist_eq_norm]
          have hle : ‖(![p 0 + u, s] : R 2) - ![p 0, s]‖ ≤ |u| :=
            (pi_norm_le_iff_of_nonneg (abs_nonneg u)).mpr fun i => by fin_cases i <;> simp
          linarith
        have hlt := hD_uc _ hq1 _ hq2 hdist
        rw [dist_eq_norm] at hlt
        exact hlt.le
      simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hin
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd1
    have hsub : p 1 - -r = p 1 + r := by ring
    rw [hsub] at hnorm
    have hfrac : |p 1 + r| / (|p 1 + r| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc ‖∫ s in (-r)..(p 1), (F ![p 0 + h 0, s] - F ![p 0, s] - d1 0 F ![p 0, s] * h 0)‖
        ≤ (c / (2 * (|p 1 + r| + 1))) * |h 0| * |p 1 + r| := hnorm
      _ = (c / 2) * (|p 1 + r| / (|p 1 + r| + 1)) * |h 0| := by field_simp
      _ ≤ (c / 2) * 1 * ‖h‖ := by
          have h1 : (c / 2) * (|p 1 + r| / (|p 1 + r| + 1)) ≤ (c / 2) * 1 :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
          exact mul_le_mul h1 hh0 (abs_nonneg _) (by positivity)
      _ = (c / 2) * ‖h‖ := by ring
  -- Bound Term 2 by `(c / 2) * ‖h‖`:
  have hterm2 : ‖∫ s in (p 1)..(p 1 + h 1), (F ![p 0 + h 0, s] - F p)‖ ≤ (c / 2) * ‖h‖ := by
    have hbd2 : ∀ s ∈ uIoc (p 1) (p 1 + h 1), ‖F ![p 0 + h 0, s] - F p‖ ≤ c / 2 := fun s hs => by
      have hs_diff : |s - p 1| ≤ |h 1| := by
        have hu := uIoc_subset_uIcc hs
        rcases le_total 0 (h 1) with h1 | h1
        · rw [uIcc_of_le (by linarith)] at hu
          rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg h1]; linarith [hu.2]
        · rw [uIcc_of_ge (by linarith)] at hu
          rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos h1]; linarith [hu.1]
      have hq1 : (![p 0 + h 0, s] : R 2) ∈ K := (mem_closedBall_r2_iff _).mpr
        ⟨by simp only [Matrix.cons_val_zero]; linarith [abs_add_le (p 0) (h 0), abs_nonneg (p 1), abs_nonneg r],
         by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            have : |s| ≤ |p 1| + |s - p 1| := by simpa [add_sub_cancel] using abs_add_le (p 1) (s - p 1)
            linarith [abs_nonneg (p 0), abs_nonneg r]⟩
      have hq2 : p ∈ K := (mem_closedBall_r2_iff p).mpr
        ⟨by linarith [abs_nonneg (p 1), abs_nonneg r], by linarith [abs_nonneg (p 0), abs_nonneg r]⟩
      have hdist : dist (![p 0 + h 0, s] : R 2) p < δ1 := by
        rw [dist_eq_norm]
        have hle : ‖(![p 0 + h 0, s] : R 2) - p‖ ≤ ‖h‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr fun i => by
            fin_cases i
            · change |p 0 + h 0 - p 0| ≤ ‖h‖; rw [add_sub_cancel_left]; exact hh0
            · change |s - p 1| ≤ ‖h‖; exact hs_diff.trans hh1'
        linarith
      have hlt := hF_uc _ hq1 _ hq2 hdist
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd2
    rw [add_sub_cancel_left] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left hh1' (by positivity))
  exact (norm_add_le _ _).trans (by linarith)

private lemma intY_fderiv_eq (r : ℝ) {F : R 2 → ℝ} (hF : ContDiff ℝ ∞ F) :
    fderiv ℝ (intY r F) = fun p => (intY r (d1 0 F) p) • pr2 0 + (F p) • pr2 1 :=
  funext fun p => (intY_hasFDerivAt r hF p).fderiv

private lemma intY_d1_one (r : ℝ) {F : R 2 → ℝ} (hF : ContDiff ℝ ∞ F) (p : R 2) :
    d1 1 (intY r F) p = F p := by
  rw [d1, intY_fderiv_eq r hF]
  simp [pr2, basisVector]

private lemma intY_d1_zero_integral (r : ℝ) {F : R 2 → ℝ} (hF : ContDiff ℝ ∞ F)
    (hzero : ∀ x, ∫ s in (-r)..r, F ![x, s] = 0) (x : ℝ) :
    ∫ s in (-r)..r, d1 0 F ![x, s] = 0 := by
  have hconst : (fun t : ℝ => intY r F ![t, r]) = fun _ => 0 := funext fun t => hzero t
  have h1 := ((intY_hasFDerivAt r hF ![x, r]).comp_hasDerivAt x (hasDerivAt_slice_x x r)).deriv
  change deriv (fun t : ℝ => intY r F ![t, r]) x = _ at h1
  have h2 : deriv (fun t : ℝ => intY r F ![t, r]) x = 0 := by rw [hconst, deriv_const]
  rw [h2] at h1
  simpa [pr2, basisVector, intY] using h1.symm

private lemma intY_contDiff (r : ℝ) : ∀ (n : ℕ) (F : R 2 → ℝ), ContDiff ℝ ∞ F →
    ContDiff ℝ (n : WithTop ℕ∞) (intY r F) := by
  intro n
  induction n with
  | zero =>
    intro F hF
    exact contDiff_zero.mpr (Differentiable.continuous fun p => (intY_hasFDerivAt r hF p).differentiableAt)
  | succ k ih =>
    intro F hF
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (intY_hasFDerivAt r hF p).differentiableAt, fun h => by simp at h, ?_⟩
    rw [intY_fderiv_eq r hF]
    exact ((ih (d1 0 F) (contDiff_d1 hF 0)).smul contDiff_const).add
      ((hF.of_le (WithTop.coe_le_coe.mpr le_top)).smul contDiff_const)

private lemma intY_contDiff_infty (r : ℝ) {F : R 2 → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (intY r F) :=
  contDiff_infty.mpr fun n => intY_contDiff r n F hF

private lemma intY_small {r : ℝ} (hr : 0 < r) :
    ∀ (s : ℕ) (F : R 2 → ℝ), ContDiff ℝ ∞ F → Off (closedBall (0 : R 2) r) F →
      (∀ x, ∫ s in (-r)..r, F ![x, s] = 0) →
      ∀ B : ℝ, 0 ≤ B → Small s F B →
      Small s (intY r F) (((2 * r + 1) * 2 ^ s) * B) := by
  intro s
  induction s with
  | zero =>
    intro F hF hoff hzero B hB hsm p j hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    by_cases hp : p ∈ closedBall (0 : R 2) r
    · have hp1 : |p 1| ≤ r := ((mem_closedBall_r2_iff p).mp hp).2
      have hbd : ∀ s ∈ uIoc (-r) (p 1), ‖F ![p 0, s]‖ ≤ B := fun s _ => by
        simpa [norm_iteratedFDeriv_zero] using hsm ![p 0, s] 0 le_rfl
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |p 1 - -r| ≤ 2 * r := by
        rw [sub_neg_eq_add]
        have := abs_le.mp hp1
        rw [abs_of_nonneg (by linarith)]; linarith
      calc ‖intY r F p‖ ≤ B * |p 1 - -r| := hnorm
        _ ≤ B * (2 * r) := mul_le_mul_of_nonneg_left hlen hB
        _ ≤ (2 * r + 1) * B := by nlinarith
    · rw [intY_off hr hF.continuous hoff hzero p hp, norm_zero]
      exact mul_nonneg (by linarith) hB
  | succ k ih =>
    intro F hF hoff hzero B hB hsm
    have h0 : ∀ p, ‖intY r F p‖ ≤ ((2 * r + 1) * 2 ^ (k + 1)) * B := fun p => by
      have hbase := (ih F hF hoff hzero B hB (hsm.mono (Nat.le_succ k) le_rfl)) p 0 (Nat.zero_le k)
      rw [norm_iteratedFDeriv_zero] at hbase
      have hpow : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      exact hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) hB)
    have hD0_sm : Small k (intY r (d1 0 F)) (((2 * r + 1) * 2 ^ k) * B) :=
      ih (d1 0 F) (contDiff_d1 hF 0) (off_d1 isClosed_closedBall hoff 0)
        (intY_d1_zero_integral r hF hzero) B hB (small_d1 hF hsm 0)
    have hF_sm : Small k F B := hsm.mono (Nat.le_succ k) le_rfl
    have hfd_sm : Small k (fderiv ℝ (intY r F)) (((2 * r + 1) * 2 ^ k) * B + B) := by
      rw [intY_fderiv_eq r hF]
      exact small_add ((intY_contDiff_infty r (contDiff_d1 hF 0)).smul contDiff_const)
        (hF.smul contDiff_const)
        (small_smul_clm (intY_contDiff_infty r (contDiff_d1 hF 0)) hD0_sm (pr2 0) (norm_pr2_le_one 0))
        (small_smul_clm hF hF_sm (pr2 1) (norm_pr2_le_one 1))
    have hle : ((2 * r + 1) * 2 ^ k) * B + B ≤ ((2 * r + 1) * 2 ^ (k + 1)) * B := by
      have h1 : 1 ≤ (2 * r + 1) * (2 : ℝ) ^ k := by
        have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      rw [pow_succ]; nlinarith
    exact (small_of_fderiv h0 (hfd_sm.mono le_rfl hle)).mono le_rfl (by simp)

/-- Weighted `y`-integral `intTotY r w F x = ∫ s in (-r)..r, w s * F ![x, s]`. -/
def intTotY (r : ℝ) (w : ℝ → ℝ) (F : R 2 → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (-r)..r, w s * F ![x, s]

private lemma intTotY_hasDerivAt (r : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {F : R 2 → ℝ} (hF : ContDiff ℝ ∞ F) (x : ℝ) :
    HasDerivAt (intTotY r w F) (intTotY r w (d1 0 F) x) x := by
  let G : R 2 → ℝ := fun p => w (p 1) * F p
  have hG : ContDiff ℝ ∞ G := (hw.comp (contDiff_apply ℝ _ 1)).mul hF
  have hd0G : d1 0 G = fun p => w (p 1) * d1 0 F p := funext fun p => by
    have h1 := d1_fun_mul (hw.comp (contDiff_apply ℝ _ 1) |>.differentiable (by simp) p)
      (hF.differentiable (by simp) p) 0
    have hw0 : d1 0 (w ∘ fun f : R 2 => f 1) p = 0 := by
      have hd := d1_zero_eq_deriv (hw.comp (contDiff_apply ℝ _ 1)) (p 0) (p 1)
      rw [r2_eta] at hd
      rw [← hd]
      exact deriv_const (p 0) (w (p 1))
    change d1 0 (fun y => (w ∘ fun f : R 2 => f 1) y * F y) p = w (p 1) * d1 0 F p
    rw [h1, hw0, zero_mul, zero_add]
    rfl
  have hcomp := (intY_hasFDerivAt r hG ![x, r]).comp_hasDerivAt x (hasDerivAt_slice_x x r)
  have hfun : (intY r G ∘ fun t : ℝ => (![t, r] : R 2)) = intTotY r w F := rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  simp [pr2, basisVector, intY, hd0G, intTotY]

private lemma intTotY_contDiff (r : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∀ (n : ℕ) (F : R 2 → ℝ), ContDiff ℝ ∞ F →
      ContDiff ℝ (n : WithTop ℕ∞) (intTotY r w F) := by
  intro n
  induction n with
  | zero =>
    intro F hF
    exact contDiff_zero.mpr (Differentiable.continuous fun x => (intTotY_hasDerivAt r hw hF x).differentiableAt)
  | succ k ih =>
    intro F hF
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (intTotY_hasDerivAt r hw hF x).differentiableAt, fun h => by simp at h, ?_⟩
    have hderiv : deriv (intTotY r w F) = intTotY r w (d1 0 F) :=
      funext fun x => (intTotY_hasDerivAt r hw hF x).deriv
    rw [hderiv]
    exact ih (d1 0 F) (contDiff_d1 hF 0)

private lemma intTotY_contDiff_infty (r : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {F : R 2 → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (intTotY r w F) :=
  contDiff_infty.mpr fun n => intTotY_contDiff r hw n F hF

private lemma intTotY_iteratedDeriv {r : ℝ} (hr : 0 < r) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∀ (j : ℕ) (F : R 2 → ℝ), ContDiff ℝ ∞ F → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
      (∀ s ∈ Icc (-r) r, |w s| ≤ M) → Small j F B →
      ∀ x : ℝ, |iteratedDeriv j (intTotY r w F) x| ≤ (2 * r * M) * B := by
  intro j
  induction j with
  | zero =>
    intro F hF B M hB hM hwM hsm x
    rw [iteratedDeriv_zero]
    have hbd : ∀ s ∈ uIoc (-r) r, ‖w s * F ![x, s]‖ ≤ M * B := fun s hs => by
      have hsIcc : s ∈ Icc (-r) r := by
        rw [← uIcc_of_le (show -r ≤ r by linarith)]; exact uIoc_subset_uIcc hs
      have hws : |w s| ≤ M := hwM s hsIcc
      have hFs : |F ![x, s]| ≤ B := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hsm ![x, s] 0 le_rfl
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hws hFs (abs_nonneg _) hM
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, show r - -r = 2 * r by ring, abs_of_pos (by linarith : 0 < 2 * r)] at hnorm
    unfold intTotY
    linarith
  | succ k ih =>
    intro F hF B M hB hM hwM hsm x
    have hderiv : deriv (intTotY r w F) = intTotY r w (d1 0 F) :=
      funext fun u => (intTotY_hasDerivAt r hw hF u).deriv
    rw [iteratedDeriv_succ', hderiv]
    exact ih (d1 0 F) (contDiff_d1 hF 0) B M hB hM hwM (small_d1 hF hsm 0) x

private lemma intTotY_off {r : ℝ} {w : ℝ → ℝ} {F : R 2 → ℝ}
    (hoff : Off (closedBall (0 : R 2) r) F) (x : ℝ) (hx : r < |x|) :
    intTotY r w F x = 0 := by
  unfold intTotY
  refine intervalIntegral_eq_zero_of_eq_zero fun s _ => ?_
  have hF0 : F ![x, s] = 0 :=
    hoff ![x, s] fun hm => not_le_of_gt hx ((mem_closedBall_r2_iff ![x, s]).mp hm).1
  rw [hF0, mul_zero]

/-- 1D primitive `prim1D r g x = ∫ t in (-r)..x, g t`. -/
def prim1D (r : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (-r)..x, g t

private lemma prim1D_hasDerivAt (r : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    HasDerivAt (prim1D r g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable (-r) x)
    (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuous.continuousAt

private lemma prim1D_contDiff (r : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (prim1D r g) :=
  contDiff_infty_iff_deriv.mpr ⟨fun x => (prim1D_hasDerivAt r hg x).differentiableAt,
    by rw [show deriv (prim1D r g) = g from funext fun x => (prim1D_hasDerivAt r hg x).deriv]; exact hg⟩

private lemma prim1D_off {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hoff : ∀ t, r < |t| → g t = 0) (hzero : ∫ t in (-r)..r, g t = 0)
    (x : ℝ) (hx : r < |x|) : prim1D r g x = 0 := by
  unfold prim1D
  rcases lt_or_ge x (-r) with hlt | hge
  · refine intervalIntegral_eq_zero_of_eq_zero fun t ht => ?_
    have ht1 : t ≤ -r := by rw [uIcc_of_ge hlt.le] at ht; exact ht.2
    exact off_1d_boundary hr hg.continuous hoff t (by rw [abs_of_neg (by linarith)]; linarith)
  · have hgt : r < x := by
      rcases lt_or_ge x 0 with hneg | hnn
      · rw [abs_of_neg hneg] at hx; linarith
      · rwa [abs_of_nonneg hnn] at hx
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable (μ := volume) (-r) r)
      (hg.continuous.intervalIntegrable (μ := volume) r x)
    rw [← hsplit, hzero, zero_add]
    refine intervalIntegral_eq_zero_of_eq_zero fun t ht => ?_
    have ht1 : r ≤ t := by rw [uIcc_of_le hgt.le] at ht; exact ht.1
    exact off_1d_boundary hr hg.continuous hoff t (by rw [abs_of_pos (by linarith)]; exact ht1)

private lemma prim1D_iteratedDeriv_bound {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hoff : ∀ t, r < |t| → g t = 0) (hzero : ∫ t in (-r)..r, g t = 0)
    {s : ℕ} {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, ∀ j ≤ s, |iteratedDeriv j g x| ≤ M)
    (x : ℝ) (j : ℕ) (hj : j ≤ s) :
    |iteratedDeriv j (prim1D r g) x| ≤ max (2 * r) 1 * M := by
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    by_cases hx : |x| ≤ r
    · have h1 : ∀ t ∈ uIoc (-r) x, ‖g t‖ ≤ M := fun t _ => by
        simpa [iteratedDeriv_zero, Real.norm_eq_abs] using hbd t 0 (Nat.zero_le s)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rw [Real.norm_eq_abs] at hnorm
      have hlen : |x - -r| ≤ 2 * r := by
        rw [sub_neg_eq_add, abs_of_nonneg (by linarith [(abs_le.mp hx).1])]; linarith [(abs_le.mp hx).2]
      calc |prim1D r g x| ≤ M * |x - -r| := hnorm
        _ ≤ M * (2 * r) := mul_le_mul_of_nonneg_left hlen hM
        _ = (2 * r) * M := mul_comm _ _
        _ ≤ max (2 * r) 1 * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM
    · rw [prim1D_off hr hg hoff hzero x (lt_of_not_ge hx), abs_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hM
  | succ k =>
    have hderiv : deriv (prim1D r g) = g := funext fun u => (prim1D_hasDerivAt r hg u).deriv
    rw [iteratedDeriv_succ', hderiv]
    exact (hbd x k (by omega)).trans (by
      simpa using mul_le_mul_of_nonneg_right (le_max_right (2 * r) 1) hM)

end Primitives

/-! ### 4. Exact Zero-Loss Tame 2D Strain Potential Theorem -/

section StrainPotential2D

/-- Existence of a smooth even bump `φ : ℝ → ℝ` supported inside `(-r/2, r/2)` with
`∫_{-r}^r φ = 1`, `∫_{-r}^r t φ(t) = 0`, `∫_{-r}^r (-φ') = 0`, `∫_{-r}^r t (-φ'(t)) = 1`. -/
private lemma exists_moment_bump {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ t, r / 2 ≤ |t| → φ t = 0) ∧
      (∫ t in (-r)..r, φ t) = 1 ∧
      (∫ t in (-r)..r, t * φ t) = 0 ∧
      (∫ t in (-r)..r, deriv φ t) = 0 ∧
      (∫ t in (-r)..r, t * deriv φ t) = -1 := by
  let β : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let β₀ : ℝ → ℝ := fun t => β t + β (-t)
  have hβ₀_cd : ContDiff ℝ ∞ β₀ := β.contDiff.add (β.contDiff.comp contDiff_neg)
  have hβ₀_nn (t : ℝ) : 0 ≤ β₀ t := add_nonneg β.nonneg β.nonneg
  have hβ₀_even (t : ℝ) : β₀ (-t) = β₀ t := by simp [β₀, add_comm]
  have hβ₀_off (t : ℝ) (ht : r / 2 ≤ |t|) : β₀ t = 0 := by
    have h1 : β t = 0 := β.zero_of_le_dist (by simpa [β, Real.dist_eq] using ht)
    have h2 : β (-t) = 0 := β.zero_of_le_dist (by simpa [β, Real.dist_eq] using ht)
    simp [β₀, h1, h2]
  have hI_pos : 0 < ∫ t in (-r)..r, β₀ t := by
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hβ₀_cd.continuous.intervalIntegrable (μ := volume) (-r) (-(r / 4)))
      (hβ₀_cd.continuous.intervalIntegrable (μ := volume) (-(r / 4)) (r / 4))
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hβ₀_cd.continuous.intervalIntegrable (μ := volume) (-r) (r / 4))
      (hβ₀_cd.continuous.intervalIntegrable (μ := volume) (r / 4) r)
    have hnn1 : 0 ≤ ∫ t in (-r)..(-(r / 4)), β₀ t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => hβ₀_nn t
    have hnn3 : 0 ≤ ∫ t in (r / 4)..r, β₀ t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => hβ₀_nn t
    have hmid : 0 < ∫ t in (-(r / 4))..(r / 4), β₀ t := by
      have hge : ∀ t ∈ Icc (-(r / 4)) (r / 4), (2 : ℝ) ≤ β₀ t := fun t ht => by
        have h1 : β t = 1 := β.one_of_mem_closedBall (by
          change dist t 0 ≤ r / 4; rw [Real.dist_eq, sub_zero, abs_le]; exact ht)
        have h2 : β (-t) = 1 := β.one_of_mem_closedBall (by
          change dist (-t) 0 ≤ r / 4; rw [Real.dist_eq, sub_zero, abs_neg, abs_le]; exact ht)
        simp [β₀, h1, h2]
        norm_num
      have hle := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hβ₀_cd.continuous.intervalIntegrable (μ := volume) (-(r / 4)) (r / 4)) hge
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    linarith
  let I : ℝ := ∫ t in (-r)..r, β₀ t
  let φ : ℝ → ℝ := fun t => β₀ t / I
  have hφ_cd : ContDiff ℝ ∞ φ := hβ₀_cd.div_const I
  have hφ_off (t : ℝ) (ht : r / 2 ≤ |t|) : φ t = 0 := by simp [φ, hβ₀_off t ht]
  have hφ_int : ∫ t in (-r)..r, φ t = 1 := by
    simp only [φ, div_eq_mul_inv, intervalIntegral.integral_mul_const]
    exact mul_inv_cancel₀ hI_pos.ne'
  have hφ_odd : ∫ t in (-r)..r, t * φ t = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun t => t * φ t) (a := -r) (b := r)
    have heq : (fun t : ℝ => (-t) * φ (-t)) = fun t => -(t * φ t) := funext fun t => by
      simp [φ, hβ₀_even t]
    simp only [neg_neg] at hcomp
    rw [heq, intervalIntegral.integral_neg] at hcomp
    linarith
  have hφ_d : ∫ t in (-r)..r, deriv φ t = 0 :=
    integral_deriv_vanish hr hφ_cd fun t ht => hφ_off t (by linarith)
  have hφ_td : ∫ t in (-r)..r, t * deriv φ t = -1 := by
    have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable top_ne_zero_enat
    have hprod : ∀ t, deriv (fun u => u * φ u) t = φ t + t * deriv φ t := fun t => by
      have hd : HasDerivAt (fun u => u * φ u) (1 * φ t + t * deriv φ t) t :=
        (hasDerivAt_id t).mul (hφ_diff t).hasDerivAt
      simpa [one_mul] using hd.deriv
    have h0 : ∫ t in (-r)..r, deriv (fun u => u * φ u) t = 0 :=
      integral_deriv_vanish hr (contDiff_id.mul hφ_cd) fun t ht => by
        rw [hφ_off t (by linarith), mul_zero]
    simp_rw [hprod] at h0
    have hiφ : IntervalIntegrable φ volume (-r) r :=
      hφ_cd.continuous.intervalIntegrable (μ := volume) (-r) r
    have hiφ' : IntervalIntegrable (fun t => t * deriv φ t) volume (-r) r :=
      (continuous_id.mul (contDiff_infty_iff_deriv.mp hφ_cd).2.continuous).intervalIntegrable (μ := volume) (-r) r
    rw [intervalIntegral.integral_add hiφ hiφ', hφ_int] at h0
    linarith
  exact ⟨φ, hφ_cd, hφ_off, hφ_int, hφ_odd, hφ_d, hφ_td⟩

/-- **Exact zero-loss tame 2D strain potential theorem**:
for any `r > 0` and any regularity order `s : ℕ`, there exists a constant `C > 0` such that
EVERY smooth `f : R 2 → ℝ` supported in `closedBall 0 r = [-r, r]²` with vanishing 3 affine
moments admits a smooth symmetric matrix field `e : R 2 → Mat 2` with:
1. `Off (closedBall 0 r) e`,
2. `-C₂(e)_{01,01} = f` identically on `ℝ²`,
3. `Small s f B → Small s e (C * B)` (ZERO loss of derivatives!). -/
theorem strain_potential_2d {r : ℝ} (hr : 0 < r) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : R 2 → ℝ}, ContDiff ℝ ∞ f → Off (closedBall (0 : R 2) r) f →
        (∫ x in (-r)..r, ∫ y in (-r)..r, f ![x, y]) = 0 →
        (∫ x in (-r)..r, ∫ y in (-r)..r, x * f ![x, y]) = 0 →
        (∫ x in (-r)..r, ∫ y in (-r)..r, y * f ![x, y]) = 0 →
        ∃ e : R 2 → Mat 2, ContDiff ℝ ∞ e ∧ (∀ p, IsSymMat (e p)) ∧
          Off (closedBall (0 : R 2) r) e ∧
          (∀ p, -C2 e p 0 1 0 1 = f p) ∧
          ∀ B : ℝ, 0 ≤ B → Small s f B → Small s e (C * B) := by
  obtain ⟨φ, hφ_cd, hφ_off, hφ_int, hφ_odd, hφ_d, hφ_td⟩ := exists_moment_bump hr
  have hφ'_cd : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ_cd).2
  have hφ'_off (t : ℝ) (ht : r / 2 < |t|) : deriv φ t = 0 := by
    have hopen : IsOpen {u : ℝ | r / 2 < |u|} := isOpen_lt continuous_const continuous_abs
    have hev : φ =ᶠ[𝓝 t] 0 := by
      filter_upwards [hopen.mem_nhds ht] with u hu; exact hφ_off u hu.le
    rw [hev.deriv_eq]
    change deriv (fun _ => (0 : ℝ)) t = 0
    exact deriv_const t 0
  -- Uniform `C^s` bound `Mφ ≥ 1` for `φ` and `deriv φ` on `ℝ`:
  have hex_Mφ : ∃ Mφ : ℝ, 1 ≤ Mφ ∧
      (∀ t, ∀ j ≤ s, |iteratedDeriv j φ t| ≤ Mφ) ∧
      (∀ t, ∀ j ≤ s, |iteratedDeriv j (deriv φ) t| ≤ Mφ) := by
    have hbd_1d (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hoff : ∀ t, r < |t| → ψ t = 0) :
        ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |iteratedDeriv j ψ t| ≤ M := fun j => by
      have hcd : ContDiff ℝ ∞ (iteratedDeriv j ψ) := by
        induction j with
        | zero => simpa using hψ
        | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
      obtain ⟨t0, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by linarith, by linarith⟩ : (Icc (-r) r).Nonempty)
        hcd.continuous.abs.continuousOn
      refine ⟨|iteratedDeriv j ψ t0|, abs_nonneg _, fun t => ?_⟩
      by_cases ht : |t| ≤ r
      · exact hmax (abs_le.mp ht)
      · have hopen : IsOpen {u : ℝ | r < |u|} := isOpen_lt continuous_const continuous_abs
        have hev : ψ =ᶠ[𝓝 t] 0 := by
          filter_upwards [hopen.mem_nhds (lt_of_not_ge ht)] with u hu; exact hoff u hu
        have hz : iteratedDeriv j ψ t = 0 := by
          have : iteratedDeriv j ψ =ᶠ[𝓝 t] iteratedDeriv j (0 : ℝ → ℝ) :=
            hev.iteratedDeriv j
          rw [this.self_of_nhds, iteratedDeriv_const_zero]
        rw [hz, abs_zero]; exact abs_nonneg _
    choose M1 hM1_nn hM1 using hbd_1d φ hφ_cd fun t ht => hφ_off t (by linarith)
    choose M2 hM2_nn hM2 using hbd_1d (deriv φ) hφ'_cd fun t ht => hφ'_off t (by linarith)
    let Mφ : ℝ := 1 + ∑ j ∈ Finset.range (s + 1), (M1 j + M2 j)
    refine ⟨Mφ, ?_, fun t j hj => ?_, fun t j hj => ?_⟩
    · have hsum : 0 ≤ ∑ j ∈ Finset.range (s + 1), (M1 j + M2 j) :=
        Finset.sum_nonneg fun j _ => add_nonneg (hM1_nn j) (hM2_nn j)
      linarith
    · have hjmem : j ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have h1 : M1 j ≤ M1 j + M2 j := le_add_of_nonneg_right (hM2_nn j)
      have h2 := Finset.single_le_sum (f := fun i => M1 i + M2 i)
        (fun i _ => add_nonneg (hM1_nn i) (hM2_nn i)) hjmem
      exact (hM1 j t).trans (by linarith)
    · have hjmem : j ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have h1 : M2 j ≤ M1 j + M2 j := le_add_of_nonneg_left (hM1_nn j)
      have h2 := Finset.single_le_sum (f := fun i => M1 i + M2 i)
        (fun i _ => add_nonneg (hM1_nn i) (hM2_nn i)) hjmem
      exact (hM2 j t).trans (by linarith)
  obtain ⟨Mφ, hMφ1, hMφ_bd, hMφ'_bd⟩ := hex_Mφ
  let cY : ℝ := (2 * r + 1) * 2 ^ s
  let cP : ℝ := max (2 * r) 1
  let cG0 : ℝ := 2 * r
  let cG1 : ℝ := 2 * r * r
  let cR : ℝ := 1 + 2 ^ s * (cG0 * Mφ) + 2 ^ s * (cG1 * Mφ)
  let cB : ℝ := cY * (cY * cR)
  let cE11 : ℝ := 2 ^ s * ((cP * (cP * cG0)) * Mφ)
  let cE01 : ℝ := (1 / 2) * (2 ^ s * ((cP * cG1) * Mφ))
  let C : ℝ := max cB (max cE11 cE01) + 1
  have hC_pos : 0 < C := by
    have hcR : 0 ≤ cR := by positivity
    have hcB : 0 ≤ cB := by positivity
    have : 0 ≤ max cB (max cE11 cE01) := le_trans hcB (le_max_left _ _)
    linarith
  refine ⟨C, hC_pos, fun {f} hf hoff hm0 hmx hmy => ?_⟩
  let g0 : ℝ → ℝ := intTotY r (fun _ => 1) f
  let g1 : ℝ → ℝ := intTotY r id f
  have hg0_cd : ContDiff ℝ ∞ g0 := intTotY_contDiff_infty r contDiff_const hf
  have hg1_cd : ContDiff ℝ ∞ g1 := intTotY_contDiff_infty r contDiff_id hf
  have hg0_off (x : ℝ) (hx : r < |x|) : g0 x = 0 := intTotY_off hoff x hx
  have hg1_off (x : ℝ) (hx : r < |x|) : g1 x = 0 := intTotY_off hoff x hx
  have hg0_int : ∫ x in (-r)..r, g0 x = 0 := by simpa [g0, intTotY] using hm0
  have hg0_xint : ∫ x in (-r)..r, x * g0 x = 0 := by
    simpa [g0, intTotY, intervalIntegral.integral_const_mul] using hmx
  have hg1_int : ∫ x in (-r)..r, g1 x = 0 := by simpa [g1, intTotY] using hmy
  let rem : R 2 → ℝ := fun p => f p - g0 (p 0) * φ (p 1) + g1 (p 0) * deriv φ (p 1)
  have hR_cd : ContDiff ℝ ∞ rem :=
    (hf.sub ((hg0_cd.comp (contDiff_apply ℝ _ 0)).mul (hφ_cd.comp (contDiff_apply ℝ _ 1)))).add
      ((hg1_cd.comp (contDiff_apply ℝ _ 0)).mul (hφ'_cd.comp (contDiff_apply ℝ _ 1)))
  have hR_off : Off (closedBall (0 : R 2) r) rem := by
    intro p hp
    have hf0 : f p = 0 := hoff p hp
    rw [mem_closedBall_r2_iff, not_and_or, not_le, not_le] at hp
    rcases hp with hx | hy
    · simp [rem, hf0, hg0_off (p 0) hx, hg1_off (p 0) hx]
    · simp [rem, hf0, hφ_off (p 1) (by linarith), hφ'_off (p 1) (by linarith)]
  have hR_y0 (x : ℝ) : ∫ y in (-r)..r, rem ![x, y] = 0 := by
    have hi1 : IntervalIntegrable (fun y => f ![x, y]) volume (-r) r :=
      (hf.continuous.comp (contDiff_slice_y x).continuous).intervalIntegrable (μ := volume) (-r) r
    have hi2 : IntervalIntegrable (fun y => g0 x * φ y) volume (-r) r :=
      (continuous_const.mul hφ_cd.continuous).intervalIntegrable (μ := volume) (-r) r
    have hi3 : IntervalIntegrable (fun y => g1 x * deriv φ y) volume (-r) r :=
      (continuous_const.mul hφ'_cd.continuous).intervalIntegrable (μ := volume) (-r) r
    dsimp only [rem]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hφ_int, hφ_d, mul_one, mul_zero, add_zero]
    have : ∫ y in (-r)..r, f ![x, y] = g0 x := by simp [g0, intTotY]
    rw [this, sub_self]
  have hR_y1 (x : ℝ) : ∫ y in (-r)..r, y * rem ![x, y] = 0 := by
    have hpt (y : ℝ) : y * rem ![x, y] =
        y * f ![x, y] - g0 x * (y * φ y) + g1 x * (y * deriv φ y) := by
      dsimp only [rem]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    simp_rw [hpt]
    have hi1 : IntervalIntegrable (fun y => y * f ![x, y]) volume (-r) r :=
      (continuous_id.mul (hf.continuous.comp (contDiff_slice_y x).continuous)).intervalIntegrable (μ := volume) (-r) r
    have hi2 : IntervalIntegrable (fun y => g0 x * (y * φ y)) volume (-r) r :=
      (continuous_const.mul (continuous_id.mul hφ_cd.continuous)).intervalIntegrable (μ := volume) (-r) r
    have hi3 : IntervalIntegrable (fun y => g1 x * (y * deriv φ y)) volume (-r) r :=
      (continuous_const.mul (continuous_id.mul hφ'_cd.continuous)).intervalIntegrable (μ := volume) (-r) r
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hφ_odd, hφ_td, mul_zero, sub_zero]
    have : ∫ y in (-r)..r, y * f ![x, y] = g1 x := by simp [g1, intTotY]
    rw [this]; ring
  let A : R 2 → ℝ := intY r rem
  have hA_cd : ContDiff ℝ ∞ A := intY_contDiff_infty r hR_cd
  have hA_off : Off (closedBall (0 : R 2) r) A := intY_off hr hR_cd.continuous hR_off hR_y0
  have hA_y0 (x : ℝ) : ∫ y in (-r)..r, A ![x, y] = 0 := by
    have hprod : ∀ y, deriv (fun s => s * A ![x, s]) y = A ![x, y] + y * rem ![x, y] := fun y => by
      have hdA : HasDerivAt (fun s => A ![x, s]) (rem ![x, y]) y := by
        have h1 := (intY_hasFDerivAt r hR_cd ![x, y]).comp_hasDerivAt y (hasDerivAt_slice_y x y)
        change HasDerivAt (fun s => A ![x, s]) _ y at h1
        simpa [pr2, basisVector] using h1
      have hd : HasDerivAt (fun s => s * A ![x, s]) (1 * A ![x, y] + y * rem ![x, y]) y :=
        (hasDerivAt_id y).mul hdA
      simpa [one_mul] using hd.deriv
    have h0 : ∫ y in (-r)..r, deriv (fun s => s * A ![x, s]) y = 0 :=
      integral_deriv_vanish hr (contDiff_id.mul (hA_cd.comp (contDiff_slice_y x)))
        fun y hy => by
          have : A ![x, y] = 0 := hA_off ![x, y] fun hm =>
            not_le_of_gt hy ((mem_closedBall_r2_iff ![x, y]).mp hm).2
          rw [this, mul_zero]
    simp_rw [hprod] at h0
    have hiA : IntervalIntegrable (fun y => A ![x, y]) volume (-r) r :=
      (hA_cd.continuous.comp (contDiff_slice_y x).continuous).intervalIntegrable (μ := volume) (-r) r
    have hiR : IntervalIntegrable (fun y => y * rem ![x, y]) volume (-r) r :=
      (continuous_id.mul (hR_cd.continuous.comp (contDiff_slice_y x).continuous)).intervalIntegrable (μ := volume) (-r) r
    rw [intervalIntegral.integral_add hiA hiR, hR_y1 x, add_zero] at h0
    exact h0
  let Bfn : R 2 → ℝ := intY r A
  have hBfn_cd : ContDiff ℝ ∞ Bfn := intY_contDiff_infty r hA_cd
  have hBfn_off : Off (closedBall (0 : R 2) r) Bfn := intY_off hr hA_cd.continuous hA_off hA_y0
  let H0 : ℝ → ℝ := prim1D r g0
  have hH0_cd : ContDiff ℝ ∞ H0 := prim1D_contDiff r hg0_cd
  have hH0_off : ∀ x, r < |x| → H0 x = 0 := prim1D_off hr hg0_cd hg0_off hg0_int
  have hH0_int : ∫ x in (-r)..r, H0 x = 0 := by
    have hprod : ∀ x, deriv (fun t => t * H0 t) x = H0 x + x * g0 x := fun x => by
      have hd : HasDerivAt (fun t => t * H0 t) (1 * H0 x + x * g0 x) x :=
        (hasDerivAt_id x).mul (prim1D_hasDerivAt r hg0_cd x)
      simpa [one_mul] using hd.deriv
    have h0 : ∫ x in (-r)..r, deriv (fun t => t * H0 t) x = 0 :=
      integral_deriv_vanish hr (contDiff_id.mul hH0_cd) fun x hx => by rw [hH0_off x hx, mul_zero]
    simp_rw [hprod] at h0
    have hiH : IntervalIntegrable H0 volume (-r) r :=
      hH0_cd.continuous.intervalIntegrable (μ := volume) (-r) r
    have hig : IntervalIntegrable (fun x => x * g0 x) volume (-r) r :=
      (continuous_id.mul hg0_cd.continuous).intervalIntegrable (μ := volume) (-r) r
    rw [intervalIntegral.integral_add hiH hig, hg0_xint, add_zero] at h0
    exact h0
  let G0 : ℝ → ℝ := prim1D r H0
  have hG0_cd : ContDiff ℝ ∞ G0 := prim1D_contDiff r hH0_cd
  have hG0_off : ∀ x, r < |x| → G0 x = 0 := prim1D_off hr hH0_cd hH0_off hH0_int
  let G1 : ℝ → ℝ := prim1D r g1
  have hG1_cd : ContDiff ℝ ∞ G1 := prim1D_contDiff r hg1_cd
  have hG1_off : ∀ x, r < |x| → G1 x = 0 := prim1D_off hr hg1_cd hg1_off hg1_int
  -- Assemble the symmetric 2 × 2 strain potential `e`:
  let e : R 2 → Mat 2 := fun p i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => -Bfn p
    | ⟨1, _⟩, ⟨1, _⟩ => -(G0 (p 0) * φ (p 1))
    | _, _ => -((1 / 2 : ℝ) * (G1 (p 0) * φ (p 1)))
  have he00_eq : (fun p => e p 0 0) = fun p => -Bfn p := rfl
  have he11_eq : (fun p => e p 1 1) = fun p => -(G0 (p 0) * φ (p 1)) := rfl
  have he01_eq : (fun p => e p 0 1) = fun p => -((1 / 2 : ℝ) * (G1 (p 0) * φ (p 1))) := rfl
  have he_cd : ContDiff ℝ ∞ e := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · exact hBfn_cd.neg
    · exact (contDiff_const.mul ((hG1_cd.comp (contDiff_apply ℝ _ 0)).mul
        (hφ_cd.comp (contDiff_apply ℝ _ 1)))).neg
    · exact (contDiff_const.mul ((hG1_cd.comp (contDiff_apply ℝ _ 0)).mul
        (hφ_cd.comp (contDiff_apply ℝ _ 1)))).neg
    · exact ((hG0_cd.comp (contDiff_apply ℝ _ 0)).mul (hφ_cd.comp (contDiff_apply ℝ _ 1))).neg
  have he_sym (p : R 2) : IsSymMat (e p) := fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have he_off : Off (closedBall (0 : R 2) r) e := by
    intro p hp
    have hB0 : Bfn p = 0 := hBfn_off p hp
    rw [mem_closedBall_r2_iff, not_and_or, not_le, not_le] at hp
    funext i j; fin_cases i <;> fin_cases j
    · change -Bfn p = 0; simp [hB0]
    · change -((1 / 2 : ℝ) * (G1 (p 0) * φ (p 1))) = 0
      rcases hp with hx | hy
      · simp [hG1_off (p 0) hx]
      · simp [hφ_off (p 1) (by linarith)]
    · change -((1 / 2 : ℝ) * (G1 (p 0) * φ (p 1))) = 0
      rcases hp with hx | hy
      · simp [hG1_off (p 0) hx]
      · simp [hφ_off (p 1) (by linarith)]
    · change -(G0 (p 0) * φ (p 1)) = 0
      rcases hp with hx | hy
      · simp [hG0_off (p 0) hx]
      · simp [hφ_off (p 1) (by linarith)]
  -- Verify `-C2 e p 0 1 0 1 = f p`:
  have he_solves (p : R 2) : -C2 e p 0 1 0 1 = f p := by
    rw [neg_c2_2d_eq he_cd he_sym p, he00_eq, he11_eq, he01_eq]
    have hd_11 : d2 1 1 (fun q => -Bfn q) p = -rem p := by
      have h1 : d1 1 (fun q => -Bfn q) = fun q => -A q := funext fun q => by
        have hneg : (fun z => -Bfn z) = (-1 : ℝ) • Bfn := funext fun z => by simp
        rw [hneg, d1_const_smul (hBfn_cd.differentiable top_ne_zero_enat q) (-1 : ℝ) 1,
          intY_d1_one r hA_cd q]
        ring
      rw [d2, h1]
      have hneg : (fun z => -A z) = (-1 : ℝ) • A := funext fun z => by simp
      rw [hneg, d1_const_smul (hA_cd.differentiable top_ne_zero_enat p) (-1 : ℝ) 1,
        intY_d1_one r hR_cd p]
      ring
    have hd_00 : d2 0 0 (fun q => -(G0 (q 0) * φ (q 1))) p = -(g0 (p 0) * φ (p 1)) := by
      have hcd1 : ContDiff ℝ ∞ (fun q : R 2 => -(G0 (q 0) * φ (q 1))) :=
        ((hG0_cd.comp (contDiff_apply ℝ _ 0)).mul (hφ_cd.comp (contDiff_apply ℝ _ 1))).neg
      have hcd2 : ContDiff ℝ ∞ (fun q : R 2 => -(H0 (q 0) * φ (q 1))) :=
        ((hH0_cd.comp (contDiff_apply ℝ _ 0)).mul (hφ_cd.comp (contDiff_apply ℝ _ 1))).neg
      have h1 : d1 0 (fun q : R 2 => -(G0 (q 0) * φ (q 1))) =
          fun q : R 2 => -(H0 (q 0) * φ (q 1)) :=
        funext fun q => by
          conv_lhs => rw [← r2_eta q]
          rw [← d1_zero_eq_deriv hcd1 (q 0) (q 1)]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hd : HasDerivAt (fun t => -(G0 t * φ (q 1))) (-(H0 (q 0) * φ (q 1))) (q 0) :=
            ((prim1D_hasDerivAt r hH0_cd (q 0)).mul_const (φ (q 1))).neg
          exact hd.deriv
      rw [d2, h1]
      conv_lhs => rw [← r2_eta p]
      rw [← d1_zero_eq_deriv hcd2 (p 0) (p 1)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hd : HasDerivAt (fun t => -(H0 t * φ (p 1))) (-(g0 (p 0) * φ (p 1))) (p 0) :=
        ((prim1D_hasDerivAt r hg0_cd (p 0)).mul_const (φ (p 1))).neg
      exact hd.deriv
    have hd_01 : d2 0 1 (fun q => -((1 / 2 : ℝ) * (G1 (q 0) * φ (q 1)))) p =
        -((1 / 2 : ℝ) * (g1 (p 0) * deriv φ (p 1))) := by
      have hcd1 : ContDiff ℝ ∞ (fun q : R 2 => -((1 / 2 : ℝ) * (G1 (q 0) * φ (q 1)))) :=
        (contDiff_const.mul ((hG1_cd.comp (contDiff_apply ℝ _ 0)).mul
          (hφ_cd.comp (contDiff_apply ℝ _ 1)))).neg
      have hcd2 : ContDiff ℝ ∞ (fun q : R 2 => -((1 / 2 : ℝ) * (G1 (q 0) * deriv φ (q 1)))) :=
        (contDiff_const.mul ((hG1_cd.comp (contDiff_apply ℝ _ 0)).mul
          (hφ'_cd.comp (contDiff_apply ℝ _ 1)))).neg
      have h1 : d1 1 (fun q : R 2 => -((1 / 2 : ℝ) * (G1 (q 0) * φ (q 1)))) =
          fun q : R 2 => -((1 / 2 : ℝ) * (G1 (q 0) * deriv φ (q 1))) := funext fun q => by
        conv_lhs => rw [← r2_eta q]
        rw [← d1_one_eq_deriv hcd1 (q 0) (q 1)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hd : HasDerivAt (fun s => -((1 / 2 : ℝ) * (G1 (q 0) * φ s)))
            (-((1 / 2 : ℝ) * (G1 (q 0) * deriv φ (q 1)))) (q 1) :=
          (((hφ_cd.differentiable top_ne_zero_enat (q 1)).hasDerivAt.const_mul (G1 (q 0))).const_mul
            (1 / 2 : ℝ)).neg
        exact hd.deriv
      rw [d2, h1]
      conv_lhs => rw [← r2_eta p]
      rw [← d1_zero_eq_deriv hcd2 (p 0) (p 1)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hd : HasDerivAt (fun t => -((1 / 2 : ℝ) * (G1 t * deriv φ (p 1))))
          (-((1 / 2 : ℝ) * (g1 (p 0) * deriv φ (p 1)))) (p 0) :=
        (((prim1D_hasDerivAt r hg1_cd (p 0)).mul_const (deriv φ (p 1))).const_mul
          (1 / 2 : ℝ)).neg
      exact hd.deriv
    rw [hd_00, hd_11, hd_01]
    dsimp only [rem]; ring
  -- Verify zero-loss tame `C^s` bound `Small s e (C * B)`:
  refine ⟨e, he_cd, he_sym, he_off, he_solves, fun B hB hsm => ?_⟩
  have hg0_bd : ∀ x, ∀ j ≤ s, |iteratedDeriv j g0 x| ≤ cG0 * B := fun x j hj => by
    have h1 := intTotY_iteratedDeriv hr (w := fun _ => (1 : ℝ)) contDiff_const j f hf B 1 hB zero_le_one
      (fun _ _ => by norm_num) (hsm.mono hj le_rfl) x
    simpa [cG0] using h1
  have hg1_bd : ∀ x, ∀ j ≤ s, |iteratedDeriv j g1 x| ≤ cG1 * B := fun x j hj => by
    have h1 := intTotY_iteratedDeriv hr contDiff_id j f hf B r hB hr.le
      (fun t ht => abs_le.mpr ht) (hsm.mono hj le_rfl) x
    simpa [cG1] using h1
  have hH0_bd : ∀ x, ∀ j ≤ s, |iteratedDeriv j H0 x| ≤ (cP * cG0) * B := fun x j hj => by
    have h1 := prim1D_iteratedDeriv_bound hr hg0_cd hg0_off hg0_int
      (mul_nonneg (by positivity) hB) hg0_bd x j hj
    simpa [cP, mul_assoc] using h1
  have hG0_bd : ∀ x, ∀ j ≤ s, |iteratedDeriv j G0 x| ≤ (cP * (cP * cG0)) * B := fun x j hj => by
    have h1 := prim1D_iteratedDeriv_bound hr hH0_cd hH0_off hH0_int
      (mul_nonneg (by positivity) hB) hH0_bd x j hj
    simpa [cP, mul_assoc] using h1
  have hG1_bd : ∀ x, ∀ j ≤ s, |iteratedDeriv j G1 x| ≤ (cP * cG1) * B := fun x j hj => by
    have h1 := prim1D_iteratedDeriv_bound hr hg1_cd hg1_off hg1_int
      (mul_nonneg (by positivity) hB) hg1_bd x j hj
    simpa [cP, mul_assoc] using h1
  have hφ_sm : Small s (fun p : R 2 => φ (p 1)) Mφ := small_comp_coord hφ_cd hMφ_bd 1
  have hφ'_sm : Small s (fun p : R 2 => deriv φ (p 1)) Mφ := small_comp_coord hφ'_cd hMφ'_bd 1
  have hR_sm : Small s rem (cR * B) := by
    have h1 := small_mul_le (hg0_cd.comp (contDiff_apply ℝ _ 0)) (hφ_cd.comp (contDiff_apply ℝ _ 1))
      (mul_nonneg (by positivity) hB) (by linarith) (small_comp_coord hg0_cd hg0_bd 0) hφ_sm
    have h2 := small_mul_le (hg1_cd.comp (contDiff_apply ℝ _ 0)) (hφ'_cd.comp (contDiff_apply ℝ _ 1))
      (mul_nonneg (by positivity) hB) (by linarith) (small_comp_coord hg1_cd hg1_bd 0) hφ'_sm
    have hsub := small_sub hf ((hg0_cd.comp (contDiff_apply ℝ _ 0)).mul
      (hφ_cd.comp (contDiff_apply ℝ _ 1))) hsm h1
    have hadd := small_add (hf.sub ((hg0_cd.comp (contDiff_apply ℝ _ 0)).mul
      (hφ_cd.comp (contDiff_apply ℝ _ 1))))
      ((hg1_cd.comp (contDiff_apply ℝ _ 0)).mul (hφ'_cd.comp (contDiff_apply ℝ _ 1))) hsub h2
    exact hadd.mono le_rfl (by dsimp only [cR]; ring_nf; rfl)
  have hA_sm : Small s A ((cY * cR) * B) := by
    have h := intY_small hr s rem hR_cd hR_off hR_y0 (cR * B) (mul_nonneg (by positivity) hB) hR_sm
    exact h.mono le_rfl (by dsimp only [cY]; ring_nf; rfl)
  have hBfn_sm : Small s Bfn (cB * B) := by
    have h := intY_small hr s A hA_cd hA_off hA_y0 ((cY * cR) * B)
      (mul_nonneg (by positivity) hB) hA_sm
    exact h.mono le_rfl (by dsimp only [cB, cY]; ring_nf; rfl)
  have he11_sm : Small s (fun p : R 2 => -(G0 (p 0) * φ (p 1))) (cE11 * B) := by
    have h := small_neg (small_mul_le (hG0_cd.comp (contDiff_apply ℝ _ 0))
      (hφ_cd.comp (contDiff_apply ℝ _ 1)) (mul_nonneg (by positivity) hB) (by linarith)
      (small_comp_coord hG0_cd hG0_bd 0) hφ_sm)
    exact h.mono le_rfl (by dsimp only [cE11]; ring_nf; rfl)
  have he01_sm : Small s (fun p : R 2 => -((1 / 2 : ℝ) * (G1 (p 0) * φ (p 1)))) (cE01 * B) := by
    have hmul := small_mul_le (hG1_cd.comp (contDiff_apply ℝ _ 0))
      (hφ_cd.comp (contDiff_apply ℝ _ 1)) (mul_nonneg (by positivity) hB) (by linarith)
      (small_comp_coord hG1_cd hG1_bd 0) hφ_sm
    have hsc := small_neg (small_const_mul (1 / 2 : ℝ)
      ((hG1_cd.comp (contDiff_apply ℝ _ 0)).mul (hφ_cd.comp (contDiff_apply ℝ _ 1))) hmul)
    exact hsc.mono le_rfl (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      dsimp only [cE01]; ring_nf; rfl)
  refine small_mat2_of_entries (mul_nonneg hC_pos.le hB) he_cd fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact (small_neg hBfn_sm).mono le_rfl (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (by dsimp only [C]; linarith)) hB)
  · exact he01_sm.mono le_rfl (mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (by dsimp only [C]; linarith)) hB)
  · exact he01_sm.mono le_rfl (mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (by dsimp only [C]; linarith)) hB)
  · exact he11_sm.mono le_rfl (mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans (by dsimp only [C]; linarith)) hB)

end StrainPotential2D

/-! ### 5. Exact IFF Characterization of 2D Monge–Ampère Perturbations -/

section ExactIFF2D

private lemma integral_extend_box {r R₁ : ℝ} (hr : 0 < r) (hrR : r ≤ R₁)
    {g : R 2 → ℝ} (hg : Continuous g) (hoff : Off (closedBall (0 : R 2) r) g) :
    (∫ x in (-R₁)..R₁, ∫ y in (-R₁)..R₁, g ![x, y]) =
    (∫ x in (-r)..r, ∫ y in (-r)..r, g ![x, y]) := by
  have hinner (x : ℝ) :
      (∫ y in (-R₁)..R₁, g ![x, y]) = ∫ y in (-r)..r, g ![x, y] := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hg.comp (contDiff_slice_y x).continuous).intervalIntegrable (μ := volume) (-R₁) (-r))
      ((hg.comp (contDiff_slice_y x).continuous).intervalIntegrable (μ := volume) (-r) r)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hg.comp (contDiff_slice_y x).continuous).intervalIntegrable (μ := volume) (-R₁) r)
      ((hg.comp (contDiff_slice_y x).continuous).intervalIntegrable (μ := volume) r R₁)
    dsimp only [Function.comp_def] at h1 h2
    have hzL : ∫ y in (-R₁)..(-r), g ![x, y] = 0 := by
      refine intervalIntegral_eq_zero_of_eq_zero fun y hy => ?_
      have hy1 : y ≤ -r := by rw [uIcc_of_le (by linarith)] at hy; exact hy.2
      exact off_continuous_boundary_y hr hg hoff x y (by rw [abs_of_neg (by linarith)]; linarith)
    have hzR : ∫ y in r..R₁, g ![x, y] = 0 := by
      refine intervalIntegral_eq_zero_of_eq_zero fun y hy => ?_
      have hy1 : r ≤ y := by rw [uIcc_of_le hrR] at hy; exact hy.1
      exact off_continuous_boundary_y hr hg hoff x y (by rw [abs_of_pos (by linarith)]; exact hy1)
    linarith
  simp_rw [hinner]
  let G : ℝ → ℝ := fun x => ∫ y in (-r)..r, g ![x, y]
  have hG_cont : Continuous G := by
    have hcont2 : Continuous (Function.uncurry fun x y : ℝ => g ![x, y]) :=
      hg.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 (-r) r
  have hG_zero (x : ℝ) (hx : r ≤ |x|) : G x = 0 := by
    refine intervalIntegral_eq_zero_of_eq_zero fun y _ => off_continuous_boundary_x hr hg hoff x y hx
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hG_cont.intervalIntegrable (μ := volume) (-R₁) (-r))
    (hG_cont.intervalIntegrable (μ := volume) (-r) r)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hG_cont.intervalIntegrable (μ := volume) (-R₁) r)
    (hG_cont.intervalIntegrable (μ := volume) r R₁)
  have hzL : ∫ x in (-R₁)..(-r), G x = 0 := by
    refine intervalIntegral_eq_zero_of_eq_zero fun x hx => ?_
    have hx1 : x ≤ -r := by rw [uIcc_of_le (by linarith)] at hx; exact hx.2
    exact hG_zero x (by rw [abs_of_neg (by linarith)]; linarith)
  have hzR : ∫ x in r..R₁, G x = 0 := by
    refine intervalIntegral_eq_zero_of_eq_zero fun x hx => ?_
    have hx1 : r ≤ x := by rw [uIcc_of_le hrR] at hx; exact hx.1
    exact hG_zero x (by rw [abs_of_pos (by linarith)]; exact hx1)
  linarith

/-- **Exact IFF Characterization of 2D Monge–Ampère Perturbations** (`n = 2`, ALL `k ≥ 2`):
There exists ONE strong Whitney open-dense set `U ⊆ C^∞(ℝ², ℝ^{k+2})` such that for EVERY
`(v, w)` with `packVK v w ∈ U`, EVERY `r > 0`, EVERY compact `L ⊂ ℝ²` with
`closedBall 0 r ⊆ interior L`, and EVERY `(m, δ)` (`δ > 0`), there exist `s : ℕ` and `ε > 0`
such that for EVERY smooth `f : R 2 → ℝ` with `Off (closedBall 0 r) f` and `Small s f ε`:

  `(∫∫ f = 0 ∧ ∫∫ x f = 0 ∧ ∫∫ y f = 0)`
  `↔ ∃ vt : R 2 → R k, ContDiff ℝ ∞ vt ∧ Off L vt ∧ Small m vt δ ∧`
    `∀ p, DetHess (v + vt) p 0 1 0 1 = DetHess v p 0 1 0 1 + f p`! -/
theorem monge_ampere_2d_exact_iff {k : ℕ} (hk : 1 < k) :
    ∃ U : Set (R 2 → R (k + 2)),
      StrongGeneric 2 (k + 2) U ∧
      ∀ (v : R 2 → R k) (w : R 2 → R 2), packVK v w ∈ U →
        ∀ (r : ℝ), 0 < r → ∀ (L : Set (R 2)),
          IsCompact L → closedBall (0 : R 2) r ⊆ interior L →
          ∀ (m : ℕ) (δ : ℝ), 0 < δ →
            ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
              ∀ {f : R 2 → ℝ}, ContDiff ℝ ∞ f → Off (closedBall (0 : R 2) r) f →
                Small s f ε →
                (((∫ x in (-r)..r, ∫ y in (-r)..r, f ![x, y]) = 0 ∧
                  (∫ x in (-r)..r, ∫ y in (-r)..r, x * f ![x, y]) = 0 ∧
                  (∫ x in (-r)..r, ∫ y in (-r)..r, y * f ![x, y]) = 0) ↔
                 ∃ vt : R 2 → R k, ContDiff ℝ ∞ vt ∧ Off L vt ∧ Small m vt δ ∧
                   ∀ p, DetHess (v + vt) p 0 1 0 1 = DetHess v p 0 1 0 1 + f p) := by
  have hk_th : kThreshold 2 < k := by unfold kThreshold; omega
  obtain ⟨d, M, U, hgen, hall⟩ := monge_ampere_all_points_openness (n := 2) (k := k) (by decide) hk_th
  refine ⟨U, hgen, fun v w hvw r hr L hL hKL m δ hδ => ?_⟩
  have hv_sm : ContDiff ℝ ∞ v := by
    have hsm := hgen.1 _ hvw
    have : v = (splitVK (packVK v w)).1 := (congrArg Prod.fst (splitVK_packVK v w)).symm
    rw [this]; exact contDiff_pi.mpr fun a => contDiff_pi.mp hsm (Fin.castAdd 2 a)
  obtain ⟨s, ε₀, hε₀, hsolve⟩ := ((hall v w hvw).2 (closedBall 0 r) L (isCompact_closedBall (0 : R 2) r) hL hKL).2 m δ hδ
  obtain ⟨C, hC, hpot⟩ := strain_potential_2d hr s
  refine ⟨s, ε₀ / C, div_pos hε₀ hC, fun {f} hf hoff hsm => ?_⟩
  constructor
  · rintro ⟨hm0, hmx, hmy⟩
    obtain ⟨e, he_cd, he_sym, he_off, he_eq, he_sm⟩ := hpot hf hoff hm0 hmx hmy
    have he_small : Small s e ε₀ := by
      have h1 := he_sm (ε₀ / C) (div_pos hε₀ hC).le hsm
      rwa [mul_div_cancel₀ _ hC.ne'] at h1
    obtain ⟨vt, _, hvt_cd, _, hvt_off, _, hvt_sm, _, _, hdet⟩ :=
      hsolve he_cd he_sym he_off he_small
    refine ⟨vt, hvt_cd, hvt_off, hvt_sm, fun p => ?_⟩
    have hp := congrFun (congrFun (congrFun (congrFun (congrFun hdet p) 0) 1) 0) 1
    change DetHess (v + vt) p 0 1 0 1 = DetHess v p 0 1 0 1 - C2 e p 0 1 0 1 at hp
    have he_p := he_eq p
    linarith
  · rintro ⟨vt, hvt_cd, hvt_off, _, hdet⟩
    obtain ⟨R₀, hR₀⟩ := hL.isBounded.subset_closedBall (0 : R 2)
    let R₁ : ℝ := max r R₀
    have hrR : r ≤ R₁ := le_max_left _ _
    have hL_sub : L ⊆ closedBall (0 : R 2) R₁ := hR₀.trans (closedBall_subset_closedBall (le_max_right _ _))
    have hvt_offR : Off (closedBall (0 : R 2) R₁) vt := fun p hp => hvt_off p (fun hL' => hp (hL_sub hL'))
    have hmoms := detHess_diff_moments_zero (lt_of_lt_of_le hr hrR) hv_sm hvt_cd hvt_offR
    have hfeq (p : R 2) : DetHess (v + vt) p 0 1 0 1 - DetHess v p 0 1 0 1 = f p := by linarith [hdet p]
    simp only [hfeq] at hmoms
    refine ⟨?_, ?_, ?_⟩
    · rw [← integral_extend_box hr hrR hf.continuous hoff]; exact hmoms.1
    · have hx := integral_extend_box hr hrR ((continuous_apply 0).mul hf.continuous)
        (fun p hp => by simp [hoff p hp])
      change (∫ x in (-R₁)..R₁, ∫ y in (-R₁)..R₁, x * f ![x, y]) =
        ∫ x in (-r)..r, ∫ y in (-r)..r, x * f ![x, y] at hx
      rw [← hx]; exact hmoms.2.1
    · have hy := integral_extend_box hr hrR ((continuous_apply 1).mul hf.continuous)
        (fun p hp => by simp [hoff p hp])
      change (∫ x in (-R₁)..R₁, ∫ y in (-R₁)..R₁, y * f ![x, y]) =
        ∫ x in (-r)..r, ∫ y in (-r)..r, y * f ![x, y] at hy
      rw [← hy]; exact hmoms.2.2

end ExactIFF2D

end HigherOrderPDE.MongeAmpere
end
