module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Gaussian sign readout on a periodic lattice

Sections 6–7 of ym/notes/wightman/shift-resolvent.md. We start from the
displayed nearest-pair correlation and a standard normal representation
of each pair. The Fourier reduction itself is not assumed to describe
the interacting Wilson law.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set
namespace YMMassGap.ResolventAngle

def mismatch (θ : ℝ) : Set (ℝ × ℝ) :=
  {p | ¬ (0 < p.2 ↔ 0 < p.2 * cos θ - p.1 * sin θ)}

def gaussian (p : ℝ × ℝ) := exp (-((p.1^2+p.2^2)/2)) / (2*π)

private def sectors (θ : ℝ) := Ioo (-π) (θ-π) ∪ Ioc 0 θ

private theorem angular {θ u : ℝ} (ht : 0 ≤ θ) (hp : θ < π)
    (hu : u ∈ Ioo (-π) π) :
    (¬ (0 < sin u ↔ 0 < sin (u-θ))) ↔ u ∈ sectors θ := by
  obtain ⟨hl, hr⟩ := hu
  simp only [sectors, mem_union, mem_Ioo, mem_Ioc]
  by_cases h : 0 < u
  · have a := sin_pos_of_pos_of_lt_pi h hr
    by_cases b : u ≤ θ
    · have c := sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr b) (by linarith)
      grind
    · have c := sin_pos_of_pos_of_lt_pi (show 0 < u-θ by linarith) (by linarith)
      grind
  · have a := sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt h) hl.le
    by_cases b : u < θ-π
    · have c : 0 < sin (u-θ) := by
        rw [show u-θ = u-θ+π-π by ring, sin_sub_pi]
        exact neg_pos.mpr (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
      grind
    · have c := sin_nonpos_of_nonpos_of_neg_pi_le (show u-θ ≤ 0 by linarith) (by linarith)
      grind

private theorem width {θ : ℝ} (ht : 0 ≤ θ) (hp : θ < π) :
    (∫ u in Ioo (-π) π, (sectors θ).indicator (fun _ => (1:ℝ)) u) = 2*θ := by
  have sub : sectors θ ⊆ Ioo (-π) π := by
    intro x hx
    simp only [sectors, mem_union, mem_Ioo, mem_Ioc] at *
    grind
  have d : Disjoint (Ioo (-π) (θ-π)) (Ioc 0 θ) := by
    rw [Set.disjoint_left]
    intro x hx hy
    linarith [hx.2, hy.1]
  rw [setIntegral_indicator (show MeasurableSet (sectors θ) from measurableSet_Ioo.union measurableSet_Ioc),
    inter_eq_self_of_subset_right sub, setIntegral_const, smul_eq_mul, mul_one,
    sectors, measureReal_union d measurableSet_Ioc, volume_real_Ioo_of_le (by linarith),
    volume_real_Ioc_of_le ht]
  ring

private theorem radius :
    (∫ r in Ioi (0 : ℝ), r * exp (-(1/2) * r^2)) = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [Gamma_one] at h
  convert h using 1
  congr 1
  ext r
  ring_nf

/-- Sign disagreement for two standard normal linear forms making angle θ. -/
theorem sign_law {θ : ℝ} (ht : 0 ≤ θ) (hp : θ < π) :
    (∫ p, (mismatch θ).indicator gaussian p) = θ/π := by
  classical
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  trans (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
    (p.1 * exp (-(1/2) * p.1^2)) *
      (sectors θ).indicator (fun _ => (1:ℝ)) p.2) / (2*π)
  · rw [← integral_div]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r,u⟩ ⟨hr, hu⟩
    change 0 < r at hr
    have e : polarCoord.symm (r,u) ∈ mismatch θ ↔ u ∈ sectors θ := by
      change (¬ (0 < r * sin u ↔ 0 < r*sin u*cos θ - r*cos u*sin θ)) ↔ _
      rw [show r*sin u*cos θ - r*cos u*sin θ = r * sin (u-θ) by rw [sin_sub]; ring,
        mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]
      exact angular ht hp hu
    have f : (r*cos u)^2 + (r*sin u)^2 = r^2 := by
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    dsimp only
    rw [smul_eq_mul, indicator_apply, e, indicator_apply]
    split
    · change r * (exp (-(((r*cos u)^2+(r*sin u)^2)/2)) / (2*π)) = _
      rw [f]
      ring_nf
    · simp
  · rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ => r * exp (-(1/2)*r^2))
        ((sectors θ).indicator (fun _ => (1:ℝ))), radius, width ht hp]
    ring

/-- The first mode's frequency in physical units, D u in the note. -/
def rate (R D : ℝ) := D * (2 * arsinh (sin (π/(R*D))))

def correlation (R D : ℝ) :=
  (exp (-rate R D) + exp (-(R-1)*rate R D)) / (1 + exp (-R*rate R D))

private theorem bounds {R D : ℝ} (hR : 1 ≤ R) (hD : 1 ≤ D) :
    0 ≤ rate R D ∧ rate R D ≤ 2*π/R := by
  have hr : 0 < R := by linarith
  have hd : 0 < D := by linarith
  have ha := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π/(R*D) by positivity)
    (div_le_self pi_pos.le (one_le_mul_of_one_le_of_one_le hR hD))
  have hb := arsinh_nonneg_iff.mpr ha
  have hc := self_le_sinh_iff.mpr hb
  rw [sinh_arsinh] at hc
  unfold rate
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ D * (2 * (π/(R*D))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hc.trans (sin_le (by positivity))) (by norm_num)) hd.le
    _ = _ := by field_simp

private theorem corr {R D : ℝ} (hR : 1 ≤ R) (hD : 1 ≤ D) :
    1-2*π/R ≤ correlation R D ∧ correlation R D ≤ 1 := by
  have ⟨h, hu⟩ := bounds hR hD
  have e : exp (-R*rate R D) = exp (-rate R D) * exp (-(R-1)*rate R D) := by
    rw [← exp_add]
    congr 1
    ring
  have a := exp_le_one_iff.mpr (neg_nonpos.mpr h)
  have b := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr hR)) h)
  unfold correlation
  rw [e]
  constructor
  · apply le_trans (b := exp (-rate R D))
    · linarith [add_one_le_exp (-rate R D)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (exp_pos (-rate R D)).le a (n := 2)))
      (exp_pos (-(R-1)*rate R D)).le]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

/-- Mesh-uniform single-step upper bound from the periodic correlation. -/
theorem angle_bound {R D : ℝ} (hR : 1 ≤ R) (hD : 1 ≤ D) :
    arccos (correlation R D) / π ≤ √(π/R) := by
  have hr : 0 < R := by linarith
  have h : 0 < correlation R D := by unfold correlation; positivity
  obtain ⟨hl,hu⟩ := corr hR hD
  have hc := cos_le_one_sub_mul_cos_sq (show |arccos (correlation R D)| ≤ π by
    rw [abs_of_nonneg (arccos_nonneg _)]
    exact arccos_le_pi _)
  rw [cos_arccos (by linarith) hu] at hc
  apply le_sqrt_of_sq_le
  rw [div_pow]
  rw [mul_div_assoc] at hl
  linarith [show 2 / π^2 * arccos (correlation R D)^2 =
    2 * (arccos (correlation R D)^2 / π^2) by ring]

/-- Each neighboring pair has the sign law of the specified Gaussian
linear forms. No joint independence across time steps is required. -/
theorem window {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (l : ℕ) {R D : ℝ} (hR : 1 ≤ R) (hD : 1 ≤ D)
    (pair : ∀ i < l, μ.real {ω | ¬ (ω ∈ A i ↔ ω ∈ A (i+1))} =
      ∫ p, (mismatch (arccos (correlation R D))).indicator gaussian p) :
    μ.real {ω | ∃ i ≤ l, ¬ (ω ∈ A 0 ↔ ω ∈ A i)} ≤ l * √(π/R) := by
  let B (i : ℕ) := {ω | ¬ (ω ∈ A i ↔ ω ∈ A (i+1))}
  have sub : {ω | ∃ i ≤ l, ¬ (ω ∈ A 0 ↔ ω ∈ A i)} ⊆ ⋃ i ∈ Finset.range l, B i := by
    rintro ω ⟨i,hi,hd⟩
    by_contra hn
    simp only [mem_iUnion, Finset.mem_range, B, mem_ofPred_eq, not_exists,
      not_not] at hn
    apply hd
    clear hd
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (hn i (by omega))
  have p : 0 < correlation R D := by unfold correlation; positivity
  have ha := arccos_le_pi_div_two.mpr p.le
  refine (measureReal_mono (μ := μ) sub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i ∈ Finset.range l, √(π/R) := by
      apply Finset.sum_le_sum
      intro i hi
      unfold B
      rw [pair i (Finset.mem_range.mp hi), sign_law (arccos_nonneg _) (by linarith [pi_pos])]
      exact angle_bound hR hD
    _ = _ := by simp

/-- Pair the translates by the half-turn. The disagreement events for
paired indices are complementary up to the null set of zero values. -/
theorem orbit {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (T : ι → Set Ω)
    (hA : MeasurableSet A) (hT : ∀ i, MeasurableSet (T i))
    (τ : Equiv.Perm ι) (flip : ∀ i, T (τ i) =ᵐ[μ] (T i)ᶜ) :
    (∑ i, μ.real {ω | ¬ (ω ∈ A ↔ ω ∈ T i)}) / Fintype.card ι = 1/2 := by
  let B (i : ι) := {ω | ¬ (ω ∈ A ↔ ω ∈ T i)}
  have hm (i : ι) : MeasurableSet (B i) := by
    have e : B i = (A ∩ (T i)ᶜ) ∪ (Aᶜ ∩ T i) := by
      ext
      simp only [B, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
      tauto
    rw [e]
    exact (hA.inter (hT i).compl).union (hA.compl.inter (hT i))
  have pair (i : ι) : μ.real (B i) + μ.real (B (τ i)) = 1 := by
    have e : B (τ i) =ᵐ[μ] (B i)ᶜ := by
      filter_upwards [flip i] with ω h
      change ω ∈ T (τ i) ↔ ω ∉ T i at h
      change (¬ (ω ∈ A ↔ ω ∈ T (τ i))) ↔ ¬ (¬ (ω ∈ A ↔ ω ∈ T i))
      tauto
    rw [measureReal_congr e, measureReal_add_measureReal_compl (hm i), probReal_univ]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => pair i)
  rw [Finset.sum_add_distrib, Equiv.sum_comp τ (fun i => μ.real (B i))] at e
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at e
  change (∑ i, μ.real (B i)) / (Fintype.card ι : ℝ) = _
  rw [div_eq_iff (by positivity)]
  linarith

/-- For any candidate nonnegative constant K in (3), a sufficiently
large period makes K times the adjacent Gaussian sign error smaller
than the half-turn orbit disagreement 1/2, uniformly in the mesh. -/
theorem obstruction {K R D : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (h : 4*π*K^2 < R) :
    K * (∫ p, (mismatch (arccos (correlation R D))).indicator gaussian p) < 1/2 := by
  have p : 0 < correlation R D := by unfold correlation; positivity
  have ha := arccos_le_pi_div_two.mpr p.le
  rw [sign_law (arccos_nonneg _) (by linarith [pi_pos])]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (angle_bound hR hD) hK)
  have hr : 0 < R := by linarith
  have hsq : (K * √(π/R))^2 < (1/2 : ℝ)^2 := by
    rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
    linarith
  nlinarith

end YMMassGap.ResolventAngle
