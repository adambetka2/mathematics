module

public import polya_eigenvalues.statement
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic

/-!
# Pólya's Conjecture for Rectangular Boxes (Orthotopes) and Sharp Weyl Asymptotics

This module establishes **Pólya's Conjecture unconditionally for every `d`-dimensional
rectangular box (orthotope)** `Ω = ∏_{i : Fin d} (0, L i)` (`d ≥ 1`, `L i > 0`), together
with the complementary lattice-point lower bound, **Weyl's asymptotic law**, and **exact
sharpness of the constant `(2π)^2`**:

- `volume_ball_inter_posOrthant`: exact `2^d`-fold sign-reflection symmetry giving
  `volume (Metric.ball 0 R ∩ posOrthant d) = ENNReal.ofReal (2^(-d) * ω_d * R^d)`.
- `polya_box_counting`: for every `d ≥ 1`, `∀ i, 0 < L i`, and `Λ ≥ 0`,
  `(boxCount L Λ : ℝ) ≤ (2π)^(-d) * ω_d * (∏ i, L i) * Λ^(d/2)`.
- `polya_box_eigenvalue`: for every `d ≥ 1`, `∀ i, 0 < L i`, and `k : ℕ`,
  `(2π)^2 * ((k + 1) / (ω_d * ∏ i, L i))^(2/d) ≤ boxEigvalOrdered L k`.
- `boxCount_lower_bound`: geometric covering lower bound showing
  `(1 - π * ‖diag‖ / √Λ)^d * weylCount d (∏ i, L i) Λ ≤ boxCount L Λ`.
- `polya_box_sharp_weyl_asymptotic`: exact Weyl's law
  `Tendsto (fun Λ => (boxCount L Λ : ℝ) / weylCount d (∏ i, L i) Λ) atTop (𝓝 1)`.
- `polya_constant_is_sharp`: no constant `C > (2π)^2` can hold universally even on the unit
  cube `(0, 1)^d`.
-/

@[expose] public section
set_option autoImplicit false

namespace PolyaEigenvalues

open MeasureTheory Filter Topology Real

section OrthantVolume

/-- The open positive orthant `{y ∈ ℝ^d | ∀ i, 0 < y i}`. -/
def posOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, 0 < y i}

/-- The open orthant indexed by sign pattern `ε : Fin d → Bool`: coordinate `i` is positive
if `ε i = true` and negative if `ε i = false`. -/
def signOrthant {d : ℕ} (ε : Fin d → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, if ε i then 0 < y i else y i < 0}

lemma isOpen_posOrthant (d : ℕ) : IsOpen (posOrthant d) := by
  have h : posOrthant d = ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) => y i) ⁻¹'
      Set.Ioi 0 := by
    ext y
    simp [posOrthant]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous

lemma isOpen_signOrthant {d : ℕ} (ε : Fin d → Bool) : IsOpen (signOrthant ε) := by
  have h : signOrthant ε = ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) => y i) ⁻¹'
      (if ε i then Set.Ioi 0 else Set.Iio 0) := by
    ext y
    simp only [signOrthant, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    refine forall_congr' fun i => ?_
    cases ε i <;> simp
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  cases hε : ε i
  · simpa using isOpen_Iio.preimage (EuclideanSpace.proj i).continuous
  · simpa using isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous

/-- Coordinate sign-reflection linear isometry equivalence on `EuclideanSpace ℝ (Fin d)`. -/
private def eucSignFlipEquiv {d : ℕ} (ε : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := WithLp.toLp 2 (fun i => if ε i then y i else -y i)
  invFun y := WithLp.toLp 2 (fun i => if ε i then y i else -y i)
  left_inv y := by
    ext i
    change (if ε i then if ε i then y i else -y i else -(if ε i then y i else -y i)) = y i
    cases ε i <;> simp
  right_inv y := by
    ext i
    change (if ε i then if ε i then y i else -y i else -(if ε i then y i else -y i)) = y i
    cases ε i <;> simp
  map_add' x y := by
    ext i
    change (if ε i then (x + y) i else -((x + y) i)) =
      (if ε i then x i else -x i) + (if ε i then y i else -y i)
    cases ε i
    · simp; ring
    · simp
  map_smul' c x := by
    ext i
    change (if ε i then (c • x) i else -((c • x) i)) =
      c * (if ε i then x i else -x i)
    cases ε i <;> simp
  norm_map' y := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases ε i <;> simp

private lemma eucSignFlipEquiv_preimage_ball_inter_posOrthant {d : ℕ} (ε : Fin d → Bool) (R : ℝ) :
    (eucSignFlipEquiv ε) ⁻¹' (Metric.ball 0 R ∩ posOrthant d) =
      Metric.ball 0 R ∩ signOrthant ε := by
  ext y
  simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
    LinearIsometryEquiv.norm_map, posOrthant, signOrthant, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  change (0 < if ε i then y i else -y i) ↔ (if ε i then 0 < y i else y i < 0)
  cases ε i <;> simp

private lemma measure_ball_inter_signOrthant_eq {d : ℕ} (ε : Fin d → Bool) (R : ℝ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ signOrthant ε) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ posOrthant d) := by
  have hmp : MeasurePreserving (eucSignFlipEquiv ε) volume volume :=
    (eucSignFlipEquiv ε).measurePreserving
  have hmeas : NullMeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ posOrthant d)
      volume := (Metric.isOpen_ball.inter (isOpen_posOrthant d)).measurableSet.nullMeasurableSet
  rw [← eucSignFlipEquiv_preimage_ball_inter_posOrthant, hmp.measure_preimage hmeas]

private lemma pairwiseDisjoint_ball_inter_signOrthant {d : ℕ} (R : ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → Bool))
      (fun ε => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ signOrthant ε) := by
  intro ε₁ _ ε₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hex : ∃ i : Fin d, ε₁ i ≠ ε₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have h1 := hy₁.2 i
  have h2 := hy₂.2 i
  cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i
  · exact hi (hε₁.trans hε₂.symm)
  · simp only [hε₁, Bool.false_eq_true, ↓reduceIte] at h1
    simp only [hε₂, ↓reduceIte] at h2
    linarith
  · simp only [hε₁, ↓reduceIte] at h1
    simp only [hε₂, Bool.false_eq_true, ↓reduceIte] at h2
    linarith
  · exact hi (hε₁.trans hε₂.symm)

private lemma volume_coord_zero_eq_zero {d : ℕ} (i : Fin d) :
    volume {y : EuclideanSpace ℝ (Fin d) | y i = 0} = 0 := by
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | y i = 0} :=
    (isClosed_eq (EuclideanSpace.proj i).continuous continuous_const).measurableSet
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      {y : EuclideanSpace ℝ (Fin d) | y i = 0} =
      Set.univ.pi (fun j => if j = i then ({0} : Set ℝ) else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hx j
      by_cases hji : j = i
      · subst hji
        simpa using hx
      · simp [hji]
    · intro hx
      simpa using hx i
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    hpre, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- Exact `2^d`-fold orthant symmetry for the volume of a Euclidean ball in `ℝ^d`:
`2^d * volume (Metric.ball 0 R ∩ posOrthant d) = volume (Metric.ball 0 R)`. -/
theorem two_pow_mul_volume_ball_inter_posOrthant {d : ℕ} (R : ℝ) :
    (2 : ENNReal) ^ d *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ posOrthant d) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ ε : Fin d → Bool, Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ signOrthant ε
  have hU_sub : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Set.iUnion_subset fun _ => Set.inter_subset_left
  have hdiff_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ U ⊆
      ⋃ i : Fin d, {y : EuclideanSpace ℝ (Fin d) | y i = 0} := by
    intro y hy
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    let ε : Fin d → Bool := fun i => decide (0 < y i)
    have hyε : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ signOrthant ε := by
      refine ⟨hy.1, fun i => ?_⟩
      by_cases hpos : 0 < y i
      · simp [ε, hpos]
      · have hneg : y i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hnot i)
        simp [ε, hpos, hneg]
    exact hy.2 (Set.mem_iUnion.mpr ⟨ε, hyε⟩)
  have hdiff_zero : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ U) = 0 := by
    refine measure_mono_null hdiff_sub ?_
    exact measure_iUnion_null fun i => volume_coord_zero_eq_zero i
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun ε => (Metric.isOpen_ball.inter (isOpen_signOrthant ε)).measurableSet
  have hvol_eq : volume U = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    have hsplit := measure_inter_add_sdiff (μ := volume)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) hU_meas
    rw [Set.inter_eq_right.mpr hU_sub, hdiff_zero, add_zero] at hsplit
    exact hsplit
  rw [← hvol_eq]
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun ε : Fin d → Bool => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ signOrthant ε)) :=
    fun ε₁ ε₂ hne => pairwiseDisjoint_ball_inter_signOrthant R (Set.mem_univ ε₁)
      (Set.mem_univ ε₂) hne
  rw [measure_iUnion hdisj (fun ε => (Metric.isOpen_ball.inter (isOpen_signOrthant ε)).measurableSet)]
  simp_rw [measure_ball_inter_signOrthant_eq, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Exact real-valued volume of the positive orthant of the ball `Metric.ball 0 R` in `ℝ^d`. -/
theorem volume_ball_inter_posOrthant_toReal {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ posOrthant d)).toReal =
      (2 : ℝ) ^ (-(d : ℝ)) * omega_d d * R ^ d := by
  have hball := two_pow_mul_volume_ball_inter_posOrthant (d := d) R
  rw [volume_ball_eq_omega_d hd hR 0] at hball
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ posOrthant d) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) ?_)
    rw [volume_ball_eq_omega_d hd hR 0]
    exact ENNReal.ofReal_lt_top
  have h2ne : ((2 : ENNReal) ^ d) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have htoReal := congrArg ENNReal.toReal hball
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (mul_nonneg (omega_d_nonneg d) (pow_nonneg hR d))] at htoReal
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  calc (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ posOrthant d)).toReal
      = ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ d *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ posOrthant d)).toReal) := by
        field_simp [h2pow_pos.ne']
    _ = ((2 : ℝ) ^ d)⁻¹ * (omega_d d * R ^ d) := by rw [htoReal]
    _ = ((2 : ℝ) ^ d)⁻¹ * omega_d d * R ^ d := by ring

end OrthantVolume

section PolyaBoxUpperBound

/-- Open frequency-space cell `∏ i, (m_i / L_i, (m_i + 1) / L_i)` associated with mode `m : Fin d → ℕ`. -/
private def openModeCell {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, (m i : ℝ) / L i < y i ∧ y i < (m i + 1 : ℝ) / L i}

private lemma isOpen_openModeCell {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℕ) :
    IsOpen (openModeCell L m) := by
  have h : openModeCell L m = ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) => y i) ⁻¹'
      Set.Ioo ((m i : ℝ) / L i) ((m i + 1 : ℝ) / L i) := by
    ext y
    simp [openModeCell, Set.mem_Ioo]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

private lemma volume_openModeCell {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (m : Fin d → ℕ) :
    volume (openModeCell L m) = ENNReal.ofReal ((∏ i : Fin d, L i)⁻¹) := by
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' openModeCell L m =
      Set.univ.pi (fun i => Set.Ioo ((m i : ℝ) / L i) ((m i + 1 : ℝ) / L i)) := by
    ext x
    simp [openModeCell, Set.mem_pi, Set.mem_Ioo]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (isOpen_openModeCell L m).measurableSet.nullMeasurableSet, hpre, volume_pi_pi]
  have hlen : ∀ i : Fin d,
      volume (Set.Ioo ((m i : ℝ) / L i) ((m i + 1 : ℝ) / L i)) = ENNReal.ofReal ((L i)⁻¹) := by
    intro i
    rw [Real.volume_Ioo]
    congr 1
    have hne : L i ≠ 0 := (hL i).ne'
    field_simp [hne]
    ring
  simp_rw [hlen]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hL i).le), Finset.prod_inv_distrib]

private lemma pairwiseDisjoint_openModeCell {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    Pairwise (Function.onFun Disjoint (openModeCell L)) := by
  intro m₁ m₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hex : ∃ i : Fin d, m₁ i ≠ m₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have h1 := hy₁ i
  have h2 := hy₂ i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (m₁ i + 1 : ℝ) ≤ (m₂ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : (m₁ i + 1 : ℝ) / L i ≤ (m₂ i : ℝ) / L i :=
      div_le_div_of_nonneg_right hle (hL i).le
    linarith
  · have hle : (m₂ i + 1 : ℝ) ≤ (m₁ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : (m₂ i + 1 : ℝ) / L i ≤ (m₁ i : ℝ) / L i :=
      div_le_div_of_nonneg_right hle (hL i).le
    linarith

private lemma openModeCell_subset_ball_inter_posOrthant {d : ℕ} (hd : 1 ≤ d)
    {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {m : Fin d → ℕ} (hm : m ∈ boxModesBelow L Λ) :
    openModeCell L m ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt Λ / Real.pi) ∩ posOrthant d := by
  intro y hy
  refine ⟨?_, fun i => lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) (hL i).le) (hy i).1⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hR_nonneg : 0 ≤ Real.sqrt Λ / Real.pi := div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  have hsum_lt : ∑ i : Fin d, (y i) ^ 2 < ∑ i : Fin d, ((m i + 1 : ℝ) / L i) ^ 2 := by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
    have hy_pos : 0 < y i := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) (hL i).le) (hy i).1
    exact pow_lt_pow_left₀ (hy i).2 hy_pos.le (by norm_num)
  have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hsq_lt : ‖y‖ ^ 2 < (Real.sqrt Λ / Real.pi) ^ 2 := by
    calc ‖y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := hnorm_sq
      _ < ∑ i : Fin d, ((m i + 1 : ℝ) / L i) ^ 2 := hsum_lt
      _ = boxEigval L m / Real.pi ^ 2 := by
        unfold boxEigval
        have hpi : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
        field_simp [hpi]
      _ ≤ Λ / Real.pi ^ 2 := div_le_div_of_nonneg_right hm (sq_nonneg _)
      _ = (Real.sqrt Λ / Real.pi) ^ 2 := by rw [div_pow, Real.sq_sqrt hΛ]
  nlinarith [norm_nonneg y, hR_nonneg]

/-- **Pólya's Conjecture (Counting Form) for ALL `d`-Dimensional Rectangular Boxes:**
For every `d ≥ 1`, positive side lengths `L : Fin d → ℝ`, and `Λ ≥ 0`,
`N(Λ; ∏ i, (0, L i)) ≤ (2π)^(-d) * ω_d * (∏ i, L i) * Λ^(d/2)`. -/
theorem polya_box_counting {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (boxCount L Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∏ i : Fin d, L i) * Λ ^ ((d : ℝ) / 2) := by
  let F : Finset (Fin d → ℕ) := (boxModesBelow_finite hL Λ).toFinset
  let R : ℝ := Real.sqrt Λ / Real.pi
  have hR_nonneg : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  have hvol_pos : 0 < ∏ i : Fin d, L i := Finset.prod_pos fun i _ => hL i
  have hsub : (⋃ m ∈ F, openModeCell L m) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ posOrthant d := by
    refine Set.iUnion₂_subset fun m hm => ?_
    exact openModeCell_subset_ball_inter_posOrthant hd hL hΛ
      ((Set.Finite.mem_toFinset _).mp hm)
  have hdisj : (F : Set (Fin d → ℕ)).PairwiseDisjoint (openModeCell L) :=
    fun m₁ _ m₂ _ hne => pairwiseDisjoint_openModeCell hL hne
  have hmeas_le : ∑ m ∈ F, volume (openModeCell L m) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ posOrthant d) := by
    rw [← measure_biUnion_finset hdisj (fun m _ => (isOpen_openModeCell L m).measurableSet)]
    exact measure_mono hsub
  simp_rw [volume_openModeCell hL] at hmeas_le
  rw [Finset.sum_const, nsmul_eq_mul] at hmeas_le
  have hball_fin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ posOrthant d) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) ?_)
    rw [volume_ball_eq_omega_d hd hR_nonneg 0]
    exact ENNReal.ofReal_lt_top
  have hreal_le := ENNReal.toReal_mono hball_fin hmeas_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hvol_pos.le),
    volume_ball_inter_posOrthant_toReal hd hR_nonneg] at hreal_le
  have hF_card : (F.card : ℝ) = (boxCount L Λ : ℝ) := by
    congr 1
    rw [boxCount, Set.ncard_eq_toFinset_card (boxModesBelow L Λ) (boxModesBelow_finite hL Λ)]
  rw [hF_card] at hreal_le
  have hmul : (boxCount L Λ : ℝ) ≤
      ((2 : ℝ) ^ (-(d : ℝ)) * omega_d d * R ^ d) * (∏ i : Fin d, L i) := by
    calc (boxCount L Λ : ℝ)
        = (boxCount L Λ : ℝ) * (∏ i : Fin d, L i)⁻¹ * (∏ i : Fin d, L i) := by
          field_simp [hvol_pos.ne']
      _ ≤ ((2 : ℝ) ^ (-(d : ℝ)) * omega_d d * R ^ d) * (∏ i : Fin d, L i) :=
          mul_le_mul_of_nonneg_right hreal_le hvol_pos.le
  have hRpow : (2 : ℝ) ^ (-(d : ℝ)) * R ^ d =
      (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ ((d : ℝ) / 2) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [show R ^ d = (Real.sqrt Λ) ^ d / Real.pi ^ d from div_pow _ _ d,
      show (Real.sqrt Λ) ^ d = Λ ^ ((d : ℝ) / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hΛ]
        congr 1; ring,
      Real.rpow_neg zero_le_two, Real.rpow_neg h2pi.le,
      Real.rpow_natCast, Real.rpow_natCast, mul_pow, mul_inv]
    ring
  calc (boxCount L Λ : ℝ)
      ≤ ((2 : ℝ) ^ (-(d : ℝ)) * omega_d d * R ^ d) * (∏ i : Fin d, L i) := hmul
    _ = ((2 : ℝ) ^ (-(d : ℝ)) * R ^ d) * omega_d d * (∏ i : Fin d, L i) := by ring
    _ = (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∏ i : Fin d, L i) * Λ ^ ((d : ℝ) / 2) := by
        rw [hRpow]; ring

/-- **Pólya's Conjecture (Eigenvalue Form) for ALL `d`-Dimensional Rectangular Boxes:**
For every `d ≥ 1`, positive side lengths `L : Fin d → ℝ`, and `k : ℕ`,
`(2π)^2 * ((k + 1) / (ω_d * ∏ i, L i))^(2/d) ≤ boxEigvalOrdered L k`. -/
theorem polya_box_eigenvalue {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (k : ℕ) :
    (2 * Real.pi) ^ 2 * ((k + 1 : ℝ) / (omega_d d * ∏ i : Fin d, L i)) ^ ((2 : ℝ) / d) ≤
      boxEigvalOrdered L k := by
  have hvol : 0 < ∏ i : Fin d, L i := Finset.prod_pos fun i _ => hL i
  have hΛ : 0 ≤ boxEigvalOrdered L k := (boxEigvalOrdered_pos hd hL k).le
  have hk_le : (k + 1 : ℝ) ≤ weylCount d (∏ i : Fin d, L i) (boxEigvalOrdered L k) := by
    calc (k + 1 : ℝ)
        = ((k + 1 : ℕ) : ℝ) := by norm_cast
      _ ≤ (boxCount L (boxEigvalOrdered L k) : ℝ) :=
          Nat.cast_le.mpr (le_boxCount_boxEigvalOrdered hd hL k)
      _ ≤ weylCount d (∏ i : Fin d, L i) (boxEigvalOrdered L k) :=
          polya_box_counting hd hL hΛ
  exact polya_eigenvalue_of_counting hd hvol hΛ (by positivity) hk_le

end PolyaBoxUpperBound

section WeylAsymptoticAndSharpness

/-- Half-open frequency-space cell `∏ i, [m_i / L_i, (m_i + 1) / L_i)` associated with mode `m`. -/
private def halfOpenModeCell {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, (m i : ℝ) / L i ≤ y i ∧ y i < (m i + 1 : ℝ) / L i}

private lemma measurableSet_halfOpenModeCell {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℕ) :
    MeasurableSet (halfOpenModeCell L m) := by
  have h : halfOpenModeCell L m = ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) => y i) ⁻¹'
      Set.Ico ((m i : ℝ) / L i) ((m i + 1 : ℝ) / L i) := by
    ext y
    simp [halfOpenModeCell, Set.mem_Ico]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma volume_halfOpenModeCell {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (m : Fin d → ℕ) :
    volume (halfOpenModeCell L m) = ENNReal.ofReal ((∏ i : Fin d, L i)⁻¹) := by
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' halfOpenModeCell L m =
      Set.univ.pi (fun i => Set.Ico ((m i : ℝ) / L i) ((m i + 1 : ℝ) / L i)) := by
    ext x
    simp [halfOpenModeCell, Set.mem_pi, Set.mem_Ico]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_halfOpenModeCell L m).nullMeasurableSet, hpre, volume_pi_pi]
  have hlen : ∀ i : Fin d,
      volume (Set.Ico ((m i : ℝ) / L i) ((m i + 1 : ℝ) / L i)) = ENNReal.ofReal ((L i)⁻¹) := by
    intro i
    rw [Real.volume_Ico]
    congr 1
    have hne : L i ≠ 0 := (hL i).ne'
    field_simp [hne]
    ring
  simp_rw [hlen]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hL i).le), Finset.prod_inv_distrib]

/-- Euclidean diameter `√(∑ i, (1 / L i)^2)` of one frequency-space mode cell. -/
noncomputable def boxCellDiag {d : ℕ} (L : Fin d → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i : Fin d => (1 : ℝ) / L i) : EuclideanSpace ℝ (Fin d))‖

lemma boxCellDiag_nonneg {d : ℕ} (L : Fin d → ℝ) : 0 ≤ boxCellDiag L := norm_nonneg _

/-- Complementary geometric covering lower bound on `boxCount L Λ`: whenever
`boxCellDiag L ≤ √Λ / π`, the half-open mode cells for modes with `boxEigval L m ≤ Λ` cover
the shrunken positive-orthant ball of radius `√Λ / π - boxCellDiag L`. -/
theorem boxCount_lower_bound {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hR : boxCellDiag L ≤ Real.sqrt Λ / Real.pi) :
    (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∏ i : Fin d, L i) *
        (Real.sqrt Λ - Real.pi * boxCellDiag L) ^ d ≤ (boxCount L Λ : ℝ) := by
  let diag : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (1 : ℝ) / L i)
  let r : ℝ := Real.sqrt Λ / Real.pi - boxCellDiag L
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hR
  let F : Finset (Fin d → ℕ) := (boxModesBelow_finite hL Λ).toFinset
  have hcov : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ∩ posOrthant d ⊆
      ⋃ m ∈ F, halfOpenModeCell L m := by
    intro y hy
    let m : Fin d → ℕ := fun i => Nat.floor (y i * L i)
    have hy_cell : y ∈ halfOpenModeCell L m := by
      intro i
      have hprod_nonneg : 0 ≤ y i * L i := mul_nonneg (hy.2 i).le (hL i).le
      have hlo : (m i : ℝ) ≤ y i * L i := Nat.floor_le hprod_nonneg
      have hhi : y i * L i < (m i : ℝ) + 1 := Nat.lt_floor_add_one (y i * L i)
      exact ⟨(div_le_iff₀ (hL i)).mpr hlo, (lt_div_iff₀ (hL i)).mpr hhi⟩
    have hm_in_F : m ∈ F := by
      rw [Set.Finite.mem_toFinset]
      change boxEigval L m ≤ Λ
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (m i + 1 : ℝ) / L i)
      have hu_le : ‖u‖ ≤ ‖y + diag‖ := by
        have hsq : ‖u‖ ^ 2 ≤ ‖y + diag‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [u, diag, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
          have h1 : (m i : ℝ) / L i ≤ y i := (hy_cell i).1
          have h2 : (m i + 1 : ℝ) / L i = (m i : ℝ) / L i + 1 / L i := by
            rw [add_div]
          have h3 : 0 ≤ (m i + 1 : ℝ) / L i := div_nonneg (by positivity) (hL i).le
          have h4 : (m i + 1 : ℝ) / L i ≤ y i + 1 / L i := by linarith
          nlinarith
        nlinarith [norm_nonneg u, norm_nonneg (y + diag)]
      have hy_lt : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
      have hdiag_eq : ‖diag‖ = boxCellDiag L := rfl
      have hu_lt : ‖u‖ < Real.sqrt Λ / Real.pi := by
        calc ‖u‖ ≤ ‖y + diag‖ := hu_le
          _ ≤ ‖y‖ + ‖diag‖ := norm_add_le y diag
          _ < r + boxCellDiag L := by linarith
          _ = Real.sqrt Λ / Real.pi := sub_add_cancel _ _
      have hu_sq : ∑ i : Fin d, ((m i + 1 : ℝ) / L i) ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [u, Real.norm_eq_abs, div_pow, sq_abs]
      unfold boxEigval
      rw [hu_sq]
      have hsq_le : ‖u‖ ^ 2 ≤ (Real.sqrt Λ / Real.pi) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg u) hu_lt.le 2
      rw [div_pow, Real.sq_sqrt hΛ] at hsq_le
      have hmul := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg Real.pi)
      have hpi2 : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
      calc Real.pi ^ 2 * ‖u‖ ^ 2 ≤ Real.pi ^ 2 * (Λ / Real.pi ^ 2) := hmul
        _ = Λ := by field_simp [hpi2]
    exact Set.mem_biUnion hm_in_F hy_cell
  have hvol_pos : 0 < ∏ i : Fin d, L i := Finset.prod_pos fun i _ => hL i
  have hmeas_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ∩ posOrthant d) ≤
      ∑ m ∈ F, volume (halfOpenModeCell L m) :=
    le_trans (measure_mono hcov) (measure_biUnion_finset_le F (halfOpenModeCell L))
  simp_rw [volume_halfOpenModeCell hL] at hmeas_le
  rw [Finset.sum_const, nsmul_eq_mul] at hmeas_le
  have hfin_rhs : (F.card : ENNReal) * ENNReal.ofReal ((∏ i : Fin d, L i)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hreal_le := ENNReal.toReal_mono hfin_rhs hmeas_le
  rw [volume_ball_inter_posOrthant_toReal hd hr_nonneg, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (inv_nonneg.mpr hvol_pos.le)] at hreal_le
  have hF_card : (F.card : ℝ) = (boxCount L Λ : ℝ) := by
    congr 1
    rw [boxCount, Set.ncard_eq_toFinset_card (boxModesBelow L Λ) (boxModesBelow_finite hL Λ)]
  rw [hF_card] at hreal_le
  have hmul : ((2 : ℝ) ^ (-(d : ℝ)) * omega_d d * r ^ d) * (∏ i : Fin d, L i) ≤
      (boxCount L Λ : ℝ) := by
    calc ((2 : ℝ) ^ (-(d : ℝ)) * omega_d d * r ^ d) * (∏ i : Fin d, L i)
        ≤ ((boxCount L Λ : ℝ) * (∏ i : Fin d, L i)⁻¹) * (∏ i : Fin d, L i) :=
          mul_le_mul_of_nonneg_right hreal_le hvol_pos.le
      _ = (boxCount L Λ : ℝ) := by field_simp [hvol_pos.ne']
  have hrew : ((2 : ℝ) ^ (-(d : ℝ)) * omega_d d * r ^ d) * (∏ i : Fin d, L i) =
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∏ i : Fin d, L i) *
        (Real.sqrt Λ - Real.pi * boxCellDiag L) ^ d := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hr_eq : r = (Real.sqrt Λ - Real.pi * boxCellDiag L) / Real.pi := by
      dsimp only [r]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    rw [hr_eq, div_pow, Real.rpow_neg zero_le_two, Real.rpow_neg h2pi.le,
      Real.rpow_natCast, Real.rpow_natCast, mul_pow, mul_inv]
    ring
  linarith

/-- **Exact Weyl Asymptotic Law for ALL `d`-Dimensional Rectangular Boxes:**
`boxCount L Λ / weylCount d (∏ i, L i) Λ → 1` as `Λ → +∞`. -/
theorem polya_box_sharp_weyl_asymptotic {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) :
    Tendsto (fun Λ : ℝ => (boxCount L Λ : ℝ) / weylCount d (∏ i : Fin d, L i) Λ)
      atTop (𝓝 1) := by
  have hvol : 0 < ∏ i : Fin d, L i := Finset.prod_pos fun i _ => hL i
  let g : ℝ → ℝ := fun Λ => (1 - Real.pi * boxCellDiag L / Real.sqrt Λ) ^ d
  have hg_tendsto : Tendsto g atTop (𝓝 1) := by
    have hsqrt : Tendsto Real.sqrt atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx => by
        have h1 : max b 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hx
        exact le_trans (le_max_left b 0) h1⟩
    have hdiv : Tendsto (fun Λ : ℝ => Real.pi * boxCellDiag L / Real.sqrt Λ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    have hsub : Tendsto (fun Λ : ℝ => 1 - Real.pi * boxCellDiag L / Real.sqrt Λ) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv
    simpa [g] using hsub.pow d
  have hlow : ∀ᶠ Λ : ℝ in atTop,
      g Λ ≤ (boxCount L Λ : ℝ) / weylCount d (∏ i : Fin d, L i) Λ := by
    filter_upwards [Filter.eventually_gt_atTop ((Real.pi * boxCellDiag L) ^ 2)] with Λ hΛ_gt
    have hΛ_pos : 0 < Λ := lt_of_le_of_lt (sq_nonneg _) hΛ_gt
    have hsqrt_pos : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ_pos
    have hpi_diag_nonneg : 0 ≤ Real.pi * boxCellDiag L :=
      mul_nonneg Real.pi_pos.le (boxCellDiag_nonneg L)
    have hpi_diag_lt : Real.pi * boxCellDiag L < Real.sqrt Λ := by
      have hsq : (Real.pi * boxCellDiag L) ^ 2 < (Real.sqrt Λ) ^ 2 := by
        rwa [Real.sq_sqrt hΛ_pos.le]
      nlinarith
    have hR : boxCellDiag L ≤ Real.sqrt Λ / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith
    have hlb := boxCount_lower_bound hd hL hΛ_pos.le hR
    have hweyl_pos : 0 < weylCount d (∏ i : Fin d, L i) Λ := weylCount_pos hvol hΛ_pos
    rw [le_div_iff₀ hweyl_pos]
    have hpow_eq : g Λ * weylCount d (∏ i : Fin d, L i) Λ =
        (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∏ i : Fin d, L i) *
          (Real.sqrt Λ - Real.pi * boxCellDiag L) ^ d := by
      unfold g weylCount
      have hsqrt_pow : Λ ^ ((d : ℝ) / 2) = (Real.sqrt Λ) ^ d := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hΛ_pos.le]
        congr 1; ring
      rw [hsqrt_pow]
      have hfactor : (1 - Real.pi * boxCellDiag L / Real.sqrt Λ) ^ d * (Real.sqrt Λ) ^ d =
          (Real.sqrt Λ - Real.pi * boxCellDiag L) ^ d := by
        rw [← mul_pow]
        congr 1
        field_simp [hsqrt_pos.ne']
      calc (1 - Real.pi * boxCellDiag L / Real.sqrt Λ) ^ d *
            ((2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∏ i : Fin d, L i) * (Real.sqrt Λ) ^ d)
          = (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∏ i : Fin d, L i) *
            ((1 - Real.pi * boxCellDiag L / Real.sqrt Λ) ^ d * (Real.sqrt Λ) ^ d) := by ring
        _ = (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∏ i : Fin d, L i) *
            (Real.sqrt Λ - Real.pi * boxCellDiag L) ^ d := by rw [hfactor]
    linarith
  have hhigh : ∀ᶠ Λ : ℝ in atTop,
      (boxCount L Λ : ℝ) / weylCount d (∏ i : Fin d, L i) Λ ≤ 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Λ hΛ_pos
    have hweyl_pos : 0 < weylCount d (∏ i : Fin d, L i) Λ := weylCount_pos hvol hΛ_pos
    rw [div_le_one hweyl_pos]
    exact polya_box_counting hd hL hΛ_pos.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_tendsto tendsto_const_nhds hlow hhigh

/-- **Exact Sharpness of Pólya's Constant `(2π)^2`:**
For every dimension `d ≥ 1` and every `C > (2π)^2`, there exists `k : ℕ` such that the
`(k + 1)`-st Dirichlet eigenvalue of the unit cube `(0, 1)^d` violates the stronger lower bound
`C * ((k + 1) / ω_d)^(2/d) ≤ λ_{k+1}`. -/
theorem polya_constant_is_sharp {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : (2 * Real.pi) ^ 2 < C) :
    ∃ k : ℕ, boxEigvalOrdered (fun _ : Fin d => (1 : ℝ)) k <
      C * ((k + 1 : ℝ) / (omega_d d * ∏ _i : Fin d, (1 : ℝ))) ^ ((2 : ℝ) / d) := by
  let L : Fin d → ℝ := fun _ => 1
  have hL : ∀ i : Fin d, 0 < L i := fun _ => one_pos
  have hvol : ∏ i : Fin d, L i = 1 := by simp [L]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2pi_sq : 0 < (2 * Real.pi) ^ 2 := sq_pos_of_pos (by positivity)
  have hC_pos : 0 < C := lt_trans h2pi_sq hC
  let α : ℝ := ((2 * Real.pi) ^ 2 / C) ^ ((d : ℝ) / 2)
  have hα_lt_one : α < 1 := by
    have hfrac_lt : (2 * Real.pi) ^ 2 / C < 1 := (div_lt_one hC_pos).mpr hC
    exact Real.rpow_lt_one (div_nonneg h2pi_sq.le hC_pos.le) hfrac_lt (by positivity)
  have htend := polya_box_sharp_weyl_asymptotic hd hL
  have hgt_α : ∀ᶠ Λ : ℝ in atTop,
      α < (boxCount L Λ : ℝ) / weylCount d (∏ i : Fin d, L i) Λ :=
    htend.eventually (Ioi_mem_nhds hα_lt_one)
  have hbig : ∀ᶠ Λ : ℝ in atTop, boxEigval L (fun _ => 0) < Λ :=
    Filter.eventually_gt_atTop _
  obtain ⟨Λ, hΛ_ratio, hΛ_big⟩ := (hgt_α.and hbig).exists
  have hΛ_pos : 0 < Λ := lt_trans (boxEigval_pos hd hL _) hΛ_big
  have hcount_pos : 1 ≤ boxCount L Λ := by
    have hmem : (fun _ : Fin d => (0 : ℕ)) ∈ boxModesBelow L Λ := hΛ_big.le
    have h1 : ({(fun _ : Fin d => (0 : ℕ))} : Set (Fin d → ℕ)).ncard ≤ (boxModesBelow L Λ).ncard :=
      Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hmem) (boxModesBelow_finite hL Λ)
    simpa [boxCount] using h1
  let k : ℕ := boxCount L Λ - 1
  have hk_add : k + 1 = boxCount L Λ := Nat.sub_add_cancel hcount_pos
  have heig_le_Λ : boxEigvalOrdered L k ≤ Λ := by
    refine csInf_le ⟨0, ?_⟩ ?_
    · intro μ hμ
      change k + 1 ≤ boxCount L μ at hμ
      by_contra hneg
      push Not at hneg
      rw [boxCount_eq_zero_of_lt_zero L hneg] at hμ
      omega
    · change k + 1 ≤ boxCount L Λ
      omega
  refine ⟨k, ?_⟩
  by_contra hge
  push Not at hge
  have hC_le_Λ : C * ((boxCount L Λ : ℝ) / (omega_d d * ∏ i : Fin d, L i)) ^ ((2 : ℝ) / d) ≤ Λ := by
    have hcast : (k + 1 : ℝ) = (boxCount L Λ : ℝ) := by exact_mod_cast hk_add
    rw [← hcast]
    exact le_trans hge heig_le_Λ
  have hden : 0 < omega_d d * ∏ i : Fin d, L i := by
    rw [hvol, mul_one]; exact omega_d_pos d
  have h1 : ((boxCount L Λ : ℝ) / (omega_d d * ∏ i : Fin d, L i)) ^ ((2 : ℝ) / d) ≤ Λ / C := by
    rw [le_div_iff₀ hC_pos]
    linarith
  have h2 : (((boxCount L Λ : ℝ) / (omega_d d * ∏ i : Fin d, L i)) ^ ((2 : ℝ) / d)) ^ ((d : ℝ) / 2) ≤
      (Λ / C) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hden.le) _) h1
      (by positivity)
  have hlhs : (((boxCount L Λ : ℝ) / (omega_d d * ∏ i : Fin d, L i)) ^ ((2 : ℝ) / d)) ^
      ((d : ℝ) / 2) = (boxCount L Λ : ℝ) / (omega_d d * ∏ i : Fin d, L i) := by
    rw [← Real.rpow_mul (div_nonneg (Nat.cast_nonneg _) hden.le)]
    have e : ((2 : ℝ) / d) * ((d : ℝ) / 2) = 1 := by field_simp [hd_pos.ne']
    rw [e, Real.rpow_one]
  rw [hlhs, div_le_iff₀ hden] at h2
  have hratio_le : (boxCount L Λ : ℝ) / weylCount d (∏ i : Fin d, L i) Λ ≤ α := by
    have hweyl_pos : 0 < weylCount d (∏ i : Fin d, L i) Λ := by
      rw [hvol]; exact weylCount_pos one_pos hΛ_pos
    rw [div_le_iff₀ hweyl_pos]
    have hα_weyl : α * weylCount d (∏ i : Fin d, L i) Λ =
        (Λ / C) ^ ((d : ℝ) / 2) * (omega_d d * ∏ i : Fin d, L i) := by
      unfold α weylCount
      have h2pi : 0 < 2 * Real.pi := by positivity
      have h1' : ((2 * Real.pi) ^ 2 / C) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ)) *
          Λ ^ ((d : ℝ) / 2) = (Λ / C) ^ ((d : ℝ) / 2) := by
        rw [Real.div_rpow h2pi_sq.le hC_pos.le, Real.div_rpow hΛ_pos.le hC_pos.le,
          show ((2 * Real.pi) ^ 2 : ℝ) = (2 * Real.pi) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul h2pi.le,
          show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring]
        have hcancel : (2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ)) = 1 := by
          rw [← Real.rpow_add h2pi]
          simp
        calc (2 * Real.pi) ^ (d : ℝ) / C ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ)) *
              Λ ^ ((d : ℝ) / 2)
            = ((2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ))) *
              (Λ ^ ((d : ℝ) / 2) / C ^ ((d : ℝ) / 2)) := by ring
          _ = Λ ^ ((d : ℝ) / 2) / C ^ ((d : ℝ) / 2) := by rw [hcancel, one_mul]
      calc ((2 * Real.pi) ^ 2 / C) ^ ((d : ℝ) / 2) *
            ((2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∏ i : Fin d, L i) * Λ ^ ((d : ℝ) / 2))
          = (((2 * Real.pi) ^ 2 / C) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ)) *
            Λ ^ ((d : ℝ) / 2)) * (omega_d d * ∏ i : Fin d, L i) := by ring
        _ = (Λ / C) ^ ((d : ℝ) / 2) * (omega_d d * ∏ i : Fin d, L i) := by rw [h1']
    linarith
  linarith

end WeylAsymptoticAndSharpness

end PolyaEigenvalues
