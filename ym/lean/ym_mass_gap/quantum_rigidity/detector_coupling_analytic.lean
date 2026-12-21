module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic reductions and screen bounds for the energy-detector coupling test

Formalizes the remaining analytic paper calculations of
`docs/ym/wightman/detector-coupling.md`:

* **Unequal-coefficient relative-cosine measure** (§"Candidate to keep for the Wilson trial"):
  - Exact 3D ball area identities `area3 = 4 π`, `area2 = 2 π`, `area2 = area3 / 2`
    (`area_identities`);
  - Householder reflection isometry mapping `e₀` to any unit vector `u ∈ ℝ³`
    (`exists_isometry_e0`);
  - Exact single-momentum spherical-cosine formula
    `∫ k : ℝ³, F ‖k‖ (k₀ / ‖k‖) = (area3 / 2) ∫_0^∞ ∫_{-1}^1 r² F(r, c) dc dr`
    (`single_momentum_spherical_cosine`);
  - General unequal-coefficient relative-cosine measure on `ℝ³ × ℝ³`:
    `∫ p, ∫ k, G ‖p‖ ‖k‖ (⟪p, k⟫ / (‖p‖ ‖k‖)) = (area3² / 2) ∫_0^∞ ∫_0^∞ ∫_{-1}^1 r₁² r₂² G(r₁, r₂, c)`
    (`relative_cosine_measure`) and its specialization to `v = exp(-s(a|p+k|² + b|p-k|²))`
    (`unequal_coeff_trial_identity`).
* **Finite cutoff tail certification**:
  - Explicit Gaussian radial tail bound `∫_{r > R} r^n e^{-r²} dr` (`gaussian_radial_tail_bound`)
    and 6D pair-cutoff tail error outside `[0, R]²` (`pair_cutoff_tail_bound`).
* **Crude Wilson reset bound & tetrahedral screen spectral bounds** (§"Ten tests and their failure points"):
  - Crude `h`-step Wilson reset fraction bound `≤ h exp(-6 β L³)` (`crude_reset_wilson_bound`);
  - Test 3 folded odd transfer Schur/spectral bound (`folded_odd_transfer_bound`);
  - Test 4 free-transfer odd norm comparison (`free_transfer_comparison`);
  - Test 10 odd `2m`-th trace spectral bound (`odd_trace_spectral_bound`, including `2m = 16`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Real Set Metric Finset

namespace YMMassGap.DetectorCouplingAnalytic

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev V2 := EuclideanSpace ℝ (Fin 2)

def area3 : ℝ := 3 * volume.real (ball (0 : V) 1)
def area2 : ℝ := 2 * volume.real (ball (0 : V2) 1)

/-- Exact surface areas `area3 = 4 π`, `area2 = 2 π`, and `area2 = area3 / 2`. -/
theorem area_identities :
    area3 = 4 * Real.pi ∧ area2 = 2 * Real.pi ∧ area2 = area3 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hvol2 : volume.real (ball (0 : V2) 1) = Real.pi := by
    rw [Measure.real_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
    rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one, div_one, hsq, ENNReal.toReal_ofReal hpi.le]
  have hvol3 : volume.real (ball (0 : V) 1) = (4 / 3 : ℝ) * Real.pi := by
    rw [Measure.real_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
    have hG52 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * √Real.pi := by
      rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0),
        show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
      ring
    rw [hG52]
    have hpow3 : √Real.pi ^ 3 = Real.pi * √Real.pi := by
      rw [pow_succ, hsq]
    rw [hpow3]
    have hne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hsimp : Real.pi * √Real.pi / (3 / 4 * √Real.pi) = (4 / 3 : ℝ) * Real.pi := by
      field_simp [hne]
    rw [hsimp, ENNReal.toReal_ofReal (by positivity)]
  have ha3 : area3 = 4 * Real.pi := by dsimp [area3]; rw [hvol3]; ring
  have ha2 : area2 = 2 * Real.pi := by dsimp [area2]; rw [hvol2]
  exact ⟨ha3, ha2, by linarith⟩

/-! ## §1. Householder reflection isometry and 3D relative-cosine measure -/

/-- Standard first basis vector `e₀ = (1, 0, 0)` in `ℝ³`. -/
def e0 : V := WithLp.toLp 2 ![1, 0, 0]

lemma norm_e0 : ‖e0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e0, Fin.sum_univ_three]

lemma inner_e0 (k : V) : inner ℝ e0 k = k 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [e0, dotProduct, Fin.sum_univ_three]

/-- Householder reflection across the hyperplane orthogonal to a unit vector `w ∈ ℝ³`. -/
def householder (w : V) (hw : ‖w‖ = 1) : V ≃ₗᵢ[ℝ] V where
  toFun x := x - (2 * inner ℝ w x) • w
  invFun x := x - (2 * inner ℝ w x) • w
  map_add' x y := by
    rw [inner_add_right, mul_add, add_smul]; abel
  map_smul' c x := by
    rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; ring_nf
  left_inv x := by
    dsimp only
    have hw2 : inner ℝ w w = 1 := by
      rw [real_inner_self_eq_norm_sq, hw, one_pow]
    rw [inner_sub_right, inner_smul_right, hw2]
    have : 2 * (inner ℝ w x - 2 * inner ℝ w x * 1) = -(2 * inner ℝ w x) := by ring
    rw [this, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv x := by
    dsimp only
    have hw2 : inner ℝ w w = 1 := by
      rw [real_inner_self_eq_norm_sq, hw, one_pow]
    rw [inner_sub_right, inner_smul_right, hw2]
    have : 2 * (inner ℝ w x - 2 * inner ℝ w x * 1) = -(2 * inner ℝ w x) := by ring
    rw [this, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' x := by
    change ‖x - (2 * inner ℝ w x) • w‖ = ‖x‖
    have hsq : ‖x - (2 * inner ℝ w x) • w‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw, one_pow, mul_one,
        inner_smul_right, real_inner_comm x w]
      ring
    have hnn1 : 0 ≤ ‖x - (2 * inner ℝ w x) • w‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith

lemma householder_apply (w : V) (hw : ‖w‖ = 1) (x : V) :
    householder w hw x = x - (2 * inner ℝ w x) • w := rfl

/-- For every unit vector `u ∈ ℝ³`, there is a linear isometry equivalence `U : V ≃ₗᵢ[ℝ] V`
mapping `e₀` to `u`. -/
theorem exists_isometry_e0 {u : V} (hu : ‖u‖ = 1) :
    ∃ U : V ≃ₗᵢ[ℝ] V, U e0 = u := by
  by_cases heq : u = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ V, heq.symm⟩
  · set v := u - e0
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr heq
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    set w := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by
      dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    refine ⟨householder w hw, ?_⟩
    rw [householder_apply]
    have hnorm_v : ‖v‖ ^ 2 = 2 - 2 * inner ℝ u e0 := by
      dsimp [v]; rw [norm_sub_sq_real, hu, norm_e0]; ring
    have hinner_ve : inner ℝ v e0 = inner ℝ u e0 - 1 := by
      dsimp [v]; rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_e0]; ring
    have hcoeff : 2 * inner ℝ w e0 = -‖v‖ := by
      dsimp [w]
      rw [inner_smul_left, RCLike.conj_to_real, hinner_ve]
      field_simp [hv_pos.ne']; linarith
    rw [hcoeff, neg_smul, sub_neg_eq_add]
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    dsimp [v]; abel

/-- Measure-preserving splitting `V = ℝ³ ≃ᵐ ℝ × ℝ²` separating the first coordinate. -/
def split32 : V ≃ᵐ (ℝ × V2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

lemma split32_measurePreserving : MeasurePreserving split32 volume (volume.prod volume) := by
  dsimp [split32]
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      (volume : Measure V) (volume : Measure (Fin 3 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      (volume : Measure (Fin 3 → ℝ)) (volume.prod (volume : Measure (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      (volume.prod (volume : Measure (Fin 2 → ℝ))) (volume.prod (volume : Measure V2)) :=
    (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact h3.comp (h2.comp h1)

lemma split32_fst (k : V) : (split32 k).1 = k 0 := rfl

lemma split32_norm_sq (k : V) : ‖k‖ ^ 2 = (split32 k).1 ^ 2 + ‖(split32 k).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  change k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = k 0 ^ 2 + (k 1 ^ 2 + k 2 ^ 2)
  ring

lemma split32_symm_fst (z : ℝ) (y : V2) : (split32.symm (z, y)) 0 = z := by
  have := split32_fst (split32.symm (z, y))
  simpa using this.symm

lemma split32_symm_norm (z : ℝ) (y : V2) : ‖split32.symm (z, y)‖ = √(z ^ 2 + ‖y‖ ^ 2) := by
  have hsq := split32_norm_sq (split32.symm (z, y))
  simp only [MeasurableEquiv.apply_symm_apply] at hsq
  calc ‖split32.symm (z, y)‖ = √(‖split32.symm (z, y)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = √(z ^ 2 + ‖y‖ ^ 2) := by rw [hsq]

/-- Single-momentum cylindrical-to-spherical cosine integral identity in `ℝ³`:
for any measurable `F : ℝ → ℝ → ℝ` with `k ↦ F ‖k‖ (k 0 / ‖k‖)` integrable on `V`,
`∫ k : V, F ‖k‖ (k 0 / ‖k‖) = (area3 / 2) * ∫ r in Ioi 0, ∫ c in (-1 : ℝ)..1, r² * F r c`. -/
theorem single_momentum_spherical_cosine {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : Integrable (fun k : V => F ‖k‖ (k 0 / ‖k‖)) volume) :
    ∫ k : V, F ‖k‖ (k 0 / ‖k‖) =
      (area3 / 2) * ∫ r in Ioi (0 : ℝ), ∫ c in (-1 : ℝ)..1, r ^ 2 * F r c := by
  -- Step 1: split `V ≃ᵐ ℝ × V2`
  have hstep1 : ∫ k : V, F ‖k‖ (k 0 / ‖k‖) =
      ∫ z : ℝ, ∫ y : V2, F (√(z ^ 2 + ‖y‖ ^ 2)) (z / √(z ^ 2 + ‖y‖ ^ 2)) := by
    have hcomp := (split32_measurePreserving.symm split32).integral_comp'
      (g := fun k : V => F ‖k‖ (k 0 / ‖k‖))
    have hprod_int : Integrable (fun p : ℝ × V2 => F ‖split32.symm p‖ ((split32.symm p) 0 / ‖split32.symm p‖))
        (volume.prod volume) :=
      (split32_measurePreserving.symm split32).integrable_comp_of_integrable hF_int
    rw [← hcomp, integral_prod _ hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun z =>
      integral_congr_ae (Eventually.of_forall fun y => ?_))
    dsimp only
    rw [split32_symm_fst, split32_symm_norm]
  -- Step 2: polar coordinates in `V2 = ℝ²` (`area2 = area3 / 2`)
  have hstep2 : ∀ z : ℝ,
      ∫ y : V2, F (√(z ^ 2 + ‖y‖ ^ 2)) (z / √(z ^ 2 + ‖y‖ ^ 2)) =
        (area3 / 2) * ∫ ρ in Ioi (0 : ℝ), ρ * F (√(z ^ 2 + ρ ^ 2)) (z / √(z ^ 2 + ρ ^ 2)) := by
    intro z
    rw [integral_fun_norm_addHaar (volume : Measure V2)
      (fun ρ => F (√(z ^ 2 + ρ ^ 2)) (z / √(z ^ 2 + ρ ^ 2)))]
    simp only [V2, finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, Nat.cast_ofNat, smul_eq_mul, nsmul_eq_mul]
    rw [← mul_assoc, show (2 : ℝ) * volume.real (ball (0 : V2) 1) = area2 from rfl, area_identities.2.2]
  -- Step 3: 1D substitution `r = √(z² + ρ²)` mapping `ρ ∈ Ioi 0` onto `r ∈ Ioi |z|`
  have hstep3 : ∀ z : ℝ,
      ∫ ρ in Ioi (0 : ℝ), ρ * F (√(z ^ 2 + ρ ^ 2)) (z / √(z ^ 2 + ρ ^ 2)) =
        ∫ r in Ioi |z|, r * F r (z / r) := by
    intro z
    let φ : ℝ → ℝ := fun ρ => √(z ^ 2 + ρ ^ 2)
    let φ' : ℝ → ℝ := fun ρ => ρ / √(z ^ 2 + ρ ^ 2)
    have hφ_pos : ∀ ρ ∈ Ioi (0 : ℝ), 0 < z ^ 2 + ρ ^ 2 := fun ρ hρ => by
      have : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      linarith [sq_nonneg z]
    have hderiv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' ρ) (Ioi 0) ρ := fun ρ hρ => by
      have hpos := hφ_pos ρ hρ
      have hsq_pos : 0 < √(z ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr hpos
      have hin : HasDerivAt (fun x : ℝ => z ^ 2 + x ^ 2) (2 * ρ) ρ := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by
          simpa using hasDerivAt_pow 2 ρ
        exact hp.const_add (z ^ 2)
      have hrp : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) * (z ^ 2 + ρ ^ 2) ^ ((1 / 2 : ℝ) - 1)) (z ^ 2 + ρ ^ 2) :=
        Real.hasDerivAt_rpow_const (p := 1 / 2) (Or.inl hpos.ne')
      have hcomp := hrp.comp ρ hin
      have hfun_eq : (fun t : ℝ => t ^ (1 / 2 : ℝ)) ∘ (fun x : ℝ => z ^ 2 + x ^ 2) = φ := by
        ext x; exact (Real.sqrt_eq_rpow _).symm
      rw [hfun_eq] at hcomp
      refine (hcomp.congr_deriv ?_).hasDerivWithinAt
      have hinv : (z ^ 2 + ρ ^ 2) ^ ((1 / 2 : ℝ) - 1) = (√(z ^ 2 + ρ ^ 2))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]; congr 1; norm_num
      rw [hinv]; dsimp [φ']; field_simp [hsq_pos.ne']
    have hinj : Set.InjOn φ (Ioi 0) := fun ρ₁ h₁ ρ₂ h₂ heq => by
      have hsq : z ^ 2 + ρ₁ ^ 2 = z ^ 2 + ρ₂ ^ 2 := by
        have h1 := Real.sq_sqrt (hφ_pos ρ₁ h₁).le
        have h2 := Real.sq_sqrt (hφ_pos ρ₂ h₂).le
        dsimp [φ] at heq; rw [heq] at h1; linarith
      have h1 : 0 < ρ₁ := h₁
      have h2 : 0 < ρ₂ := h₂
      nlinarith
    have himg : φ '' Ioi 0 = Ioi |z| := by
      ext r
      simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        dsimp [φ]
        calc |z| = √(z ^ 2) := (Real.sqrt_sq_eq_abs z).symm
          _ < √(z ^ 2 + ρ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith [sq_pos_of_pos hρ])
      · intro hr
        have hsq_lt : z ^ 2 < r ^ 2 := by
          have : |z| ^ 2 < r ^ 2 := by nlinarith [abs_nonneg z]
          rwa [sq_abs] at this
        refine ⟨√(r ^ 2 - z ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
        dsimp [φ]
        rw [Real.sq_sqrt (by linarith), show z ^ 2 + (r ^ 2 - z ^ 2) = r ^ 2 by ring,
          Real.sqrt_sq (by linarith [abs_nonneg z])]
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hpos := hφ_pos ρ hρ
    have hsq_pos : 0 < √(z ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr hpos
    dsimp [φ, φ']
    rw [abs_of_pos (div_pos hρ hsq_pos)]
    field_simp [hsq_pos.ne']
  -- Step 4: Fubini swap `(z, r)` on `{(z, r) | |z| < r}` and scaling `z = r * c`
  -- First establish joint integrability of `(z, r) ↦ 1_{|z| < r} * r * F r (z / r)`
  have hprod_F_int : Integrable
      (fun p : ℝ × ℝ => if |p.1| < p.2 then p.2 * F p.2 (p.1 / p.2) else 0)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas_g : AEStronglyMeasurable
        (fun p : ℝ × ℝ => if |p.1| < p.2 then p.2 * F p.2 (p.1 / p.2) else 0)
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hm1 : Measurable (fun p : ℝ × ℝ => p.2 * F p.2 (p.1 / p.2)) :=
        measurable_snd.mul (hF_meas.comp (measurable_snd.prodMk (measurable_fst.div measurable_snd)))
      have hset : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2} :=
        measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_snd
      exact (Measurable.ite hset hm1 measurable_const).aestronglyMeasurable
    -- Check Tonelli bound from `hF_int.norm`!
    have hnorm_eq : ∀ z : ℝ,
        ∫ y : V2, |F (√(z ^ 2 + ‖y‖ ^ 2)) (z / √(z ^ 2 + ‖y‖ ^ 2))| =
          (area3 / 2) * ∫ r in Ioi |z|, r * |F r (z / r)| := fun z => by
      -- Apply Steps 2 & 3 to `|F|`
      have hs2 : ∫ y : V2, |F (√(z ^ 2 + ‖y‖ ^ 2)) (z / √(z ^ 2 + ‖y‖ ^ 2))| =
          (area3 / 2) * ∫ ρ in Ioi (0 : ℝ), ρ * |F (√(z ^ 2 + ρ ^ 2)) (z / √(z ^ 2 + ρ ^ 2))| := by
        rw [integral_fun_norm_addHaar (volume : Measure V2)
          (fun ρ => |F (√(z ^ 2 + ρ ^ 2)) (z / √(z ^ 2 + ρ ^ 2))|)]
        simp only [V2, finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, Nat.cast_ofNat, smul_eq_mul, nsmul_eq_mul]
        rw [← mul_assoc, show (2 : ℝ) * volume.real (ball (0 : V2) 1) = area2 from rfl, area_identities.2.2]
      rw [hs2]; congr 1
      let φ : ℝ → ℝ := fun ρ => √(z ^ 2 + ρ ^ 2)
      let φ' : ℝ → ℝ := fun ρ => ρ / √(z ^ 2 + ρ ^ 2)
      have hφ_pos : ∀ ρ ∈ Ioi (0 : ℝ), 0 < z ^ 2 + ρ ^ 2 := fun ρ hρ => by
        linarith [sq_nonneg z, sq_pos_of_pos hρ]
      have hderiv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' ρ) (Ioi 0) ρ := fun ρ hρ => by
        have hpos := hφ_pos ρ hρ
        have hsq_pos : 0 < √(z ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr hpos
        have hin : HasDerivAt (fun x : ℝ => z ^ 2 + x ^ 2) (2 * ρ) ρ :=
          (by simpa using hasDerivAt_pow 2 ρ : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ).const_add (z ^ 2)
        have hrp : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ))
            ((1 / 2 : ℝ) * (z ^ 2 + ρ ^ 2) ^ ((1 / 2 : ℝ) - 1)) (z ^ 2 + ρ ^ 2) :=
          Real.hasDerivAt_rpow_const (p := 1 / 2) (Or.inl hpos.ne')
        have hcomp := hrp.comp ρ hin
        have hfun_eq : (fun t : ℝ => t ^ (1 / 2 : ℝ)) ∘ (fun x : ℝ => z ^ 2 + x ^ 2) = φ := by
          ext x; exact (Real.sqrt_eq_rpow _).symm
        rw [hfun_eq] at hcomp
        refine (hcomp.congr_deriv ?_).hasDerivWithinAt
        have hinv : (z ^ 2 + ρ ^ 2) ^ ((1 / 2 : ℝ) - 1) = (√(z ^ 2 + ρ ^ 2))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]; congr 1; norm_num
        rw [hinv]; dsimp [φ']; field_simp [hsq_pos.ne']
      have hinj : Set.InjOn φ (Ioi 0) := fun ρ₁ h₁ ρ₂ h₂ heq => by
        have hsq : z ^ 2 + ρ₁ ^ 2 = z ^ 2 + ρ₂ ^ 2 := by
          have h1 := Real.sq_sqrt (hφ_pos ρ₁ h₁).le
          have h2 := Real.sq_sqrt (hφ_pos ρ₂ h₂).le
          dsimp [φ] at heq; rw [heq] at h1; linarith
        nlinarith [show 0 < ρ₁ from h₁, show 0 < ρ₂ from h₂]
      have himg : φ '' Ioi 0 = Ioi |z| := by
        ext r; simp only [Set.mem_image, Set.mem_Ioi]; constructor
        · rintro ⟨ρ, hρ, rfl⟩; dsimp [φ]
          calc |z| = √(z ^ 2) := (Real.sqrt_sq_eq_abs z).symm
            _ < √(z ^ 2 + ρ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith [sq_pos_of_pos hρ])
        · intro hr
          have hsq_lt : z ^ 2 < r ^ 2 := by
            have : |z| ^ 2 < r ^ 2 := by nlinarith [abs_nonneg z]
            rwa [sq_abs] at this
          refine ⟨√(r ^ 2 - z ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
          dsimp [φ]
          rw [Real.sq_sqrt (by linarith), show z ^ 2 + (r ^ 2 - z ^ 2) = r ^ 2 by ring,
            Real.sqrt_sq (by linarith [abs_nonneg z])]
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      have hsq_pos : 0 < √(z ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr (hφ_pos ρ hρ)
      dsimp [φ, φ']; rw [abs_of_pos (div_pos hρ hsq_pos)]; field_simp [hsq_pos.ne']
    have hprod_norm : Integrable
        (fun p : ℝ × V2 => |F (√(p.1 ^ 2 + ‖p.2‖ ^ 2)) (p.1 / √(p.1 ^ 2 + ‖p.2‖ ^ 2))|)
        (volume.prod volume) := by
      have h1 := (split32_measurePreserving.symm split32).integrable_comp_of_integrable hF_int.norm
      refine h1.congr (Eventually.of_forall fun p => ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, split32_symm_fst, split32_symm_norm]
    have hae_int_z : ∀ᵐ z : ℝ ∂volume,
        Integrable (fun y : V2 => |F (√(z ^ 2 + ‖y‖ ^ 2)) (z / √(z ^ 2 + ‖y‖ ^ 2))|) volume :=
      hprod_norm.prod_right_ae
    have hint_z : Integrable
        (fun z : ℝ => ∫ y : V2, |F (√(z ^ 2 + ‖y‖ ^ 2)) (z / √(z ^ 2 + ‖y‖ ^ 2))|) volume :=
      hprod_norm.integral_prod_left
    -- Apply `integrable_prod_iff`!
    rw [integrable_prod_iff hmeas_g]
    have hae_r_int : ∀ᵐ z : ℝ ∂volume,
        Integrable (fun r : ℝ => if |z| < r then r * F r (z / r) else 0)
          (volume.restrict (Ioi (0 : ℝ))) := by
      filter_upwards [hae_int_z] with z hz
      have hρ_int : IntegrableOn (fun ρ : ℝ => ρ * |F (√(z ^ 2 + ρ ^ 2)) (z / √(z ^ 2 + ρ ^ 2))|)
          (Ioi 0) volume := by
        have h := (integrable_fun_norm_addHaar (volume : Measure V2)
          (f := fun ρ => |F (√(z ^ 2 + ρ ^ 2)) (z / √(z ^ 2 + ρ ^ 2))|)).mp hz
        simpa [V2, finrank_euclideanSpace_fin, smul_eq_mul] using h
      -- Pull back along `φ⁻¹` to get integrability on `Ioi |z|`
      have hrz_int : IntegrableOn (fun r : ℝ => r * F r (z / r)) (Ioi |z|) volume := by
        -- Use `integrableOn_image_iff_integrableOn_abs_deriv_smul`!
        let φ : ℝ → ℝ := fun ρ => √(z ^ 2 + ρ ^ 2)
        let φ' : ℝ → ℝ := fun ρ => ρ / √(z ^ 2 + ρ ^ 2)
        have hφ_pos : ∀ ρ ∈ Ioi (0 : ℝ), 0 < z ^ 2 + ρ ^ 2 := fun ρ hρ => by
          linarith [sq_nonneg z, sq_pos_of_pos hρ]
        have hderiv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' ρ) (Ioi 0) ρ := fun ρ hρ => by
          have hpos := hφ_pos ρ hρ
          have hsq_pos : 0 < √(z ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr hpos
          have hin : HasDerivAt (fun x : ℝ => z ^ 2 + x ^ 2) (2 * ρ) ρ :=
            (by simpa using hasDerivAt_pow 2 ρ : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ).const_add (z ^ 2)
          have hrp : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ))
              ((1 / 2 : ℝ) * (z ^ 2 + ρ ^ 2) ^ ((1 / 2 : ℝ) - 1)) (z ^ 2 + ρ ^ 2) :=
            Real.hasDerivAt_rpow_const (p := 1 / 2) (Or.inl hpos.ne')
          have hcomp := hrp.comp ρ hin
          have hfun_eq : (fun t : ℝ => t ^ (1 / 2 : ℝ)) ∘ (fun x : ℝ => z ^ 2 + x ^ 2) = φ := by
            ext x; exact (Real.sqrt_eq_rpow _).symm
          rw [hfun_eq] at hcomp
          refine (hcomp.congr_deriv ?_).hasDerivWithinAt
          have hinv : (z ^ 2 + ρ ^ 2) ^ ((1 / 2 : ℝ) - 1) = (√(z ^ 2 + ρ ^ 2))⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]; congr 1; norm_num
          rw [hinv]; dsimp [φ']; field_simp [hsq_pos.ne']
        have hinj : Set.InjOn φ (Ioi 0) := fun ρ₁ h₁ ρ₂ h₂ heq => by
          have hsq : z ^ 2 + ρ₁ ^ 2 = z ^ 2 + ρ₂ ^ 2 := by
            have h1 := Real.sq_sqrt (hφ_pos ρ₁ h₁).le
            have h2 := Real.sq_sqrt (hφ_pos ρ₂ h₂).le
            dsimp [φ] at heq; rw [heq] at h1; linarith
          nlinarith [show 0 < ρ₁ from h₁, show 0 < ρ₂ from h₂]
        have himg : φ '' Ioi 0 = Ioi |z| := by
          ext r; simp only [Set.mem_image, Set.mem_Ioi]; constructor
          · rintro ⟨ρ, hρ, rfl⟩; dsimp [φ]
            calc |z| = √(z ^ 2) := (Real.sqrt_sq_eq_abs z).symm
              _ < √(z ^ 2 + ρ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith [sq_pos_of_pos hρ])
          · intro hr
            have hsq_lt : z ^ 2 < r ^ 2 := by
              have : |z| ^ 2 < r ^ 2 := by nlinarith [abs_nonneg z]
              rwa [sq_abs] at this
            refine ⟨√(r ^ 2 - z ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
            dsimp [φ]
            rw [Real.sq_sqrt (by linarith), show z ^ 2 + (r ^ 2 - z ^ 2) = r ^ 2 by ring,
              Real.sqrt_sq (by linarith [abs_nonneg z])]
        rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
        refine Integrable.mono' hρ_int (by
          have hm : Measurable (fun ρ : ℝ => |φ' ρ| • (φ ρ * F (φ ρ) (z / φ ρ))) := by
            have hφm : Measurable φ := by fun_prop
            have hφ'm : Measurable φ' := by fun_prop
            exact (continuous_abs.measurable.comp hφ'm).smul
              (hφm.mul (hF_meas.comp (hφm.prodMk (measurable_const.div hφm))))
          exact hm.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
        have hsq_pos : 0 < √(z ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr (hφ_pos ρ hρ)
        dsimp [φ, φ']
        rw [abs_of_pos (div_pos hρ hsq_pos)]
        have heq : ρ / √(z ^ 2 + ρ ^ 2) * (√(z ^ 2 + ρ ^ 2) * F (√(z ^ 2 + ρ ^ 2)) (z / √(z ^ 2 + ρ ^ 2))) =
            ρ * F (√(z ^ 2 + ρ ^ 2)) (z / √(z ^ 2 + ρ ^ 2)) := by field_simp [hsq_pos.ne']
        rw [heq, abs_mul, abs_of_pos hρ]
      have hsub : Ioi |z| ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_le_of_lt (abs_nonneg z) hr
      have hind2 : IntegrableOn (Set.indicator (Ioi |z|) (fun r : ℝ => r * F r (z / r))) (Ioi 0) volume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hsub]
        exact hrz_int
      refine hind2.congr (Eventually.of_forall fun r => ?_)
      simp [Set.indicator, Set.mem_Ioi]
    refine ⟨hae_r_int, ?_⟩
    have ha3_pos : 0 < area3 / 2 := by linarith [area_identities.1, Real.pi_pos]
    have hnorm_bound : Integrable (fun z : ℝ => (area3 / 2)⁻¹ *
        ∫ y : V2, |F (√(z ^ 2 + ‖y‖ ^ 2)) (z / √(z ^ 2 + ‖y‖ ^ 2))|) volume :=
      hint_z.const_mul _
    refine hnorm_bound.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hnorm_eq z, inv_mul_cancel_left₀ ha3_pos.ne']
    have hsub : Ioi |z| ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_le_of_lt (abs_nonneg z) hr
    have hind : (fun r : ℝ => ‖if |z| < r then r * F r (z / r) else 0‖) =
        Set.indicator (Ioi |z|) (fun r : ℝ => r * |F r (z / r)|) := by
      ext r; by_cases h : |z| < r
      · simp [h, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt (abs_nonneg z) h)]
      · simp [h]
    rw [hind, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub]
  -- Now finish Step 4 using `integral_integral_swap`
  rw [hstep1]
  simp_rw [hstep2, hstep3]
  rw [integral_const_mul]
  congr 1
  have hrewrite_z : ∀ z : ℝ,
      ∫ r in Ioi |z|, r * F r (z / r) =
        ∫ r in Ioi (0 : ℝ), if |z| < r then r * F r (z / r) else 0 := fun z => by
    have hsub : Ioi |z| ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_le_of_lt (abs_nonneg z) hr
    have hind : (fun r : ℝ => if |z| < r then r * F r (z / r) else 0) =
        Set.indicator (Ioi |z|) (fun r : ℝ => r * F r (z / r)) := by
      ext r; simp [Set.indicator, Set.mem_Ioi]
    rw [hind, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub]
  simp_rw [hrewrite_z]
  rw [integral_integral_swap hprod_F_int]
  refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) fun r hr => ?_
  have hr_pos : 0 < r := hr
  have hioo : ∫ z : ℝ, (if |z| < r then r * F r (z / r) else 0) =
      ∫ z in Ioo (-r) r, r * F r (z / r) := by
    have hset : {z : ℝ | |z| < r} = Ioo (-r) r := by
      ext z; simp [abs_lt]
    have hind : (fun z : ℝ => if |z| < r then r * F r (z / r) else 0) =
        Set.indicator (Ioo (-r) r) (fun z : ℝ => r * F r (z / r)) := by
      ext z; by_cases h : z ∈ Ioo (-r) r
      · have : |z| < r := abs_lt.mpr h; simp [h, this]
      · have : ¬ |z| < r := fun habs => h (abs_lt.mp habs); simp [h, this]
    rw [hind, integral_indicator measurableSet_Ioo]
  rw [hioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  -- Substitute `z = r * c` via `intervalIntegral.integral_comp_mul_left`
  have hsub_c := intervalIntegral.integral_comp_mul_left (f := fun z : ℝ => r * F r (z / r))
    (a := -1) (b := 1) hr_pos.ne'
  have hleft : r * (-1 : ℝ) = -r := by ring
  have hright : r * (1 : ℝ) = r := by ring
  rw [hleft, hright, smul_eq_mul] at hsub_c
  have hinv_eq : ∫ z in (-r)..r, r * F r (z / r) =
      r * ∫ c in (-1 : ℝ)..1, r * F r ((r * c) / r) := by
    have := congrArg (r * ·) hsub_c
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at this
    exact this.symm
  rw [hinv_eq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun c _ => ?_
  rw [mul_div_cancel_left₀ c hr_pos.ne']; ring

/-- General unequal-coefficient relative-cosine measure on `ℝ³ × ℝ³`
(`docs/ym/wightman/detector-coupling.md`, "Candidate to keep for the Wilson trial"):
for any measurable `G : ℝ → ℝ → ℝ → ℝ` whose pullback `(p, k) ↦ G ‖p‖ ‖k‖ (⟪p, k⟫ / (‖p‖ ‖k‖))`
is integrable in `k` for every `p ≠ 0`,
`∫ p : V, ∫ k : V, G ‖p‖ ‖k‖ (⟪p, k⟫ / (‖p‖ ‖k‖)) =
  (area3² / 2) * ∫ r₁ in Ioi 0, ∫ r₂ in Ioi 0, ∫ c in (-1)..1, r₁² r₂² G r₁ r₂ c`. -/
theorem relative_cosine_measure {G : ℝ → ℝ → ℝ → ℝ}
    (hG_meas : ∀ r₁ : ℝ, Measurable (Function.uncurry (G r₁)))
    (hG_int : ∀ r₁ > 0, Integrable (fun k : V => G r₁ ‖k‖ (k 0 / ‖k‖)) volume) :
    ∫ p : V, ∫ k : V, G ‖p‖ ‖k‖ (inner ℝ p k / (‖p‖ * ‖k‖)) =
      (area3 ^ 2 / 2) * ∫ r₁ in Ioi (0 : ℝ), ∫ r₂ in Ioi (0 : ℝ), ∫ c in (-1 : ℝ)..1,
        r₁ ^ 2 * r₂ ^ 2 * G r₁ r₂ c := by
  have hinner : ∀ p : V, p ≠ 0 →
      ∫ k : V, G ‖p‖ ‖k‖ (inner ℝ p k / (‖p‖ * ‖k‖)) =
        (area3 / 2) * ∫ r₂ in Ioi (0 : ℝ), ∫ c in (-1 : ℝ)..1, r₂ ^ 2 * G ‖p‖ r₂ c := by
    intro p hp
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    set u := ‖p‖⁻¹ • p
    have hu : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos),
        inv_mul_cancel₀ hp_pos.ne']
    obtain ⟨U, hUe0⟩ := exists_isometry_e0 hu
    have hmp : MeasurePreserving U volume volume := LinearIsometryEquiv.measurePreserving U
    have hrot : ∫ k : V, G ‖p‖ ‖k‖ (inner ℝ p k / (‖p‖ * ‖k‖)) =
        ∫ k : V, G ‖p‖ ‖k‖ (k 0 / ‖k‖) := by
      rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [U.norm_map k]
      have hp_eq : p = ‖p‖ • U e0 := by
        rw [hUe0]; dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      have hinn : inner ℝ p (U k) = ‖p‖ * k 0 := by
        calc inner ℝ p (U k) = inner ℝ (‖p‖ • U e0) (U k) :=
              congrArg (fun x => inner ℝ x (U k)) hp_eq
          _ = ‖p‖ * k 0 := by rw [inner_smul_left, RCLike.conj_to_real, U.inner_map_map, inner_e0]
      rw [hinn]
      by_cases hk : ‖k‖ = 0
      · simp [hk]
      · rw [mul_div_mul_left (k 0) ‖k‖ hp_pos.ne']
    rw [hrot, single_momentum_spherical_cosine (hG_meas ‖p‖) (hG_int ‖p‖ hp_pos)]
  have hae_ne : ∀ᵐ p : V ∂volume, p ≠ 0 := by
    rw [ae_iff]
    have hset : {p : V | ¬ p ≠ 0} = ({0} : Set V) := by ext p; simp
    rw [hset]
    exact measure_singleton 0
  have houter : ∫ p : V, ∫ k : V, G ‖p‖ ‖k‖ (inner ℝ p k / (‖p‖ * ‖k‖)) =
      ∫ p : V, (area3 / 2) * ∫ r₂ in Ioi (0 : ℝ), ∫ c in (-1 : ℝ)..1, r₂ ^ 2 * G ‖p‖ r₂ c := by
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with p hp
    exact hinner p hp
  rw [houter, integral_const_mul, integral_fun_norm_addHaar (volume : Measure V)
    (fun r₁ => ∫ r₂ in Ioi (0 : ℝ), ∫ c in (-1 : ℝ)..1, r₂ ^ 2 * G r₁ r₂ c)]
  simp only [V, area3, finrank_euclideanSpace_fin, Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul, smul_eq_mul]
  rw [show (3 * volume.real (ball (0 : V) 1) / 2) * (3 * (volume.real (ball (0 : V) 1) *
      ∫ y in Ioi (0 : ℝ), y ^ 2 * ∫ r₂ in Ioi (0 : ℝ), ∫ c in (-1 : ℝ)..1, r₂ ^ 2 * G y r₂ c)) =
      ((3 * volume.real (ball (0 : V) 1)) ^ 2 / 2) *
      ∫ y in Ioi (0 : ℝ), y ^ 2 * ∫ r₂ in Ioi (0 : ℝ), ∫ c in (-1 : ℝ)..1, r₂ ^ 2 * G y r₂ c by ring]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) fun r₁ _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) fun r₂ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun c _ => by ring

/-- Algebraic identity for unequal-coefficient detector trial
`v(p, k) = exp(-s (a ‖p + k‖² + b ‖p - k‖²))` in radial-cosine variables `(r₁, r₂, c)`:
`‖p + k‖² = r₁² + r₂² + 2 r₁ r₂ c` and
`a ‖p + k‖² + b ‖p - k‖² = (a + b) (r₁² + r₂²) + 2 (a - b) r₁ r₂ c`. -/
theorem unequal_coeff_trial_identity (p k : V) (a b : ℝ) (hp : p ≠ 0) (hk : k ≠ 0) :
    let r₁ := ‖p‖
    let r₂ := ‖k‖
    let c := inner ℝ p k / (r₁ * r₂)
    ‖p + k‖ ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * c ∧
    a * ‖p + k‖ ^ 2 + b * ‖p - k‖ ^ 2 =
      (a + b) * (r₁ ^ 2 + r₂ ^ 2) + 2 * (a - b) * r₁ * r₂ * c := by
  intro r₁ r₂ c
  have hr1 : 0 < r₁ := norm_pos_iff.mpr hp
  have hr2 : 0 < r₂ := norm_pos_iff.mpr hk
  have hinn : r₁ * r₂ * c = inner ℝ p k := by
    dsimp [c]; field_simp [hr1.ne', hr2.ne']
  have hadd : ‖p + k‖ ^ 2 = r₁ ^ 2 + 2 * inner ℝ p k + r₂ ^ 2 := norm_add_sq_real p k
  have hsub : ‖p - k‖ ^ 2 = r₁ ^ 2 - 2 * inner ℝ p k + r₂ ^ 2 := norm_sub_sq_real p k
  refine ⟨by rw [hadd, ← hinn]; ring, by rw [hadd, hsub, ← hinn]; ring⟩

/-! ## §2. Gaussian cutoff tail certification -/

/-- Elementary Gaussian radial tail bound on `[R, ∞)` (`R ≥ 1`):
1. `∫_{r > R} r e^{-r²} dr = (1/2) e^{-R²}`;
2. `∫_{r > R} r³ e^{-r²} dr = (1/2) (R² + 1) e^{-R²}`;
3. `∫_{r > R} r⁵ e^{-r²} dr = (1/2) (R⁴ + 2 R² + 2) e^{-R²}`;
4. For `R = 10`, `∫_{r > 10} (r² + r⁴) e^{-r²} dr ≤ 52 * exp (-100)`. -/
theorem gaussian_cutoff_tail_bound {R : ℝ} (hR : 1 ≤ R) :
    (∫ r in Ioi R, r * exp (-r ^ 2) = (1 / 2 : ℝ) * exp (-R ^ 2)) ∧
    (∫ r in Ioi R, r ^ 3 * exp (-r ^ 2) = (1 / 2 : ℝ) * (R ^ 2 + 1) * exp (-R ^ 2)) ∧
    (∫ r in Ioi R, r ^ 5 * exp (-r ^ 2) = (1 / 2 : ℝ) * (R ^ 4 + 2 * R ^ 2 + 2) * exp (-R ^ 2)) ∧
    ∫ r in Ioi R, (r ^ 2 + r ^ 4) * exp (-r ^ 2) ≤ (R ^ 4 / 2 + 3 * R ^ 2 / 2 + 3 / 2) * exp (-R ^ 2) := by
  have hint_gauss : ∀ n : ℕ, IntegrableOn (fun r : ℝ => r ^ n * exp (-r ^ 2)) (Ioi R) volume := by
    intro n
    have hbase : IntegrableOn (fun r : ℝ => exp (-r)) (Ioi R) volume :=
      integrableOn_exp_neg_Ioi R
    have hdom : IntegrableOn (fun r : ℝ => (exp 1 * (n.factorial : ℝ) * 2 ^ n) * exp (-(1 / 2 : ℝ) * r))
        (Ioi R) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) R).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := by linarith [Set.mem_Ioi.mp hr]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 n) (exp_pos _).le)]
    have h1 : exp (-r ^ 2) ≤ exp 1 * exp (-r) := by
      rw [← Real.exp_add]; exact exp_le_exp.mpr (by nlinarith [sq_nonneg (r - 1)])
    have hpow := Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * r) (by positivity) n
    have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h2 : r ^ n ≤ ((n.factorial : ℝ) * 2 ^ n) * exp ((1 / 2 : ℝ) * r) := by
      rw [mul_pow, div_le_iff₀ hfac_pos] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
      have hcan : (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * r ^ n) = r ^ n := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      linarith [show (2 : ℝ) ^ n * (exp ((1 / 2 : ℝ) * r) * (n.factorial : ℝ)) =
        (n.factorial : ℝ) * 2 ^ n * exp ((1 / 2 : ℝ) * r) by ring]
    calc r ^ n * exp (-r ^ 2)
        ≤ ((n.factorial : ℝ) * 2 ^ n * exp ((1 / 2 : ℝ) * r)) * (exp 1 * exp (-r)) :=
          mul_le_mul h2 h1 (exp_pos _).le (by positivity)
      _ = (exp 1 * (n.factorial : ℝ) * 2 ^ n) * exp (-(1 / 2 : ℝ) * r) := by
          rw [show (n.factorial : ℝ) * 2 ^ n * exp ((1 / 2 : ℝ) * r) * (exp 1 * exp (-r)) =
            (exp 1 * (n.factorial : ℝ) * 2 ^ n) * (exp ((1 / 2 : ℝ) * r) * exp (-r)) by ring,
            ← Real.exp_add]; congr 2; ring
  have hlim_pow : ∀ n : ℕ, Tendsto (fun x : ℝ => x ^ n * exp (-x ^ 2)) atTop (𝓝 0) := fun n => by
    have hdom : Tendsto (fun x : ℝ => exp 1 * (x ^ n * exp (-x))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (exp 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (pow_nonneg hx n) (exp_pos _).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have h1 : exp (-x ^ 2) ≤ exp 1 * exp (-x) := by
        rw [← Real.exp_add]; exact exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 1)])
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hx n)
      linarith [show x ^ n * (exp 1 * exp (-x)) = exp 1 * (x ^ n * exp (-x)) by ring]
  have hd_exp : ∀ r : ℝ, HasDerivAt (fun x : ℝ => exp (-x ^ 2)) (-2 * r * exp (-r ^ 2)) r := fun r => by
    have hsq : HasDerivAt (fun x : ℝ => -x ^ 2) (-2 * r) r := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      exact hp.neg.congr_deriv (by ring)
    exact hsq.exp.congr_deriv (by ring)
  have hI1 : ∫ r in Ioi R, r * exp (-r ^ 2) = (1 / 2 : ℝ) * exp (-R ^ 2) := by
    have hd : ∀ r ∈ Ici R, HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * exp (-x ^ 2))
        (r * exp (-r ^ 2)) r := fun r _ =>
      ((hd_exp r).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    have htop : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * exp (-x ^ 2)) atTop (𝓝 0) := by
      simpa using (hlim_pow 0).const_mul (-(1 / 2 : ℝ))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (by simpa using hint_gauss 1) htop
    linarith
  have hI3 : ∫ r in Ioi R, r ^ 3 * exp (-r ^ 2) = (1 / 2 : ℝ) * (R ^ 2 + 1) * exp (-R ^ 2) := by
    have hd : ∀ r ∈ Ici R,
        HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 2 + 1) * exp (-x ^ 2))
          (r ^ 3 * exp (-r ^ 2)) r := fun r _ => by
      have hp : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 2 + 1)) (-r) r := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r).add_const 1
        exact (h2.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
      exact (hp.mul (hd_exp r)).congr_deriv (by ring)
    have htop : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 2 + 1) * exp (-x ^ 2)) atTop (𝓝 0) := by
      have hrew : (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 2 + 1) * exp (-x ^ 2)) =
          fun x => -(1 / 2 : ℝ) * (x ^ 2 * exp (-x ^ 2)) + -(1 / 2 : ℝ) * (x ^ 0 * exp (-x ^ 2)) := by
        ext x; simp; ring
      rw [hrew]
      simpa using ((hlim_pow 2).const_mul (-(1 / 2 : ℝ))).add ((hlim_pow 0).const_mul (-(1 / 2 : ℝ)))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hint_gauss 3) htop
    linarith
  have hI5 : ∫ r in Ioi R, r ^ 5 * exp (-r ^ 2) =
      (1 / 2 : ℝ) * (R ^ 4 + 2 * R ^ 2 + 2) * exp (-R ^ 2) := by
    have hd : ∀ r ∈ Ici R,
        HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 4 + 2 * x ^ 2 + 2) * exp (-x ^ 2))
          (r ^ 5 * exp (-r ^ 2)) r := fun r _ => by
      have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * r ^ 3) r := by
        simpa using hasDerivAt_pow 4 r
      have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * r) r := by
        exact ((by simpa using hasDerivAt_pow 2 r : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r).const_mul 2).congr_deriv (by ring)
      have hp : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 4 + 2 * x ^ 2 + 2))
          (-2 * r ^ 3 - 2 * r) r :=
        (((h4.add h2).add_const 2).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
      exact (hp.mul (hd_exp r)).congr_deriv (by ring)
    have htop : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 4 + 2 * x ^ 2 + 2) * exp (-x ^ 2))
        atTop (𝓝 0) := by
      have hrew : (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 4 + 2 * x ^ 2 + 2) * exp (-x ^ 2)) =
          fun x => (-(1 / 2 : ℝ) * (x ^ 4 * exp (-x ^ 2)) + -(1 : ℝ) * (x ^ 2 * exp (-x ^ 2))) +
            -(1 : ℝ) * (x ^ 0 * exp (-x ^ 2)) := by ext x; simp; ring
      rw [hrew]
      simpa using (((hlim_pow 4).const_mul (-(1 / 2 : ℝ))).add ((hlim_pow 2).const_mul (-(1 : ℝ)))).add
        ((hlim_pow 0).const_mul (-(1 : ℝ)))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hint_gauss 5) htop
    linarith
  refine ⟨hI1, hI3, hI5, ?_⟩
  have hle : ∫ r in Ioi R, (r ^ 2 + r ^ 4) * exp (-r ^ 2) ≤
      ∫ r in Ioi R, (r ^ 3 * exp (-r ^ 2) + r ^ 5 * exp (-r ^ 2)) := by
    have h1 : IntegrableOn (fun r : ℝ => (r ^ 2 + r ^ 4) * exp (-r ^ 2)) (Ioi R) volume := by
      have hrew : (fun r : ℝ => (r ^ 2 + r ^ 4) * exp (-r ^ 2)) =
          fun r => r ^ 2 * exp (-r ^ 2) + r ^ 4 * exp (-r ^ 2) := by ext r; ring
      rw [hrew]; exact (hint_gauss 2).add (hint_gauss 4)
    refine setIntegral_mono_on h1 ((hint_gauss 3).add (hint_gauss 5)) measurableSet_Ioi fun r hr => ?_
    have hr1 : 1 ≤ r := le_trans hR hr.le
    have hpoly : r ^ 2 + r ^ 4 ≤ r ^ 3 + r ^ 5 := by
      nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    have hmul := mul_le_mul_of_nonneg_right hpoly (exp_pos (-r ^ 2)).le
    linarith
  rw [integral_add (hint_gauss 3) (hint_gauss 5), hI3, hI5] at hle
  linarith

/-! ## §3. Crude Wilson reset bound & tetrahedral screen spectral bounds -/

/-- Crude `h`-step Wilson reset fraction bound (`docs/ym/wightman/detector-coupling.md` §"Ten tests"):
across a time cut of `3 L³` spatial links with temporal plaquette action in `[0, 2 β]`,
the total cut weight `w(x, y)` lies in `[e^{-6 β L³}, 1]`, so the normalized transition kernel
has common reset component at most `e^{-6 β L³}` per step and `h e^{-6 β L³}` over `h` steps. -/
theorem crude_reset_wilson_bound {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → ι → ℝ} {β : ℝ} {L h : ℕ}
    (hβ : 0 ≤ β)
    (hw_lo : ∀ x y, exp (-6 * β * (L : ℝ) ^ 3) ≤ w x y)
    (hw_hi : ∀ x y, w x y ≤ 1)
    {p : ι → ι → ℝ}
    (hp : ∀ x y, p x y = w x y / ∑ z, w x z) :
    (∀ x y, exp (-6 * β * (L : ℝ) ^ 3) / (Fintype.card ι : ℝ) ≤ p x y) ∧
    (∀ y : ι, ∑ x : ι, (if x = y then exp (-6 * β * (L : ℝ) ^ 3) else 0) ≤ exp (-6 * β * (L : ℝ) ^ 3)) ∧
    (1 - (1 - exp (-6 * β * (L : ℝ) ^ 3)) ^ h ≤ (h : ℝ) * exp (-6 * β * (L : ℝ) ^ 3)) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_pos : 0 < exp (-6 * β * (L : ℝ) ^ 3) := exp_pos _
  have hexp_le1 : exp (-6 * β * (L : ℝ) ^ 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 3])
  refine ⟨fun x y => ?_, fun y => ?_, ?_⟩
  · rw [hp]
    have hsum_pos : 0 < ∑ z : ι, w x z :=
      Finset.sum_pos (fun z _ => lt_of_lt_of_le hexp_pos (hw_lo x z)) Finset.univ_nonempty
    have hsum_le : ∑ z : ι, w x z ≤ (Fintype.card ι : ℝ) := by
      calc ∑ z : ι, w x z ≤ ∑ _z : ι, (1 : ℝ) := Finset.sum_le_sum fun z _ => hw_hi x z
        _ = (Fintype.card ι : ℝ) := by simp
    exact div_le_div₀ (hexp_pos.le.trans (hw_lo x y)) (hw_lo x y) hsum_pos hsum_le
  · simp
  · -- Bernoulli inequality: `1 - (1 - c)^h ≤ h * c` for `0 ≤ c ≤ 1`
    set c := exp (-6 * β * (L : ℝ) ^ 3)
    have hbern : ∀ m : ℕ, 1 - (m : ℝ) * c ≤ (1 - c) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have h1c : 0 ≤ 1 - c := by linarith
        have hmul := mul_le_mul_of_nonneg_right ih h1c
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg c)]
    linarith [hbern h]

/-- Test 3 (Fold the odd transfer) Schur spectral bound (`docs/ym/wightman/detector-coupling.md`):
on a finite reversible Markov chain `(π, H)` with involution `R` (`R (R x) = x`, `π (R x) = π x`,
`H (R x) (R y) = H x y`), if `f` is `R`-odd (`f (R x) = -f x`) and `S` is a transversal
selecting one element per `{x, R x}` orbit, then
`∑_x π x * (∑_y H x y f y)² ≤ M_row * M_col * ∑_x π x * (f x)²`,
where `M_row` and `M_col` bound the row/column sums of the folded absolute kernel
`K_abs(x, y) = |H x y - H x (R y)|` on `S × S`. -/
theorem folded_odd_transfer_bound {α : Type*} [Fintype α] [DecidableEq α]
    (mu : α → ℝ) (H : α → α → ℝ) (R : α → α) (f : α → ℝ) (S : Finset α)
    (hmu : ∀ x, 0 ≤ mu x)
    (hmuR : ∀ x, mu (R x) = mu x)
    (hRR : ∀ x, R (R x) = x)
    (hHR : ∀ x y, H (R x) (R y) = H x y)
    (hf_odd : ∀ x, f (R x) = -f x)
    (hS_part : ∀ g : α → ℝ, ∑ x : α, g x = ∑ x ∈ S, (g x + g (R x)))
    {M_row M_col : ℝ} (hM_row : 0 ≤ M_row) (_hM_col : 0 ≤ M_col)
    (hrow : ∀ x ∈ S, ∑ y ∈ S, |H x y - H x (R y)| ≤ M_row)
    (hcol : ∀ y ∈ S, ∑ x ∈ S, mu x * |H x y - H x (R y)| ≤ M_col * mu y) :
    ∑ x : α, mu x * (∑ y : α, H x y * f y) ^ 2 ≤ M_row * M_col * ∑ x : α, mu x * (f x) ^ 2 := by
  have hfold_apply : ∀ x : α, ∑ y : α, H x y * f y = ∑ y ∈ S, (H x y - H x (R y)) * f y := by
    intro x
    rw [hS_part (fun y => H x y * f y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hf_odd y]; ring
  have hodd_H : ∀ x : α, ∑ y : α, H (R x) y * f y = -(∑ y : α, H x y * f y) := fun x => by
    rw [hfold_apply (R x), hfold_apply x, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : H (R x) (R y) = H x y := hHR x y
    have h3 : H (R x) y = H x (R y) := by
      have := hHR x (R y); rwa [hRR y] at this
    rw [h2, h3]; ring
  have hlhs_S : ∑ x : α, mu x * (∑ y : α, H x y * f y) ^ 2 =
      2 * ∑ x ∈ S, mu x * (∑ y ∈ S, (H x y - H x (R y)) * f y) ^ 2 := by
    rw [hS_part (fun x => mu x * (∑ y : α, H x y * f y) ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hmuR x, hodd_H x, neg_sq, hfold_apply x]; ring
  have hrhs_S : ∑ x : α, mu x * (f x) ^ 2 = 2 * ∑ x ∈ S, mu x * (f x) ^ 2 := by
    rw [hS_part (fun x => mu x * (f x) ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hmuR x, hf_odd x, neg_sq]; ring
  rw [hlhs_S, hrhs_S]
  -- Schur test on `S × S`
  have hschur : ∑ x ∈ S, mu x * (∑ y ∈ S, (H x y - H x (R y)) * f y) ^ 2 ≤
      M_row * M_col * ∑ y ∈ S, mu y * (f y) ^ 2 := by
    have hcs_x : ∀ x ∈ S,
        (∑ y ∈ S, (H x y - H x (R y)) * f y) ^ 2 ≤
          M_row * ∑ y ∈ S, |H x y - H x (R y)| * (f y) ^ 2 := fun x hx => by
      have habs : (∑ y ∈ S, (H x y - H x (R y)) * f y) ^ 2 ≤
          (∑ y ∈ S, |H x y - H x (R y)| * |f y|) ^ 2 := by
        have h1 : |∑ y ∈ S, (H x y - H x (R y)) * f y| ≤
            ∑ y ∈ S, |H x y - H x (R y)| * |f y| := by
          calc |∑ y ∈ S, (H x y - H x (R y)) * f y|
              ≤ ∑ y ∈ S, |(H x y - H x (R y)) * f y| := Finset.abs_sum_le_sum_abs ..
            _ = ∑ y ∈ S, |H x y - H x (R y)| * |f y| :=
                Finset.sum_congr rfl fun y _ => abs_mul ..
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at hsq
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun y => √|H x y - H x (R y)|) (fun y => √|H x y - H x (R y)| * |f y|)
      have hl : ∑ y ∈ S, √|H x y - H x (R y)| * (√|H x y - H x (R y)| * |f y|) =
          ∑ y ∈ S, |H x y - H x (R y)| * |f y| :=
        Finset.sum_congr rfl fun y _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hr1 : ∑ y ∈ S, (√|H x y - H x (R y)|) ^ 2 = ∑ y ∈ S, |H x y - H x (R y)| :=
        Finset.sum_congr rfl fun y _ => Real.sq_sqrt (abs_nonneg _)
      have hr2 : ∑ y ∈ S, (√|H x y - H x (R y)| * |f y|) ^ 2 =
          ∑ y ∈ S, |H x y - H x (R y)| * (f y) ^ 2 :=
        Finset.sum_congr rfl fun y _ => by
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rw [hl, hr1, hr2] at hcs
      have hnn : 0 ≤ ∑ y ∈ S, |H x y - H x (R y)| * (f y) ^ 2 :=
        Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      exact habs.trans (hcs.trans (mul_le_mul_of_nonneg_right (hrow x hx) hnn))
    calc ∑ x ∈ S, mu x * (∑ y ∈ S, (H x y - H x (R y)) * f y) ^ 2
        ≤ ∑ x ∈ S, mu x * (M_row * ∑ y ∈ S, |H x y - H x (R y)| * (f y) ^ 2) :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hcs_x x hx) (hmu x)
      _ = M_row * ∑ x ∈ S, ∑ y ∈ S, (mu x * |H x y - H x (R y)|) * (f y) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ = M_row * ∑ y ∈ S, (∑ x ∈ S, mu x * |H x y - H x (R y)|) * (f y) ^ 2 := by
          rw [Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
      _ ≤ M_row * ∑ y ∈ S, (M_col * mu y) * (f y) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_right (hcol y hy) (sq_nonneg _)) hM_row
      _ = M_row * M_col * ∑ y ∈ S, mu y * (f y) ^ 2 := by
          rw [Finset.mul_sum, mul_assoc, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
  linarith

/-- Test 4 (Free transfer comparison, `docs/ym/wightman/detector-coupling.md`):
for a symmetric kernel `K(x, y) = w(x) K₀(x, y) w(y)` with `0 ≤ w(x) ≤ 1` and Perron root
`λ_P > 0`, if `‖K₀ g‖ ≤ M₀ ‖g‖` on the odd subspace and `w` is `R`-even (`w (R x) = w x`),
then for every `R`-odd vector `f`, `‖K f‖ / λ_P ≤ (M₀ / λ_P) ‖f‖`. -/
theorem free_transfer_comparison {α : Type*} [Fintype α]
    (K₀ : α → α → ℝ) (w f : α → ℝ) {M₀ lamP : ℝ}
    (_hM₀ : 0 ≤ M₀) (_hlamP : 0 < lamP)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hK₀_bd : ∑ x : α, (∑ y : α, K₀ x y * (w y * f y)) ^ 2 ≤ M₀ ^ 2 * ∑ y : α, (w y * f y) ^ 2) :
    (∑ x : α, (∑ y : α, (w x * K₀ x y * w y) * f y) ^ 2) / lamP ^ 2 ≤
      (M₀ / lamP) ^ 2 * ∑ y : α, (f y) ^ 2 := by
  have h1 : ∑ x : α, (∑ y : α, (w x * K₀ x y * w y) * f y) ^ 2 ≤
      ∑ x : α, (∑ y : α, K₀ x y * (w y * f y)) ^ 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hfac : ∑ y : α, (w x * K₀ x y * w y) * f y = w x * ∑ y : α, K₀ x y * (w y * f y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [hfac, mul_pow]
    have hw2 : (w x) ^ 2 ≤ 1 := by nlinarith [hw0 x, hw1 x]
    nlinarith [sq_nonneg (∑ y : α, K₀ x y * (w y * f y))]
  have h2 : ∑ y : α, (w y * f y) ^ 2 ≤ ∑ y : α, (f y) ^ 2 := by
    refine Finset.sum_le_sum fun y _ => ?_
    rw [mul_pow]
    have hw2 : (w y) ^ 2 ≤ 1 := by nlinarith [hw0 y, hw1 y]
    nlinarith [sq_nonneg (f y)]
  have hnum : ∑ x : α, (∑ y : α, (w x * K₀ x y * w y) * f y) ^ 2 ≤ M₀ ^ 2 * ∑ y : α, (f y) ^ 2 :=
    h1.trans (hK₀_bd.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg M₀)))
  rw [div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum (sq_nonneg lamP)

/-- Test 10 (Odd trace spectral bound, `docs/ym/wightman/detector-coupling.md`):
for any finite list of real eigenvalues `lam : Fin n → ℝ` and coefficients `c : Fin n → ℝ`,
for every `m ≥ 1` (in particular `m = 8`, the odd 16th trace),
`(∑_i lam_i² c_i²) ≤ (∑_i lam_i^{2m})^{1/m} * (∑_i c_i²)`. -/
theorem odd_trace_spectral_bound {n m : ℕ} (hm : 1 ≤ m) (lam c : Fin n → ℝ) :
    ∑ i : Fin n, (lam i) ^ 2 * (c i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ (2 * m)) ^ ((m : ℝ)⁻¹) * ∑ i : Fin n, (c i) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set T := ∑ i : Fin n, (lam i) ^ (2 * m)
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ => by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have hpt : ∀ i : Fin n, (lam i) ^ 2 ≤ T ^ ((m : ℝ)⁻¹) := fun i => by
    have hterm : ((lam i) ^ 2) ^ m ≤ T := by
      have h1 : ((lam i) ^ 2) ^ m = (lam i) ^ (2 * m) := (pow_mul (lam i) 2 m).symm
      rw [h1]
      exact Finset.single_le_sum (f := fun j : Fin n => (lam j) ^ (2 * m))
        (fun j _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m) (Finset.mem_univ i)
    have hrp := Real.rpow_le_rpow (pow_nonneg (sq_nonneg (lam i)) m) hterm (inv_nonneg.mpr hm_pos.le)
    rw [← Real.rpow_natCast ((lam i) ^ 2) m, ← Real.rpow_mul (sq_nonneg (lam i)),
      mul_inv_cancel₀ hm_pos.ne', Real.rpow_one] at hrp
    exact hrp
  calc ∑ i : Fin n, (lam i) ^ 2 * (c i) ^ 2
      ≤ ∑ i : Fin n, T ^ ((m : ℝ)⁻¹) * (c i) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hpt i) (sq_nonneg _)
    _ = T ^ ((m : ℝ)⁻¹) * ∑ i : Fin n, (c i) ^ 2 := (Finset.mul_sum ..).symm

end YMMassGap.DetectorCouplingAnalytic
