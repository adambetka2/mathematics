module
public import free_surfaces.diffeo
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module Real
local notation "I" => 𝓘(ℝ, Plane)

/-! ### 1. Dimensionless neck radial profile `rho0` and annulus involution `gluePlane` -/

/-- Smooth strictly increasing positive radial profile on `ℝ`, equal to `(1/4) exp(u - 3/4)` for
`u ≤ 1/2` and equal to `2 u` for `u ≥ 3/4`. -/
def rho0 (u : ℝ) : ℝ :=
  (1 / 4) * Real.exp (u - 3 / 4) * (1 - Real.smoothTransition (4 * (u - 1 / 2))) +
    2 * u * Real.smoothTransition (4 * (u - 1 / 2))

lemma rho0_contDiff : ContDiff ℝ ∞ rho0 := by
  unfold rho0
  have ht : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (4 * (u - 1 / 2))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have he : ContDiff ℝ ∞ (fun u : ℝ => (1 / 4 : ℝ) * Real.exp (u - 3 / 4)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const))
  exact (he.mul (contDiff_const.sub ht)).add ((contDiff_const.mul contDiff_id).mul ht)

lemma rho0_le_half {u : ℝ} (hu : u ≤ 1 / 2) : rho0 u = (1 / 4) * Real.exp (u - 3 / 4) := by
  unfold rho0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma rho0_ge_three_quarters {u : ℝ} (hu : 3 / 4 ≤ u) : rho0 u = 2 * u := by
  unfold rho0
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma rho0_pos (u : ℝ) : 0 < rho0 u := by
  by_cases hu : u ≤ 1 / 2
  · rw [rho0_le_half hu]; positivity
  · push Not at hu
    unfold rho0
    set φ := Real.smoothTransition (4 * (u - 1 / 2))
    have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
    have hφ1 : φ ≤ 1 := Real.smoothTransition.le_one _
    have hexp : 0 < (1 / 4 : ℝ) * Real.exp (u - 3 / 4) := by positivity
    by_cases h0 : φ = 0
    · rw [h0]; linarith
    · have hφpos : 0 < φ := lt_of_le_of_ne hφ0 (Ne.symm h0)
      have h1 : 0 ≤ (1 / 4 : ℝ) * Real.exp (u - 3 / 4) * (1 - φ) :=
        mul_nonneg hexp.le (sub_nonneg.mpr hφ1)
      have h2 : 0 < 2 * u * φ := mul_pos (by linarith) hφpos
      linarith

lemma rho0_deriv_pos (u : ℝ) : 0 < deriv rho0 u := by
  by_cases hu1 : u < 1 / 2
  · have hev : rho0 =ᶠ[𝓝 u] fun t => (1 / 4) * Real.exp (t - 3 / 4) := by
      filter_upwards [isOpen_Iio.mem_nhds hu1] with t ht
      exact rho0_le_half (le_of_lt ht)
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * Real.exp (t - 3 / 4))
        ((1 / 4) * Real.exp (u - 3 / 4)) u := by
      have h1 := (Real.hasDerivAt_exp (u - 3 / 4)).comp u ((hasDerivAt_id u).sub_const (3 / 4))
      simpa using h1.const_mul (1 / 4 : ℝ)
    rw [hd.deriv]; positivity
  · by_cases hu2 : 3 / 4 < u
    · have hev : rho0 =ᶠ[𝓝 u] fun t => 2 * t := by
        filter_upwards [isOpen_Ioi.mem_nhds hu2] with t ht
        exact rho0_ge_three_quarters (le_of_lt ht)
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      rw [hd.deriv]; norm_num
    · push Not at hu1 hu2
      let ψ : ℝ → ℝ := fun t => Real.smoothTransition (4 * (t - 1 / 2))
      have hψ_cd : ContDiff ℝ ∞ ψ :=
        Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
      have hψ_mono : Monotone ψ := fun a b hab =>
        Real.smoothTransition.monotone (by linarith)
      have hψ_d : HasDerivAt ψ (deriv ψ u) u := (hψ_cd.differentiable (by simp) u).hasDerivAt
      have he_d : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * Real.exp (t - 3 / 4))
          ((1 / 4) * Real.exp (u - 3 / 4)) u := by
        have h1 := (Real.hasDerivAt_exp (u - 3 / 4)).comp u ((hasDerivAt_id u).sub_const (3 / 4))
        simpa using h1.const_mul (1 / 4 : ℝ)
      have h1_d : HasDerivAt (fun t : ℝ => 1 - ψ t) (-deriv ψ u) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub hψ_d using 1
        ring
      have h2_d : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have htot : HasDerivAt rho0
          ((1 / 4) * Real.exp (u - 3 / 4) * (1 - ψ u) + 2 * ψ u +
            (2 * u - (1 / 4) * Real.exp (u - 3 / 4)) * deriv ψ u) u := by
        have hm := (he_d.mul h1_d).add (h2_d.mul hψ_d)
        convert hm using 1
        · funext t; rfl
        · ring
      rw [htot.deriv]
      have hψ0 : 0 ≤ ψ u := Real.smoothTransition.nonneg _
      have hψ1 : ψ u ≤ 1 := Real.smoothTransition.le_one _
      have hψ' : 0 ≤ deriv ψ u := deriv_nonneg_of_monotone hψ_mono u
      have hexp_le : Real.exp (u - 3 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hdiff_pos : 0 < 2 * u - (1 / 4) * Real.exp (u - 3 / 4) := by linarith
      have hterm3 : 0 ≤ (2 * u - (1 / 4) * Real.exp (u - 3 / 4)) * deriv ψ u :=
        mul_nonneg hdiff_pos.le hψ'
      have hexp_pos : 0 < (1 / 4 : ℝ) * Real.exp (u - 3 / 4) := by positivity
      have hterm12 : 0 < (1 / 4) * Real.exp (u - 3 / 4) * (1 - ψ u) + 2 * ψ u := by
        by_cases h0 : ψ u = 0
        · rw [h0]; linarith
        · have hpos : 0 < ψ u := lt_of_le_of_ne hψ0 (Ne.symm h0)
          have h1 : 0 ≤ (1 / 4 : ℝ) * Real.exp (u - 3 / 4) * (1 - ψ u) :=
            mul_nonneg hexp_pos.le (sub_nonneg.mpr hψ1)
          linarith
      linarith

lemma rho0_strictMono : StrictMono rho0 :=
  strictMono_of_deriv_pos rho0_deriv_pos

lemma rho0_surj_pos {t : ℝ} (ht : 0 < t) : ∃ u : ℝ, rho0 u = t := by
  let a : ℝ := min (1 / 2) (Real.log (4 * t) + 3 / 4)
  have ha : rho0 a ≤ t := by
    rw [rho0_le_half (min_le_left _ _)]
    have hle : a - 3 / 4 ≤ Real.log (4 * t) := by
      linarith [min_le_right (1 / 2 : ℝ) (Real.log (4 * t) + 3 / 4)]
    have hexp : Real.exp (a - 3 / 4) ≤ 4 * t := by
      calc Real.exp (a - 3 / 4) ≤ Real.exp (Real.log (4 * t)) := Real.exp_le_exp.mpr hle
        _ = 4 * t := Real.exp_log (by positivity)
    linarith
  let b : ℝ := max (3 / 4) (t / 2)
  have hb : t ≤ rho0 b := by
    rw [rho0_ge_three_quarters (le_max_left _ _)]
    linarith [le_max_right (3 / 4 : ℝ) (t / 2)]
  exact intermediate_value_univ a b rho0_contDiff.continuous ⟨ha, hb⟩

/-- Smooth inverse of `rho0` on `(0, ∞)`. -/
def rho0Inv (t : ℝ) : ℝ :=
  if ht : 0 < t then Classical.choose (rho0_surj_pos ht) else 0

lemma rho0_rho0Inv {t : ℝ} (ht : 0 < t) : rho0 (rho0Inv t) = t := by
  simp only [rho0Inv, ht, ↓reduceDIte]
  exact Classical.choose_spec (rho0_surj_pos ht)

lemma rho0Inv_rho0 (u : ℝ) : rho0Inv (rho0 u) = u :=
  rho0_strictMono.injective (rho0_rho0Inv (rho0_pos u))

lemma rho0Inv_contDiffOn : ContDiffOn ℝ ∞ rho0Inv (Ioi (0 : ℝ)) := by
  intro t ht
  change 0 < t at ht
  set u := rho0Inv t
  have hu : rho0 u = t := rho0_rho0Inv ht
  have hdne : deriv rho0 u ≠ 0 := (rho0_deriv_pos u).ne'
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofContinuousLinearMap
    (deriv rho0 u • ContinuousLinearMap.id ℝ ℝ)
    ((deriv rho0 u)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (by ext; simp [hdne])
    (by ext; simp [hdne])
  have hfd : HasFDerivAt rho0 (L : ℝ →L[ℝ] ℝ) u := by
    have h1 := (rho0_contDiff.differentiable (by simp) u).hasDerivAt.hasFDerivAt
    convert h1 using 1
    apply ContinuousLinearMap.ext; intro x
    simp [L, mul_comm]
  let loc := (rho0_contDiff.contDiffAt (x := u)).toOpenPartialHomeomorph rho0 hfd (by simp)
  have ht_tgt : t ∈ loc.target := by
    rw [← hu]
    exact (rho0_contDiff.contDiffAt (x := u)).image_mem_toOpenPartialHomeomorph_target hfd (by simp)
  have hloc : ContDiffAt ℝ ∞ loc.symm t := by
    rw [← hu]
    exact (rho0_contDiff.contDiffAt (x := u)).to_localInverse hfd (by simp)
  refine (hloc.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [loc.open_target.mem_nhds ht_tgt, isOpen_Ioi.mem_nhds ht] with y hy hypos
  have h1 : rho0 (loc.symm y) = y := loc.right_inv hy
  calc rho0Inv y = rho0Inv (rho0 (loc.symm y)) := by rw [h1]
    _ = loc.symm y := rho0Inv_rho0 _

/-- Dimensionless radial involution `r ↦ rho0 (-rho0Inv r)` on `(0, ∞)`. -/
def invRad0 (r : ℝ) : ℝ := rho0 (-rho0Inv r)

lemma invRad0_pos (r : ℝ) : 0 < invRad0 r := rho0_pos _

lemma invRad0_rho0 (u : ℝ) : invRad0 (rho0 u) = rho0 (-u) := by
  simp [invRad0, rho0Inv_rho0]

lemma invRad0_invol {r : ℝ} (hr : 0 < r) : invRad0 (invRad0 r) = r := by
  simp only [invRad0, rho0Inv_rho0, neg_neg]
  exact rho0_rho0Inv hr

lemma invRad0_contDiffOn : ContDiffOn ℝ ∞ invRad0 (Ioi (0 : ℝ)) :=
  rho0_contDiff.comp_contDiffOn rho0Inv_contDiffOn.neg

/-- Scaled radial profile and distinguished annulus radii at scale `r₀ > 0`. -/
def rho (r₀ u : ℝ) : ℝ := r₀ * rho0 u
def annLo (r₀ : ℝ) : ℝ := r₀ * rho0 (-3 / 2)
def annMid (r₀ : ℝ) : ℝ := r₀ * rho0 0
def annRim (r₀ : ℝ) : ℝ := r₀ * rho0 1
def annHi (r₀ : ℝ) : ℝ := r₀ * rho0 (3 / 2)

lemma rho_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (u : ℝ) : 0 < rho r₀ u := mul_pos hr₀ (rho0_pos u)

lemma annRim_eq (r₀ : ℝ) : annRim r₀ = 2 * r₀ := by
  unfold annRim
  rw [rho0_ge_three_quarters (by norm_num)]
  ring

lemma annHi_eq (r₀ : ℝ) : annHi r₀ = 3 * r₀ := by
  unfold annHi
  rw [rho0_ge_three_quarters (by norm_num)]
  ring

lemma annLo_pos {r₀ : ℝ} (hr₀ : 0 < r₀) : 0 < annLo r₀ := mul_pos hr₀ (rho0_pos _)
lemma annMid_pos {r₀ : ℝ} (hr₀ : 0 < r₀) : 0 < annMid r₀ := mul_pos hr₀ (rho0_pos _)
lemma annRim_pos {r₀ : ℝ} (hr₀ : 0 < r₀) : 0 < annRim r₀ := mul_pos hr₀ (rho0_pos _)
lemma annHi_pos {r₀ : ℝ} (hr₀ : 0 < r₀) : 0 < annHi r₀ := mul_pos hr₀ (rho0_pos _)

lemma annLo_lt_annMid {r₀ : ℝ} (hr₀ : 0 < r₀) : annLo r₀ < annMid r₀ :=
  mul_lt_mul_of_pos_left (rho0_strictMono (by norm_num)) hr₀
lemma annMid_lt_annRim {r₀ : ℝ} (hr₀ : 0 < r₀) : annMid r₀ < annRim r₀ :=
  mul_lt_mul_of_pos_left (rho0_strictMono (by norm_num)) hr₀
lemma annRim_lt_annHi {r₀ : ℝ} (hr₀ : 0 < r₀) : annRim r₀ < annHi r₀ :=
  mul_lt_mul_of_pos_left (rho0_strictMono (by norm_num)) hr₀

/-- Open annulus `{annLo r₀ < ‖z‖₂ < annHi r₀}` in `Plane`. -/
def planeAnn (r₀ : ℝ) : Set Plane :=
  {z : Plane | annLo r₀ ^ 2 < radSq z ∧ radSq z < annHi r₀ ^ 2}

lemma isOpen_planeAnn (r₀ : ℝ) : IsOpen (planeAnn r₀) :=
  (isOpen_Ioi.preimage radSq_contDiff.continuous).inter
    (isOpen_Iio.preimage radSq_contDiff.continuous)

lemma radSq_pos_of_mem_planeAnn {r₀ : ℝ} (hr₀ : 0 < r₀) {z : Plane} (hz : z ∈ planeAnn r₀) :
    0 < radSq z :=
  lt_trans (pow_pos (annLo_pos hr₀) 2) hz.1

/-- Smooth radial involution of the punctured plane exchanging `rho r₀ u` with `rho r₀ (-u)`. -/
def gluePlane (r₀ : ℝ) (z : Plane) : Plane :=
  (r₀ * invRad0 (Real.sqrt (radSq z) / r₀) / Real.sqrt (radSq z)) • z

lemma gluePlane_radSq {r₀ : ℝ} (hr₀ : 0 < r₀) {z : Plane} (hz : 0 < radSq z) :
    radSq (gluePlane r₀ z) = (r₀ * invRad0 (Real.sqrt (radSq z) / r₀)) ^ 2 := by
  unfold gluePlane
  rw [radSq_smul, div_pow, Real.sq_sqrt hz.le]
  field_simp [hz.ne']

lemma gluePlane_sqrt_radSq {r₀ : ℝ} (hr₀ : 0 < r₀) {z : Plane} (hz : 0 < radSq z) :
    Real.sqrt (radSq (gluePlane r₀ z)) = r₀ * invRad0 (Real.sqrt (radSq z) / r₀) := by
  rw [gluePlane_radSq hr₀ hz, Real.sqrt_sq (mul_pos hr₀ (invRad0_pos _)).le]

lemma gluePlane_invol {r₀ : ℝ} (hr₀ : 0 < r₀) {z : Plane} (hz : 0 < radSq z) :
    gluePlane r₀ (gluePlane r₀ z) = z := by
  have hsq1 : Real.sqrt (radSq (gluePlane r₀ z)) = r₀ * invRad0 (Real.sqrt (radSq z) / r₀) :=
    gluePlane_sqrt_radSq hr₀ hz
  have hdiv : Real.sqrt (radSq (gluePlane r₀ z)) / r₀ = invRad0 (Real.sqrt (radSq z) / r₀) := by
    rw [hsq1, mul_div_cancel_left₀ _ hr₀.ne']
  have hinv : invRad0 (Real.sqrt (radSq (gluePlane r₀ z)) / r₀) = Real.sqrt (radSq z) / r₀ := by
    rw [hdiv, invRad0_invol (div_pos (Real.sqrt_pos.mpr hz) hr₀)]
  change (r₀ * invRad0 (Real.sqrt (radSq (gluePlane r₀ z)) / r₀) /
    Real.sqrt (radSq (gluePlane r₀ z))) • gluePlane r₀ z = z
  rw [hinv, hsq1]
  unfold gluePlane
  rw [smul_smul]
  have h1 : r₀ * (Real.sqrt (radSq z) / r₀) = Real.sqrt (radSq z) := mul_div_cancel₀ _ hr₀.ne'
  rw [h1]
  have hne1 : invRad0 (Real.sqrt (radSq z) / r₀) ≠ 0 := (invRad0_pos _).ne'
  have hne2 : Real.sqrt (radSq z) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hprod : Real.sqrt (radSq z) / (r₀ * invRad0 (Real.sqrt (radSq z) / r₀)) *
      (r₀ * invRad0 (Real.sqrt (radSq z) / r₀) / Real.sqrt (radSq z)) = 1 := by
    field_simp [hr₀.ne', hne1, hne2]
  rw [hprod, one_smul]

lemma gluePlane_mem_planeAnn {r₀ : ℝ} (hr₀ : 0 < r₀) {z : Plane} (hz : z ∈ planeAnn r₀) :
    gluePlane r₀ z ∈ planeAnn r₀ := by
  have hlo : 0 < annLo r₀ := annLo_pos hr₀
  have hpos : 0 < radSq z := lt_trans (pow_pos hlo 2) hz.1
  set r := Real.sqrt (radSq z) / r₀
  have hrpos : 0 < r := div_pos (Real.sqrt_pos.mpr hpos) hr₀
  have hsq_lo : annLo r₀ < Real.sqrt (radSq z) := by
    have := Real.sqrt_lt_sqrt (pow_nonneg hlo.le 2) hz.1
    rwa [Real.sqrt_sq hlo.le] at this
  have hsq_hi : Real.sqrt (radSq z) < annHi r₀ := by
    have hhi : 0 < annHi r₀ := annHi_pos hr₀
    have := Real.sqrt_lt_sqrt hpos.le hz.2
    rwa [Real.sqrt_sq hhi.le] at this
  have hr_lo : rho0 (-3 / 2) < r := by
    dsimp only [r]; rw [lt_div_iff₀ hr₀]; linarith [show annLo r₀ = r₀ * rho0 (-3 / 2) from rfl]
  have hr_hi : r < rho0 (3 / 2) := by
    dsimp only [r]; rw [div_lt_iff₀ hr₀]; linarith [show annHi r₀ = r₀ * rho0 (3 / 2) from rfl]
  set u := rho0Inv r
  have hu_eq : rho0 u = r := rho0_rho0Inv hrpos
  have hu_lo : (-3 / 2 : ℝ) < u := rho0_strictMono.lt_iff_lt.mp (by rwa [hu_eq])
  have hu_hi : u < 3 / 2 := rho0_strictMono.lt_iff_lt.mp (by rwa [hu_eq])
  have hinv_eq : invRad0 r = rho0 (-u) := by simp [invRad0, u]
  have hinv_lo : rho0 (-3 / 2) < invRad0 r := by
    rw [hinv_eq]; exact rho0_strictMono (by linarith)
  have hinv_hi : invRad0 r < rho0 (3 / 2) := by
    rw [hinv_eq]; exact rho0_strictMono (by linarith)
  change annLo r₀ ^ 2 < radSq (gluePlane r₀ z) ∧ radSq (gluePlane r₀ z) < annHi r₀ ^ 2
  rw [gluePlane_radSq hr₀ hpos]
  constructor
  · have h1 : annLo r₀ < r₀ * invRad0 r := mul_lt_mul_of_pos_left hinv_lo hr₀
    nlinarith [annLo_pos hr₀]
  · have h2 : r₀ * invRad0 r < annHi r₀ := mul_lt_mul_of_pos_left hinv_hi hr₀
    nlinarith [mul_pos hr₀ (invRad0_pos r)]

lemma gluePlane_contDiffOn {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContDiffOn ℝ ∞ (gluePlane r₀) {z : Plane | 0 < radSq z} := by
  have hsqrt : ContDiffOn ℝ ∞ (fun z : Plane => Real.sqrt (radSq z)) {z : Plane | 0 < radSq z} := by
    intro z hz
    change 0 < radSq z at hz
    exact ((Real.contDiffAt_sqrt hz.ne').comp z radSq_contDiff.contDiffAt).contDiffWithinAt
  have hdiv : ContDiffOn ℝ ∞ (fun z : Plane => Real.sqrt (radSq z) / r₀) {z : Plane | 0 < radSq z} :=
    hsqrt.div_const r₀
  have hinv : ContDiffOn ℝ ∞ (fun z : Plane => invRad0 (Real.sqrt (radSq z) / r₀))
      {z : Plane | 0 < radSq z} :=
    invRad0_contDiffOn.comp hdiv (fun z hz => div_pos (Real.sqrt_pos.mpr hz) hr₀)
  have hcoef : ContDiffOn ℝ ∞
      (fun z : Plane => r₀ * invRad0 (Real.sqrt (radSq z) / r₀) / Real.sqrt (radSq z))
      {z : Plane | 0 < radSq z} :=
    (contDiffOn_const.mul hinv).div hsqrt (fun z hz => (Real.sqrt_pos.mpr hz).ne')
  exact hcoef.smul contDiffOn_id

lemma gluePlane_flip (r₀ : ℝ) (z : Plane) :
    gluePlane r₀ (z.1, -z.2) = ((gluePlane r₀ z).1, -(gluePlane r₀ z).2) := by
  ext <;> simp [gluePlane, radSq_flip]

lemma gluePlane_radSq_gt_mid {r₀ : ℝ} (hr₀ : 0 < r₀) {z : Plane} (hz : 0 < radSq z)
    (hlt : radSq z < annMid r₀ ^ 2) : annMid r₀ ^ 2 < radSq (gluePlane r₀ z) := by
  have hmid : 0 < annMid r₀ := annMid_pos hr₀
  have hsq : Real.sqrt (radSq z) < annMid r₀ := by
    have := Real.sqrt_lt_sqrt hz.le hlt
    rwa [Real.sqrt_sq hmid.le] at this
  set r := Real.sqrt (radSq z) / r₀
  have hrpos : 0 < r := div_pos (Real.sqrt_pos.mpr hz) hr₀
  have hr_lt : r < rho0 0 := by
    dsimp only [r]; rw [div_lt_iff₀ hr₀]; linarith [show annMid r₀ = r₀ * rho0 0 from rfl]
  have hu_lt : rho0Inv r < 0 := rho0_strictMono.lt_iff_lt.mp (by rwa [rho0_rho0Inv hrpos])
  have hinv_gt : rho0 0 < invRad0 r := by
    unfold invRad0; exact rho0_strictMono (by linarith)
  rw [gluePlane_radSq hr₀ hz]
  have h1 : annMid r₀ < r₀ * invRad0 r := mul_lt_mul_of_pos_left hinv_gt hr₀
  nlinarith

lemma gluePlane_radSq_le_mid_of_ge_mid {r₀ : ℝ} (hr₀ : 0 < r₀) {z : Plane} (hz : 0 < radSq z)
    (hgt : annMid r₀ ^ 2 < radSq z) : radSq (gluePlane r₀ z) < annMid r₀ ^ 2 := by
  have hmid : 0 < annMid r₀ := annMid_pos hr₀
  have hsq : annMid r₀ < Real.sqrt (radSq z) := by
    have := Real.sqrt_lt_sqrt (pow_nonneg hmid.le 2) hgt
    rwa [Real.sqrt_sq hmid.le] at this
  set r := Real.sqrt (radSq z) / r₀
  have hrpos : 0 < r := div_pos (Real.sqrt_pos.mpr hz) hr₀
  have hr_gt : rho0 0 < r := by
    dsimp only [r]; rw [lt_div_iff₀ hr₀]; linarith [show annMid r₀ = r₀ * rho0 0 from rfl]
  have hu_gt : 0 < rho0Inv r := rho0_strictMono.lt_iff_lt.mp (by rwa [rho0_rho0Inv hrpos])
  have hinv_lt : invRad0 r < rho0 0 := by
    unfold invRad0; exact rho0_strictMono (by linarith)
  rw [gluePlane_radSq hr₀ hz]
  have h1 : r₀ * invRad0 r < annMid r₀ := mul_lt_mul_of_pos_left hinv_lt hr₀
  nlinarith [mul_pos hr₀ (invRad0_pos r)]

/-- Polar parametrization `(u, θ) ↦ (rho r₀ u * cos θ, rho r₀ u * sin θ)`. -/
def polarMap (r₀ : ℝ) (z : Plane) : Plane :=
  (rho r₀ z.1 * cos z.2, rho r₀ z.1 * sin z.2)

lemma polarMap_contDiff (r₀ : ℝ) : ContDiff ℝ ∞ (polarMap r₀) := by
  unfold polarMap rho
  have hr : ContDiff ℝ ∞ (fun z : Plane => r₀ * rho0 z.1) :=
    contDiff_const.mul (rho0_contDiff.comp contDiff_fst)
  exact (hr.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
    (hr.mul (Real.contDiff_sin.comp contDiff_snd))

lemma polarMap_radSq (r₀ : ℝ) (z : Plane) : radSq (polarMap r₀ z) = (rho r₀ z.1) ^ 2 := by
  unfold polarMap radSq
  have h := Real.cos_sq_add_sin_sq z.2
  linear_combination (rho r₀ z.1) ^ 2 * h

lemma polarMap_sqrt_radSq {r₀ : ℝ} (hr₀ : 0 < r₀) (z : Plane) :
    Real.sqrt (radSq (polarMap r₀ z)) = rho r₀ z.1 := by
  rw [polarMap_radSq, Real.sqrt_sq (rho_pos hr₀ z.1).le]

lemma polarMap_mem_planeAnn {r₀ : ℝ} (hr₀ : 0 < r₀) {z : Plane}
    (hu : z.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) : polarMap r₀ z ∈ planeAnn r₀ := by
  change annLo r₀ ^ 2 < radSq (polarMap r₀ z) ∧ radSq (polarMap r₀ z) < annHi r₀ ^ 2
  rw [polarMap_radSq]
  have h1 : annLo r₀ < rho r₀ z.1 := mul_lt_mul_of_pos_left (rho0_strictMono hu.1) hr₀
  have h2 : rho r₀ z.1 < annHi r₀ := mul_lt_mul_of_pos_left (rho0_strictMono hu.2) hr₀
  have hp : 0 < rho r₀ z.1 := rho_pos hr₀ z.1
  exact ⟨by nlinarith [annLo_pos hr₀], by nlinarith⟩

lemma gluePlane_polarMap {r₀ : ℝ} (hr₀ : 0 < r₀) (z : Plane) :
    gluePlane r₀ (polarMap r₀ z) = polarMap r₀ (-z.1, z.2) := by
  have hsq : Real.sqrt (radSq (polarMap r₀ z)) = r₀ * rho0 z.1 := polarMap_sqrt_radSq hr₀ z
  have hdiv : Real.sqrt (radSq (polarMap r₀ z)) / r₀ = rho0 z.1 := by
    rw [hsq, mul_div_cancel_left₀ _ hr₀.ne']
  have hinv : invRad0 (Real.sqrt (radSq (polarMap r₀ z)) / r₀) = rho0 (-z.1) := by
    rw [hdiv, invRad0_rho0]
  have hne : rho0 z.1 ≠ 0 := (rho0_pos _).ne'
  change (r₀ * invRad0 (Real.sqrt (radSq (polarMap r₀ z)) / r₀) /
    Real.sqrt (radSq (polarMap r₀ z))) • polarMap r₀ z = polarMap r₀ (-z.1, z.2)
  rw [hinv, hsq]
  ext <;> simp only [polarMap, rho, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [hr₀.ne', hne]

lemma polarMap_eq_point {r₀ u θ : ℝ} (hu : 3 / 4 ≤ u) :
    polarMap r₀ (u, θ) = point r₀ u θ := by
  unfold polarMap rho point
  rw [rho0_ge_three_quarters hu]
  ext <;> ring

lemma polarMap_hasFDerivAt (r₀ : ℝ) (z : Plane) :
    HasFDerivAt (polarMap r₀)
      (planeLinear (r₀ * deriv rho0 z.1 * cos z.2) (-(rho r₀ z.1 * sin z.2))
        (r₀ * deriv rho0 z.1 * sin z.2) (rho r₀ z.1 * cos z.2)) z := by
  have hfst : HasFDerivAt (fun w : Plane => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun w : Plane => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hr : HasFDerivAt (fun w : Plane => rho r₀ w.1)
      ((r₀ * deriv rho0 z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have h1 : HasDerivAt (fun t => r₀ * rho0 t) (r₀ * deriv rho0 z.1) z.1 :=
      (rho0_contDiff.differentiable (by simp) z.1).hasDerivAt.const_mul r₀
    exact h1.comp_hasFDerivAt z hfst
  have hcos : HasFDerivAt (fun w : Plane => cos w.2)
      ((-sin z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (Real.hasDerivAt_cos z.2).comp_hasFDerivAt z hsnd
  have hsin : HasFDerivAt (fun w : Plane => sin w.2)
      ((cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (Real.hasDerivAt_sin z.2).comp_hasFDerivAt z hsnd
  have h1 := hr.mul hcos
  have h2 := hr.mul hsin
  convert h1.prodMk h2 using 1
  · funext x; rfl
  · apply ContinuousLinearMap.ext; intro v
    ext <;> simp [planeLinear_apply] <;> ring

/-- Local invertible derivative of `polarMap r₀` at any `z : Plane`. -/
def polarMapEquiv {r₀ : ℝ} (hr₀ : 0 < r₀) (z : Plane) : Plane ≃L[ℝ] Plane :=
  planeEquiv (r₀ * deriv rho0 z.1 * cos z.2) (-(rho r₀ z.1 * sin z.2))
    (r₀ * deriv rho0 z.1 * sin z.2) (rho r₀ z.1 * cos z.2) (by
      have hdet :
          (r₀ * deriv rho0 z.1 * cos z.2) * (rho r₀ z.1 * cos z.2) -
            -(rho r₀ z.1 * sin z.2) * (r₀ * deriv rho0 z.1 * sin z.2) =
          r₀ * deriv rho0 z.1 * rho r₀ z.1 * (cos z.2 ^ 2 + sin z.2 ^ 2) := by ring
      rw [hdet, Real.cos_sq_add_sin_sq, mul_one]
      have h1 : 0 < r₀ * deriv rho0 z.1 := mul_pos hr₀ (rho0_deriv_pos z.1)
      have h2 : 0 < rho r₀ z.1 := rho_pos hr₀ z.1
      exact (mul_pos h1 h2).ne')

/-- Local `C^∞` diffeomorphism of `polarMap r₀` around `z₀`, restricted to `Ioo (-3/2) (3/2) × ℝ`. -/
def polarLocalDiffeo {r₀ : ℝ} (hr₀ : 0 < r₀) (z₀ : Plane) : OpenPartialHomeomorph Plane Plane :=
  (((polarMap_contDiff r₀).contDiffAt (x := z₀)).toOpenPartialHomeomorph
    (polarMap r₀) (f' := polarMapEquiv hr₀ z₀) (polarMap_hasFDerivAt r₀ z₀) (by simp)).restrOpen
    {z : Plane | z.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)} (isOpen_Ioo.preimage continuous_fst)

lemma polarLocalDiffeo_apply {r₀ : ℝ} (hr₀ : 0 < r₀) (z₀ z : Plane) :
    polarLocalDiffeo hr₀ z₀ z = polarMap r₀ z := rfl

lemma mem_polarLocalDiffeo_source {r₀ : ℝ} (hr₀ : 0 < r₀) {z₀ : Plane}
    (hu₀ : z₀.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) : z₀ ∈ (polarLocalDiffeo hr₀ z₀).source :=
  ⟨((polarMap_contDiff r₀).contDiffAt (x := z₀)).mem_toOpenPartialHomeomorph_source
    (f' := polarMapEquiv hr₀ z₀) (polarMap_hasFDerivAt r₀ z₀) (by simp), hu₀⟩

lemma polarLocalDiffeo_symm_contDiffOn {r₀ : ℝ} (hr₀ : 0 < r₀) (z₀ : Plane) :
    ContDiffOn ℝ ∞ (polarLocalDiffeo hr₀ z₀).symm (polarLocalDiffeo hr₀ z₀).target := by
  intro w hw
  have hfd' : HasFDerivAt (polarMap r₀)
      (polarMapEquiv hr₀ ((polarLocalDiffeo hr₀ z₀).symm w) : Plane →L[ℝ] Plane)
      ((polarLocalDiffeo hr₀ z₀).symm w) :=
    polarMap_hasFDerivAt r₀ ((polarLocalDiffeo hr₀ z₀).symm w)
  exact ((polarLocalDiffeo hr₀ z₀).contDiffAt_symm hw hfd'
    (polarMap_contDiff r₀).contDiffAt).contDiffWithinAt

lemma circ_add_int (u θ : ℝ) (k : ℤ) : circ (u, θ + 2 * π * k) = circ (u, θ) := by
  refine Int.induction_on k (by simp) ?_ ?_
  · intro n ih
    have h1 : circ (u, θ + 2 * π * n) = circ (u, θ + 2 * π * n + 2 * π) :=
      Quot.sound (r := fun a b : Plane => b = (a.1, a.2 + 2 * π)) rfl
    have h2 : θ + 2 * π * ((n : ℤ) + 1 : ℤ) = θ + 2 * π * n + 2 * π := by push_cast; ring
    rw [h2, ← h1]
    exact ih
  · intro n ih
    have h1 : circ (u, θ + 2 * π * (-n - 1 : ℤ)) = circ (u, θ + 2 * π * (-n : ℤ)) := by
      apply Quot.sound (r := fun a b : Plane => b = (a.1, a.2 + 2 * π))
      refine Prod.ext rfl ?_
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]; ring
    exact h1.trans ih

def planeAngle (z : Plane) : ℝ := Complex.arg ⟨z.1, z.2⟩

lemma planeAngle_smul_pos {c : ℝ} (hc : 0 < c) (z : Plane) :
    planeAngle (c • z) = planeAngle z := by
  unfold planeAngle
  have heq : (⟨(c • z).1, (c • z).2⟩ : ℂ) = (c : ℂ) * ⟨z.1, z.2⟩ := by
    apply Complex.ext <;> simp
  rw [heq, Complex.arg_ofReal_mul hc]

lemma planeAngle_gluePlane {r₀ : ℝ} (hr₀ : 0 < r₀) {z : Plane} (hz : 0 < radSq z) :
    planeAngle (gluePlane r₀ z) = planeAngle z := by
  unfold gluePlane
  exact planeAngle_smul_pos
    (div_pos (mul_pos hr₀ (invRad0_pos _)) (Real.sqrt_pos.mpr hz)) z

lemma circ_planeAngle_polar (u r θ : ℝ) (hr : 0 < r) :
    circ (u, planeAngle (r * cos θ, r * sin θ)) = circ (u, θ) := by
  let w : ℂ := ⟨r * cos θ, r * sin θ⟩
  have hwnorm : ‖w‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hsq : w.re * w.re + w.im * w.im = r ^ 2 := by
      change (r * cos θ) * (r * cos θ) + (r * sin θ) * (r * sin θ) = r ^ 2
      linear_combination r ^ 2 * hcs
    rw [hsq, Real.sqrt_sq hr.le]
  have hcos : cos (planeAngle (r * cos θ, r * sin θ)) = cos θ := by
    have h := Complex.norm_mul_cos_arg w
    rw [hwnorm] at h
    exact mul_left_cancel₀ hr.ne' h
  have hsin : sin (planeAngle (r * cos θ, r * sin θ)) = sin θ := by
    have h := Complex.norm_mul_sin_arg w
    rw [hwnorm] at h
    exact mul_left_cancel₀ hr.ne' h
  obtain ⟨k, hk⟩ := trig_eq_exists_int hcos.symm hsin.symm
  rw [hk]
  exact circ_add_int u θ k

lemma polarMap_surj_planeAnn {r₀ : ℝ} (hr₀ : 0 < r₀) {z : Plane} (hz : z ∈ planeAnn r₀) :
    ∃ u ∈ Ioo (-3 / 2 : ℝ) (3 / 2), polarMap r₀ (u, planeAngle z) = z := by
  have hlo : 0 < annLo r₀ := annLo_pos hr₀
  have hpos : 0 < radSq z := lt_trans (pow_pos hlo 2) hz.1
  set r := Real.sqrt (radSq z) / r₀
  have hrpos : 0 < r := div_pos (Real.sqrt_pos.mpr hpos) hr₀
  have hsq_lo : annLo r₀ < Real.sqrt (radSq z) := by
    have := Real.sqrt_lt_sqrt (pow_nonneg hlo.le 2) hz.1
    rwa [Real.sqrt_sq hlo.le] at this
  have hsq_hi : Real.sqrt (radSq z) < annHi r₀ := by
    have hhi : 0 < annHi r₀ := annHi_pos hr₀
    have := Real.sqrt_lt_sqrt hpos.le hz.2
    rwa [Real.sqrt_sq hhi.le] at this
  have hr_lo : rho0 (-3 / 2) < r := by
    dsimp only [r]; rw [lt_div_iff₀ hr₀]; linarith [show annLo r₀ = r₀ * rho0 (-3 / 2) from rfl]
  have hr_hi : r < rho0 (3 / 2) := by
    dsimp only [r]; rw [div_lt_iff₀ hr₀]; linarith [show annHi r₀ = r₀ * rho0 (3 / 2) from rfl]
  set u := rho0Inv r
  have hu_eq : rho0 u = r := rho0_rho0Inv hrpos
  have hu_lo : (-3 / 2 : ℝ) < u := rho0_strictMono.lt_iff_lt.mp (by rwa [hu_eq])
  have hu_hi : u < 3 / 2 := rho0_strictMono.lt_iff_lt.mp (by rwa [hu_eq])
  refine ⟨u, ⟨hu_lo, hu_hi⟩, ?_⟩
  have hrho : rho r₀ u = Real.sqrt (radSq z) := by
    unfold rho; rw [hu_eq]; exact mul_div_cancel₀ _ hr₀.ne'
  let w : ℂ := ⟨z.1, z.2⟩
  have hwnorm : ‖w‖ = Real.sqrt (radSq z) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (z.1 * z.1 + z.2 * z.2) = Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
    ring_nf
  ext
  · change rho r₀ u * cos (Complex.arg w) = z.1
    rw [hrho, ← hwnorm]
    exact Complex.norm_mul_cos_arg w
  · change rho r₀ u * sin (Complex.arg w) = z.2
    rw [hrho, ← hwnorm]
    exact Complex.norm_mul_sin_arg w

lemma isConnected_planeAnn {r₀ : ℝ} (hr₀ : 0 < r₀) : IsConnected (planeAnn r₀) := by
  let S : Set Plane := Ioo (-3 / 2 : ℝ) (3 / 2) ×ˢ Set.univ
  have hS : IsConnected S :=
    (isConnected_Ioo (by norm_num : (-3 / 2 : ℝ) < 3 / 2)).prod isConnected_univ
  have himg : polarMap r₀ '' S = planeAnn r₀ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact polarMap_mem_planeAnn hr₀ hw.1
    · intro hz
      obtain ⟨u, hu, heq⟩ := polarMap_surj_planeAnn hr₀ hz
      exact ⟨(u, planeAngle z), ⟨hu, trivial⟩, heq⟩
  rw [← himg]
  exact hS.image (polarMap r₀) (polarMap_contDiff r₀).continuous.continuousOn

/-! ### 2. Reusable helper: pushing a chart along an open embedding of an open subtype -/

section PushOpenChart
open Classical

/-- Push a chart `c : Chart M` forward along an open embedding `ι : ↥U → S` from an open subset
`U ⊆ M` into `S` (given a fallback point `s₀ : S`). -/
def pushOpenChart {M S : Type} [TopologicalSpace M] [TopologicalSpace S]
    (U : Set M) (hU : IsOpen U) (ι : ↥U → S) (hι : Topology.IsOpenEmbedding ι)
    (s₀ : S) (c : Chart M) : Chart S where
  toFun s :=
    if hs : ∃ x : ↥U, x.1 ∈ c.source ∧ ι x = s then c (Classical.choose hs).1 else 0
  invFun z :=
    if hz : z ∈ c.target ∧ c.symm z ∈ U then ι ⟨c.symm z, hz.2⟩ else s₀
  source := ι '' (Subtype.val ⁻¹' c.source)
  target := c.target ∩ c.symm ⁻¹' U
  map_source' s hs := by
    split_ifs with h
    · set x := Classical.choose h
      have hx : x.1 ∈ c.source := (Classical.choose_spec h).1
      refine ⟨c.map_source hx, ?_⟩
      change c.symm (c x.1) ∈ U
      rw [c.left_inv hx]
      exact x.2
    · exact absurd hs h
  map_target' z hz := by
    split_ifs with h
    · exact ⟨⟨c.symm z, h.2⟩, c.map_target h.1, rfl⟩
    · exact absurd hz h
  left_inv' s hs := by
    split_ifs with h1 h2
    · set x := Classical.choose h1
      have hx : x.1 ∈ c.source := (Classical.choose_spec h1).1
      have hxs : ι x = s := (Classical.choose_spec h1).2
      have hsub : (⟨c.symm (c x.1), h2.2⟩ : ↥U) = x := Subtype.ext (c.left_inv hx)
      rw [hsub, hxs]
    · exfalso
      apply h2
      set x := Classical.choose h1
      have hx : x.1 ∈ c.source := (Classical.choose_spec h1).1
      exact ⟨c.map_source hx, by rw [c.left_inv hx]; exact x.2⟩
    · exact absurd hs h1
    · exact absurd hs h1
  right_inv' z hz := by
    split_ifs with h1 h2
    · have hch : Classical.choose h2 = ⟨c.symm z, h1.2⟩ :=
        hι.injective (Classical.choose_spec h2).2
      rw [hch]
      exact c.right_inv h1.1
    · exact absurd ⟨⟨c.symm z, h1.2⟩, c.map_target h1.1, rfl⟩ h2
    · exact absurd hz h1
    · exact absurd hz h1
  open_source := hι.isOpenMap _ (c.open_source.preimage continuous_subtypeVal)
  open_target := (continuousOn_open_iff c.open_target).mp c.continuousOn_invFun U hU
  continuousOn_toFun := by
    have hsrc_open : IsOpen (ι '' (Subtype.val ⁻¹' c.source)) :=
      hι.isOpenMap _ (c.open_source.preimage continuous_subtypeVal)
    rw [continuousOn_open_iff hsrc_open]
    intro W hW
    have heq : (ι '' (Subtype.val ⁻¹' c.source)) ∩
        (fun s => if hs : ∃ x : ↥U, x.1 ∈ c.source ∧ ι x = s then c (Classical.choose hs).1 else 0) ⁻¹' W =
        ι '' (Subtype.val ⁻¹' (c.source ∩ c ⁻¹' W)) := by
      ext s
      constructor
      · rintro ⟨hs, hW'⟩
        change (if hs'' : ∃ x : ↥U, x.1 ∈ c.source ∧ ι x = s then c (Classical.choose hs'').1 else 0) ∈ W at hW'
        split_ifs at hW' with h
        · exact ⟨Classical.choose h, ⟨(Classical.choose_spec h).1, hW'⟩, (Classical.choose_spec h).2⟩
        · exact absurd hs h
      · rintro ⟨x, ⟨hxsrc, hxW⟩, rfl⟩
        refine ⟨⟨x, hxsrc, rfl⟩, ?_⟩
        change (if hs'' : ∃ x' : ↥U, x'.1 ∈ c.source ∧ ι x' = ι x then c (Classical.choose hs'').1 else 0) ∈ W
        split_ifs with h
        · have hch : Classical.choose h = x := hι.injective (Classical.choose_spec h).2
          rwa [hch]
        · exact absurd ⟨x, hxsrc, rfl⟩ h
    rw [heq]
    have hopenW : IsOpen (c.source ∩ c ⁻¹' W) :=
      (continuousOn_open_iff c.open_source).mp c.continuousOn_toFun W hW
    exact hι.isOpenMap _ (hopenW.preimage continuous_subtypeVal)
  continuousOn_invFun := by
    have hsub_cont : ContinuousOn (fun z : Plane => c.symm z) (c.target ∩ c.symm ⁻¹' U) :=
      c.continuousOn_invFun.mono inter_subset_left
    intro z hz
    have hzU : c.symm z ∈ U := hz.2
    have h1 : ContinuousWithinAt
        (fun w => if hw : w ∈ c.target ∧ c.symm w ∈ U then (⟨c.symm w, hw.2⟩ : ↥U)
          else ⟨c.symm z, hzU⟩) (c.target ∩ c.symm ⁻¹' U) z := by
      rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
      refine (hsub_cont z hz).congr (fun w hw => ?_) ?_
      · dsimp only [Function.comp_apply]
        split_ifs with h
        · rfl
        · exact absurd hw h
      · dsimp only [Function.comp_apply]
        split_ifs with h
        · rfl
        · exact absurd hz h
    have h2 : ContinuousWithinAt
        (fun w => ι (if hw : w ∈ c.target ∧ c.symm w ∈ U then (⟨c.symm w, hw.2⟩ : ↥U)
          else ⟨c.symm z, hzU⟩)) (c.target ∩ c.symm ⁻¹' U) z :=
      hι.continuous.continuousAt.comp_continuousWithinAt h1
    refine h2.congr (fun w hw => ?_) ?_
    · split_ifs with h
      · rfl
      · exact absurd hw h
    · split_ifs with h
      · rfl
      · exact absurd hz h

lemma pushOpenChart_apply_mk {M S : Type} [TopologicalSpace M] [TopologicalSpace S]
    {U : Set M} {hU : IsOpen U} {ι : ↥U → S} {hι : Topology.IsOpenEmbedding ι}
    {s₀ : S} {c : Chart M} {x : ↥U} (hx : x.1 ∈ c.source) :
    pushOpenChart U hU ι hι s₀ c (ι x) = c x.1 := by
  change (if hs : ∃ x' : ↥U, x'.1 ∈ c.source ∧ ι x' = ι x then c (Classical.choose hs).1 else 0) = c x.1
  split_ifs with h
  · have hch : Classical.choose h = x := hι.injective (Classical.choose_spec h).2
    rw [hch]
  · exact absurd ⟨x, hx, rfl⟩ h

lemma pushOpenChart_symm_apply {M S : Type} [TopologicalSpace M] [TopologicalSpace S]
    {U : Set M} {hU : IsOpen U} {ι : ↥U → S} {hι : Topology.IsOpenEmbedding ι}
    {s₀ : S} {c : Chart M} {z : Plane} (hz : z ∈ c.target ∩ c.symm ⁻¹' U) :
    (pushOpenChart U hU ι hι s₀ c).symm z = ι ⟨c.symm z, hz.2⟩ := by
  change (if hw : z ∈ c.target ∧ c.symm z ∈ U then ι ⟨c.symm z, hw.2⟩ else s₀) = _
  split_ifs with h
  · rfl
  · exact absurd hz h

end PushOpenChart

/-! ### 3. Base spots, punctured pieces, and topological quotient `ConnSum M N` -/

/-- Canonical base spot on any nonempty smooth surface. -/
def baseSpot (M : Type) [TopologicalSpace M] [Nonempty M]
    [ChartedSpace Plane M] [IsManifold I ∞ M] : Spot M :=
  let x₀ : M := Classical.arbitrary M
  { chart := chartAt Plane x₀
    smooth := IsManifold.subset_maximalAtlas (chart_mem_atlas Plane x₀)
    center := chartAt Plane x₀ x₀
    inside := (chartAt Plane x₀).map_source (mem_chart_source Plane x₀) }

/-- Canonical gluing radius `r₀ > 0` such that the closed disk of radius `8 * r₀` fits inside
both base spots `baseSpot M` and `baseSpot N`. -/
def sumRadius (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [Nonempty N] [ChartedSpace Plane M] [ChartedSpace Plane N]
    [IsManifold I ∞ M] [IsManifold I ∞ N] : ℝ :=
  let RM := Classical.choose (baseSpot M).exists_disk_radius
  let RN := Classical.choose (baseSpot N).exists_disk_radius
  min RM RN / 8

lemma sumRadius_pos (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [Nonempty N] [ChartedSpace Plane M] [ChartedSpace Plane N]
    [IsManifold I ∞ M] [IsManifold I ∞ N] : 0 < sumRadius M N := by
  have hM := (Classical.choose_spec (baseSpot M).exists_disk_radius).1
  have hN := (Classical.choose_spec (baseSpot N).exists_disk_radius).1
  unfold sumRadius
  have : 0 < min (Classical.choose (baseSpot M).exists_disk_radius)
      (Classical.choose (baseSpot N).exists_disk_radius) := lt_min hM hN
  positivity

lemma sumRadius_left_fits (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [Nonempty N] [ChartedSpace Plane M] [ChartedSpace Plane N]
    [IsManifold I ∞ M] [IsManifold I ∞ N] {z : Plane}
    (hz : radSq z ≤ (8 * sumRadius M N) ^ 2) :
    (baseSpot M).center + z ∈ (baseSpot M).chart.target := by
  have hM := Classical.choose_spec (baseSpot M).exists_disk_radius
  have hle : 8 * sumRadius M N ≤ Classical.choose (baseSpot M).exists_disk_radius := by
    unfold sumRadius
    have : min (Classical.choose (baseSpot M).exists_disk_radius)
        (Classical.choose (baseSpot N).exists_disk_radius) ≤
        Classical.choose (baseSpot M).exists_disk_radius := min_le_left _ _
    linarith
  exact hM.2 z (by nlinarith [sumRadius_pos M N])

lemma sumRadius_right_fits (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [Nonempty N] [ChartedSpace Plane M] [ChartedSpace Plane N]
    [IsManifold I ∞ M] [IsManifold I ∞ N] {z : Plane}
    (hz : radSq z ≤ (8 * sumRadius M N) ^ 2) :
    (baseSpot N).center + z ∈ (baseSpot N).chart.target := by
  have hN := Classical.choose_spec (baseSpot N).exists_disk_radius
  have hle : 8 * sumRadius M N ≤ Classical.choose (baseSpot N).exists_disk_radius := by
    unfold sumRadius
    have : min (Classical.choose (baseSpot M).exists_disk_radius)
        (Classical.choose (baseSpot N).exists_disk_radius) ≤
        Classical.choose (baseSpot N).exists_disk_radius := min_le_right _ _
    linarith
  exact hN.2 z (by nlinarith [sumRadius_pos M N])

section ConnSumBasic
variable (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
  [Nonempty M] [Nonempty N] [ChartedSpace Plane M] [ChartedSpace Plane N]
  [IsManifold I ∞ M] [IsManifold I ∞ N]

/-- Punctured open subset `M \ closedDisk(annLo r₀)`. -/
def leftOpenSet : Set M :=
  ((baseSpot M).map '' {z : Plane | radSq z ≤ annLo (sumRadius M N) ^ 2})ᶜ

/-- Punctured open subset `N \ closedDisk(annLo r₀)`. -/
def rightOpenSet : Set N :=
  ((baseSpot N).map '' {z : Plane | radSq z ≤ annLo (sumRadius M N) ^ 2})ᶜ

lemma closedDisk_map_isCompact_left {R : ℝ} (hR : 0 ≤ R) (hR8 : R ≤ 8 * sumRadius M N) :
    IsCompact ((baseSpot M).map '' {z : Plane | radSq z ≤ R ^ 2}) := by
  refine (closedDisk_isCompact R).image_of_continuousOn ?_
  refine (baseSpot M).chart.symm.continuousOn.comp (continuous_const.add continuous_id).continuousOn ?_
  intro z hz
  change radSq z ≤ R ^ 2 at hz
  exact sumRadius_left_fits M N (by nlinarith [sumRadius_pos M N])

lemma closedDisk_map_isCompact_right {R : ℝ} (hR : 0 ≤ R) (hR8 : R ≤ 8 * sumRadius M N) :
    IsCompact ((baseSpot N).map '' {z : Plane | radSq z ≤ R ^ 2}) := by
  refine (closedDisk_isCompact R).image_of_continuousOn ?_
  refine (baseSpot N).chart.symm.continuousOn.comp (continuous_const.add continuous_id).continuousOn ?_
  intro z hz
  change radSq z ≤ R ^ 2 at hz
  exact sumRadius_right_fits M N (by nlinarith [sumRadius_pos M N])

lemma annLo_le_eight : annLo (sumRadius M N) ≤ 8 * sumRadius M N := by
  have hr := sumRadius_pos M N
  have h1 := annLo_lt_annMid hr
  have h2 := annMid_lt_annRim hr
  have h3 := annRim_lt_annHi hr
  have h4 := annHi_eq (sumRadius M N)
  linarith

lemma annMid_le_eight : annMid (sumRadius M N) ≤ 8 * sumRadius M N := by
  have hr := sumRadius_pos M N
  have h2 := annMid_lt_annRim hr
  have h3 := annRim_lt_annHi hr
  have h4 := annHi_eq (sumRadius M N)
  linarith

lemma annRim_le_eight : annRim (sumRadius M N) ≤ 8 * sumRadius M N := by
  have hr := sumRadius_pos M N
  have h3 := annRim_lt_annHi hr
  have h4 := annHi_eq (sumRadius M N)
  linarith

lemma annHi_le_eight : annHi (sumRadius M N) ≤ 8 * sumRadius M N := by
  have hr := sumRadius_pos M N
  rw [annHi_eq]; linarith

lemma map_mem_leftOpenSet {z : Plane} (hz : annLo (sumRadius M N) ^ 2 < radSq z)
    (hz8 : radSq z ≤ (8 * sumRadius M N) ^ 2) :
    (baseSpot M).map z ∈ leftOpenSet M N := by
  rintro ⟨w, hw, heq⟩
  change radSq w ≤ annLo (sumRadius M N) ^ 2 at hw
  have htz : (baseSpot M).center + z ∈ (baseSpot M).chart.target := sumRadius_left_fits M N hz8
  have htw : (baseSpot M).center + w ∈ (baseSpot M).chart.target :=
    sumRadius_left_fits M N (by nlinarith [annLo_pos (sumRadius_pos M N), annLo_le_eight M N])
  have hwz : w = z := by
    have := congrArg (baseSpot M).coords heq
    rwa [(baseSpot M).coords_map htw, (baseSpot M).coords_map htz] at this
  rw [hwz] at hw
  linarith

lemma map_mem_rightOpenSet {z : Plane} (hz : annLo (sumRadius M N) ^ 2 < radSq z)
    (hz8 : radSq z ≤ (8 * sumRadius M N) ^ 2) :
    (baseSpot N).map z ∈ rightOpenSet M N := by
  rintro ⟨w, hw, heq⟩
  change radSq w ≤ annLo (sumRadius M N) ^ 2 at hw
  have htz : (baseSpot N).center + z ∈ (baseSpot N).chart.target := sumRadius_right_fits M N hz8
  have htw : (baseSpot N).center + w ∈ (baseSpot N).chart.target :=
    sumRadius_right_fits M N (by nlinarith [annLo_pos (sumRadius_pos M N), annLo_le_eight M N])
  have hwz : w = z := by
    have := congrArg (baseSpot N).coords heq
    rwa [(baseSpot N).coords_map htw, (baseSpot N).coords_map htz] at this
  rw [hwz] at hw
  linarith

lemma planeAnn_fits_left {z : Plane} (hz : z ∈ planeAnn (sumRadius M N)) :
    (baseSpot M).center + z ∈ (baseSpot M).chart.target :=
  sumRadius_left_fits M N (by
    nlinarith [hz.2, annHi_pos (sumRadius_pos M N), annHi_le_eight M N])

lemma planeAnn_fits_right {z : Plane} (hz : z ∈ planeAnn (sumRadius M N)) :
    (baseSpot N).center + z ∈ (baseSpot N).chart.target :=
  sumRadius_right_fits M N (by
    nlinarith [hz.2, annHi_pos (sumRadius_pos M N), annHi_le_eight M N])

lemma planeAnn_map_mem_left {z : Plane} (hz : z ∈ planeAnn (sumRadius M N)) :
    (baseSpot M).map z ∈ leftOpenSet M N :=
  map_mem_leftOpenSet M N hz.1
    (by nlinarith [hz.2, annHi_pos (sumRadius_pos M N), annHi_le_eight M N])

lemma planeAnn_map_mem_right {z : Plane} (hz : z ∈ planeAnn (sumRadius M N)) :
    (baseSpot N).map z ∈ rightOpenSet M N :=
  map_mem_rightOpenSet M N hz.1
    (by nlinarith [hz.2, annHi_pos (sumRadius_pos M N), annHi_le_eight M N])

/-- Gluing equivalence relation on `↥(leftOpenSet M N) ⊕ ↥(rightOpenSet M N)`. -/
def connSumRel : ↥(leftOpenSet M N) ⊕ ↥(rightOpenSet M N) →
    ↥(leftOpenSet M N) ⊕ ↥(rightOpenSet M N) → Prop
  | .inl x, .inl x' => x = x'
  | .inr y, .inr y' => y = y'
  | .inl x, .inr y =>
      ∃ z ∈ planeAnn (sumRadius M N),
        x.1 = (baseSpot M).map z ∧ y.1 = (baseSpot N).map (gluePlane (sumRadius M N) z)
  | .inr y, .inl x =>
      ∃ z ∈ planeAnn (sumRadius M N),
        x.1 = (baseSpot M).map z ∧ y.1 = (baseSpot N).map (gluePlane (sumRadius M N) z)

def connSumSetoid : Setoid (↥(leftOpenSet M N) ⊕ ↥(rightOpenSet M N)) where
  r := connSumRel M N
  iseqv :=
    { refl := fun a => by cases a <;> rfl
      symm := fun {a b} h => by
        cases a <;> cases b
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm
      trans := fun {a b c} hab hbc => by
        have hr₀ := sumRadius_pos M N
        cases a <;> cases b <;> cases c
        · exact hab.trans hbc
        · change _ = _ at hab; rw [hab]; exact hbc
        · obtain ⟨z, hz, hx, hy⟩ := hab
          obtain ⟨z', hz', hx', hy'⟩ := hbc
          have hgz : gluePlane (sumRadius M N) z ∈ planeAnn (sumRadius M N) :=
            gluePlane_mem_planeAnn hr₀ hz
          have hgz' : gluePlane (sumRadius M N) z' ∈ planeAnn (sumRadius M N) :=
            gluePlane_mem_planeAnn hr₀ hz'
          have hgeq : gluePlane (sumRadius M N) z = gluePlane (sumRadius M N) z' := by
            have heq := congrArg (baseSpot N).coords (hy.symm.trans hy')
            rwa [(baseSpot N).coords_map (planeAnn_fits_right M N hgz),
              (baseSpot N).coords_map (planeAnn_fits_right M N hgz')] at heq
          have hzz' : z = z' := by
            have := congrArg (gluePlane (sumRadius M N)) hgeq
            rwa [gluePlane_invol hr₀ (radSq_pos_of_mem_planeAnn hr₀ hz),
              gluePlane_invol hr₀ (radSq_pos_of_mem_planeAnn hr₀ hz')] at this
          exact Subtype.ext (hx.trans (by rw [hzz', ← hx']))
        · change _ = _ at hbc; rw [← hbc]; exact hab
        · change _ = _ at hbc; rw [← hbc]; exact hab
        · obtain ⟨z, hz, hx, hy⟩ := hab
          obtain ⟨z', hz', hx', hy'⟩ := hbc
          have hzz' : z = z' := by
            have heq := congrArg (baseSpot M).coords (hx.symm.trans hx')
            rwa [(baseSpot M).coords_map (planeAnn_fits_left M N hz),
              (baseSpot M).coords_map (planeAnn_fits_left M N hz')] at heq
          exact Subtype.ext (hy.trans (by rw [hzz', ← hy']))
        · change _ = _ at hab; rw [hab]; exact hbc
        · exact hab.trans hbc }

/-- Concrete smooth connected sum `M # N` as a quotient topological space. -/
def ConnSum : Type := Quotient (connSumSetoid M N)

instance : TopologicalSpace (ConnSum M N) :=
  inferInstanceAs (TopologicalSpace (Quotient (connSumSetoid M N)))

def connSumMk : ↥(leftOpenSet M N) ⊕ ↥(rightOpenSet M N) → ConnSum M N :=
  Quotient.mk (connSumSetoid M N)

def connSumInl (x : ↥(leftOpenSet M N)) : ConnSum M N := connSumMk M N (.inl x)
def connSumInr (y : ↥(rightOpenSet M N)) : ConnSum M N := connSumMk M N (.inr y)

lemma connSum_isOpen_iff (U : Set (ConnSum M N)) :
    IsOpen U ↔ IsOpen (connSumMk M N ⁻¹' U) :=
  isOpen_coinduced

lemma connSumInl_injective : Function.Injective (connSumInl M N) := fun _ _ h =>
  Quotient.exact h

lemma connSumInr_injective : Function.Injective (connSumInr M N) := fun _ _ h =>
  Quotient.exact h

lemma connSumInl_eq_connSumInr_iff (x : ↥(leftOpenSet M N)) (y : ↥(rightOpenSet M N)) :
    connSumInl M N x = connSumInr M N y ↔
      ∃ z ∈ planeAnn (sumRadius M N),
        x.1 = (baseSpot M).map z ∧ y.1 = (baseSpot N).map (gluePlane (sumRadius M N) z) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

lemma connSumMk_isOpenMap : IsOpenMap (connSumMk M N) := by
  intro W hW
  rw [connSum_isOpen_iff, isOpen_sum_iff]
  have hWL : IsOpen (Sum.inl ⁻¹' W) := hW.preimage continuous_inl
  have hWR : IsOpen (Sum.inr ⁻¹' W) := hW.preimage continuous_inr
  have hr₀ := sumRadius_pos M N
  constructor
  · let AL : Set ↥(leftOpenSet M N) :=
      {x | x.1 ∈ (baseSpot M).chart.source ∧ (baseSpot M).coords x.1 ∈ planeAnn (sumRadius M N)}
    have hAL_open : IsOpen AL := by
      have h1 : IsOpen {x : M | x ∈ (baseSpot M).chart.source ∧
          (baseSpot M).coords x ∈ planeAnn (sumRadius M N)} :=
        (continuousOn_open_iff (baseSpot M).chart.open_source).mp
          ((baseSpot M).chart.continuousOn.sub continuousOn_const)
          (planeAnn (sumRadius M N)) (isOpen_planeAnn _)
      exact h1.preimage continuous_subtypeVal
    let gLR : ↥(leftOpenSet M N) → ↥(rightOpenSet M N) :=
      open Classical in fun x =>
        if hx : x ∈ AL then
          ⟨(baseSpot N).map (gluePlane (sumRadius M N) ((baseSpot M).coords x.1)),
            planeAnn_map_mem_right M N (gluePlane_mem_planeAnn hr₀ hx.2)⟩
        else ⟨(baseSpot N).map (annMid (sumRadius M N), 0),
          map_mem_rightOpenSet M N
            (by rw [radSq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              add_zero]; nlinarith [annLo_pos hr₀, annLo_lt_annMid hr₀])
            (by rw [radSq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              add_zero]; nlinarith [annMid_pos hr₀, annMid_le_eight M N])⟩
    have hgLR_cont : ContinuousOn gLR AL := by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      have hcoord : ContinuousOn (fun x : ↥(leftOpenSet M N) => (baseSpot M).coords x.1) AL :=
        ((baseSpot M).chart.continuousOn.sub continuousOn_const).comp
          continuous_subtypeVal.continuousOn (fun _ hx => hx.1)
      have hglue : ContinuousOn
          (fun x : ↥(leftOpenSet M N) => gluePlane (sumRadius M N) ((baseSpot M).coords x.1)) AL :=
        (gluePlane_contDiffOn hr₀).continuousOn.comp hcoord
          (fun _ hx => radSq_pos_of_mem_planeAnn hr₀ hx.2)
      have hmap : ContinuousOn
          (fun x : ↥(leftOpenSet M N) =>
            (baseSpot N).map (gluePlane (sumRadius M N) ((baseSpot M).coords x.1))) AL :=
        (baseSpot N).chart.symm.continuousOn.comp
          (continuousOn_const.add hglue)
          (fun _ hx => planeAnn_fits_right M N (gluePlane_mem_planeAnn hr₀ hx.2))
      refine hmap.congr fun x hx => ?_
      simp [gLR, hx]
    have hpre_eq : Sum.inl ⁻¹' (connSumMk M N ⁻¹' (connSumMk M N '' W)) =
        (Sum.inl ⁻¹' W) ∪ (AL ∩ gLR ⁻¹' (Sum.inr ⁻¹' W)) := by
      ext x
      simp only [mem_preimage, mem_image, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨a, haW, hrel⟩
        cases a with
        | inl x' =>
          have hxx' : x' = x := Quotient.exact hrel
          left; rwa [← hxx']
        | inr y =>
          obtain ⟨z, hz, hx_eq, hy_eq⟩ := Quotient.exact hrel.symm
          have hxAL : x ∈ AL := by
            refine ⟨by rw [hx_eq]; exact (baseSpot M).map_mem_source (planeAnn_fits_left M N hz), ?_⟩
            rw [hx_eq, (baseSpot M).coords_map (planeAnn_fits_left M N hz)]
            exact hz
          right
          refine ⟨hxAL, ?_⟩
          have hgy : gLR x = y := by
            apply Subtype.ext
            simp only [gLR, hxAL, ↓reduceDIte]
            rw [hx_eq, (baseSpot M).coords_map (planeAnn_fits_left M N hz), ← hy_eq]
          rwa [hgy]
      · rintro (hxW | ⟨hxAL, hgW⟩)
        · exact ⟨.inl x, hxW, rfl⟩
        · refine ⟨.inr (gLR x), hgW, Quotient.sound ?_⟩
          refine ⟨(baseSpot M).coords x.1, hxAL.2, ((baseSpot M).map_coords hxAL.1).symm, ?_⟩
          simp [gLR, hxAL]
    rw [hpre_eq]
    exact hWL.union ((continuousOn_open_iff hAL_open).mp hgLR_cont _ hWR)
  · let AR : Set ↥(rightOpenSet M N) :=
      {y | y.1 ∈ (baseSpot N).chart.source ∧ (baseSpot N).coords y.1 ∈ planeAnn (sumRadius M N)}
    have hAR_open : IsOpen AR := by
      have h1 : IsOpen {y : N | y ∈ (baseSpot N).chart.source ∧
          (baseSpot N).coords y ∈ planeAnn (sumRadius M N)} :=
        (continuousOn_open_iff (baseSpot N).chart.open_source).mp
          ((baseSpot N).chart.continuousOn.sub continuousOn_const)
          (planeAnn (sumRadius M N)) (isOpen_planeAnn _)
      exact h1.preimage continuous_subtypeVal
    let gRL : ↥(rightOpenSet M N) → ↥(leftOpenSet M N) :=
      open Classical in fun y =>
        if hy : y ∈ AR then
          ⟨(baseSpot M).map (gluePlane (sumRadius M N) ((baseSpot N).coords y.1)),
            planeAnn_map_mem_left M N (gluePlane_mem_planeAnn hr₀ hy.2)⟩
        else ⟨(baseSpot M).map (annMid (sumRadius M N), 0),
          map_mem_leftOpenSet M N
            (by rw [radSq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              add_zero]; nlinarith [annLo_pos hr₀, annLo_lt_annMid hr₀])
            (by rw [radSq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              add_zero]; nlinarith [annMid_pos hr₀, annMid_le_eight M N])⟩
    have hgRL_cont : ContinuousOn gRL AR := by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      have hcoord : ContinuousOn (fun y : ↥(rightOpenSet M N) => (baseSpot N).coords y.1) AR :=
        ((baseSpot N).chart.continuousOn.sub continuousOn_const).comp
          continuous_subtypeVal.continuousOn (fun _ hy => hy.1)
      have hglue : ContinuousOn
          (fun y : ↥(rightOpenSet M N) => gluePlane (sumRadius M N) ((baseSpot N).coords y.1)) AR :=
        (gluePlane_contDiffOn hr₀).continuousOn.comp hcoord
          (fun _ hy => radSq_pos_of_mem_planeAnn hr₀ hy.2)
      have hmap : ContinuousOn
          (fun y : ↥(rightOpenSet M N) =>
            (baseSpot M).map (gluePlane (sumRadius M N) ((baseSpot N).coords y.1))) AR :=
        (baseSpot M).chart.symm.continuousOn.comp
          (continuousOn_const.add hglue)
          (fun _ hy => planeAnn_fits_left M N (gluePlane_mem_planeAnn hr₀ hy.2))
      refine hmap.congr fun y hy => ?_
      simp [gRL, hy]
    have hpre_eq : Sum.inr ⁻¹' (connSumMk M N ⁻¹' (connSumMk M N '' W)) =
        (Sum.inr ⁻¹' W) ∪ (AR ∩ gRL ⁻¹' (Sum.inl ⁻¹' W)) := by
      ext y
      simp only [mem_preimage, mem_image, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨a, haW, hrel⟩
        cases a with
        | inr y' =>
          have hyy' : y' = y := Quotient.exact hrel
          left; rwa [← hyy']
        | inl x =>
          obtain ⟨z, hz, hx_eq, hy_eq⟩ := Quotient.exact hrel
          have hgz : gluePlane (sumRadius M N) z ∈ planeAnn (sumRadius M N) :=
            gluePlane_mem_planeAnn hr₀ hz
          have hyAR : y ∈ AR := by
            refine ⟨by rw [hy_eq]; exact (baseSpot N).map_mem_source (planeAnn_fits_right M N hgz), ?_⟩
            rw [hy_eq, (baseSpot N).coords_map (planeAnn_fits_right M N hgz)]
            exact hgz
          right
          refine ⟨hyAR, ?_⟩
          have hgx : gRL y = x := by
            apply Subtype.ext
            simp only [gRL, hyAR, ↓reduceDIte]
            rw [hy_eq, (baseSpot N).coords_map (planeAnn_fits_right M N hgz),
              gluePlane_invol hr₀ (radSq_pos_of_mem_planeAnn hr₀ hz), ← hx_eq]
          rwa [hgx]
      · rintro (hyW | ⟨hyAR, hgW⟩)
        · exact ⟨.inr y, hyW, rfl⟩
        · refine ⟨.inl (gRL y), hgW, Quotient.sound ?_⟩
          refine ⟨gluePlane (sumRadius M N) ((baseSpot N).coords y.1),
            gluePlane_mem_planeAnn hr₀ hyAR.2, by simp [gRL, hyAR], ?_⟩
          rw [gluePlane_invol hr₀ (radSq_pos_of_mem_planeAnn hr₀ hyAR.2),
            (baseSpot N).map_coords hyAR.1]
    rw [hpre_eq]
    exact hWR.union ((continuousOn_open_iff hAR_open).mp hgRL_cont _ hWL)

lemma connSumInl_isOpenEmbedding : Topology.IsOpenEmbedding (connSumInl M N) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_inl)
    (connSumInl_injective M N)
    ((connSumMk_isOpenMap M N).comp Topology.IsOpenEmbedding.inl.isOpenMap)

lemma connSumInr_isOpenEmbedding : Topology.IsOpenEmbedding (connSumInr M N) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_inr)
    (connSumInr_injective M N)
    ((connSumMk_isOpenMap M N).comp Topology.IsOpenEmbedding.inr.isOpenMap)

def connSumBasePt : ConnSum M N :=
  connSumInl M N ⟨(baseSpot M).map (annMid (sumRadius M N), 0),
    map_mem_leftOpenSet M N
      (by rw [radSq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]; nlinarith [annLo_pos (sumRadius_pos M N), annLo_lt_annMid (sumRadius_pos M N)])
      (by rw [radSq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]; nlinarith [annMid_pos (sumRadius_pos M N), annMid_le_eight M N])⟩

instance : Nonempty (ConnSum M N) := ⟨connSumBasePt M N⟩

instance [CompactSpace M] [CompactSpace N] : CompactSpace (ConnSum M N) := by
  have hr₀ := sumRadius_pos M N
  let DL : Set M := {x : M | x ∈ (baseSpot M).chart.source ∧
    radSq ((baseSpot M).coords x) < annMid (sumRadius M N) ^ 2}
  let DR : Set N := {y : N | y ∈ (baseSpot N).chart.source ∧
    radSq ((baseSpot N).coords y) < annMid (sumRadius M N) ^ 2}
  have hDL_open : IsOpen DL :=
    (continuousOn_open_iff (baseSpot M).chart.open_source).mp
      (radSq_contDiff.continuous.comp_continuousOn
        ((baseSpot M).chart.continuousOn.sub continuousOn_const))
      (Iio (annMid (sumRadius M N) ^ 2)) isOpen_Iio
  have hDR_open : IsOpen DR :=
    (continuousOn_open_iff (baseSpot N).chart.open_source).mp
      (radSq_contDiff.continuous.comp_continuousOn
        ((baseSpot N).chart.continuousOn.sub continuousOn_const))
      (Iio (annMid (sumRadius M N) ^ 2)) isOpen_Iio
  have hKL_sub : DLᶜ ⊆ leftOpenSet M N := by
    intro x hx ⟨z, hz, hzx⟩
    change radSq z ≤ annLo (sumRadius M N) ^ 2 at hz
    apply hx
    have htz := sumRadius_left_fits M N
      (by nlinarith [annLo_pos hr₀, annLo_le_eight M N])
    rw [← hzx]
    refine ⟨(baseSpot M).map_mem_source htz, ?_⟩
    rw [(baseSpot M).coords_map htz]
    nlinarith [annLo_pos hr₀, annLo_lt_annMid hr₀]
  have hKR_sub : DRᶜ ⊆ rightOpenSet M N := by
    intro y hy ⟨z, hz, hzy⟩
    change radSq z ≤ annLo (sumRadius M N) ^ 2 at hz
    apply hy
    have htz := sumRadius_right_fits M N
      (by nlinarith [annLo_pos hr₀, annLo_le_eight M N])
    rw [← hzy]
    refine ⟨(baseSpot N).map_mem_source htz, ?_⟩
    rw [(baseSpot N).coords_map htz]
    nlinarith [annLo_pos hr₀, annLo_lt_annMid hr₀]
  let KL : Set ↥(leftOpenSet M N) := Subtype.val ⁻¹' DLᶜ
  let KR : Set ↥(rightOpenSet M N) := Subtype.val ⁻¹' DRᶜ
  have hKL_cpt : IsCompact KL := by
    have h1 : IsCompact (DLᶜ : Set M) := hDL_open.isClosed_compl.isCompact
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' KL = DLᶜ := by
      ext x; simp only [mem_image, KL, mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hKL_sub hx, hx⟩⟩
    rwa [himg]
  have hKR_cpt : IsCompact KR := by
    have h1 : IsCompact (DRᶜ : Set N) := hDR_open.isClosed_compl.isCompact
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' KR = DRᶜ := by
      ext y; simp only [mem_image, KR, mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hKR_sub hy, hy⟩⟩
    rwa [himg]
  have hcov : (Set.univ : Set (ConnSum M N)) = (connSumInl M N '' KL) ∪ (connSumInr M N '' KR) := by
    ext s
    simp only [mem_univ, mem_union, mem_image, true_iff]
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective s
    cases a with
    | inl x =>
      by_cases hx : x.1 ∈ DL
      · right
        set z := (baseSpot M).coords x.1
        have hz_lo : annLo (sumRadius M N) ^ 2 < radSq z := by
          by_contra! hle
          exact x.2 ⟨z, hle, (baseSpot M).map_coords hx.1⟩
        have hz_ann : z ∈ planeAnn (sumRadius M N) :=
          ⟨hz_lo, by nlinarith [hx.2, annMid_pos hr₀, annMid_lt_annRim hr₀, annRim_lt_annHi hr₀]⟩
        have hgz_ann := gluePlane_mem_planeAnn hr₀ hz_ann
        let y : ↥(rightOpenSet M N) :=
          ⟨(baseSpot N).map (gluePlane (sumRadius M N) z), planeAnn_map_mem_right M N hgz_ann⟩
        refine ⟨y, ?_, ((connSumInl_eq_connSumInr_iff M N x y).mpr
          ⟨z, hz_ann, ((baseSpot M).map_coords hx.1).symm, rfl⟩).symm⟩
        intro hyDR
        have hgt := gluePlane_radSq_gt_mid hr₀ (radSq_pos_of_mem_planeAnn hr₀ hz_ann) hx.2
        have hcoord : (baseSpot N).coords y.1 = gluePlane (sumRadius M N) z :=
          (baseSpot N).coords_map (planeAnn_fits_right M N hgz_ann)
        have := hyDR.2
        rw [hcoord] at this
        linarith
      · exact Or.inl ⟨x, hx, rfl⟩
    | inr y =>
      by_cases hy : y.1 ∈ DR
      · left
        set z := (baseSpot N).coords y.1
        have hz_lo : annLo (sumRadius M N) ^ 2 < radSq z := by
          by_contra! hle
          exact y.2 ⟨z, hle, (baseSpot N).map_coords hy.1⟩
        have hz_ann : z ∈ planeAnn (sumRadius M N) :=
          ⟨hz_lo, by nlinarith [hy.2, annMid_pos hr₀, annMid_lt_annRim hr₀, annRim_lt_annHi hr₀]⟩
        have hgz_ann := gluePlane_mem_planeAnn hr₀ hz_ann
        let x : ↥(leftOpenSet M N) :=
          ⟨(baseSpot M).map (gluePlane (sumRadius M N) z), planeAnn_map_mem_left M N hgz_ann⟩
        refine ⟨x, ?_, (connSumInl_eq_connSumInr_iff M N x y).mpr
          ⟨gluePlane (sumRadius M N) z, hgz_ann, rfl, ?_⟩⟩
        · intro hxDL
          have hgt := gluePlane_radSq_gt_mid hr₀ (radSq_pos_of_mem_planeAnn hr₀ hz_ann) hy.2
          have hcoord : (baseSpot M).coords x.1 = gluePlane (sumRadius M N) z :=
            (baseSpot M).coords_map (planeAnn_fits_left M N hgz_ann)
          have := hxDL.2
          rw [hcoord] at this
          linarith
        · rw [gluePlane_invol hr₀ (radSq_pos_of_mem_planeAnn hr₀ hz_ann),
            (baseSpot N).map_coords hy.1]
      · exact Or.inr ⟨y, hy, rfl⟩
  rw [← isCompact_univ_iff, hcov]
  exact (hKL_cpt.image (connSumInl_isOpenEmbedding M N).continuous).union
    (hKR_cpt.image (connSumInr_isOpenEmbedding M N).continuous)

end ConnSumBasic

section ConnSumT2
variable (M N : Type) [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [Nonempty M] [Nonempty N] [ChartedSpace Plane M] [ChartedSpace Plane N]
  [IsManifold I ∞ M] [IsManifold I ∞ N]

omit [T2Space N] in
lemma isOpen_leftOpenSet : IsOpen (leftOpenSet M N) :=
  (closedDisk_map_isCompact_left M N (annLo_pos (sumRadius_pos M N)).le
    (annLo_le_eight M N)).isClosed.isOpen_compl

omit [T2Space M] in
lemma isOpen_rightOpenSet : IsOpen (rightOpenSet M N) :=
  (closedDisk_map_isCompact_right M N (annLo_pos (sumRadius_pos M N)).le
    (annLo_le_eight M N)).isClosed.isOpen_compl

instance : T2Space (ConnSum M N) := by
  constructor
  intro s₁ s₂ hne
  have hr₀ := sumRadius_pos M N
  by_cases h1 : s₁ ∈ range (connSumInl M N) ∧ s₂ ∈ range (connSumInl M N)
  · obtain ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩ := h1
    have hne' : x₁ ≠ x₂ := fun h => hne (by rw [h])
    obtain ⟨U, V, hUo, hVo, hx₁U, hx₂V, hdisj⟩ := t2_separation hne'
    refine ⟨connSumInl M N '' U, connSumInl M N '' V,
      (connSumInl_isOpenEmbedding M N).isOpenMap _ hUo,
      (connSumInl_isOpenEmbedding M N).isOpenMap _ hVo,
      ⟨x₁, hx₁U, rfl⟩, ⟨x₂, hx₂V, rfl⟩, ?_⟩
    rw [Set.disjoint_iff]
    rintro s ⟨⟨a, haU, rfl⟩, ⟨b, hbV, hab⟩⟩
    have := connSumInl_injective M N hab
    subst this
    exact Set.disjoint_left.mp hdisj haU hbV
  · by_cases h2 : s₁ ∈ range (connSumInr M N) ∧ s₂ ∈ range (connSumInr M N)
    · obtain ⟨⟨y₁, rfl⟩, ⟨y₂, rfl⟩⟩ := h2
      have hne' : y₁ ≠ y₂ := fun h => hne (by rw [h])
      obtain ⟨U, V, hUo, hVo, hy₁U, hy₂V, hdisj⟩ := t2_separation hne'
      refine ⟨connSumInr M N '' U, connSumInr M N '' V,
        (connSumInr_isOpenEmbedding M N).isOpenMap _ hUo,
        (connSumInr_isOpenEmbedding M N).isOpenMap _ hVo,
        ⟨y₁, hy₁U, rfl⟩, ⟨y₂, hy₂V, rfl⟩, ?_⟩
      rw [Set.disjoint_iff]
      rintro s ⟨⟨a, haU, rfl⟩, ⟨b, hbV, hab⟩⟩
      have := connSumInr_injective M N hab
      subst this
      exact Set.disjoint_left.mp hdisj haU hbV
    · let UL_M : Set M := ((baseSpot M).map '' {z : Plane | radSq z ≤ annMid (sumRadius M N) ^ 2})ᶜ
      let UR_N : Set N := ((baseSpot N).map '' {z : Plane | radSq z ≤ annMid (sumRadius M N) ^ 2})ᶜ
      have hUL_open : IsOpen UL_M :=
        (closedDisk_map_isCompact_left M N (annMid_pos hr₀).le (annMid_le_eight M N)).isClosed.isOpen_compl
      have hUR_open : IsOpen UR_N :=
        (closedDisk_map_isCompact_right M N (annMid_pos hr₀).le (annMid_le_eight M N)).isClosed.isOpen_compl
      let UL : Set (ConnSum M N) := connSumInl M N '' (Subtype.val ⁻¹' UL_M)
      let UR : Set (ConnSum M N) := connSumInr M N '' (Subtype.val ⁻¹' UR_N)
      have hULo : IsOpen UL :=
        (connSumInl_isOpenEmbedding M N).isOpenMap _ (hUL_open.preimage continuous_subtypeVal)
      have hURo : IsOpen UR :=
        (connSumInr_isOpenEmbedding M N).isOpenMap _ (hUR_open.preimage continuous_subtypeVal)
      have hdisj : Disjoint UL UR := by
        rw [Set.disjoint_iff]
        rintro s ⟨⟨x, hxUL, rfl⟩, ⟨y, hyUR, hxy⟩⟩
        obtain ⟨z, hz, hx_eq, hy_eq⟩ := (connSumInl_eq_connSumInr_iff M N x y).mp hxy.symm
        have hz_gt : annMid (sumRadius M N) ^ 2 < radSq z := by
          by_contra! hle
          exact hxUL ⟨z, hle, hx_eq.symm⟩
        have hgz_lt := gluePlane_radSq_le_mid_of_ge_mid hr₀ (radSq_pos_of_mem_planeAnn hr₀ hz) hz_gt
        exact hyUR ⟨gluePlane (sumRadius M N) z, hgz_lt.le, hy_eq.symm⟩
      have hcov_pt : ∀ s : ConnSum M N, s ∈ range (connSumInl M N) ∨ s ∈ range (connSumInr M N) := by
        intro s
        obtain ⟨a, rfl⟩ := Quotient.mk_surjective s
        cases a with
        | inl x => exact Or.inl ⟨x, rfl⟩
        | inr y => exact Or.inr ⟨y, rfl⟩
      have hnot_inr_mem_UL : ∀ s, s ∉ range (connSumInr M N) → s ∈ UL := by
        intro s hs
        obtain ⟨x, rfl⟩ := (hcov_pt s).resolve_right hs
        refine ⟨x, ?_, rfl⟩
        rintro ⟨z, hz, hzx⟩
        change radSq z ≤ annMid (sumRadius M N) ^ 2 at hz
        have hz_lo : annLo (sumRadius M N) ^ 2 < radSq z := by
          by_contra! hle
          exact x.2 ⟨z, hle, hzx⟩
        have hz_ann : z ∈ planeAnn (sumRadius M N) :=
          ⟨hz_lo, by nlinarith [annMid_pos hr₀, annMid_lt_annRim hr₀, annRim_lt_annHi hr₀]⟩
        have hgz_ann := gluePlane_mem_planeAnn hr₀ hz_ann
        apply hs
        refine ⟨⟨(baseSpot N).map (gluePlane (sumRadius M N) z), planeAnn_map_mem_right M N hgz_ann⟩,
          ((connSumInl_eq_connSumInr_iff M N x _).mpr ⟨z, hz_ann, hzx.symm, rfl⟩).symm⟩
      have hnot_inl_mem_UR : ∀ s, s ∉ range (connSumInl M N) → s ∈ UR := by
        intro s hs
        obtain ⟨y, rfl⟩ := (hcov_pt s).resolve_left hs
        refine ⟨y, ?_, rfl⟩
        rintro ⟨z, hz, hzy⟩
        change radSq z ≤ annMid (sumRadius M N) ^ 2 at hz
        have hz_lo : annLo (sumRadius M N) ^ 2 < radSq z := by
          by_contra! hle
          exact y.2 ⟨z, hle, hzy⟩
        have hz_ann : z ∈ planeAnn (sumRadius M N) :=
          ⟨hz_lo, by nlinarith [annMid_pos hr₀, annMid_lt_annRim hr₀, annRim_lt_annHi hr₀]⟩
        have hgz_ann := gluePlane_mem_planeAnn hr₀ hz_ann
        apply hs
        refine ⟨⟨(baseSpot M).map (gluePlane (sumRadius M N) z), planeAnn_map_mem_left M N hgz_ann⟩,
          (connSumInl_eq_connSumInr_iff M N _ y).mpr
            ⟨gluePlane (sumRadius M N) z, hgz_ann, rfl,
              by rw [gluePlane_invol hr₀ (radSq_pos_of_mem_planeAnn hr₀ hz_ann), hzy]⟩⟩
      rcases not_and_or.mp h1 with h1L | h2L
      · have h1R : s₁ ∈ range (connSumInr M N) := (hcov_pt s₁).resolve_left h1L
        have h2R : s₂ ∉ range (connSumInr M N) := fun h => h2 ⟨h1R, h⟩
        exact ⟨UR, UL, hURo, hULo, hnot_inl_mem_UR s₁ h1L, hnot_inr_mem_UL s₂ h2R, hdisj.symm⟩
      · have h2R : s₂ ∈ range (connSumInr M N) := (hcov_pt s₂).resolve_left h2L
        have h1R : s₁ ∉ range (connSumInr M N) := fun h => h2 ⟨h, h2R⟩
        exact ⟨UL, UR, hULo, hURo, hnot_inr_mem_UL s₁ h1R, hnot_inl_mem_UR s₂ h2L, hdisj⟩

lemma isConnected_punctured {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace Plane X] (p : Spot X) {rLo rHi : ℝ} (hLo : 0 < rLo) (hLoHi : rLo < rHi)
    (hfit : ∀ z : Plane, radSq z ≤ rHi ^ 2 → p.center + z ∈ p.chart.target)
    (hAnn_conn : IsConnected {z : Plane | rLo ^ 2 < radSq z ∧ radSq z < rHi ^ 2}) :
    IsConnected ((p.map '' {z : Plane | radSq z ≤ rLo ^ 2})ᶜ : Set X) := by
  let D : Set X := p.map '' {z : Plane | radSq z ≤ rLo ^ 2}
  let A_pl : Set Plane := {z : Plane | rLo ^ 2 < radSq z ∧ radSq z < rHi ^ 2}
  let A : Set X := p.map '' A_pl
  let B : Set X := {x : X | x ∈ p.chart.source ∧ radSq (p.coords x) < rHi ^ 2}
  have hB_open : IsOpen B :=
    (continuousOn_open_iff p.chart.open_source).mp
      (radSq_contDiff.continuous.comp_continuousOn (p.chart.continuousOn.sub continuousOn_const))
      (Iio (rHi ^ 2)) isOpen_Iio
  have hD_closed : IsClosed D :=
    ((closedDisk_isCompact rLo).image_of_continuousOn
      (p.chart.symm.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        (fun z hz => hfit z (by change radSq z ≤ rLo ^ 2 at hz; nlinarith)))).isClosed
  have hA_sub : A ⊆ Dᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    change radSq w ≤ rLo ^ 2 at hw
    have htz := hfit z hz.2.le
    have htw := hfit w (by nlinarith)
    have heq := congrArg p.coords hwz
    rw [p.coords_map htw, p.coords_map htz] at heq
    rw [heq] at hw
    linarith [hz.1]
  have hA_conn : IsConnected A :=
    hAnn_conn.image p.map (p.chart.symm.continuousOn.comp
      (continuous_const.add continuous_id).continuousOn (fun z hz => hfit z hz.2.le))
  have hB_eq : B = D ∪ A := by
    ext x
    constructor
    · rintro ⟨hxsrc, hxrad⟩
      by_cases hle : radSq (p.coords x) ≤ rLo ^ 2
      · exact Or.inl ⟨p.coords x, hle, p.map_coords hxsrc⟩
      · exact Or.inr ⟨p.coords x, ⟨lt_of_not_ge hle, hxrad⟩, p.map_coords hxsrc⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · change radSq z ≤ rLo ^ 2 at hz
        have htz := hfit z (by nlinarith)
        exact ⟨p.map_mem_source htz, by rw [p.coords_map htz]; nlinarith⟩
      · have htz := hfit z hz.2.le
        exact ⟨p.map_mem_source htz, by rw [p.coords_map htz]; exact hz.2⟩
  refine ⟨hA_conn.nonempty.mono hA_sub, ?_⟩
  intro U V hUo hVo hsub hU hV
  have hA_sub_UV : A ⊆ U ∪ V := hA_sub.trans hsub
  have hA_disj : ¬ ((A ∩ U).Nonempty ∧ (A ∩ V).Nonempty) →
      A ⊆ U ∨ A ⊆ V := by
    intro hnot
    by_cases hAU : (A ∩ U).Nonempty
    · left
      have hAV : A ∩ V = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h => hnot ⟨hAU, h⟩
      intro x hxA
      rcases hA_sub_UV hxA with hxU | hxV
      · exact hxU
      · exact absurd (⟨x, hxA, hxV⟩ : (A ∩ V).Nonempty) (by rw [hAV]; exact not_nonempty_empty)
    · right
      have hAU' : A ∩ U = ∅ := Set.not_nonempty_iff_eq_empty.mp hAU
      intro x hxA
      rcases hA_sub_UV hxA with hxU | hxV
      · exact absurd (⟨x, hxA, hxU⟩ : (A ∩ U).Nonempty) (by rw [hAU']; exact not_nonempty_empty)
      · exact hxV
  by_contra hdisj
  have hA_one : A ⊆ U ∨ A ⊆ V := hA_disj fun ⟨hAU, hAV⟩ =>
    hdisj ((hA_conn.isPreconnected U V hUo hVo hA_sub_UV hAU hAV).mono
      (inter_subset_inter_left _ hA_sub))
  have haux : ∀ (W₁ W₂ : Set X), IsOpen W₁ → IsOpen W₂ → Dᶜ ⊆ W₁ ∪ W₂ →
      (Dᶜ ∩ W₁).Nonempty → (Dᶜ ∩ W₂).Nonempty → A ⊆ W₁ →
      (Dᶜ ∩ (W₁ ∩ W₂)).Nonempty := by
    intro W₁ W₂ hW₁o hW₂o hsub' _ hW₂ne hAW₁
    let P₁ : Set X := W₁ ∪ B
    let P₂ : Set X := W₂ ∩ Dᶜ
    have hP₁o : IsOpen P₁ := hW₁o.union hB_open
    have hP₂o : IsOpen P₂ := hW₂o.inter hD_closed.isOpen_compl
    have hcov : (Set.univ : Set X) ⊆ P₁ ∪ P₂ := by
      intro x _
      by_cases hxD : x ∈ D
      · exact Or.inl (Or.inr (by rw [hB_eq]; exact Or.inl hxD))
      · rcases hsub' hxD with hx1 | hx2
        · exact Or.inl (Or.inl hx1)
        · exact Or.inr ⟨hx2, hxD⟩
    have hP₁ne : (Set.univ ∩ P₁).Nonempty :=
      hA_conn.nonempty.mono (fun x hx => ⟨trivial, Or.inl (hAW₁ hx)⟩)
    have hP₂ne : (Set.univ ∩ P₂).Nonempty := by
      obtain ⟨x, hxD, hx2⟩ := hW₂ne
      exact ⟨x, trivial, hx2, hxD⟩
    obtain ⟨x, _, hxP₁, hxW₂, hxDc⟩ := isPreconnected_univ P₁ P₂ hP₁o hP₂o hcov hP₁ne hP₂ne
    rcases hxP₁ with hxW₁ | hxB
    · exact ⟨x, hxDc, hxW₁, hxW₂⟩
    · rw [hB_eq] at hxB
      exact ⟨x, hxDc, hAW₁ (hxB.resolve_left hxDc), hxW₂⟩
  rcases hA_one with hAU | hAV
  · exact hdisj (haux U V hUo hVo hsub hU hV hAU)
  · obtain ⟨x, hxDc, hxV, hxU⟩ :=
      haux V U hVo hUo (by rwa [union_comm]) hV hU hAV
    exact hdisj ⟨x, hxDc, hxU, hxV⟩

instance [ConnectedSpace M] [ConnectedSpace N] : ConnectedSpace (ConnSum M N) := by
  have hr₀ := sumRadius_pos M N
  have hL_conn : IsConnected (leftOpenSet M N) :=
    isConnected_punctured (baseSpot M) (annLo_pos hr₀)
      (lt_trans (annLo_lt_annMid hr₀) (lt_trans (annMid_lt_annRim hr₀) (annRim_lt_annHi hr₀)))
      (fun z hz => sumRadius_left_fits M N (by nlinarith [annHi_pos hr₀, annHi_le_eight M N]))
      (isConnected_planeAnn hr₀)
  have hR_conn : IsConnected (rightOpenSet M N) :=
    isConnected_punctured (baseSpot N) (annLo_pos hr₀)
      (lt_trans (annLo_lt_annMid hr₀) (lt_trans (annMid_lt_annRim hr₀) (annRim_lt_annHi hr₀)))
      (fun z hz => sumRadius_right_fits M N (by nlinarith [annHi_pos hr₀, annHi_le_eight M N]))
      (isConnected_planeAnn hr₀)
  have hL_sub : ConnectedSpace ↥(leftOpenSet M N) :=
    Subtype.connectedSpace hL_conn
  have hR_sub : ConnectedSpace ↥(rightOpenSet M N) :=
    Subtype.connectedSpace hR_conn
  have hrangeL : IsConnected (range (connSumInl M N)) :=
    isConnected_range (connSumInl_isOpenEmbedding M N).continuous
  have hrangeR : IsConnected (range (connSumInr M N)) :=
    isConnected_range (connSumInr_isOpenEmbedding M N).continuous
  have hmid_ann : (annMid (sumRadius M N), (0 : ℝ)) ∈ planeAnn (sumRadius M N) := by
    change annLo (sumRadius M N) ^ 2 < radSq (annMid (sumRadius M N), 0) ∧
      radSq (annMid (sumRadius M N), 0) < annHi (sumRadius M N) ^ 2
    rw [radSq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact ⟨by nlinarith [annLo_pos hr₀, annLo_lt_annMid hr₀],
      by nlinarith [annMid_pos hr₀, annMid_lt_annRim hr₀, annRim_lt_annHi hr₀]⟩
  have hmid_glue : gluePlane (sumRadius M N) (annMid (sumRadius M N), 0) =
      (annMid (sumRadius M N), 0) := by
    have hpol : (annMid (sumRadius M N), (0 : ℝ)) = polarMap (sumRadius M N) (0, 0) := by
      simp [polarMap, rho, annMid]
    rw [hpol, gluePlane_polarMap hr₀]
    simp
  have hpt_eq : connSumBasePt M N ∈ range (connSumInr M N) := by
    refine ⟨⟨(baseSpot N).map (annMid (sumRadius M N), 0), planeAnn_map_mem_right M N hmid_ann⟩, ?_⟩
    exact ((connSumInl_eq_connSumInr_iff M N _ _).mpr
      ⟨(annMid (sumRadius M N), 0), hmid_ann, rfl, by rw [hmid_glue]⟩).symm
  have hunion : IsConnected (range (connSumInl M N) ∪ range (connSumInr M N)) :=
    isConnected_union_of_mem hrangeL hrangeR (x := connSumBasePt M N) ⟨_, rfl⟩ hpt_eq
  have hcov : range (connSumInl M N) ∪ range (connSumInr M N) = Set.univ := by
    ext s
    simp only [mem_union, mem_range, mem_univ, iff_true]
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective s
    cases a with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩
  rw [connectedSpace_iff_univ, ← hcov]
  exact hunion

/-! ### 4. Smooth manifold structure on `ConnSum M N` -/

/-- Push a chart of `M` forward into `ConnSum M N` along `connSumInl`. -/
def pushLeft (c : Chart M) : Chart (ConnSum M N) :=
  pushOpenChart (leftOpenSet M N) (isOpen_leftOpenSet M N)
    (connSumInl M N) (connSumInl_isOpenEmbedding M N) (connSumBasePt M N) c

/-- Push a chart of `N` forward into `ConnSum M N` along `connSumInr`. -/
def pushRight (d : Chart N) : Chart (ConnSum M N) :=
  pushOpenChart (rightOpenSet M N) (isOpen_rightOpenSet M N)
    (connSumInr M N) (connSumInr_isOpenEmbedding M N) (connSumBasePt M N) d

omit [T2Space N] in
lemma pushLeft_apply_mk {c : Chart M} {x : ↥(leftOpenSet M N)} (hx : x.1 ∈ c.source) :
    pushLeft M N c (connSumInl M N x) = c x.1 :=
  pushOpenChart_apply_mk hx

omit [T2Space N] in
lemma pushLeft_symm_apply {c : Chart M} {z : Plane}
    (hz : z ∈ c.target ∩ c.symm ⁻¹' leftOpenSet M N) :
    (pushLeft M N c).symm z = connSumInl M N ⟨c.symm z, hz.2⟩ :=
  pushOpenChart_symm_apply hz

omit [T2Space M] in
lemma pushRight_apply_mk {d : Chart N} {y : ↥(rightOpenSet M N)} (hy : y.1 ∈ d.source) :
    pushRight M N d (connSumInr M N y) = d y.1 :=
  pushOpenChart_apply_mk hy

omit [T2Space M] in
lemma pushRight_symm_apply {d : Chart N} {z : Plane}
    (hz : z ∈ d.target ∩ d.symm ⁻¹' rightOpenSet M N) :
    (pushRight M N d).symm z = connSumInr M N ⟨d.symm z, hz.2⟩ :=
  pushOpenChart_symm_apply hz

omit [T2Space N] in
lemma contDiffOn_pushLeft_pushLeft {c₁ c₂ : Chart M}
    (hc₁ : c₁ ∈ IsManifold.maximalAtlas I ∞ M) (hc₂ : c₂ ∈ IsManifold.maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ ((pushLeft M N c₂) ∘ (pushLeft M N c₁).symm)
      ((pushLeft M N c₁).symm ≫ₕ pushLeft M N c₂).source := by
  intro z hz
  have hz1 : z ∈ c₁.target ∩ c₁.symm ⁻¹' leftOpenSet M N := hz.1
  have hz2 : (pushLeft M N c₁).symm z ∈ (pushLeft M N c₂).source := hz.2
  rw [pushLeft_symm_apply M N hz1] at hz2
  obtain ⟨x, hxsrc, hxeq⟩ := hz2
  have hxe : x = ⟨c₁.symm z, hz1.2⟩ := connSumInl_injective M N hxeq
  have hmem2 : c₁.symm z ∈ c₂.source := by simpa [hxe] using hxsrc
  have hcd : ContDiffAt ℝ ∞ (c₂ ∘ c₁.symm) z :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hc₂ hmem2).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hc₁ hz1.1))
  refine (hcd.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds
      (((pushLeft M N c₁).symm ≫ₕ pushLeft M N c₂).open_source.mem_nhds hz)] with w hw
    have hw1 : w ∈ c₁.target ∩ c₁.symm ⁻¹' leftOpenSet M N := hw.1
    have hw2 : (pushLeft M N c₁).symm w ∈ (pushLeft M N c₂).source := hw.2
    simp only [Function.comp_apply]
    rw [pushLeft_symm_apply M N hw1] at hw2 ⊢
    obtain ⟨x', hx'src, hx'eq⟩ := hw2
    have hx'e : x' = ⟨c₁.symm w, hw1.2⟩ := connSumInl_injective M N hx'eq
    have hmem2' : c₁.symm w ∈ c₂.source := by simpa [hx'e] using hx'src
    exact pushLeft_apply_mk M N (x := ⟨c₁.symm w, hw1.2⟩) hmem2'
  · change pushLeft M N c₂ ((pushLeft M N c₁).symm z) = c₂ (c₁.symm z)
    rw [pushLeft_symm_apply M N hz1]
    exact pushLeft_apply_mk M N (x := ⟨c₁.symm z, hz1.2⟩) hmem2

omit [T2Space M] in
lemma contDiffOn_pushRight_pushRight {d₁ d₂ : Chart N}
    (hd₁ : d₁ ∈ IsManifold.maximalAtlas I ∞ N) (hd₂ : d₂ ∈ IsManifold.maximalAtlas I ∞ N) :
    ContDiffOn ℝ ∞ ((pushRight M N d₂) ∘ (pushRight M N d₁).symm)
      ((pushRight M N d₁).symm ≫ₕ pushRight M N d₂).source := by
  intro z hz
  have hz1 : z ∈ d₁.target ∩ d₁.symm ⁻¹' rightOpenSet M N := hz.1
  have hz2 : (pushRight M N d₁).symm z ∈ (pushRight M N d₂).source := hz.2
  rw [pushRight_symm_apply M N hz1] at hz2
  obtain ⟨y, hysrc, hyeq⟩ := hz2
  have hye : y = ⟨d₁.symm z, hz1.2⟩ := connSumInr_injective M N hyeq
  have hmem2 : d₁.symm z ∈ d₂.source := by simpa [hye] using hysrc
  have hcd : ContDiffAt ℝ ∞ (d₂ ∘ d₁.symm) z :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hd₂ hmem2).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hd₁ hz1.1))
  refine (hcd.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds
      (((pushRight M N d₁).symm ≫ₕ pushRight M N d₂).open_source.mem_nhds hz)] with w hw
    have hw1 : w ∈ d₁.target ∩ d₁.symm ⁻¹' rightOpenSet M N := hw.1
    have hw2 : (pushRight M N d₁).symm w ∈ (pushRight M N d₂).source := hw.2
    simp only [Function.comp_apply]
    rw [pushRight_symm_apply M N hw1] at hw2 ⊢
    obtain ⟨y', hy'src, hy'eq⟩ := hw2
    have hy'e : y' = ⟨d₁.symm w, hw1.2⟩ := connSumInr_injective M N hy'eq
    have hmem2' : d₁.symm w ∈ d₂.source := by simpa [hy'e] using hy'src
    exact pushRight_apply_mk M N (y := ⟨d₁.symm w, hw1.2⟩) hmem2'
  · change pushRight M N d₂ ((pushRight M N d₁).symm z) = d₂ (d₁.symm z)
    rw [pushRight_symm_apply M N hz1]
    exact pushRight_apply_mk M N (y := ⟨d₁.symm z, hz1.2⟩) hmem2

lemma contDiffOn_pushLeft_pushRight {c : Chart M} {d : Chart N}
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M) (hd : d ∈ IsManifold.maximalAtlas I ∞ N) :
    ContDiffOn ℝ ∞ ((pushRight M N d) ∘ (pushLeft M N c).symm)
      ((pushLeft M N c).symm ≫ₕ pushRight M N d).source := by
  have hr₀ := sumRadius_pos M N
  intro z hz
  have hz1 : z ∈ c.target ∩ c.symm ⁻¹' leftOpenSet M N := hz.1
  have hz2 : (pushLeft M N c).symm z ∈ (pushRight M N d).source := hz.2
  rw [pushLeft_symm_apply M N hz1] at hz2
  obtain ⟨y, hysrc, hyeq⟩ := hz2
  obtain ⟨u, hu_ann, hx_eq, hy_eq⟩ := (connSumInl_eq_connSumInr_iff M N _ y).mp hyeq.symm
  change c.symm z = (baseSpot M).map u at hx_eq
  have hgu_ann := gluePlane_mem_planeAnn hr₀ hu_ann
  have hcx_src : c.symm z ∈ (baseSpot M).chart.source := by
    rw [hx_eq]; exact (baseSpot M).map_mem_source (planeAnn_fits_left M N hu_ann)
  have hcx_coords : (baseSpot M).coords (c.symm z) = u := by
    rw [hx_eq]; exact (baseSpot M).coords_map (planeAnn_fits_left M N hu_ann)
  have h1 : ContDiffAt ℝ ∞ (fun w : Plane => (baseSpot M).coords (c.symm w)) z :=
    contMDiffAt_iff_contDiffAt.mp
      (((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp z
        ((contMDiffAt_of_mem_maximalAtlas (baseSpot M).smooth hcx_src).comp z
          (contMDiffAt_symm_of_mem_maximalAtlas hc hz1.1)))
  have h2 : ContDiffAt ℝ ∞ (gluePlane (sumRadius M N)) ((baseSpot M).coords (c.symm z)) :=
    (gluePlane_contDiffOn hr₀).contDiffAt
      ((isOpen_Ioi.preimage radSq_contDiff.continuous).mem_nhds
        (by rw [hcx_coords]; exact radSq_pos_of_mem_planeAnn hr₀ hu_ann))
  have h3 : ContDiffAt ℝ ∞ (fun w : Plane => d ((baseSpot N).map w))
      (gluePlane (sumRadius M N) ((baseSpot M).coords (c.symm z))) := by
    have htgt : (baseSpot N).center + gluePlane (sumRadius M N) ((baseSpot M).coords (c.symm z)) ∈
        (baseSpot N).chart.target := by
      rw [hcx_coords]; exact planeAnn_fits_right M N hgu_ann
    have hsrc : (baseSpot N).map (gluePlane (sumRadius M N) ((baseSpot M).coords (c.symm z))) ∈
        d.source := by
      rw [hcx_coords, ← hy_eq]; exact hysrc
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hd hsrc).comp _
        ((contMDiffAt_symm_of_mem_maximalAtlas (baseSpot N).smooth htgt).comp _
          ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt)))
  have h21 : ContDiffAt ℝ ∞
      (fun w : Plane => gluePlane (sumRadius M N) ((baseSpot M).coords (c.symm w))) z :=
    ContDiffAt.comp (g := gluePlane (sumRadius M N))
      (f := fun w : Plane => (baseSpot M).coords (c.symm w)) z h2 h1
  have hcomp : ContDiffAt ℝ ∞
      (fun w : Plane => d ((baseSpot N).map (gluePlane (sumRadius M N) ((baseSpot M).coords (c.symm w))))) z :=
    ContDiffAt.comp (g := fun w : Plane => d ((baseSpot N).map w))
      (f := fun w : Plane => gluePlane (sumRadius M N) ((baseSpot M).coords (c.symm w))) z h3 h21
  have heq_on : ∀ w ∈ ((pushLeft M N c).symm ≫ₕ pushRight M N d).source,
      pushRight M N d ((pushLeft M N c).symm w) =
        d ((baseSpot N).map (gluePlane (sumRadius M N) ((baseSpot M).coords (c.symm w)))) := by
    intro w hw
    have hw1 : w ∈ c.target ∩ c.symm ⁻¹' leftOpenSet M N := hw.1
    have hw2 : (pushLeft M N c).symm w ∈ (pushRight M N d).source := hw.2
    rw [pushLeft_symm_apply M N hw1] at hw2 ⊢
    obtain ⟨y', hy'src, hy'eq⟩ := hw2
    obtain ⟨u', hu'_ann, hx'_eq, hy'_eq⟩ := (connSumInl_eq_connSumInr_iff M N _ y').mp hy'eq.symm
    change c.symm w = (baseSpot M).map u' at hx'_eq
    rw [← hy'eq, pushRight_apply_mk M N hy'src, hy'_eq, hx'_eq,
      (baseSpot M).coords_map (planeAnn_fits_left M N hu'_ann)]
  refine (hcomp.contDiffWithinAt).congr_of_eventuallyEq ?_ (heq_on z hz)
  filter_upwards [nhdsWithin_le_nhds
    (((pushLeft M N c).symm ≫ₕ pushRight M N d).open_source.mem_nhds hz)] with w hw
  exact heq_on w hw

lemma contDiffOn_pushRight_pushLeft {d : Chart N} {c : Chart M}
    (hd : d ∈ IsManifold.maximalAtlas I ∞ N) (hc : c ∈ IsManifold.maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ ((pushLeft M N c) ∘ (pushRight M N d).symm)
      ((pushRight M N d).symm ≫ₕ pushLeft M N c).source := by
  have hr₀ := sumRadius_pos M N
  intro z hz
  have hz1 : z ∈ d.target ∩ d.symm ⁻¹' rightOpenSet M N := hz.1
  have hz2 : (pushRight M N d).symm z ∈ (pushLeft M N c).source := hz.2
  rw [pushRight_symm_apply M N hz1] at hz2
  obtain ⟨x, hxsrc, hxeq⟩ := hz2
  obtain ⟨u, hu_ann, hx_eq, hy_eq⟩ := (connSumInl_eq_connSumInr_iff M N x _).mp hxeq
  change d.symm z = (baseSpot N).map (gluePlane (sumRadius M N) u) at hy_eq
  have hgu_ann := gluePlane_mem_planeAnn hr₀ hu_ann
  have hdz_src : d.symm z ∈ (baseSpot N).chart.source := by
    rw [hy_eq]; exact (baseSpot N).map_mem_source (planeAnn_fits_right M N hgu_ann)
  have hdz_coords : (baseSpot N).coords (d.symm z) = gluePlane (sumRadius M N) u := by
    rw [hy_eq]; exact (baseSpot N).coords_map (planeAnn_fits_right M N hgu_ann)
  have h1 : ContDiffAt ℝ ∞ (fun w : Plane => (baseSpot N).coords (d.symm w)) z :=
    contMDiffAt_iff_contDiffAt.mp
      (((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp z
        ((contMDiffAt_of_mem_maximalAtlas (baseSpot N).smooth hdz_src).comp z
          (contMDiffAt_symm_of_mem_maximalAtlas hd hz1.1)))
  have h2 : ContDiffAt ℝ ∞ (gluePlane (sumRadius M N)) ((baseSpot N).coords (d.symm z)) :=
    (gluePlane_contDiffOn hr₀).contDiffAt
      ((isOpen_Ioi.preimage radSq_contDiff.continuous).mem_nhds
        (by rw [hdz_coords]; exact radSq_pos_of_mem_planeAnn hr₀ hgu_ann))
  have h3 : ContDiffAt ℝ ∞ (fun w : Plane => c ((baseSpot M).map w))
      (gluePlane (sumRadius M N) ((baseSpot N).coords (d.symm z))) := by
    have hgu_inv : gluePlane (sumRadius M N) ((baseSpot N).coords (d.symm z)) = u := by
      rw [hdz_coords, gluePlane_invol hr₀ (radSq_pos_of_mem_planeAnn hr₀ hu_ann)]
    have htgt : (baseSpot M).center + gluePlane (sumRadius M N) ((baseSpot N).coords (d.symm z)) ∈
        (baseSpot M).chart.target := by
      rw [hgu_inv]; exact planeAnn_fits_left M N hu_ann
    have hsrc : (baseSpot M).map (gluePlane (sumRadius M N) ((baseSpot N).coords (d.symm z))) ∈
        c.source := by
      rw [hgu_inv, ← hx_eq]; exact hxsrc
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hc hsrc).comp _
        ((contMDiffAt_symm_of_mem_maximalAtlas (baseSpot M).smooth htgt).comp _
          ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt)))
  have h21 : ContDiffAt ℝ ∞
      (fun w : Plane => gluePlane (sumRadius M N) ((baseSpot N).coords (d.symm w))) z :=
    ContDiffAt.comp (g := gluePlane (sumRadius M N))
      (f := fun w : Plane => (baseSpot N).coords (d.symm w)) z h2 h1
  have hcomp : ContDiffAt ℝ ∞
      (fun w : Plane => c ((baseSpot M).map (gluePlane (sumRadius M N) ((baseSpot N).coords (d.symm w))))) z :=
    ContDiffAt.comp (g := fun w : Plane => c ((baseSpot M).map w))
      (f := fun w : Plane => gluePlane (sumRadius M N) ((baseSpot N).coords (d.symm w))) z h3 h21
  have heq_on : ∀ w ∈ ((pushRight M N d).symm ≫ₕ pushLeft M N c).source,
      pushLeft M N c ((pushRight M N d).symm w) =
        c ((baseSpot M).map (gluePlane (sumRadius M N) ((baseSpot N).coords (d.symm w)))) := by
    intro w hw
    have hw1 : w ∈ d.target ∩ d.symm ⁻¹' rightOpenSet M N := hw.1
    have hw2 : (pushRight M N d).symm w ∈ (pushLeft M N c).source := hw.2
    rw [pushRight_symm_apply M N hw1] at hw2 ⊢
    obtain ⟨x', hx'src, hx'eq⟩ := hw2
    obtain ⟨u', hu'_ann, hx'_eq, hy'_eq⟩ := (connSumInl_eq_connSumInr_iff M N x' _).mp hx'eq
    change d.symm w = (baseSpot N).map (gluePlane (sumRadius M N) u') at hy'_eq
    have hgu'_ann := gluePlane_mem_planeAnn hr₀ hu'_ann
    rw [← hx'eq, pushLeft_apply_mk M N hx'src, hx'_eq, hy'_eq,
      (baseSpot N).coords_map (planeAnn_fits_right M N hgu'_ann),
      gluePlane_invol hr₀ (radSq_pos_of_mem_planeAnn hr₀ hu'_ann)]
  refine (hcomp.contDiffWithinAt).congr_of_eventuallyEq ?_ (heq_on z hz)
  filter_upwards [nhdsWithin_le_nhds
    (((pushRight M N d).symm ≫ₕ pushLeft M N c).open_source.mem_nhds hz)] with w hw
  exact heq_on w hw

section ConnSumManifold
open Classical

def connSumChartAt (s : ConnSum M N) : Chart (ConnSum M N) :=
  if hs : s ∈ range (connSumInl M N) then
    pushLeft M N (chartAt Plane (Classical.choose hs).1)
  else
    have hsR : s ∈ range (connSumInr M N) := by
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective s
      cases a with
      | inl x => exact absurd ⟨x, rfl⟩ hs
      | inr y => exact ⟨y, rfl⟩
    pushRight M N (chartAt Plane (Classical.choose hsR).1)

instance : ChartedSpace Plane (ConnSum M N) where
  atlas := {e | (∃ c ∈ atlas Plane M, e = pushLeft M N c) ∨
                (∃ d ∈ atlas Plane N, e = pushRight M N d)}
  chartAt := connSumChartAt M N
  mem_chart_source s := by
    unfold connSumChartAt
    by_cases hs : s ∈ range (connSumInl M N)
    · simp only [hs, ↓reduceDIte]
      exact ⟨Classical.choose hs, mem_chart_source Plane _, Classical.choose_spec hs⟩
    · simp only [hs, ↓reduceDIte]
      have hsR : s ∈ range (connSumInr M N) := by
        obtain ⟨a, rfl⟩ := Quotient.mk_surjective s
        cases a with
        | inl x => exact absurd ⟨x, rfl⟩ hs
        | inr y => exact ⟨y, rfl⟩
      exact ⟨Classical.choose hsR, mem_chart_source Plane _, Classical.choose_spec hsR⟩
  chart_mem_atlas s := by
    unfold connSumChartAt
    by_cases hs : s ∈ range (connSumInl M N)
    · simp only [hs, ↓reduceDIte]; exact Or.inl ⟨chartAt Plane _, chart_mem_atlas Plane _, rfl⟩
    · simp only [hs, ↓reduceDIte]; exact Or.inr ⟨chartAt Plane _, chart_mem_atlas Plane _, rfl⟩

instance : IsManifold I ∞ (ConnSum M N) := by
  refine isManifold_of_contDiffOn I ∞ (ConnSum M N) ?_
  intro e₁ e₂ he₁ he₂
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id_eq, range_id,
    inter_univ, Function.comp_id, Function.id_comp]
  rcases he₁ with ⟨c₁, hc₁, rfl⟩ | ⟨d₁, hd₁, rfl⟩ <;>
  rcases he₂ with ⟨c₂, hc₂, rfl⟩ | ⟨d₂, hd₂, rfl⟩
  · exact contDiffOn_pushLeft_pushLeft M N (IsManifold.subset_maximalAtlas hc₁)
      (IsManifold.subset_maximalAtlas hc₂)
  · exact contDiffOn_pushLeft_pushRight M N (IsManifold.subset_maximalAtlas hc₁)
      (IsManifold.subset_maximalAtlas hd₂)
  · exact contDiffOn_pushRight_pushLeft M N (IsManifold.subset_maximalAtlas hd₁)
      (IsManifold.subset_maximalAtlas hc₂)
  · exact contDiffOn_pushRight_pushRight M N (IsManifold.subset_maximalAtlas hd₁)
      (IsManifold.subset_maximalAtlas hd₂)

lemma pushLeft_mem_maximalAtlas {c : Chart M} (hc : c ∈ IsManifold.maximalAtlas I ∞ M) :
    pushLeft M N c ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) := by
  apply mem_maximalAtlas_of_contDiffOn
  · rintro e (⟨c₁, hc₁, rfl⟩ | ⟨d₁, hd₁, rfl⟩)
    · exact contDiffOn_pushLeft_pushLeft M N (IsManifold.subset_maximalAtlas hc₁) hc
    · exact contDiffOn_pushRight_pushLeft M N (IsManifold.subset_maximalAtlas hd₁) hc
  · rintro e (⟨c₁, hc₁, rfl⟩ | ⟨d₁, hd₁, rfl⟩)
    · exact contDiffOn_pushLeft_pushLeft M N hc (IsManifold.subset_maximalAtlas hc₁)
    · exact contDiffOn_pushLeft_pushRight M N hc (IsManifold.subset_maximalAtlas hd₁)

lemma pushRight_mem_maximalAtlas {d : Chart N} (hd : d ∈ IsManifold.maximalAtlas I ∞ N) :
    pushRight M N d ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) := by
  apply mem_maximalAtlas_of_contDiffOn
  · rintro e (⟨c₁, hc₁, rfl⟩ | ⟨d₁, hd₁, rfl⟩)
    · exact contDiffOn_pushLeft_pushRight M N (IsManifold.subset_maximalAtlas hc₁) hd
    · exact contDiffOn_pushRight_pushRight M N (IsManifold.subset_maximalAtlas hd₁) hd
  · rintro e (⟨c₁, hc₁, rfl⟩ | ⟨d₁, hd₁, rfl⟩)
    · exact contDiffOn_pushRight_pushLeft M N hd (IsManifold.subset_maximalAtlas hc₁)
    · exact contDiffOn_pushRight_pushRight M N hd (IsManifold.subset_maximalAtlas hd₁)

end ConnSumManifold

/-! ### 5. Cylinder charts, `HasFlip (ConnSum M N)`, and `SumCharts M N (ConnSum M N)` -/

/-- Point of the connected sum cylinder at polar coordinates `z = (u, θ)` with `u ∈ (-3/2, 3/2)`. -/
def cylPt {z : Plane} (hu : z.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) : ConnSum M N :=
  connSumInl M N ⟨(baseSpot M).map (polarMap (sumRadius M N) z),
    planeAnn_map_mem_left M N (polarMap_mem_planeAnn (sumRadius_pos M N) hu)⟩

omit [T2Space M] [T2Space N] in
lemma cylPt_eq_inr {z : Plane} (hu : z.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    cylPt M N hu = connSumInr M N ⟨(baseSpot N).map (polarMap (sumRadius M N) (-z.1, z.2)),
      planeAnn_map_mem_right M N
        (polarMap_mem_planeAnn (sumRadius_pos M N) ⟨by linarith [hu.2], by linarith [hu.1]⟩)⟩ := by
  rw [cylPt, connSumInl_eq_connSumInr_iff]
  exact ⟨polarMap (sumRadius M N) z, polarMap_mem_planeAnn (sumRadius_pos M N) hu,
    rfl, by rw [gluePlane_polarMap (sumRadius_pos M N)]⟩

/-- Smooth polar cylinder chart around `z₀ : Plane`. -/
def cylChart (z₀ : Plane) : Chart (ConnSum M N) :=
  let e := polarLocalDiffeo (sumRadius_pos M N) z₀
  let trans : OpenPartialHomeomorph Plane Plane :=
    (Homeomorph.addRight (-(baseSpot M).center)).toOpenPartialHomeomorph
  ((pushLeft M N (baseSpot M).chart).trans trans).trans e.symm

lemma cylChart_mem_maximalAtlas (z₀ : Plane) :
    cylChart M N z₀ ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) := by
  let e := polarLocalDiffeo (sumRadius_pos M N) z₀
  have he_symm_cd : ContDiffOn ℝ ∞ e.symm e.target :=
    polarLocalDiffeo_symm_contDiffOn (sumRadius_pos M N) z₀
  have he_cd : ContDiffOn ℝ ∞ e e.source := (polarMap_contDiff (sumRadius M N)).contDiffOn
  have hleft_ma : pushLeft M N (baseSpot M).chart ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) :=
    pushLeft_mem_maximalAtlas M N (baseSpot M).smooth
  let trans : OpenPartialHomeomorph Plane Plane :=
    (Homeomorph.addRight (-(baseSpot M).center)).toOpenPartialHomeomorph
  have htrans_cd : ContDiff ℝ ∞ trans := contDiff_id.add contDiff_const
  have htrans_symm_cd : ContDiff ℝ ∞ trans.symm := contDiff_id.add contDiff_const
  apply mem_maximalAtlas_of_contDiffOn
  · intro c hc z hz
    have hc_ma : c ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) := IsManifold.subset_maximalAtlas hc
    have hz1 : z ∈ c.target := hz.1
    have hz2 : c.symm z ∈ (cylChart M N z₀).source := hz.2
    have hmem_pl : c.symm z ∈ (pushLeft M N (baseSpot M).chart).source := hz2.1.1
    have hmem_e : trans ((pushLeft M N (baseSpot M).chart) (c.symm z)) ∈ e.target := hz2.2
    have hcd1 : ContDiffAt ℝ ∞ ((pushLeft M N (baseSpot M).chart) ∘ c.symm) z :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas hleft_ma hmem_pl).comp z
          (contMDiffAt_symm_of_mem_maximalAtlas hc_ma hz1))
    have hcd2 : ContDiffAt ℝ ∞ (fun w => trans ((pushLeft M N (baseSpot M).chart) (c.symm w))) z :=
      htrans_cd.contDiffAt.comp z hcd1
    have hcd3 : ContDiffAt ℝ ∞ e.symm (trans ((pushLeft M N (baseSpot M).chart) (c.symm z))) :=
      he_symm_cd.contDiffAt (e.open_target.mem_nhds hmem_e)
    exact (hcd3.comp z hcd2).contDiffWithinAt
  · intro c hc z hz
    have hc_ma : c ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) := IsManifold.subset_maximalAtlas hc
    have hz1 : z ∈ (cylChart M N z₀).target := hz.1
    have hz2 : (cylChart M N z₀).symm z ∈ c.source := hz.2
    have hmem_e : z ∈ e.source := hz1.1
    have hmem_pl : trans.symm (e z) ∈ (pushLeft M N (baseSpot M).chart).target := hz1.2.2
    have hcd1 : ContDiffAt ℝ ∞ (fun w => trans.symm (e w)) z :=
      htrans_symm_cd.contDiffAt.comp z (he_cd.contDiffAt (e.open_source.mem_nhds hmem_e))
    have hcd2 : ContDiffAt ℝ ∞ (c ∘ (pushLeft M N (baseSpot M).chart).symm) (trans.symm (e z)) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas hc_ma hz2).comp (trans.symm (e z))
          (contMDiffAt_symm_of_mem_maximalAtlas hleft_ma hmem_pl))
    exact (hcd2.comp z hcd1).contDiffWithinAt

omit [T2Space N] in
lemma cylPt_mem_cylChart_source {z₀ : Plane} (hu₀ : z₀.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    cylPt M N hu₀ ∈ (cylChart M N z₀).source := by
  have hr₀ := sumRadius_pos M N
  have hp_ann : polarMap (sumRadius M N) z₀ ∈ planeAnn (sumRadius M N) :=
    polarMap_mem_planeAnn hr₀ hu₀
  have hfits := planeAnn_fits_left M N hp_ann
  have hsrc : (baseSpot M).map (polarMap (sumRadius M N) z₀) ∈ (baseSpot M).chart.source :=
    (baseSpot M).map_mem_source hfits
  refine ⟨⟨⟨⟨(baseSpot M).map (polarMap (sumRadius M N) z₀), planeAnn_map_mem_left M N hp_ann⟩,
    hsrc, rfl⟩, trivial⟩, ?_⟩
  change pushLeft M N (baseSpot M).chart (cylPt M N hu₀) + -(baseSpot M).center ∈
    (polarLocalDiffeo hr₀ z₀).target
  rw [cylPt, pushLeft_apply_mk M N hsrc, ← sub_eq_add_neg]
  change (baseSpot M).coords ((baseSpot M).map (polarMap (sumRadius M N) z₀)) ∈ _
  rw [(baseSpot M).coords_map hfits]
  exact (polarLocalDiffeo hr₀ z₀).map_source (mem_polarLocalDiffeo_source hr₀ hu₀)

omit [T2Space N] in
lemma cylChart_apply_cylPt {z₀ : Plane} (hu₀ : z₀.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    cylChart M N z₀ (cylPt M N hu₀) = z₀ := by
  have hr₀ := sumRadius_pos M N
  have hp_ann : polarMap (sumRadius M N) z₀ ∈ planeAnn (sumRadius M N) :=
    polarMap_mem_planeAnn hr₀ hu₀
  have hfits := planeAnn_fits_left M N hp_ann
  have hsrc : (baseSpot M).map (polarMap (sumRadius M N) z₀) ∈ (baseSpot M).chart.source :=
    (baseSpot M).map_mem_source hfits
  change (polarLocalDiffeo hr₀ z₀).symm
    (pushLeft M N (baseSpot M).chart (cylPt M N hu₀) + -(baseSpot M).center) = z₀
  rw [cylPt, pushLeft_apply_mk M N hsrc, ← sub_eq_add_neg]
  change (polarLocalDiffeo hr₀ z₀).symm
    ((baseSpot M).coords ((baseSpot M).map (polarMap (sumRadius M N) z₀))) = z₀
  rw [(baseSpot M).coords_map hfits]
  exact (polarLocalDiffeo hr₀ z₀).left_inv (mem_polarLocalDiffeo_source hr₀ hu₀)

omit [T2Space N] in
lemma mem_cylChart_target {z₀ : Plane} (hu₀ : z₀.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    z₀ ∈ (cylChart M N z₀).target := by
  have h := (cylChart M N z₀).map_source (cylPt_mem_cylChart_source M N hu₀)
  rwa [cylChart_apply_cylPt M N hu₀] at h

omit [T2Space N] in
lemma cylChart_symm_eq_cylPt (z₀ : Plane) {z : Plane} (hz : z ∈ (cylChart M N z₀).target) :
    ∃ hu : z.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2), (cylChart M N z₀).symm z = cylPt M N hu := by
  have hu : z.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := hz.1.2
  refine ⟨hu, ?_⟩
  have hp_ann : polarMap (sumRadius M N) z ∈ planeAnn (sumRadius M N) :=
    polarMap_mem_planeAnn (sumRadius_pos M N) hu
  have hfits := planeAnn_fits_left M N hp_ann
  have hmem : (baseSpot M).center + polarMap (sumRadius M N) z ∈
      (baseSpot M).chart.target ∩ (baseSpot M).chart.symm ⁻¹' leftOpenSet M N :=
    ⟨hfits, planeAnn_map_mem_left M N hp_ann⟩
  have hsymm_eq : (cylChart M N z₀).symm z =
      (pushLeft M N (baseSpot M).chart).symm
        ((Homeomorph.addRight (-(baseSpot M).center)).symm (polarMap (sumRadius M N) z)) := rfl
  have htrans_eq : (Homeomorph.addRight (-(baseSpot M).center)).symm (polarMap (sumRadius M N) z) =
      (baseSpot M).center + polarMap (sumRadius M N) z := by
    simp [Homeomorph.addRight, add_comm]
  rw [hsymm_eq, htrans_eq, pushLeft_symm_apply M N hmem]
  rfl

def negFstHomeo : OpenPartialHomeomorph Plane Plane :=
  (Homeomorph.mk
    ⟨fun z : Plane => (-z.1, z.2), fun z : Plane => (-z.1, z.2),
     fun z => by ext <;> simp, fun z => by ext <;> simp⟩
    (by fun_prop) (by fun_prop)).toOpenPartialHomeomorph

/-- Reversed cylinder chart `(u, θ) ↦ (-u, θ)` composed with `cylChart`, used on the `N`-collar. -/
def revCylChart (z₀ : Plane) : Chart (ConnSum M N) :=
  (cylChart M N (-z₀.1, z₀.2)).trans negFstHomeo

lemma revCylChart_mem_maximalAtlas (z₀ : Plane) :
    revCylChart M N z₀ ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) := by
  have hma := cylChart_mem_maximalAtlas M N (-z₀.1, z₀.2)
  have hcd_neg : ContDiff ℝ ∞ (fun z : Plane => (-z.1, z.2)) :=
    (contDiff_fst.neg).prodMk contDiff_snd
  apply mem_maximalAtlas_of_contDiffOn
  · intro c hc z hz
    have hc_ma : c ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) := IsManifold.subset_maximalAtlas hc
    have hcd1 : ContDiffAt ℝ ∞ ((cylChart M N (-z₀.1, z₀.2)) ∘ c.symm) z :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas hma hz.2.1).comp z
          (contMDiffAt_symm_of_mem_maximalAtlas hc_ma hz.1))
    exact (hcd_neg.contDiffAt.comp z hcd1).contDiffWithinAt
  · intro c hc z hz
    have hc_ma : c ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) := IsManifold.subset_maximalAtlas hc
    have hcd1 : ContDiffAt ℝ ∞ (c ∘ (cylChart M N (-z₀.1, z₀.2)).symm) (-z.1, z.2) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas hc_ma hz.2).comp (-z.1, z.2)
          (contMDiffAt_symm_of_mem_maximalAtlas hma hz.1.2))
    exact (hcd1.comp z hcd_neg.contDiffAt).contDiffWithinAt

omit [T2Space N] in
lemma cylPt_mem_revCylChart_source {z₀ : Plane} (hu₀ : z₀.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    cylPt M N (z := (-z₀.1, z₀.2)) ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩ ∈
      (revCylChart M N z₀).source :=
  ⟨cylPt_mem_cylChart_source M N (z₀ := (-z₀.1, z₀.2)) ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩,
    trivial⟩

omit [T2Space N] in
lemma revCylChart_apply_cylPt {z₀ : Plane} (hu₀ : z₀.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    revCylChart M N z₀
      (cylPt M N (z := (-z₀.1, z₀.2)) ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩) = z₀ := by
  let hneg : (-z₀.1, z₀.2).1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩
  change (-(cylChart M N (-z₀.1, z₀.2) (cylPt M N hneg)).1,
    (cylChart M N (-z₀.1, z₀.2) (cylPt M N hneg)).2) = z₀
  rw [cylChart_apply_cylPt M N hneg]
  ext <;> simp

omit [T2Space N] in
lemma mem_revCylChart_target {z₀ : Plane} (hu₀ : z₀.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    z₀ ∈ (revCylChart M N z₀).target := by
  have h := (revCylChart M N z₀).map_source (cylPt_mem_revCylChart_source M N hu₀)
  rwa [revCylChart_apply_cylPt M N hu₀] at h

omit [T2Space N] in
lemma revCylChart_symm_eq_cylPt (z₀ : Plane) {z : Plane} (hz : z ∈ (revCylChart M N z₀).target) :
    ∃ hu : (-z.1, z.2).1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2),
      (revCylChart M N z₀).symm z = cylPt M N hu := by
  have hz' : (-z.1, z.2) ∈ (cylChart M N (-z₀.1, z₀.2)).target := hz.2
  exact cylChart_symm_eq_cylPt M N (-z₀.1, z₀.2) hz'

/-- Orientation-reversing self-diffeomorphism of `ConnSum M N` constructed by gluing
disk-aligned reflections on `M` and `N`. -/
instance [ConnectedSpace M] [ConnectedSpace N] [HasFlip M] [HasFlip N] :
    HasFlip (ConnSum M N) := by
  have hr₀ := sumRadius_pos M N
  have haM : 0 < annHi (sumRadius M N) := annHi_pos hr₀
  have haR : annHi (sumRadius M N) < 4 * sumRadius M N := by rw [annHi_eq]; linarith
  have h2RM : ∀ z : Plane, radSq z ≤ (2 * (4 * sumRadius M N)) ^ 2 →
      (baseSpot M).center + z ∈ (baseSpot M).chart.target := fun z hz =>
    sumRadius_left_fits M N (by ring_nf at hz ⊢; exact hz)
  have h2RN : ∀ z : Plane, radSq z ≤ (2 * (4 * sumRadius M N)) ^ 2 →
      (baseSpot N).center + z ∈ (baseSpot N).chart.target := fun z hz =>
    sumRadius_right_fits M N (by ring_nf at hz ⊢; exact hz)
  obtain ⟨τM, hτM⟩ := exists_flip_on_disk (baseSpot M) haM haR h2RM
  obtain ⟨τN, hτN⟩ := exists_flip_on_disk (baseSpot N) haM haR h2RN
  have hτM_inv : ∀ z : Plane, radSq z ≤ annHi (sumRadius M N) ^ 2 →
      τM.symm ((baseSpot M).map z) = (baseSpot M).map (z.1, -z.2) := fun z hz => by
    have h1 := hτM (z.1, -z.2) (by rwa [radSq_flip])
    simp only [neg_neg] at h1
    rw [← h1, τM.symm_apply_apply]
  have hτN_inv : ∀ z : Plane, radSq z ≤ annHi (sumRadius M N) ^ 2 →
      τN.symm ((baseSpot N).map z) = (baseSpot N).map (z.1, -z.2) := fun z hz => by
    have h1 := hτN (z.1, -z.2) (by rwa [radSq_flip])
    simp only [neg_neg] at h1
    rw [← h1, τN.symm_apply_apply]
  have hτM_open : ∀ x : ↥(leftOpenSet M N), τM x.1 ∈ leftOpenSet M N := by
    intro x ⟨z, hz, hzx⟩
    change radSq z ≤ annLo (sumRadius M N) ^ 2 at hz
    have hz_hi : radSq z ≤ annHi (sumRadius M N) ^ 2 := by
      nlinarith [annLo_pos hr₀, annLo_lt_annMid hr₀, annMid_lt_annRim hr₀, annRim_lt_annHi hr₀]
    have h1 : x.1 = τM.symm ((baseSpot M).map z) := by
      rw [hzx, τM.symm_apply_apply]
    rw [hτM_inv z hz_hi] at h1
    exact x.2 ⟨(z.1, -z.2), by change radSq (z.1, -z.2) ≤ _; rwa [radSq_flip], h1.symm⟩
  have hτM_inv_open : ∀ x : ↥(leftOpenSet M N), τM.symm x.1 ∈ leftOpenSet M N := by
    intro x ⟨z, hz, hzx⟩
    change radSq z ≤ annLo (sumRadius M N) ^ 2 at hz
    have hz_hi : radSq z ≤ annHi (sumRadius M N) ^ 2 := by
      nlinarith [annLo_pos hr₀, annLo_lt_annMid hr₀, annMid_lt_annRim hr₀, annRim_lt_annHi hr₀]
    have h1 : x.1 = τM ((baseSpot M).map z) := by
      rw [hzx, τM.apply_symm_apply]
    rw [hτM z hz_hi] at h1
    exact x.2 ⟨(z.1, -z.2), by change radSq (z.1, -z.2) ≤ _; rwa [radSq_flip], h1.symm⟩
  have hτN_open : ∀ y : ↥(rightOpenSet M N), τN y.1 ∈ rightOpenSet M N := by
    intro y ⟨z, hz, hzy⟩
    change radSq z ≤ annLo (sumRadius M N) ^ 2 at hz
    have hz_hi : radSq z ≤ annHi (sumRadius M N) ^ 2 := by
      nlinarith [annLo_pos hr₀, annLo_lt_annMid hr₀, annMid_lt_annRim hr₀, annRim_lt_annHi hr₀]
    have h1 : y.1 = τN.symm ((baseSpot N).map z) := by
      rw [hzy, τN.symm_apply_apply]
    rw [hτN_inv z hz_hi] at h1
    exact y.2 ⟨(z.1, -z.2), by change radSq (z.1, -z.2) ≤ _; rwa [radSq_flip], h1.symm⟩
  have hτN_inv_open : ∀ y : ↥(rightOpenSet M N), τN.symm y.1 ∈ rightOpenSet M N := by
    intro y ⟨z, hz, hzy⟩
    change radSq z ≤ annLo (sumRadius M N) ^ 2 at hz
    have hz_hi : radSq z ≤ annHi (sumRadius M N) ^ 2 := by
      nlinarith [annLo_pos hr₀, annLo_lt_annMid hr₀, annMid_lt_annRim hr₀, annRim_lt_annHi hr₀]
    have h1 : y.1 = τN ((baseSpot N).map z) := by
      rw [hzy, τN.apply_symm_apply]
    rw [hτN z hz_hi] at h1
    exact y.2 ⟨(z.1, -z.2), by change radSq (z.1, -z.2) ≤ _; rwa [radSq_flip], h1.symm⟩
  let fSum : ↥(leftOpenSet M N) ⊕ ↥(rightOpenSet M N) → ConnSum M N :=
    Sum.elim (fun x => connSumInl M N ⟨τM x.1, hτM_open x⟩)
             (fun y => connSumInr M N ⟨τN y.1, hτN_open y⟩)
  let gSum : ↥(leftOpenSet M N) ⊕ ↥(rightOpenSet M N) → ConnSum M N :=
    Sum.elim (fun x => connSumInl M N ⟨τM.symm x.1, hτM_inv_open x⟩)
             (fun y => connSumInr M N ⟨τN.symm y.1, hτN_inv_open y⟩)
  have hf_pair : ∀ (x : ↥(leftOpenSet M N)) (y : ↥(rightOpenSet M N)),
      connSumRel M N (.inl x) (.inr y) →
      connSumInl M N ⟨τM x.1, hτM_open x⟩ = connSumInr M N ⟨τN y.1, hτN_open y⟩ := by
    rintro x y ⟨z, hz, hx, hy⟩
    have hgz := gluePlane_mem_planeAnn hr₀ hz
    rw [connSumInl_eq_connSumInr_iff]
    refine ⟨(z.1, -z.2), ?_, ?_, ?_⟩
    · change annLo (sumRadius M N) ^ 2 < radSq (z.1, -z.2) ∧
        radSq (z.1, -z.2) < annHi (sumRadius M N) ^ 2
      rw [radSq_flip]; exact hz
    · change τM x.1 = _; rw [hx, hτM z hz.2.le]
    · change τN y.1 = _; rw [hy, hτN _ hgz.2.le, gluePlane_flip]
  have hg_pair : ∀ (x : ↥(leftOpenSet M N)) (y : ↥(rightOpenSet M N)),
      connSumRel M N (.inl x) (.inr y) →
      connSumInl M N ⟨τM.symm x.1, hτM_inv_open x⟩ = connSumInr M N ⟨τN.symm y.1, hτN_inv_open y⟩ := by
    rintro x y ⟨z, hz, hx, hy⟩
    have hgz := gluePlane_mem_planeAnn hr₀ hz
    rw [connSumInl_eq_connSumInr_iff]
    refine ⟨(z.1, -z.2), ?_, ?_, ?_⟩
    · change annLo (sumRadius M N) ^ 2 < radSq (z.1, -z.2) ∧
        radSq (z.1, -z.2) < annHi (sumRadius M N) ^ 2
      rw [radSq_flip]; exact hz
    · change τM.symm x.1 = _; rw [hx, hτM_inv z hz.2.le]
    · change τN.symm y.1 = _; rw [hy, hτN_inv _ hgz.2.le, gluePlane_flip]
  let f : ConnSum M N → ConnSum M N := Quotient.lift fSum (by
    intro a b hab
    cases a <;> cases b
    · change _ = _ at hab; rw [hab]
    · exact hf_pair _ _ hab
    · exact (hf_pair _ _ hab).symm
    · change _ = _ at hab; rw [hab])
  let g : ConnSum M N → ConnSum M N := Quotient.lift gSum (by
    intro a b hab
    cases a <;> cases b
    · change _ = _ at hab; rw [hab]
    · exact hg_pair _ _ hab
    · exact (hg_pair _ _ hab).symm
    · change _ = _ at hab; rw [hab])
  have hf_cont : Continuous f := by
    refine continuous_quot_lift _ (Continuous.sumElim ?_ ?_)
    · exact (connSumInl_isOpenEmbedding M N).continuous.comp
        ((τM.continuous_toFun.comp continuous_subtypeVal).subtype_mk _)
    · exact (connSumInr_isOpenEmbedding M N).continuous.comp
        ((τN.continuous_toFun.comp continuous_subtypeVal).subtype_mk _)
  have hg_cont : Continuous g := by
    refine continuous_quot_lift _ (Continuous.sumElim ?_ ?_)
    · exact (connSumInl_isOpenEmbedding M N).continuous.comp
        ((τM.continuous_invFun.comp continuous_subtypeVal).subtype_mk _)
    · exact (connSumInr_isOpenEmbedding M N).continuous.comp
        ((τN.continuous_invFun.comp continuous_subtypeVal).subtype_mk _)
  have hgf : ∀ s, g (f s) = s := fun s =>
    Quotient.inductionOn s fun a => by
      cases a with
      | inl x =>
        change connSumInl M N ⟨τM.symm (τM x.1), _⟩ = connSumInl M N x
        congr 1; exact Subtype.ext (τM.symm_apply_apply x.1)
      | inr y =>
        change connSumInr M N ⟨τN.symm (τN y.1), _⟩ = connSumInr M N y
        congr 1; exact Subtype.ext (τN.symm_apply_apply y.1)
  have hfg : ∀ s, f (g s) = s := fun s =>
    Quotient.inductionOn s fun a => by
      cases a with
      | inl x =>
        change connSumInl M N ⟨τM (τM.symm x.1), _⟩ = connSumInl M N x
        congr 1; exact Subtype.ext (τM.apply_symm_apply x.1)
      | inr y =>
        change connSumInr M N ⟨τN (τN.symm y.1), _⟩ = connSumInr M N y
        congr 1; exact Subtype.ext (τN.apply_symm_apply y.1)
  have hsmooth : ∀ (F : ConnSum M N → ConnSum M N) (hFcont : Continuous F)
      (φM : SmoothDiffeo M M) (φN : SmoothDiffeo N N)
      (hL : ∀ x : ↥(leftOpenSet M N), ∃ h : φM x.1 ∈ leftOpenSet M N,
        F (connSumInl M N x) = connSumInl M N ⟨φM x.1, h⟩)
      (hR : ∀ y : ↥(rightOpenSet M N), ∃ h : φN y.1 ∈ rightOpenSet M N,
        F (connSumInr M N y) = connSumInr M N ⟨φN y.1, h⟩),
      ContMDiff I I ∞ F := by
    intro F hFcont φM φN hL hR s
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective s
    cases a with
    | inl x =>
      obtain ⟨hxF, hFeq⟩ := hL x
      let c₁ := pushLeft M N (chartAt Plane x.1)
      let c₂ := pushLeft M N (chartAt Plane (φM x.1))
      have hc₁ : c₁ ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) :=
        pushLeft_mem_maximalAtlas M N (IsManifold.subset_maximalAtlas (chart_mem_atlas Plane x.1))
      have hc₂ : c₂ ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) :=
        pushLeft_mem_maximalAtlas M N (IsManifold.subset_maximalAtlas (chart_mem_atlas Plane (φM x.1)))
      have hx1 : connSumInl M N x ∈ c₁.source := ⟨x, mem_chart_source Plane x.1, rfl⟩
      have hx2 : F (connSumInl M N x) ∈ c₂.source := by
        rw [hFeq]; exact ⟨⟨φM x.1, hxF⟩, mem_chart_source Plane (φM x.1), rfl⟩
      have hcd : ContDiffAt ℝ ∞ ((chartAt Plane (φM x.1)) ∘ φM ∘ (chartAt Plane x.1).symm)
          ((chartAt Plane x.1) x.1) := by
        have hm1 : ContMDiffAt I I ∞ (chartAt Plane x.1).symm ((chartAt Plane x.1) x.1) :=
          contMDiffAt_symm_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas (chart_mem_atlas Plane x.1))
            ((chartAt Plane x.1).map_source (mem_chart_source Plane x.1))
        have hm2 : ContMDiffAt I I ∞ (φM ∘ (chartAt Plane x.1).symm) ((chartAt Plane x.1) x.1) :=
          (φM.smooth_toFun _).comp _ hm1
        have hsrc' : φM ((chartAt Plane x.1).symm ((chartAt Plane x.1) x.1)) ∈
            (chartAt Plane (φM x.1)).source := by
          rw [(chartAt Plane x.1).left_inv (mem_chart_source Plane x.1)]
          exact mem_chart_source Plane (φM x.1)
        have hm3 : ContMDiffAt I I ∞ ((chartAt Plane (φM x.1)) ∘ φM ∘ (chartAt Plane x.1).symm)
            ((chartAt Plane x.1) x.1) :=
          (contMDiffAt_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas (chart_mem_atlas Plane (φM x.1))) hsrc').comp
            ((chartAt Plane x.1) x.1) hm2
        exact contMDiffAt_iff_contDiffAt.mp hm3
      have hcd' : ContDiffAt ℝ ∞ (c₂ ∘ F ∘ c₁.symm) (c₁ (connSumInl M N x)) := by
        rw [pushLeft_apply_mk M N (mem_chart_source Plane x.1)]
        refine hcd.congr_of_eventuallyEq ?_
        have hmem_z : (chartAt Plane x.1) x.1 ∈ c₁.target ∧
            φM ((chartAt Plane x.1).symm ((chartAt Plane x.1) x.1)) ∈ (chartAt Plane (φM x.1)).source := by
          refine ⟨⟨(chartAt Plane x.1).map_source (mem_chart_source Plane x.1),
            by change (chartAt Plane x.1).symm ((chartAt Plane x.1) x.1) ∈ leftOpenSet M N
               rw [(chartAt Plane x.1).left_inv (mem_chart_source Plane x.1)]; exact x.2⟩,
            by rw [(chartAt Plane x.1).left_inv (mem_chart_source Plane x.1)]; exact mem_chart_source Plane _⟩
        filter_upwards [c₁.open_target.mem_nhds hmem_z.1,
          ((chartAt Plane x.1).symm.continuousAt hmem_z.1.1).tendsto.eventually
            (((chartAt Plane (φM x.1)).open_source.preimage φM.continuous_toFun).mem_nhds hmem_z.2)]
          with z hz1 hz2
        simp only [Function.comp_apply]
        rw [pushLeft_symm_apply M N hz1]
        obtain ⟨hzF, hFz⟩ := hL ⟨(chartAt Plane x.1).symm z, hz1.2⟩
        rw [hFz, pushLeft_apply_mk M N hz2]
      have hmd1 : ContMDiffAt I I ∞ (c₂ ∘ F ∘ c₁.symm) (c₁ (connSumInl M N x)) :=
        contMDiffAt_iff_contDiffAt.mpr hcd'
      have hmd2 : ContMDiffAt I I ∞ (c₂.symm ∘ (c₂ ∘ F ∘ c₁.symm) ∘ c₁) (connSumInl M N x) := by
        have h1 := hmd1.comp (connSumInl M N x) (contMDiffAt_of_mem_maximalAtlas hc₁ hx1)
        have h2 : ContMDiffAt I I ∞ c₂.symm (((c₂ ∘ F ∘ c₁.symm) ∘ c₁) (connSumInl M N x)) :=
          contMDiffAt_symm_of_mem_maximalAtlas hc₂ (by
            simpa [Function.comp_apply, c₁.left_inv hx1] using c₂.map_source hx2)
        exact h2.comp (connSumInl M N x) h1
      refine hmd2.congr_of_eventuallyEq ?_
      filter_upwards [c₁.open_source.mem_nhds hx1,
        hFcont.continuousAt.eventually (c₂.open_source.mem_nhds hx2)] with s' hs'1 hs'2
      simp only [Function.comp_apply, c₁.left_inv hs'1, c₂.left_inv hs'2]
    | inr y =>
      obtain ⟨hyF, hFeq⟩ := hR y
      let c₁ := pushRight M N (chartAt Plane y.1)
      let c₂ := pushRight M N (chartAt Plane (φN y.1))
      have hc₁ : c₁ ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) :=
        pushRight_mem_maximalAtlas M N (IsManifold.subset_maximalAtlas (chart_mem_atlas Plane y.1))
      have hc₂ : c₂ ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) :=
        pushRight_mem_maximalAtlas M N (IsManifold.subset_maximalAtlas (chart_mem_atlas Plane (φN y.1)))
      have hy1 : connSumInr M N y ∈ c₁.source := ⟨y, mem_chart_source Plane y.1, rfl⟩
      have hy2 : F (connSumInr M N y) ∈ c₂.source := by
        rw [hFeq]; exact ⟨⟨φN y.1, hyF⟩, mem_chart_source Plane (φN y.1), rfl⟩
      have hcd : ContDiffAt ℝ ∞ ((chartAt Plane (φN y.1)) ∘ φN ∘ (chartAt Plane y.1).symm)
          ((chartAt Plane y.1) y.1) := by
        have hm1 : ContMDiffAt I I ∞ (chartAt Plane y.1).symm ((chartAt Plane y.1) y.1) :=
          contMDiffAt_symm_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas (chart_mem_atlas Plane y.1))
            ((chartAt Plane y.1).map_source (mem_chart_source Plane y.1))
        have hm2 : ContMDiffAt I I ∞ (φN ∘ (chartAt Plane y.1).symm) ((chartAt Plane y.1) y.1) :=
          (φN.smooth_toFun _).comp _ hm1
        have hsrc' : φN ((chartAt Plane y.1).symm ((chartAt Plane y.1) y.1)) ∈
            (chartAt Plane (φN y.1)).source := by
          rw [(chartAt Plane y.1).left_inv (mem_chart_source Plane y.1)]
          exact mem_chart_source Plane (φN y.1)
        have hm3 : ContMDiffAt I I ∞ ((chartAt Plane (φN y.1)) ∘ φN ∘ (chartAt Plane y.1).symm)
            ((chartAt Plane y.1) y.1) :=
          (contMDiffAt_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas (chart_mem_atlas Plane (φN y.1))) hsrc').comp
            ((chartAt Plane y.1) y.1) hm2
        exact contMDiffAt_iff_contDiffAt.mp hm3
      have hcd' : ContDiffAt ℝ ∞ (c₂ ∘ F ∘ c₁.symm) (c₁ (connSumInr M N y)) := by
        rw [pushRight_apply_mk M N (mem_chart_source Plane y.1)]
        refine hcd.congr_of_eventuallyEq ?_
        have hmem_z : (chartAt Plane y.1) y.1 ∈ c₁.target ∧
            φN ((chartAt Plane y.1).symm ((chartAt Plane y.1) y.1)) ∈ (chartAt Plane (φN y.1)).source := by
          refine ⟨⟨(chartAt Plane y.1).map_source (mem_chart_source Plane y.1),
            by change (chartAt Plane y.1).symm ((chartAt Plane y.1) y.1) ∈ rightOpenSet M N
               rw [(chartAt Plane y.1).left_inv (mem_chart_source Plane y.1)]; exact y.2⟩,
            by rw [(chartAt Plane y.1).left_inv (mem_chart_source Plane y.1)]; exact mem_chart_source Plane _⟩
        filter_upwards [c₁.open_target.mem_nhds hmem_z.1,
          ((chartAt Plane y.1).symm.continuousAt hmem_z.1.1).tendsto.eventually
            (((chartAt Plane (φN y.1)).open_source.preimage φN.continuous_toFun).mem_nhds hmem_z.2)]
          with z hz1 hz2
        simp only [Function.comp_apply]
        rw [pushRight_symm_apply M N hz1]
        obtain ⟨hzF, hFz⟩ := hR ⟨(chartAt Plane y.1).symm z, hz1.2⟩
        rw [hFz, pushRight_apply_mk M N hz2]
      have hmd1 : ContMDiffAt I I ∞ (c₂ ∘ F ∘ c₁.symm) (c₁ (connSumInr M N y)) :=
        contMDiffAt_iff_contDiffAt.mpr hcd'
      have hmd2 : ContMDiffAt I I ∞ (c₂.symm ∘ (c₂ ∘ F ∘ c₁.symm) ∘ c₁) (connSumInr M N y) := by
        have h1 := hmd1.comp (connSumInr M N y) (contMDiffAt_of_mem_maximalAtlas hc₁ hy1)
        have h2 : ContMDiffAt I I ∞ c₂.symm (((c₂ ∘ F ∘ c₁.symm) ∘ c₁) (connSumInr M N y)) :=
          contMDiffAt_symm_of_mem_maximalAtlas hc₂ (by
            simpa [Function.comp_apply, c₁.left_inv hy1] using c₂.map_source hy2)
        exact h2.comp (connSumInr M N y) h1
      refine hmd2.congr_of_eventuallyEq ?_
      filter_upwards [c₁.open_source.mem_nhds hy1,
        hFcont.continuousAt.eventually (c₂.open_source.mem_nhds hy2)] with s' hs'1 hs'2
      simp only [Function.comp_apply, c₁.left_inv hs'1, c₂.left_inv hs'2]
  let τ : SmoothDiffeo (ConnSum M N) (ConnSum M N) :=
    { toEquiv := ⟨f, g, hgf, hfg⟩
      smooth_toFun := hsmooth f hf_cont τM τN (fun x => ⟨hτM_open x, rfl⟩) (fun y => ⟨hτN_open y, rfl⟩)
      smooth_invFun := hsmooth g hg_cont τM.symm τN.symm
        (fun x => ⟨hτM_inv_open x, rfl⟩) (fun y => ⟨hτN_inv_open y, rfl⟩) }
  have h0_mem : ((0 : ℝ), (0 : ℝ)).1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := by norm_num
  let p_cyl : Spot (ConnSum M N) :=
    { chart := cylChart M N (0, 0)
      smooth := cylChart_mem_maximalAtlas M N (0, 0)
      center := (0, 0)
      inside := mem_cylChart_target M N h0_mem }
  refine ⟨⟨τ, p_cyl, ?_⟩⟩
  have hflip_tend : Tendsto (fun z : Plane => (z.1, -z.2)) (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    have hc : Continuous (fun z : Plane => (z.1, -z.2)) := by fun_prop
    have h0 : ((0 : Plane).1, -(0 : Plane).2) = (0 : Plane) := by ext <;> simp
    have ht := (hc.continuousAt (x := (0 : Plane))).tendsto
    rwa [h0] at ht
  have htgt1 : ∀ᶠ z in 𝓝 (0 : Plane), z ∈ (cylChart M N (0, 0)).target :=
    (cylChart M N (0, 0)).open_target.mem_nhds p_cyl.inside
  have htgt2 : ∀ᶠ z in 𝓝 (0 : Plane), (z.1, -z.2) ∈ (cylChart M N (0, 0)).target :=
    hflip_tend.eventually htgt1
  filter_upwards [htgt1, htgt2] with z hz1 hz2
  obtain ⟨hu1, hsymm1⟩ := cylChart_symm_eq_cylPt M N (0, 0) hz1
  obtain ⟨hu2, hsymm2⟩ := cylChart_symm_eq_cylPt M N (0, 0) hz2
  change f ((cylChart M N (0, 0)).symm ((0 : Plane) + z)) =
    (cylChart M N (0, 0)).symm ((0 : Plane) + (z.1, -z.2))
  simp only [zero_add]
  rw [hsymm1, hsymm2]
  change connSumInl M N ⟨τM ((baseSpot M).map (polarMap (sumRadius M N) z)), _⟩ = cylPt M N hu2
  have hrad : radSq (polarMap (sumRadius M N) z) ≤ annHi (sumRadius M N) ^ 2 :=
    (polarMap_mem_planeAnn hr₀ hu1).2.le
  congr 1
  apply Subtype.ext
  change τM ((baseSpot M).map (polarMap (sumRadius M N) z)) =
    (baseSpot M).map (polarMap (sumRadius M N) (z.1, -z.2))
  rw [hτM _ hrad]
  congr 1
  ext <;> simp [polarMap, Real.cos_neg, Real.sin_neg]

/-- The concrete smooth connected sum `ConnSum M N` satisfies `SumCharts M N (ConnSum M N)`
whenever `M` and `N` are connected Hausdorff smooth surfaces with `HasFlip`. -/
theorem connSum_sumCharts [ConnectedSpace M] [ConnectedSpace N] [HasFlip M] [HasFlip N] :
    SumCharts M N (ConnSum M N) := by
  intro p q
  have hr₀ := sumRadius_pos M N
  obtain ⟨φM, hφM⟩ := spot_match (baseSpot M) p
  obtain ⟨φN, hφN⟩ := spot_match (baseSpot N) q
  obtain ⟨Rp, hRp_pos, hRp⟩ := p.exists_disk_radius
  obtain ⟨Rq, hRq_pos, hRq⟩ := q.exists_disk_radius
  obtain ⟨rM, hrM_pos, hrM⟩ := Metric.eventually_nhds_iff.mp hφM
  obtain ⟨rN, hrN_pos, hrN⟩ := Metric.eventually_nhds_iff.mp hφN
  let ε : ℝ := min (min (rM / 4) (rN / 4)) (min (min (Rp / 4) (Rq / 4)) (sumRadius M N))
  have hεpos : 0 < ε :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) hr₀)
  refine Filter.Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hεpos] with δ hδ
  have hδpos : 0 < δ := hδ.1
  have hδε : δ < ε := hδ.2
  have hδ_le_r₀ : δ ≤ sumRadius M N := le_trans hδε.le (le_trans (min_le_right _ _) (min_le_right _ _))
  set c : ℝ := δ / sumRadius M N
  have hc0 : 0 < c := div_pos hδpos hr₀
  have hc1 : c ≤ 1 := (div_le_one hr₀).mpr hδ_le_r₀
  have haM : 0 < annHi (sumRadius M N) := annHi_pos hr₀
  have haR : annHi (sumRadius M N) < 4 * sumRadius M N := by rw [annHi_eq]; linarith
  let σ : SmoothDiffeo Plane Plane := radialScaleDiffeo haM haR hc0 hc1
  have hsupp : ∀ z : Plane, ((8 * sumRadius M N) / 2) ^ 2 ≤ radSq z → σ z = z := fun z hz => by
    have hz' : (4 * sumRadius M N) ^ 2 ≤ radSq z := by ring_nf at hz ⊢; exact hz
    exact radialScaleDiffeo_out haM haR hc0 hc1 hz'
  let SM : SmoothDiffeo M M :=
    extendDiffeoToManifold (baseSpot M) (by positivity : 0 < 8 * sumRadius M N)
      (fun _ hz => sumRadius_left_fits M N hz) σ hsupp
  let SN : SmoothDiffeo N N :=
    extendDiffeoToManifold (baseSpot N) (by positivity : 0 < 8 * sumRadius M N)
      (fun _ hz => sumRadius_right_fits M N hz) σ hsupp
  let ΦM : SmoothDiffeo M M := SM.trans φM
  let ΦN : SmoothDiffeo N N := SN.trans φN
  have hΦM_polar : ∀ u ∈ Ioo (3 / 4 : ℝ) (3 / 2), ∀ θ : ℝ,
      ΦM ((baseSpot M).map (polarMap (sumRadius M N) (u, θ))) = p.map (point δ u θ) := by
    intro u hu θ
    have hpol : polarMap (sumRadius M N) (u, θ) = point (sumRadius M N) u θ :=
      polarMap_eq_point hu.1.le
    have hrad : radSq (polarMap (sumRadius M N) (u, θ)) ≤ annHi (sumRadius M N) ^ 2 :=
      (polarMap_mem_planeAnn hr₀ ⟨by linarith [hu.1], hu.2⟩).2.le
    have hrad8 : radSq (polarMap (sumRadius M N) (u, θ)) < (8 * sumRadius M N) ^ 2 := by
      nlinarith [annHi_pos hr₀, annHi_eq (sumRadius M N)]
    have hS : SM ((baseSpot M).map (polarMap (sumRadius M N) (u, θ))) =
        (baseSpot M).map (c • polarMap (sumRadius M N) (u, θ)) := by
      rw [extendDiffeoToManifold_map _ _ _ σ hsupp hrad8, radialScaleDiffeo_in haM haR hc0 hc1 hrad]
    have hscale : c • polarMap (sumRadius M N) (u, θ) = point δ u θ := by
      rw [hpol]
      ext <;> simp only [point, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        (dsimp only [c]; field_simp [hr₀.ne'])
    have hdist : dist (point δ u θ) 0 < rM := by
      rw [dist_zero_right]
      have hrad_pt : radSq (point δ u θ) ≤ (3 * δ) ^ 2 := by
        rw [← polarMap_eq_point hu.1.le, polarMap_radSq]
        have h1 : rho δ u = 2 * δ * u := by unfold rho; rw [rho0_ge_three_quarters hu.1.le]; ring
        rw [h1]
        have h2u : 0 ≤ 2 * δ * u := by nlinarith [hu.1]
        have h3 : 2 * δ * u ≤ 3 * δ := by nlinarith [hu.2]
        nlinarith
      have hnorm := norm_le_of_radSq_le (by positivity : (0 : ℝ) ≤ 3 * δ) hrad_pt
      have hεM : ε ≤ rM / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    simp only [ΦM, SmoothDiffeo.trans_apply, hS, hscale]
    exact hrM hdist
  have hΦN_polar : ∀ u ∈ Ioo (3 / 4 : ℝ) (3 / 2), ∀ θ : ℝ,
      ΦN ((baseSpot N).map (polarMap (sumRadius M N) (u, θ))) = q.map (point δ u θ) := by
    intro u hu θ
    have hpol : polarMap (sumRadius M N) (u, θ) = point (sumRadius M N) u θ :=
      polarMap_eq_point hu.1.le
    have hrad : radSq (polarMap (sumRadius M N) (u, θ)) ≤ annHi (sumRadius M N) ^ 2 :=
      (polarMap_mem_planeAnn hr₀ ⟨by linarith [hu.1], hu.2⟩).2.le
    have hrad8 : radSq (polarMap (sumRadius M N) (u, θ)) < (8 * sumRadius M N) ^ 2 := by
      nlinarith [annHi_pos hr₀, annHi_eq (sumRadius M N)]
    have hS : SN ((baseSpot N).map (polarMap (sumRadius M N) (u, θ))) =
        (baseSpot N).map (c • polarMap (sumRadius M N) (u, θ)) := by
      rw [extendDiffeoToManifold_map _ _ _ σ hsupp hrad8, radialScaleDiffeo_in haM haR hc0 hc1 hrad]
    have hscale : c • polarMap (sumRadius M N) (u, θ) = point δ u θ := by
      rw [hpol]
      ext <;> simp only [point, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        (dsimp only [c]; field_simp [hr₀.ne'])
    have hdist : dist (point δ u θ) 0 < rN := by
      rw [dist_zero_right]
      have hrad_pt : radSq (point δ u θ) ≤ (3 * δ) ^ 2 := by
        rw [← polarMap_eq_point hu.1.le, polarMap_radSq]
        have h1 : rho δ u = 2 * δ * u := by unfold rho; rw [rho0_ge_three_quarters hu.1.le]; ring
        rw [h1]
        have h2u : 0 ≤ 2 * δ * u := by nlinarith [hu.1]
        have h3 : 2 * δ * u ≤ 3 * δ := by nlinarith [hu.2]
        nlinarith
      have hnorm := norm_le_of_radSq_le (by positivity : (0 : ℝ) ≤ 3 * δ) hrad_pt
      have hεN : ε ≤ rN / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    simp only [ΦN, SmoothDiffeo.trans_apply, hS, hscale]
    exact hrN hdist
  open Classical in
  let sideL : ↥(leftOpenSet M N) → Piece M ⊕ Piece N := fun x =>
    if x.1 ∈ (baseSpot M).chart.source ∧ radSq ((baseSpot M).coords x.1) ≤ annRim (sumRadius M N) ^ 2 then
      let w := (baseSpot M).coords x.1
      let u := rho0Inv (Real.sqrt (radSq w) / sumRadius M N)
      let θ := planeAngle w
      if 0 ≤ u then .inl (.inr (circ (u, θ)))
      else if -1 ≤ u then .inr (.inr (circ (-u, θ)))
      else .inr (.inl (ΦN ((baseSpot N).map (gluePlane (sumRadius M N) w))))
    else .inl (.inl (ΦM x.1))
  open Classical in
  let sideR : ↥(rightOpenSet M N) → Piece M ⊕ Piece N := fun y =>
    if y.1 ∈ (baseSpot N).chart.source ∧ radSq ((baseSpot N).coords y.1) ≤ annRim (sumRadius M N) ^ 2 then
      let w := (baseSpot N).coords y.1
      let v := rho0Inv (Real.sqrt (radSq w) / sumRadius M N)
      let θ := planeAngle w
      if 0 < v then .inr (.inr (circ (v, θ)))
      else if -1 ≤ v then .inl (.inr (circ (-v, θ)))
      else .inl (.inl (ΦM ((baseSpot M).map (gluePlane (sumRadius M N) w))))
    else .inr (.inl (ΦN y.1))
  let side : ConnSum M N → Piece M ⊕ Piece N :=
    Quotient.lift (Sum.elim sideL sideR) (by
      intro a b hab
      have hpair : ∀ (x : ↥(leftOpenSet M N)) (y : ↥(rightOpenSet M N)),
          (∃ z ∈ planeAnn (sumRadius M N),
            x.1 = (baseSpot M).map z ∧ y.1 = (baseSpot N).map (gluePlane (sumRadius M N) z)) →
          sideL x = sideR y := by
        rintro x y ⟨w, hw_ann, hx_eq, hy_eq⟩
        have hgw_ann := gluePlane_mem_planeAnn hr₀ hw_ann
        have hw_pos := radSq_pos_of_mem_planeAnn hr₀ hw_ann
        have hx_src : x.1 ∈ (baseSpot M).chart.source := by
          rw [hx_eq]; exact (baseSpot M).map_mem_source (planeAnn_fits_left M N hw_ann)
        have hy_src : y.1 ∈ (baseSpot N).chart.source := by
          rw [hy_eq]; exact (baseSpot N).map_mem_source (planeAnn_fits_right M N hgw_ann)
        have hx_c : (baseSpot M).coords x.1 = w := by
          rw [hx_eq]; exact (baseSpot M).coords_map (planeAnn_fits_left M N hw_ann)
        have hy_c : (baseSpot N).coords y.1 = gluePlane (sumRadius M N) w := by
          rw [hy_eq]; exact (baseSpot N).coords_map (planeAnn_fits_right M N hgw_ann)
        set u := rho0Inv (Real.sqrt (radSq w) / sumRadius M N)
        have hu_eq : rho0 u = Real.sqrt (radSq w) / sumRadius M N :=
          rho0_rho0Inv (div_pos (Real.sqrt_pos.mpr hw_pos) hr₀)
        have hrad_w : radSq w = (sumRadius M N * rho0 u) ^ 2 := by
          have h1 : Real.sqrt (radSq w) = sumRadius M N * rho0 u := by
            rw [hu_eq, mul_div_cancel₀ _ hr₀.ne']
          rw [← Real.sq_sqrt hw_pos.le, h1]
        have hv_eq : rho0Inv (Real.sqrt (radSq (gluePlane (sumRadius M N) w)) / sumRadius M N) = -u := by
          rw [gluePlane_sqrt_radSq hr₀ hw_pos, mul_div_cancel_left₀ _ hr₀.ne', ← hu_eq,
            invRad0_rho0, rho0Inv_rho0]
        have hrad_gw : radSq (gluePlane (sumRadius M N) w) = (sumRadius M N * rho0 (-u)) ^ 2 := by
          rw [gluePlane_radSq hr₀ hw_pos, ← hu_eq, invRad0_rho0]
        have hang : planeAngle (gluePlane (sumRadius M N) w) = planeAngle w :=
          planeAngle_gluePlane hr₀ hw_pos
        have hle_iff_L : radSq w ≤ annRim (sumRadius M N) ^ 2 ↔ u ≤ 1 := by
          rw [hrad_w]; unfold annRim
          constructor
          · intro h
            have h1 : sumRadius M N * rho0 u ≤ sumRadius M N * rho0 1 := by
              nlinarith [mul_pos hr₀ (rho0_pos u), mul_pos hr₀ (rho0_pos 1)]
            exact rho0_strictMono.le_iff_le.mp (le_of_mul_le_mul_left h1 hr₀)
          · intro h
            have h1 : sumRadius M N * rho0 u ≤ sumRadius M N * rho0 1 :=
              mul_le_mul_of_nonneg_left (rho0_strictMono.monotone h) hr₀.le
            nlinarith [mul_pos hr₀ (rho0_pos u), mul_pos hr₀ (rho0_pos 1)]
        have hle_iff_R : radSq (gluePlane (sumRadius M N) w) ≤ annRim (sumRadius M N) ^ 2 ↔ -1 ≤ u := by
          rw [hrad_gw]; unfold annRim
          constructor
          · intro h
            have h1 : sumRadius M N * rho0 (-u) ≤ sumRadius M N * rho0 1 := by
              nlinarith [mul_pos hr₀ (rho0_pos (-u)), mul_pos hr₀ (rho0_pos 1)]
            have h2 := rho0_strictMono.le_iff_le.mp (le_of_mul_le_mul_left h1 hr₀)
            linarith
          · intro h
            have h1 : sumRadius M N * rho0 (-u) ≤ sumRadius M N * rho0 1 :=
              mul_le_mul_of_nonneg_left (rho0_strictMono.monotone (by linarith)) hr₀.le
            nlinarith [mul_pos hr₀ (rho0_pos (-u)), mul_pos hr₀ (rho0_pos 1)]
        simp only [sideL, sideR, hx_src, hy_src, hx_c, hy_c, true_and, hv_eq, hang,
          gluePlane_invol hr₀ hw_pos]
        by_cases hu1 : u ≤ 1
        · have hL_in : radSq w ≤ annRim (sumRadius M N) ^ 2 := hle_iff_L.mpr hu1
          simp only [hL_in, ↓reduceIte]
          by_cases hu0 : 0 ≤ u
          · have hR_in : radSq (gluePlane (sumRadius M N) w) ≤ annRim (sumRadius M N) ^ 2 :=
              hle_iff_R.mpr (by linarith)
            have hu0' : 0 ≤ rho0Inv (Real.sqrt (radSq w) / sumRadius M N) := hu0
            have hv_notpos : ¬ (0 < -u) := by linarith
            have hv_ge : -1 ≤ -u := by linarith
            simp only [hu0', hR_in, hv_notpos, hv_ge, ↓reduceIte, neg_neg]
            rfl
          · push Not at hu0
            have hu0' : ¬ (0 ≤ rho0Inv (Real.sqrt (radSq w) / sumRadius M N)) := not_le.mpr hu0
            by_cases hu_m1 : -1 ≤ u
            · have hR_in : radSq (gluePlane (sumRadius M N) w) ≤ annRim (sumRadius M N) ^ 2 :=
                hle_iff_R.mpr hu_m1
              have hum1' : -1 ≤ rho0Inv (Real.sqrt (radSq w) / sumRadius M N) := hu_m1
              have hv_pos : 0 < -u := by linarith
              simp only [hu0', hum1', hR_in, hv_pos, ↓reduceIte]
              rfl
            · push Not at hu_m1
              have hum1' : ¬ (-1 ≤ rho0Inv (Real.sqrt (radSq w) / sumRadius M N)) := not_le.mpr hu_m1
              have hR_out : ¬ (radSq (gluePlane (sumRadius M N) w) ≤ annRim (sumRadius M N) ^ 2) :=
                fun h => not_le.mpr hu_m1 (hle_iff_R.mp h)
              simp only [hu0', hum1', hR_out, ↓reduceIte, hy_eq]
        · push Not at hu1
          have hL_out : ¬ (radSq w ≤ annRim (sumRadius M N) ^ 2) :=
            fun h => not_le.mpr hu1 (hle_iff_L.mp h)
          have hR_in : radSq (gluePlane (sumRadius M N) w) ≤ annRim (sumRadius M N) ^ 2 :=
            hle_iff_R.mpr (by linarith)
          have hv_notpos : ¬ (0 < -u) := by linarith
          have hv_notge : ¬ (-1 ≤ -u) := by linarith
          simp only [hL_out, hR_in, hv_notpos, hv_notge, ↓reduceIte, hx_eq]
      cases a <;> cases b
      · change _ = _ at hab; rw [hab]
      · exact hpair _ _ hab
      · exact (hpair _ _ hab).symm
      · change _ = _ at hab; rw [hab])
  -- Helper evaluation of `side` on `cylPt`
  have hside_cyl : ∀ (z : Plane) (hu : z.1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)),
      (1 < z.1 → side (cylPt M N hu) = .inl (.inl (p.map (point δ z.1 z.2)))) ∧
      (0 ≤ z.1 → z.1 ≤ 1 → side (cylPt M N hu) = .inl (.inr (circ z))) ∧
      (-1 ≤ z.1 → z.1 < 0 → side (cylPt M N hu) = .inr (.inr (circ (-z.1, z.2)))) ∧
      (z.1 < -1 → side (cylPt M N hu) = .inr (.inl (q.map (point δ (-z.1) z.2)))) := by
    intro z hu
    have hpol_ann := polarMap_mem_planeAnn hr₀ hu
    have hfits := planeAnn_fits_left M N hpol_ann
    have hsrc : (baseSpot M).map (polarMap (sumRadius M N) z) ∈ (baseSpot M).chart.source :=
      (baseSpot M).map_mem_source hfits
    have hcoords : (baseSpot M).coords ((baseSpot M).map (polarMap (sumRadius M N) z)) =
        polarMap (sumRadius M N) z := (baseSpot M).coords_map hfits
    have hu_inv : rho0Inv (Real.sqrt (radSq (polarMap (sumRadius M N) z)) / sumRadius M N) = z.1 := by
      rw [polarMap_sqrt_radSq hr₀ z]
      unfold rho
      rw [mul_div_cancel_left₀ _ hr₀.ne', rho0Inv_rho0]
    have hcirc_eq : circ (z.1, planeAngle (polarMap (sumRadius M N) z)) = circ z :=
      circ_planeAngle_polar z.1 (rho (sumRadius M N) z.1) z.2 (rho_pos hr₀ _)
    have hcirc_neg : circ (-z.1, planeAngle (polarMap (sumRadius M N) z)) = circ (-z.1, z.2) :=
      circ_planeAngle_polar (-z.1) (rho (sumRadius M N) z.1) z.2 (rho_pos hr₀ _)
    have hrad_iff : radSq (polarMap (sumRadius M N) z) ≤ annRim (sumRadius M N) ^ 2 ↔ z.1 ≤ 1 := by
      rw [polarMap_radSq]; unfold rho annRim
      constructor
      · intro h
        have h1 : sumRadius M N * rho0 z.1 ≤ sumRadius M N * rho0 1 := by
          nlinarith [mul_pos hr₀ (rho0_pos z.1), mul_pos hr₀ (rho0_pos 1)]
        exact rho0_strictMono.le_iff_le.mp (le_of_mul_le_mul_left h1 hr₀)
      · intro h
        have h1 : sumRadius M N * rho0 z.1 ≤ sumRadius M N * rho0 1 :=
          mul_le_mul_of_nonneg_left (rho0_strictMono.monotone h) hr₀.le
        nlinarith [mul_pos hr₀ (rho0_pos z.1), mul_pos hr₀ (rho0_pos 1)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hgt1
      change sideL _ = _
      have hout : ¬ (radSq (polarMap (sumRadius M N) z) ≤ annRim (sumRadius M N) ^ 2) :=
        fun h => not_le.mpr hgt1 (hrad_iff.mp h)
      simp only [sideL, hsrc, hcoords, hout, and_false, ↓reduceIte]
      rw [hΦM_polar z.1 ⟨by linarith, hu.2⟩ z.2]
    · intro hge0 hle1
      change sideL _ = _
      simp only [sideL, hsrc, hcoords, hrad_iff.mpr hle1, and_self, hu_inv, hge0, ↓reduceIte,
        hcirc_eq]
    · intro hge_m1 hlt0
      change sideL _ = _
      have hle1 : z.1 ≤ 1 := by linarith
      simp only [sideL, hsrc, hcoords, hrad_iff.mpr hle1, and_self, hu_inv, not_le.mpr hlt0,
        hge_m1, ↓reduceIte, hcirc_neg]
    · intro hlt_m1
      change sideL _ = _
      have hle1 : z.1 ≤ 1 := by linarith
      have hlt0 : z.1 < 0 := by linarith
      simp only [sideL, hsrc, hcoords, hrad_iff.mpr hle1, and_self, hu_inv, not_le.mpr hlt0,
        not_le.mpr hlt_m1, ↓reduceIte, gluePlane_polarMap hr₀]
      rw [hΦN_polar (-z.1) ⟨by linarith, by linarith [hu.1]⟩ z.2]
  -- Now verify `AtlasSum p q δ side` at every point `s : ConnSum M N`
  refine ⟨side, fun s => ?_⟩
  let RimL_M : Set M := (baseSpot M).map '' {z : Plane | radSq z ≤ annRim (sumRadius M N) ^ 2}
  let RimR_N : Set N := (baseSpot N).map '' {z : Plane | radSq z ≤ annRim (sumRadius M N) ^ 2}
  have hRimL_closed : IsClosed RimL_M :=
    (closedDisk_map_isCompact_left M N (annRim_pos hr₀).le (annRim_le_eight M N)).isClosed
  have hRimR_closed : IsClosed RimR_N :=
    (closedDisk_map_isCompact_right M N (annRim_pos hr₀).le (annRim_le_eight M N)).isClosed
  by_cases hsL : s ∈ connSumInl M N '' (Subtype.val ⁻¹' RimL_Mᶜ)
  · left; left
    obtain ⟨x, hxOut, rfl⟩ := hsL
    refine ⟨ΦM x.1, fun d hd hyd => ?_⟩
    let c := pushLeft M N (ΦM.pullChart d)
    have hc_ma : c ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) :=
      pushLeft_mem_maximalAtlas M N (ΦM.pullChart_mem_maximalAtlas hd)
    have hx_src : x.1 ∈ (ΦM.pullChart d).source := by simpa using hyd
    have hs_src : connSumInl M N x ∈ c.source := ⟨x, hx_src, rfl⟩
    have hc_eq : c (connSumInl M N x) = d (ΦM x.1) := pushLeft_apply_mk M N hx_src
    refine ⟨c, hc_ma, hs_src, hc_eq, ?_⟩
    have hcont : ContinuousAt (fun z : Plane => ΦM.symm (d.symm z)) (c (connSumInl M N x)) := by
      rw [hc_eq]
      exact ΦM.continuous_invFun.continuousAt.comp (d.symm.continuousAt (d.map_source hyd))
    have hmem_out : ΦM.symm (d.symm (c (connSumInl M N x))) ∈ RimL_Mᶜ := by
      rw [hc_eq, d.left_inv hyd, ΦM.symm_apply_apply]; exact hxOut
    filter_upwards [c.open_target.mem_nhds (c.map_source hs_src),
      hcont.eventually (hRimL_closed.isOpen_compl.mem_nhds hmem_out)] with z hz1 hzOut
    rw [pushLeft_symm_apply M N hz1]
    change sideL ⟨ΦM.symm (d.symm z), hz1.2⟩ = .inl (.inl (d.symm z))
    have hnot_in : ¬ (ΦM.symm (d.symm z) ∈ (baseSpot M).chart.source ∧
        radSq ((baseSpot M).coords (ΦM.symm (d.symm z))) ≤ annRim (sumRadius M N) ^ 2) := by
      rintro ⟨hsrc', hrad'⟩
      exact hzOut ⟨(baseSpot M).coords (ΦM.symm (d.symm z)), hrad', (baseSpot M).map_coords hsrc'⟩
    simp only [sideL, hnot_in, ↓reduceIte, ΦM.apply_symm_apply]
  · by_cases hsR : s ∈ connSumInr M N '' (Subtype.val ⁻¹' RimR_Nᶜ)
    · right; left; left
      obtain ⟨y, hyOut, rfl⟩ := hsR
      refine ⟨ΦN y.1, fun d hd hyd => ?_⟩
      let c := pushRight M N (ΦN.pullChart d)
      have hc_ma : c ∈ IsManifold.maximalAtlas I ∞ (ConnSum M N) :=
        pushRight_mem_maximalAtlas M N (ΦN.pullChart_mem_maximalAtlas hd)
      have hy_src : y.1 ∈ (ΦN.pullChart d).source := by simpa using hyd
      have hs_src : connSumInr M N y ∈ c.source := ⟨y, hy_src, rfl⟩
      have hc_eq : c (connSumInr M N y) = d (ΦN y.1) := pushRight_apply_mk M N hy_src
      refine ⟨c, hc_ma, hs_src, hc_eq, ?_⟩
      have hcont : ContinuousAt (fun z : Plane => ΦN.symm (d.symm z)) (c (connSumInr M N y)) := by
        rw [hc_eq]
        exact ΦN.continuous_invFun.continuousAt.comp (d.symm.continuousAt (d.map_source hyd))
      have hmem_out : ΦN.symm (d.symm (c (connSumInr M N y))) ∈ RimR_Nᶜ := by
        rw [hc_eq, d.left_inv hyd, ΦN.symm_apply_apply]; exact hyOut
      filter_upwards [c.open_target.mem_nhds (c.map_source hs_src),
        hcont.eventually (hRimR_closed.isOpen_compl.mem_nhds hmem_out)] with z hz1 hzOut
      rw [pushRight_symm_apply M N hz1]
      change sideR ⟨ΦN.symm (d.symm z), hz1.2⟩ = .inr (.inl (d.symm z))
      have hnot_in : ¬ (ΦN.symm (d.symm z) ∈ (baseSpot N).chart.source ∧
          radSq ((baseSpot N).coords (ΦN.symm (d.symm z))) ≤ annRim (sumRadius M N) ^ 2) := by
        rintro ⟨hsrc', hrad'⟩
        exact hzOut ⟨(baseSpot N).coords (ΦN.symm (d.symm z)), hrad', (baseSpot N).map_coords hsrc'⟩
      simp only [sideR, hnot_in, ↓reduceIte, ΦN.apply_symm_apply]
    · have hcyl_rep : ∃ (u₀ θ₀ : ℝ) (hu₀ : (u₀, θ₀).1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)),
          u₀ ∈ Icc (-1 : ℝ) 1 ∧ s = cylPt M N hu₀ := by
        obtain ⟨a, rfl⟩ := Quotient.mk_surjective s
        cases a with
        | inl x =>
          have hxRim : x.1 ∈ RimL_M := by
            by_contra hnot
            exact hsL ⟨x, hnot, rfl⟩
          obtain ⟨w, hw_rim, hwx⟩ := hxRim
          change radSq w ≤ annRim (sumRadius M N) ^ 2 at hw_rim
          have hw_lo : annLo (sumRadius M N) ^ 2 < radSq w := by
            by_contra! hle
            exact x.2 ⟨w, hle, hwx⟩
          have hw_ann : w ∈ planeAnn (sumRadius M N) :=
            ⟨hw_lo, by nlinarith [annRim_pos hr₀, annRim_lt_annHi hr₀]⟩
          obtain ⟨u₀, hu₀, hpol⟩ := polarMap_surj_planeAnn hr₀ hw_ann
          have hu₀_le1 : u₀ ≤ 1 := by
            rw [← hpol, polarMap_radSq] at hw_rim
            unfold rho annRim at hw_rim
            have h1 : sumRadius M N * rho0 u₀ ≤ sumRadius M N * rho0 1 := by
              nlinarith [mul_pos hr₀ (rho0_pos u₀), mul_pos hr₀ (rho0_pos 1)]
            exact rho0_strictMono.le_iff_le.mp (le_of_mul_le_mul_left h1 hr₀)
          have hu₀_ge_m1 : -1 ≤ u₀ := by
            by_contra! hlt
            apply hsR
            have hgw_ann := gluePlane_mem_planeAnn hr₀ hw_ann
            let y : ↥(rightOpenSet M N) :=
              ⟨(baseSpot N).map (gluePlane (sumRadius M N) w), planeAnn_map_mem_right M N hgw_ann⟩
            refine ⟨y, ?_, ((connSumInl_eq_connSumInr_iff M N x y).mpr
              ⟨w, hw_ann, hwx.symm, rfl⟩).symm⟩
            rintro ⟨w', hw'_rim, hw'y⟩
            change radSq w' ≤ annRim (sumRadius M N) ^ 2 at hw'_rim
            have hw'eq : w' = gluePlane (sumRadius M N) w := by
              have h1 := congrArg (baseSpot N).coords hw'y
              rw [(baseSpot N).coords_map (sumRadius_right_fits M N
                (by nlinarith [annRim_pos hr₀, annRim_le_eight M N])),
                (baseSpot N).coords_map (planeAnn_fits_right M N hgw_ann)] at h1
              exact h1
            rw [hw'eq, ← hpol, gluePlane_polarMap hr₀, polarMap_radSq] at hw'_rim
            have hgt : annRim (sumRadius M N) < rho (sumRadius M N) (-u₀) :=
              mul_lt_mul_of_pos_left (rho0_strictMono (by linarith)) hr₀
            nlinarith [annRim_pos hr₀]
          refine ⟨u₀, planeAngle w, hu₀, ⟨hu₀_ge_m1, hu₀_le1⟩, ?_⟩
          change connSumInl M N x = connSumInl M N _
          congr 1; apply Subtype.ext
          dsimp only
          rw [hpol, hwx]
        | inr y =>
          have hyRim : y.1 ∈ RimR_N := by
            by_contra hnot
            exact hsR ⟨y, hnot, rfl⟩
          obtain ⟨w, hw_rim, hwy⟩ := hyRim
          change radSq w ≤ annRim (sumRadius M N) ^ 2 at hw_rim
          have hw_lo : annLo (sumRadius M N) ^ 2 < radSq w := by
            by_contra! hle
            exact y.2 ⟨w, hle, hwy⟩
          have hw_ann : w ∈ planeAnn (sumRadius M N) :=
            ⟨hw_lo, by nlinarith [annRim_pos hr₀, annRim_lt_annHi hr₀]⟩
          obtain ⟨v₀, hv₀, hpol⟩ := polarMap_surj_planeAnn hr₀ hw_ann
          have hv₀_le1 : v₀ ≤ 1 := by
            rw [← hpol, polarMap_radSq] at hw_rim
            unfold rho annRim at hw_rim
            have h1 : sumRadius M N * rho0 v₀ ≤ sumRadius M N * rho0 1 := by
              nlinarith [mul_pos hr₀ (rho0_pos v₀), mul_pos hr₀ (rho0_pos 1)]
            exact rho0_strictMono.le_iff_le.mp (le_of_mul_le_mul_left h1 hr₀)
          have hv₀_ge_m1 : -1 ≤ v₀ := by
            by_contra! hlt
            apply hsL
            have hgw_ann := gluePlane_mem_planeAnn hr₀ hw_ann
            let x : ↥(leftOpenSet M N) :=
              ⟨(baseSpot M).map (gluePlane (sumRadius M N) w), planeAnn_map_mem_left M N hgw_ann⟩
            refine ⟨x, ?_, (connSumInl_eq_connSumInr_iff M N x y).mpr
              ⟨gluePlane (sumRadius M N) w, hgw_ann, rfl,
                by rw [gluePlane_invol hr₀ (radSq_pos_of_mem_planeAnn hr₀ hw_ann), hwy]⟩⟩
            rintro ⟨w', hw'_rim, hw'x⟩
            change radSq w' ≤ annRim (sumRadius M N) ^ 2 at hw'_rim
            have hw'eq : w' = gluePlane (sumRadius M N) w := by
              have h1 := congrArg (baseSpot M).coords hw'x
              rw [(baseSpot M).coords_map (sumRadius_left_fits M N
                (by nlinarith [annRim_pos hr₀, annRim_le_eight M N])),
                (baseSpot M).coords_map (planeAnn_fits_left M N hgw_ann)] at h1
              exact h1
            rw [hw'eq, ← hpol, gluePlane_polarMap hr₀, polarMap_radSq] at hw'_rim
            have hgt : annRim (sumRadius M N) < rho (sumRadius M N) (-v₀) :=
              mul_lt_mul_of_pos_left (rho0_strictMono (by linarith)) hr₀
            nlinarith [annRim_pos hr₀]
          have hu₀ : (-v₀, planeAngle w).1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2) :=
            ⟨by linarith [hv₀.2], by linarith [hv₀.1]⟩
          refine ⟨-v₀, planeAngle w, hu₀, ⟨by linarith, by linarith⟩, ?_⟩
          rw [cylPt_eq_inr M N hu₀]
          change connSumInr M N y = connSumInr M N _
          congr 1; apply Subtype.ext
          simp only [neg_neg, hpol, hwy]
      obtain ⟨u₀, θ₀, hu₀, hu₀_icc, rfl⟩ := hcyl_rep
      by_cases hu0 : u₀ = 0
      · right; right
        refine ⟨cylChart M N (u₀, θ₀), cylChart_mem_maximalAtlas M N (u₀, θ₀),
          cylPt_mem_cylChart_source M N hu₀,
          by rw [cylChart_apply_cylPt M N hu₀]; exact hu0, ?_⟩
        rw [cylChart_apply_cylPt M N hu₀]
        have hopen_u : IsOpen {z : Plane | z.1 ∈ Ioo (-1 : ℝ) 1} :=
          isOpen_Ioo.preimage continuous_fst
        filter_upwards [(cylChart M N (u₀, θ₀)).open_target.mem_nhds
            (mem_cylChart_target M N hu₀),
          hopen_u.mem_nhds (by change u₀ ∈ Ioo (-1 : ℝ) 1; rw [hu0]; norm_num)] with z hzt hzu
        obtain ⟨huz, hsymm⟩ := cylChart_symm_eq_cylPt M N (u₀, θ₀) hzt
        rw [hsymm]
        by_cases hz0 : 0 ≤ z.1
        · exact Or.inl ((hside_cyl z huz).2.1 hz0 hzu.2.le)
        · exact Or.inr ((hside_cyl z huz).2.2.1 hzu.1.le (lt_of_not_ge hz0))
      · rcases lt_or_gt_of_ne hu0 with hlt0 | hgt0
        · right; left; right
          have hv₀ : (-u₀, θ₀).1 ∈ Ioo (-3 / 2 : ℝ) (3 / 2) :=
            ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩
          have hpt_eq : cylPt M N hu₀ =
              cylPt M N (z := (-(-u₀, θ₀).1, (-u₀, θ₀).2))
                ⟨by linarith [hv₀.2], by linarith [hv₀.1]⟩ := by
            simp only [neg_neg]
          let a : Plane → Piece N := fun z =>
            if z.1 ≤ 1 then .inr (circ z) else .inl (q.map (point δ z.1 z.2))
          refine ⟨revCylChart M N (-u₀, θ₀), a, revCylChart_mem_maximalAtlas M N (-u₀, θ₀),
            by rw [hpt_eq]; exact cylPt_mem_revCylChart_source M N hv₀, ?_, ?_, ?_⟩
          · rw [hpt_eq, revCylChart_apply_cylPt M N hv₀]
            exact ⟨by linarith, by linarith [hu₀_icc.1]⟩
          · rw [hpt_eq, revCylChart_apply_cylPt M N hv₀]
            have hopen_u : IsOpen {z : Plane | 0 < z.1} := isOpen_Ioi.preimage continuous_fst
            filter_upwards [(revCylChart M N (-u₀, θ₀)).open_target.mem_nhds
                (mem_revCylChart_target M N hv₀),
              hopen_u.mem_nhds (by change 0 < -u₀; linarith)] with z hzt hzpos
            obtain ⟨huz, hsymm⟩ := revCylChart_symm_eq_cylPt M N (-u₀, θ₀) hzt
            simp only [Function.comp_apply, hsymm, a]
            by_cases hz1 : z.1 ≤ 1
            · simp only [hz1, ↓reduceIte]
              have h := (hside_cyl (-z.1, z.2) huz).2.2.1 (by linarith) (by linarith)
              simpa only [neg_neg] using h
            · push Not at hz1
              simp only [not_le.mpr hz1, ↓reduceIte]
              have h := (hside_cyl (-z.1, z.2) huz).2.2.2 (by linarith)
              simpa only [neg_neg] using h
          · rw [hpt_eq, revCylChart_apply_cylPt M N hv₀]
            by_cases hu_m1 : u₀ = -1
            · refine Filter.Eventually.of_forall fun z => ?_
              by_cases hz1 : z.1 ≤ 1
              · exact Or.inl (by simp [a, hz1])
              · exact Or.inr ⟨by change -u₀ = 1; linarith, by simp [a, hz1]⟩
            · have hlt1 : -u₀ < 1 := lt_of_le_of_ne (by linarith [hu₀_icc.1]) (by intro h; apply hu_m1; linarith)
              have hopen1 : IsOpen {z : Plane | z.1 < 1} := isOpen_Iio.preimage continuous_fst
              filter_upwards [hopen1.mem_nhds (by change -u₀ < 1; exact hlt1)] with z hz
              exact Or.inl (by simp [a, le_of_lt hz])
        · left; right
          let a : Plane → Piece M := fun z =>
            if z.1 ≤ 1 then .inr (circ z) else .inl (p.map (point δ z.1 z.2))
          refine ⟨cylChart M N (u₀, θ₀), a, cylChart_mem_maximalAtlas M N (u₀, θ₀),
            cylPt_mem_cylChart_source M N hu₀, ?_, ?_, ?_⟩
          · rw [cylChart_apply_cylPt M N hu₀]
            exact ⟨hgt0.le, hu₀_icc.2⟩
          · rw [cylChart_apply_cylPt M N hu₀]
            have hopen_u : IsOpen {z : Plane | 0 < z.1} := isOpen_Ioi.preimage continuous_fst
            filter_upwards [(cylChart M N (u₀, θ₀)).open_target.mem_nhds
                (mem_cylChart_target M N hu₀),
              hopen_u.mem_nhds (by change 0 < u₀; exact hgt0)] with z hzt hzpos
            obtain ⟨huz, hsymm⟩ := cylChart_symm_eq_cylPt M N (u₀, θ₀) hzt
            simp only [Function.comp_apply, hsymm, a]
            by_cases hz1 : z.1 ≤ 1
            · simp only [hz1, ↓reduceIte]
              exact (hside_cyl z huz).2.1 (le_of_lt hzpos) hz1
            · push Not at hz1
              simp only [not_le.mpr hz1, ↓reduceIte]
              exact (hside_cyl z huz).1 hz1
          · rw [cylChart_apply_cylPt M N hu₀]
            by_cases hu1 : u₀ = 1
            · refine Filter.Eventually.of_forall fun z => ?_
              by_cases hz1 : z.1 ≤ 1
              · exact Or.inl (by simp [a, hz1])
              · exact Or.inr ⟨hu1, by simp [a, hz1]⟩
            · have hlt1 : u₀ < 1 := lt_of_le_of_ne hu₀_icc.2 hu1
              have hopen1 : IsOpen {z : Plane | z.1 < 1} := isOpen_Iio.preimage continuous_fst
              filter_upwards [hopen1.mem_nhds (by change u₀ < 1; exact hlt1)] with z hz
              exact Or.inl (by simp [a, le_of_lt hz])

end ConnSumT2

end Wave3.FreeSurfaces
