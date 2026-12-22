module

public import Gromov.Physics.Einstein.FlatCorrection.Spaces
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology Real RealInnerProductSpace
open Filter Topology Set MeasureTheory

namespace Gromov.Physics.Einstein.FlatCorrection

def sphDir (θ φ : ℝ) : Vec 3 :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

lemma sphDir_contDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => sphDir p.1 p.2) :=
  contDiff_pi.mpr fun i => by
    fin_cases i
    · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
    · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
    · exact Real.contDiff_cos.comp contDiff_fst

lemma euclNormSq_sphDir (θ φ : ℝ) : euclNormSq (sphDir θ φ) = 1 := by
  unfold euclNormSq sphDir
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma euclNorm_sphDir (θ φ : ℝ) : euclNorm (sphDir θ φ) = 1 := by
  rw [euclNorm, euclNormSq_sphDir, Real.sqrt_one]

lemma sphDir_antipodal (θ φ : ℝ) : sphDir (π - θ) (φ + π) = -sphDir θ φ := by
  ext i
  fin_cases i <;> simp [sphDir, Real.sin_pi_sub, Real.cos_pi_sub, Real.cos_add_pi, Real.sin_add_pi]

def sphMap3 (p : Vec 3) : Vec 3 := p 0 • sphDir (p 1) (p 2)

def sphDom : Set (Vec 3) :=
  { p : Vec 3 | 0 < p 0 ∧ 0 < p 1 ∧ p 1 < π ∧ 0 < p 2 ∧ p 2 < 2 * π }

lemma sphDom_isOpen : IsOpen sphDom := by
  have h0 : IsOpen { p : Vec 3 | 0 < p 0 } := isOpen_lt continuous_const (continuous_apply 0)
  have h1 : IsOpen { p : Vec 3 | 0 < p 1 } := isOpen_lt continuous_const (continuous_apply 1)
  have h2 : IsOpen { p : Vec 3 | p 1 < π } := isOpen_lt (continuous_apply 1) continuous_const
  have h3 : IsOpen { p : Vec 3 | 0 < p 2 } := isOpen_lt continuous_const (continuous_apply 2)
  have h4 : IsOpen { p : Vec 3 | p 2 < 2 * π } := isOpen_lt (continuous_apply 2) continuous_const
  exact h0.inter (h1.inter (h2.inter (h3.inter h4)))

lemma sphDom_measurableSet : MeasurableSet sphDom := sphDom_isOpen.measurableSet

lemma sphMap3_contDiff : ContDiff ℝ ∞ sphMap3 :=
  (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).smul (sphDir_contDiff.comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).prodMk (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)))

lemma euclNorm_sphMap3 {p : Vec 3} (hr : 0 ≤ p 0) : euclNorm (sphMap3 p) = p 0 := by
  have hsq : euclNormSq (sphMap3 p) = (p 0) ^ 2 := by
    unfold euclNormSq sphMap3
    have h1 : ∑ i : Fin 3, (p 0 * sphDir (p 1) (p 2) i) ^ 2 =
        (p 0) ^ 2 * euclNormSq (sphDir (p 1) (p 2)) := by
      unfold euclNormSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simpa [euclNormSq_sphDir] using h1
  rw [euclNorm, hsq, Real.sqrt_sq hr]

lemma sphMap3_injOn : Set.InjOn sphMap3 sphDom := by
  intro p hp q hq heq
  rcases hp with ⟨hp0, hp1_pos, hp1_lt, hp2_pos, hp2_lt⟩
  rcases hq with ⟨hq0, hq1_pos, hq1_lt, hq2_pos, hq2_lt⟩
  have hr : p 0 = q 0 := by
    have := congrArg euclNorm heq
    rwa [euclNorm_sphMap3 hp0.le, euclNorm_sphMap3 hq0.le] at this
  have hdir : sphDir (p 1) (p 2) = sphDir (q 1) (q 2) := by
    have h := heq
    unfold sphMap3 at h
    rw [hr] at h
    exact smul_right_injective (Vec 3) hq0.ne' h
  have hcos1 : Real.cos (p 1) = Real.cos (q 1) := by
    simpa [sphDir] using congrFun hdir 2
  have hθ : p 1 = q 1 :=
    Real.injOn_cos ⟨hp1_pos.le, hp1_lt.le⟩ ⟨hq1_pos.le, hq1_lt.le⟩ hcos1
  have hsin_pos : 0 < Real.sin (p 1) := Real.sin_pos_of_pos_of_lt_pi hp1_pos hp1_lt
  have hcos2 : Real.cos (p 2) = Real.cos (q 2) := by
    have h := congrFun hdir 0
    simp only [sphDir, hθ, Matrix.cons_val_zero] at h
    rw [← hθ] at h
    exact mul_left_cancel₀ hsin_pos.ne' h
  have hsin2 : Real.sin (p 2) = Real.sin (q 2) := by
    have h := congrFun hdir 1
    simp only [sphDir, hθ, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [← hθ] at h
    exact mul_left_cancel₀ hsin_pos.ne' h
  have hsin_neg : ∀ t : ℝ, π < t → t < 2 * π → Real.sin t < 0 := fun t ht1 ht2 => by
    have hpos : 0 < Real.sin (t - π) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hpos
    linarith
  have hφ : p 2 = q 2 := by

    by_cases hp_le : p 2 ≤ π
    · have hq_le : q 2 ≤ π := by
        by_contra hgt; push Not at hgt
        have hsn_q : Real.sin (q 2) < 0 := hsin_neg (q 2) hgt hq2_lt
        have hsn_p : 0 ≤ Real.sin (p 2) := Real.sin_nonneg_of_nonneg_of_le_pi hp2_pos.le hp_le
        linarith
      exact Real.injOn_cos ⟨hp2_pos.le, hp_le⟩ ⟨hq2_pos.le, hq_le⟩ hcos2
    · push Not at hp_le
      have hq_gt : π < q 2 := by
        by_contra hle; push Not at hle
        have hsn_p : Real.sin (p 2) < 0 := hsin_neg (p 2) hp_le hp2_lt
        have hsn_q : 0 ≤ Real.sin (q 2) := Real.sin_nonneg_of_nonneg_of_le_pi hq2_pos.le hle
        linarith
      have hcos_sub : Real.cos (2 * π - p 2) = Real.cos (2 * π - q 2) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos2]
      have hsub := Real.injOn_cos
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos_sub
      linarith
  ext i
  fin_cases i
  · exact hr
  · exact hθ
  · exact hφ

lemma det_fderiv_sphMap3 (p : Vec 3) :
    (fderiv ℝ sphMap3 p).det = (p 0) ^ 2 * Real.sin (p 1) := by

  let b := Pi.basisFun ℝ (Fin 3)
  change LinearMap.det (fderiv ℝ sphMap3 p).toLinearMap = (p 0) ^ 2 * Real.sin (p 1)
  rw [← LinearMap.det_toMatrix b (fderiv ℝ sphMap3 p).toLinearMap]
  have hmat : LinearMap.toMatrix b b (fderiv ℝ sphMap3 p).toLinearMap =
      Matrix.of (fun i k : Fin 3 => pderiv k (fun q => sphMap3 q i) p) := by
    ext i k
    simp only [b, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.of_apply,
      ContinuousLinearMap.coe_coe]
    have hd := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp p
      (sphMap3_contDiff.differentiable (by simp) p).hasFDerivAt).fderiv
    change (fderiv ℝ sphMap3 p (eVec k)) i = fderiv ℝ (fun q => sphMap3 q i) p (eVec k)
    rw [show (fun q => sphMap3 q i) = ContinuousLinearMap.proj (R := ℝ) i ∘ sphMap3 from rfl, hd]
    rfl
  rw [hmat, Matrix.det_fin_three]

  have hpd_r : ∀ i : Fin 3, pderiv 0 (fun q => sphMap3 q i) p = sphDir (p 1) (p 2) i := fun i => by
    have hline := hasDerivAt_pderiv_line (f := fun q => sphMap3 q i) (x := p) 0
      ((contDiff_pi.mp sphMap3_contDiff i).differentiable (by simp) p)
    have harg : (fun t : ℝ => sphMap3 (p + t • eVec 0) i) =
        fun t => (p 0 + t) * sphDir (p 1) (p 2) i := by
      funext t; simp [sphMap3, eVec]
    rw [harg] at hline
    have h2 : HasDerivAt (fun t : ℝ => (p 0 + t) * sphDir (p 1) (p 2) i)
        (sphDir (p 1) (p 2) i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (sphDir (p 1) (p 2) i)
    exact hline.unique h2
  have hpd_θ0 : pderiv 1 (fun q => sphMap3 q 0) p = p 0 * Real.cos (p 1) * Real.cos (p 2) := by
    have hline := hasDerivAt_pderiv_line (f := fun q => sphMap3 q 0) (x := p) 1
      ((contDiff_pi.mp sphMap3_contDiff 0).differentiable (by simp) p)
    have harg : (fun t : ℝ => sphMap3 (p + t • eVec 1) 0) =
        fun t => p 0 * (Real.sin (p 1 + t) * Real.cos (p 2)) := by
      funext t; simp [sphMap3, sphDir, eVec]
    rw [harg] at hline
    have h2 : HasDerivAt (fun t : ℝ => p 0 * (Real.sin (p 1 + t) * Real.cos (p 2)))
        (p 0 * (Real.cos (p 1) * Real.cos (p 2))) 0 := by
      have hs : HasDerivAt (fun t : ℝ => Real.sin (p 1 + t)) (Real.cos (p 1)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).sin
      exact (hs.mul_const _).const_mul _
    rw [hline.unique h2]; ring
  have hpd_θ1 : pderiv 1 (fun q => sphMap3 q 1) p = p 0 * Real.cos (p 1) * Real.sin (p 2) := by
    have hline := hasDerivAt_pderiv_line (f := fun q => sphMap3 q 1) (x := p) 1
      ((contDiff_pi.mp sphMap3_contDiff 1).differentiable (by simp) p)
    have harg : (fun t : ℝ => sphMap3 (p + t • eVec 1) 1) =
        fun t => p 0 * (Real.sin (p 1 + t) * Real.sin (p 2)) := by
      funext t; simp [sphMap3, sphDir, eVec]
    rw [harg] at hline
    have h2 : HasDerivAt (fun t : ℝ => p 0 * (Real.sin (p 1 + t) * Real.sin (p 2)))
        (p 0 * (Real.cos (p 1) * Real.sin (p 2))) 0 := by
      have hs : HasDerivAt (fun t : ℝ => Real.sin (p 1 + t)) (Real.cos (p 1)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).sin
      exact (hs.mul_const _).const_mul _
    rw [hline.unique h2]; ring
  have hpd_θ2 : pderiv 1 (fun q => sphMap3 q 2) p = -(p 0 * Real.sin (p 1)) := by
    have hline := hasDerivAt_pderiv_line (f := fun q => sphMap3 q 2) (x := p) 1
      ((contDiff_pi.mp sphMap3_contDiff 2).differentiable (by simp) p)
    have harg : (fun t : ℝ => sphMap3 (p + t • eVec 1) 2) =
        fun t => p 0 * Real.cos (p 1 + t) := by
      funext t; simp [sphMap3, sphDir, eVec]
    rw [harg] at hline
    have h2 : HasDerivAt (fun t : ℝ => p 0 * Real.cos (p 1 + t)) (p 0 * (-Real.sin (p 1))) 0 := by
      have hc : HasDerivAt (fun t : ℝ => Real.cos (p 1 + t)) (-Real.sin (p 1)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).cos
      exact hc.const_mul _
    rw [hline.unique h2]; ring
  have hpd_φ0 : pderiv 2 (fun q => sphMap3 q 0) p = -(p 0 * Real.sin (p 1) * Real.sin (p 2)) := by
    have hline := hasDerivAt_pderiv_line (f := fun q => sphMap3 q 0) (x := p) 2
      ((contDiff_pi.mp sphMap3_contDiff 0).differentiable (by simp) p)
    have harg : (fun t : ℝ => sphMap3 (p + t • eVec 2) 0) =
        fun t => p 0 * (Real.sin (p 1) * Real.cos (p 2 + t)) := by
      funext t; simp [sphMap3, sphDir, eVec]
    rw [harg] at hline
    have h2 : HasDerivAt (fun t : ℝ => p 0 * (Real.sin (p 1) * Real.cos (p 2 + t)))
        (p 0 * (Real.sin (p 1) * (-Real.sin (p 2)))) 0 := by
      have hc : HasDerivAt (fun t : ℝ => Real.cos (p 2 + t)) (-Real.sin (p 2)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 2)).cos
      exact (hc.const_mul _).const_mul _
    rw [hline.unique h2]; ring
  have hpd_φ1 : pderiv 2 (fun q => sphMap3 q 1) p = p 0 * Real.sin (p 1) * Real.cos (p 2) := by
    have hline := hasDerivAt_pderiv_line (f := fun q => sphMap3 q 1) (x := p) 2
      ((contDiff_pi.mp sphMap3_contDiff 1).differentiable (by simp) p)
    have harg : (fun t : ℝ => sphMap3 (p + t • eVec 2) 1) =
        fun t => p 0 * (Real.sin (p 1) * Real.sin (p 2 + t)) := by
      funext t; simp [sphMap3, sphDir, eVec]
    rw [harg] at hline
    have h2 : HasDerivAt (fun t : ℝ => p 0 * (Real.sin (p 1) * Real.sin (p 2 + t)))
        (p 0 * (Real.sin (p 1) * Real.cos (p 2))) 0 := by
      have hs : HasDerivAt (fun t : ℝ => Real.sin (p 2 + t)) (Real.cos (p 2)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 2)).sin
      exact (hs.const_mul _).const_mul _
    rw [hline.unique h2]; ring
  have hpd_φ2 : pderiv 2 (fun q => sphMap3 q 2) p = 0 := by
    have hline := hasDerivAt_pderiv_line (f := fun q => sphMap3 q 2) (x := p) 2
      ((contDiff_pi.mp sphMap3_contDiff 2).differentiable (by simp) p)
    have harg : (fun t : ℝ => sphMap3 (p + t • eVec 2) 2) = fun _ => p 0 * Real.cos (p 1) := by
      funext t; simp [sphMap3, sphDir, eVec]
    rw [harg] at hline
    exact hline.unique (hasDerivAt_const 0 _)
  simp only [Matrix.of_apply, hpd_r, hpd_θ0, hpd_θ1, hpd_θ2, hpd_φ0, hpd_φ1, hpd_φ2, sphDir,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hsc1 := Real.sin_sq_add_cos_sq (p 1)
  have hsc2 := Real.sin_sq_add_cos_sq (p 2)
  calc
    _ = p 0 ^ 2 * Real.sin (p 1) * (Real.sin (p 1) ^ 2 + Real.cos (p 1) ^ 2) *
          (Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2) := by ring
    _ = p 0 ^ 2 * Real.sin (p 1) := by rw [hsc1, hsc2, mul_one, mul_one]

lemma sphMap3_image_compl_measure_zero : volume ((sphMap3 '' sphDom)ᶜ) = 0 := by
  let H : Submodule ℝ (Vec 3) := LinearMap.ker (LinearMap.proj (R := ℝ) (1 : Fin 3))
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hmem : eVec (1 : Fin 3) ∈ H := by rw [htop]; trivial
    simp [H, eVec] at hmem
  have hsub : (sphMap3 '' sphDom)ᶜ ⊆ (H : Set (Vec 3)) := by
    intro x hx
    change x 1 = 0
    by_contra hx1
    apply hx
    have hr_pos : 0 < euclNorm x := by
      rw [euclNorm]
      apply Real.sqrt_pos.mpr
      unfold euclNormSq
      rw [Fin.sum_univ_three]
      have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    set r := euclNorm x
    have hr_sq : r ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      rw [euclNorm_sq]; unfold euclNormSq; rw [Fin.sum_univ_three]
    have hρ_pos : 0 < Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0)])
    set ρ := Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)
    have hρ_sq : ρ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := Real.sq_sqrt (by positivity)
    have hx2_lt : |x 2 / r| < 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
      have : (x 2) ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0)]
      nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
    have hx2_mem : -1 < x 2 / r ∧ x 2 / r < 1 := abs_lt.mp hx2_lt
    set θ := Real.arccos (x 2 / r)
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hx2_mem.2
    have hθ_lt : θ < π := Real.arccos_lt_pi.mpr hx2_mem.1
    have hcosθ : Real.cos θ = x 2 / r := Real.cos_arccos hx2_mem.1.le hx2_mem.2.le
    have hsinθ : Real.sin θ = ρ / r := by
      rw [Real.sin_arccos]
      have h1 : 1 - (x 2 / r) ^ 2 = (ρ / r) ^ 2 := by
        field_simp [hr_pos.ne']
        nlinarith
      rw [h1, Real.sqrt_sq (div_nonneg hρ_pos.le hr_pos.le)]
    have ha_lt : |x 0 / ρ| < 1 := by
      rw [abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos]
      have : (x 0) ^ 2 < ρ ^ 2 := by nlinarith [sq_pos_of_ne_zero hx1]
      nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
    have ha_mem : -1 < x 0 / ρ ∧ x 0 / ρ < 1 := abs_lt.mp ha_lt
    set α := Real.arccos (x 0 / ρ)
    have hα_pos : 0 < α := Real.arccos_pos.mpr ha_mem.2
    have hα_lt : α < π := Real.arccos_lt_pi.mpr ha_mem.1
    have hcosα : Real.cos α = x 0 / ρ := Real.cos_arccos ha_mem.1.le ha_mem.2.le
    have hsinα : Real.sin α = |x 1| / ρ := by
      rw [Real.sin_arccos]
      have h1 : 1 - (x 0 / ρ) ^ 2 = (|x 1| / ρ) ^ 2 := by
        field_simp [hρ_pos.ne']
        nlinarith [sq_abs (x 1)]
      rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg _) hρ_pos.le)]
    set φ : ℝ := if 0 < x 1 then α else 2 * π - α
    have hφ_pos : 0 < φ := by
      by_cases h : 0 < x 1 <;> simp only [φ, h, ↓reduceIte] <;> linarith
    have hφ_lt : φ < 2 * π := by
      by_cases h : 0 < x 1 <;> simp only [φ, h, ↓reduceIte] <;> linarith
    have hcosφ : Real.cos φ = x 0 / ρ := by
      by_cases h : 0 < x 1
      · simp [φ, h, hcosα]
      · simp [φ, h, Real.cos_two_pi_sub, hcosα]
    have hsinφ : Real.sin φ = x 1 / ρ := by
      by_cases h : 0 < x 1
      · simp [φ, h, hsinα, abs_of_pos h]
      · have hlt : x 1 < 0 := lt_of_le_of_ne (not_lt.mp h) hx1
        simp only [φ, h, ↓reduceIte, Real.sin_two_pi_sub, hsinα, abs_of_neg hlt]
        ring
    refine ⟨![r, θ, φ], ⟨hr_pos, hθ_pos, hθ_lt, hφ_pos, hφ_lt⟩, ?_⟩
    ext i
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · simp only [sphMap3, sphDir, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hsinθ, hcosφ]
      field_simp [hr_pos.ne', hρ_pos.ne']
    · simp only [sphMap3, sphDir, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hsinθ, hsinφ]
      field_simp [hr_pos.ne', hρ_pos.ne']
    · simp only [sphMap3, sphDir, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hcosθ]
      field_simp [hr_pos.ne']
  exact measure_mono_null hsub (Measure.addHaar_submodule volume H hH_ne_top)

def vec3ToTriple : Vec 3 ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.funUnique (Fin 1) ℝ))))

lemma vec3ToTriple_measurePreserving :
    MeasurePreserving vec3ToTriple volume (volume.prod (volume.prod volume)) := by
  unfold vec3ToTriple
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  refine (MeasurePreserving.id volume).prod ?_
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)

lemma vec3ToTriple_symm_apply (r θ φ : ℝ) :
    vec3ToTriple.symm (r, θ, φ) = ![r, θ, φ] := by
  ext i
  fin_cases i <;> rfl

theorem integral_eq_spherical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Vec 3 → E} (hf : Integrable f volume) :
    ∫ x : Vec 3, f x =
      ∫ r in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) • f (r • sphDir θ φ) := by
  have h1 : ∫ x : Vec 3, f x = ∫ x in sphMap3 '' sphDom, f x := by
    rw [← setIntegral_univ]
    refine setIntegral_congr_set ?_
    rw [ae_eq_set]
    exact ⟨by rw [← Set.compl_eq_univ_sdiff]; exact sphMap3_image_compl_measure_zero, by simp⟩
  rw [h1, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume sphDom_measurableSet
    (fun p _ => (sphMap3_contDiff.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
    sphMap3_injOn]
  have hpos : ∀ p ∈ sphDom, |(fderiv ℝ sphMap3 p).det| = (p 0) ^ 2 * Real.sin (p 1) := fun p hp => by
    rw [det_fderiv_sphMap3, abs_of_pos (mul_pos (sq_pos_of_pos hp.1)
      (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2.1))]
  rw [setIntegral_congr_fun sphDom_measurableSet fun p hp => by rw [hpos p hp]]

  have hvec : ∀ p : Vec 3, vec3ToTriple p = (p 0, p 1, p 2) := fun p => by
    simp [vec3ToTriple, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
      MeasurableEquiv.funUnique, Fin.tail]
  let S : Set (ℝ × ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hpre : vec3ToTriple ⁻¹' S = sphDom := by
    ext p
    simp [S, sphDom, hvec p, and_assoc]
  have htr : ∫ p in sphDom, ((p 0) ^ 2 * Real.sin (p 1)) • f (sphMap3 p) =
      ∫ q in S, (q.1 ^ 2 * Real.sin q.2.1) • f (q.1 • sphDir q.2.1 q.2.2)
        ∂(volume.prod (volume.prod volume)) := by
    rw [← hpre]
    have hmp := vec3ToTriple_measurePreserving
    have hcomp := (hmp.restrict_preimage hS_meas).integral_comp'
      (g := fun q : ℝ × ℝ × ℝ => (q.1 ^ 2 * Real.sin q.2.1) • f (q.1 • sphDir q.2.1 q.2.2))
    rw [← hcomp]
    refine setIntegral_congr_fun (hpre ▸ sphDom_measurableSet) fun p _ => ?_
    rw [hvec p]; rfl
  rw [htr]
  have hint_dom : IntegrableOn (fun p : Vec 3 => ((p 0) ^ 2 * Real.sin (p 1)) • f (sphMap3 p))
      sphDom volume := by
    have h' := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      sphDom_measurableSet
      (fun p _ => (sphMap3_contDiff.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
      sphMap3_injOn f).mp hf.integrableOn
    exact h'.congr_fun (fun p hp => by dsimp only; rw [hpos p hp]) sphDom_measurableSet
  have hint_S : IntegrableOn (fun q : ℝ × ℝ × ℝ => (q.1 ^ 2 * Real.sin q.2.1) • f (q.1 • sphDir q.2.1 q.2.2))
      S (volume.prod (volume.prod volume)) := by
    have hmp := (vec3ToTriple_measurePreserving.restrict_preimage hS_meas)
    rw [IntegrableOn, ← hmp.integrable_comp_emb vec3ToTriple.measurableEmbedding]
    rw [hpre]
    exact hint_dom.congr_fun (fun p _ => by
      dsimp only [Function.comp_apply]
      rw [hvec p]; rfl) sphDom_measurableSet
  have hmeas_prod : (volume.prod (volume.prod volume)).restrict S =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod
        ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π)))) := by
    simp only [S, ← Measure.prod_restrict]
  unfold IntegrableOn at hint_S
  rw [hmeas_prod] at hint_S ⊢
  rw [MeasureTheory.integral_prod _ hint_S]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hae_int : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun p : ℝ × ℝ => (r ^ 2 * Real.sin p.1) • f (r • sphDir p.1 p.2))
        ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π)))) :=
    hint_S.prod_right_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae_int] with r hr hr_mem
  exact MeasureTheory.integral_prod _ (hr hr_mem)

theorem integral_eq_spherical_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {R : ℝ} (_hR : 0 < R) {f : Vec 3 → E} (hf : Integrable f volume)
    (hsupp : ∀ x : Vec 3, x ∉ closedBallE R → f x = 0) :
    ∫ x : Vec 3, f x =
      ∫ r in Set.Ioo (0 : ℝ) R, ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) • f (r • sphDir θ φ) := by
  rw [integral_eq_spherical hf]
  have hsub : Set.Ioo (0 : ℝ) R ⊆ Set.Ioi (0 : ℝ) := fun _ hr => hr.1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ r : ℝ ∂volume, r ≠ R := by
    rw [ae_iff]; simp
  filter_upwards [hne] with r hr_ne
  by_cases h1 : r ∈ Set.Ioo (0 : ℝ) R
  · rw [Set.indicator_of_mem (hsub h1), Set.indicator_of_mem h1]
  · rw [Set.indicator_of_notMem h1]
    by_cases h2 : r ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h2]
      have hgt : R < r := lt_of_le_of_ne (not_lt.mp fun hlt => h1 ⟨h2, hlt⟩) hr_ne.symm
      have hf0 : ∀ θ φ : ℝ, f (r • sphDir θ φ) = 0 := fun θ φ => by
        apply hsupp
        show ¬ (euclNorm (r • sphDir θ φ) ≤ R)
        have : euclNorm (r • sphDir θ φ) = r := by
          simpa [sphMap3] using euclNorm_sphMap3 (p := ![r, θ, φ]) h2.le
        linarith
      simp [hf0]
    · rw [Set.indicator_of_notMem h2]

lemma integrableOn_inv_euclNorm_closedBallE (R : ℝ) :
    IntegrableOn (fun z : Vec 3 => (euclNorm z)⁻¹) (closedBallE R) volume := by
  by_cases hR : R ≤ 0
  · refine IntegrableOn.mono_set (integrableOn_singleton (x := (0 : Vec 3)) (hx := isCompact_singleton.measure_lt_top)) ?_
    intro z hz
    simp only [mem_singleton_iff]
    have h0 : euclNorm z = 0 := le_antisymm (hz.trans hR) (euclNorm_nonneg z)
    have hsq : euclNormSq z = 0 := by rw [← euclNorm_sq, h0, zero_pow two_ne_zero]
    rw [euclNormSq_eq_euclInner] at hsq
    exact euclInner_self_eq_zero.mp hsq
  push Not at hR
  have hmeas : Measurable (fun z : Vec 3 => (euclNorm z)⁻¹) :=
    (Real.continuous_sqrt.comp euclNormSq_continuous).measurable.inv
  have hsub : closedBallE R ⊆ sphMap3 '' (sphDom ∩ { p : Vec 3 | p 0 ≤ R }) ∪ (sphMap3 '' sphDom)ᶜ := by
    intro z hz
    by_cases hm : z ∈ sphMap3 '' sphDom
    · left
      rcases hm with ⟨p, hp, rfl⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      change euclNorm (sphMap3 p) ≤ R at hz
      rwa [euclNorm_sphMap3 hp.1.le] at hz
    · right; exact hm
  refine IntegrableOn.mono_set ?_ hsub
  refine IntegrableOn.union ?_ (by
    change Integrable _ _
    rw [Measure.restrict_eq_zero.mpr sphMap3_image_compl_measure_zero]
    exact integrable_zero_measure)
  have hdom_meas : MeasurableSet (sphDom ∩ { p : Vec 3 | p 0 ≤ R }) :=
    sphDom_measurableSet.inter (measurableSet_le (measurable_pi_apply 0) measurable_const)
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hdom_meas
    (fun p _ => (sphMap3_contDiff.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
    (sphMap3_injOn.mono inter_subset_left)]
  have hle : ∀ p ∈ sphDom ∩ { p : Vec 3 | p 0 ≤ R },
      ‖|(fderiv ℝ sphMap3 p).det| • (euclNorm (sphMap3 p))⁻¹‖ ≤ R := fun p hp => by
    have hsin_pos : 0 < Real.sin (p 1) := Real.sin_pos_of_pos_of_lt_pi hp.1.2.1 hp.1.2.2.1
    have hdet : |(fderiv ℝ sphMap3 p).det| = (p 0) ^ 2 * Real.sin (p 1) := by
      rw [det_fderiv_sphMap3, abs_of_pos (mul_pos (sq_pos_of_pos hp.1.1) hsin_pos)]
    rw [hdet, euclNorm_sphMap3 hp.1.1.le, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hsin_pos.le) (inv_nonneg.mpr hp.1.1.le))]
    have hsimp : (p 0) ^ 2 * Real.sin (p 1) * (p 0)⁻¹ = p 0 * Real.sin (p 1) := by
      field_simp [hp.1.1.ne']
    rw [hsimp]
    have hpR : p 0 ≤ R := hp.2
    calc
      p 0 * Real.sin (p 1) ≤ p 0 * 1 :=
        mul_le_mul_of_nonneg_left (Real.sin_le_one _) hp.1.1.le
      _ ≤ R := by linarith
  have hfin : volume (sphDom ∩ { p : Vec 3 | p 0 ≤ R }) < ⊤ := by
    let box : Set (Vec 3) := Set.pi Set.univ fun i : Fin 3 =>
      match i with | 0 => Set.Icc 0 R | 1 => Set.Icc 0 π | 2 => Set.Icc 0 (2 * π)
    have hbox_sub : sphDom ∩ { p : Vec 3 | p 0 ≤ R } ⊆ box := fun p hp i _ => by
      fin_cases i
      · exact ⟨hp.1.1.le, hp.2⟩
      · exact ⟨hp.1.2.1.le, hp.1.2.2.1.le⟩
      · exact ⟨hp.1.2.2.2.1.le, hp.1.2.2.2.2.le⟩
    exact lt_of_le_of_lt (measure_mono hbox_sub)
      ((isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).measure_lt_top)
  have : IsFiniteMeasure (volume.restrict (sphDom ∩ { p : Vec 3 | p 0 ≤ R })) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine Integrable.of_bound ?_ R (ae_restrict_of_forall_mem hdom_meas hle)
  have hdet_cont : Continuous (fun p : Vec 3 => |(fderiv ℝ sphMap3 p).det|) := by
    have : (fun p : Vec 3 => |(fderiv ℝ sphMap3 p).det|) = fun p => |(p 0) ^ 2 * Real.sin (p 1)| :=
      funext fun p => by rw [det_fderiv_sphMap3]
    rw [this]
    exact (((continuous_apply 0).pow 2).mul (Real.continuous_sin.comp (continuous_apply 1))).abs
  exact (hdet_cont.aestronglyMeasurable.smul
    (hmeas.comp sphMap3_contDiff.continuous.measurable).aestronglyMeasurable).restrict

lemma integrableOn_inv_euclNormSq_closedBallE (R : ℝ) :
    IntegrableOn (fun z : Vec 3 => (euclNormSq z)⁻¹) (closedBallE R) volume := by
  by_cases hR : R ≤ 0
  · refine IntegrableOn.mono_set (integrableOn_singleton (x := (0 : Vec 3)) (hx := isCompact_singleton.measure_lt_top)) ?_
    intro z hz
    simp only [mem_singleton_iff]
    have h0 : euclNorm z = 0 := le_antisymm (hz.trans hR) (euclNorm_nonneg z)
    have hsq : euclNormSq z = 0 := by rw [← euclNorm_sq, h0, zero_pow two_ne_zero]
    rw [euclNormSq_eq_euclInner] at hsq
    exact euclInner_self_eq_zero.mp hsq
  push Not at hR
  have hmeas : Measurable (fun z : Vec 3 => (euclNormSq z)⁻¹) :=
    euclNormSq_continuous.measurable.inv
  have hsub : closedBallE R ⊆ sphMap3 '' (sphDom ∩ { p : Vec 3 | p 0 ≤ R }) ∪ (sphMap3 '' sphDom)ᶜ := by
    intro z hz
    by_cases hm : z ∈ sphMap3 '' sphDom
    · left
      rcases hm with ⟨p, hp, rfl⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      change euclNorm (sphMap3 p) ≤ R at hz
      rwa [euclNorm_sphMap3 hp.1.le] at hz
    · right; exact hm
  refine IntegrableOn.mono_set ?_ hsub
  refine IntegrableOn.union ?_ (by
    change Integrable _ _
    rw [Measure.restrict_eq_zero.mpr sphMap3_image_compl_measure_zero]
    exact integrable_zero_measure)
  have hdom_meas : MeasurableSet (sphDom ∩ { p : Vec 3 | p 0 ≤ R }) :=
    sphDom_measurableSet.inter (measurableSet_le (measurable_pi_apply 0) measurable_const)
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hdom_meas
    (fun p _ => (sphMap3_contDiff.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
    (sphMap3_injOn.mono inter_subset_left)]
  have hle : ∀ p ∈ sphDom ∩ { p : Vec 3 | p 0 ≤ R },
      ‖|(fderiv ℝ sphMap3 p).det| • (euclNormSq (sphMap3 p))⁻¹‖ ≤ 1 := fun p hp => by
    have hsin_pos : 0 < Real.sin (p 1) := Real.sin_pos_of_pos_of_lt_pi hp.1.2.1 hp.1.2.2.1
    have hdet : |(fderiv ℝ sphMap3 p).det| = (p 0) ^ 2 * Real.sin (p 1) := by
      rw [det_fderiv_sphMap3, abs_of_pos (mul_pos (sq_pos_of_pos hp.1.1) hsin_pos)]
    have hsq : euclNormSq (sphMap3 p) = (p 0) ^ 2 := by
      rw [← euclNorm_sq, euclNorm_sphMap3 hp.1.1.le]
    rw [hdet, hsq, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hsin_pos.le) (inv_nonneg.mpr (sq_nonneg _)))]
    have hsimp : (p 0) ^ 2 * Real.sin (p 1) * ((p 0) ^ 2)⁻¹ = Real.sin (p 1) := by
      field_simp [hp.1.1.ne']
    rw [hsimp]
    exact Real.sin_le_one _
  have hfin : volume (sphDom ∩ { p : Vec 3 | p 0 ≤ R }) < ⊤ := by
    let box : Set (Vec 3) := Set.pi Set.univ fun i : Fin 3 =>
      match i with | 0 => Set.Icc 0 R | 1 => Set.Icc 0 π | 2 => Set.Icc 0 (2 * π)
    have hbox_sub : sphDom ∩ { p : Vec 3 | p 0 ≤ R } ⊆ box := fun p hp i _ => by
      fin_cases i
      · exact ⟨hp.1.1.le, hp.2⟩
      · exact ⟨hp.1.2.1.le, hp.1.2.2.1.le⟩
      · exact ⟨hp.1.2.2.2.1.le, hp.1.2.2.2.2.le⟩
    exact lt_of_le_of_lt (measure_mono hbox_sub)
      ((isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).measure_lt_top)
  have : IsFiniteMeasure (volume.restrict (sphDom ∩ { p : Vec 3 | p 0 ≤ R })) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine Integrable.of_bound ?_ 1 (ae_restrict_of_forall_mem hdom_meas hle)
  have hdet_cont : Continuous (fun p : Vec 3 => |(fderiv ℝ sphMap3 p).det|) := by
    have : (fun p : Vec 3 => |(fderiv ℝ sphMap3 p).det|) = fun p => |(p 0) ^ 2 * Real.sin (p 1)| :=
      funext fun p => by rw [det_fderiv_sphMap3]
    rw [this]
    exact (((continuous_apply 0).pow 2).mul (Real.continuous_sin.comp (continuous_apply 1))).abs
  exact (hdet_cont.aestronglyMeasurable.smul
    (hmeas.comp sphMap3_contDiff.continuous.measurable).aestronglyMeasurable).restrict

def householderToE2 (v : EuclVec) (_hv : ‖v‖ = 1) : EuclVec ≃ₗᵢ[ℝ] EuclVec :=
  let e2 : EuclVec := toE3 (eVec 2)
  if hve : v = e2 then LinearIsometryEquiv.refl ℝ EuclVec
  else
    let w : EuclVec := v - e2
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hve
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let f : EuclVec →ₗ[ℝ] EuclVec :=
      { toFun := fun x => x - ((2 * ⟪x, w⟫) / ‖w‖ ^ 2) • w
        map_add' := fun x y => by
          rw [inner_add_left, mul_add, add_div, add_smul]; abel
        map_smul' := fun c x => by
          simp only [RingHom.id_apply, inner_smul_left, conj_trivial]
          rw [show 2 * (c * ⟪x, w⟫) / ‖w‖ ^ 2 = c * (2 * ⟪x, w⟫ / ‖w‖ ^ 2) by ring,
            mul_smul, ← smul_sub] }
    have hinv : ∀ x : EuclVec, f (f x) = x := fun x => by
      change (x - ((2 * ⟪x, w⟫) / ‖w‖ ^ 2) • w) -
          ((2 * ⟪x - ((2 * ⟪x, w⟫) / ‖w‖ ^ 2) • w, w⟫) / ‖w‖ ^ 2) • w = x
      rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      have h1 : 2 * (⟪x, w⟫ - 2 * ⟪x, w⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪x, w⟫ / ‖w‖ ^ 2) := by
        field_simp [hw_sq_pos.ne']
        ring
      rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x : EuclVec, ‖f x‖ = ‖x‖ := fun x => by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        set c : ℝ := (2 * ⟪x, w⟫) / ‖w‖ ^ 2
        change ⟪x - c • w, x - c • w⟫ = ⟪x, x⟫
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            conj_trivial, real_inner_comm w x, real_inner_self_eq_norm_sq]
        dsimp only [c]
        rw [real_inner_comm w x, real_inner_self_eq_norm_sq]
        field_simp [hw_sq_pos.ne']
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    { toLinearEquiv :=
        { toFun := f
          invFun := f
          map_add' := f.map_add
          map_smul' := f.map_smul
          left_inv := hinv
          right_inv := hinv }
      norm_map' := hnorm }

lemma householderToE2_apply_e2 (v : EuclVec) (hv : ‖v‖ = 1) :
    householderToE2 v hv (toE3 (eVec 2)) = v := by
  let e2 : EuclVec := toE3 (eVec 2)
  have he2_norm : ‖e2‖ = 1 := by
    rw [norm_toE3, euclNorm]; unfold euclNormSq; simp [eVec, Fin.sum_univ_three]
  unfold householderToE2
  dsimp only
  split_ifs with hve
  · simp [hve]
  · change e2 - ((2 * ⟪e2, v - e2⟫) / ‖v - e2‖ ^ 2) • (v - e2) = v
    have hw_ne : v - e2 ≠ 0 := sub_ne_zero.mpr hve
    have hw_sq_pos : 0 < ‖v - e2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hdot : ‖v - e2‖ ^ 2 = -2 * ⟪e2, v - e2⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hv, he2_norm, real_inner_comm v e2]
      ring
    have hne : ⟪e2, v - e2⟫ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdot; linarith
    have hcoeff : (2 * ⟪e2, v - e2⟫) / ‖v - e2‖ ^ 2 = -1 := by
      rw [hdot]; field_simp [hne]
    rw [hcoeff, neg_one_smul, sub_neg_eq_add]
    abel

lemma householderToE2_measurePreserving (v : EuclVec) (hv : ‖v‖ = 1) :
    MeasurePreserving (householderToE2 v hv) volume volume :=
  (householderToE2 v hv).measurePreserving

end Gromov.Physics.Einstein.FlatCorrection
end
