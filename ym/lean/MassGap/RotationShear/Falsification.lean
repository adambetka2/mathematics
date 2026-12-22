module

public import MassGap.RotationShear.Contraction
public import MassGap.RotationShear.SpectralSumRule
public import MassGap.RotationShear.CriticalWindow
public import MassGap.Infrared.Discriminating
public import MassGap.Bending.GaussCost.MatrixValley

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Real Finset
open scoped ContDiff
open YMMassGap.ContinuumTarget YMMassGap.ContinuumTarget.Assembly
open YMMassGap.Bending YMMassGap.Vacuum
open YMMassGap.Bending.GaussCost.MatrixValley
open YMMassGap.Infrared

namespace YMMassGap.RotationShear

def euclNormSq4 (x : Fin 4 → ℝ) : ℝ := ∑ μ : Fin 4, (x μ) ^ 2

def freeProp4 (x : Fin 4 → ℝ) : ℝ := 1 / (4 * Real.pi ^ 2 * euclNormSq4 x)

def pderiv4 (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x μ t)) (x μ)

def timeSep (L : ℝ) : Fin 4 → ℝ := ![L, 0, 0, 0]

lemma euclNormSq4_update (x : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) :
    euclNormSq4 (Function.update x μ t) = euclNormSq4 x - (x μ) ^ 2 + t ^ 2 := by
  unfold euclNormSq4
  fin_cases μ <;> simp [Fin.sum_univ_four] <;> ring

lemma hasDerivAt_euclNormSq4 (x : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => euclNormSq4 (Function.update x μ t)) (2 * x μ) (x μ) := by
  have hfun : (fun t : ℝ => euclNormSq4 (Function.update x μ t)) =
      fun t => (euclNormSq4 x - (x μ) ^ 2) + t ^ 2 := funext (euclNormSq4_update x μ)
  rw [hfun]
  have h := (hasDerivAt_const (x μ) (euclNormSq4 x - (x μ) ^ 2)).add (hasDerivAt_pow 2 (x μ))
  convert h using 1
  ring

lemma euclNormSq4_timeSep (L : ℝ) : euclNormSq4 (timeSep L) = L ^ 2 := by
  unfold euclNormSq4 timeSep
  simp [Fin.sum_univ_four]

theorem pderiv4_freeProp4 (α : Fin 4) {x : Fin 4 → ℝ} (hx : euclNormSq4 x ≠ 0) :
    pderiv4 α freeProp4 x = -x α / (2 * Real.pi ^ 2 * euclNormSq4 x ^ 2) := by
  change deriv (fun t : ℝ => 1 / (4 * Real.pi ^ 2 * euclNormSq4 (Function.update x α t))) (x α) = _
  have hden : HasDerivAt (fun t : ℝ => 4 * Real.pi ^ 2 * euclNormSq4 (Function.update x α t))
      (4 * Real.pi ^ 2 * (2 * x α)) (x α) :=
    (hasDerivAt_euclNormSq4 x α).const_mul (4 * Real.pi ^ 2)
  have hne : 4 * Real.pi ^ 2 * euclNormSq4 x ≠ 0 := by
    have hpi : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hx
  have hinv := (hasDerivAt_const (x α) (1 : ℝ)).fun_div hden (by simpa [Function.update_eq_self] using hne)
  rw [hinv.deriv]
  simp only [Function.update_eq_self]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hx]
  ring

theorem pderiv4_pderiv4_freeProp4 (β α : Fin 4) {x : Fin 4 → ℝ} (hx : euclNormSq4 x ≠ 0) :
    pderiv4 β (pderiv4 α freeProp4) x =
      (4 * x α * x β - (if α = β then 1 else 0) * euclNormSq4 x) /
        (2 * Real.pi ^ 2 * euclNormSq4 x ^ 3) := by
  let G1 : (Fin 4 → ℝ) → ℝ := fun y => -y α / (2 * Real.pi ^ 2 * euclNormSq4 y ^ 2)
  have hloc : (fun t : ℝ => pderiv4 α freeProp4 (Function.update x β t)) =ᶠ[𝓝 (x β)]
      fun t : ℝ => G1 (Function.update x β t) := by
    have hcont : Continuous (fun t : ℝ => euclNormSq4 (Function.update x β t)) := by
      have hfun : (fun t : ℝ => euclNormSq4 (Function.update x β t)) =
          fun t => (euclNormSq4 x - (x β) ^ 2) + t ^ 2 := funext (euclNormSq4_update x β)
      rw [hfun]; fun_prop
    have hmem : ∀ᶠ t in 𝓝 (x β), euclNormSq4 (Function.update x β t) ≠ 0 := by
      have h0 : euclNormSq4 (Function.update x β (x β)) ≠ 0 := by
        simpa [Function.update_eq_self] using hx
      exact hcont.continuousAt.eventually_ne h0
    filter_upwards [hmem] with t ht
    exact pderiv4_freeProp4 α ht
  change deriv (fun t : ℝ => pderiv4 α freeProp4 (Function.update x β t)) (x β) = _
  rw [hloc.deriv_eq]
  have hnum : HasDerivAt (fun t : ℝ => -(Function.update x β t α))
      (-(if α = β then (1 : ℝ) else 0)) (x β) := by
    by_cases hαβ : α = β
    · subst hαβ
      have hfun : (fun t : ℝ => -(Function.update x α t α)) = fun t => -t := by
        ext t; simp
      rw [hfun]; simp only [↓reduceIte]; exact (hasDerivAt_id' (x α)).neg
    · have hfun : (fun t : ℝ => -(Function.update x β t α)) = fun _ => -x α := by
        ext t; simp [Function.update_of_ne hαβ]
      rw [hfun]; simp only [hαβ, ↓reduceIte, neg_zero]; exact hasDerivAt_const _ _
  have hden : HasDerivAt (fun t : ℝ => 2 * Real.pi ^ 2 * euclNormSq4 (Function.update x β t) ^ 2)
      (2 * Real.pi ^ 2 * (2 * euclNormSq4 x * (2 * x β))) (x β) := by
    have hsq := ((hasDerivAt_euclNormSq4 x β).pow 2).const_mul (2 * Real.pi ^ 2)
    convert hsq using 1
    simp only [Function.update_eq_self]
    ring
  have hne : 2 * Real.pi ^ 2 * euclNormSq4 (Function.update x β (x β)) ^ 2 ≠ 0 := by
    rw [Function.update_eq_self]
    have hpi : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) (pow_ne_zero 2 hx)
  have hq := hnum.fun_div hden hne
  change deriv (fun t : ℝ => -(Function.update x β t α) /
      (2 * Real.pi ^ 2 * euclNormSq4 (Function.update x β t) ^ 2)) (x β) = _
  rw [hq.deriv]
  simp only [Function.update_eq_self]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hx]
  ring

theorem laplacian_freeProp4_zero {x : Fin 4 → ℝ} (hx : euclNormSq4 x ≠ 0) :
    ∑ μ : Fin 4, pderiv4 μ (pderiv4 μ freeProp4) x = 0 := by
  have hterm : ∀ μ : Fin 4, pderiv4 μ (pderiv4 μ freeProp4) x =
      (4 * (x μ) ^ 2 - euclNormSq4 x) / (2 * Real.pi ^ 2 * euclNormSq4 x ^ 3) := by
    intro μ
    rw [pderiv4_pderiv4_freeProp4 μ μ hx]
    simp only [↓reduceIte, one_mul]
    ring
  simp_rw [hterm, ← Finset.sum_div]
  have hnum : ∑ μ : Fin 4, (4 * (x μ) ^ 2 - euclNormSq4 x) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold euclNormSq4
    ring
  rw [hnum, zero_div]

theorem pderiv4_0_1_1_freeProp4 {x : Fin 4 → ℝ} (hx : euclNormSq4 x ≠ 0) :
    pderiv4 0 (pderiv4 1 (pderiv4 1 freeProp4)) x =
      (2 * x 0 * euclNormSq4 x - 12 * x 0 * (x 1) ^ 2) / (Real.pi ^ 2 * euclNormSq4 x ^ 4) := by
  let G2 : (Fin 4 → ℝ) → ℝ := fun y =>
    (4 * (y 1) ^ 2 - euclNormSq4 y) / (2 * Real.pi ^ 2 * euclNormSq4 y ^ 3)
  have hloc : (fun t : ℝ => pderiv4 1 (pderiv4 1 freeProp4) (Function.update x 0 t)) =ᶠ[𝓝 (x 0)]
      fun t : ℝ => G2 (Function.update x 0 t) := by
    have hcont : Continuous (fun t : ℝ => euclNormSq4 (Function.update x 0 t)) := by
      have hfun : (fun t : ℝ => euclNormSq4 (Function.update x 0 t)) =
          fun t => (euclNormSq4 x - (x 0) ^ 2) + t ^ 2 := funext (euclNormSq4_update x 0)
      rw [hfun]; fun_prop
    have hmem : ∀ᶠ t in 𝓝 (x 0), euclNormSq4 (Function.update x 0 t) ≠ 0 :=
      hcont.continuousAt.eventually_ne (by simpa [Function.update_eq_self] using hx)
    filter_upwards [hmem] with t ht
    rw [pderiv4_pderiv4_freeProp4 1 1 ht]
    dsimp only [G2]; simp only [↓reduceIte, one_mul]; ring
  change deriv (fun t : ℝ => pderiv4 1 (pderiv4 1 freeProp4) (Function.update x 0 t)) (x 0) = _
  rw [hloc.deriv_eq]
  have hnum : HasDerivAt (fun t : ℝ => 4 * (Function.update x 0 t 1) ^ 2 - euclNormSq4 (Function.update x 0 t))
      (-(2 * x 0)) (x 0) := by
    have hfun : (fun t : ℝ => 4 * (Function.update x 0 t 1) ^ 2 - euclNormSq4 (Function.update x 0 t)) =
        fun t => 4 * (x 1) ^ 2 - euclNormSq4 (Function.update x 0 t) := by
      ext t; simp
    rw [hfun]
    simpa using (hasDerivAt_const (x 0) (4 * (x 1) ^ 2)).fun_sub (hasDerivAt_euclNormSq4 x 0)
  have hden : HasDerivAt (fun t : ℝ => 2 * Real.pi ^ 2 * euclNormSq4 (Function.update x 0 t) ^ 3)
      (2 * Real.pi ^ 2 * (3 * euclNormSq4 x ^ 2 * (2 * x 0))) (x 0) := by
    have hc := ((hasDerivAt_euclNormSq4 x 0).pow 3).const_mul (2 * Real.pi ^ 2)
    convert hc using 1
    simp only [Function.update_eq_self]
    ring
  have hne : 2 * Real.pi ^ 2 * euclNormSq4 (Function.update x 0 (x 0)) ^ 3 ≠ 0 := by
    rw [Function.update_eq_self]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sq_pos_of_pos Real.pi_pos).ne') (pow_ne_zero 3 hx)
  have hq := hnum.fun_div hden hne
  change deriv (fun t : ℝ => (4 * (Function.update x 0 t 1) ^ 2 - euclNormSq4 (Function.update x 0 t)) /
      (2 * Real.pi ^ 2 * euclNormSq4 (Function.update x 0 t) ^ 3)) (x 0) = _
  rw [hq.deriv]
  simp only [Function.update_eq_self]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hx]
  ring

theorem pderiv4_0_0_1_1_freeProp4_timeSep {L : ℝ} (hL : 0 < L) :
    pderiv4 0 (pderiv4 0 (pderiv4 1 (pderiv4 1 freeProp4))) (timeSep L) =
      -10 / (Real.pi ^ 2 * L ^ 6) := by
  have hloc : (fun t : ℝ => pderiv4 0 (pderiv4 1 (pderiv4 1 freeProp4)) (Function.update (timeSep L) 0 t)) =ᶠ[𝓝 L]
      fun t : ℝ => 2 * t / (Real.pi ^ 2 * (t ^ 2) ^ 3) := by
    have hmem : ∀ᶠ t in 𝓝 L, t ≠ 0 := eventually_ne_nhds hL.ne'
    filter_upwards [hmem] with t ht
    have hns : euclNormSq4 (Function.update (timeSep L) 0 t) = t ^ 2 := by
      rw [euclNormSq4_update, euclNormSq4_timeSep]; simp [timeSep]
    have hns_ne : euclNormSq4 (Function.update (timeSep L) 0 t) ≠ 0 := by
      rw [hns]; exact pow_ne_zero 2 ht
    rw [pderiv4_0_1_1_freeProp4 hns_ne, hns]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      timeSep, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, ht]
    ring
  change deriv (fun t : ℝ => pderiv4 0 (pderiv4 1 (pderiv4 1 freeProp4)) (Function.update (timeSep L) 0 t))
      (timeSep L 0) = _
  have hL0 : timeSep L 0 = L := rfl
  rw [hL0, hloc.deriv_eq]
  have hfun : (fun t : ℝ => 2 * t / (Real.pi ^ 2 * (t ^ 2) ^ 3)) =
      fun t => (2 / Real.pi ^ 2) * (t ^ 5)⁻¹ := by
    ext t
    by_cases ht : t = 0
    · simp [ht]
    · have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, ht]
  have hloc2 : (fun t : ℝ => 2 * t / (Real.pi ^ 2 * (t ^ 2) ^ 3)) =ᶠ[𝓝 L]
      fun t => (2 / Real.pi ^ 2) * (t ^ 5)⁻¹ := Eventually.of_forall (congrFun hfun)
  rw [hloc2.deriv_eq]
  have hd := ((hasDerivAt_pow 5 L).fun_inv (pow_ne_zero 5 hL.ne')).const_mul (2 / Real.pi ^ 2)
  rw [hd.deriv]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hL.ne']
  ring

theorem freeProp4_timeSep_values {L : ℝ} (hL : 0 < L) :
    freeProp4 (timeSep L) = 1 / (4 * Real.pi ^ 2 * L ^ 2) ∧
    pderiv4 0 freeProp4 (timeSep L) = -1 / (2 * Real.pi ^ 2 * L ^ 3) ∧
    pderiv4 0 (pderiv4 0 freeProp4) (timeSep L) = 3 / (2 * Real.pi ^ 2 * L ^ 4) ∧
    (∀ k : Fin 4, k ≠ 0 → pderiv4 k (pderiv4 k freeProp4) (timeSep L) = -1 / (2 * Real.pi ^ 2 * L ^ 4)) ∧
    (∀ α β : Fin 4, α ≠ β → pderiv4 β (pderiv4 α freeProp4) (timeSep L) = 0) ∧
    pderiv4 0 (pderiv4 1 (pderiv4 1 freeProp4)) (timeSep L) = 2 / (Real.pi ^ 2 * L ^ 5) ∧
    pderiv4 0 (pderiv4 0 (pderiv4 1 (pderiv4 1 freeProp4))) (timeSep L) = -10 / (Real.pi ^ 2 * L ^ 6) := by
  have hx : euclNormSq4 (timeSep L) ≠ 0 := by rw [euclNormSq4_timeSep]; exact pow_ne_zero 2 hL.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, pderiv4_0_0_1_1_freeProp4_timeSep hL⟩
  · unfold freeProp4; rw [euclNormSq4_timeSep]
  · rw [pderiv4_freeProp4 0 hx, euclNormSq4_timeSep]
    change -L / (2 * Real.pi ^ 2 * (L ^ 2) ^ 2) = -1 / (2 * Real.pi ^ 2 * L ^ 3)
    field_simp [hpi, hL.ne']
  · rw [pderiv4_pderiv4_freeProp4 0 0 hx, euclNormSq4_timeSep]
    simp only [↓reduceIte, one_mul, timeSep, Matrix.cons_val_zero]
    field_simp [hpi, hL.ne']; ring
  · intro k hk
    rw [pderiv4_pderiv4_freeProp4 k k hx, euclNormSq4_timeSep]
    have hxk : timeSep L k = 0 := by fin_cases k <;> simp_all [timeSep]
    rw [hxk]; simp only [↓reduceIte, one_mul, mul_zero, zero_sub]
    field_simp [hpi, hL.ne']
  · intro α β hαβ
    rw [pderiv4_pderiv4_freeProp4 β α hx, euclNormSq4_timeSep]
    have hprod : timeSep L α * timeSep L β = 0 := by
      fin_cases α <;> fin_cases β <;> simp_all [timeSep]
    simp only [hαβ, ↓reduceIte, zero_mul, sub_zero]
    rw [show 4 * timeSep L α * timeSep L β = 4 * (timeSep L α * timeSep L β) by ring,
      hprod, mul_zero, zero_div]
  · rw [pderiv4_0_1_1_freeProp4 hx, euclNormSq4_timeSep]
    simp only [timeSep, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hpi, hL.ne']; ring

def maxwellFieldCov (μ ν ρ σ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  -(if ν = σ then 1 else 0) * pderiv4 μ (pderiv4 ρ freeProp4) x +
   (if ν = ρ then 1 else 0) * pderiv4 μ (pderiv4 σ freeProp4) x +
   (if μ = σ then 1 else 0) * pderiv4 ν (pderiv4 ρ freeProp4) x -
   (if μ = ρ then 1 else 0) * pderiv4 ν (pderiv4 σ freeProp4) x

theorem maxwellFieldCov_timeSep {L : ℝ} (hL : 0 < L) {i j : Fin 4}
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    maxwellFieldCov 0 i 0 j (timeSep L) = -(if i = j then 1 else 0) / (Real.pi ^ 2 * L ^ 4) ∧
    maxwellFieldCov 1 i 1 j (timeSep L) = (if i = j then 1 else 0) / (Real.pi ^ 2 * L ^ 4) ∧
    maxwellFieldCov 0 i 1 j (timeSep L) = 0 := by
  have ⟨_, _, h00, hkk, hoff, _, _⟩ := freeProp4_timeSep_values hL
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold maxwellFieldCov
    simp only [hi0, hj0.symm, ↓reduceIte, zero_mul, add_zero, one_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, h00, hkk i hi0]
      field_simp [hpi, hL.ne']; ring
    · simp only [hij, ↓reduceIte, zero_mul, neg_zero, zero_div, hoff j i (Ne.symm hij), sub_zero]
  · unfold maxwellFieldCov
    simp only [hi1, hj1.symm, ↓reduceIte, zero_mul, add_zero, one_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hkk 1 (by decide), hkk i hi0]
      field_simp [hpi, hL.ne']; ring
    · simp only [hij, ↓reduceIte, zero_mul, neg_zero, zero_div, hoff j i (Ne.symm hij), sub_zero]
  · unfold maxwellFieldCov
    simp only [hi1, hj0.symm, show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte,
      zero_mul, add_zero, sub_zero, hoff 1 0 (by decide), mul_zero]

def maxwellShearTwoPoint (d_A : ℕ) (L : ℝ) : ℝ :=
  (d_A : ℝ) *
    ((maxwellFieldCov 0 2 0 2 (timeSep L) * maxwellFieldCov 1 2 1 2 (timeSep L) +
      maxwellFieldCov 0 2 1 2 (timeSep L) * maxwellFieldCov 1 2 0 2 (timeSep L)) +
     (maxwellFieldCov 0 3 0 3 (timeSep L) * maxwellFieldCov 1 3 1 3 (timeSep L) +
      maxwellFieldCov 0 3 1 3 (timeSep L) * maxwellFieldCov 1 3 0 3 (timeSep L)))

theorem maxwellShearTwoPoint_exact (d_A : ℕ) {L : ℝ} (hL : 0 < L) :
    maxwellShearTwoPoint d_A L = -2 * (d_A : ℝ) / (Real.pi ^ 4 * L ^ 8) ∧
    -(L ^ 8 * maxwellShearTwoPoint d_A L) = 2 * (d_A : ℝ) / Real.pi ^ 4 := by
  have h2 := maxwellFieldCov_timeSep hL (i := 2) (j := 2) (by decide) (by decide) (by decide) (by decide)
  have h3 := maxwellFieldCov_timeSep hL (i := 3) (j := 3) (by decide) (by decide) (by decide) (by decide)
  unfold maxwellShearTwoPoint
  rw [h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2]
  simp only [↓reduceIte, zero_mul, add_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine ⟨by field_simp [hpi, hL.ne']; ring, by field_simp [hpi, hL.ne']; ring⟩

def canonicalScalarShearTwoPoint (L : ℝ) : ℝ :=
  (-pderiv4 0 (pderiv4 0 freeProp4) (timeSep L)) * (-pderiv4 1 (pderiv4 1 freeProp4) (timeSep L)) +
  (-pderiv4 0 (pderiv4 1 freeProp4) (timeSep L)) * (-pderiv4 1 (pderiv4 0 freeProp4) (timeSep L))

def improvedScalarShearTwoPoint (L : ℝ) : ℝ :=
  (4 / 9 : ℝ) * canonicalScalarShearTwoPoint L +
  (-(2 / 9 : ℝ)) * (pderiv4 0 freeProp4 (timeSep L) * pderiv4 0 (pderiv4 1 (pderiv4 1 freeProp4)) (timeSep L)) +
  (-(2 / 9 : ℝ)) * ((-pderiv4 0 freeProp4 (timeSep L)) * (-pderiv4 0 (pderiv4 1 (pderiv4 1 freeProp4)) (timeSep L))) +
  (1 / 9 : ℝ) * (freeProp4 (timeSep L) * pderiv4 0 (pderiv4 0 (pderiv4 1 (pderiv4 1 freeProp4))) (timeSep L))

theorem freeScalarShearTwoPoint_exact {L : ℝ} (hL : 0 < L) :
    canonicalScalarShearTwoPoint L = -3 / (4 * Real.pi ^ 4 * L ^ 8) ∧
    improvedScalarShearTwoPoint L = -1 / (6 * Real.pi ^ 4 * L ^ 8) ∧
    -(L ^ 8 * improvedScalarShearTwoPoint L) = 1 / (6 * Real.pi ^ 4) ∧
    maxwellShearTwoPoint 1 L = 12 * improvedScalarShearTwoPoint L := by
  have ⟨hG, h0, h00, hkk, hoff, h011, h0011⟩ := freeProp4_timeSep_values hL
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hcan : canonicalScalarShearTwoPoint L = -3 / (4 * Real.pi ^ 4 * L ^ 8) := by
    unfold canonicalScalarShearTwoPoint
    rw [h00, hkk 1 (by decide), hoff 1 0 (by decide), hoff 0 1 (by decide)]
    field_simp [hpi, hL.ne']; ring
  have himp : improvedScalarShearTwoPoint L = -1 / (6 * Real.pi ^ 4 * L ^ 8) := by
    unfold improvedScalarShearTwoPoint
    rw [hcan, hG, h0, h011, h0011]
    field_simp [hpi, hL.ne']; ring
  have hscale : -(L ^ 8 * improvedScalarShearTwoPoint L) = 1 / (6 * Real.pi ^ 4) := by
    rw [himp]; field_simp [hpi, hL.ne']
  have hratio : maxwellShearTwoPoint 1 L = 12 * improvedScalarShearTwoPoint L := by
    rw [(maxwellShearTwoPoint_exact 1 hL).1, himp]
    simp only [Nat.cast_one]
    field_simp [hpi, hL.ne']; ring
  exact ⟨hcan, himp, hscale, hratio⟩

theorem maxwell_traceless_fails_traceLaw
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g : Gauge} {S : Sector H} {F : Fields g S} (T : Stress F)
    (hBel : ∀ (i : Index) (P : Gromov.Physics.YangMills.YMField 4 g.d),
      ContDiff ℝ ∞ P → ∀ x,
        (T.B i i).val (g.jet P x) = (belinfantePlusTrace g 0 i i).val (g.jet P x)) :
    (∀ (f : Test) (v : F.D), T.trace f v = 0) ∧ ¬ T.TraceLaw := by
  have htraceless : ∀ (P : Gromov.Physics.YangMills.YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
      ∑ i : Index, sign i * (T.B i i).val (g.jet P x) = 0 := by
    intro P hP x
    have heq : (∑ i : Index, sign i * (T.B i i).val (g.jet P x)) =
        ∑ i : Index, sign i * (belinfantePlusTrace g 0 i i).val (g.jet P x) :=
      Finset.sum_congr rfl fun i _ => by rw [hBel i P hP x]
    rw [heq, belinfantePlusTrace_trace]
    ring
  exact ⟨Stress.trace_eq_zero_of_traceless T htraceless,
    Stress.traceless_impossible T htraceless⟩

theorem floor_escapes_smallMean {u : ℝ → ℝ} {L₀ c : ℝ}
    (hL₀ : 0 < L₀) (hc : (1 : ℝ) / 10 ^ 25 < c)
    (hfloor : ∀ L > 0, c ≤ u L) :
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) := by
  have hc_pos : 0 < c := lt_trans (by positivity) hc
  constructor
  · intro h0
    obtain ⟨j, hj⟩ := (h0.eventually (gt_mem_nhds hc_pos)).exists
    have hle := hfloor (L₀ * (2 : ℝ) ^ j) (by positivity)
    linarith
  · intro hmean
    obtain ⟨n, hn1, hsum⟩ := frequently_atTop.mp hmean 1
    have hlow : (n : ℝ) * c ≤ ∑ j ∈ Finset.range n, u (L₀ * (2 : ℝ) ^ j) := by
      calc
        (n : ℝ) * c = ∑ _j ∈ Finset.range n, c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range n, u (L₀ * (2 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j _ => hfloor _ (by positivity)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hstrict : (n : ℝ) / 10 ^ 25 < (n : ℝ) * c := by
      have hm := mul_lt_mul_of_pos_left hc hn_pos
      rwa [mul_one_div] at hm
    linarith

theorem maxwell_derived_shear_escapes_smallMean {u : ℝ → ℝ} {L₀ : ℝ} {d_A : ℕ}
    (hL₀ : 0 < L₀) (hd : 0 < d_A) (hu_nn : ∀ L > 0, 0 ≤ u L)
    (hOS : ∀ L > 0, -(L ^ 8 * maxwellShearTwoPoint d_A L) ≤ u L ^ 2) :
    (∀ L > 0, Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ≤ u L) ∧
    (1 : ℝ) / 10 ^ 25 < Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ∧
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) := by
  have hfloor : ∀ L > 0, Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ≤ u L := by
    intro L hL
    have h1 := hOS L hL
    rw [(maxwellShearTwoPoint_exact d_A hL).2] at h1
    rw [← Real.sqrt_sq (hu_nn L hL)]
    exact Real.sqrt_le_sqrt h1
  have hpi4 : Real.pi ^ 4 < 256 := by
    have h1 : Real.pi ^ 4 < (4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by norm_num)
    norm_num at h1
    exact h1
  have hd1 : (1 : ℝ) ≤ (d_A : ℝ) := by exact_mod_cast hd
  have hrad : ((1 : ℝ) / 10 ^ 25) ^ 2 < 2 * (d_A : ℝ) / Real.pi ^ 4 := by
    rw [lt_div_iff₀ (pow_pos Real.pi_pos 4)]
    have hsmall : ((1 : ℝ) / 10 ^ 25) ^ 2 * 256 < 2 := by norm_num
    nlinarith [sq_nonneg ((1 : ℝ) / 10 ^ 25)]
  have hc : (1 : ℝ) / 10 ^ 25 < Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 25)]
    exact Real.sqrt_lt_sqrt (by positivity) hrad
  have hcomb := floor_escapes_smallMean hL₀ hc hfloor
  exact ⟨hfloor, hc, hcomb.1, hcomb.2⟩

theorem maxwell_shear_floor_escapes_smallMean {u : ℝ → ℝ} {L₀ : ℝ} {d_A : ℕ}
    (hL₀ : 0 < L₀) (hd : 0 < d_A)
    (hfloor : ∀ L > 0, Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ≤ u L) :
    (1 : ℝ) / 10 ^ 25 < Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ∧
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) := by
  have h := maxwell_derived_shear_escapes_smallMean hL₀ hd
    (fun L hL => (Real.sqrt_nonneg _).trans (hfloor L hL))
    (fun L hL => by
      rw [(maxwellShearTwoPoint_exact d_A hL).2]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hfloor L hL) 2
      rwa [Real.sq_sqrt (by positivity)] at hsq)
  exact h.2

theorem maxwell_escapes_rotation_shear_contraction
    {g : Gauge} {R : Reference g} {Q : Theory R}
    (S : RotationShearSystem Q) {d_A : ℕ} (hd : 0 < d_A)
    (hfloor : ∀ L > 0, Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ≤ S.u L) :
    1 ≤ contractionConst S.A S.O S.D := by
  by_contra! hlt
  have htend := tendsto_zero_of_contraction_lt_one S.hℓ S.hL₀
    (contractionConst_nonneg S.hA) hlt S.u_nonneg S.base_bound S.split_step S.pad_mono
  exact (maxwell_shear_floor_escapes_smallMean S.hL₀ hd hfloor).2.1 htend

theorem maxwell_abelian_WVal_zero (X : Conf9)
    (hAb : ∃ (e : Fin 3 → ℝ) (c : Fin 3 → ℝ), ∀ i : Fin 3, vec3 X i = fun a => c i * e a) :
    WVal X = 0 := by
  obtain ⟨e, c, hX⟩ := hAb
  have hcross : ∀ i j : Fin 3, cross3 (vec3 X i) (vec3 X j) = fun _ => 0 := by
    intro i j
    funext a
    rw [hX i, hX j]
    fin_cases a <;> simp [cross3] <;> ring
  unfold WVal
  rw [hcross 0 1, hcross 0 2, hcross 1 2]
  simp [normSq3, dot3]

theorem maxwell_transverse_escapes_mass (k e : Gromov.Physics.Vec 3)
    (horth : k ⬝ᵥ e = 0) (he : e ⬝ᵥ e = 1)
    {μ μC Meff : ℝ} {rC : ℝ → ℝ} (hM : 0 < Meff)
    (hC : ∀ q > 0, |μ * q ^ 2 - (Meff + μC * q ^ 2)| ≤ rC q) :
    (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (k i * e j - k j * e i) ^ 2 = k ⬝ᵥ k ∧
    ¬ Tendsto rC (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine ⟨transverse_plane_wave_magnetic_sq k e horth he, ?_⟩
  have hincomp := @transverse_k_to_zero_incompatibility
    (fun q => μ * q ^ 2) (fun _ => 0) rC μ μC Meff hM (fun q _ => by simp) hC
  simpa only [zero_add] using hincomp.2

def improvedScalarStress (dφ : Index → ℝ) (ddφ : Index → Index → ℝ) (φ : ℝ)
    (μ ν : Index) : ℝ :=
  let gradSq := ∑ α : Index, sign α * (dφ α) ^ 2
  let boxφ := ∑ α : Index, sign α * ddφ α α
  dφ μ * dφ ν - (1 / 2 : ℝ) * eta μ ν * gradSq -
    (1 / 6 : ℝ) * (2 * dφ μ * dφ ν + 2 * φ * ddφ μ ν -
      eta μ ν * (2 * gradSq + 2 * φ * boxφ))

theorem free_scalar_improved_traceless (dφ : Index → ℝ) (ddφ : Index → Index → ℝ) (φ : ℝ) :
    ∑ μ : Index, sign μ * improvedScalarStress dφ ddφ φ μ μ =
      φ * (∑ α : Index, sign α * ddφ α α) := by
  unfold improvedScalarStress eta
  simp [Fin.sum_univ_four, sign]
  ring

theorem free_scalar_improved_trace_zero_on_shell (dφ : Index → ℝ) (ddφ : Index → Index → ℝ) (φ : ℝ)
    (hKG : ∑ α : Index, sign α * ddφ α α = 0) :
    ∑ μ : Index, sign μ * improvedScalarStress dφ ddφ φ μ μ = 0 := by
  rw [free_scalar_improved_traceless, hKG, mul_zero]

theorem free_scalar_derived_shear_escapes_smallMean {u : ℝ → ℝ} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (hu_nn : ∀ L > 0, 0 ≤ u L)
    (hOS : ∀ L > 0, -(L ^ 8 * improvedScalarShearTwoPoint L) ≤ u L ^ 2) :
    (∀ L > 0, Real.sqrt (1 / (6 * Real.pi ^ 4)) ≤ u L) ∧
    (1 : ℝ) / 10 ^ 25 < Real.sqrt (1 / (6 * Real.pi ^ 4)) ∧
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) := by
  have hfloor : ∀ L > 0, Real.sqrt (1 / (6 * Real.pi ^ 4)) ≤ u L := by
    intro L hL
    have h1 := hOS L hL
    rw [(freeScalarShearTwoPoint_exact hL).2.2.1] at h1
    rw [← Real.sqrt_sq (hu_nn L hL)]
    exact Real.sqrt_le_sqrt h1
  have hpi4 : Real.pi ^ 4 < 256 := by
    have h1 : Real.pi ^ 4 < (4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by norm_num)
    norm_num at h1
    exact h1
  have hrad : ((1 : ℝ) / 10 ^ 25) ^ 2 < 1 / (6 * Real.pi ^ 4) := by
    rw [lt_div_iff₀ (by positivity : 0 < 6 * Real.pi ^ 4)]
    have hsmall : ((1 : ℝ) / 10 ^ 25) ^ 2 * (6 * 256) < 1 := by norm_num
    nlinarith [sq_nonneg ((1 : ℝ) / 10 ^ 25)]
  have hc : (1 : ℝ) / 10 ^ 25 < Real.sqrt (1 / (6 * Real.pi ^ 4)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 25)]
    exact Real.sqrt_lt_sqrt (by positivity) hrad
  have hcomb := floor_escapes_smallMean hL₀ hc hfloor
  exact ⟨hfloor, hc, hcomb.1, hcomb.2⟩

theorem free_scalar_shear_floor_escapes_smallMean {u : ℝ → ℝ} {L₀ : ℝ}
    (hL₀ : 0 < L₀)
    (hfloor : ∀ L > 0, Real.sqrt (1 / (6 * Real.pi ^ 4)) ≤ u L) :
    (1 : ℝ) / 10 ^ 25 < Real.sqrt (1 / (6 * Real.pi ^ 4)) ∧
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) := by
  have h := free_scalar_derived_shear_escapes_smallMean hL₀
    (fun L hL => (Real.sqrt_nonneg _).trans (hfloor L hL))
    (fun L hL => by
      rw [(freeScalarShearTwoPoint_exact hL).2.2.1]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hfloor L hL) 2
      rwa [Real.sq_sqrt (by positivity)] at hsq)
  exact h.2

theorem free_scalar_escapes_rotation_shear_contraction
    {g : Gauge} {R : Reference g} {Q : Theory R}
    (S : RotationShearSystem Q)
    (hfloor : ∀ L > 0, Real.sqrt (1 / (6 * Real.pi ^ 4)) ≤ S.u L) :
    1 ≤ contractionConst S.A S.O S.D := by
  by_contra! hlt
  have htend := tendsto_zero_of_contraction_lt_one S.hℓ S.hL₀
    (contractionConst_nonneg S.hA) hlt S.u_nonneg S.base_bound S.split_step S.pad_mono
  exact (free_scalar_shear_floor_escapes_smallMean S.hL₀ hfloor).2.1 htend

def freeScalarSpectrum : Spectrum where
  μ := volume.restrict (Ioi (0 : ℝ))
  edge := 0
  cut := 0
  cut_nonneg := le_rfl
  nonneg := le_rfl
  lower := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    exact hE.le
  thick := by
    intro B hB
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm]
    change 0 < volume (Ioc (0 : ℝ) B)
    rw [Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_pos.mpr hB
  finite := by
    intro t ht
    have h := integrableOn_exp_mul_Ioi (a := -t) (by linarith) (0 : ℝ)
    simpa [IntegrableOn] using h

theorem freeScalarSpectrum_excited : freeScalarSpectrum.Excited :=
  ae_restrict_mem measurableSet_Ioi

theorem freeScalarSpectrum_D {t : ℝ} (ht : 0 < t) :
    freeScalarSpectrum.D t = 1 / t := by
  change ∫ E in Ioi (0 : ℝ), exp (-t * E) = 1 / t
  let F : ℝ → ℝ := fun E => -exp (-t * E) / t
  have hderiv : ∀ E ∈ Ioi (0 : ℝ), HasDerivAt F (exp (-t * E)) E := by
    intro E _
    have harg : HasDerivAt (fun x : ℝ => -t * x) (-t) E := by
      simpa using (hasDerivAt_id' E).const_mul (-t)
    have h1 := (harg.exp.neg).div_const t
    convert h1 using 1
    field_simp [ht.ne']
  have hcont : ContinuousAt F 0 := by unfold F; fun_prop
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun E : ℝ => -t * E) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_id
    have hexp : Tendsto (fun E : ℝ => exp (-t * E)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [F] using hexp.neg.div_const t
  have hint : IntegrableOn (fun E : ℝ => exp (-t * E)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (a := -t) (by linarith) (0 : ℝ)
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv hint htend
  rw [hval]
  simp only [F, mul_zero, exp_zero, zero_sub, neg_div, neg_neg]

theorem freeScalarSpectrum_moments :
    (∀ t > 0, freeScalarSpectrum.N t = 1 / t ^ 2) ∧
    (∀ t > 0, freeScalarSpectrum.M t = 1 / t) ∧
    Tendsto freeScalarSpectrum.M atTop (𝓝 0) := by
  have hN : ∀ t > 0, freeScalarSpectrum.N t = 1 / t ^ 2 := by
    intro t ht
    have hderiv_spec : HasDerivAt freeScalarSpectrum.D (-freeScalarSpectrum.N t) t :=
      freeScalarSpectrum.deriv ht
    have hderiv_inv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / t ^ 2)) t := by
      have h1 := hasDerivAt_inv ht.ne'
      convert h1 using 1
      · funext x; exact one_div x
      · ring
    have heq : freeScalarSpectrum.D =ᶠ[𝓝 t] fun x : ℝ => 1 / x := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact freeScalarSpectrum_D hx
    have hderiv_spec2 : HasDerivAt freeScalarSpectrum.D (-(1 / t ^ 2)) t :=
      hderiv_inv.congr_of_eventuallyEq heq
    have hneg := hderiv_spec.unique hderiv_spec2
    linarith
  have hM : ∀ t > 0, freeScalarSpectrum.M t = 1 / t := by
    intro t ht
    rw [Spectrum.M, hN t ht, freeScalarSpectrum_D ht]
    field_simp [ht.ne']
  have htend : Tendsto freeScalarSpectrum.M atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hM t ht).symm
  exact ⟨hN, hM, htend⟩

theorem freeScalarSpectrum_escapes_flexibility_and_returns
    (E : Experiment freeScalarSpectrum)
    {K : ℝ → ℕ → ℝ} (hm : ∀ t > 0, SelfRotor.Matches (K t) (freeScalarSpectrum.D t)) :
    (∀ δ > 0, ¬ E.Survives δ) ∧ (∀ Δ > 0, ¬ SelfRotor.Drops K Δ) := by
  constructor
  · intro δ hδ hsurv
    have hedge := (E.survives_iff freeScalarSpectrum_excited).mp hsurv
    change δ ≤ 0 at hedge
    linarith
  · intro Δ hΔ ⟨h, hh, hfreq_t⟩
    have hexp_lt : exp (-Δ * h) < 1 := exp_lt_one_iff.mpr (by nlinarith)
    have hrat_lim : Tendsto (fun t : ℝ => t / (t + h)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ => 1 / (1 + h / t)) atTop (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
          (by norm_num)
      rw [add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hth : t + h ≠ 0 := by linarith
      field_simp [ht.ne', hth]
    have hgap_t : ∀ᶠ t : ℝ in atTop, 0 < t ∧ exp (-Δ * h) < t / (t + h) :=
      (eventually_gt_atTop (0 : ℝ)).and (hrat_lim.eventually_const_lt hexp_lt)
    obtain ⟨t, hfreq_n, ht, hlt⟩ := (hfreq_t.and_eventually hgap_t).exists
    have hlim_th := SelfRotor.cumulant_limit (hm (t + h) (by linarith))
    have hlim_t := (SelfRotor.cumulant_limit (hm t ht)).const_mul (exp (-Δ * h))
    rw [freeScalarSpectrum_D (by linarith)] at hlim_th
    rw [freeScalarSpectrum_D ht] at hlim_t
    have hstrict : exp (-Δ * h) * (1 / t) < 1 / (t + h) := by
      have hth : 0 < t + h := by linarith
      rw [lt_div_iff₀ hth] at hlt
      have hdiv := div_lt_div_of_pos_right hlt (mul_pos ht hth)
      have hl2 : exp (-Δ * h) * (t + h) / (t * (t + h)) = exp (-Δ * h) * (1 / t) := by
        field_simp [ht.ne', hth.ne']
      have hr2 : t / (t * (t + h)) = 1 / (t + h) := by
        field_simp [ht.ne', hth.ne']
      rwa [hl2, hr2] at hdiv
    have hsub := hlim_th.sub hlim_t
    obtain ⟨n, hle, hpos⟩ := (hfreq_n.and_eventually
      (hsub.eventually_const_lt (sub_pos.mpr hstrict))).exists
    linarith

theorem gapless_probe_escapes_predictionTest
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : F.Predictions) {spacing : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    {x : H} (hx : x ∈ F.probes) (h : S.center x ≠ 0)
    (hgapless : (detector S h).edge = 0) :
    ¬ F.PredictionTest p spacing δ := by
  intro htest
  have hsurv : F.Survives δ := F.of_prediction p htest
  have hedge : δ ≤ (detector S h).edge :=
    ((F.read x hx h).survives_iff (excited S h)).mp (hsurv x hx h)
  rw [hgapless] at hedge
  linarith

end YMMassGap.RotationShear
