module

public import MassGap.RotationShear.Geometry
public import MassGap.ContinuumTarget.Target
public import MassGap.Axis.Mean
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology Finset Real MeasureTheory
open YMMassGap.ContinuumTarget
open scoped RealInnerProductSpace

namespace YMMassGap.RotationShear

theorem sector_T_opNorm_le_one {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Sector H) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.T t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖S.T t x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hnorm : ‖S.T t x‖ ^ 2 = (inner ℂ (S.T t x) (S.T t x)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (S.T t x)).symm
    have hsym : inner ℂ (S.T t x) (S.T t x) = inner ℂ x (S.T (t + t) x) := by
      rw [S.t_symm ht, S.t_add ht ht, ContinuousLinearMap.comp_apply]
    rw [hnorm, hsym, S.laplace x (add_nonneg ht ht)]
    have := S.finite x
    calc
      ∫ p, Real.exp (-p 0 * (t + t)) ∂S.law x
          ≤ ∫ _p, (1 : ℝ) ∂S.law x := by
            refine integral_mono_ae (S.integrable x (add_nonneg ht ht)) (integrable_const 1) ?_
            filter_upwards [S.cone x] with p hp
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.1)
              (add_nonneg ht ht))
      _ = ‖x‖ ^ 2 := by
            rw [integral_const, S.mass x, smul_eq_mul, mul_one]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

def paddedOpReal {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : ℝ → H →L[ℝ] H) (S₀ : H →L[ℝ] H) (L : ℝ) : H →L[ℝ] H :=
  (L ^ 4) • ((T (L / 2)).comp (S₀.comp (T (L / 2))))

def paddedOpComplex {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : ℝ → H →L[ℂ] H) (S₀ : H →L[ℂ] H) (L : ℝ) : H →L[ℂ] H :=
  ((L ^ 4 : ℝ) : ℂ) • ((T (L / 2)).comp (S₀.comp (T (L / 2))))

theorem paddedOpReal_opNorm_mono {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ → H →L[ℝ] H}
    (hadd : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hcontr : ∀ {t : ℝ}, 0 ≤ t → ‖T t‖ ≤ 1)
    (S₀ : H →L[ℝ] H) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hle : L₁ ≤ L₂) :
    ‖paddedOpReal T S₀ L₂‖ ≤ (L₂ / L₁) ^ 4 * ‖paddedOpReal T S₀ L₁‖ := by
  have hL₂ : 0 < L₂ := hL₁.trans_le hle
  have hdiff : 0 ≤ (L₂ - L₁) / 2 := by linarith
  have hhalf1 : 0 ≤ L₁ / 2 := by linarith
  have hsplitL : T (L₂ / 2) = (T ((L₂ - L₁) / 2)).comp (T (L₁ / 2)) := by
    rw [← hadd hdiff hhalf1]; congr 1; ring
  have hsplitR : T (L₂ / 2) = (T (L₁ / 2)).comp (T ((L₂ - L₁) / 2)) := by
    rw [← hadd hhalf1 hdiff]; congr 1; ring
  have hcore : ‖(T (L₂ / 2)).comp (S₀.comp (T (L₂ / 2)))‖ ≤
      ‖(T (L₁ / 2)).comp (S₀.comp (T (L₁ / 2)))‖ := by
    have hcomp : (T (L₂ / 2)).comp (S₀.comp (T (L₂ / 2))) =
        (T ((L₂ - L₁) / 2)).comp (((T (L₁ / 2)).comp (S₀.comp (T (L₁ / 2)))).comp
          (T ((L₂ - L₁) / 2))) := by
      ext x
      simp only [ContinuousLinearMap.comp_apply]
      calc
        T (L₂ / 2) (S₀ (T (L₂ / 2) x))
            = (T ((L₂ - L₁) / 2)) (T (L₁ / 2) (S₀ (T (L₂ / 2) x))) := by
                rw [hsplitL]; rfl
        _ = (T ((L₂ - L₁) / 2)) (T (L₁ / 2) (S₀ (T (L₁ / 2) (T ((L₂ - L₁) / 2) x)))) := by
                rw [hsplitR]; rfl
    rw [hcomp]
    have h1 := ContinuousLinearMap.opNorm_comp_le (T ((L₂ - L₁) / 2))
      (((T (L₁ / 2)).comp (S₀.comp (T (L₁ / 2)))).comp (T ((L₂ - L₁) / 2)))
    have h2 := ContinuousLinearMap.opNorm_comp_le
      ((T (L₁ / 2)).comp (S₀.comp (T (L₁ / 2)))) (T ((L₂ - L₁) / 2))
    have hc := hcontr hdiff
    have hnn := norm_nonneg ((T (L₁ / 2)).comp (S₀.comp (T (L₁ / 2))))
    calc
      ‖(T ((L₂ - L₁) / 2)).comp (((T (L₁ / 2)).comp (S₀.comp (T (L₁ / 2)))).comp (T ((L₂ - L₁) / 2)))‖
          ≤ ‖T ((L₂ - L₁) / 2)‖ * ‖((T (L₁ / 2)).comp (S₀.comp (T (L₁ / 2)))).comp (T ((L₂ - L₁) / 2))‖ := h1
      _ ≤ 1 * (‖(T (L₁ / 2)).comp (S₀.comp (T (L₁ / 2)))‖ * ‖T ((L₂ - L₁) / 2)‖) :=
            mul_le_mul hc h2 (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖(T (L₁ / 2)).comp (S₀.comp (T (L₁ / 2)))‖ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hnn) zero_le_one
      _ = ‖(T (L₁ / 2)).comp (S₀.comp (T (L₁ / 2)))‖ := by ring
  unfold paddedOpReal
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hpow : L₂ ^ 4 = (L₂ / L₁) ^ 4 * L₁ ^ 4 := by
    field_simp [hL₁.ne']
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcore (by positivity)) (by positivity)

theorem sector_paddedOp_opNorm_mono {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Sector H)
    (S₀ : H →L[ℂ] H) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hle : L₁ ≤ L₂) :
    ‖paddedOpComplex S.T S₀ L₂‖ ≤ (L₂ / L₁) ^ 4 * ‖paddedOpComplex S.T S₀ L₁‖ := by
  have hL₂ : 0 < L₂ := hL₁.trans_le hle
  have hdiff : 0 ≤ (L₂ - L₁) / 2 := by linarith
  have hhalf1 : 0 ≤ L₁ / 2 := by linarith
  have hsplitL : S.T (L₂ / 2) = (S.T ((L₂ - L₁) / 2)).comp (S.T (L₁ / 2)) := by
    rw [← S.t_add hdiff hhalf1]; congr 1; ring
  have hsplitR : S.T (L₂ / 2) = (S.T (L₁ / 2)).comp (S.T ((L₂ - L₁) / 2)) := by
    rw [← S.t_add hhalf1 hdiff]; congr 1; ring
  have hcore : ‖(S.T (L₂ / 2)).comp (S₀.comp (S.T (L₂ / 2)))‖ ≤
      ‖(S.T (L₁ / 2)).comp (S₀.comp (S.T (L₁ / 2)))‖ := by
    have hcomp : (S.T (L₂ / 2)).comp (S₀.comp (S.T (L₂ / 2))) =
        (S.T ((L₂ - L₁) / 2)).comp (((S.T (L₁ / 2)).comp (S₀.comp (S.T (L₁ / 2)))).comp
          (S.T ((L₂ - L₁) / 2))) := by
      ext x
      simp only [ContinuousLinearMap.comp_apply]
      calc
        S.T (L₂ / 2) (S₀ (S.T (L₂ / 2) x))
            = (S.T ((L₂ - L₁) / 2)) (S.T (L₁ / 2) (S₀ (S.T (L₂ / 2) x))) := by
                rw [hsplitL]; rfl
        _ = (S.T ((L₂ - L₁) / 2)) (S.T (L₁ / 2) (S₀ (S.T (L₁ / 2) (S.T ((L₂ - L₁) / 2) x)))) := by
                rw [hsplitR]; rfl
    rw [hcomp]
    have h1 := ContinuousLinearMap.opNorm_comp_le (S.T ((L₂ - L₁) / 2))
      (((S.T (L₁ / 2)).comp (S₀.comp (S.T (L₁ / 2)))).comp (S.T ((L₂ - L₁) / 2)))
    have h2 := ContinuousLinearMap.opNorm_comp_le
      ((S.T (L₁ / 2)).comp (S₀.comp (S.T (L₁ / 2)))) (S.T ((L₂ - L₁) / 2))
    have hc := sector_T_opNorm_le_one S hdiff
    have hnn := norm_nonneg ((S.T (L₁ / 2)).comp (S₀.comp (S.T (L₁ / 2))))
    calc
      ‖(S.T ((L₂ - L₁) / 2)).comp (((S.T (L₁ / 2)).comp (S₀.comp (S.T (L₁ / 2)))).comp (S.T ((L₂ - L₁) / 2)))‖
          ≤ ‖S.T ((L₂ - L₁) / 2)‖ * ‖((S.T (L₁ / 2)).comp (S₀.comp (S.T (L₁ / 2)))).comp (S.T ((L₂ - L₁) / 2))‖ := h1
      _ ≤ 1 * (‖(S.T (L₁ / 2)).comp (S₀.comp (S.T (L₁ / 2)))‖ * ‖S.T ((L₂ - L₁) / 2)‖) :=
            mul_le_mul hc h2 (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖(S.T (L₁ / 2)).comp (S₀.comp (S.T (L₁ / 2)))‖ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hnn) zero_le_one
      _ = ‖(S.T (L₁ / 2)).comp (S₀.comp (S.T (L₁ / 2)))‖ := by ring
  unfold paddedOpComplex
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hpow : L₂ ^ 4 = (L₂ / L₁) ^ 4 * L₁ ^ 4 := by
    field_simp [hL₁.ne']
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcore (by positivity)) (by positivity)

theorem tree_option1_exact (j : ℕ) (A : ℝ) :
    K_rot ^ (2 ^ j - 1) * (16 * A) ^ (2 ^ j) =
      K_rot⁻¹ * (16 * K_rot * A) ^ (2 ^ j) := by
  have hK : K_rot ≠ 0 := K_rot_pos.ne'
  have hpow : K_rot * K_rot ^ (2 ^ j - 1) = K_rot ^ (2 ^ j) := by
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  calc
    K_rot ^ (2 ^ j - 1) * (16 * A) ^ (2 ^ j)
        = K_rot⁻¹ * (K_rot * K_rot ^ (2 ^ j - 1)) * (16 * A) ^ (2 ^ j) := by
            field_simp [hK]
    _ = K_rot⁻¹ * K_rot ^ (2 ^ j) * (16 * A) ^ (2 ^ j) := by rw [hpow]
    _ = K_rot⁻¹ * (K_rot * (16 * A)) ^ (2 ^ j) := by rw [mul_assoc, ← mul_pow]
    _ = K_rot⁻¹ * (16 * K_rot * A) ^ (2 ^ j) := by congr 2; ring

theorem tree_option2_exact {j : ℕ} (hj : 1 ≤ j) {O D : ℝ} (hO : 0 ≤ O) (hD : 0 ≤ D) :
    K_rot ^ (2 ^ (j - 1) - 1) *
        ((8 : ℝ) ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * O * (2 * Real.pi * (3 * O + D))) ^ (2 ^ (j - 1)) =
      K_rot⁻¹ * (16 * K_rot * Real.sqrt (lam_rot * O * (3 * O + D))) ^ (2 ^ j) := by
  have hK : K_rot ≠ 0 := K_rot_pos.ne'
  have hlam : 0 ≤ lam_rot := lam_rot_pos.le
  have hpair_eq : (8 : ℝ) ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * O * (2 * Real.pi * (3 * O + D)) =
      K_rot * 16 ^ 2 * lam_rot * O * (3 * O + D) := by
    have hmatch := K_rot_mul_leaf_lam
    calc
      (8 : ℝ) ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * O * (2 * Real.pi * (3 * O + D))
          = ((8 : ℝ) ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * (2 * Real.pi)) * O * (3 * O + D) := by ring
      _ = (K_rot * 16 ^ 2 * lam_rot) * O * (3 * O + D) := by rw [← hmatch]
      _ = K_rot * 16 ^ 2 * lam_rot * O * (3 * O + D) := by ring
  rw [hpair_eq]
  have hpowK : K_rot * K_rot ^ (2 ^ (j - 1) - 1) = K_rot ^ (2 ^ (j - 1)) := by
    have hpos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  have hj_eq : 2 ^ j = 2 * 2 ^ (j - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp [pow_succ, mul_comm]
  have hsq_rad : (16 * K_rot * Real.sqrt (lam_rot * O * (3 * O + D))) ^ 2 =
      K_rot * (K_rot * 16 ^ 2 * lam_rot * O * (3 * O + D)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ lam_rot * O * (3 * O + D))]
    ring
  calc
    K_rot ^ (2 ^ (j - 1) - 1) * (K_rot * 16 ^ 2 * lam_rot * O * (3 * O + D)) ^ (2 ^ (j - 1))
        = K_rot⁻¹ * (K_rot * K_rot ^ (2 ^ (j - 1) - 1)) *
            (K_rot * 16 ^ 2 * lam_rot * O * (3 * O + D)) ^ (2 ^ (j - 1)) := by
              field_simp [hK]
    _ = K_rot⁻¹ * (K_rot * (K_rot * 16 ^ 2 * lam_rot * O * (3 * O + D))) ^ (2 ^ (j - 1)) := by
          rw [hpowK, mul_assoc, ← mul_pow]
    _ = K_rot⁻¹ * ((16 * K_rot * Real.sqrt (lam_rot * O * (3 * O + D))) ^ 2) ^ (2 ^ (j - 1)) := by
          rw [← hsq_rad]
    _ = K_rot⁻¹ * (16 * K_rot * Real.sqrt (lam_rot * O * (3 * O + D))) ^ (2 ^ j) := by
          rw [← pow_mul, ← hj_eq]

theorem tree_min_bound {j : ℕ} (hj : 1 ≤ j) {x A O D : ℝ}
    (_hA : 0 ≤ A) (hO : 0 ≤ O) (hD : 0 ≤ D)
    (h1 : x ≤ K_rot ^ (2 ^ j - 1) * (16 * A) ^ (2 ^ j))
    (h2 : x ≤ K_rot ^ (2 ^ (j - 1) - 1) *
      ((8 : ℝ) ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * O * (2 * Real.pi * (3 * O + D))) ^ (2 ^ (j - 1))) :
    x ≤ K_rot⁻¹ * (contractionConst A O D) ^ (2 ^ j) := by
  rw [tree_option1_exact] at h1
  rw [tree_option2_exact hj hO hD] at h2
  unfold contractionConst
  rcases le_total A (Real.sqrt (lam_rot * O * (3 * O + D))) with hle | hle
  · rw [min_eq_left hle]; exact h1
  · rw [min_eq_right hle]; exact h2

theorem tendsto_zero_of_tree_bounds {u : ℝ → ℝ} {ℓ L₀ b : ℝ}
    (hℓ : 0 < ℓ) (hL₀ : 0 < L₀) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hnn : ∀ L > 0, 0 ≤ u L)
    (htree : ∀ j : ℕ, 1 ≤ j → u (dyadicScale ℓ j) ≤ K_rot⁻¹ * b ^ (2 ^ j))
    (hpad : ∀ {L₁ L₂ : ℝ}, 0 < L₁ → L₁ ≤ L₂ → u L₂ ≤ (L₂ / L₁) ^ 4 * u L₁) :
    Tendsto (fun k : ℕ => u (L₀ * (2 : ℝ) ^ k)) atTop (𝓝 0) := by
  have hpow_top : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k₀, hk₀⟩ := (hpow_top.eventually (eventually_ge_atTop (16 * ℓ / L₀))).exists
  have hbase_k₀ : 16 * ℓ ≤ L₀ * (2 : ℝ) ^ k₀ := by
    have hmul := (div_le_iff₀ hL₀).mp hk₀
    linarith
  let C₀ : ℝ := 4 * (L₀ * (2 : ℝ) ^ k₀) / (16 * ℓ)
  have hC₀_pos : 0 < C₀ := by unfold C₀; positivity
  let bound : ℕ → ℝ := fun k => C₀ ^ 4 * K_rot⁻¹ * b ^ (2 ^ ((k - k₀) / 3 + 1))
  have hexp_top : Tendsto (fun k : ℕ => 2 ^ ((k - k₀) / 3 + 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨k₀ + 3 * N, fun k hk => ?_⟩
    exact le_trans (by omega : N ≤ (k - k₀) / 3 + 1) Nat.lt_two_pow_self.le
  have hbound_zero : Tendsto bound atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).comp hexp_top
    simpa [bound] using hp.const_mul (C₀ ^ 4 * K_rot⁻¹)
  refine squeeze_zero' (Eventually.of_forall fun k => hnn _ (by positivity)) ?_ hbound_zero
  filter_upwards [eventually_ge_atTop k₀] with k hk
  let m : ℕ := (k - k₀) / 3
  let j : ℕ := m + 1
  have hm_le : 3 * m ≤ k - k₀ := Nat.mul_div_le (k - k₀) 3
  have hk_le : k - k₀ ≤ 3 * m + 2 := by omega
  have h8_eq : (8 : ℝ) ^ j = 8 * (2 : ℝ) ^ (3 * m) := by
    dsimp only [j]
    rw [pow_succ, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
    ring
  have hLj_eq : dyadicScale ℓ j = 16 * ℓ * (2 : ℝ) ^ (3 * m) := by
    unfold dyadicScale
    rw [h8_eq]
    ring
  have hLj_le : dyadicScale ℓ j ≤ L₀ * (2 : ℝ) ^ k := by
    rw [hLj_eq]
    have h2mono : (2 : ℝ) ^ (3 * m) ≤ (2 : ℝ) ^ (k - k₀) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm_le
    have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hsplit]
    calc
      16 * ℓ * (2 : ℝ) ^ (3 * m)
          ≤ (L₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (3 * m) :=
            mul_le_mul_of_nonneg_right hbase_k₀ (by positivity)
      _ ≤ (L₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (k - k₀) :=
            mul_le_mul_of_nonneg_left h2mono (by positivity)
      _ = L₀ * ((2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀)) := by ring
  have hLj_pos : 0 < dyadicScale ℓ j := dyadicScale_pos hℓ j
  have hratio_le : (L₀ * (2 : ℝ) ^ k) / dyadicScale ℓ j ≤ C₀ := by
    rw [div_le_iff₀ hLj_pos, hLj_eq]
    have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hrem : (2 : ℝ) ^ (k - k₀) ≤ 4 * (2 : ℝ) ^ (3 * m) := by
      have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le
      rw [pow_add] at hle
      linarith [hle, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hC0_mul : C₀ * (16 * ℓ * (2 : ℝ) ^ (3 * m)) = 4 * (L₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (3 * m) := by
      unfold C₀
      field_simp [hℓ.ne']
    rw [hC0_mul, hsplit]
    calc
      L₀ * ((2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀))
          = (L₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (k - k₀) := by ring
      _ ≤ (L₀ * (2 : ℝ) ^ k₀) * (4 * (2 : ℝ) ^ (3 * m)) :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = 4 * (L₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (3 * m) := by ring
  have hpow4 : ((L₀ * (2 : ℝ) ^ k) / dyadicScale ℓ j) ^ 4 ≤ C₀ ^ 4 :=
    pow_le_pow_left₀ (by positivity) hratio_le 4
  have htj := htree j (by dsimp [j]; omega)
  have hu_nn : 0 ≤ u (dyadicScale ℓ j) := hnn _ hLj_pos
  calc
    u (L₀ * (2 : ℝ) ^ k)
        ≤ ((L₀ * (2 : ℝ) ^ k) / dyadicScale ℓ j) ^ 4 * u (dyadicScale ℓ j) := hpad hLj_pos hLj_le
    _ ≤ C₀ ^ 4 * u (dyadicScale ℓ j) := mul_le_mul_of_nonneg_right hpow4 hu_nn
    _ ≤ C₀ ^ 4 * (K_rot⁻¹ * b ^ (2 ^ j)) := mul_le_mul_of_nonneg_left htj (by positivity)
    _ = bound k := by dsimp [bound, j, m]; ring

theorem ennreal_liminf_min_le (a b : ℕ → ENNReal) :
    liminf (fun n => min (a n) (b n)) atTop ≤ min (liminf a atTop) (liminf b atTop) :=
  le_min
    (liminf_le_liminf (Eventually.of_forall fun _ => min_le_left _ _))
    (liminf_le_liminf (Eventually.of_forall fun _ => min_le_right _ _))

theorem character_pointwise_of_full_support
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [μ.IsOpenPosMeasure]
    {Z : ℕ → α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcont : ∀ n ≥ 1, Continuous (Z n))
    (hnn : ∀ n ≥ 1, ∀ a, 0 ≤ Z n a)
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → ∀ a,
      (Z m a) ^ (1 / (4 * (m : ℝ))) ≤ (Z n a) ^ (1 / (4 * (n : ℝ))))
    (hint : ∀ n ≥ 1, ∫⁻ a, ENNReal.ofReal (Z n a) ∂μ ≤ ENNReal.ofReal (C ^ (4 * n))) :
    ∀ m ≥ 1, ∀ a : α, (Z m a) ^ (1 / (4 * (m : ℝ))) ≤ C := by
  intro m hm a₀
  by_contra! hgt
  obtain ⟨M, hCM, hMa₀⟩ := exists_between hgt
  have hMpos : 0 < M := lt_of_le_of_lt hC hCM
  let U : Set α := {a : α | M < (Z m a) ^ (1 / (4 * (m : ℝ)))}
  have hU_open : IsOpen U := by
    have hc_root : Continuous (fun a : α => (Z m a) ^ (1 / (4 * (m : ℝ)))) :=
      (hcont m hm).rpow_const fun _ => Or.inr (by positivity)
    exact isOpen_lt continuous_const hc_root
  have ha₀U : a₀ ∈ U := hMa₀
  have hμU_pos : 0 < μ U := hU_open.measure_pos μ ⟨a₀, ha₀U⟩
  have hbound_n : ∀ n ≥ m, ENNReal.ofReal (M ^ (4 * n)) * μ U ≤ ENNReal.ofReal (C ^ (4 * n)) := by
    intro n hmn
    have hn1 : 1 ≤ n := hm.trans hmn
    have hpt : ∀ a ∈ U, ENNReal.ofReal (M ^ (4 * n)) ≤ ENNReal.ofReal (Z n a) := by
      intro a haU
      apply ENNReal.ofReal_le_ofReal
      have hroot : M ≤ (Z n a) ^ (1 / (4 * (n : ℝ))) :=
        (le_of_lt haU).trans (hmono m n hm hmn a)
      have hpow := Real.rpow_le_rpow hMpos.le hroot (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
      rw [← Real.rpow_mul (hnn n hn1 a)] at hpow
      have h4n_ne : (4 * (n : ℝ)) ≠ 0 := by positivity
      rw [one_div_mul_cancel h4n_ne, Real.rpow_one] at hpow
      have hnat : M ^ (4 * (n : ℝ)) = M ^ (4 * n) := by
        rw [show (4 * (n : ℝ)) = ((4 * n : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      rwa [hnat] at hpow
    calc
      ENNReal.ofReal (M ^ (4 * n)) * μ U
          = ∫⁻ _a in U, ENNReal.ofReal (M ^ (4 * n)) ∂μ := by
              rw [setLIntegral_const]
      _ ≤ ∫⁻ a in U, ENNReal.ofReal (Z n a) ∂μ :=
            setLIntegral_mono' hU_open.measurableSet hpt
      _ ≤ ∫⁻ a, ENNReal.ofReal (Z n a) ∂μ := setLIntegral_le_lintegral U _
      _ ≤ ENNReal.ofReal (C ^ (4 * n)) := hint n hn1
  by_cases htop : μ U = ⊤
  · have h1 := hbound_n m le_rfl
    rw [htop] at h1
    have hM_ne : ENNReal.ofReal (M ^ (4 * m)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hMpos _)).ne'
    rw [ENNReal.mul_top hM_ne] at h1
    exact ENNReal.ofReal_ne_top (top_unique h1)
  · have hratio_lt : C / M < 1 := (div_lt_one hMpos).mpr hCM
    have hratio_nn : 0 ≤ C / M := div_nonneg hC hMpos.le
    have h4top : Tendsto (fun n : ℕ => 4 * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by omega⟩
    have htend : Tendsto (fun n : ℕ => (C / M) ^ (4 * n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).comp h4top
    have hμU_real_pos : 0 < (μ U).toReal := ENNReal.toReal_pos hμU_pos.ne' htop
    obtain ⟨n, hn_ge, hn_lt⟩ := (frequently_atTop.mp
      ((htend.eventually (gt_mem_nhds hμU_real_pos)).frequently)) m
    have hbn := hbound_n n hn_ge
    have hreal : M ^ (4 * n) * (μ U).toReal ≤ C ^ (4 * n) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hdiv : (μ U).toReal ≤ (C / M) ^ (4 * n) := by
      rw [div_pow, le_div_iff₀ (pow_pos hMpos (4 * n))]
      linarith
    linarith

theorem character_pointwise_of_integral_bound
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [μ.IsOpenPosMeasure]
    {Z : ℕ → α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcont : ∀ n ≥ 1, Continuous (Z n))
    (hnn : ∀ n ≥ 1, ∀ a, 0 ≤ Z n a)
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → ∀ a,
      (Z m a) ^ (1 / (4 * (m : ℝ))) ≤ (Z n a) ^ (1 / (4 * (n : ℝ))))
    (hInt : ∀ n ≥ 1, Integrable (Z n) μ)
    (hint : ∀ n ≥ 1, ∫ a, Z n a ∂μ ≤ C ^ (4 * n)) :
    ∀ m ≥ 1, ∀ a : α, (Z m a) ^ (1 / (4 * (m : ℝ))) ≤ C := by
  refine character_pointwise_of_full_support (μ := μ) hC hcont hnn hmono ?_
  intro n hn
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt n hn) (Eventually.of_forall (hnn n hn))]
  exact ENNReal.ofReal_le_ofReal (hint n hn)

lemma symmetric_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H →L[ℝ] H} (hsym : ∀ x y : H, ⟪U x, y⟫ = ⟪x, U y⟫) (m : ℕ) :
    ∀ x y : H, ⟪(U ^ m) x, y⟫ = ⟪x, (U ^ m) y⟫ := by
  induction m with
  | zero => intro x y; rfl
  | succ m ih =>
    intro x y
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    change ⟪U ((U ^ m) x), y⟫ = ⟪x, (U ^ m) (U y)⟫
    rw [hsym, ih]

theorem symmetric_even_power_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H →L[ℝ] H} (hsym : ∀ x y : H, ⟪U x, y⟫ = ⟪x, U y⟫) (x : H) :
    ∀ k : ℕ, ‖U x‖ ^ (2 ^ (k + 1)) ≤ ‖x‖ ^ (2 ^ (k + 1) - 2) * ⟪x, (U ^ (2 ^ (k + 1))) x⟫ := by
  intro k
  induction k with
  | zero =>
    have h2 : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
    rw [h2]
    simp only [Nat.sub_self, pow_zero, one_mul]
    have hU2 : (U ^ 2) x = U (U x) := by rw [pow_two]; rfl
    rw [hU2, ← real_inner_self_eq_norm_sq, hsym]
  | succ k ih =>
    have hpow_ge : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ k + 1 := Nat.succ_pos k
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) this
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖U x‖ ^ (2 ^ (k + 1))) ih 2
    rw [← pow_mul, mul_pow, ← pow_mul] at hsq
    have hcs : ⟪x, (U ^ (2 ^ (k + 1))) x⟫ ^ 2 ≤ ‖x‖ ^ 2 * ⟪x, (U ^ (2 ^ (k + 2))) x⟫ := by
      have h1 : |⟪x, (U ^ (2 ^ (k + 1))) x⟫| ≤ ‖x‖ * ‖(U ^ (2 ^ (k + 1))) x‖ :=
        abs_real_inner_le_norm x _
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow] at h2
      have hnorm : ‖(U ^ (2 ^ (k + 1))) x‖ ^ 2 = ⟪x, (U ^ (2 ^ (k + 2))) x⟫ := by
        rw [← real_inner_self_eq_norm_sq, symmetric_pow hsym (2 ^ (k + 1))]
        have hmul_pow : (U ^ (2 ^ (k + 1))) ((U ^ (2 ^ (k + 1))) x) = (U ^ (2 ^ (k + 2))) x := by
          change ((U ^ (2 ^ (k + 1))) * (U ^ (2 ^ (k + 1)))) x = (U ^ (2 ^ (k + 2))) x
          rw [← pow_add]
          congr 2
          ring
        rw [hmul_pow]
      rwa [hnorm] at h2
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ ‖x‖ ^ ((2 ^ (k + 1) - 2) * 2))
    have hexp1 : 2 ^ (k + 1) * 2 = 2 ^ (k + 2) := by ring
    have hexp2 : (2 ^ (k + 1) - 2) * 2 + 2 = 2 ^ (k + 2) - 2 := by
      rw [pow_succ]; omega
    rw [hexp1] at hsq
    calc
      ‖U x‖ ^ (2 ^ (k + 2))
          ≤ ‖x‖ ^ ((2 ^ (k + 1) - 2) * 2) * ⟪x, (U ^ (2 ^ (k + 1))) x⟫ ^ 2 := hsq
      _ ≤ ‖x‖ ^ ((2 ^ (k + 1) - 2) * 2) * (‖x‖ ^ 2 * ⟪x, (U ^ (2 ^ (k + 2))) x⟫) := hmul
      _ = (‖x‖ ^ ((2 ^ (k + 1) - 2) * 2) * ‖x‖ ^ 2) * ⟪x, (U ^ (2 ^ (k + 2))) x⟫ := by ring
      _ = ‖x‖ ^ (2 ^ (k + 2) - 2) * ⟪x, (U ^ (2 ^ (k + 2))) x⟫ := by
            rw [← pow_add, hexp2]

theorem opNorm_le_of_even_powers_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : H →L[ℝ] H}
    (hsym : ∀ x y : H, ⟪U x, y⟫ = ⟪x, U y⟫)
    {D : Set H} (hdense : Dense D) {q : ℝ} (hq : 0 ≤ q)
    (heven : ∀ x ∈ D, ∃ C ≥ 0, ∀ n ≥ 1,
      ⟪x, (U ^ (2 * n)) x⟫ ^ 2 ≤ q ^ (4 * n) * C) :
    ‖U‖ ≤ q := by
  have hD : ∀ x ∈ D, ‖U x‖ ≤ q * ‖x‖ := by
    intro x hxD
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨C, hCnn, hC⟩ := heven x hxD
    have hpow_le : ∀ k : ℕ, ‖U x‖ ^ (4 * 2 ^ k) ≤ (q * ‖x‖) ^ (4 * 2 ^ k) * (C / ‖x‖ ^ 4) := by
      intro k
      have hk := symmetric_even_power_norm_le hsym x k
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖U x‖ ^ (2 ^ (k + 1))) hk 2
      rw [← pow_mul, mul_pow, ← pow_mul] at hsq
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have h4k : 2 ^ (k + 1) * 2 = 4 * 2 ^ k := by rw [h2k]; ring
      have hsub : (2 ^ (k + 1) - 2) * 2 = 4 * 2 ^ k - 4 := by
        have : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
        omega
      rw [h4k, hsub] at hsq
      have hCn := hC (2 ^ k) Nat.one_le_two_pow
      rw [← h2k] at hCn
      have hcomb := hsq.trans (mul_le_mul_of_nonneg_left hCn (by positivity))
      have h4_le : 4 ≤ 4 * 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      have hxpow : ‖x‖ ^ (4 * 2 ^ k - 4) = ‖x‖ ^ (4 * 2 ^ k) / ‖x‖ ^ 4 := by
        rw [eq_div_iff (pow_pos hxn 4).ne', ← pow_add, Nat.sub_add_cancel h4_le]
      rw [hxpow] at hcomb
      rw [mul_pow]
      linarith [hcomb, show ‖x‖ ^ (4 * 2 ^ k) / ‖x‖ ^ 4 * (q ^ (4 * 2 ^ k) * C) =
        q ^ (4 * 2 ^ k) * ‖x‖ ^ (4 * 2 ^ k) * (C / ‖x‖ ^ 4) by ring]
    rcases hq.eq_or_lt with rfl | hqpos
    · have h0 := hpow_le 0
      simp only [pow_zero, mul_one, zero_mul, zero_pow (by decide : 4 ≠ 0)] at h0
      have hUx0 : ‖U x‖ = 0 := by
        have hle0 : ‖U x‖ ^ 4 ≤ 0 := h0
        have hge0 : 0 ≤ ‖U x‖ ^ 4 := by positivity
        exact eq_zero_of_pow_eq_zero (le_antisymm hle0 hge0)
      rw [hUx0, zero_mul]
    · by_contra! hgt
      have hrat : 1 < ‖U x‖ / (q * ‖x‖) := (one_lt_div (mul_pos hqpos hxn)).mpr hgt
      have htop : Tendsto (fun k : ℕ => (‖U x‖ / (q * ‖x‖)) ^ (4 * 2 ^ k)) atTop atTop := by
        refine (tendsto_pow_atTop_atTop_of_one_lt hrat).comp ?_
        rw [tendsto_atTop_atTop]
        intro N
        refine ⟨N, fun k hk => ?_⟩
        have h1 : N ≤ 2 ^ k := hk.trans Nat.lt_two_pow_self.le
        omega
      obtain ⟨k, hk⟩ := (htop.eventually (eventually_gt_atTop (C / ‖x‖ ^ 4))).exists
      have hpk := hpow_le k
      have hdiv : (‖U x‖ / (q * ‖x‖)) ^ (4 * 2 ^ k) ≤ C / ‖x‖ ^ 4 := by
        rw [div_pow, div_le_iff₀ (pow_pos (mul_pos hqpos hxn) _)]
        linarith
      linarith
  refine ContinuousLinearMap.opNorm_le_bound U hq fun x => ?_
  have hclosed : IsClosed {y : H | ‖U y‖ ≤ q * ‖y‖} :=
    isClosed_le (continuous_norm.comp U.continuous) (continuous_const.mul continuous_norm)
  have hsub : D ⊆ {y : H | ‖U y‖ ≤ q * ‖y‖} := fun y hy => hD y hy
  have hmem : x ∈ closure {y : H | ‖U y‖ ≤ q * ‖y‖} :=
    closure_mono hsub (hdense x)
  rwa [hclosed.closure_eq] at hmem

theorem eigenvalue_trace_pow_le {N : ℕ} (lam : Fin N → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin N, lam i ^ (2 * m) ≤ (∑ i : Fin N, lam i ^ 2) ^ m := by
  have hnonneg : ∀ i : Fin N, 0 ≤ lam i ^ 2 := fun i => sq_nonneg (lam i)
  have hsum_nn : 0 ≤ ∑ i : Fin N, lam i ^ 2 := Finset.sum_nonneg fun i _ => hnonneg i
  have hrew : ∀ i : Fin N, lam i ^ (2 * m) = (lam i ^ 2) ^ m := fun i => pow_mul (lam i) 2 m
  simp_rw [hrew]
  clear hrew
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ i : Fin N, (lam i ^ 2) ^ (k + 1 + 1) ≤
        (lam i ^ 2) ^ (k + 1) * ∑ j : Fin N, lam j ^ 2 := fun i => by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i))
        (by positivity)
    calc
      ∑ i : Fin N, (lam i ^ 2) ^ (k + 1 + 1)
          ≤ ∑ i : Fin N, ((lam i ^ 2) ^ (k + 1) * ∑ j : Fin N, lam j ^ 2) :=
            Finset.sum_le_sum fun i _ => hstep i
      _ = (∑ i : Fin N, (lam i ^ 2) ^ (k + 1)) * ∑ j : Fin N, lam j ^ 2 :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i : Fin N, lam i ^ 2) ^ (k + 1) * ∑ j : Fin N, lam j ^ 2 :=
            mul_le_mul_of_nonneg_right ih hsum_nn
      _ = (∑ i : Fin N, lam i ^ 2) ^ (k + 1 + 1) := by ring

theorem torus_extension_fifteen_sixteenths (X₀ : ℝ) :
    ∑ j ∈ Finset.range 4, (2 : ℝ) ^ j * (X₀ / 16) = (15 / 16 : ℝ) * X₀ := by
  simp [Finset.sum_range_succ]
  ring

theorem rank_one_cut_ratio_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : H →L[ℝ] H) (w : H) {trB2 : ℝ} (htr : 0 ≤ trB2)
    (hpos : 0 < ⟪w, B w⟫) :
    trB2 / ‖B‖ ^ 2 ≤ trB2 * ‖w‖ ^ 4 / ⟪w, B w⟫ ^ 2 := by
  have hle : ⟪w, B w⟫ ≤ ‖B‖ * ‖w‖ ^ 2 := by
    calc
      ⟪w, B w⟫ ≤ |⟪w, B w⟫| := le_abs_self _
      _ ≤ ‖w‖ * ‖B w‖ := abs_real_inner_le_norm w (B w)
      _ ≤ ‖w‖ * (‖B‖ * ‖w‖) := mul_le_mul_of_nonneg_left (B.le_opNorm w) (norm_nonneg w)
      _ = ‖B‖ * ‖w‖ ^ 2 := by ring
  have hBpos : 0 < ‖B‖ := by
    by_contra! hB0
    have hBeq : ‖B‖ = 0 := le_antisymm hB0 (norm_nonneg B)
    rw [hBeq, zero_mul] at hle
    linarith
  have hsq : ⟪w, B w⟫ ^ 2 ≤ ‖B‖ ^ 2 * ‖w‖ ^ 4 := by
    have h1 := pow_le_pow_left₀ hpos.le hle 2
    rw [mul_pow, ← pow_mul] at h1
    exact h1
  rw [div_le_div_iff₀ (sq_pos_of_pos hBpos) (sq_pos_of_pos hpos)]
  calc
    trB2 * ⟪w, B w⟫ ^ 2 ≤ trB2 * (‖B‖ ^ 2 * ‖w‖ ^ 4) := mul_le_mul_of_nonneg_left hsq htr
    _ = trB2 * ‖w‖ ^ 4 * ‖B‖ ^ 2 := by ring

theorem gapped_paddedOp_opNorm_le {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Sector H) {m : ℝ}
    (hdec : S.Decay m) (S₀ : H →L[ℂ] H)
    (hvac_r : S₀ S.Ω = 0) (hvac_l : ∀ x : H, inner ℂ S.Ω (S₀ x) = 0)
    {L : ℝ} (hL : 0 < L) :
    ‖paddedOpComplex S.T S₀ L‖ ≤ L ^ 4 * Real.exp (-m * L) * ‖S₀‖ := by
  have hdecay_vec : ∀ (t : ℝ), 0 ≤ t → ∀ v : H, inner ℂ S.Ω v = 0 →
      ‖S.T t v‖ ≤ Real.exp (-m * t) * ‖v‖ := by
    intro t ht v hv
    have hsq : ‖S.T t v‖ ^ 2 ≤ (Real.exp (-m * t) * ‖v‖) ^ 2 := by
      have hnorm : ‖S.T t v‖ ^ 2 = (inner ℂ (S.T t v) (S.T t v)).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (S.T t v)).symm
      have hsym : inner ℂ (S.T t v) (S.T t v) = inner ℂ v (S.T (t + t) v) := by
        rw [S.t_symm ht, S.t_add ht ht, ContinuousLinearMap.comp_apply]
      rw [hnorm, hsym]
      have hd := hdec.2 (t + t) (add_nonneg ht ht) v hv
      have hexp : Real.exp (-m * (t + t)) = Real.exp (-m * t) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp] at hd
      rw [mul_pow]
      exact hd
    exact le_of_sq_le_sq hsq (by positivity)
  have hcore : ‖(S.T (L / 2)).comp (S₀.comp (S.T (L / 2)))‖ ≤
      Real.exp (-m * L) * ‖S₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hhalf : 0 ≤ L / 2 := by linarith
    have hx_split : x = S.center x + inner ℂ S.Ω x • S.Ω := by
      unfold Sector.center
      abel
    have hTx : S.T (L / 2) x = S.T (L / 2) (S.center x) + inner ℂ S.Ω x • S.Ω := by
      conv_lhs => rw [hx_split]
      rw [map_add, map_smul, S.t_vac hhalf]
    have hS0_Tx : S₀ (S.T (L / 2) x) = S₀ (S.T (L / 2) (S.center x)) := by
      rw [hTx, map_add, map_smul, hvac_r, smul_zero, add_zero]
    simp only [ContinuousLinearMap.comp_apply, hS0_Tx]
    have h1 := hdecay_vec (L / 2) hhalf (S₀ (S.T (L / 2) (S.center x))) (hvac_l _)
    have h2 := S₀.le_opNorm (S.T (L / 2) (S.center x))
    have h3 := hdecay_vec (L / 2) hhalf (S.center x) (S.centered x)
    have hcenter_le : ‖S.center x‖ ≤ ‖x‖ := by
      have hsq : ‖S.center x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have hpyth : ‖x‖ ^ 2 = ‖S.center x‖ ^ 2 + ‖inner ℂ S.Ω x • S.Ω‖ ^ 2 := by
          have horth : inner ℂ (S.center x) (inner ℂ S.Ω x • S.Ω) = 0 := by
            rw [inner_smul_right, inner_eq_zero_symm.mpr (S.centered x), mul_zero]
          conv_lhs => rw [hx_split]
          rw [norm_add_sq (𝕜 := ℂ), horth, map_zero]
          ring
        linarith [sq_nonneg ‖inner ℂ S.Ω x • S.Ω‖]
      exact le_of_sq_le_sq hsq (norm_nonneg x)
    have hexp_mul : Real.exp (-m * (L / 2)) * Real.exp (-m * (L / 2)) = Real.exp (-m * L) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      ‖S.T (L / 2) (S₀ (S.T (L / 2) (S.center x)))‖
          ≤ Real.exp (-m * (L / 2)) * ‖S₀ (S.T (L / 2) (S.center x))‖ := h1
      _ ≤ Real.exp (-m * (L / 2)) * (‖S₀‖ * ‖S.T (L / 2) (S.center x)‖) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ Real.exp (-m * (L / 2)) * (‖S₀‖ * (Real.exp (-m * (L / 2)) * ‖S.center x‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg S₀)) (Real.exp_pos _).le
      _ = (Real.exp (-m * (L / 2)) * Real.exp (-m * (L / 2))) * ‖S₀‖ * ‖S.center x‖ := by ring
      _ = Real.exp (-m * L) * ‖S₀‖ * ‖S.center x‖ := by rw [hexp_mul]
      _ ≤ Real.exp (-m * L) * ‖S₀‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hcenter_le (by positivity)
  unfold paddedOpComplex
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    L ^ 4 * ‖(S.T (L / 2)).comp (S₀.comp (S.T (L / 2)))‖
        ≤ L ^ 4 * (Real.exp (-m * L) * ‖S₀‖) := mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = L ^ 4 * Real.exp (-m * L) * ‖S₀‖ := by ring

theorem gapped_paddedOp_tendsto_zero {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Sector H) {m : ℝ}
    (hdec : S.Decay m) (S₀ : H →L[ℂ] H)
    (hvac_r : S₀ S.Ω = 0) (hvac_l : ∀ x : H, inner ℂ S.Ω (S₀ x) = 0) :
    Tendsto (fun L : ℝ => ‖paddedOpComplex S.T S₀ L‖) atTop (𝓝 0) := by
  have hm : 0 < m := hdec.1
  have hexp_zero : Tendsto (fun L : ℝ => L ^ 4 * Real.exp (-m * L)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
    have hmul : Tendsto (fun L : ℝ => m * L) atTop atTop :=
      Tendsto.const_mul_atTop hm tendsto_id
    have hcomp := (h1.comp hmul).div_const (m ^ 4)
    rw [zero_div] at hcomp
    refine hcomp.congr' ?_
    filter_upwards with L
    simp only [Function.comp_def, mul_pow, neg_mul]
    field_simp [hm.ne']
  have hbound : Tendsto (fun L : ℝ => L ^ 4 * Real.exp (-m * L) * ‖S₀‖) atTop (𝓝 0) := by
    simpa using hexp_zero.mul_const ‖S₀‖
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact gapped_paddedOp_opNorm_le S hdec S₀ hvac_r hvac_l hL

end YMMassGap.RotationShear
