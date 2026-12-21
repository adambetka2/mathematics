module
public import minimum_width.biseries
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
@[expose] public section
noncomputable section

/-! Exact Vandermonde initial curve at `x = 0` for the 11-variable CK system.
Constructs `(At0, Bh0, q0)` in the Wiener algebra `A_{R0}` (together with their
`s`-derivatives and explicit inverses `G0inv`, `K0inv`) purely algebraically
without any floating-point arithmetic or determinant computations. -/

namespace Wave3.Width.CK

open Finset BigOperators Matrix

lemma smul_apply_zero (f g : Series) : (f ⋆ g) 0 = f 0 * g 0 := by
  simp [smul_apply]

lemma smul_apply_one (f g : Series) : (f ⋆ g) 1 = f 0 * g 1 + f 1 * g 0 := by
  simp [smul_apply, Finset.sum_range_succ]

lemma sderiv_apply_zero (f : Series) : sderiv f 0 = f 1 := by
  simp [sderiv]

lemma sderiv_apply_one (f : Series) : sderiv f 1 = 2 * f 2 := by
  simp [sderiv]

/-! ### Real cube root and linear-algebra helper -/

def rcbrt (u : ℝ) : ℝ :=
  if 0 ≤ u then u ^ ((3 : ℝ)⁻¹) else -((-u) ^ ((3 : ℝ)⁻¹))

lemma rcbrt_cube (u : ℝ) : (rcbrt u) ^ 3 = u := by
  unfold rcbrt
  split_ifs with h
  · exact Real.rpow_inv_natCast_pow h (by norm_num)
  · have hpos : 0 ≤ -u := by linarith
    have h1 : ((-u) ^ ((3 : ℝ)⁻¹)) ^ 3 = -u := Real.rpow_inv_natCast_pow hpos (by norm_num)
    have : (-((-u) ^ ((3 : ℝ)⁻¹))) ^ 3 = -(((-u) ^ ((3 : ℝ)⁻¹)) ^ 3) := by ring
    rw [this, h1, neg_neg]

lemma rcbrt_one : rcbrt 1 = 1 := by
  unfold rcbrt; simp

lemma rcbrt_ne_zero {u : ℝ} (hu : u ≠ 0) : rcbrt u ≠ 0 := by
  intro h
  have := rcbrt_cube u
  rw [h] at this
  norm_num at this
  exact hu this.symm

lemma matrix_inv_of_ker_eq_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hker : ∀ v : Fin d → ℝ, M *ᵥ v = 0 → v = 0) :
    ∃ Minv : Matrix (Fin d) (Fin d) ℝ, Minv * M = 1 ∧ M * Minv = 1 := by
  have hinj : Function.Injective M.mulVecLin := by
    intro u v huv
    have h0 : M *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr huv
    exact sub_eq_zero.mp (hker (u - v) h0)
  have hbij : Function.Bijective M.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective M.mulVecLin hbij
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    change (LinearMap.toMatrix' e.symm.toLinearMap * M) *ᵥ v = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have h1 : LinearMap.toMatrix' e.symm.toLinearMap *ᵥ (M *ᵥ v) = e.symm (e v) := by
      have := congr_arg (fun f => f (e v)) (LinearMap.mulVecLin_toMatrix' e.symm.toLinearMap)
      exact this
    rw [h1, e.symm_apply_apply]
  · apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    change (M * LinearMap.toMatrix' e.symm.toLinearMap) *ᵥ v = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have h1 : M *ᵥ (LinearMap.toMatrix' e.symm.toLinearMap *ᵥ v) = e (e.symm v) := by
      have := congr_arg (fun f => f v) (LinearMap.mulVecLin_toMatrix' e.symm.toLinearMap)
      exact congr_arg e this
    rw [h1, e.apply_symm_apply]

lemma wnorm_le_of_zero {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρ : 0 < ρ)
    {f : Series} (hf0 : f 0 = 0) (hf : WMem ρ f) :
    wnorm r f ≤ (r / ρ) * wnorm ρ f := by
  have h1 := wmem_mono hr hrρ hf
  unfold wnorm
  rw [← tsum_mul_left]
  refine h1.tsum_le_tsum (fun k => ?_) (hf.mul_left _)
  cases k with
  | zero => simp [hf0]
  | succ k =>
    have hq0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
    have hq1 : r / ρ ≤ 1 := (div_le_one hρ).mpr hrρ
    have hpow : (r / ρ) ^ (k + 1) ≤ r / ρ := by
      rw [pow_succ']
      calc (r / ρ) * (r / ρ) ^ k ≤ (r / ρ) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) hq0
        _ = r / ρ := mul_one _
    have hmul : r ^ (k + 1) ≤ (r / ρ) * ρ ^ (k + 1) := by
      have h2 := mul_le_mul_of_nonneg_right hpow (pow_nonneg hρ.le (k + 1))
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero (k + 1) hρ.ne')] at h2
      exact h2
    calc |f (k + 1)| * r ^ (k + 1)
        ≤ |f (k + 1)| * ((r / ρ) * ρ ^ (k + 1)) := mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
      _ = (r / ρ) * (|f (k + 1)| * ρ ^ (k + 1)) := by ring

lemma sshift_sscale (δ : ℝ) (f : Series) : sshift (sscale δ f) = δ • sscale δ (sshift f) := by
  funext k; simp [sshift, sscale, pow_succ]; ring

/-! ### Exact Vandermonde base point at `t = 0` -/

def rVal : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]
def wVal : Fin 5 → ℝ := ![1, -4, 6, -4, 1]
def BStar : Fin 5 → ℝ := fun i => rcbrt (wVal i)
def AStar : Fin 5 → ℝ := fun i => rVal i * BStar i
def CStar : Fin 5 → ℝ := fun i => (rVal i) ^ 2 * BStar i

lemma BStar_cube (i : Fin 5) : (BStar i) ^ 3 = wVal i := rcbrt_cube (wVal i)

lemma wVal_ne_zero (i : Fin 5) : wVal i ≠ 0 := by
  fin_cases i <;> simp [wVal]

lemma BStar_ne_zero (i : Fin 5) : BStar i ≠ 0 := rcbrt_ne_zero (wVal_ne_zero i)

lemma BStar_four : BStar 4 = 1 := by simp [BStar, wVal, rcbrt_one]
lemma AStar_two : AStar 2 = 0 := by simp [AStar, rVal]
lemma AStar_four : AStar 4 = 2 := by simp [AStar, rVal, BStar_four]
lemma CStar_four : CStar 4 = 4 := by simp [CStar, rVal, BStar_four]; norm_num

lemma sum_wVal_pow0 : ∑ i : Fin 5, wVal i = 0 := by
  simp [Fin.sum_univ_five, wVal]; norm_num

lemma sum_wVal_pow1 : ∑ i : Fin 5, rVal i * wVal i = 0 := by
  simp [Fin.sum_univ_five, rVal, wVal]

lemma sum_wVal_pow2 : ∑ i : Fin 5, (rVal i) ^ 2 * wVal i = 0 := by
  simp [Fin.sum_univ_five, rVal, wVal]; norm_num

lemma sum_wVal_pow3 : ∑ i : Fin 5, (rVal i) ^ 3 * wVal i = 0 := by
  simp [Fin.sum_univ_five, rVal, wVal]; norm_num

lemma sum_wVal_pow4 : ∑ i : Fin 5, (rVal i) ^ 4 * wVal i = 24 := by
  simp [Fin.sum_univ_five, rVal, wVal]; norm_num

lemma sum_wVal_pow5 : ∑ i : Fin 5, (rVal i) ^ 5 * wVal i = 0 := by
  simp [Fin.sum_univ_five, rVal, wVal]; norm_num

lemma sum_BStar_cube : ∑ i : Fin 5, (BStar i) ^ 3 = 0 := by
  simp_rw [BStar_cube]; exact sum_wVal_pow0

lemma sum_BStar2_AStar : ∑ i : Fin 5, (BStar i) ^ 2 * AStar i = 0 := by
  have h : ∀ i : Fin 5, (BStar i) ^ 2 * AStar i = rVal i * wVal i := by
    intro i; simp only [AStar]; rw [← BStar_cube i]; ring
  simp_rw [h]; exact sum_wVal_pow1

lemma sum_BStar_AStar2 : ∑ i : Fin 5, BStar i * (AStar i) ^ 2 = 0 := by
  have h : ∀ i : Fin 5, BStar i * (AStar i) ^ 2 = (rVal i) ^ 2 * wVal i := by
    intro i; simp only [AStar]; rw [← BStar_cube i]; ring
  simp_rw [h]; exact sum_wVal_pow2

lemma sum_AStar_cube : ∑ i : Fin 5, (AStar i) ^ 3 = 0 := by
  have h : ∀ i : Fin 5, (AStar i) ^ 3 = (rVal i) ^ 3 * wVal i := by
    intro i; simp only [AStar]; rw [← BStar_cube i]; ring
  simp_rw [h]; exact sum_wVal_pow3

lemma sum_BStar2_CStar : ∑ i : Fin 5, (BStar i) ^ 2 * CStar i = 0 := by
  have h : ∀ i : Fin 5, (BStar i) ^ 2 * CStar i = (rVal i) ^ 2 * wVal i := by
    intro i; simp only [CStar]; rw [← BStar_cube i]; ring
  simp_rw [h]; exact sum_wVal_pow2

lemma sum_BStar_AStar_CStar : ∑ i : Fin 5, BStar i * AStar i * CStar i = 0 := by
  have h : ∀ i : Fin 5, BStar i * AStar i * CStar i = (rVal i) ^ 3 * wVal i := by
    intro i; simp only [AStar, CStar]; rw [← BStar_cube i]; ring
  simp_rw [h]; exact sum_wVal_pow3

lemma sum_BStar_CStar2 : ∑ i : Fin 5, BStar i * (CStar i) ^ 2 = 24 := by
  have h : ∀ i : Fin 5, BStar i * (CStar i) ^ 2 = (rVal i) ^ 4 * wVal i := by
    intro i; simp only [CStar]; rw [← BStar_cube i]; ring
  simp_rw [h]; exact sum_wVal_pow4

lemma sum_CStar_AStar2 : ∑ i : Fin 5, CStar i * (AStar i) ^ 2 = 24 := by
  have h : ∀ i : Fin 5, CStar i * (AStar i) ^ 2 = (rVal i) ^ 4 * wVal i := by
    intro i; simp only [AStar, CStar]; rw [← BStar_cube i]; ring
  simp_rw [h]; exact sum_wVal_pow4

lemma sum_CStar2_AStar : ∑ i : Fin 5, (CStar i) ^ 2 * AStar i = 0 := by
  have h : ∀ i : Fin 5, (CStar i) ^ 2 * AStar i = (rVal i) ^ 5 * wVal i := by
    intro i; simp only [AStar, CStar]; rw [← BStar_cube i]; ring
  simp_rw [h]; exact sum_wVal_pow5

/-! ### Unscaled (`δ = 1`) curve `BBase` -/

def BBaseLin (i : Fin 5) : Series := sconst (BStar i) + CStar i • svar

def hB4 : Series :=
  -(∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (BBaseLin i ⋆ BBaseLin i) ⋆ BBaseLin i)

def BBase : Fin 5 → Series
  | 0 => BBaseLin 0
  | 1 => BBaseLin 1
  | 2 => BBaseLin 2
  | 3 => BBaseLin 3
  | 4 => scbrtPos hB4

lemma BBase_lt4 (i : Fin 5) (hi : i ≠ 4) : BBase i = BBaseLin i := by
  fin_cases i <;> simp_all [BBase]

lemma BBaseLin_zero (i : Fin 5) : BBaseLin i 0 = BStar i := by
  simp [BBaseLin, sconst, svar]

lemma BBaseLin_one (i : Fin 5) : BBaseLin i 1 = CStar i := by
  simp [BBaseLin, sconst, svar]

lemma BBaseLin_ge2 (i : Fin 5) (k : ℕ) : BBaseLin i (k + 2) = 0 := by
  simp [BBaseLin, sconst, svar]

lemma hB4_zero : hB4 0 = 1 := by
  have hsum : ∑ i : Fin 5, (BStar i) ^ 3 =
      (∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (BStar i) ^ 3) + (BStar 4) ^ 3 := by
    simp [Fin.sum_univ_five]; ring
  have h1 : ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (BStar i) ^ 3 = -1 := by
    have := sum_BStar_cube
    rw [hsum, BStar_four] at this
    linarith
  simp only [hB4, Pi.neg_apply, Finset.sum_apply, smul_apply_zero, BBaseLin_zero]
  have hcube : ∀ i : Fin 5, BStar i * BStar i * BStar i = (BStar i) ^ 3 := fun i => by ring
  simp_rw [hcube, h1]
  norm_num

lemma BBase_zero (i : Fin 5) : BBase i 0 = BStar i := by
  fin_cases i
  · exact BBaseLin_zero 0
  · exact BBaseLin_zero 1
  · exact BBaseLin_zero 2
  · exact BBaseLin_zero 3
  · simp [BBase, scbrtPos_zero, hB4_zero, BStar_four]

lemma sP_BBase : sP BBase = 0 := by
  unfold sP
  have hsplit : ∑ i : Fin 5, (BBase i ⋆ BBase i) ⋆ BBase i =
      (∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (BBaseLin i ⋆ BBaseLin i) ⋆ BBaseLin i) +
      ((BBase 4 ⋆ BBase 4) ⋆ BBase 4) := by
    simp [Fin.sum_univ_five, BBase]; abel
  rw [hsplit]
  have h4 : (BBase 4 ⋆ BBase 4) ⋆ BBase 4 = hB4 :=
    scbrtPos_cube (by rw [hB4_zero]; norm_num)
  rw [h4]
  unfold hB4
  abel

lemma BBase_one (i : Fin 5) : BBase i 1 = CStar i := by
  fin_cases i
  · exact BBaseLin_one 0
  · exact BBaseLin_one 1
  · exact BBaseLin_one 2
  · exact BBaseLin_one 3
  · have hd := congr_fun (sderiv_sP BBase) 0
    rw [sP_BBase] at hd
    simp only [sderiv_apply_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, sT, Finset.sum_apply,
      smul_apply_zero, BBase_zero] at hd
    have h4 : ∑ j : Fin 5, BStar j * BStar j * BBase j 1 = 0 := by linarith
    have hsum := sum_BStar2_CStar
    simp only [Fin.sum_univ_five, BStar_four, CStar_four] at h4 hsum
    simp only [BBase, BBaseLin_one] at h4
    simp only [sq] at hsum
    change scbrtPos hB4 1 = CStar 4
    rw [CStar_four]
    linarith

lemma sderiv_BBase_zero (i : Fin 5) : sderiv (BBase i) 0 = CStar i := by
  rw [sderiv_apply_zero, BBase_one]

lemma BBase_two_four : BBase 4 2 = -24 := by
  have hd1 : sT BBase BBase (fun i => sderiv (BBase i)) = 0 := by
    have h := sderiv_sP BBase
    rw [sP_BBase] at h
    funext k
    have hk := congr_fun h k
    simp only [sderiv, Pi.zero_apply, mul_zero, Pi.smul_apply, smul_eq_mul] at hk
    change sT BBase BBase (fun i => sderiv (BBase i)) k = 0
    linarith
  have hd2 := congr_fun (sderiv_sT BBase BBase (fun i => sderiv (BBase i))) 0
  rw [hd1] at hd2
  simp only [sderiv_apply_zero, sderiv_apply_one, Pi.zero_apply, Pi.add_apply, sT,
    Finset.sum_apply, smul_apply_zero, BBase_zero, BBase_one] at hd2
  have h0123 : ∀ i : Fin 5, i ≠ 4 → BBase i 2 = 0 := fun i hi => by
    rw [BBase_lt4 i hi]; exact BBaseLin_ge2 i 0
  have hsum := sum_BStar_CStar2
  have hsum' : ∑ i : Fin 5, BStar i * CStar i * CStar i = 24 := by
    convert hsum using 2 with i; ring
  have hsum2 : ∑ i : Fin 5, CStar i * BStar i * CStar i = 24 := by
    convert hsum using 2 with i; ring
  rw [hsum', hsum2] at hd2
  have hterm : ∑ i : Fin 5, BStar i * BStar i * (2 * BBase i 2) = 2 * BBase 4 2 := by
    rw [Finset.sum_eq_single (4 : Fin 5)]
    · simp [BStar_four]
    · intro i _ hi; simp [h0123 i hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hterm] at hd2
  linarith

lemma wmem_BBase : ∃ rB > 0, ∀ i : Fin 5, WMem rB (BBase i) := by
  have hlin : ∀ r ≥ 0, ∀ i : Fin 5, WMem r (BBaseLin i) := fun r hr i =>
    wmem_add hr (wmem_sconst r _) (wmem_smul_const _ (wmem_svar r))
  have hh_mem : ∀ r ≥ 0, WMem r hB4 := fun r hr => by
    unfold hB4
    apply wmem_neg; apply wmem_sum hr; intro i _
    exact wmem_mul hr (wmem_mul hr (hlin r hr i) (hlin r hr i)) (hlin r hr i)
  have hsub1 : WMem 1 (hB4 - sconst (hB4 0)) :=
    wmem_sub zero_le_one (hh_mem 1 zero_le_one) (wmem_sconst 1 _)
  let M := wnorm 1 (hB4 - sconst (hB4 0))
  have hM : 0 ≤ M := wnorm_nonneg zero_le_one _
  let rB : ℝ := min 1 (1 / (4 * (M + 1)))
  have hrB_pos : 0 < rB := lt_min zero_lt_one (by positivity)
  have hrB_le1 : rB ≤ 1 := min_le_left _ _
  have htail : wnorm rB (hB4 - sconst (hB4 0)) ≤ hB4 0 / 4 := by
    have h0 : (hB4 - sconst (hB4 0)) 0 = 0 := by simp [sconst]
    have hle := wnorm_le_of_zero hrB_pos.le hrB_le1 zero_lt_one h0 hsub1
    have hrB_le2 : rB ≤ 1 / (4 * (M + 1)) := min_le_right _ _
    calc wnorm rB (hB4 - sconst (hB4 0)) ≤ (rB / 1) * M := hle
      _ = rB * M := by ring
      _ ≤ (1 / (4 * (M + 1))) * M := mul_le_mul_of_nonneg_right hrB_le2 hM
      _ ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ = hB4 0 / 4 := by rw [hB4_zero]
  have h4 := (wmem_and_wnorm_scbrtPos hrB_pos.le (by rw [hB4_zero]; norm_num)
    (hh_mem rB hrB_pos.le) htail).1
  refine ⟨rB, hrB_pos, fun i => ?_⟩
  fin_cases i
  · exact hlin rB hrB_pos.le 0
  · exact hlin rB hrB_pos.le 1
  · exact hlin rB hrB_pos.le 2
  · exact hlin rB hrB_pos.le 3
  · exact h4

/-! ### Jacobian `J0` and unnormalized curve `EBase` -/

def J0 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun r c =>
    match r with
    | 0 => (BStar c) ^ 2
    | 1 => BStar c * CStar c
    | 2 => 2 * BStar c * AStar c
    | 3 => if c = 0 then 1 else 0
    | 4 => if c = 2 then 1 else 0

lemma J0_ker_eq_zero (v : Fin 5 → ℝ) (hv : J0 *ᵥ v = 0) : v = 0 := by
  let α : Fin 5 → ℝ := fun j => v j / BStar j
  have hv_eq : ∀ j, v j = α j * BStar j := fun j => (div_mul_cancel₀ (v j) (BStar_ne_zero j)).symm
  have h3 : v 0 = 0 := by
    have := congr_fun hv 3
    simp [J0, Matrix.mulVec, dotProduct] at this
    exact this
  have h4 : v 2 = 0 := by
    have := congr_fun hv 4
    simp [J0, Matrix.mulVec, dotProduct] at this
    exact this
  have hα0 : α 0 = 0 := by simp [α, h3]
  have hα2 : α 2 = 0 := by simp [α, h4]
  have h0 : ∑ j : Fin 5, wVal j * α j = 0 := by
    have := congr_fun hv 0
    simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    convert this using 2 with j
    rw [hv_eq j, ← BStar_cube j]; ring
  have h1 : ∑ j : Fin 5, (rVal j) ^ 2 * wVal j * α j = 0 := by
    have := congr_fun hv 1
    simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    convert this using 2 with j
    rw [hv_eq j]; simp only [CStar]; rw [← BStar_cube j]; ring
  have h2 : ∑ j : Fin 5, rVal j * wVal j * α j = 0 := by
    have := congr_fun hv 2
    simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    have h2' : 2 * ∑ j : Fin 5, rVal j * wVal j * α j = 0 := by
      rw [Finset.mul_sum]
      convert this using 2 with j
      rw [hv_eq j]; simp only [AStar]; rw [← BStar_cube j]; ring
    linarith
  simp only [Fin.sum_univ_five, wVal, rVal, hα0, hα2] at h0 h1 h2
  norm_num at h0 h1 h2
  have hα1 : α 1 = 0 := by linarith
  have hα3 : α 3 = 0 := by linarith
  have hα4 : α 4 = 0 := by linarith
  funext j
  rw [hv_eq j]
  fin_cases j <;> simp [hα0, hα1, hα2, hα3, hα4]

def J0inv : Matrix (Fin 5) (Fin 5) ℝ := (matrix_inv_of_ker_eq_zero J0 J0_ker_eq_zero).choose

lemma J0inv_mul : J0inv * J0 = 1 := (matrix_inv_of_ker_eq_zero J0 J0_ker_eq_zero).choose_spec.1
lemma mul_J0inv : J0 * J0inv = 1 := (matrix_inv_of_ker_eq_zero J0 J0_ker_eq_zero).choose_spec.2

/-- Recursive coefficients `EBaseSeq k j` solving `T(B,B,E) = T(B,B',E) = T(B,E,E) = 0`,
`E_0 = -2`, `E_2 = 0` with `E(0) = AStar`. -/
def EBaseSeq : ℕ → Fin 5 → ℝ
  | 0 => AStar
  | k + 1 =>
    let E_tr : Fin 5 → Series := fun j m => if _h : m ≤ k then EBaseSeq m j else 0
    let rhs : Fin 5 → ℝ := ![
      -(sT BBase BBase E_tr (k + 1)),
      -(sT BBase (fun j => sderiv (BBase j)) E_tr (k + 1)),
      -(sT BBase E_tr E_tr (k + 1)),
      0,
      0]
    J0inv *ᵥ rhs
termination_by k => k
decreasing_by
  omega

def EBase (j : Fin 5) : Series := fun k => EBaseSeq k j

lemma EBase_zero (j : Fin 5) : EBase j 0 = AStar j := by
  simp [EBase, EBaseSeq]

lemma EBase_rec_eq (k : ℕ) :
    let E_tr : Fin 5 → Series := fun j m => if m ≤ k then EBase j m else 0
    J0 *ᵥ (fun j => EBase j (k + 1)) = ![
      -(sT BBase BBase E_tr (k + 1)),
      -(sT BBase (fun j => sderiv (BBase j)) E_tr (k + 1)),
      -(sT BBase E_tr E_tr (k + 1)),
      0,
      0] := by
  intro E_tr
  have hdef : (fun j => EBase j (k + 1)) = J0inv *ᵥ ![
      -(sT BBase BBase E_tr (k + 1)),
      -(sT BBase (fun j => sderiv (BBase j)) E_tr (k + 1)),
      -(sT BBase E_tr E_tr (k + 1)),
      0,
      0] := by
    funext j
    change EBaseSeq (k + 1) j = _
    rw [EBaseSeq]
    rfl
  rw [hdef, Matrix.mulVec_mulVec, mul_J0inv, Matrix.one_mulVec]

lemma sT_trunc_step_linear (U V : Fin 5 → Series) (k : ℕ) :
    let E_tr : Fin 5 → Series := fun j m => if m ≤ k then EBase j m else 0
    sT U V EBase (k + 1) =
      (∑ j : Fin 5, U j 0 * V j 0 * EBase j (k + 1)) + sT U V E_tr (k + 1) := by
  intro E_tr
  simp only [sT, Finset.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  conv_lhs => rw [smul_apply, Finset.sum_range_succ']
  conv_rhs => arg 2; rw [smul_apply, Finset.sum_range_succ']
  simp only [Nat.sub_zero, smul_apply_zero, E_tr, show ¬(k + 1 ≤ k) by omega, ↓reduceIte,
    mul_zero, add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro m hm
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have _ : k + 1 - (m + 1) ≤ k := by omega
  simp

lemma sT_trunc_step_quad (U : Fin 5 → Series) (k : ℕ) :
    let E_tr : Fin 5 → Series := fun j m => if m ≤ k then EBase j m else 0
    sT U EBase EBase (k + 1) =
      (∑ j : Fin 5, 2 * U j 0 * EBase j 0 * EBase j (k + 1)) + sT U E_tr E_tr (k + 1) := by
  intro E_tr
  let δE : Fin 5 → Series := fun j => EBase j - E_tr j
  have hδ_le : ∀ j m, m ≤ k → δE j m = 0 := fun j m hm => by simp [δE, E_tr, hm]
  have hδ_k1 : ∀ j, δE j (k + 1) = EBase j (k + 1) := fun j => by
    simp [δE, E_tr, show ¬(k + 1 ≤ k) by omega]
  have hsplit : ∀ j, EBase j = E_tr j + δE j := fun j => by simp [δE]
  have hterm : ∀ j : Fin 5,
      ((U j ⋆ EBase j) ⋆ EBase j) (k + 1) =
      2 * U j 0 * EBase j 0 * EBase j (k + 1) + ((U j ⋆ E_tr j) ⋆ E_tr j) (k + 1) := by
    intro j
    have hexp : (U j ⋆ EBase j) ⋆ EBase j =
        (U j ⋆ E_tr j) ⋆ E_tr j + (2 : ℝ) • ((U j ⋆ E_tr j) ⋆ δE j) + (U j ⋆ δE j) ⋆ δE j := by
      conv_lhs => rw [hsplit j]
      simp only [smul_add, add_smul, smul_assoc]
      have hcomm : U j ⋆ (δE j ⋆ E_tr j) = U j ⋆ (E_tr j ⋆ δE j) := by rw [smul_comm (δE j)]
      rw [hcomm]; funext m; simp; ring
    rw [hexp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : ((U j ⋆ E_tr j) ⋆ δE j) (k + 1) = U j 0 * EBase j 0 * EBase j (k + 1) := by
      rw [smul_apply, Finset.sum_range_succ']
      simp only [Nat.sub_zero, smul_apply_zero, hδ_k1 j]
      have hrest : ∑ i ∈ range (k + 1), (U j ⋆ E_tr j) (i + 1) * δE j (k + 1 - (i + 1)) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [hδ_le j _ (by omega), mul_zero]
      rw [hrest, zero_add]
      have h0 : E_tr j 0 = EBase j 0 := by simp [E_tr]
      rw [h0]
    have hqq : ((U j ⋆ δE j) ⋆ δE j) (k + 1) = 0 := by
      rw [smul_apply]
      apply Finset.sum_eq_zero; intro i hi
      have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hi0 : i = 0
      · subst hi0
        rw [smul_apply_zero, hδ_le j 0 (Nat.zero_le k), mul_zero, zero_mul]
      · rw [hδ_le j (k + 1 - i) (by omega), mul_zero]
    rw [hlin, hqq]; ring
  simp only [sT, Finset.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hterm j

lemma sT_BBase_BBase_EBase : sT BBase BBase EBase = 0 := by
  funext k
  cases k with
  | zero =>
    simp only [sT, Finset.sum_apply, smul_apply_zero, BBase_zero, EBase_zero, Pi.zero_apply]
    convert sum_BStar2_AStar using 2 with j; ring
  | succ k =>
    rw [sT_trunc_step_linear BBase BBase k]
    have hrec := congr_fun (EBase_rec_eq k) 0
    simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero] at hrec
    have heq : ∑ j : Fin 5, BBase j 0 * BBase j 0 * EBase j (k + 1) =
        ∑ j : Fin 5, (BStar j) ^ 2 * EBase j (k + 1) := by
      apply Finset.sum_congr rfl; intro j _; rw [BBase_zero]; ring
    rw [heq, hrec]; simp

lemma sT_BBase_BBase'_EBase : sT BBase (fun j => sderiv (BBase j)) EBase = 0 := by
  funext k
  cases k with
  | zero =>
    simp only [sT, Finset.sum_apply, smul_apply_zero, BBase_zero, sderiv_BBase_zero, EBase_zero,
      Pi.zero_apply]
    convert sum_BStar_AStar_CStar using 2 with j; ring
  | succ k =>
    rw [sT_trunc_step_linear BBase (fun j => sderiv (BBase j)) k]
    have hrec := congr_fun (EBase_rec_eq k) 1
    simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_one] at hrec
    have heq : ∑ j : Fin 5, BBase j 0 * sderiv (BBase j) 0 * EBase j (k + 1) =
        ∑ j : Fin 5, BStar j * CStar j * EBase j (k + 1) := by
      apply Finset.sum_congr rfl; intro j _; rw [BBase_zero, sderiv_BBase_zero]
    rw [heq, hrec]; simp

lemma sT_BBase_EBase_EBase : sT BBase EBase EBase = 0 := by
  funext k
  cases k with
  | zero =>
    simp only [sT, Finset.sum_apply, smul_apply_zero, BBase_zero, EBase_zero, Pi.zero_apply]
    convert sum_BStar_AStar2 using 2 with j; ring
  | succ k =>
    rw [sT_trunc_step_quad BBase k]
    have hrec := congr_fun (EBase_rec_eq k) 2
    simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hrec
    have heq : ∑ j : Fin 5, 2 * BBase j 0 * EBase j 0 * EBase j (k + 1) =
        ∑ j : Fin 5, 2 * BStar j * AStar j * EBase j (k + 1) := by
      apply Finset.sum_congr rfl; intro j _; rw [BBase_zero, EBase_zero]
    rw [heq, hrec]; simp

lemma EBase_two_eq_zero : EBase 2 = 0 := by
  funext k
  cases k with
  | zero => simp [EBase_zero, AStar_two]
  | succ k =>
    have hrec := congr_fun (EBase_rec_eq k) 4
    simp [J0, Matrix.mulVec, dotProduct] at hrec
    exact hrec

lemma EBase_zero_succ (k : ℕ) : EBase 0 (k + 1) = 0 := by
  have hrec := congr_fun (EBase_rec_eq k) 3
  simp [J0, Matrix.mulVec, dotProduct] at hrec
  exact hrec

/-! ### Exact first derivative `EBase j 1` and `(sP EBase) 1 = 288` -/

def pVal : Fin 5 → ℝ := ![0, -(11 / 2), 0, 27 / 2, 32]

lemma EBase_one (j : Fin 5) : EBase j 1 = pVal j * BStar j := by
  suffices h : (fun j => EBase j 1) - (fun j => pVal j * BStar j) = 0 by
    have := congr_fun h j; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith
  apply J0_ker_eq_zero
  rw [Matrix.mulVec_sub, sub_eq_zero]
  -- Compute J0 *ᵥ (fun j => EBase j 1) from sT identities at k = 1!
  have h0_E : ∑ j : Fin 5, (BStar j) ^ 2 * EBase j 1 = 0 := by
    have h := congr_fun sT_BBase_BBase_EBase 1
    simp only [sT, Finset.sum_apply, smul_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_self, Nat.sub_zero, BBase_zero, BBase_one, EBase_zero, Pi.zero_apply] at h
    have h2 : ∑ j : Fin 5, (BStar j * CStar j + CStar j * BStar j) * AStar j = 0 := by
      have : ∀ j, (BStar j * CStar j + CStar j * BStar j) * AStar j =
          2 * (BStar j * AStar j * CStar j) := fun j => by ring
      simp_rw [this, ← Finset.mul_sum, sum_BStar_AStar_CStar, mul_zero]
    have hsplit : ∑ j : Fin 5, (BStar j * BStar j * EBase j 1 +
        (BStar j * CStar j + CStar j * BStar j) * AStar j) = 0 := by
      convert h using 2 with j
    rw [Finset.sum_add_distrib, h2, add_zero] at hsplit
    convert hsplit using 2 with j; ring
  have h1_E : ∑ j : Fin 5, BStar j * CStar j * EBase j 1 = 96 := by
    have h := congr_fun sT_BBase_BBase'_EBase 1
    simp only [sT, Finset.sum_apply, smul_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_self, Nat.sub_zero, BBase_zero, BBase_one, sderiv_BBase_zero, EBase_zero,
      Pi.zero_apply] at h
    have hsd1 : ∀ j : Fin 5, sderiv (BBase j) 1 = if j = 4 then -48 else 0 := by
      intro j; fin_cases j
      · simp [sderiv, BBase, BBaseLin_ge2 0 0]
      · simp [sderiv, BBase, BBaseLin_ge2 1 0]
      · simp [sderiv, BBase, BBaseLin_ge2 2 0]
      · simp [sderiv, BBase, BBaseLin_ge2 3 0]
      · simp [sderiv, BBase_two_four]; norm_num
    have hterm1 : ∑ j : Fin 5, (CStar j * CStar j + BStar j * sderiv (BBase j) 1) * AStar j = -96 := by
      have hsp : ∀ j, (CStar j * CStar j + BStar j * sderiv (BBase j) 1) * AStar j =
          (CStar j) ^ 2 * AStar j + BStar j * sderiv (BBase j) 1 * AStar j := fun j => by ring
      simp_rw [hsp, Finset.sum_add_distrib, sum_CStar2_AStar, zero_add]
      rw [Finset.sum_eq_single (4 : Fin 5)]
      · simp [hsd1, BStar_four, AStar_four]; norm_num
      · intro j _ hj; simp [hsd1, hj]
      · intro h4; exact absurd (Finset.mem_univ _) h4
    have hsplit : ∑ j : Fin 5, (BStar j * CStar j * EBase j 1 +
        (CStar j * CStar j + BStar j * sderiv (BBase j) 1) * AStar j) = 0 := by
      convert h using 2 with j; ring
    rw [Finset.sum_add_distrib, hterm1] at hsplit
    linarith
  have h2_E : ∑ j : Fin 5, 2 * BStar j * AStar j * EBase j 1 = -24 := by
    have h := congr_fun sT_BBase_EBase_EBase 1
    simp only [sT, Finset.sum_apply, smul_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_self, Nat.sub_zero, BBase_zero, BBase_one, EBase_zero, Pi.zero_apply] at h
    have hsplit : ∑ j : Fin 5, (2 * BStar j * AStar j * EBase j 1 + CStar j * (AStar j) ^ 2) = 0 := by
      convert h using 2 with j; ring
    rw [Finset.sum_add_distrib, sum_CStar_AStar2] at hsplit
    linarith
  ext r
  fin_cases r
  · simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [h0_E]
    have hp : ∑ j : Fin 5, (BStar j) ^ 2 * (pVal j * BStar j) = ∑ j : Fin 5, wVal j * pVal j := by
      apply Finset.sum_congr rfl; intro j _; rw [← BStar_cube j]; ring
    rw [hp]; simp [Fin.sum_univ_five, wVal, pVal]; norm_num
  · simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [h1_E]
    have hp : ∑ j : Fin 5, BStar j * CStar j * (pVal j * BStar j) =
        ∑ j : Fin 5, (rVal j) ^ 2 * wVal j * pVal j := by
      apply Finset.sum_congr rfl; intro j _; simp only [CStar]; rw [← BStar_cube j]; ring
    rw [hp]; simp [Fin.sum_univ_five, rVal, wVal, pVal]; norm_num
  · simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [h2_E]
    have hp : ∑ j : Fin 5, 2 * BStar j * AStar j * (pVal j * BStar j) =
        ∑ j : Fin 5, 2 * rVal j * wVal j * pVal j := by
      apply Finset.sum_congr rfl; intro j _; simp only [AStar]; rw [← BStar_cube j]; ring
    rw [hp]; simp [Fin.sum_univ_five, rVal, wVal, pVal]; norm_num
  · simp [J0, Matrix.mulVec, dotProduct, EBase_zero_succ 0, pVal]
  · simp [J0, Matrix.mulVec, dotProduct, congr_fun EBase_two_eq_zero 1, pVal]

lemma sP_EBase_zero : sP EBase 0 = 0 := by
  simp only [sP, Finset.sum_apply, smul_apply_zero, EBase_zero]
  convert sum_AStar_cube using 2 with j; ring

lemma sP_EBase_one : sP EBase 1 = 288 := by
  have hd := congr_fun (sderiv_sP EBase) 0
  simp only [sderiv_apply_zero, Pi.smul_apply, smul_eq_mul, sT, Finset.sum_apply,
    smul_apply_zero, EBase_zero, EBase_one] at hd
  rw [hd]
  have h : ∑ j : Fin 5, AStar j * AStar j * (pVal j * BStar j) =
      ∑ j : Fin 5, (rVal j) ^ 2 * wVal j * pVal j := by
    apply Finset.sum_congr rfl; intro j _; simp only [AStar]; rw [← BStar_cube j]; ring
  rw [h]; simp [Fin.sum_univ_five, rVal, wVal, pVal]; norm_num

/-! ### Convergence of `EBase` on some `rE > 0` via partial-sum induction -/

lemma wmem_EBase : ∃ rE > 0, (∀ i : Fin 5, WMem rE (BBase i)) ∧
    (∀ i : Fin 5, WMem rE (sderiv (BBase i))) ∧ (∀ i : Fin 5, WMem rE (EBase i)) := by
  obtain ⟨rB, hrB, hB_mem⟩ := wmem_BBase
  let r1 := rB / 2
  have hr1_pos : 0 < r1 := half_pos hrB
  have hr1_lt : r1 < rB := half_lt_self hrB
  have hB1 : ∀ i, WMem r1 (BBase i) := fun i => wmem_mono hr1_pos.le hr1_lt.le (hB_mem i)
  have hBs1 : ∀ i, WMem r1 (sderiv (BBase i)) := fun i => wmem_sderiv hr1_pos.le hr1_lt (hB_mem i)
  -- Fixed zero-constant-term perturbations F0, F1, F2 in WMem r1
  let F0 : Fin 5 → Series := fun j => BBase j ⋆ BBase j - sconst ((BStar j) ^ 2)
  let F1 : Fin 5 → Series := fun j => BBase j ⋆ sderiv (BBase j) - sconst (BStar j * CStar j)
  let F2 : Fin 5 → Series := fun j => BBase j - sconst (BStar j)
  have hF0_0 : ∀ j, F0 j 0 = 0 := fun j => by
    simp [F0, smul_apply, BBase_zero, sconst, sq]
  have hF1_0 : ∀ j, F1 j 0 = 0 := fun j => by
    simp [F1, smul_apply, BBase_zero, sderiv_BBase_zero, sconst]
  have hF2_0 : ∀ j, F2 j 0 = 0 := fun j => by
    simp [F2, BBase_zero, sconst]
  have hF0_mem : ∀ j, WMem r1 (F0 j) := fun j =>
    wmem_sub hr1_pos.le (wmem_mul hr1_pos.le (hB1 j) (hB1 j)) (wmem_sconst r1 _)
  have hF1_mem : ∀ j, WMem r1 (F1 j) := fun j =>
    wmem_sub hr1_pos.le (wmem_mul hr1_pos.le (hB1 j) (hBs1 j)) (wmem_sconst r1 _)
  have hF2_mem : ∀ j, WMem r1 (F2 j) := fun j =>
    wmem_sub hr1_pos.le (hB1 j) (wmem_sconst r1 _)
  let L : ℝ := 1 + ∑ i : Fin 5, ∑ j : Fin 5, |J0inv i j|
  have hL_pos : 0 < L := by
    have : (0 : ℝ) ≤ ∑ i : Fin 5, ∑ j : Fin 5, |J0inv i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hJ0_le : ∀ i r, |J0inv i r| ≤ L := fun i r => by
    have h1 : |J0inv i r| ≤ ∑ j : Fin 5, |J0inv i j| :=
      Finset.single_le_sum (f := fun j => |J0inv i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    have h2 : ∑ j : Fin 5, |J0inv i j| ≤ ∑ i' : Fin 5, ∑ j : Fin 5, |J0inv i' j| :=
      Finset.single_le_sum (f := fun i' => ∑ j : Fin 5, |J0inv i' j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  let MA : ℝ := 1 + ∑ j : Fin 5, |AStar j|
  let MB : ℝ := 1 + ∑ j : Fin 5, |BStar j|
  have hMA : 0 < MA := by
    have : (0 : ℝ) ≤ ∑ j : Fin 5, |AStar j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hMB : 0 < MB := by
    have : (0 : ℝ) ≤ ∑ j : Fin 5, |BStar j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let η : ℝ := min 1 (1 / (2 * L * MB))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_quad : L * MB * η ^ 2 ≤ η / 2 := by
    have h1 : η ≤ 1 / (2 * L * MB) := min_le_right _ _
    have h2 : L * MB * η ≤ 1 / 2 := by
      calc L * MB * η ≤ L * MB * (1 / (2 * L * MB)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / 2 := by field_simp [hL_pos.ne', hMB.ne']
    nlinarith
  let MF : ℝ := 1 + ∑ j : Fin 5, (wnorm r1 (F0 j) + wnorm r1 (F1 j) + wnorm r1 (F2 j))
  have hMF : 0 < MF := by
    have : (0 : ℝ) ≤ ∑ j : Fin 5, (wnorm r1 (F0 j) + wnorm r1 (F1 j) + wnorm r1 (F2 j)) :=
      Finset.sum_nonneg fun j _ => add_nonneg (add_nonneg (wnorm_nonneg hr1_pos.le _)
        (wnorm_nonneg hr1_pos.le _)) (wnorm_nonneg hr1_pos.le _)
    linarith
  let Klin : ℝ := L * MF * (2 * (MA + 1) + (MA + 1) ^ 2)
  have hKlin_pos : 0 < Klin := by positivity
  let rE : ℝ := min r1 (η * r1 / (2 * Klin))
  have hrE_pos : 0 < rE := lt_min hr1_pos (by positivity)
  have hrE_le : rE ≤ r1 := min_le_left _ _
  have hF_small : ∑ j : Fin 5, (wnorm rE (F0 j) + wnorm rE (F1 j) + wnorm rE (F2 j)) ≤
      (rE / r1) * MF := by
    have hterm : ∀ j : Fin 5, wnorm rE (F0 j) + wnorm rE (F1 j) + wnorm rE (F2 j) ≤
        (rE / r1) * (wnorm r1 (F0 j) + wnorm r1 (F1 j) + wnorm r1 (F2 j)) := fun j => by
      have h0 := wnorm_le_of_zero hrE_pos.le hrE_le hr1_pos (hF0_0 j) (hF0_mem j)
      have h1 := wnorm_le_of_zero hrE_pos.le hrE_le hr1_pos (hF1_0 j) (hF1_mem j)
      have h2 := wnorm_le_of_zero hrE_pos.le hrE_le hr1_pos (hF2_0 j) (hF2_mem j)
      linarith
    calc ∑ j : Fin 5, (wnorm rE (F0 j) + wnorm rE (F1 j) + wnorm rE (F2 j))
        ≤ ∑ j : Fin 5, (rE / r1) * (wnorm r1 (F0 j) + wnorm r1 (F1 j) + wnorm r1 (F2 j)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (rE / r1) * ∑ j : Fin 5, (wnorm r1 (F0 j) + wnorm r1 (F1 j) + wnorm r1 (F2 j)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (rE / r1) * MF := mul_le_mul_of_nonneg_left (by simp only [MF]; linarith) (by positivity)
  let U : Fin 5 → Series := fun j => EBase j - sconst (AStar j)
  have hU0 : ∀ j, U j 0 = 0 := fun j => by simp [U, EBase_zero, sconst]
  -- Partial-sum induction: ∀ N j, ∑ m ∈ range N, |U j m| * rE^m ≤ η
  have hS : ∀ N j, ∑ m ∈ range N, |U j m| * rE ^ m ≤ η := by
    intro N
    induction N with
    | zero => intro j; simp; exact hη_pos.le
    | succ N ih =>
      intro i
      rw [Finset.sum_range_succ']
      simp only [hU0 i, abs_zero, zero_mul, add_zero]
      let UN : Fin 5 → Series := fun j m => if m < N then U j m else 0
      let EN : Fin 5 → Series := fun j => sconst (AStar j) + UN j
      have hUN_sum : ∀ j, ∑ m ∈ range (N + 1), |UN j m| * rE ^ m ≤ η := fun j => by
        rw [Finset.sum_range_succ]
        simp only [UN, lt_self_iff_false, ↓reduceIte, abs_zero, zero_mul, add_zero]
        have heq : ∑ m ∈ range N, |(if m < N then U j m else 0)| * rE ^ m =
            ∑ m ∈ range N, |U j m| * rE ^ m :=
          Finset.sum_congr rfl fun m hm => by simp [Finset.mem_range.mp hm]
        rw [heq]; exact ih j
      have hEN_sum : ∀ j, ∑ m ∈ range (N + 1), |EN j m| * rE ^ m ≤ |AStar j| + η := fun j => by
        have h1 : ∀ m ∈ range (N + 1), |EN j m| * rE ^ m ≤
            |sconst (AStar j) m| * rE ^ m + |UN j m| * rE ^ m := fun m _ => by
          calc |EN j m| * rE ^ m ≤ (|sconst (AStar j) m| + |UN j m|) * rE ^ m :=
                mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hrE_pos.le m)
            _ = _ := add_mul _ _ _
        calc ∑ m ∈ range (N + 1), |EN j m| * rE ^ m
            ≤ ∑ m ∈ range (N + 1), (|sconst (AStar j) m| * rE ^ m + |UN j m| * rE ^ m) :=
              Finset.sum_le_sum h1
          _ = (∑ m ∈ range (N + 1), |sconst (AStar j) m| * rE ^ m) +
                (∑ m ∈ range (N + 1), |UN j m| * rE ^ m) := Finset.sum_add_distrib
          _ ≤ wnorm rE (sconst (AStar j)) + η :=
              add_le_add (sum_range_le_wnorm hrE_pos.le (wmem_sconst rE _) _) (hUN_sum j)
          _ = |AStar j| + η := by rw [wnorm_sconst]
      -- Express U i (k + 1) via J0inv * rhs(EN) for every k < N!
      have hrec_k : ∀ k ∈ range N,
          |U i (k + 1)| * rE ^ (k + 1) ≤
          L * ((∑ j : Fin 5, |(F0 j ⋆ EN j) (k + 1)| * rE ^ (k + 1)) +
               (∑ j : Fin 5, |(F1 j ⋆ EN j) (k + 1)| * rE ^ (k + 1)) +
               (∑ j : Fin 5, |((F2 j ⋆ EN j) ⋆ EN j) (k + 1)| * rE ^ (k + 1)) +
               (∑ j : Fin 5, |BStar j| * (|(UN j ⋆ UN j) (k + 1)| * rE ^ (k + 1)))) := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        let Etr : Fin 5 → Series := fun j m => if m ≤ k then EBase j m else 0
        have hE_eq : ∀ j m, m ≤ k → Etr j m = EN j m := fun j m hm => by
          have hmN : m < N := by omega
          simp only [Etr, hm, ↓reduceIte, EN, UN, hmN, Pi.add_apply, U, Pi.sub_apply]
          ring
        have hrec := EBase_rec_eq k
        have hU_eq : U i (k + 1) = EBase i (k + 1) := by simp [U, sconst]
        have hsol : (fun j => EBase j (k + 1)) = J0inv *ᵥ (J0 *ᵥ (fun j => EBase j (k + 1))) := by
          rw [Matrix.mulVec_mulVec, J0inv_mul, Matrix.one_mulVec]
        have hi_eq := congr_fun hsol i
        rw [hrec] at hi_eq
        have hEtr_EN : ∀ j, ((BBase j ⋆ BBase j) ⋆ Etr j) (k + 1) = (F0 j ⋆ EN j) (k + 1) := fun j => by
          have h1 : (BBase j ⋆ BBase j) ⋆ Etr j =
              F0 j ⋆ Etr j + sconst ((BStar j) ^ 2) ⋆ Etr j := by
            simp only [F0, sub_smul]; abel
          rw [h1, Pi.add_apply]
          have h2 : (sconst ((BStar j) ^ 2) ⋆ Etr j) (k + 1) = 0 := by
            rw [sconst_smul]; simp [Etr, show ¬(k + 1 ≤ k) by omega]
          rw [h2, add_zero]
          simp only [smul_apply]
          apply Finset.sum_congr rfl; intro a ha
          have hak : a ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          by_cases ha0 : a = 0
          · subst ha0; simp [hF0_0 j]
          · rw [hE_eq j (k + 1 - a) (by omega)]
        have hR0 : sT BBase BBase Etr (k + 1) = ∑ j : Fin 5, (F0 j ⋆ EN j) (k + 1) := by
          simp only [sT, Finset.sum_apply]
          exact Finset.sum_congr rfl fun j _ => hEtr_EN j
        have hR1 : sT BBase (fun j => sderiv (BBase j)) Etr (k + 1) =
            ∑ j : Fin 5, (F1 j ⋆ EN j) (k + 1) := by
          simp only [sT, Finset.sum_apply]
          apply Finset.sum_congr rfl; intro j _
          have h1 : (BBase j ⋆ sderiv (BBase j)) ⋆ Etr j =
              F1 j ⋆ Etr j + sconst (BStar j * CStar j) ⋆ Etr j := by
            simp only [F1, sub_smul]; abel
          rw [h1, Pi.add_apply]
          have h2 : (sconst (BStar j * CStar j) ⋆ Etr j) (k + 1) = 0 := by
            rw [sconst_smul]; simp [Etr, show ¬(k + 1 ≤ k) by omega]
          rw [h2, add_zero]
          simp only [smul_apply]
          apply Finset.sum_congr rfl; intro a ha
          have hak : a ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          by_cases ha0 : a = 0
          · subst ha0; simp [hF1_0 j]
          · rw [hE_eq j (k + 1 - a) (by omega)]
        have hR2 : sT BBase Etr Etr (k + 1) =
            ∑ j : Fin 5, (((F2 j ⋆ EN j) ⋆ EN j) (k + 1) + BStar j * (UN j ⋆ UN j) (k + 1)) := by
          simp only [sT, Finset.sum_apply]
          apply Finset.sum_congr rfl; intro j _
          have h1 : (BBase j ⋆ Etr j) ⋆ Etr j =
              (F2 j ⋆ Etr j) ⋆ Etr j + (sconst (BStar j) ⋆ Etr j) ⋆ Etr j := by
            simp only [F2, sub_smul]; abel
          rw [h1, Pi.add_apply]
          have hpart1 : ((F2 j ⋆ Etr j) ⋆ Etr j) (k + 1) = ((F2 j ⋆ EN j) ⋆ EN j) (k + 1) := by
            have hstep1 : ∀ m ≤ k, (F2 j ⋆ Etr j) m = (F2 j ⋆ EN j) m := fun m hm => by
              simp only [smul_apply]
              apply Finset.sum_congr rfl; intro a ha
              have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              rw [hE_eq j (m - a) (by omega)]
            have hstep1_k1 : (F2 j ⋆ Etr j) (k + 1) = (F2 j ⋆ EN j) (k + 1) := by
              simp only [smul_apply]
              apply Finset.sum_congr rfl; intro a ha
              have hak : a ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              by_cases ha0 : a = 0
              · subst ha0; simp [hF2_0 j]
              · rw [hE_eq j (k + 1 - a) (by omega)]
            simp only [smul_apply]
            apply Finset.sum_congr rfl; intro a ha
            have hak : a ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            by_cases ha0 : a = 0
            · subst ha0
              have h0 : (F2 j ⋆ Etr j) 0 = 0 := by simp [smul_apply_zero, hF2_0 j]
              have h0' : (F2 j ⋆ EN j) 0 = 0 := by simp [smul_apply_zero, hF2_0 j]
              simp only [smul_apply] at h0 h0'
              rw [h0, h0', zero_mul, zero_mul]
            · have hsub : k + 1 - a ≤ k := by omega
              rw [hE_eq j (k + 1 - a) hsub]
              by_cases hak' : a = k + 1
              · subst hak'; simp only [smul_apply] at hstep1_k1; rw [hstep1_k1]
              · have h2 := hstep1 a (by omega); simp only [smul_apply] at h2; rw [h2]
          have hpart2 : ((sconst (BStar j) ⋆ Etr j) ⋆ Etr j) (k + 1) =
              BStar j * (UN j ⋆ UN j) (k + 1) := by
            rw [sconst_smul, smul_const_left, Pi.smul_apply, smul_eq_mul]
            congr 1
            simp only [smul_apply]
            apply Finset.sum_congr rfl; intro a ha
            have hak : a ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have hUN0 : UN j 0 = 0 := by simp [UN, hU0 j]
            by_cases ha0 : a = 0
            · subst ha0; simp [Etr, show ¬(k + 1 ≤ k) by omega, hUN0]
            · by_cases hak' : a = k + 1
              · subst hak'; simp [Etr, show ¬(k + 1 ≤ k) by omega, hUN0]
              · have h1' : a < N := by omega
                have h2' : k + 1 - a < N := by omega
                have h1'' : a ≤ k := by omega
                have h2'' : k + 1 - a ≤ k := by omega
                have hne : k + 1 - a ≠ 0 := by omega
                simp [Etr, h1'', h2'', UN, h1', h2', U, sconst, ha0, hne]
          rw [hpart1, hpart2]
        have hi_eq' : U i (k + 1) =
            J0inv i 0 * -sT BBase BBase Etr (k + 1) +
            J0inv i 1 * -sT BBase (fun j => sderiv (BBase j)) Etr (k + 1) +
            J0inv i 2 * -sT BBase Etr Etr (k + 1) := by
          rw [hU_eq, hi_eq]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Etr]
        rw [hi_eq']
        have htri : |J0inv i 0 * -sT BBase BBase Etr (k + 1) +
            J0inv i 1 * -sT BBase (fun j => sderiv (BBase j)) Etr (k + 1) +
            J0inv i 2 * -sT BBase Etr Etr (k + 1)| ≤
            L * (|sT BBase BBase Etr (k + 1)| +
                 |sT BBase (fun j => sderiv (BBase j)) Etr (k + 1)| +
                 |sT BBase Etr Etr (k + 1)|) := by
          have ha1 := abs_add_le
            (J0inv i 0 * -sT BBase BBase Etr (k + 1) +
              J0inv i 1 * -sT BBase (fun j => sderiv (BBase j)) Etr (k + 1))
            (J0inv i 2 * -sT BBase Etr Etr (k + 1))
          have ha2 := abs_add_le (J0inv i 0 * -sT BBase BBase Etr (k + 1))
            (J0inv i 1 * -sT BBase (fun j => sderiv (BBase j)) Etr (k + 1))
          simp only [abs_mul, abs_neg] at ha1 ha2
          have hb0 := mul_le_mul_of_nonneg_right (hJ0_le i 0) (abs_nonneg (sT BBase BBase Etr (k + 1)))
          have hb1 := mul_le_mul_of_nonneg_right (hJ0_le i 1)
            (abs_nonneg (sT BBase (fun j => sderiv (BBase j)) Etr (k + 1)))
          have hb2 := mul_le_mul_of_nonneg_right (hJ0_le i 2) (abs_nonneg (sT BBase Etr Etr (k + 1)))
          linarith
        have hbR0 : |sT BBase BBase Etr (k + 1)| ≤ ∑ j : Fin 5, |(F0 j ⋆ EN j) (k + 1)| := by
          rw [hR0]; exact Finset.abs_sum_le_sum_abs _ _
        have hbR1 : |sT BBase (fun j => sderiv (BBase j)) Etr (k + 1)| ≤
            ∑ j : Fin 5, |(F1 j ⋆ EN j) (k + 1)| := by
          rw [hR1]; exact Finset.abs_sum_le_sum_abs _ _
        have hbR2 : |sT BBase Etr Etr (k + 1)| ≤
            (∑ j : Fin 5, |((F2 j ⋆ EN j) ⋆ EN j) (k + 1)|) +
            (∑ j : Fin 5, |BStar j| * |(UN j ⋆ UN j) (k + 1)|) := by
          rw [hR2]
          calc |∑ j : Fin 5, (((F2 j ⋆ EN j) ⋆ EN j) (k + 1) + BStar j * (UN j ⋆ UN j) (k + 1))|
              ≤ ∑ j : Fin 5, |((F2 j ⋆ EN j) ⋆ EN j) (k + 1) + BStar j * (UN j ⋆ UN j) (k + 1)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin 5, (|((F2 j ⋆ EN j) ⋆ EN j) (k + 1)| + |BStar j| * |(UN j ⋆ UN j) (k + 1)|) := by
                apply Finset.sum_le_sum; intro j _
                have h := abs_add_le (((F2 j ⋆ EN j) ⋆ EN j) (k + 1)) (BStar j * (UN j ⋆ UN j) (k + 1))
                rw [abs_mul] at h; exact h
            _ = _ := Finset.sum_add_distrib
        have hsum_le : |sT BBase BBase Etr (k + 1)| +
            |sT BBase (fun j => sderiv (BBase j)) Etr (k + 1)| +
            |sT BBase Etr Etr (k + 1)| ≤
            (∑ j : Fin 5, |(F0 j ⋆ EN j) (k + 1)|) +
            (∑ j : Fin 5, |(F1 j ⋆ EN j) (k + 1)|) +
            (∑ j : Fin 5, |((F2 j ⋆ EN j) ⋆ EN j) (k + 1)|) +
            (∑ j : Fin 5, |BStar j| * |(UN j ⋆ UN j) (k + 1)|) := by linarith
        calc _ ≤ (L * ((∑ j : Fin 5, |(F0 j ⋆ EN j) (k + 1)|) +
              (∑ j : Fin 5, |(F1 j ⋆ EN j) (k + 1)|) +
              (∑ j : Fin 5, |((F2 j ⋆ EN j) ⋆ EN j) (k + 1)|) +
              (∑ j : Fin 5, |BStar j| * |(UN j ⋆ UN j) (k + 1)|))) * rE ^ (k + 1) :=
              mul_le_mul_of_nonneg_right
                (htri.trans (mul_le_mul_of_nonneg_left hsum_le hL_pos.le))
                (pow_nonneg hrE_pos.le _)
          _ = L * ((∑ j : Fin 5, |(F0 j ⋆ EN j) (k + 1)| * rE ^ (k + 1)) +
               (∑ j : Fin 5, |(F1 j ⋆ EN j) (k + 1)| * rE ^ (k + 1)) +
               (∑ j : Fin 5, |((F2 j ⋆ EN j) ⋆ EN j) (k + 1)| * rE ^ (k + 1)) +
               (∑ j : Fin 5, |BStar j| * (|(UN j ⋆ UN j) (k + 1)| * rE ^ (k + 1)))) := by
              rw [mul_assoc]; congr 1
              simp only [add_mul, Finset.sum_mul, mul_assoc]
      have hsum_all := Finset.sum_le_sum hrec_k
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib] at hsum_all
      have hEN_le : ∀ j, ∑ m ∈ range (N + 1), |EN j m| * rE ^ m ≤ MA + 1 := fun j => by
        have h1 : |AStar j| ≤ ∑ j' : Fin 5, |AStar j'| :=
          Finset.single_le_sum (f := fun j' => |AStar j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        linarith [hEN_sum j]
      have hS0 : ∑ k ∈ range N, ∑ j : Fin 5, |(F0 j ⋆ EN j) (k + 1)| * rE ^ (k + 1) ≤
          (∑ j : Fin 5, wnorm rE (F0 j)) * (MA + 1) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        apply Finset.sum_le_sum; intro j _
        calc ∑ k ∈ range N, |(F0 j ⋆ EN j) (k + 1)| * rE ^ (k + 1)
            ≤ ∑ k ∈ range (N + 1), |(F0 j ⋆ EN j) k| * rE ^ k := by
              rw [Finset.sum_range_succ']; linarith [mul_nonneg (abs_nonneg ((F0 j ⋆ EN j) 0)) (pow_nonneg hrE_pos.le 0)]
          _ ≤ (∑ m ∈ range (N + 1), |F0 j m| * rE ^ m) * (∑ m ∈ range (N + 1), |EN j m| * rE ^ m) :=
              sum_range_mul_le hrE_pos.le (F0 j) (EN j) (N + 1)
          _ ≤ wnorm rE (F0 j) * (MA + 1) :=
              mul_le_mul (sum_range_le_wnorm hrE_pos.le (wmem_mono hrE_pos.le hrE_le (hF0_mem j)) _)
                (hEN_le j) (Finset.sum_nonneg fun _ _ => by positivity) (wnorm_nonneg hrE_pos.le _)
      have hS1 : ∑ k ∈ range N, ∑ j : Fin 5, |(F1 j ⋆ EN j) (k + 1)| * rE ^ (k + 1) ≤
          (∑ j : Fin 5, wnorm rE (F1 j)) * (MA + 1) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        apply Finset.sum_le_sum; intro j _
        calc ∑ k ∈ range N, |(F1 j ⋆ EN j) (k + 1)| * rE ^ (k + 1)
            ≤ ∑ k ∈ range (N + 1), |(F1 j ⋆ EN j) k| * rE ^ k := by
              rw [Finset.sum_range_succ']; linarith [mul_nonneg (abs_nonneg ((F1 j ⋆ EN j) 0)) (pow_nonneg hrE_pos.le 0)]
          _ ≤ (∑ m ∈ range (N + 1), |F1 j m| * rE ^ m) * (∑ m ∈ range (N + 1), |EN j m| * rE ^ m) :=
              sum_range_mul_le hrE_pos.le (F1 j) (EN j) (N + 1)
          _ ≤ wnorm rE (F1 j) * (MA + 1) :=
              mul_le_mul (sum_range_le_wnorm hrE_pos.le (wmem_mono hrE_pos.le hrE_le (hF1_mem j)) _)
                (hEN_le j) (Finset.sum_nonneg fun _ _ => by positivity) (wnorm_nonneg hrE_pos.le _)
      have hS2 : ∑ k ∈ range N, ∑ j : Fin 5, |((F2 j ⋆ EN j) ⋆ EN j) (k + 1)| * rE ^ (k + 1) ≤
          (∑ j : Fin 5, wnorm rE (F2 j)) * (MA + 1) ^ 2 := by
        rw [Finset.sum_comm, Finset.sum_mul]
        apply Finset.sum_le_sum; intro j _
        calc ∑ k ∈ range N, |((F2 j ⋆ EN j) ⋆ EN j) (k + 1)| * rE ^ (k + 1)
            ≤ ∑ k ∈ range (N + 1), |((F2 j ⋆ EN j) ⋆ EN j) k| * rE ^ k := by
              rw [Finset.sum_range_succ']; linarith [mul_nonneg (abs_nonneg (((F2 j ⋆ EN j) ⋆ EN j) 0)) (pow_nonneg hrE_pos.le 0)]
          _ ≤ (∑ m ∈ range (N + 1), |(F2 j ⋆ EN j) m| * rE ^ m) *
                (∑ m ∈ range (N + 1), |EN j m| * rE ^ m) :=
              sum_range_mul_le hrE_pos.le (F2 j ⋆ EN j) (EN j) (N + 1)
          _ ≤ ((∑ m ∈ range (N + 1), |F2 j m| * rE ^ m) * (∑ m ∈ range (N + 1), |EN j m| * rE ^ m)) *
                (∑ m ∈ range (N + 1), |EN j m| * rE ^ m) :=
              mul_le_mul_of_nonneg_right (sum_range_mul_le hrE_pos.le (F2 j) (EN j) (N + 1))
                (Finset.sum_nonneg fun _ _ => by positivity)
          _ ≤ (wnorm rE (F2 j) * (MA + 1)) * (MA + 1) :=
              mul_le_mul (mul_le_mul (sum_range_le_wnorm hrE_pos.le (wmem_mono hrE_pos.le hrE_le (hF2_mem j)) _)
                (hEN_le j) (Finset.sum_nonneg fun _ _ => by positivity) (wnorm_nonneg hrE_pos.le _))
                (hEN_le j) (Finset.sum_nonneg fun _ _ => by positivity)
                (mul_nonneg (wnorm_nonneg hrE_pos.le _) (by positivity))
          _ = wnorm rE (F2 j) * (MA + 1) ^ 2 := by ring
      have hS3 : ∑ k ∈ range N, ∑ j : Fin 5, |BStar j| * (|(UN j ⋆ UN j) (k + 1)| * rE ^ (k + 1)) ≤
          MB * η ^ 2 := by
        rw [Finset.sum_comm]
        calc ∑ j : Fin 5, ∑ k ∈ range N, |BStar j| * (|(UN j ⋆ UN j) (k + 1)| * rE ^ (k + 1))
            = ∑ j : Fin 5, |BStar j| * ∑ k ∈ range N, |(UN j ⋆ UN j) (k + 1)| * rE ^ (k + 1) :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ j : Fin 5, |BStar j| * η ^ 2 := by
              apply Finset.sum_le_sum; intro j _
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc ∑ k ∈ range N, |(UN j ⋆ UN j) (k + 1)| * rE ^ (k + 1)
                  ≤ ∑ k ∈ range (N + 1), |(UN j ⋆ UN j) k| * rE ^ k := by
                    rw [Finset.sum_range_succ']; linarith [mul_nonneg (abs_nonneg ((UN j ⋆ UN j) 0)) (pow_nonneg hrE_pos.le 0)]
                _ ≤ (∑ m ∈ range (N + 1), |UN j m| * rE ^ m) * (∑ m ∈ range (N + 1), |UN j m| * rE ^ m) :=
                    sum_range_mul_le hrE_pos.le (UN j) (UN j) (N + 1)
                _ ≤ η * η := mul_le_mul (hUN_sum j) (hUN_sum j)
                    (Finset.sum_nonneg fun _ _ => by positivity) hη_pos.le
                _ = η ^ 2 := (sq η).symm
          _ = (∑ j : Fin 5, |BStar j|) * η ^ 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ MB * η ^ 2 := mul_le_mul_of_nonneg_right (by simp only [MB]; linarith) (sq_nonneg η)
      have hsum_F_nn : 0 ≤ ∑ j : Fin 5, wnorm rE (F0 j) := Finset.sum_nonneg fun _ _ => wnorm_nonneg hrE_pos.le _
      have hsum_F1_nn : 0 ≤ ∑ j : Fin 5, wnorm rE (F1 j) := Finset.sum_nonneg fun _ _ => wnorm_nonneg hrE_pos.le _
      have hsum_F2_nn : 0 ≤ ∑ j : Fin 5, wnorm rE (F2 j) := Finset.sum_nonneg fun _ _ => wnorm_nonneg hrE_pos.le _
      have hF_split : (∑ j : Fin 5, wnorm rE (F0 j)) + (∑ j : Fin 5, wnorm rE (F1 j)) +
          (∑ j : Fin 5, wnorm rE (F2 j)) ≤ (rE / r1) * MF := by
        simpa only [Finset.sum_add_distrib] using hF_small
      have hlin_bound : L * ((∑ j : Fin 5, wnorm rE (F0 j)) * (MA + 1) +
            (∑ j : Fin 5, wnorm rE (F1 j)) * (MA + 1) +
            (∑ j : Fin 5, wnorm rE (F2 j)) * (MA + 1) ^ 2) ≤ η / 2 := by
        have h1 : (∑ j : Fin 5, wnorm rE (F0 j)) * (MA + 1) +
            (∑ j : Fin 5, wnorm rE (F1 j)) * (MA + 1) +
            (∑ j : Fin 5, wnorm rE (F2 j)) * (MA + 1) ^ 2 ≤
            ((rE / r1) * MF) * (2 * (MA + 1) + (MA + 1) ^ 2) := by
          have ha : ∑ j : Fin 5, wnorm rE (F0 j) ≤ (rE / r1) * MF := by linarith
          have hb : ∑ j : Fin 5, wnorm rE (F1 j) ≤ (rE / r1) * MF := by linarith
          have hc : ∑ j : Fin 5, wnorm rE (F2 j) ≤ (rE / r1) * MF := by linarith
          nlinarith
        have h2 : L * (((rE / r1) * MF) * (2 * (MA + 1) + (MA + 1) ^ 2)) = (rE / r1) * Klin := by
          simp only [Klin]; ring
        have hrE_le2 : rE ≤ η * r1 / (2 * Klin) := min_le_right _ _
        have h3 : (rE / r1) * Klin ≤ η / 2 := by
          calc (rE / r1) * Klin ≤ ((η * r1 / (2 * Klin)) / r1) * Klin :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrE_le2 hr1_pos.le) hKlin_pos.le
            _ = η / 2 := by field_simp [hr1_pos.ne', hKlin_pos.ne']
        nlinarith
      calc ∑ k ∈ range N, |U i (k + 1)| * rE ^ (k + 1)
          ≤ L * ((∑ j : Fin 5, wnorm rE (F0 j)) * (MA + 1) +
                 (∑ j : Fin 5, wnorm rE (F1 j)) * (MA + 1) +
                 (∑ j : Fin 5, wnorm rE (F2 j)) * (MA + 1) ^ 2 +
                 MB * η ^ 2) :=
            hsum_all.trans (mul_le_mul_of_nonneg_left (by linarith) hL_pos.le)
        _ = L * ((∑ j : Fin 5, wnorm rE (F0 j)) * (MA + 1) +
                 (∑ j : Fin 5, wnorm rE (F1 j)) * (MA + 1) +
                 (∑ j : Fin 5, wnorm rE (F2 j)) * (MA + 1) ^ 2) + L * MB * η ^ 2 := by ring
        _ ≤ η / 2 + η / 2 := add_le_add hlin_bound hη_quad
        _ = η := by ring
  refine ⟨rE, hrE_pos, fun i => wmem_mono hrE_pos.le hrE_le (hB1 i),
    fun i => wmem_mono hrE_pos.le hrE_le (hBs1 i), fun i => ?_⟩
  have hU_mem : WMem rE (U i) := (wmem_of_sum_range_le hrE_pos.le fun N => hS N i).1
  have hE_eq : EBase i = U i + sconst (AStar i) := by simp [U]
  rw [hE_eq]
  exact wmem_add hrE_pos.le hU_mem (wmem_sconst rE _)

/-! ### Normalized unscaled curve `(AtBase, BBase, qBase)` and `KBase` -/

def QBase : Series := sshift (sP EBase)
def αBase : Series := scbrtPos (sinv QBase)
def AtBase (i : Fin 5) : Series := αBase ⋆ EBase i
def qBase : Series := sT AtBase AtBase (fun i => sderiv (BBase i))

lemma QBase_zero : QBase 0 = 288 := sP_EBase_one

lemma svar_smul_QBase : svar ⋆ QBase = sP EBase := by
  have h := svar_smul_sshift (sP EBase)
  rw [sP_EBase_zero] at h
  have h0 : sconst (0 : ℝ) = 0 := by funext k; simp [sconst]
  rw [h0, add_zero] at h
  exact h

lemma αBase_cube : (αBase ⋆ αBase) ⋆ αBase = sinv QBase :=
  scbrtPos_cube (by rw [sinv_zero, QBase_zero]; norm_num)

lemma αBase_zero : αBase 0 = (288 : ℝ) ^ (-(3 : ℝ)⁻¹) := by
  rw [αBase, scbrtPos_zero, sinv_zero, QBase_zero, Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num)]

def lamBase : ℝ := (288 : ℝ) ^ (-(3 : ℝ)⁻¹)

lemma lamBase_pos : 0 < lamBase := Real.rpow_pos_of_pos (by norm_num) _

lemma AtBase_zero (i : Fin 5) : AtBase i 0 = lamBase * AStar i := by
  simp [AtBase, smul_apply_zero, αBase_zero, lamBase, EBase_zero]

lemma AtBase_two_eq_zero : AtBase 2 = 0 := by
  simp [AtBase, EBase_two_eq_zero, smul_zero]

lemma sP_AtBase : sP AtBase = svar := by
  unfold sP AtBase
  have hterm : ∀ i : Fin 5, ((αBase ⋆ EBase i) ⋆ (αBase ⋆ EBase i)) ⋆ (αBase ⋆ EBase i) =
      ((αBase ⋆ αBase) ⋆ αBase) ⋆ ((EBase i ⋆ EBase i) ⋆ EBase i) := fun i => by
    simp only [smul_assoc]
    rw [smul_comm (EBase i) (αBase ⋆ _), ← smul_assoc αBase, smul_comm (EBase i) (αBase ⋆ _)]
    simp only [smul_assoc]
  simp_rw [hterm, ← smul_sum, αBase_cube]
  change sinv QBase ⋆ sP EBase = svar
  rw [← svar_smul_QBase, smul_comm (sinv QBase), smul_assoc,
    smul_sinv (by rw [QBase_zero]; norm_num), smul_sconst_one]

lemma sT_AtBase_AtBase_BBase : sT AtBase AtBase BBase = 0 := by
  unfold sT AtBase
  have hterm : ∀ i : Fin 5, ((αBase ⋆ EBase i) ⋆ (αBase ⋆ EBase i)) ⋆ BBase i =
      (αBase ⋆ αBase) ⋆ ((BBase i ⋆ EBase i) ⋆ EBase i) := fun i => by
    simp only [smul_assoc]
    rw [smul_comm (EBase i) (αBase ⋆ _), smul_comm (EBase i) (BBase i)]
    simp only [smul_assoc]
  simp_rw [hterm, ← smul_sum]
  change (αBase ⋆ αBase) ⋆ sT BBase EBase EBase = 0
  rw [sT_BBase_EBase_EBase, smul_zero]

lemma sT_AtBase_BBase_BBase : sT AtBase BBase BBase = 0 := by
  unfold sT AtBase
  have hterm : ∀ i : Fin 5, ((αBase ⋆ EBase i) ⋆ BBase i) ⋆ BBase i =
      αBase ⋆ ((BBase i ⋆ BBase i) ⋆ EBase i) := fun i => by
    simp only [smul_assoc]
    rw [smul_comm (EBase i) (BBase i ⋆ BBase i)]
    simp only [smul_assoc]
  simp_rw [hterm, ← smul_sum]
  change αBase ⋆ sT BBase BBase EBase = 0
  rw [sT_BBase_BBase_EBase, smul_zero]

lemma sT_AtBase_BBase_BBase' : sT AtBase BBase (fun i => sderiv (BBase i)) = 0 := by
  unfold sT AtBase
  have hterm : ∀ i : Fin 5, ((αBase ⋆ EBase i) ⋆ BBase i) ⋆ sderiv (BBase i) =
      αBase ⋆ ((BBase i ⋆ sderiv (BBase i)) ⋆ EBase i) := fun i => by
    simp only [smul_assoc]
    rw [smul_comm (EBase i) (BBase i ⋆ sderiv (BBase i))]
    simp only [smul_assoc]
  simp_rw [hterm, ← smul_sum]
  change αBase ⋆ sT BBase (fun i => sderiv (BBase i)) EBase = 0
  rw [sT_BBase_BBase'_EBase, smul_zero]

/-! ### Base-scale `μBase`, `AhBase`, `M4Base`, `KBase`, and invertibility of `KBase(0)` -/

def R1Base : ℝ :=
  (∑ i : Fin 5, (sderiv (AtBase i) 0) ^ 2 * BStar i) + (1 / 2 : ℝ) * (sderiv qBase 0)

def μBase : ℝ := -(3 * lamBase ^ 2) * R1Base

def wBase : Fin 4 → ℝ := ![3 * μBase ^ 2, -(3 * lamBase ^ 2), -(3 * μBase), 1]

def AhBase (i : Fin 5) : Series := AtBase i + μBase • BBase i

def M4Base : Fin 4 → Fin 5 → Series
  | 0, j => BBase j ⋆ BBase j
  | 1, j => BBase j ⋆ sderiv (BBase j)
  | 2, j => (2 : ℝ) • (AhBase j ⋆ BBase j)
  | 3, j => (3 : ℝ) • (AhBase j ⋆ AhBase j)

def KBase : Matrix (Fin 5) (Fin 5) Series :=
  Matrix.of fun r c =>
    match r with
    | 0 => M4Base 0 c
    | 1 => M4Base 1 c
    | 2 => M4Base 2 c
    | 3 => sshift (∑ m : Fin 4, wBase m • M4Base m c)
    | 4 => sconst (if c = 2 then (1 : ℝ) else 0)

lemma wBase_dot_M4Base_zero (j : Fin 5) :
    (∑ m : Fin 4, wBase m • M4Base m j) 0 = 0 := by
  simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, wBase, M4Base,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, smul_apply_zero, AhBase, Pi.add_apply, BBase_zero,
    sderiv_BBase_zero, AtBase_zero]
  simp only [AStar, CStar]
  ring

lemma sP_AhBase : sP AhBase = svar := by
  unfold sP AhBase
  have hterm : ∀ i : Fin 5,
      ((AtBase i + μBase • BBase i) ⋆ (AtBase i + μBase • BBase i)) ⋆ (AtBase i + μBase • BBase i) =
      ((AtBase i ⋆ AtBase i) ⋆ AtBase i) +
      (3 * μBase) • ((AtBase i ⋆ AtBase i) ⋆ BBase i) +
      (3 * μBase ^ 2) • ((AtBase i ⋆ BBase i) ⋆ BBase i) +
      (μBase ^ 3) • ((BBase i ⋆ BBase i) ⋆ BBase i) := fun i => by
    simp only [smul_add, add_smul, smul_const_left, smul_const_right, smul_assoc]
    have h1 : BBase i ⋆ (AtBase i ⋆ AtBase i) = AtBase i ⋆ (AtBase i ⋆ BBase i) := by
      rw [smul_comm (BBase i), smul_assoc]
    have h2 : AtBase i ⋆ (BBase i ⋆ AtBase i) = AtBase i ⋆ (AtBase i ⋆ BBase i) := by
      rw [smul_comm (BBase i)]
    have h3 : BBase i ⋆ (BBase i ⋆ AtBase i) = AtBase i ⋆ (BBase i ⋆ BBase i) := by
      rw [← smul_assoc, smul_comm]
    have h4 : BBase i ⋆ (AtBase i ⋆ BBase i) = AtBase i ⋆ (BBase i ⋆ BBase i) := by
      rw [← smul_assoc, smul_comm (BBase i) (AtBase i), smul_assoc]
    rw [h1, h2, h3, h4]
    funext k; simp; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  change sP AtBase + (3 * μBase) • sT AtBase AtBase BBase +
      (3 * μBase ^ 2) • sT AtBase BBase BBase + (μBase ^ 3) • sP BBase = svar
  rw [sP_AtBase, sT_AtBase_AtBase_BBase, sT_AtBase_BBase_BBase, sP_BBase]
  simp

lemma sT_AhBase_AhBase_BBase : sT AhBase AhBase BBase = 0 := by
  unfold sT AhBase
  have hterm : ∀ i : Fin 5,
      ((AtBase i + μBase • BBase i) ⋆ (AtBase i + μBase • BBase i)) ⋆ BBase i =
      ((AtBase i ⋆ AtBase i) ⋆ BBase i) +
      (2 * μBase) • ((AtBase i ⋆ BBase i) ⋆ BBase i) +
      (μBase ^ 2) • ((BBase i ⋆ BBase i) ⋆ BBase i) := fun i => by
    simp only [smul_add, add_smul, smul_const_left, smul_const_right, smul_assoc]
    have h1 : BBase i ⋆ (AtBase i ⋆ BBase i) = AtBase i ⋆ (BBase i ⋆ BBase i) := by
      rw [← smul_assoc, smul_comm (BBase i) (AtBase i), smul_assoc]
    rw [h1]
    funext k; simp; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  change sT AtBase AtBase BBase + (2 * μBase) • sT AtBase BBase BBase + (μBase ^ 2) • sP BBase = 0
  rw [sT_AtBase_AtBase_BBase, sT_AtBase_BBase_BBase, sP_BBase]; simp

lemma sT_AhBase_BBase_BBase : sT AhBase BBase BBase = 0 := by
  unfold sT AhBase
  have hterm : ∀ i : Fin 5, ((AtBase i + μBase • BBase i) ⋆ BBase i) ⋆ BBase i =
      ((AtBase i ⋆ BBase i) ⋆ BBase i) + μBase • ((BBase i ⋆ BBase i) ⋆ BBase i) := fun i => by
    simp only [add_smul, smul_const_left]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  change sT AtBase BBase BBase + μBase • sP BBase = 0
  rw [sT_AtBase_BBase_BBase, sP_BBase]; simp

lemma sT_AhBase_BBase_BBase' : sT AhBase BBase (fun i => sderiv (BBase i)) = 0 := by
  unfold sT AhBase
  have hterm : ∀ i : Fin 5, ((AtBase i + μBase • BBase i) ⋆ BBase i) ⋆ sderiv (BBase i) =
      ((AtBase i ⋆ BBase i) ⋆ sderiv (BBase i)) +
      μBase • ((BBase i ⋆ BBase i) ⋆ sderiv (BBase i)) := fun i => by
    simp only [add_smul, smul_const_left]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  have h3 : sT BBase BBase (fun i => sderiv (BBase i)) = 0 := by
    have h := sderiv_sP BBase; rw [sP_BBase] at h
    funext k; have hk := congr_fun h k
    simp only [sderiv, Pi.zero_apply, mul_zero, Pi.smul_apply, smul_eq_mul] at hk
    change sT BBase BBase (fun i => sderiv (BBase i)) k = 0; linarith
  change sT AtBase BBase (fun i => sderiv (BBase i)) +
      μBase • sT BBase BBase (fun i => sderiv (BBase i)) = 0
  rw [sT_AtBase_BBase_BBase', h3]; simp

/-- Invertibility of `KBase(0)` in 15 lines with ZERO determinants. -/
lemma KBase0_ker_eq_zero (v : Fin 5 → ℝ) (hv : smatCoeff KBase 0 *ᵥ v = 0) : v = 0 := by
  -- Rows 0, 1, 2 force v j = (c0 + c1 * rVal j) * BStar j
  let α : Fin 5 → ℝ := fun j => v j / BStar j
  have hv_eq : ∀ j, v j = α j * BStar j := fun j => (div_mul_cancel₀ (v j) (BStar_ne_zero j)).symm
  have hrow0 : ∑ j : Fin 5, (BStar j) ^ 2 * v j = 0 := by
    have := congr_fun hv 0
    simpa [smatCoeff, KBase, M4Base, Matrix.mulVec, dotProduct, smul_apply, BBase_zero, sq] using this
  have hrow1 : ∑ j : Fin 5, BStar j * CStar j * v j = 0 := by
    have := congr_fun hv 1
    simpa [smatCoeff, KBase, M4Base, Matrix.mulVec, dotProduct, smul_apply, BBase_zero,
      sderiv_BBase_zero] using this
  have hrow2 : ∑ j : Fin 5, 2 * (lamBase * AStar j + μBase * BStar j) * BStar j * v j = 0 := by
    have := congr_fun hv 2
    simpa [smatCoeff, KBase, M4Base, AhBase, Matrix.mulVec, dotProduct, smul_apply, BBase_zero,
      AtBase_zero, mul_assoc] using this
  have hrow2' : ∑ j : Fin 5, BStar j * AStar j * v j = 0 := by
    have hsp : ∑ j : Fin 5, 2 * (lamBase * AStar j + μBase * BStar j) * BStar j * v j =
        (2 * lamBase) * (∑ j : Fin 5, BStar j * AStar j * v j) +
        (2 * μBase) * (∑ j : Fin 5, (BStar j) ^ 2 * v j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsp, hrow0, mul_zero, add_zero] at hrow2
    have hne : 2 * lamBase ≠ 0 := by linarith [lamBase_pos]
    exact (mul_eq_zero.mp hrow2).resolve_left hne
  -- Row 4 gives v 2 = 0, so α 2 = 0
  have hv2 : v 2 = 0 := by
    have := congr_fun hv 4
    simp [smatCoeff, KBase, Matrix.mulVec, dotProduct, sconst] at this
    exact this
  have hα2 : α 2 = 0 := by simp [α, hv2]
  -- Subtract c1 * AStar where c1 = -α 0 / 2 so β_0 = β_2 = 0 and J0 *ᵥ β = 0!
  let c1 : ℝ := -(α 0) / 2
  let w : Fin 5 → ℝ := fun j => v j - c1 * AStar j
  have hw0 : J0 *ᵥ w = 0 := by
    ext r; fin_cases r
    · simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, w, mul_sub,
        Finset.sum_sub_distrib]
      have hA : ∑ j : Fin 5, (BStar j) ^ 2 * (c1 * AStar j) = 0 := by
        have : ∀ j, (BStar j) ^ 2 * (c1 * AStar j) = c1 * ((BStar j) ^ 2 * AStar j) := fun j => by ring
        simp_rw [this, ← Finset.mul_sum, sum_BStar2_AStar, mul_zero]
      rw [hrow0, hA, sub_self]
    · simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, w, mul_sub,
        Finset.sum_sub_distrib]
      have hA : ∑ j : Fin 5, BStar j * CStar j * (c1 * AStar j) = 0 := by
        have : ∀ j, BStar j * CStar j * (c1 * AStar j) = c1 * (BStar j * AStar j * CStar j) := fun j => by ring
        simp_rw [this, ← Finset.mul_sum, sum_BStar_AStar_CStar, mul_zero]
      rw [hrow1, hA, sub_self]
    · simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, w, mul_sub,
        Finset.sum_sub_distrib]
      have h2' : ∑ j : Fin 5, 2 * BStar j * AStar j * v j = 0 := by
        have : ∀ j, 2 * BStar j * AStar j * v j = 2 * (BStar j * AStar j * v j) := fun j => by ring
        simp_rw [this, ← Finset.mul_sum, hrow2', mul_zero]
      have hA : ∑ j : Fin 5, 2 * BStar j * AStar j * (c1 * AStar j) = 0 := by
        have : ∀ j, 2 * BStar j * AStar j * (c1 * AStar j) = (2 * c1) * (BStar j * (AStar j) ^ 2) := fun j => by ring
        simp_rw [this, ← Finset.mul_sum, sum_BStar_AStar2, mul_zero]
      rw [h2', hA, sub_self]
    · simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Fin.sum_univ_five,
        w, hv_eq 0, AStar, rVal, c1]
      simp; ring
    · simp only [J0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Fin.sum_univ_five,
        w, hv2, AStar_two]
      simp
  have hw_eq : w = 0 := J0_ker_eq_zero w hw0
  have hv_c1 : ∀ j, v j = c1 * AStar j := fun j => sub_eq_zero.mp (congr_fun hw_eq j)
  -- Now use Row 3: ∑ j, (wBase · M4Base)_j 1 * v j = 0!
  have hrow3 : ∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) 1 * v j = 0 := by
    have := congr_fun hv 3
    simpa [smatCoeff, KBase, sshift, Matrix.mulVec, dotProduct] using this
  -- Identity 1: ∑ j, (wBase · M4Base)_j ⋆ BBase j = 0
  have hdotB : ∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) ⋆ BBase j = 0 := by
    have hsw : ∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) ⋆ BBase j =
        ∑ m : Fin 4, wBase m • ∑ j : Fin 5, M4Base m j ⋆ BBase j := by
      simp_rw [sum_smul, smul_const_left]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _; rw [Finset.smul_sum]
    rw [hsw]
    apply Finset.sum_eq_zero; intro m _
    have hm0 : ∑ j : Fin 5, M4Base m j ⋆ BBase j = 0 := by
      fin_cases m
      · exact sP_BBase
      · have h := sderiv_sP BBase; rw [sP_BBase] at h
        funext k; have hk := congr_fun h k
        simp only [sderiv, Pi.zero_apply, mul_zero, Pi.smul_apply, smul_eq_mul, sT, M4Base,
          Finset.sum_apply] at hk ⊢
        have heq : ∑ j : Fin 5, ((BBase j ⋆ sderiv (BBase j)) ⋆ BBase j) k =
            ∑ j : Fin 5, ((BBase j ⋆ BBase j) ⋆ sderiv (BBase j)) k := by
          apply Finset.sum_congr rfl; intro j _
          rw [smul_assoc, smul_comm (sderiv (BBase j)), ← smul_assoc]
        rw [heq]; linarith
      · simp only [M4Base, smul_const_left, ← Finset.smul_sum]
        change (2 : ℝ) • sT AhBase BBase BBase = 0
        rw [sT_AhBase_BBase_BBase, _root_.smul_zero]
      · simp only [M4Base, smul_const_left, ← Finset.smul_sum]
        change (3 : ℝ) • sT AhBase AhBase BBase = 0
        rw [sT_AhBase_AhBase_BBase, _root_.smul_zero]
    rw [hm0, _root_.smul_zero]
  -- Identity 2: ∑ j, (wBase · M4Base)_j ⋆ AhBase j = 3 • svar
  have hdotA : ∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) ⋆ AhBase j = (3 : ℝ) • svar := by
    have hsw : ∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) ⋆ AhBase j =
        ∑ m : Fin 4, wBase m • ∑ j : Fin 5, M4Base m j ⋆ AhBase j := by
      simp_rw [sum_smul, smul_const_left]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _; rw [Finset.smul_sum]
    rw [hsw, Fin.sum_univ_four]
    have h0 : ∑ j : Fin 5, M4Base 0 j ⋆ AhBase j = 0 := by
      convert sT_AhBase_BBase_BBase using 1
      unfold sT M4Base; apply Finset.sum_congr rfl; intro j _
      rw [smul_comm (BBase j ⋆ BBase j), ← smul_assoc]
    have h1 : ∑ j : Fin 5, M4Base 1 j ⋆ AhBase j = 0 := by
      convert sT_AhBase_BBase_BBase' using 1
      unfold sT M4Base; apply Finset.sum_congr rfl; intro j _
      rw [smul_comm (BBase j ⋆ sderiv (BBase j)), ← smul_assoc]
    have h2 : ∑ j : Fin 5, M4Base 2 j ⋆ AhBase j = 0 := by
      simp only [M4Base, smul_const_left, ← Finset.smul_sum]
      have : ∑ j : Fin 5, (AhBase j ⋆ BBase j) ⋆ AhBase j = sT AhBase AhBase BBase := by
        unfold sT; apply Finset.sum_congr rfl; intro j _
        rw [smul_assoc, smul_comm (BBase j), ← smul_assoc]
      rw [this, sT_AhBase_AhBase_BBase, _root_.smul_zero]
    have h3 : ∑ j : Fin 5, M4Base 3 j ⋆ AhBase j = (3 : ℝ) • svar := by
      simp only [M4Base, smul_const_left, ← Finset.smul_sum]
      change (3 : ℝ) • sP AhBase = (3 : ℝ) • svar
      rw [sP_AhBase]
    rw [h0, h1, h2, h3]
    simp [wBase]
  -- Extract t^1 coefficients of hdotB and hdotA (using wBase_dot_M4Base_zero)!
  have h1B : ∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) 1 * BStar j = 0 := by
    have h := congr_fun hdotB 1
    rw [Finset.sum_apply] at h
    simp only [smul_apply_one, wBase_dot_M4Base_zero, zero_mul, zero_add, BBase_zero,
      Pi.zero_apply] at h
    exact h
  have h1A : ∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) 1 * (lamBase * AStar j + μBase * BStar j) = 3 := by
    have h := congr_fun hdotA 1
    rw [Finset.sum_apply] at h
    simp only [smul_apply_one, wBase_dot_M4Base_zero, zero_mul, zero_add, AhBase, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, AtBase_zero, BBase_zero, svar, ↓reduceIte, mul_one] at h
    exact h
  have h1AStar : ∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) 1 * AStar j = 3 / lamBase := by
    have hsp : ∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) 1 * (lamBase * AStar j + μBase * BStar j) =
        lamBase * (∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) 1 * AStar j) +
        μBase * (∑ j : Fin 5, (∑ m : Fin 4, wBase m • M4Base m j) 1 * BStar j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsp, h1B, mul_zero, add_zero] at h1A
    field_simp [lamBase_pos.ne']
    linarith
  have hc1_eq : c1 * (3 / lamBase) = 0 := by
    rw [← h1AStar, Finset.mul_sum]
    convert hrow3 using 2 with j
    rw [hv_c1 j]; ring
  have hc1 : c1 = 0 := (mul_eq_zero.mp hc1_eq).resolve_right (div_pos (by norm_num) lamBase_pos).ne'
  funext j; simp [hv_c1 j, hc1]

def KBase0inv : Matrix (Fin 5) (Fin 5) ℝ :=
  (matrix_inv_of_ker_eq_zero (smatCoeff KBase 0) KBase0_ker_eq_zero).choose

lemma KBase0inv_mul : KBase0inv * smatCoeff KBase 0 = 1 :=
  (matrix_inv_of_ker_eq_zero (smatCoeff KBase 0) KBase0_ker_eq_zero).choose_spec.1

lemma mul_KBase0inv : smatCoeff KBase 0 * KBase0inv = 1 :=
  (matrix_inv_of_ker_eq_zero (smatCoeff KBase 0) KBase0_ker_eq_zero).choose_spec.2

lemma wmem_base_all : ∃ ρ1 > 0,
    (∀ i, WMem ρ1 (BBase i)) ∧
    (∀ i, WMem ρ1 (sderiv (BBase i))) ∧
    (∀ i, WMem ρ1 (sderiv (sderiv (BBase i)))) ∧
    (∀ i, WMem ρ1 (AtBase i)) ∧
    (∀ i, WMem ρ1 (sderiv (AtBase i))) ∧
    WMem ρ1 qBase ∧
    WMem ρ1 (sderiv qBase) ∧
    (∀ r c, WMem ρ1 (KBase r c)) := by
  obtain ⟨rE, hrE, hB, hBs, hE⟩ := wmem_EBase
  have hPE : WMem rE (sP EBase) := by
    unfold sP; apply wmem_sum hrE.le; intro i _
    exact wmem_mul hrE.le (wmem_mul hrE.le (hE i) (hE i)) (hE i)
  have hQ_mem : WMem rE QBase := wmem_sshift hrE hPE
  have hQ_sub : WMem rE (QBase - sconst (QBase 0)) := wmem_sub hrE.le hQ_mem (wmem_sconst rE _)
  let MQ := wnorm rE (QBase - sconst (QBase 0))
  have hMQ : 0 ≤ MQ := wnorm_nonneg hrE.le _
  let rQ := min rE (144 * rE / (MQ + 1))
  have hrQ_pos : 0 < rQ := lt_min hrE (by positivity)
  have hrQ_le : rQ ≤ rE := min_le_left _ _
  have hQ_tail : wnorm rQ (QBase - sconst (QBase 0)) ≤ |QBase 0| / 2 := by
    have h0 : (QBase - sconst (QBase 0)) 0 = 0 := by simp [sconst]
    have hle := wnorm_le_of_zero hrQ_pos.le hrQ_le hrE h0 hQ_sub
    have hrQ_le2 : rQ ≤ 144 * rE / (MQ + 1) := min_le_right _ _
    calc wnorm rQ (QBase - sconst (QBase 0)) ≤ (rQ / rE) * MQ := hle
      _ ≤ ((144 * rE / (MQ + 1)) / rE) * MQ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrQ_le2 hrE.le) hMQ
      _ ≤ 288 / 2 := by
          have hne : MQ + 1 ≠ 0 := by linarith
          have heq : 144 * rE / (MQ + 1) / rE * MQ = 144 * MQ / (MQ + 1) := by
            field_simp [hrE.ne', hne]
          rw [heq, div_le_iff₀ (by linarith : 0 < MQ + 1)]; linarith
      _ = |QBase 0| / 2 := by rw [QBase_zero, abs_of_pos (by norm_num : (0 : ℝ) < 288)]
  have hQinv_mem : WMem rQ (sinv QBase) :=
    (wmem_and_wnorm_sinv hrQ_pos.le (by rw [QBase_zero]; norm_num)
      (wmem_mono hrQ_pos.le hrQ_le hQ_mem) hQ_tail).1
  have hQinv_sub : WMem rQ (sinv QBase - sconst (sinv QBase 0)) :=
    wmem_sub hrQ_pos.le hQinv_mem (wmem_sconst rQ _)
  let MQi := wnorm rQ (sinv QBase - sconst (sinv QBase 0))
  have hMQi : 0 ≤ MQi := wnorm_nonneg hrQ_pos.le _
  let rA := min rQ ((1 / 1152 : ℝ) * rQ / (MQi + 1))
  have hrA_pos : 0 < rA := lt_min hrQ_pos (by positivity)
  have hrA_le : rA ≤ rQ := min_le_left _ _
  have hQinv_tail : wnorm rA (sinv QBase - sconst (sinv QBase 0)) ≤ sinv QBase 0 / 4 := by
    have h0 : (sinv QBase - sconst (sinv QBase 0)) 0 = 0 := by simp [sconst]
    have hle := wnorm_le_of_zero hrA_pos.le hrA_le hrQ_pos h0 hQinv_sub
    have hrA_le2 : rA ≤ (1 / 1152 : ℝ) * rQ / (MQi + 1) := min_le_right _ _
    calc wnorm rA (sinv QBase - sconst (sinv QBase 0)) ≤ (rA / rQ) * MQi := hle
      _ ≤ (((1 / 1152 : ℝ) * rQ / (MQi + 1)) / rQ) * MQi :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrA_le2 hrQ_pos.le) hMQi
      _ ≤ 288⁻¹ / 4 := by
          have hne : MQi + 1 ≠ 0 := by linarith
          have heq : (1 / 1152 : ℝ) * rQ / (MQi + 1) / rQ * MQi =
              (1 / 1152 : ℝ) * MQi / (MQi + 1) := by field_simp [hrQ_pos.ne', hne]
          rw [heq, div_le_iff₀ (by linarith : 0 < MQi + 1)]; linarith
      _ = sinv QBase 0 / 4 := by rw [sinv_zero, QBase_zero]
  have hα_mem : WMem rA αBase :=
    (wmem_and_wnorm_scbrtPos hrA_pos.le (by rw [sinv_zero, QBase_zero]; norm_num)
      (wmem_mono hrA_pos.le hrA_le hQinv_mem) hQinv_tail).1
  have hrA_leE : rA ≤ rE := hrA_le.trans hrQ_le
  have hAt_rA : ∀ i, WMem rA (AtBase i) := fun i =>
    wmem_mul hrA_pos.le hα_mem (wmem_mono hrA_pos.le hrA_leE (hE i))
  have hB_rA : ∀ i, WMem rA (BBase i) := fun i => wmem_mono hrA_pos.le hrA_leE (hB i)
  have hBs_rA : ∀ i, WMem rA (sderiv (BBase i)) := fun i => wmem_mono hrA_pos.le hrA_leE (hBs i)
  have hq_rA : WMem rA qBase := by
    unfold qBase sT; apply wmem_sum hrA_pos.le; intro i _
    exact wmem_mul hrA_pos.le (wmem_mul hrA_pos.le (hAt_rA i) (hAt_rA i)) (hBs_rA i)
  -- Shrink to ρ1 = rA / 2 so all s-derivatives are also in WMem ρ1!
  let ρ1 := rA / 2
  have hρ1_pos : 0 < ρ1 := half_pos hrA_pos
  have hρ1_lt : ρ1 < rA := half_lt_self hrA_pos
  have hB1 : ∀ i, WMem ρ1 (BBase i) := fun i => wmem_mono hρ1_pos.le hρ1_lt.le (hB_rA i)
  have hBs1 : ∀ i, WMem ρ1 (sderiv (BBase i)) := fun i => wmem_mono hρ1_pos.le hρ1_lt.le (hBs_rA i)
  have hBss1 : ∀ i, WMem ρ1 (sderiv (sderiv (BBase i))) := fun i =>
    wmem_sderiv hρ1_pos.le hρ1_lt (hBs_rA i)
  have hAt1 : ∀ i, WMem ρ1 (AtBase i) := fun i => wmem_mono hρ1_pos.le hρ1_lt.le (hAt_rA i)
  have hAts1 : ∀ i, WMem ρ1 (sderiv (AtBase i)) := fun i => wmem_sderiv hρ1_pos.le hρ1_lt (hAt_rA i)
  have hq1 : WMem ρ1 qBase := wmem_mono hρ1_pos.le hρ1_lt.le hq_rA
  have hqs1 : WMem ρ1 (sderiv qBase) := wmem_sderiv hρ1_pos.le hρ1_lt hq_rA
  have hAh1 : ∀ i, WMem ρ1 (AhBase i) := fun i =>
    wmem_add hρ1_pos.le (hAt1 i) (wmem_smul_const _ (hB1 i))
  have hM4 : ∀ m c, WMem ρ1 (M4Base m c) := fun m c => by
    fin_cases m
    · change WMem ρ1 (BBase c ⋆ BBase c); exact wmem_mul hρ1_pos.le (hB1 c) (hB1 c)
    · change WMem ρ1 (BBase c ⋆ sderiv (BBase c)); exact wmem_mul hρ1_pos.le (hB1 c) (hBs1 c)
    · change WMem ρ1 ((2 : ℝ) • (AhBase c ⋆ BBase c))
      exact wmem_smul_const _ (wmem_mul hρ1_pos.le (hAh1 c) (hB1 c))
    · change WMem ρ1 ((3 : ℝ) • (AhBase c ⋆ AhBase c))
      exact wmem_smul_const _ (wmem_mul hρ1_pos.le (hAh1 c) (hAh1 c))
  refine ⟨ρ1, hρ1_pos, hB1, hBs1, hBss1, hAt1, hAts1, hq1, hqs1, fun r c => ?_⟩
  fin_cases r
  · change WMem ρ1 (M4Base 0 c); exact hM4 0 c
  · change WMem ρ1 (M4Base 1 c); exact hM4 1 c
  · change WMem ρ1 (M4Base 2 c); exact hM4 2 c
  · change WMem ρ1 (sshift (∑ m : Fin 4, wBase m • M4Base m c))
    exact wmem_sshift hρ1_pos (wmem_sum hρ1_pos.le _ _ fun m _ => wmem_smul_const _ (hM4 m c))
  · change WMem ρ1 (sconst (if c = 2 then (1 : ℝ) else 0)); exact wmem_sconst ρ1 _

/-! ### Packaged rescaled initial data `InitData` on `R0 = 3 / 2` -/

def buildM3_0 (At0 Bh0 : Fin 5 → Series) : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of fun r c =>
    match r with
    | 0 => (Bh0 c 0) ^ 2
    | 1 => Bh0 c 0 * sderiv (Bh0 c) 0
    | 2 => 2 * At0 c 0 * Bh0 c 0

def buildR3_0 (At0 : Fin 5 → Series) : Fin 5 → ℝ := fun c => 3 * (At0 c 0) ^ 2

def buildG0 (At0 Bh0 : Fin 5 → Series) : Matrix (Fin 3) (Fin 3) ℝ :=
  buildM3_0 At0 Bh0 * (buildM3_0 At0 Bh0).transpose

def buildWBase0 (At0 Bh0 : Fin 5 → Series) (G0inv : Matrix (Fin 3) (Fin 3) ℝ) : Fin 4 → ℝ :=
  let w012 := G0inv *ᵥ -(buildM3_0 At0 Bh0 *ᵥ buildR3_0 At0)
  ![w012 0, w012 1, w012 2, 1]

def buildMu0 (At0 Bh0 : Fin 5 → Series) (q0 : Series) (wB : Fin 4 → ℝ) : ℝ :=
  let R0_0 := -2 * ∑ i : Fin 5, At0 i 0 * Bh0 i 0 * sderiv (At0 i) 0
  let R1_0 := (∑ i : Fin 5, (sderiv (At0 i) 0) ^ 2 * Bh0 i 0) + (1 / 2 : ℝ) * sderiv q0 0
  wB 0 * R0_0 + wB 1 * R1_0 - (1 / 3 : ℝ) * wB 2

def buildW0 (wB : Fin 4 → ℝ) (μ0 : ℝ) : Fin 4 → ℝ :=
  ![wB 0 - 2 * μ0 * wB 2 + 3 * μ0 ^ 2, wB 1, wB 2 - 3 * μ0, 1]

def buildM4_0 (Ah0 Bh0 : Fin 5 → Series) : Fin 4 → Fin 5 → Series
  | 0, j => Bh0 j ⋆ Bh0 j
  | 1, j => Bh0 j ⋆ sderiv (Bh0 j)
  | 2, j => (2 : ℝ) • (Ah0 j ⋆ Bh0 j)
  | 3, j => (3 : ℝ) • (Ah0 j ⋆ Ah0 j)

def buildK0 (At0 Bh0 : Fin 5 → Series) (q0 : Series)
    (G0inv : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 5) (Fin 5) Series :=
  let wB := buildWBase0 At0 Bh0 G0inv
  let μ0 := buildMu0 At0 Bh0 q0 wB
  let w0 := buildW0 wB μ0
  let Ah0 := fun i => At0 i + μ0 • Bh0 i
  let M4 := buildM4_0 Ah0 Bh0
  Matrix.of fun r c =>
    match r with
    | 0 => M4 0 c
    | 1 => M4 1 c
    | 2 => M4 2 c
    | 3 => sshift (∑ m : Fin 4, w0 m • M4 m c)
    | 4 => sconst (if c = 2 then (1 : ℝ) else 0)

structure InitData where
  At0 : Fin 5 → Series
  Bh0 : Fin 5 → Series
  q0 : Series
  G0inv : Matrix (Fin 3) (Fin 3) ℝ
  K0inv : Matrix (Fin 5) (Fin 5) Series
  At0_mem : ∀ i, WMem R0 (At0 i)
  At0s_mem : ∀ i, WMem R0 (sderiv (At0 i))
  Bh0_mem : ∀ i, WMem R0 (Bh0 i)
  Bh0s_mem : ∀ i, WMem R0 (sderiv (Bh0 i))
  Bh0ss_mem : ∀ i, WMem R0 (sderiv (sderiv (Bh0 i)))
  q0_mem : WMem R0 q0
  q0s_mem : WMem R0 (sderiv q0)
  K0inv_mem : ∀ i j, WMem R0 (K0inv i j)
  At0_gauge : At0 2 = 0
  I1_0 : sP At0 = svar
  I2_0 : sT At0 At0 Bh0 = 0
  I3_0 : sT At0 Bh0 Bh0 = 0
  I4_0 : sP Bh0 = 0
  I5_0 : sT At0 Bh0 (fun i => sderiv (Bh0 i)) = 0
  I6_0 : q0 = sT At0 At0 (fun i => sderiv (Bh0 i))
  G0inv_mul : G0inv * buildG0 At0 Bh0 = 1
  mul_G0inv : buildG0 At0 Bh0 * G0inv = 1
  K0_mul_K0inv : ∀ r c,
    ∑ m : Fin 5, buildK0 At0 Bh0 q0 G0inv r m ⋆ K0inv m c =
      sconst (if r = c then (1 : ℝ) else 0)

def BhScaled (δ : ℝ) (i : Fin 5) : Series := sscale δ (BBase i)
def AtScaled (δ : ℝ) (i : Fin 5) : Series := (δ ^ (-(3 : ℝ)⁻¹)) • sscale δ (AtBase i)
def qScaled (δ : ℝ) : Series := (δ ^ ((3 : ℝ)⁻¹)) • sscale δ qBase
def diagD (δ : ℝ) : Fin 5 → ℝ := ![1, δ, δ ^ (-(3 : ℝ)⁻¹), δ ^ ((3 : ℝ)⁻¹), 1]
def diagDinv (δ : ℝ) : Fin 5 → ℝ := ![1, δ⁻¹, δ ^ ((3 : ℝ)⁻¹), δ ^ (-(3 : ℝ)⁻¹), 1]

lemma rpow_cbrt_identities {δ : ℝ} (hδ : 0 < δ) :
    (δ ^ ((3 : ℝ)⁻¹)) ^ 3 = δ ∧
    δ ^ ((3 : ℝ)⁻¹) * δ ^ (-(3 : ℝ)⁻¹) = 1 ∧
    (δ ^ (-(3 : ℝ)⁻¹)) ^ 3 = δ⁻¹ ∧
    (δ ^ (-(3 : ℝ)⁻¹)) ^ 2 * δ = δ ^ ((3 : ℝ)⁻¹) := by
  have h1 : (δ ^ ((3 : ℝ)⁻¹)) ^ 3 = δ := Real.rpow_inv_natCast_pow hδ.le (by norm_num)
  have h2 : δ ^ ((3 : ℝ)⁻¹) * δ ^ (-(3 : ℝ)⁻¹) = 1 := by
    rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
  have h3 : (δ ^ (-(3 : ℝ)⁻¹)) ^ 3 = δ⁻¹ := by
    have ha : (δ ^ ((3 : ℝ)⁻¹) * δ ^ (-(3 : ℝ)⁻¹)) ^ 3 = 1 := by rw [h2, one_pow]
    rw [mul_pow, h1] at ha
    field_simp [hδ.ne']; linarith
  have h4 : (δ ^ (-(3 : ℝ)⁻¹)) ^ 2 * δ = δ ^ ((3 : ℝ)⁻¹) := by
    calc (δ ^ (-(3 : ℝ)⁻¹)) ^ 2 * δ
        = (δ ^ (-(3 : ℝ)⁻¹)) ^ 2 * (δ ^ ((3 : ℝ)⁻¹)) ^ 3 := by rw [h1]
      _ = (δ ^ ((3 : ℝ)⁻¹) * δ ^ (-(3 : ℝ)⁻¹)) ^ 2 * δ ^ ((3 : ℝ)⁻¹) := by ring
      _ = δ ^ ((3 : ℝ)⁻¹) := by rw [h2]; ring
  exact ⟨h1, h2, h3, h4⟩

lemma diagD_mul_inv {δ : ℝ} (hδ : 0 < δ) (r : Fin 5) : diagD δ r * diagDinv δ r = 1 := by
  have ⟨_, h2, _, _⟩ := rpow_cbrt_identities hδ
  fin_cases r
  · simp [diagD, diagDinv]
  · simp [diagD, diagDinv, mul_inv_cancel₀ hδ.ne']
  · simp [diagD, diagDinv]; rw [mul_comm]; exact h2
  · simp [diagD, diagDinv]; exact h2
  · simp [diagD, diagDinv]

lemma scaled_constraints {δ : ℝ} (hδ : 0 < δ) :
    AtScaled δ 2 = 0 ∧
    sP (AtScaled δ) = svar ∧
    sT (AtScaled δ) (AtScaled δ) (BhScaled δ) = 0 ∧
    sT (AtScaled δ) (BhScaled δ) (BhScaled δ) = 0 ∧
    sP (BhScaled δ) = 0 ∧
    sT (AtScaled δ) (BhScaled δ) (fun i => sderiv (BhScaled δ i)) = 0 ∧
    qScaled δ = sT (AtScaled δ) (AtScaled δ) (fun i => sderiv (BhScaled δ i)) := by
  have ⟨_, _, hsm3, hsqδ⟩ := rpow_cbrt_identities hδ
  let sm13 := δ ^ (-(3 : ℝ)⁻¹)
  let s13 := δ ^ ((3 : ℝ)⁻¹)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext k; simp [AtScaled, AtBase_two_eq_zero, sscale]
  · unfold sP AtScaled
    have hterm : ∀ i : Fin 5,
        ((sm13 • sscale δ (AtBase i)) ⋆ (sm13 • sscale δ (AtBase i))) ⋆ (sm13 • sscale δ (AtBase i)) =
        (sm13 ^ 3) • sscale δ ((AtBase i ⋆ AtBase i) ⋆ AtBase i) := fun i => by
      simp only [smul_const_left, smul_const_right, smul_smul, ← sscale_mul]
      congr 1; ring
    change ∑ i : Fin 5, ((sm13 • sscale δ (AtBase i)) ⋆ (sm13 • sscale δ (AtBase i))) ⋆
        (sm13 • sscale δ (AtBase i)) = svar
    simp_rw [hterm, ← Finset.smul_sum]
    have hsum_sc : ∑ i : Fin 5, sscale δ ((AtBase i ⋆ AtBase i) ⋆ AtBase i) = sscale δ (sP AtBase) := by
      funext k; simp [sP, sscale, Finset.mul_sum]
    rw [hsum_sc, sP_AtBase, sscale_svar, smul_smul, hsm3, inv_mul_cancel₀ hδ.ne', one_smul]
  · unfold sT AtScaled BhScaled
    have hterm : ∀ i : Fin 5,
        ((sm13 • sscale δ (AtBase i)) ⋆ (sm13 • sscale δ (AtBase i))) ⋆ sscale δ (BBase i) =
        (sm13 ^ 2) • sscale δ ((AtBase i ⋆ AtBase i) ⋆ BBase i) := fun i => by
      simp only [smul_const_left, smul_const_right, smul_smul, ← sscale_mul]
      congr 1; ring
    change ∑ i : Fin 5, ((sm13 • sscale δ (AtBase i)) ⋆ (sm13 • sscale δ (AtBase i))) ⋆
        sscale δ (BBase i) = 0
    simp_rw [hterm, ← Finset.smul_sum]
    have hsum_sc : ∑ i : Fin 5, sscale δ ((AtBase i ⋆ AtBase i) ⋆ BBase i) =
        sscale δ (sT AtBase AtBase BBase) := by
      funext k; simp [sT, sscale, Finset.mul_sum]
    rw [hsum_sc, sT_AtBase_AtBase_BBase]; funext k; simp [sscale]
  · unfold sT AtScaled BhScaled
    have hterm : ∀ i : Fin 5,
        ((sm13 • sscale δ (AtBase i)) ⋆ sscale δ (BBase i)) ⋆ sscale δ (BBase i) =
        sm13 • sscale δ ((AtBase i ⋆ BBase i) ⋆ BBase i) := fun i => by
      simp only [smul_const_left, ← sscale_mul]
    change ∑ i : Fin 5, ((sm13 • sscale δ (AtBase i)) ⋆ sscale δ (BBase i)) ⋆
        sscale δ (BBase i) = 0
    simp_rw [hterm, ← Finset.smul_sum]
    have hsum_sc : ∑ i : Fin 5, sscale δ ((AtBase i ⋆ BBase i) ⋆ BBase i) =
        sscale δ (sT AtBase BBase BBase) := by
      funext k; simp [sT, sscale, Finset.mul_sum]
    rw [hsum_sc, sT_AtBase_BBase_BBase]; funext k; simp [sscale]
  · unfold sP BhScaled
    have hterm : ∀ i : Fin 5,
        (sscale δ (BBase i) ⋆ sscale δ (BBase i)) ⋆ sscale δ (BBase i) =
        sscale δ ((BBase i ⋆ BBase i) ⋆ BBase i) := fun i => by simp only [← sscale_mul]
    simp_rw [hterm]
    have hsum_sc : ∑ i : Fin 5, sscale δ ((BBase i ⋆ BBase i) ⋆ BBase i) = sscale δ (sP BBase) := by
      funext k; simp [sP, sscale, Finset.mul_sum]
    rw [hsum_sc, sP_BBase]; funext k; simp [sscale]
  · unfold sT AtScaled BhScaled
    have hterm : ∀ i : Fin 5,
        ((sm13 • sscale δ (AtBase i)) ⋆ sscale δ (BBase i)) ⋆ sderiv (sscale δ (BBase i)) =
        (sm13 * δ) • sscale δ ((AtBase i ⋆ BBase i) ⋆ sderiv (BBase i)) := fun i => by
      simp only [sscale_sderiv, smul_const_left, smul_const_right, smul_smul, ← sscale_mul]
      congr 1; ring
    change ∑ i : Fin 5, ((sm13 • sscale δ (AtBase i)) ⋆ sscale δ (BBase i)) ⋆
        sderiv (sscale δ (BBase i)) = 0
    simp_rw [hterm, ← Finset.smul_sum]
    have hsum_sc : ∑ i : Fin 5, sscale δ ((AtBase i ⋆ BBase i) ⋆ sderiv (BBase i)) =
        sscale δ (sT AtBase BBase (fun i => sderiv (BBase i))) := by
      funext k; simp [sT, sscale, Finset.mul_sum]
    rw [hsum_sc, sT_AtBase_BBase_BBase']; funext k; simp [sscale]
  · unfold qScaled qBase sT AtScaled BhScaled
    have hterm : ∀ i : Fin 5,
        ((sm13 • sscale δ (AtBase i)) ⋆ (sm13 • sscale δ (AtBase i))) ⋆ sderiv (sscale δ (BBase i)) =
        s13 • sscale δ ((AtBase i ⋆ AtBase i) ⋆ sderiv (BBase i)) := fun i => by
      simp only [sscale_sderiv, smul_const_left, smul_const_right, smul_smul, ← sscale_mul]
      have hcoeff : δ * (sm13 * sm13) = s13 := by rw [← sq, mul_comm]; exact hsqδ
      rw [hcoeff]
    change s13 • sscale δ (∑ i : Fin 5, (AtBase i ⋆ AtBase i) ⋆ sderiv (BBase i)) =
        ∑ i : Fin 5, ((sm13 • sscale δ (AtBase i)) ⋆ (sm13 • sscale δ (AtBase i))) ⋆
          sderiv (sscale δ (BBase i))
    simp_rw [hterm, ← Finset.smul_sum]
    funext k; simp [sscale, Finset.mul_sum]

lemma scaled_G0_ker {δ : ℝ} (hδ : 0 < δ) (c : Fin 3 → ℝ)
    (hc : buildG0 (AtScaled δ) (BhScaled δ) *ᵥ c = 0) : c = 0 := by
  let M3 := buildM3_0 (AtScaled δ) (BhScaled δ)
  let sm13 := δ ^ (-(3 : ℝ)⁻¹)
  have hsm13_pos : 0 < sm13 := Real.rpow_pos_of_pos hδ _
  have hsq : ∑ j : Fin 5, ((M3.transpose *ᵥ c) j) ^ 2 = 0 := by
    have hdot : c ⬝ᵥ ((M3 * M3.transpose) *ᵥ c) = 0 := by
      change c ⬝ᵥ (buildG0 (AtScaled δ) (BhScaled δ) *ᵥ c) = 0; rw [hc]; simp
    have heq : c ⬝ᵥ ((M3 * M3.transpose) *ᵥ c) = ∑ j : Fin 5, ((M3.transpose *ᵥ c) j) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [dotProduct, sq]
    linarith
  have hall : ∀ j : Fin 5, (M3.transpose *ᵥ c) j = 0 := fun j => by
    have h1 : ((M3.transpose *ᵥ c) j) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j' => ((M3.transpose *ᵥ c) j') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_nonneg ((M3.transpose *ᵥ c) j)]
    exact sq_eq_zero_iff.mp h1
  have hval : ∀ j : Fin 5,
      c 0 + c 1 * δ * (rVal j) ^ 2 + c 2 * (2 * sm13 * lamBase) * rVal j = 0 := by
    intro j
    have hj := hall j
    simp only [M3, buildM3_0, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, BhScaled, AtScaled, sscale_sderiv, Pi.smul_apply, smul_eq_mul, sscale,
      pow_zero, one_mul, BBase_zero, sderiv_BBase_zero, AtBase_zero, AStar, CStar] at hj
    have hfac : (BStar j) ^ 2 * (c 0 + c 1 * δ * (rVal j) ^ 2 + c 2 * (2 * sm13 * lamBase) * rVal j) = 0 := by
      simp only [sm13]; linarith
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (BStar_ne_zero j))
  have h2 := hval 2; simp only [rVal] at h2; norm_num at h2
  have h1 := hval 1; have h3 := hval 3
  simp only [rVal, h2] at h1 h3; norm_num at h1 h3
  have hc1 : c 1 = 0 := by
    have : c 1 * δ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hδ.ne'
  have hc2 : c 2 = 0 := by
    have : c 2 * (2 * sm13 * lamBase) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (mul_pos (mul_pos two_pos hsm13_pos) lamBase_pos).ne'
  funext r; fin_cases r <;> assumption

lemma scaled_K0_scale {δ : ℝ} (hδ : 0 < δ) (G0inv : Matrix (Fin 3) (Fin 3) ℝ)
    (hG0_left : G0inv * buildG0 (AtScaled δ) (BhScaled δ) = 1) (r c : Fin 5) :
    buildK0 (AtScaled δ) (BhScaled δ) (qScaled δ) G0inv r c =
      diagD δ r • sscale δ (KBase r c) := by
  have ⟨_, hs_inv, _, hsm13_sq_δ⟩ := rpow_cbrt_identities hδ
  let s13 := δ ^ ((3 : ℝ)⁻¹)
  let sm13 := δ ^ (-(3 : ℝ)⁻¹)
  let lamδ : ℝ := sm13 * lamBase
  have hwB_eq : buildWBase0 (AtScaled δ) (BhScaled δ) G0inv = ![0, -(3 * lamδ ^ 2 / δ), 0, 1] := by
    let v : Fin 3 → ℝ := ![0, -(3 * lamδ ^ 2 / δ), 0]
    have hv_sol : buildG0 (AtScaled δ) (BhScaled δ) *ᵥ v =
        -(buildM3_0 (AtScaled δ) (BhScaled δ) *ᵥ buildR3_0 (AtScaled δ)) := by
      unfold buildG0
      rw [← Matrix.mulVec_mulVec]
      have htr : (buildM3_0 (AtScaled δ) (BhScaled δ)).transpose *ᵥ v = -(buildR3_0 (AtScaled δ)) := by
        funext j
        simp only [buildM3_0, buildR3_0, v, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.neg_apply,
          BhScaled, AtScaled, sscale_sderiv, Pi.smul_apply, smul_eq_mul, sscale, pow_zero, one_mul,
          BBase_zero, sderiv_BBase_zero, AtBase_zero, AStar, CStar, lamδ, sm13]
        field_simp [hδ.ne']; ring
      rw [htr, Matrix.mulVec_neg]
    have hw012 : G0inv *ᵥ -(buildM3_0 (AtScaled δ) (BhScaled δ) *ᵥ buildR3_0 (AtScaled δ)) = v := by
      rw [← hv_sol, Matrix.mulVec_mulVec, hG0_left, Matrix.one_mulVec]
    unfold buildWBase0
    dsimp only
    rw [hw012]
    funext idx; fin_cases idx <;> simp [v]
  have hμ0_eq : buildMu0 (AtScaled δ) (BhScaled δ) (qScaled δ)
      (buildWBase0 (AtScaled δ) (BhScaled δ) G0inv) = sm13 * μBase := by
    rw [hwB_eq]
    unfold buildMu0
    dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, zero_add, mul_zero, sub_zero]
    have hR1 : (∑ i : Fin 5, (sderiv (AtScaled δ i) 0) ^ 2 * BhScaled δ i 0) +
        (1 / 2 : ℝ) * sderiv (qScaled δ) 0 = (s13 * δ) * R1Base := by
      unfold R1Base
      have hterm : ∀ i : Fin 5, (sderiv (AtScaled δ i) 0) ^ 2 * BhScaled δ i 0 =
          (s13 * δ) * ((sderiv (AtBase i) 0) ^ 2 * BStar i) := fun i => by
        simp only [AtScaled, BhScaled, sderiv_smul_const, sscale_sderiv, Pi.smul_apply,
          smul_eq_mul, sscale, pow_zero, one_mul, BBase_zero]
        have h1 : (sm13 * δ) ^ 2 = s13 * δ := by
          calc (sm13 * δ) ^ 2 = (sm13 ^ 2 * δ) * δ := by ring
            _ = s13 * δ := by rw [hsm13_sq_δ]
        calc (sm13 * (δ * sderiv (AtBase i) 0)) ^ 2 * BStar i
            = (sm13 * δ) ^ 2 * ((sderiv (AtBase i) 0) ^ 2 * BStar i) := by ring
          _ = (s13 * δ) * ((sderiv (AtBase i) 0) ^ 2 * BStar i) := by rw [h1]
      simp_rw [hterm, ← Finset.mul_sum]
      simp only [qScaled, sderiv_smul_const, sscale_sderiv, Pi.smul_apply, smul_eq_mul, sscale,
        pow_zero, one_mul]
      ring
    rw [hR1]
    unfold μBase
    have hcoeff : (-(3 * lamδ ^ 2 / δ)) * (s13 * δ) = sm13 * -(3 * lamBase ^ 2) := by
      simp only [lamδ]
      have h1 : sm13 ^ 2 * s13 = sm13 := by
        calc sm13 ^ 2 * s13 = (s13 * sm13) * sm13 := by ring
          _ = sm13 := by rw [hs_inv, one_mul]
      field_simp [hδ.ne']
      calc -(sm13 ^ 2 * lamBase ^ 2 * s13) = -((sm13 ^ 2 * s13) * lamBase ^ 2) := by ring
        _ = -(sm13 * lamBase ^ 2) := by rw [h1]
    calc -(3 * lamδ ^ 2 / δ) * ((s13 * δ) * R1Base)
        = (-(3 * lamδ ^ 2 / δ) * (s13 * δ)) * R1Base := by ring
      _ = (sm13 * -(3 * lamBase ^ 2)) * R1Base := by rw [hcoeff]
      _ = sm13 * (-(3 * lamBase ^ 2) * R1Base) := by ring
  simp only [buildK0, Matrix.of_apply]
  rw [hμ0_eq, hwB_eq]
  have hAh_sc : (fun i => AtScaled δ i + (sm13 * μBase) • BhScaled δ i) =
      (fun i => sm13 • sscale δ (AhBase i)) := by
    funext i k; simp [AtScaled, BhScaled, AhBase, sscale, sm13]; ring
  fin_cases r
  · change buildM4_0 (fun i => AtScaled δ i + (sm13 * μBase) • BhScaled δ i) (BhScaled δ) 0 c =
        diagD δ 0 • sscale δ (M4Base 0 c)
    simp only [buildM4_0, diagD, Matrix.cons_val_zero, one_smul, BhScaled, M4Base, sscale_mul]
  · change buildM4_0 (fun i => AtScaled δ i + (sm13 * μBase) • BhScaled δ i) (BhScaled δ) 1 c =
        diagD δ 1 • sscale δ (M4Base 1 c)
    simp only [buildM4_0, diagD, Matrix.cons_val_one, Matrix.cons_val_zero, BhScaled, M4Base,
      sscale_sderiv, smul_const_right, sscale_mul]
  · change buildM4_0 (fun i => AtScaled δ i + (sm13 * μBase) • BhScaled δ i) (BhScaled δ) 2 c =
        diagD δ 2 • sscale δ (M4Base 2 c)
    rw [hAh_sc]
    simp only [buildM4_0, diagD, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      BhScaled, M4Base, smul_const_left, sscale_mul, sscale_smul_const, smul_smul]
    rw [mul_comm]
  · change sshift (∑ m : Fin 4,
        buildW0 ![0, -(3 * lamδ ^ 2 / δ), 0, 1] (sm13 * μBase) m •
        buildM4_0 (fun i => AtScaled δ i + (sm13 * μBase) • BhScaled δ i) (BhScaled δ) m c) =
        diagD δ 3 • sscale δ (sshift (∑ m : Fin 4, wBase m • M4Base m c))
    rw [hAh_sc]
    have hsum_eq :
        ∑ m : Fin 4, buildW0 ![0, -(3 * lamδ ^ 2 / δ), 0, 1] (sm13 * μBase) m •
          buildM4_0 (fun i => sm13 • sscale δ (AhBase i)) (BhScaled δ) m c =
        (sm13 ^ 2) • sscale δ (∑ m : Fin 4, wBase m • M4Base m c) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [buildW0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, buildM4_0, BhScaled, wBase,
        M4Base, sscale_add, sscale_smul_const, sscale_mul, sscale_sderiv, smul_const_left,
        smul_const_right, lamδ]
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hδ.ne']; ring
    rw [hsum_eq, sshift_smul_const, sshift_sscale, smul_smul, hsm13_sq_δ]
    simp only [diagD, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · change sconst (if c = 2 then (1 : ℝ) else 0) =
        diagD δ 4 • sscale δ (sconst (if c = 2 then (1 : ℝ) else 0))
    simp only [diagD, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      one_smul, sscale_sconst]

def PBase : Matrix (Fin 5) (Fin 5) Series :=
  Matrix.of fun r c => ∑ m : Fin 5, sconst (KBase0inv r m) ⋆ KBase m c

lemma PBase_zero (r c : Fin 5) : PBase r c 0 = if r = c then 1 else 0 := by
  simp only [PBase, Matrix.of_apply, Finset.sum_apply, smul_apply_zero, sconst, ↓reduceIte]
  have h := congr_fun (congr_fun KBase0inv_mul r) c
  simpa [smatCoeff, Matrix.mul_apply, Matrix.one_apply] using h

def K0constInv (δ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun r c => KBase0inv r c * diagDinv δ c

def PδScaled (δ : ℝ) : Matrix (Fin 5) (Fin 5) Series :=
  Matrix.of fun r c => sscale δ (PBase r c)

def K0invScaled (δ : ℝ) : Matrix (Fin 5) (Fin 5) Series :=
  Matrix.of fun r c =>
    ∑ m : Fin 5, smatInvSeries (1 : Matrix (Fin 5) (Fin 5) ℝ) (PδScaled δ) r m ⋆
      sconst (K0constInv δ m c)

lemma initData_K0_mul_inv {δ : ℝ} (hδ_pos : 0 < δ)
    (G0inv : Matrix (Fin 3) (Fin 3) ℝ)
    (hK0_scale : ∀ r c, buildK0 (AtScaled δ) (BhScaled δ) (qScaled δ) G0inv r c =
      diagD δ r • sscale δ (KBase r c)) :
    ∀ r c, ∑ m : Fin 5, buildK0 (AtScaled δ) (BhScaled δ) (qScaled δ) G0inv r m ⋆
        K0invScaled δ m c =
      sconst (if r = c then (1 : ℝ) else 0) := by
  have hPδ_def : ∀ r c, PδScaled δ r c =
      ∑ m : Fin 5, sconst (K0constInv δ r m) ⋆
        buildK0 (AtScaled δ) (BhScaled δ) (qScaled δ) G0inv m c := by
    intro r c
    symm
    simp only [PδScaled, PBase, Matrix.of_apply, K0constInv, hK0_scale, sconst_smul, smul_smul]
    have hterm : ∀ m : Fin 5, (KBase0inv r m * diagDinv δ m * diagD δ m) • sscale δ (KBase m c) =
        sscale δ (KBase0inv r m • KBase m c) := fun m => by
      rw [mul_assoc, mul_comm (diagDinv δ m), diagD_mul_inv hδ_pos m, mul_one, sscale_smul_const]
    simp_rw [hterm]
    funext k; simp [sscale, Finset.mul_sum]
  have hPδ_zero : smatCoeff (PδScaled δ) 0 = 1 := by
    ext r c
    simp only [smatCoeff, PδScaled, Matrix.of_apply, sscale, pow_zero, one_mul, PBase_zero,
      Matrix.one_apply]
  have hK0const_mul : Matrix.of (fun r c => diagD δ r * smatCoeff KBase 0 r c) * K0constInv δ = 1 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.of_apply, K0constInv, Matrix.one_apply]
    have h1 : ∑ m : Fin 5, diagD δ r * smatCoeff KBase 0 r m * (KBase0inv m c * diagDinv δ c) =
        diagD δ r * (∑ m : Fin 5, smatCoeff KBase 0 r m * KBase0inv m c) * diagDinv δ c := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m _; ring
    rw [h1]
    have h2 := congr_fun (congr_fun mul_KBase0inv r) c
    simp only [Matrix.mul_apply, Matrix.one_apply] at h2
    rw [h2]
    split_ifs with hrc
    · subst hrc; rw [mul_one, diagD_mul_inv hδ_pos r]
    · simp
  have hK0_eq_mul_Pδ : ∀ r c,
      buildK0 (AtScaled δ) (BhScaled δ) (qScaled δ) G0inv r c =
        ∑ m : Fin 5, sconst (diagD δ r * smatCoeff KBase 0 r m) ⋆ PδScaled δ m c := by
    intro r c
    have hdist : ∑ m : Fin 5, sconst (diagD δ r * smatCoeff KBase 0 r m) ⋆ PδScaled δ m c =
        ∑ l : Fin 5, sconst (∑ m : Fin 5, diagD δ r * smatCoeff KBase 0 r m * K0constInv δ m l) ⋆
          buildK0 (AtScaled δ) (BhScaled δ) (qScaled δ) G0inv l c := by
      have h1 : ∀ m : Fin 5, sconst (diagD δ r * smatCoeff KBase 0 r m) ⋆ PδScaled δ m c =
          ∑ l : Fin 5, sconst (diagD δ r * smatCoeff KBase 0 r m * K0constInv δ m l) ⋆
            buildK0 (AtScaled δ) (BhScaled δ) (qScaled δ) G0inv l c := fun m => by
        rw [hPδ_def m c, smul_sum]
        apply Finset.sum_congr rfl; intro l _
        rw [← smul_assoc, ← sconst_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [← sum_smul]
      congr 1
      funext k; simp only [Finset.sum_apply, sconst]; split_ifs <;> simp
    rw [hdist]
    rw [Finset.sum_eq_single r]
    · have hr := congr_fun (congr_fun hK0const_mul r) r
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte] at hr
      rw [hr, sconst_one_smul]
    · intro l _ hlr
      have hl := congr_fun (congr_fun hK0const_mul r) l
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Ne.symm hlr, ↓reduceIte] at hl
      rw [hl, sconst_smul, _root_.zero_smul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  intro r c
  have h1 : ∑ m : Fin 5, buildK0 (AtScaled δ) (BhScaled δ) (qScaled δ) G0inv r m ⋆ K0invScaled δ m c =
      ∑ a : Fin 5, sconst (diagD δ r * smatCoeff KBase 0 r a) ⋆
        ∑ b : Fin 5, (∑ m : Fin 5, PδScaled δ a m ⋆
            smatInvSeries (1 : Matrix (Fin 5) (Fin 5) ℝ) (PδScaled δ) m b) ⋆
          sconst (K0constInv δ b c) := by
    have hstep : ∀ m : Fin 5,
        buildK0 (AtScaled δ) (BhScaled δ) (qScaled δ) G0inv r m ⋆ K0invScaled δ m c =
        ∑ a : Fin 5, ∑ b : Fin 5,
          sconst (diagD δ r * smatCoeff KBase 0 r a) ⋆
            ((PδScaled δ a m ⋆ smatInvSeries (1 : Matrix (Fin 5) (Fin 5) ℝ) (PδScaled δ) m b) ⋆
              sconst (K0constInv δ b c)) := by
      intro m
      rw [hK0_eq_mul_Pδ r m, sum_smul]
      apply Finset.sum_congr rfl; intro a _
      simp only [K0invScaled, Matrix.of_apply, smul_sum]
      apply Finset.sum_congr rfl; intro b _
      simp only [smul_assoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm, smul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [← smul_sum, ← sum_smul]
  rw [h1]
  have hP_one : ∀ a b,
      ∑ m : Fin 5, PδScaled δ a m ⋆
        smatInvSeries (1 : Matrix (Fin 5) (Fin 5) ℝ) (PδScaled δ) m b =
      sconst (if a = b then 1 else 0) :=
    smatInv_mul_eq_one (by rw [hPδ_zero, Matrix.one_mul])
  simp_rw [hP_one]
  have h2 : ∀ a : Fin 5, ∑ b : Fin 5, sconst (if a = b then (1 : ℝ) else 0) ⋆ sconst (K0constInv δ b c) =
      sconst (K0constInv δ a c) := fun a => by
    rw [Finset.sum_eq_single a]
    · simp [sconst_one_smul]
    · intro b _ hba; simp [Ne.symm hba, sconst_smul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [h2, ← sconst_mul]
  have h3 : ∑ a : Fin 5, sconst (diagD δ r * smatCoeff KBase 0 r a * K0constInv δ a c) =
      sconst (∑ a : Fin 5, diagD δ r * smatCoeff KBase 0 r a * K0constInv δ a c) := by
    funext k; simp only [Finset.sum_apply, sconst]; split_ifs <;> simp
  rw [h3]
  have hc := congr_fun (congr_fun hK0const_mul r) c
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at hc
  rw [hc]

lemma exists_row_sum_bound (a : Fin 5 → Fin 5 → ℝ) (ha : ∀ r c, 0 ≤ a r c) :
    ∃ M > 0, ∀ r : Fin 5, ∑ c : Fin 5, a r c ≤ M := by
  have hS0 : ∀ r : Fin 5, 0 ≤ ∑ c : Fin 5, a r c := fun r =>
    Finset.sum_nonneg fun c _ => ha r c
  exact ⟨1 + ∑ r : Fin 5, ∑ c : Fin 5, a r c,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun r _ => hS0 r),
    fun r => le_trans
      (Finset.single_le_sum (f := fun r' => ∑ c : Fin 5, a r' c)
        (fun r' _ => hS0 r') (Finset.mem_univ r))
      (le_add_of_nonneg_left zero_le_one)⟩

lemma exists_small_delta {ρ1 R0 MP : ℝ} (hρ1 : 0 < ρ1) (hR0 : 0 < R0) (hMP : 0 < MP) :
    ∃ δ > 0, δ * R0 ≤ ρ1 ∧ (δ * R0 / ρ1) * MP ≤ 1 / 2 := by
  refine ⟨min (ρ1 / R0) (ρ1 / (2 * R0 * MP)),
    lt_min (div_pos hρ1 hR0) (div_pos hρ1 (mul_pos (mul_pos two_pos hR0) hMP)), ?_, ?_⟩
  · calc min (ρ1 / R0) (ρ1 / (2 * R0 * MP)) * R0 ≤ (ρ1 / R0) * R0 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le
      _ = ρ1 := div_mul_cancel₀ ρ1 hR0.ne'
  · calc (min (ρ1 / R0) (ρ1 / (2 * R0 * MP)) * R0 / ρ1) * MP
        ≤ ((ρ1 / (2 * R0 * MP)) * R0 / ρ1) * MP :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le)
              hρ1.le)
            hMP.le
      _ = 1 / 2 := by field_simp [hρ1.ne', hR0.ne', hMP.ne']

theorem exists_initData : Nonempty InitData := by
  obtain ⟨ρ1, hρ1, hB1, hBs1, hBss1, hAt1, hAts1, hq1, hqs1, hK1⟩ := wmem_base_all
  have hPBase_mem : ∀ r c, WMem ρ1 (PBase r c) := fun r c => by
    change WMem ρ1 (∑ m : Fin 5, sconst (KBase0inv r m) ⋆ KBase m c)
    exact wmem_sum hρ1.le _ _ fun m _ => wmem_mul hρ1.le (wmem_sconst ρ1 _) (hK1 m c)
  obtain ⟨MP, hMP_pos, hMP_ge⟩ :=
    exists_row_sum_bound (fun r c => wnorm ρ1 (PBase r c)) (fun r c => wnorm_nonneg hρ1.le _)
  have hR0_pos : 0 < R0 := by unfold R0; norm_num
  obtain ⟨δ, hδ_pos, hδR0_le, hδ_small⟩ := exists_small_delta hρ1 hR0_pos hMP_pos
  have hBh0_mem : ∀ i, WMem R0 (BhScaled δ i) := fun i =>
    (wmem_and_wnorm_sscale hδ_pos.le hR0_pos.le hρ1 hδR0_le (hB1 i)).1
  have hBh0s_mem : ∀ i, WMem R0 (sderiv (BhScaled δ i)) := fun i => by
    simp only [BhScaled, sscale_sderiv]
    exact wmem_smul_const _ (wmem_and_wnorm_sscale hδ_pos.le hR0_pos.le hρ1 hδR0_le (hBs1 i)).1
  have hBh0ss_mem : ∀ i, WMem R0 (sderiv (sderiv (BhScaled δ i))) := fun i => by
    simp only [BhScaled, sscale_sderiv, sderiv_smul_const]
    exact wmem_smul_const _ (wmem_smul_const _
      (wmem_and_wnorm_sscale hδ_pos.le hR0_pos.le hρ1 hδR0_le (hBss1 i)).1)
  have hAt0_mem : ∀ i, WMem R0 (AtScaled δ i) := fun i =>
    wmem_smul_const _ (wmem_and_wnorm_sscale hδ_pos.le hR0_pos.le hρ1 hδR0_le (hAt1 i)).1
  have hAt0s_mem : ∀ i, WMem R0 (sderiv (AtScaled δ i)) := fun i => by
    simp only [AtScaled, sderiv_smul_const, sscale_sderiv]
    exact wmem_smul_const _ (wmem_smul_const _
      (wmem_and_wnorm_sscale hδ_pos.le hR0_pos.le hρ1 hδR0_le (hAts1 i)).1)
  have hq0_mem : WMem R0 (qScaled δ) :=
    wmem_smul_const _ (wmem_and_wnorm_sscale hδ_pos.le hR0_pos.le hρ1 hδR0_le hq1).1
  have hq0s_mem : WMem R0 (sderiv (qScaled δ)) := by
    simp only [qScaled, sderiv_smul_const, sscale_sderiv]
    exact wmem_smul_const _ (wmem_smul_const _
      (wmem_and_wnorm_sscale hδ_pos.le hR0_pos.le hρ1 hδR0_le hqs1).1)
  have ⟨hgauge, hI1, hI2, hI3, hI4, hI5, hI6⟩ := scaled_constraints hδ_pos
  obtain ⟨G0inv, hG0_left, hG0_right⟩ :=
    matrix_inv_of_ker_eq_zero (buildG0 (AtScaled δ) (BhScaled δ)) (scaled_G0_ker hδ_pos)
  have hK0_scale := scaled_K0_scale hδ_pos G0inv hG0_left
  have hPδ_mem : ∀ r c, WMem R0 (PδScaled δ r c) := fun r c => by
    change WMem R0 (sscale δ (PBase r c))
    exact (wmem_and_wnorm_sscale hδ_pos.le hR0_pos.le hρ1 hδR0_le (hPBase_mem r c)).1
  have hPδ_tail : ∀ r, ∑ c : Fin 5, wnorm R0 (PδScaled δ r c - sconst (PδScaled δ r c 0)) ≤
      1 / (2 * max 1 1) := by
    intro r
    have hmax : (1 : ℝ) / (2 * max 1 1) = 1 / 2 := by norm_num
    rw [hmax]
    calc ∑ c : Fin 5, wnorm R0 (PδScaled δ r c - sconst (PδScaled δ r c 0))
        ≤ ∑ c : Fin 5, (δ * R0 / ρ1) * wnorm ρ1 (PBase r c) := by
          apply Finset.sum_le_sum; intro c _
          have heq : PδScaled δ r c - sconst (PδScaled δ r c 0) =
              sscale δ (PBase r c) - sconst (PBase r c 0) := by
            funext k; simp only [PδScaled, Matrix.of_apply, Pi.sub_apply, sscale, pow_zero, one_mul]
          rw [heq]
          exact (wmem_and_wnorm_sscale hδ_pos.le hR0_pos.le hρ1 hδR0_le (hPBase_mem r c)).2
      _ = (δ * R0 / ρ1) * ∑ c : Fin 5, wnorm ρ1 (PBase r c) := (Finset.mul_sum _ _ _).symm
      _ ≤ (δ * R0 / ρ1) * MP :=
          mul_le_mul_of_nonneg_left (hMP_ge r) (div_nonneg (mul_nonneg hδ_pos.le hR0_pos.le) hρ1.le)
      _ ≤ 1 / 2 := hδ_small
  have h1_norm : ∀ i : Fin 5, ∑ j : Fin 5, |(1 : Matrix (Fin 5) (Fin 5) ℝ) i j| ≤ 1 := fun i => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hPinv_mem : ∀ r c, WMem R0 (smatInvSeries (1 : Matrix (Fin 5) (Fin 5) ℝ) (PδScaled δ) r c) :=
    (wmem_and_wnorm_smatInv hR0_pos.le zero_le_one h1_norm hPδ_mem hPδ_tail).1
  have hK0inv_mem : ∀ r c, WMem R0 (K0invScaled δ r c) := fun r c => by
    change WMem R0 (∑ m : Fin 5, smatInvSeries (1 : Matrix (Fin 5) (Fin 5) ℝ) (PδScaled δ) r m ⋆
      sconst (K0constInv δ m c))
    exact wmem_sum hR0_pos.le _ _ fun m _ => wmem_mul hR0_pos.le (hPinv_mem r m) (wmem_sconst R0 _)
  have hK0_mul_K0inv := initData_K0_mul_inv hδ_pos G0inv hK0_scale
  exact ⟨⟨AtScaled δ, BhScaled δ, qScaled δ, G0inv, K0invScaled δ,
    hAt0_mem, hAt0s_mem, hBh0_mem, hBh0s_mem, hBh0ss_mem,
    hq0_mem, hq0s_mem, hK0inv_mem, hgauge, hI1, hI2, hI3, hI4, hI5, hI6,
    hG0_left, hG0_right, hK0_mul_K0inv⟩⟩

end Wave3.Width.CK