module

public import MassGap.Defs
public import MassGap.Quantum.OSReconstruction
public import MassGap.Quantum.SU2Harmonic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Set

namespace YMMassGap

abbrev YM2DObs : Type := ℕ →₀ ℝ

def ym2DEvalClass (F : YM2DObs) (x : ℝ) : ℝ :=
  F.sum (fun m c => c * chebyshevU m x)

def ym2DEval (F : YM2DObs) (g : SU2) : ℝ :=
  ym2DEvalClass F (SU2.normTrace g)

def ym2DVac : YM2DObs :=
  Finsupp.single 0 1

def ym2DForm (F G : YM2DObs) : ℝ :=
  F.sum (fun m a => a * G m)

@[simp]
lemma ym2DEvalClass_zero (x : ℝ) : ym2DEvalClass 0 x = 0 := by
  simp [ym2DEvalClass]

@[simp]
lemma ym2DEvalClass_single (m : ℕ) (c x : ℝ) :
    ym2DEvalClass (Finsupp.single m c) x = c * chebyshevU m x := by
  unfold ym2DEvalClass
  rw [Finsupp.sum_single_index (by ring)]

@[simp]
lemma ym2DEval_single (m : ℕ) (c : ℝ) (g : SU2) :
    ym2DEval (Finsupp.single m c) g = c * su2Char m g := by
  simp [ym2DEval, su2Char]

@[simp]
lemma ym2DEvalClass_vac (x : ℝ) : ym2DEvalClass ym2DVac x = 1 := by
  simp [ym2DVac, chebyshevU]

@[simp]
lemma ym2DEval_vac (g : SU2) : ym2DEval ym2DVac g = 1 := by
  simp [ym2DEval]

theorem ym2DEval_conj (F : YM2DObs) (h g : SU2) :
    ym2DEval F (h * g * h⁻¹) = ym2DEval F g := by
  simp [ym2DEval, SU2.normTrace_conj]

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) t)
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem ym2DEvalClass_continuous (F : YM2DObs) : Continuous (ym2DEvalClass F) := by
  unfold ym2DEvalClass Finsupp.sum
  exact continuous_sum_finset F.support (fun m x => F m * chebyshevU m x) fun m _ =>
    continuous_const.mul (chebyshevU_continuous m)

private lemma su2WeylIntegral_zero : su2WeylIntegral (fun _ => 0) = 0 := by
  unfold su2WeylIntegral
  simp

private lemma su2WeylIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc (-1) 1)) :
    su2WeylIntegral (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, su2WeylIntegral (f i) := by
  induction s using Finset.induction with
  | empty =>
    simpa using su2WeylIntegral_zero
  | @insert a s ha ih =>
    have hfa : ContinuousOn (f a) (Icc (-1) 1) := hf a (Finset.mem_insert_self a s)
    have hfs : ContinuousOn (fun x => ∑ i ∈ s, f i x) (Icc (-1) 1) :=
      continuousOn_sum_finset s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun, su2WeylIntegral_add hfa hfs, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem ym2DForm_eq_weylIntegral (F G : YM2DObs) :
    ym2DForm F G = su2WeylIntegral (fun x => ym2DEvalClass F x * ym2DEvalClass G x) := by
  have hprod : (fun x => ym2DEvalClass F x * ym2DEvalClass G x) =
      fun x => ∑ m ∈ F.support, ∑ k ∈ G.support,
        (F m * G k) * (chebyshevU m x * chebyshevU k x) := by
    funext x
    unfold ym2DEvalClass Finsupp.sum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hprod]
  rw [su2WeylIntegral_finset_sum F.support
    (fun m x => ∑ k ∈ G.support, F m * G k * (chebyshevU m x * chebyshevU k x))
    fun m _ => continuousOn_sum_finset G.support
      (fun k x => F m * G k * (chebyshevU m x * chebyshevU k x)) fun k _ =>
        (continuous_const.mul ((chebyshevU_continuous m).mul (chebyshevU_continuous k))).continuousOn]
  unfold ym2DForm Finsupp.sum
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [su2WeylIntegral_finset_sum G.support
    (fun k x => F m * G k * (chebyshevU m x * chebyshevU k x))
    fun k _ =>
      (continuous_const.mul ((chebyshevU_continuous m).mul (chebyshevU_continuous k))).continuousOn]
  have hinner : ∀ k ∈ G.support,
      su2WeylIntegral (fun x => (F m * G k) * (chebyshevU m x * chebyshevU k x)) =
        if m = k then F m * G k else 0 := fun k _ => by
    rw [su2WeylIntegral_smul, su2_char_orthonormal m k]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner]
  by_cases hm : m ∈ G.support
  · rw [Finset.sum_eq_single_of_mem m hm]
    · simp
    · intro k _ hkm
      simp [Ne.symm hkm]
  · have hGm : G m = 0 := Finsupp.notMem_support_iff.mp hm
    dsimp only
    rw [hGm, mul_zero]
    refine (Finset.sum_eq_zero fun k hk => ?_).symm
    have hmk : m ≠ k := fun h => hm (h ▸ hk)
    simp [hmk]

lemma ym2DForm_eq_sum (F G : YM2DObs) {s : Finset ℕ} (hs : F.support ⊆ s) :
    ym2DForm F G = ∑ m ∈ s, F m * G m := by
  unfold ym2DForm
  exact Finsupp.sum_of_support_subset F hs (fun m a => a * G m) fun _ _ => zero_mul _

lemma ym2DForm_add_left (F G H : YM2DObs) :
    ym2DForm (F + G) H = ym2DForm F H + ym2DForm G H := by
  let s : Finset ℕ := F.support ∪ G.support
  rw [ym2DForm_eq_sum (F + G) H (Finsupp.support_add : (F + G).support ⊆ s),
    ym2DForm_eq_sum F H Finset.subset_union_left,
    ym2DForm_eq_sum G H Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [add_apply]
  ring

lemma ym2DForm_smul_left (c : ℝ) (F G : YM2DObs) :
    ym2DForm (c • F) G = c * ym2DForm F G := by
  rw [ym2DForm_eq_sum (c • F) G (Finsupp.support_smul : (c • F).support ⊆ F.support),
    ym2DForm_eq_sum F G Subset.rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [smul_apply, smul_eq_mul]
  ring

lemma ym2DForm_symm (F G : YM2DObs) : ym2DForm F G = ym2DForm G F := by
  let s : Finset ℕ := F.support ∪ G.support
  rw [ym2DForm_eq_sum F G Finset.subset_union_left,
    ym2DForm_eq_sum G F Finset.subset_union_right]
  refine Finset.sum_congr rfl fun m _ => mul_comm _ _

lemma ym2DForm_nonneg (F : YM2DObs) : 0 ≤ ym2DForm F F := by
  unfold ym2DForm Finsupp.sum
  exact Finset.sum_nonneg fun m _ => mul_self_nonneg (F m)

@[simp]
lemma ym2DForm_single_left (m : ℕ) (c : ℝ) (G : YM2DObs) :
    ym2DForm (Finsupp.single m c) G = c * G m := by
  unfold ym2DForm
  rw [Finsupp.sum_single_index (zero_mul _)]

@[simp]
lemma ym2DForm_single_right (F : YM2DObs) (m : ℕ) (c : ℝ) :
    ym2DForm F (Finsupp.single m c) = c * F m := by
  rw [ym2DForm_symm, ym2DForm_single_left]

lemma ym2DForm_single_single (m k : ℕ) :
    ym2DForm (Finsupp.single m 1) (Finsupp.single k 1) = if m = k then 1 else 0 := by
  rw [ym2DForm_single_left, one_mul, Finsupp.single_apply]

@[simp]
lemma ym2DForm_vac_left (G : YM2DObs) : ym2DForm ym2DVac G = G 0 := by
  simp [ym2DVac]

@[simp]
lemma ym2DForm_vac_right (F : YM2DObs) : ym2DForm F ym2DVac = F 0 := by
  simp [ym2DVac]

lemma ym2DForm_vac : ym2DForm ym2DVac ym2DVac = 1 := by
  simp [ym2DVac]

theorem ym2DForm_self_eq_zero_iff (F : YM2DObs) : ym2DForm F F = 0 ↔ F = 0 := by
  constructor
  · intro h
    by_contra hF
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hF
    have hFm : F m ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hpos : 0 < F m * F m := mul_self_pos.mpr hFm
    have hle : F m * F m ≤ ym2DForm F F := by
      unfold ym2DForm Finsupp.sum
      exact Finset.single_le_sum (fun k _ => mul_self_nonneg (F k)) hm
    linarith
  · rintro rfl
    unfold ym2DForm
    simp

def ym2DShiftFun (g2 L t : ℝ) (F : YM2DObs) : YM2DObs where
  support := F.support
  toFun m := Real.exp (-(g2 / 2) * su2Casimir m * L * t) * F m
  mem_support_toFun m := by
    simp [(Real.exp_pos _).ne']

def ym2DShift (g2 L t : ℝ) : YM2DObs →ₗ[ℝ] YM2DObs where
  toFun := ym2DShiftFun g2 L t
  map_add' F G := by
    ext m
    change Real.exp (-(g2 / 2) * su2Casimir m * L * t) * (F m + G m) =
      Real.exp (-(g2 / 2) * su2Casimir m * L * t) * F m +
      Real.exp (-(g2 / 2) * su2Casimir m * L * t) * G m
    ring
  map_smul' c F := by
    ext m
    change Real.exp (-(g2 / 2) * su2Casimir m * L * t) * (c * F m) =
      c * (Real.exp (-(g2 / 2) * su2Casimir m * L * t) * F m)
    ring

@[simp]
lemma ym2DShift_apply (g2 L t : ℝ) (F : YM2DObs) (m : ℕ) :
    ym2DShift g2 L t F m = Real.exp (-(g2 / 2) * su2Casimir m * L * t) * F m := rfl

lemma ym2DShift_single (g2 L t : ℝ) (m : ℕ) (c : ℝ) :
    ym2DShift g2 L t (Finsupp.single m c) =
      Real.exp (-(g2 / 2) * su2Casimir m * L * t) • Finsupp.single m c := by
  ext k
  simp only [ym2DShift_apply, smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

lemma ym2DShift_zero (g2 L : ℝ) : ym2DShift g2 L 0 = LinearMap.id := by
  ext F m
  simp [ym2DShift_apply]

lemma ym2DShift_add (g2 L s t : ℝ) (F : YM2DObs) :
    ym2DShift g2 L (s + t) F = ym2DShift g2 L s (ym2DShift g2 L t F) := by
  ext m
  simp only [ym2DShift_apply]
  have hexp : -(g2 / 2) * su2Casimir m * L * (s + t) =
      (-(g2 / 2) * su2Casimir m * L * s) + (-(g2 / 2) * su2Casimir m * L * t) := by ring
  rw [hexp, Real.exp_add, mul_assoc]

lemma ym2DShift_vac (g2 L t : ℝ) : ym2DShift g2 L t ym2DVac = ym2DVac := by
  unfold ym2DVac
  rw [ym2DShift_single, su2Casimir_zero]
  simp

lemma ym2DForm_shift_symm (g2 L t : ℝ) (F G : YM2DObs) :
    ym2DForm (ym2DShift g2 L t F) G = ym2DForm F (ym2DShift g2 L t G) := by
  have hsupp : (ym2DShift g2 L t F).support ⊆ F.support := Subset.rfl
  rw [ym2DForm_eq_sum (ym2DShift g2 L t F) G hsupp, ym2DForm_eq_sum F (ym2DShift g2 L t G) Subset.rfl]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [ym2DShift_apply]
  ring

lemma ym2DForm_shift_nonneg (g2 L t : ℝ) (F : YM2DObs) :
    0 ≤ ym2DForm F (ym2DShift g2 L t F) := by
  rw [ym2DForm_eq_sum F (ym2DShift g2 L t F) Subset.rfl]
  refine Finset.sum_nonneg fun m _ => ?_
  simp only [ym2DShift_apply]
  have h : F m * (Real.exp (-(g2 / 2) * su2Casimir m * L * t) * F m) =
      Real.exp (-(g2 / 2) * su2Casimir m * L * t) * (F m * F m) := by ring
  rw [h]
  exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)

lemma ym2DForm_shift_le {g2 L t : ℝ} (hg : 0 < g2) (hL : 0 < L) (ht : 0 ≤ t) (F : YM2DObs) :
    ym2DForm F (ym2DShift g2 L t F) ≤ ym2DForm F F := by
  rw [ym2DForm_eq_sum F (ym2DShift g2 L t F) Subset.rfl, ym2DForm_eq_sum F F Subset.rfl]
  refine Finset.sum_le_sum fun m _ => ?_
  simp only [ym2DShift_apply]
  have hCas : 0 ≤ su2Casimir m := su2Casimir_nonneg m
  have hexp_nonpos : -(g2 / 2) * su2Casimir m * L * t ≤ 0 := by
    have hprod : 0 ≤ (g2 / 2) * su2Casimir m * L * t := by positivity
    linarith
  have hexp_le : Real.exp (-(g2 / 2) * su2Casimir m * L * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr hexp_nonpos
  have hre : F m * (Real.exp (-(g2 / 2) * su2Casimir m * L * t) * F m) =
      Real.exp (-(g2 / 2) * su2Casimir m * L * t) * (F m * F m) := by ring
  rw [hre]
  exact mul_le_of_le_one_left (mul_self_nonneg (F m)) hexp_le

theorem ym2DShift_eigenvalue_eq_heatKernel {g2 L t : ℝ} (hg : 0 < g2) (hL : 0 < L) (ht : 0 < t)
    (m : ℕ) :
    Real.exp (-(g2 / 2) * su2Casimir m * L * t) =
      (1 / ((m : ℝ) + 1)) *
        su2WeylIntegral (fun x => su2HeatKernel g2 (L * t) x * chebyshevU m x) := by
  rw [su2HeatKernel_weyl_integral_char hg (mul_pos hL ht) m]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hexp : -(g2 / 2) * su2Casimir m * (L * t) = -(g2 / 2) * su2Casimir m * L * t := by ring
  rw [hexp]
  field_simp [hm.ne']

theorem ym2DShift_char_eq_heatKernel {g2 L t : ℝ} (hg : 0 < g2) (hL : 0 < L) (ht : 0 < t)
    (m : ℕ) :
    ym2DShift g2 L t (Finsupp.single m 1) =
      ((1 / ((m : ℝ) + 1)) *
        su2WeylIntegral (fun x => su2HeatKernel g2 (L * t) x * chebyshevU m x)) •
      Finsupp.single m 1 := by
  rw [ym2DShift_single, ym2DShift_eigenvalue_eq_heatKernel hg hL ht m]

theorem ym2DForm_shift_char_eq_heatKernel {g2 L t : ℝ} (hg : 0 < g2) (hL : 0 < L) (ht : 0 < t)
    (m : ℕ) :
    ym2DForm (Finsupp.single m 1) (ym2DShift g2 L t (Finsupp.single m 1)) =
      (1 / ((m : ℝ) + 1)) *
        su2WeylIntegral (fun x => su2HeatKernel g2 (L * t) x * chebyshevU m x) := by
  rw [ym2DForm_single_left, one_mul, ym2DShift_apply, Finsupp.single_eq_same, mul_one,
    ym2DShift_eigenvalue_eq_heatKernel hg hL ht m]

def ym2DCylinderOS (g2 L : ℝ) (hg : 0 < g2) (hL : 0 < L) : ContinuousOSSystem where
  Obs := YM2DObs
  vac := ym2DVac
  osForm := ym2DForm
  osForm_add_left := ym2DForm_add_left
  osForm_smul_left := ym2DForm_smul_left
  osForm_symm := ym2DForm_symm
  osForm_nonneg := ym2DForm_nonneg
  osForm_vac := ym2DForm_vac
  shift := ym2DShift g2 L
  shift_zero := ym2DShift_zero g2 L
  shift_add _ _ F := ym2DShift_add g2 L _ _ F
  shift_vac _ := ym2DShift_vac g2 L _
  shift_symm _ F G := ym2DForm_shift_symm g2 L _ F G
  shift_nonneg _ F := ym2DForm_shift_nonneg g2 L _ F
  shift_le ht F := ym2DForm_shift_le hg hL ht F

lemma ym2D_osContConnected_eq_center {g2 L : ℝ} (hg : 0 < g2) (hL : 0 < L)
    (F G : YM2DObs) (t : ℝ) :
    OSContConnected (ym2DCylinderOS g2 L hg hL) F G t =
      ym2DForm (osContCenter (ym2DCylinderOS g2 L hg hL) F)
        (ym2DShift g2 L t (osContCenter (ym2DCylinderOS g2 L hg hL) G)) := by
  set S := ym2DCylinderOS g2 L hg hL
  have hF0 : osContCenter S F = F - ym2DForm F ym2DVac • ym2DVac := rfl
  have hG0 : osContCenter S G = G - ym2DForm G ym2DVac • ym2DVac := rfl
  change ym2DForm F (ym2DShift g2 L t G) - ym2DForm F ym2DVac * ym2DForm ym2DVac G =
    ym2DForm (osContCenter S F) (ym2DShift g2 L t (osContCenter S G))
  rw [hF0, hG0, map_sub, map_smul, ym2DShift_vac]
  rw [psdBilin_sub_left ym2DForm ym2DForm_add_left ym2DForm_smul_left,
    psdBilin_sub_right ym2DForm ym2DForm_add_left ym2DForm_smul_left ym2DForm_symm,
    psdBilin_sub_right ym2DForm ym2DForm_add_left ym2DForm_smul_left ym2DForm_symm,
    ym2DForm_smul_left, ym2DForm_smul_left,
    psdBilin_smul_right ym2DForm ym2DForm_smul_left ym2DForm_symm,
    psdBilin_smul_right ym2DForm ym2DForm_smul_left ym2DForm_symm,
    ym2DForm_vac, ← ym2DForm_shift_symm g2 L t ym2DVac G, ym2DShift_vac, ym2DForm_symm G ym2DVac]
  ring

theorem ym2d_su2_exp_decay {g2 L : ℝ} (hg : 0 < g2) (hL : 0 < L) :
    OSContHasExpDecay (ym2DCylinderOS g2 L hg hL) ((3 / 8 : ℝ) * g2 * L) := by
  set S := ym2DCylinderOS g2 L hg hL
  set Δ : ℝ := (3 / 8 : ℝ) * g2 * L
  refine ⟨by positivity, fun F G t ht => ?_⟩
  let F₀ : YM2DObs := F
  let G₀ : YM2DObs := G
  set F' : YM2DObs := osContCenter S F₀
  set G' : YM2DObs := osContCenter S G₀
  have hF'0 : F' 0 = 0 := by
    change (F₀ - ym2DForm F₀ ym2DVac • ym2DVac) 0 = 0
    simp [ym2DVac]
  rw [ym2D_osContConnected_eq_center hg hL F₀ G₀ t]
  change |ym2DForm F' (ym2DShift g2 L t G')| ≤
    Real.sqrt (ym2DForm F' F') * Real.sqrt (ym2DForm G' G') * Real.exp (-Δ * t)
  rw [ym2DForm_eq_sum F' (ym2DShift g2 L t G') Subset.rfl]
  let aF : YM2DObs := F'.mapRange abs abs_zero
  let aG : YM2DObs := G'.mapRange abs abs_zero
  have haF_apply : ∀ m, aF m = |F' m| := fun m => Finsupp.mapRange_apply
  have haG_apply : ∀ m, aG m = |G' m| := fun m => Finsupp.mapRange_apply
  have haF_self : ym2DForm aF aF = ym2DForm F' F' := by
    rw [ym2DForm_eq_sum aF aF (Finsupp.support_mapRange : aF.support ⊆ F'.support),
      ym2DForm_eq_sum F' F' Subset.rfl]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [haF_apply, ← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  have haG_self : ym2DForm aG aG = ym2DForm G' G' := by
    rw [ym2DForm_eq_sum aG aG (Finsupp.support_mapRange : aG.support ⊆ G'.support),
      ym2DForm_eq_sum G' G' Subset.rfl]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [haG_apply, ← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  have haFG_sum : (∑ m ∈ F'.support, |F' m| * |G' m|) = ym2DForm aF aG := by
    rw [ym2DForm_eq_sum aF aG (Finsupp.support_mapRange : aF.support ⊆ F'.support)]
    refine Finset.sum_congr rfl fun m _ => by rw [haF_apply, haG_apply]
  have hcs_sq : (ym2DForm aF aG) ^ 2 ≤ ym2DForm F' F' * ym2DForm G' G' := by
    have hcs := S.osForm_cauchy_schwarz aF aG
    change (ym2DForm aF aG) ^ 2 ≤ ym2DForm aF aF * ym2DForm aG aG at hcs
    rwa [haF_self, haG_self] at hcs
  have haFG_nonneg : 0 ≤ ym2DForm aF aG := by
    rw [← haFG_sum]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcs : ym2DForm aF aG ≤ Real.sqrt (ym2DForm F' F') * Real.sqrt (ym2DForm G' G') := by
    have hsq : (Real.sqrt (ym2DForm F' F') * Real.sqrt (ym2DForm G' G')) ^ 2 =
        ym2DForm F' F' * ym2DForm G' G' := by
      rw [mul_pow, Real.sq_sqrt (ym2DForm_nonneg F'), Real.sq_sqrt (ym2DForm_nonneg G')]
    have hrhs_nn : 0 ≤ Real.sqrt (ym2DForm F' F') * Real.sqrt (ym2DForm G' G') :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hterm : ∀ m ∈ F'.support,
      |F' m * ym2DShift g2 L t G' m| ≤ Real.exp (-Δ * t) * (|F' m| * |G' m|) := by
    intro m hm
    have hm_ne : m ≠ 0 := by
      intro h0
      subst h0
      exact Finsupp.mem_support_iff.mp hm hF'0
    have hm_ge : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
    have hCas : 3 / 4 ≤ su2Casimir m := su2Casimir_ge_one hm_ge
    have hexp_le : Real.exp (-(g2 / 2) * su2Casimir m * L * t) ≤ Real.exp (-Δ * t) := by
      refine Real.exp_le_exp.mpr ?_
      have hgLt : 0 ≤ g2 * L * t := by positivity
      dsimp only [Δ]
      nlinarith
    rw [ym2DShift_apply, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |F' m| * (Real.exp (-(g2 / 2) * su2Casimir m * L * t) * |G' m|)
          = Real.exp (-(g2 / 2) * su2Casimir m * L * t) * (|F' m| * |G' m|) := by ring
      _ ≤ Real.exp (-Δ * t) * (|F' m| * |G' m|) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  calc
    |∑ m ∈ F'.support, F' m * ym2DShift g2 L t G' m|
        ≤ ∑ m ∈ F'.support, |F' m * ym2DShift g2 L t G' m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ F'.support, Real.exp (-Δ * t) * (|F' m| * |G' m|) := Finset.sum_le_sum hterm
    _ = Real.exp (-Δ * t) * ∑ m ∈ F'.support, |F' m| * |G' m| := (Finset.mul_sum _ _ _).symm
    _ = Real.exp (-Δ * t) * ym2DForm aF aG := by rw [haFG_sum]
    _ ≤ Real.exp (-Δ * t) * (Real.sqrt (ym2DForm F' F') * Real.sqrt (ym2DForm G' G')) :=
        mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
    _ = Real.sqrt (ym2DForm F' F') * Real.sqrt (ym2DForm G' G') * Real.exp (-Δ * t) := by ring

theorem ym2d_su2_exact_mass_gap {g2 L : ℝ} (hg : 0 < g2) (hL : 0 < L) :
    HasContinuousGap
      (osContSemigroup (ym2DCylinderOS g2 L hg hL))
      (osContVac (ym2DCylinderOS g2 L hg hL))
      ((3 / 8 : ℝ) * g2 * L) :=
  (os_continuous_mass_gap_iff_exp_decay (ym2DCylinderOS g2 L hg hL) ((3 / 8 : ℝ) * g2 * L)).mpr
    (ym2d_su2_exp_decay hg hL)

theorem ym2d_su2_excited_spectrum {g2 L : ℝ} (hg : 0 < g2) (hL : 0 < L) :
    (∀ m k : ℕ,
      inner ℝ (osContEmbed (ym2DCylinderOS g2 L hg hL) (Finsupp.single m 1))
        (osContEmbed (ym2DCylinderOS g2 L hg hL) (Finsupp.single k 1)) =
        if m = k then 1 else 0) ∧
    (∀ (m : ℕ) {t : ℝ}, 0 ≤ t →
      osContSemigroup (ym2DCylinderOS g2 L hg hL) t
        (osContEmbed (ym2DCylinderOS g2 L hg hL) (Finsupp.single m 1)) =
        Real.exp (-(g2 / 2) * su2Casimir m * L * t) •
          osContEmbed (ym2DCylinderOS g2 L hg hL) (Finsupp.single m 1)) := by
  constructor
  · intro m k
    exact (osContEmbed_inner (ym2DCylinderOS g2 L hg hL)
      (Finsupp.single m 1) (Finsupp.single k 1)).trans (ym2DForm_single_single m k)
  · intro m t ht
    have h1 := osContSemigroup_embed (ym2DCylinderOS g2 L hg hL) ht (Finsupp.single m 1)
    have h2 : osContEmbed (ym2DCylinderOS g2 L hg hL) (ym2DShift g2 L t (Finsupp.single m 1)) =
        Real.exp (-(g2 / 2) * su2Casimir m * L * t) •
          osContEmbed (ym2DCylinderOS g2 L hg hL) (Finsupp.single m 1) := by
      have hs : ym2DShift g2 L t (Finsupp.single m 1) =
          Real.exp (-(g2 / 2) * su2Casimir m * L * t) • Finsupp.single m 1 :=
        ym2DShift_single g2 L t m 1
      exact (congrArg (osContEmbed (ym2DCylinderOS g2 L hg hL)) hs).trans (map_smul _ _ _)
    exact h1.trans h2

theorem ym2d_su2_mass_gap_sharp {g2 L Δ' : ℝ} (hg : 0 < g2) (hL : 0 < L)
    (hΔ' : (3 / 8 : ℝ) * g2 * L < Δ') :
    ¬ HasContinuousGap
      (osContSemigroup (ym2DCylinderOS g2 L hg hL))
      (osContVac (ym2DCylinderOS g2 L hg hL))
      Δ' := by
  intro hgap
  set S := ym2DCylinderOS g2 L hg hL
  set ψ₁ : OSContHilbert S := osContEmbed S (Finsupp.single 1 1)
  obtain ⟨horth, heig⟩ := ym2d_su2_excited_spectrum hg hL
  have hψ₁_orth : inner ℝ ψ₁ (osContVac S) = 0 := by
    have h := horth 1 0
    simpa [ψ₁, osContVac, S, ym2DCylinderOS, ym2DVac] using h
  have hψ₁_inner : inner ℝ ψ₁ ψ₁ = 1 := by
    have h := horth 1 1
    simpa [ψ₁] using h
  have hψ₁_norm : ‖ψ₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hψ₁_inner]
  have hψ₁_shift : osContSemigroup S 1 ψ₁ = Real.exp (-((3 / 8 : ℝ) * g2 * L)) • ψ₁ := by
    have h := heig 1 (zero_le_one : (0 : ℝ) ≤ 1)
    rw [su2Casimir_one] at h
    have hexp : -(g2 / 2) * (3 / 4 : ℝ) * L * 1 = -((3 / 8 : ℝ) * g2 * L) := by ring
    rwa [hexp] at h
  have hspec := hgap.2.2.2.2.2.2.2.2 (zero_le_one : (0 : ℝ) ≤ 1) ψ₁ hψ₁_orth
  rw [hψ₁_shift, real_inner_smul_right, hψ₁_inner, hψ₁_norm, mul_one, mul_one, mul_one] at hspec
  have hle : -((3 / 8 : ℝ) * g2 * L) ≤ -Δ' := Real.exp_le_exp.mp hspec
  linarith

def ym2DWilsonLoop (g2 : ℝ) (m : ℕ) (A : ℝ) : ℝ :=
  su2WeylIntegral (fun x => su2HeatKernel g2 A x * chebyshevU m x)

def ym2DWilsonLoopNorm (g2 : ℝ) (m : ℕ) (A : ℝ) : ℝ :=
  ym2DWilsonLoop g2 m A / ((m : ℝ) + 1)

def ym2DStringTension (g2 : ℝ) (m : ℕ) : ℝ :=
  (g2 / 2) * su2Casimir m

lemma ym2DStringTension_zero (g2 : ℝ) : ym2DStringTension g2 0 = 0 := by
  simp [ym2DStringTension, su2Casimir_zero]

lemma ym2DStringTension_one (g2 : ℝ) : ym2DStringTension g2 1 = (3 / 8 : ℝ) * g2 := by
  unfold ym2DStringTension
  rw [su2Casimir_one]
  ring

lemma ym2DStringTension_pos {g2 : ℝ} (hg : 0 < g2) {m : ℕ} (hm : 1 ≤ m) :
    0 < ym2DStringTension g2 m := by
  unfold ym2DStringTension
  have hCas : 3 / 4 ≤ su2Casimir m := su2Casimir_ge_one hm
  nlinarith

theorem ym2DStringTension_strictMono {g2 : ℝ} (hg : 0 < g2) :
    StrictMono (ym2DStringTension g2) := by
  intro a b hab
  unfold ym2DStringTension
  exact mul_lt_mul_of_pos_left (su2Casimir_strictMono hab) (by positivity)

theorem ym2DWilsonLoopNorm_eq_exp {g2 A : ℝ} (hg : 0 < g2) (hA : 0 < A) (m : ℕ) :
    ym2DWilsonLoopNorm g2 m A = Real.exp (-ym2DStringTension g2 m * A) := by
  unfold ym2DWilsonLoopNorm ym2DWilsonLoop ym2DStringTension
  rw [su2HeatKernel_weyl_integral_char hg hA m]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hexp : -(g2 / 2) * su2Casimir m * A = -((g2 / 2) * su2Casimir m) * A := by ring
  rw [hexp]
  exact mul_div_cancel_left₀ _ hm.ne'

theorem ym2d_su2_wilson_area_law {g2 A : ℝ} (hg : 0 < g2) (hA : 0 < A) (m : ℕ) :
    ym2DWilsonLoopNorm g2 m A = Real.exp (-ym2DStringTension g2 m * A) ∧
    (1 ≤ m → 0 < ym2DStringTension g2 m) :=
  ⟨ym2DWilsonLoopNorm_eq_exp hg hA m, fun hm => ym2DStringTension_pos hg hm⟩

theorem ym2d_su2_fundamental_string_tension (g2 L : ℝ) (m : ℕ) :
    ym2DStringTension g2 1 = (3 / 8 : ℝ) * g2 ∧
    ym2DStringTension g2 m = ((m : ℝ) * ((m : ℝ) + 2) / 3) * ym2DStringTension g2 1 ∧
    (3 / 8 : ℝ) * g2 * L = ym2DStringTension g2 1 * L := by
  refine ⟨ym2DStringTension_one g2, ?_, ?_⟩
  · unfold ym2DStringTension su2Casimir
    norm_num
    ring
  · rw [ym2DStringTension_one]

end YMMassGap
end
