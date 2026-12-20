module

public import gromov.local_decomp.conf_open
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Sharp Disproof of Whitney `GoodSet` Below `2n` and Exact `GoodSet` Conformal Biconditional

Proves that `Immersion n` is NOT dense in `C^∞(ℝⁿ, ℝ^q)` (in fact fails on an entire strong
Whitney `C²`-open neighborhood of the generalized Whitney umbrella) for EVERY `1 ≤ n` and EVERY
`q < 2 * n` (including `(1, 1)` and `(2, 3)`).

Combined with `ConfOpen.conformal_goodSet_of_two_mul_le` and `ConfOpen.conformal_sharp_nonempty`,
this upgrades `conformal_goodSet_of_two_mul_le` to an **exact universal biconditional** for all
`n ≥ 1, q : ℕ`:
  `(∀ smooth n-manifolds M, ∃ U, GoodSet n U ∧ ConformalInfinitesimal n U ∧ ConformalLocallyOpen n U)`
  `↔ slots n ≤ q ∧ 2 * n ≤ q`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Metric Set Topology Module
open Gromov Gromov.Targets Gromov.Universal Gromov.Nash Gromov.LocalDecomp Gromov.LocalDecomp.ConfOpen

namespace Gromov.LocalDecomp.ConfGoodSetSharp

/-! ### 1. Linear algebra: vanishing of all `n × n` minors extending an invertible `(n-1)×(n-1)` block -/

section MatrixKernel

/-- Column-replacement matrix `E(v)` replacing the last column by `v` (with `v (n - 1) = 1`):
upper-triangular with diagonal `1`, hence `det (E v) = 1`. -/
private def colReplaceMat {n : ℕ} (v : R n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if j.val = n - 1 then v i
    else if i = j then 1 else 0

/-- If an `n × n` matrix `M` has zeros in the last column except possibly the bottom-right entry `w`,
then `M.det = (topLeftBlock M).det * w`. -/
private lemma det_eq_topLeft_mul_last {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hcol : ∀ i : Fin n, i.val < n - 1 → M i ⟨n - 1, by omega⟩ = 0) :
    M.det =
      (Matrix.of fun i j : Fin (n - 1) =>
        M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det * M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    let lastIdx : Fin (m + 1) := Fin.last m
    have hlast_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = lastIdx := Fin.ext rfl
    rw [Matrix.det_succ_column M lastIdx]
    rw [Finset.sum_eq_single lastIdx]
    · have hsign : (-1 : ℝ) ^ ((lastIdx : ℕ) + (lastIdx : ℕ)) = 1 := by
        have : (lastIdx : ℕ) + (lastIdx : ℕ) = 2 * (lastIdx : ℕ) := by ring
        rw [this, pow_mul]; norm_num
      have hsub_eq : (M.submatrix lastIdx.succAbove lastIdx.succAbove).det =
          (Matrix.of fun i j : Fin m => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det := by
        have hmat : M.submatrix lastIdx.succAbove lastIdx.succAbove =
            Matrix.of fun i j : Fin m => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
          ext i j
          simp only [Matrix.submatrix, Matrix.of_apply, lastIdx, Fin.succAbove_last]
          rfl
        rw [hmat]
      rw [hsign, one_mul, hsub_eq, hlast_eq, mul_comm]
      rfl
    · intro i _ hi
      have hlt : i.val < m + 1 - 1 := by
        have hne : i.val ≠ m := fun h => hi (Fin.ext h)
        omega
      rw [← hlast_eq, hcol i hlt, mul_zero, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- If a `q × n` matrix `A` (`1 ≤ n ≤ q`) has an invertible top `(n - 1) × (n - 1)` block and
every `n × n` minor combining rows `{0, …, n - 2}` with any row `r ≥ n - 1` vanishes, then
there exists a nonzero `v : R n` with `A *ᵥ v = 0`. -/
private lemma exists_ker_of_minors_zero {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q)
    (A : Matrix (Fin q) (Fin n) ℝ)
    (htop : (Matrix.of fun i j : Fin (n - 1) => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det ≠ 0)
    (hminors : ∀ (r : Fin q), n - 1 ≤ r.val →
      (Matrix.of fun i j : Fin n =>
        A (if _hi : i.val < n - 1 then ⟨i.val, by omega⟩ else r) j).det = 0) :
    ∃ v : R n, v ≠ 0 ∧ A *ᵥ v = 0 := by
  let Atop : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    Matrix.of fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hunit : IsUnit Atop.det := isUnit_iff_ne_zero.mpr htop
  let b : Fin (n - 1) → ℝ := fun i => -(A ⟨i.val, by omega⟩ ⟨n - 1, by omega⟩)
  let c : Fin (n - 1) → ℝ := Atop⁻¹ *ᵥ b
  have hAc : Atop *ᵥ c = b := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Atop hunit, Matrix.one_mulVec]
  let v : R n := fun j =>
    if hj : j.val < n - 1 then c ⟨j.val, hj⟩ else 1
  have hv_last : v ⟨n - 1, by omega⟩ = 1 := by simp [v]
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨n - 1, by omega⟩
    rw [hv_last] at this
    norm_num at this
  have hAv_top : ∀ (i : Fin (n - 1)), (A *ᵥ v) ⟨i.val, by omega⟩ = 0 := by
    intro i
    change ∑ j : Fin n, A ⟨i.val, by omega⟩ j * v j = 0
    have hsplit : ∑ j : Fin n, A ⟨i.val, by omega⟩ j * v j =
        (∑ j : Fin (n - 1), Atop i j * c j) + A ⟨i.val, by omega⟩ ⟨n - 1, by omega⟩ := by
      cases n with
      | zero => omega
      | succ m =>
        rw [Fin.sum_univ_castSucc]
        have hlast : v (Fin.last m) = 1 := by simp [v]
        rw [hlast, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcast : j.castSucc = (⟨j.val, by omega⟩ : Fin (m + 1)) := rfl
        rw [hcast]
        simp [v, Atop]
    rw [hsplit]
    have hci := congrFun hAc i
    change ∑ j : Fin (n - 1), Atop i j * c j = -(A ⟨i.val, by omega⟩ ⟨n - 1, by omega⟩) at hci
    linarith
  refine ⟨v, hv_ne, funext fun r => ?_⟩
  by_cases hr : r.val < n - 1
  · exact hAv_top ⟨r.val, hr⟩
  · push Not at hr
    let M : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => A (if hi : i.val < n - 1 then ⟨i.val, by omega⟩ else r) j
    let E := colReplaceMat v
    have hdetME : (M * E).det = 0 := by
      rw [Matrix.det_mul, hminors r hr, zero_mul]
    have hME_col : ∀ i : Fin n, (M * E) i ⟨n - 1, by omega⟩ =
        if hi : i.val < n - 1 then (A *ᵥ v) ⟨i.val, by omega⟩ else (A *ᵥ v) r := by
      intro i
      change ∑ k : Fin n, M i k * E k ⟨n - 1, by omega⟩ = _
      have hEk : ∀ k : Fin n, E k ⟨n - 1, by omega⟩ = v k := fun k => by simp [E, colReplaceMat]
      simp_rw [hEk]
      split_ifs with hi
      · change ∑ k : Fin n, A (if h : i.val < n - 1 then ⟨i.val, by omega⟩ else r) k * v k =
            ∑ k : Fin n, A ⟨i.val, by omega⟩ k * v k
        simp [hi]
      · change ∑ k : Fin n, A (if h : i.val < n - 1 then ⟨i.val, by omega⟩ else r) k * v k =
            ∑ k : Fin n, A r k * v k
        simp [hi]
    have hME_topCol : ∀ i : Fin n, i.val < n - 1 → (M * E) i ⟨n - 1, by omega⟩ = 0 := fun i hi => by
      rw [hME_col i, dite_eq_left hi]
      exact hAv_top ⟨i.val, hi⟩
    have hME_topLeft : (Matrix.of fun i j : Fin (n - 1) =>
        (M * E) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = Atop := by
      ext i j
      change ∑ k : Fin n, M ⟨i.val, by omega⟩ k * E k ⟨j.val, by omega⟩ = Atop i j
      have hj_ne : j.val ≠ n - 1 := by omega
      rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin n)]
      · simp [E, colReplaceMat, hj_ne, M, i.isLt, Atop]
      · intro k _ hk
        have hk_ne : k ≠ ⟨j.val, by omega⟩ := hk
        simp [E, colReplaceMat, hj_ne, hk_ne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hME_last : (M * E) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = (A *ᵥ v) r := by
      rw [hME_col ⟨n - 1, by omega⟩]
      simp
    have hprod := det_eq_topLeft_mul_last hn (M * E) hME_topCol
    rw [hdetME, hME_topLeft, hME_last] at hprod
    exact (mul_eq_zero.mp hprod.symm).resolve_left htop

end MatrixKernel

/-! ### 2. Generalized Whitney Umbrella and C²-Stability of Non-Immersion (`1 ≤ n ≤ q < 2n`) -/

section Umbrella

/-- Generalized Whitney umbrella `f₀ : ℝⁿ → ℝ^q` for `1 ≤ n ≤ q < 2n`:
- `r < n - 1`: `x_r`
- `r = n - 1`: `x_{n-1}²`
- `n ≤ r < q`: `x_{r-n} * x_{n-1}`. -/
def umbrella {n q : ℕ} (hn : 1 ≤ n) (hq : q < 2 * n) (x : R n) (r : Fin q) : ℝ :=
  if h1 : r.val + 1 < n then x ⟨r.val, by omega⟩
  else if h2 : r.val + 1 = n then (x ⟨n - 1, by omega⟩) ^ 2
  else x ⟨r.val - n, by omega⟩ * x ⟨n - 1, by omega⟩

lemma umbrella_smooth {n q : ℕ} (hn : 1 ≤ n) (hq : q < 2 * n) :
    ContDiff ℝ ∞ (umbrella hn hq) := by
  refine contDiff_pi.mpr fun r => ?_
  unfold umbrella
  split_ifs
  · exact contDiff_apply ℝ (fun _ : Fin n => ℝ) _
  · exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) _).pow 2
  · exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) _).mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) _)

/-- Exact Jacobian entries of `umbrella hn hq` at any `x : R n`. -/
lemma umbrella_fderiv {n q : ℕ} (hn : 1 ≤ n) (hq : q < 2 * n) (x : R n) (j : Fin n) (r : Fin q) :
    fderiv ℝ (umbrella hn hq) x (basisVector j) r =
      if h1 : r.val + 1 < n then (if j.val = r.val then 1 else 0)
      else if h2 : r.val + 1 = n then (if j.val = n - 1 then 2 * x ⟨n - 1, by omega⟩ else 0)
      else (if j.val = r.val - n then x ⟨n - 1, by omega⟩ else 0) +
           (if j.val = n - 1 then x ⟨r.val - n, by omega⟩ else 0) := by
  let projR : R q →L[ℝ] ℝ := ContinuousLinearMap.proj r
  have hcomp : HasFDerivAt (fun y : R n => umbrella hn hq y r)
      (projR.comp (fderiv ℝ (umbrella hn hq) x)) x :=
    projR.hasFDerivAt.comp x
      (((umbrella_smooth hn hq).differentiable (by simp) x).hasFDerivAt)
  have hproj_eq : fderiv ℝ (umbrella hn hq) x (basisVector j) r =
      fderiv ℝ (fun y : R n => umbrella hn hq y r) x (basisVector j) := by
    rw [hcomp.fderiv]; rfl
  rw [hproj_eq]
  by_cases h1 : r.val + 1 < n
  · simp only [umbrella, h1, ↓reduceDIte]
    let L : R n →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨r.val, by omega⟩
    change fderiv ℝ (⇑L) x (basisVector j) = _
    rw [L.hasFDerivAt.fderiv]
    simp only [L, ContinuousLinearMap.proj_apply, basisVector, Pi.single_apply]
    by_cases h : j.val = r.val
    · have heq : (⟨r.val, by omega⟩ : Fin n) = j := Fin.ext h.symm
      simp [h, heq]
    · have hne : (⟨r.val, by omega⟩ : Fin n) ≠ j := fun he => h (congrArg Fin.val he).symm
      simp [h, hne]
  · by_cases h2 : r.val + 1 = n
    · simp only [umbrella, h1, ↓reduceDIte]
      simp only [h2, ↓reduceDIte]
      let L : R n →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨n - 1, by omega⟩
      have hfd : HasFDerivAt (fun y : R n => (y ⟨n - 1, by omega⟩) ^ 2)
          ((2 * x ⟨n - 1, by omega⟩) • L) x := by
        have hmul := (L.hasFDerivAt (x := x)).mul (L.hasFDerivAt (x := x))
        convert hmul using 1
        · funext y; simp [L, sq]
        · ext v; simp [L]; ring
      rw [hfd.fderiv]
      change (2 * x ⟨n - 1, by omega⟩) * L (basisVector j) = _
      simp only [L, ContinuousLinearMap.proj_apply, basisVector, Pi.single_apply]
      by_cases h : j.val = n - 1
      · have heq : (⟨n - 1, by omega⟩ : Fin n) = j := Fin.ext h.symm
        simp [h, heq]
      · have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun he => h (congrArg Fin.val he).symm
        simp [h, hne]
    · simp only [umbrella, h1, ↓reduceDIte]
      simp only [h2, ↓reduceDIte]
      let La : R n →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨r.val - n, by omega⟩
      let Lb : R n →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨n - 1, by omega⟩
      have hfd : HasFDerivAt (fun y : R n => y ⟨r.val - n, by omega⟩ * y ⟨n - 1, by omega⟩)
          (x ⟨r.val - n, by omega⟩ • Lb + x ⟨n - 1, by omega⟩ • La) x :=
        La.hasFDerivAt.mul Lb.hasFDerivAt
      rw [hfd.fderiv]
      change x ⟨r.val - n, by omega⟩ * Lb (basisVector j) +
          x ⟨n - 1, by omega⟩ * La (basisVector j) = _
      simp only [La, Lb, ContinuousLinearMap.proj_apply, basisVector, Pi.single_apply]
      have ha : (if (⟨r.val - n, by omega⟩ : Fin n) = j then (1 : ℝ) else 0) =
          if j.val = r.val - n then 1 else 0 := by
        by_cases h : j.val = r.val - n
        · have heq : (⟨r.val - n, by omega⟩ : Fin n) = j := Fin.ext h.symm
          simp [h, heq]
        · have hne : (⟨r.val - n, by omega⟩ : Fin n) ≠ j := fun he => h (congrArg Fin.val he).symm
          simp [h, hne]
      have hb : (if (⟨n - 1, by omega⟩ : Fin n) = j then (1 : ℝ) else 0) =
          if j.val = n - 1 then 1 else 0 := by
        by_cases h : j.val = n - 1
        · have heq : (⟨n - 1, by omega⟩ : Fin n) = j := Fin.ext h.symm
          simp [h, heq]
        · have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun he => h (congrArg Fin.val he).symm
          simp [h, hne]
      rw [ha, hb]
      split_ifs <;> ring

/-- Normed `q × n` matrix space `Fin q → Fin n → ℝ` (inherits `Pi` norm automatically). -/
abbrev MatQN (q n : ℕ) := Fin q → Fin n → ℝ

/-- Normed second-derivative tensor space `Fin n → Fin q → Fin n → ℝ`. -/
abbrev MatQNN (q n : ℕ) := Fin n → MatQN q n

/-- Jacobian matrix of `f : R n → R q` at `x`. -/
private def jacMat {n q : ℕ} (f : R n → R q) (x : R n) : MatQN q n :=
  fun r j => fderiv ℝ f x (basisVector j) r

/-- Hessian tensor of `f : R n → R q` at `x`: `i ↦ r ↦ j ↦ D²f(x)(e_i, e_j)_r`. -/
private def hessMat {n q : ℕ} (f : R n → R q) (x : R n) : MatQNN q n :=
  fun i r j => iteratedFDeriv ℝ 2 f x ![basisVector i, basisVector j] r

private lemma norm_basisVector_le {n : ℕ} (j : Fin n) : ‖basisVector j‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simp only [basisVector, Pi.single_apply]
  split_ifs <;> norm_num

/-- The `a`-th maximal `n × n` minor (`a : Fin (q - n + 1)`) extending the top `n - 1` rows by
row `n - 1 + a`. -/
private def minorDet {n q : ℕ} (hnq : n ≤ q)
    (A : MatQN q n) (a : Fin (q - n + 1)) : ℝ :=
  (Matrix.of fun i j : Fin n =>
    A (if hi : i.val < n - 1 then ⟨i.val, by omega⟩ else ⟨n - 1 + a.val, by omega⟩) j).det

/-- The top `(n - 1) × (n - 1)` minor of a `q × n` matrix. -/
private def topDet {n q : ℕ} (hnq : n ≤ q) (A : MatQN q n) : ℝ :=
  (Matrix.of fun i j : Fin (n - 1) => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det

/-- Embedding `ι : R (q - n + 1) →L[ℝ] R n` sending `u 0 ↦ x_{n-1}` and `u a ↦ x_{a-1}` (`a ≥ 1`). -/
private def sliceEmb {n q : ℕ} (_hn : 1 ≤ n) (_hnq : n ≤ q) (_hq : q < 2 * n) :
    R (q - n + 1) →L[ℝ] R n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u j =>
        if hj : j.val = n - 1 then u ⟨0, by omega⟩
        else if hlt : j.val < q - n then u ⟨j.val + 1, by omega⟩
        else 0
      map_add' := fun u v => by
        funext j
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c u => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

private lemma sliceEmb_norm_le {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) (hq : q < 2 * n)
    (u : R (q - n + 1)) : ‖sliceEmb hn hnq hq u‖ ≤ ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro j
  change ‖if hj : j.val = n - 1 then u ⟨0, by omega⟩
        else if hlt : j.val < q - n then u ⟨j.val + 1, by omega⟩
        else 0‖ ≤ ‖u‖
  split_ifs
  · exact norm_le_pi_norm u _
  · exact norm_le_pi_norm u _
  · simp [norm_nonneg]

/-- Exact evaluation of `minorDet` and `topDet` on the generalized Whitney umbrella:
`topDet = 1`, `minorDet 0 = 2 * x_{n-1}`, and `minorDet a = x_{a-1}` (`a ≥ 1`) EVERYWHERE! -/
private lemma umbrella_minors {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) (hq : q < 2 * n) (x : R n) :
    topDet hnq (jacMat (umbrella hn hq) x) = 1 ∧
    ∀ a : Fin (q - n + 1),
      minorDet hnq (jacMat (umbrella hn hq) x) a =
        if ha : a.val = 0 then 2 * x ⟨n - 1, by omega⟩ else x ⟨a.val - 1, by omega⟩ := by
  have htop_eq : (Matrix.of fun i j : Fin (n - 1) =>
      jacMat (umbrella hn hq) x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) := by
    ext i j
    simp only [Matrix.of_apply, jacMat, umbrella_fderiv, Matrix.one_apply]
    have hi : i.val + 1 < n := by omega
    rw [dite_eq_left hi]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
      simp [hij, hne]
  have htop_det : topDet hnq (jacMat (umbrella hn hq) x) = 1 := by
    unfold topDet; rw [htop_eq, Matrix.det_one]
  refine ⟨htop_det, fun a => ?_⟩
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j =>
      jacMat (umbrella hn hq) x (if hi : i.val < n - 1 then ⟨i.val, by omega⟩ else ⟨n - 1 + a.val, by omega⟩) j
  have hcol : ∀ i : Fin n, i.val < n - 1 → M i ⟨n - 1, by omega⟩ = 0 := fun i hi => by
    simp only [M, Matrix.of_apply, hi, ↓reduceDIte, jacMat, umbrella_fderiv]
    have hi' : i.val + 1 < n := by omega
    have hne : n - 1 ≠ i.val := by omega
    simp [hi', hne]
  have hdet := det_eq_topLeft_mul_last hn M hcol
  have hM_top : (Matrix.of fun i j : Fin (n - 1) => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) =
      (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) := by
    ext i j
    simp only [M, Matrix.of_apply, i.isLt, ↓reduceDIte]
    exact congrFun (congrFun htop_eq i) j
  have hM_last : M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
      if ha : a.val = 0 then 2 * x ⟨n - 1, by omega⟩ else x ⟨a.val - 1, by omega⟩ := by
    simp only [M, Matrix.of_apply, lt_irrefl, ↓reduceDIte, jacMat, umbrella_fderiv]
    by_cases ha : a.val = 0
    · have h1 : ¬ (n - 1 + a.val + 1 < n) := by omega
      have h2 : n - 1 + a.val + 1 = n := by omega
      simp only [h1, ↓reduceDIte]
      simp only [h2, ↓reduceDIte]
      simp only [ha, ↓reduceDIte, ↓reduceIte]
    · have h1 : ¬ (n - 1 + a.val + 1 < n) := by omega
      have h2 : ¬ (n - 1 + a.val + 1 = n) := by omega
      have hne : n - 1 ≠ n - 1 + a.val - n := by omega
      have hsub : n - 1 + a.val - n = a.val - 1 := by omega
      simp only [h1, h2, hne, ↓reduceDIte, ↓reduceIte, zero_add, ha]
      congr 1; exact Fin.ext hsub
  change M.det = _
  rw [hdet, hM_top, Matrix.det_one, one_mul, hM_last]

private lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have hprod : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Smoothness of `minorDet` as a map `MatQN q n → ℝ`. -/
private lemma minorDet_contDiff {n q : ℕ} (hnq : n ≤ q) (a : Fin (q - n + 1)) :
    ContDiff ℝ ∞ (fun A : MatQN q n => minorDet hnq A a) := by
  unfold minorDet
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_finset_prod _ _ fun i _ => ?_
  exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp
    (contDiff_apply ℝ (fun _ : Fin q => Fin n → ℝ) _)

/-- Smoothness of `topDet` as a map `MatQN q n → ℝ`. -/
private lemma topDet_contDiff {n q : ℕ} (hnq : n ≤ q) :
    ContDiff ℝ ∞ (fun A : MatQN q n => topDet hnq A) := by
  unfold topDet
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_finset_prod _ _ fun i _ => ?_
  exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) _).comp
    (contDiff_apply ℝ (fun _ : Fin q => Fin n → ℝ) _)

/-- On `ℝⁿ`, no `GoodSet n U` exists when `1 ≤ n` and `q < 2 * n`: immersions are NOT
strong-Whitney dense in `C^∞(ℝⁿ, ℝ^q)` (in fact, fail on a `C²`-open neighborhood of the
generalized Whitney umbrella). -/
theorem not_goodSet_below_two_mul {n q : ℕ} (hn : 1 ≤ n) (hq : q < 2 * n) :
    ¬ ∃ U : Set (R n → R q), GoodSet n U := by
  rintro ⟨U, hU⟩
  have hchart_eq : ∀ c : Chart n (R n),
      c = ⟨OpenPartialHomeomorph.refl (R n), Set.mem_singleton _⟩ :=
    fun c => Subtype.ext (Set.mem_singleton_iff.mp c.property)
  let c₀ : Chart n (R n) := ⟨OpenPartialHomeomorph.refl (R n), Set.mem_singleton _⟩
  by_cases hnq : n ≤ q
  · -- Main regime `n ≤ q < 2 * n`: C²-stability of the generalized Whitney umbrella via Banach contraction!
    let k : ℕ := q - n + 1
    let f₀ : R n → R q := umbrella hn hq
    have hf₀_sm : SmoothMap n f₀ := by
      intro c; rw [hchart_eq c]
      exact (umbrella_smooth hn hq).contDiffOn
    -- Define the minor map `Ψ : MatQN q n → R k`.
    let Ψ : MatQN q n → R k := fun A a =>
      if a.val = 0 then (1 / 2 : ℝ) * minorDet hnq A a else minorDet hnq A a
    have hΨ_cd : ContDiff ℝ ∞ Ψ := by
      refine contDiff_pi.mpr fun a => ?_
      dsimp only [Ψ]
      split_ifs
      · exact contDiff_const.mul (minorDet_contDiff hnq a)
      · exact minorDet_contDiff hnq a
    -- Exact identity `Ψ (jacMat f₀ (sliceEmb u)) = u` for all `u : R k`!
    have hΨ_f0 (u : R k) : Ψ (jacMat f₀ (sliceEmb hn hnq hq u)) = u := by
      funext a
      dsimp only [Ψ]
      rw [(umbrella_minors hn hnq hq (sliceEmb hn hnq hq u)).2 a]
      by_cases ha : a.val = 0
      · simp only [ha, ↓reduceIte, ↓reduceDIte]
        have heq : sliceEmb hn hnq hq u ⟨n - 1, by omega⟩ = u ⟨0, by omega⟩ := by
          simp [sliceEmb]
        have ha0 : (⟨0, by omega⟩ : Fin k) = a := Fin.ext ha.symm
        rw [heq, ha0]
        ring
      · simp only [ha, ↓reduceIte, ↓reduceDIte]
        have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero ha
        have hlt : a.val - 1 < q - n := by omega
        have hne : a.val - 1 ≠ n - 1 := by omega
        have heq : sliceEmb hn hnq hq u ⟨a.val - 1, by omega⟩ = u ⟨a.val - 1 + 1, by omega⟩ := by
          simp [sliceEmb, hne, hlt]
        rw [heq]
        congr 1; exact Fin.ext (by change a.val - 1 + 1 = a.val; omega)
    -- Linear map `hessLinCLM : MatQNN q n →L[ℝ] (R k →L[ℝ] MatQN q n)` contracting `sliceEmb` into `B`.
    let hessLin (B : MatQNN q n) : R k →L[ℝ] MatQN q n :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v r j => ∑ i : Fin n, sliceEmb hn hnq hq v i * B i r j
          map_add' := fun v w => by
            funext r j
            simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            funext r j
            simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
              ← Finset.mul_sum] }
    let hessLinCLM : MatQNN q n →L[ℝ] (R k →L[ℝ] MatQN q n) :=
      LinearMap.toContinuousLinearMap
        { toFun := hessLin
          map_add' := fun B₁ B₂ => by
            ext v r j
            change (∑ i : Fin n, sliceEmb hn hnq hq v i * (B₁ i r j + B₂ i r j)) =
              (∑ i : Fin n, sliceEmb hn hnq hq v i * B₁ i r j) +
              (∑ i : Fin n, sliceEmb hn hnq hq v i * B₂ i r j)
            simp_rw [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c B => by
            ext v r j
            change (∑ i : Fin n, sliceEmb hn hnq hq v i * (c * B i r j)) =
              c * ∑ i : Fin n, sliceEmb hn hnq hq v i * B i r j
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
    -- Compactness of `closedBall (0 : R n) 1` on pure coordinate tensors `MatQN q n × MatQNN q n`.
    have hcomp_B : IsCompact (closedBall (0 : R n) 1) := isCompact_closedBall 0 1
    let P_op : MatQN q n × MatQNN q n → (R k →L[ℝ] R k) := fun p =>
      (fderiv ℝ Ψ p.1).comp (hessLinCLM p.2)
    have hP_cont : Continuous P_op :=
      ((hΨ_cd.continuous_fderiv (by simp)).comp continuous_fst).clm_comp
        (hessLinCLM.continuous.comp continuous_snd)
    let basePt : R n → MatQN q n × MatQNN q n := fun x => (jacMat f₀ x, hessMat f₀ x)
    have hbase_cont : Continuous basePt := by
      have hjac_cont : Continuous (jacMat f₀) :=
        continuous_pi fun r => continuous_pi fun j =>
          (continuous_apply r).comp
            ((ContinuousLinearMap.apply ℝ (R q) (basisVector j)).continuous.comp
              ((umbrella_smooth hn hq).continuous_fderiv (by simp)))
      have hhess_cont : Continuous (hessMat f₀) :=
        continuous_pi fun i => continuous_pi fun r => continuous_pi fun j =>
          (continuous_apply r).comp
            ((continuous_eval_const ![basisVector i, basisVector j]).comp
              ((umbrella_smooth hn hq).continuous_iteratedFDeriv (m := 2) (by simp)))
      exact hjac_cont.prodMk hhess_cont
    have htop_cont : Continuous (fun p : MatQN q n × MatQNN q n => topDet hnq p.1) :=
      (topDet_contDiff hnq).continuous.comp continuous_fst
    have hΨ_cont : Continuous (fun p : MatQN q n × MatQNN q n => Ψ p.1) :=
      hΨ_cd.continuous.comp continuous_fst
    -- Use compactness of `closedBall 0 1` to find a single `η > 0` controlling `topDet`, `Ψ`, and `P_op`.
    have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ closedBall (0 : R n) 1,
        ∀ p : MatQN q n × MatQNN q n,
          ‖p.1 - (basePt x).1‖ < η → ‖p.2 - (basePt x).2‖ < η →
          |topDet hnq p.1 - topDet hnq (basePt x).1| < 1 / 2 ∧
          ‖Ψ p.1 - Ψ (basePt x).1‖ < 1 / 4 ∧
          ‖P_op p - P_op (basePt x)‖ < 1 / 4 := by
      have hloc (x : R n) : ∃ r : ℝ, 0 < r ∧ ∀ p : MatQN q n × MatQNN q n,
          ‖p.1 - (basePt x).1‖ < 2 * r → ‖p.2 - (basePt x).2‖ < 2 * r →
          |topDet hnq p.1 - topDet hnq (basePt x).1| < 1 / 4 ∧
          ‖Ψ p.1 - Ψ (basePt x).1‖ < 1 / 8 ∧
          ‖P_op p - P_op (basePt x)‖ < 1 / 8 := by
        have hS_open : IsOpen {p : MatQN q n × MatQNN q n |
            |topDet hnq p.1 - topDet hnq (basePt x).1| < 1 / 4 ∧
            ‖Ψ p.1 - Ψ (basePt x).1‖ < 1 / 8 ∧
            ‖P_op p - P_op (basePt x)‖ < 1 / 8} :=
          (isOpen_lt (htop_cont.sub continuous_const).abs continuous_const).inter
            ((isOpen_lt (hΨ_cont.sub continuous_const).norm continuous_const).inter
             (isOpen_lt (hP_cont.sub continuous_const).norm continuous_const))
        have hS_mem : basePt x ∈ {p : MatQN q n × MatQNN q n |
            |topDet hnq p.1 - topDet hnq (basePt x).1| < 1 / 4 ∧
            ‖Ψ p.1 - Ψ (basePt x).1‖ < 1 / 8 ∧
            ‖P_op p - P_op (basePt x)‖ < 1 / 8} :=
          ⟨by rw [sub_self, abs_zero]; norm_num,
           by rw [sub_self, norm_zero]; norm_num,
           by rw [sub_self, norm_zero]; norm_num⟩
        obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ :=
          mem_nhds_prod_iff.mp (hS_open.mem_nhds hS_mem)
        obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.mp hU₁
        obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.mem_nhds_iff.mp hU₂
        refine ⟨min δ₁ δ₂ / 2, by positivity, fun p hp1 hp2 => hsub ⟨?_, ?_⟩⟩
        · exact hB₁ (by rw [mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hp1 (by linarith [min_le_left δ₁ δ₂]))
        · exact hB₂ (by rw [mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hp2 (by linarith [min_le_right δ₁ δ₂]))
      choose rx hrx_pos hrx using hloc
      have hopen (x : R n) : IsOpen {y : R n |
          ‖(basePt y).1 - (basePt x).1‖ < rx x ∧ ‖(basePt y).2 - (basePt x).2‖ < rx x} :=
        (isOpen_lt ((continuous_fst.comp hbase_cont).sub continuous_const).norm continuous_const).inter
          (isOpen_lt ((continuous_snd.comp hbase_cont).sub continuous_const).norm continuous_const)
      have hcov : closedBall (0 : R n) 1 ⊆ ⋃ x : R n, {y : R n |
          ‖(basePt y).1 - (basePt x).1‖ < rx x ∧ ‖(basePt y).2 - (basePt x).2‖ < rx x} :=
        fun x _ => mem_iUnion.mpr ⟨x, by simp [hrx_pos x]⟩
      obtain ⟨s, hs⟩ := hcomp_B.elim_finite_subcover _ hopen hcov
      let η : ℝ := s.toList.foldr (fun x acc => min (rx x) acc) 1
      have hη_pos : 0 < η := by
        have : ∀ l : List (R n), 0 < l.foldr (fun x acc => min (rx x) acc) 1 := fun l => by
          induction l with
          | nil => exact one_pos
          | cons a as ih => exact lt_min (hrx_pos a) ih
        exact this _
      have hη_le : ∀ x ∈ s, η ≤ rx x := by
        intro x hx
        have : ∀ l : List (R n), x ∈ l → l.foldr (fun y acc => min (rx y) acc) 1 ≤ rx x := fun l hl => by
          induction l with
          | nil => cases hl
          | cons a as ih =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hl with rfl | hmem
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (ih hmem)
        exact this s.toList (Finset.mem_toList.mpr hx)
      refine ⟨η, hη_pos, fun x hx p hp1 hp2 => ?_⟩
      obtain ⟨x₀, hx₀s, hx₀1, hx₀2⟩ := mem_iUnion₂.mp (hs hx)
      have hle := hη_le x₀ hx₀s
      have hp1' : ‖p.1 - (basePt x₀).1‖ < 2 * rx x₀ := by
        calc ‖p.1 - (basePt x₀).1‖ = ‖(p.1 - (basePt x).1) + ((basePt x).1 - (basePt x₀).1)‖ := by abel_nf
          _ ≤ ‖p.1 - (basePt x).1‖ + ‖(basePt x).1 - (basePt x₀).1‖ := norm_add_le _ _
          _ < η + rx x₀ := add_lt_add hp1 hx₀1
          _ ≤ 2 * rx x₀ := by linarith
      have hp2' : ‖p.2 - (basePt x₀).2‖ < 2 * rx x₀ := by
        calc ‖p.2 - (basePt x₀).2‖ = ‖(p.2 - (basePt x).2) + ((basePt x).2 - (basePt x₀).2)‖ := by abel_nf
          _ ≤ ‖p.2 - (basePt x).2‖ + ‖(basePt x).2 - (basePt x₀).2‖ := norm_add_le _ _
          _ < η + rx x₀ := add_lt_add hp2 hx₀2
          _ ≤ 2 * rx x₀ := by linarith
      have hx_b := hrx x₀ (basePt x) (by linarith [hrx_pos x₀]) (by linarith [hrx_pos x₀])
      have hp_b := hrx x₀ p hp1' hp2'
      refine ⟨?_, ?_, ?_⟩
      · calc |topDet hnq p.1 - topDet hnq (basePt x).1|
            = |(topDet hnq p.1 - topDet hnq (basePt x₀).1) -
               (topDet hnq (basePt x).1 - topDet hnq (basePt x₀).1)| := by ring_nf
          _ ≤ |topDet hnq p.1 - topDet hnq (basePt x₀).1| +
              |topDet hnq (basePt x).1 - topDet hnq (basePt x₀).1| := abs_sub _ _
          _ < 1 / 4 + 1 / 4 := add_lt_add hp_b.1 hx_b.1
          _ = 1 / 2 := by norm_num
      · calc ‖Ψ p.1 - Ψ (basePt x).1‖
            = ‖(Ψ p.1 - Ψ (basePt x₀).1) -
               (Ψ (basePt x).1 - Ψ (basePt x₀).1)‖ := by abel_nf
          _ ≤ ‖Ψ p.1 - Ψ (basePt x₀).1‖ +
              ‖Ψ (basePt x).1 - Ψ (basePt x₀).1‖ := norm_sub_le _ _
          _ < 1 / 8 + 1 / 8 := add_lt_add hp_b.2.1 hx_b.2.1
          _ = 1 / 4 := by norm_num
      · calc ‖P_op p - P_op (basePt x)‖
            = ‖(P_op p - P_op (basePt x₀)) - (P_op (basePt x) - P_op (basePt x₀))‖ := by abel_nf
          _ ≤ ‖P_op p - P_op (basePt x₀)‖ + ‖P_op (basePt x) - P_op (basePt x₀)‖ := norm_sub_le _ _
          _ < 1 / 8 + 1 / 8 := add_lt_add hp_b.2.2 hx_b.2.2
          _ = 1 / 4 := by norm_num
    obtain ⟨η, hη_pos, hη⟩ := hη_ex
    -- Build a 2nd-order `Window n (R n)` enforcing `‖jet 2 f₀ x - jet 2 f x‖ < η` on `closedBall 0 1`!
    let w : Window n (R n) :=
      { order := 2
        chart := fun _ => c₀
        K := fun i => if i = 0 then closedBall (0 : R n) 1 else ∅
        compact := fun i => by split_ifs; exact isCompact_closedBall 0 1; exact isCompact_empty
        inside := fun i => by split_ifs <;> simp [c₀]
        localFinite := fun x => ⟨univ, univ_mem, (Set.finite_singleton 0).subset fun i hi => by
          by_contra hne
          obtain ⟨y, hy, _⟩ := hi
          simp [Set.mem_singleton_iff] at hne
          simp [hne] at hy⟩
        eps := fun _ => η
        pos := fun _ => hη_pos }
    obtain ⟨f, hfU, hclose⟩ := hU.2.2 f₀ hf₀_sm w
    have hf_imm : Immersion n f := hU.1 f hfU
    have hf_cd : ContDiff ℝ ∞ f := by
      have h := hf_imm.1 c₀
      simpa [localMap, c₀, contDiffOn_univ] using h
    -- Relate `jet 2` closeness directly to `‖jacMat f x - jacMat f₀ x‖ < η` and `‖hessMat f x - hessMat f₀ x‖ < η`!
    have hjet_dist : ∀ x ∈ closedBall (0 : R n) 1,
        ‖jacMat f x - (basePt x).1‖ < η ∧ ‖hessMat f x - (basePt x).2‖ < η := by
      intro x hx
      have hcl : ‖jet 2 f₀ x - jet 2 f x‖ < η := by
        have h := hclose 0 x (by simpa [w] using hx)
        simpa [w, c₀, localMap] using h
      have h1 : ‖iteratedFDeriv ℝ 1 f₀ x - iteratedFDeriv ℝ 1 f x‖ < η := by
        have h := (pi_norm_lt_iff hη_pos).mp hcl (1 : Fin 3)
        simpa [jet] using h
      have h2 : ‖iteratedFDeriv ℝ 2 f₀ x - iteratedFDeriv ℝ 2 f x‖ < η := by
        have h := (pi_norm_lt_iff hη_pos).mp hcl (2 : Fin 3)
        simpa [jet] using h
      refine ⟨?_, ?_⟩
      · rw [pi_norm_lt_iff hη_pos]; intro r
        rw [pi_norm_lt_iff hη_pos]; intro j
        have heq : jacMat f x r j - jacMat f₀ x r j =
            -((iteratedFDeriv ℝ 1 f₀ x - iteratedFDeriv ℝ 1 f x) ![basisVector j] r) := by
          simp only [jacMat, sub_apply, iteratedFDeriv_one_apply,
            Matrix.cons_val_zero, Pi.sub_apply]
          ring
        change ‖jacMat f x r j - jacMat f₀ x r j‖ < η
        rw [heq, norm_neg]
        calc ‖(iteratedFDeriv ℝ 1 f₀ x - iteratedFDeriv ℝ 1 f x) ![basisVector j] r‖
            ≤ ‖(iteratedFDeriv ℝ 1 f₀ x - iteratedFDeriv ℝ 1 f x) ![basisVector j]‖ :=
              norm_le_pi_norm _ r
          _ ≤ ‖iteratedFDeriv ℝ 1 f₀ x - iteratedFDeriv ℝ 1 f x‖ *
              ∏ a : Fin 1, ‖(![basisVector j] : Fin 1 → R n) a‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ ‖iteratedFDeriv ℝ 1 f₀ x - iteratedFDeriv ℝ 1 f x‖ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              simp [norm_basisVector_le]
          _ = ‖iteratedFDeriv ℝ 1 f₀ x - iteratedFDeriv ℝ 1 f x‖ := mul_one _
          _ < η := h1
      · rw [pi_norm_lt_iff hη_pos]; intro i
        rw [pi_norm_lt_iff hη_pos]; intro r
        rw [pi_norm_lt_iff hη_pos]; intro j
        have heq : hessMat f x i r j - hessMat f₀ x i r j =
            -((iteratedFDeriv ℝ 2 f₀ x - iteratedFDeriv ℝ 2 f x) ![basisVector i, basisVector j] r) := by
          simp only [hessMat, sub_apply, Pi.sub_apply]
          ring
        change ‖hessMat f x i r j - hessMat f₀ x i r j‖ < η
        rw [heq, norm_neg]
        calc ‖(iteratedFDeriv ℝ 2 f₀ x - iteratedFDeriv ℝ 2 f x) ![basisVector i, basisVector j] r‖
            ≤ ‖(iteratedFDeriv ℝ 2 f₀ x - iteratedFDeriv ℝ 2 f x) ![basisVector i, basisVector j]‖ :=
              norm_le_pi_norm _ r
          _ ≤ ‖iteratedFDeriv ℝ 2 f₀ x - iteratedFDeriv ℝ 2 f x‖ *
              ∏ a : Fin 2, ‖(![basisVector i, basisVector j] : Fin 2 → R n) a‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ ‖iteratedFDeriv ℝ 2 f₀ x - iteratedFDeriv ℝ 2 f x‖ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              rw [Fin.prod_univ_two]
              have hi := norm_basisVector_le i
              have hj := norm_basisVector_le j
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              nlinarith [norm_nonneg (basisVector i), norm_nonneg (basisVector j)]
          _ = ‖iteratedFDeriv ℝ 2 f₀ x - iteratedFDeriv ℝ 2 f x‖ := mul_one _
          _ < η := h2
    -- Derivative of `w ↦ Ψ (jacMat h (sliceEmb w))` for any smooth `h : R n → R q` is `P_op (jacMat h x, hessMat h x)`!
    have hhas_Psi (h : R n → R q) (hh : ContDiff ℝ ∞ h) (u : R k) :
        HasFDerivAt (fun w : R k => Ψ (jacMat h (sliceEmb hn hnq hq w)))
          (P_op (jacMat h (sliceEmb hn hnq hq u), hessMat h (sliceEmb hn hnq hq u))) u := by
      let x := sliceEmb hn hnq hq u
      have hfd_fd : HasFDerivAt (fun w : R k => fderiv ℝ h (sliceEmb hn hnq hq w))
          ((fderiv ℝ (fderiv ℝ h) x).comp (sliceEmb hn hnq hq)) u :=
        ((hh.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable
          (by norm_num) x).hasFDerivAt.comp u (sliceEmb hn hnq hq).hasFDerivAt
      have hjac_fd : HasFDerivAt (fun w : R k => jacMat h (sliceEmb hn hnq hq w))
          (hessLinCLM (hessMat h x)) u := by
        have hpi : HasFDerivAt (fun w : R k => jacMat h (sliceEmb hn hnq hq w))
            (ContinuousLinearMap.pi fun r => ContinuousLinearMap.pi fun j =>
              (ContinuousLinearMap.proj j).comp
                ((ContinuousLinearMap.proj r).comp (hessLinCLM (hessMat h x)))) u := by
          refine hasFDerivAt_pi.mpr fun r => hasFDerivAt_pi.mpr fun j => ?_
          let eval_rj : (R n →L[ℝ] R q) →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.apply ℝ (R q) (basisVector j))
          have hcomp := eval_rj.hasFDerivAt.comp u hfd_fd
          have hlin_eq : eval_rj.comp ((fderiv ℝ (fderiv ℝ h) x).comp (sliceEmb hn hnq hq)) =
              (ContinuousLinearMap.proj j).comp
                ((ContinuousLinearMap.proj r).comp (hessLinCLM (hessMat h x))) := by
            ext v
            change eval_rj (fderiv ℝ (fderiv ℝ h) x (sliceEmb hn hnq hq v)) =
              ∑ i : Fin n, sliceEmb hn hnq hq v i * hessMat h x i r j
            have hdecomp : sliceEmb hn hnq hq v = ∑ i : Fin n, (sliceEmb hn hnq hq v i) • basisVector i := by
              funext a
              simp [Finset.sum_apply, basisVector, Pi.single_apply]
            conv_lhs => rw [hdecomp]
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, map_smul, smul_eq_mul]
            congr 1
            exact (congrFun (iteratedFDeriv_two_apply h x ![basisVector i, basisVector j]) r).symm
          rwa [hlin_eq] at hcomp
        have heq_pi : (ContinuousLinearMap.pi fun r => ContinuousLinearMap.pi fun j =>
            (ContinuousLinearMap.proj j).comp
              ((ContinuousLinearMap.proj r).comp (hessLinCLM (hessMat h x)))) =
            hessLinCLM (hessMat h x) := by
          ext v r j; rfl
        rwa [heq_pi] at hpi
      exact (hΨ_cd.differentiable (by simp) (jacMat h x)).hasFDerivAt.comp u hjac_fd
    -- Apply Banach contraction to `T u := u - Ψ (jacMat f (sliceEmb u))` on `closedBall (0 : R k) 1`!
    let g_slice : R k → R k := fun u => Ψ (jacMat f (sliceEmb hn hnq hq u))
    let T : R k → R k := fun u => u - g_slice u
    have hP_f0 (u : R k) : P_op (basePt (sliceEmb hn hnq hq u)) = ContinuousLinearMap.id ℝ (R k) := by
      have hhas := hhas_Psi f₀ (umbrella_smooth hn hq) u
      have hid : HasFDerivAt (fun w : R k => Ψ (jacMat f₀ (sliceEmb hn hnq hq w)))
          (ContinuousLinearMap.id ℝ (R k)) u := by
        have heq : (fun w : R k => Ψ (jacMat f₀ (sliceEmb hn hnq hq w))) = id := funext hΨ_f0
        rw [heq]; exact hasFDerivAt_id u
      exact hhas.unique hid
    have hT_deriv (u : R k) (hu : u ∈ closedBall (0 : R k) 1) :
        HasFDerivAt T (ContinuousLinearMap.id ℝ (R k) -
          P_op (jacMat f (sliceEmb hn hnq hq u), hessMat f (sliceEmb hn hnq hq u))) u ∧
        ‖ContinuousLinearMap.id ℝ (R k) -
          P_op (jacMat f (sliceEmb hn hnq hq u), hessMat f (sliceEmb hn hnq hq u))‖ ≤ 1 / 4 := by
      have hx : sliceEmb hn hnq hq u ∈ closedBall (0 : R n) 1 := by
        rw [mem_closedBall_zero_iff] at hu ⊢
        exact (sliceEmb_norm_le hn hnq hq u).trans hu
      refine ⟨(hasFDerivAt_id u).sub (hhas_Psi f hf_cd u), ?_⟩
      rw [← hP_f0 u, norm_sub_rev]
      let x := sliceEmb hn hnq hq u
      have hjd := hjet_dist x hx
      exact (hη x hx (jacMat f x, hessMat f x) hjd.1 hjd.2).2.2.le
    have hT_lip : LipschitzOnWith (1 / 4 : NNReal) T (closedBall (0 : R k) 1) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun u hu => (hT_deriv u hu).1.hasFDerivWithinAt) (fun u hu => ?_)
        (convex_closedBall (0 : R k) 1)
      have hle := (hT_deriv u hu).2
      rw [← NNReal.coe_le_coe]
      simpa using hle
    have hT0_norm : ‖T 0‖ < 1 / 4 := by
      have h0_in : (0 : R n) ∈ closedBall (0 : R n) 1 := mem_closedBall_self zero_le_one
      have hs0 : sliceEmb hn hnq hq 0 = 0 := map_zero _
      have hΨ0 : Ψ (jacMat f₀ 0) = 0 := by rw [← hs0, hΨ_f0 0]
      have hTeq : T 0 = -(Ψ (jacMat f 0) - Ψ (jacMat f₀ 0)) := by
        simp only [T, g_slice, hs0, hΨ0, sub_zero, zero_sub]
      rw [hTeq, norm_neg]
      have hjd := hjet_dist 0 h0_in
      exact (hη 0 h0_in (jacMat f 0, hessMat f 0) hjd.1 hjd.2).2.1
    -- Restrict `T` to the complete nonempty closed ball `B := closedBall (0 : R k) 1`.
    have hT_maps : MapsTo T (closedBall (0 : R k) 1) (closedBall (0 : R k) 1) := by
      intro u hu
      have hlip := hT_lip.dist_le_mul u hu 0 (mem_closedBall_self zero_le_one)
      rw [mem_closedBall_zero_iff] at hu ⊢
      rw [dist_eq_norm, dist_zero_right] at hlip
      have htri : ‖T u‖ ≤ ‖T u - T 0‖ + ‖T 0‖ := by
        have := norm_add_le (T u - T 0) (T 0); rwa [sub_add_cancel] at this
      have h14 : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
      rw [h14] at hlip
      linarith
    let TB : closedBall (0 : R k) 1 → closedBall (0 : R k) 1 := fun u => ⟨T u.val, hT_maps u.property⟩
    have hcontr : ContractingWith (1 / 4 : NNReal) TB := by
      refine ⟨by norm_num, ?_⟩
      intro u v
      exact hT_lip u.property v.property
    have : CompleteSpace (closedBall (0 : R k) 1) := (isClosed_closedBall).completeSpace_coe
    let uStar : closedBall (0 : R k) 1 := hcontr.fixedPoint TB
    have hfix : T uStar.val = uStar.val := congrArg Subtype.val (hcontr.fixedPoint_isFixedPt)
    have hg_zero : g_slice uStar.val = 0 := by
      have : uStar.val - g_slice uStar.val = uStar.val := hfix
      have hsub := congrArg (fun z => uStar.val - z) this
      simpa using hsub
    -- At `x* = sliceEmb u*`, `topDet ≠ 0` and ALL `k` minors vanish!
    let xStar : R n := sliceEmb hn hnq hq uStar.val
    have hxStar_in : xStar ∈ closedBall (0 : R n) 1 := by
      rw [mem_closedBall_zero_iff]
      exact (sliceEmb_norm_le hn hnq hq uStar.val).trans (mem_closedBall_zero_iff.mp uStar.property)
    have htop_ne : topDet hnq (jacMat f xStar) ≠ 0 := by
      have hbase1 : topDet hnq (basePt xStar).1 = 1 := (umbrella_minors hn hnq hq xStar).1
      have hjd := hjet_dist xStar hxStar_in
      have hdiff := (hη xStar hxStar_in (jacMat f xStar, hessMat f xStar) hjd.1 hjd.2).1
      rw [hbase1] at hdiff
      intro h0
      rw [h0] at hdiff
      norm_num at hdiff
    have hmin_zero : ∀ r : Fin q, n - 1 ≤ r.val →
        (Matrix.of fun i j : Fin n =>
          jacMat f xStar (if hi : i.val < n - 1 then ⟨i.val, by omega⟩ else r) j).det = 0 := by
      intro r hr
      let a : Fin k := ⟨r.val - (n - 1), by omega⟩
      have hr_eq : (⟨n - 1 + a.val, by omega⟩ : Fin q) = r := Fin.ext (by dsimp only [a]; omega)
      have hga : Ψ (jacMat f xStar) a = 0 := congrFun hg_zero a
      have hma : minorDet hnq (jacMat f xStar) a = 0 := by
        dsimp only [Ψ] at hga
        split_ifs at hga
        · linarith
        · exact hga
      simpa only [minorDet, hr_eq] using hma
    obtain ⟨v, hv_ne, hAv⟩ := exists_ker_of_minors_zero hn hnq (Matrix.of (jacMat f xStar)) htop_ne hmin_zero
    have hfd_zero : fderiv ℝ f xStar v = 0 := by
      funext r
      have hdecomp : v = ∑ j : Fin n, v j • basisVector j := by
        funext i
        simp [Finset.sum_apply, basisVector, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_sum, Finset.sum_apply]
      have hsum : ∑ j : Fin n, (fderiv ℝ f xStar (v j • basisVector j)) r =
          (Matrix.of (jacMat f xStar) *ᵥ v) r := by
        change _ = ∑ j : Fin n, fderiv ℝ f xStar (basisVector j) r * v j
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hsum, hAv]
    have hinj := hf_imm.2 c₀ xStar trivial
    change Function.Injective (fderiv ℝ f xStar) at hinj
    exact hv_ne (hinj (by rw [hfd_zero, map_zero]))
  · -- Degenerate regime `q < n`: no linear injection `R n → R q` exists at all!
    push Not at hnq
    let w : Window n (R n) :=
      { order := 0
        chart := fun _ => c₀
        K := fun _ => ∅
        compact := fun _ => isCompact_empty
        inside := fun _ => empty_subset _
        localFinite := fun _ => ⟨univ, univ_mem, by simp⟩
        eps := fun _ => 1
        pos := fun _ => one_pos }
    have hzero_sm : SmoothMap n (fun _ : R n => (0 : R q)) := fun c => by
      rw [hchart_eq c]; exact contDiffOn_const
    obtain ⟨f, hfU, _⟩ := hU.2.2 (fun _ => 0) hzero_sm w
    have hinj := (hU.1 f hfU).2 c₀ 0 trivial
    have hle := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ (localMap f c₀) 0).toLinearMap) hinj
    rw [finrank_pi, finrank_pi, Fintype.card_fin, Fintype.card_fin] at hle
    omega

/-- **Complete exact universal biconditional for Whitney `GoodSet` conformal inversion & openness**:
for ALL `n ≥ 1` and ALL `q : ℕ`, full `GoodSet` conformal inversion and smooth local conformal
openness hold across all smooth `n`-manifolds **if and only if** `slots n ≤ q ∧ 2 * n ≤ q`. -/
theorem conformal_goodSet_iff {n q : ℕ} (hn : 1 ≤ n) :
    (∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
      ∃ U : Set (M → R q),
        GoodSet n U ∧ ConformalInfinitesimal n U ∧ ConformalLocallyOpen n U) ↔
    slots n ≤ q ∧ 2 * n ≤ q := by
  constructor
  · intro hall
    obtain ⟨U, hU, hinf, _⟩ := hall (R n)
    have h2n : 2 * n ≤ q := by
      by_contra hlt
      exact not_goodSet_below_two_mul hn (Nat.lt_of_not_ge hlt) ⟨U, hU⟩
    -- Obtain `U.Nonempty` from `GoodSet` density around `0`, then apply `conformal_sharp_nonempty`.
    let c₀ : Chart n (R n) := ⟨OpenPartialHomeomorph.refl (R n), Set.mem_singleton _⟩
    let w : Window n (R n) :=
      { order := 0
        chart := fun _ => c₀
        K := fun _ => ∅
        compact := fun _ => isCompact_empty
        inside := fun _ => empty_subset _
        localFinite := fun _ => ⟨univ, univ_mem, by simp⟩
        eps := fun _ => 1
        pos := fun _ => one_pos }
    have hzero_sm : SmoothMap n (fun _ : R n => (0 : R q)) := fun c => by
      have hc : c = c₀ := Subtype.ext (Set.mem_singleton_iff.mp c.property)
      rw [hc]; exact contDiffOn_const
    obtain ⟨Y, hYU, _⟩ := hU.2.2 (fun _ => 0) hzero_sm w
    have hsn : slots n ≤ q :=
      (conformal_sharp_nonempty hn).mp ⟨U, ⟨Y, hYU⟩, fun Z hZ => (hU.1 Z hZ).1, hinf⟩
    exact ⟨hsn, h2n⟩
  · rintro ⟨hsn, h2n⟩ M _ _ _ _ _ _
    exact conformal_goodSet_of_two_mul_le hn hsn h2n M

end Umbrella

end Gromov.LocalDecomp.ConfGoodSetSharp
end
