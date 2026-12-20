module

public import gromov.local_decomp.spacetime_germ.statement
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
Exact smoothness, 7-step null-cone isometry, coordinate permutation to Lean's time-last
signature `(3,1) → (10,1)`, polymorphic polynomial representation `mapStep7Poly` over any
commutative ring with `2⁻¹` and `6⁻¹`, and vanishing Christoffel symbols along `mapStep7`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Metric Set Topology Gromov.Targets Gromov.Nash Gromov.LocalDecomp

namespace Gromov.LocalDecomp.SpacetimeGerm

/-! ### 1. Null-Step Smoothness and Exact Minkowski Isometry -/

lemma timeFirstSign_sq (m : ℕ) (r : Fin (m + 1)) :
    timeFirstSign m r * timeFirstSign m r = 1 := by
  unfold timeFirstSign
  split_ifs <;> norm_num

lemma timeFirstInner_sharp_left {m : ℕ} (l v : R (m + 1)) :
    timeFirstInner (timeFirstSharp l) v = covEval l v := by
  unfold timeFirstInner timeFirstSharp covEval
  refine Finset.sum_congr rfl fun r _ => ?_
  have hs := timeFirstSign_sq m r
  calc
    timeFirstSign m r * (timeFirstSign m r * l r) * v r
      = (timeFirstSign m r * timeFirstSign m r) * (l r * v r) := by ring
    _ = l r * v r := by rw [hs, one_mul]

lemma timeFirstInner_sharp_right {m : ℕ} (v l : R (m + 1)) :
    timeFirstInner v (timeFirstSharp l) = covEval l v := by
  unfold timeFirstInner timeFirstSharp covEval
  refine Finset.sum_congr rfl fun r _ => ?_
  have hs := timeFirstSign_sq m r
  calc
    timeFirstSign m r * v r * (timeFirstSign m r * l r)
      = (timeFirstSign m r * timeFirstSign m r) * (l r * v r) := by ring
    _ = l r * v r := by rw [hs, one_mul]

lemma timeFirstInner_snoc {m : ℕ} (u v : R (m + 1)) (a b : ℝ) :
    timeFirstInner (Fin.snoc u a) (Fin.snoc v b) = timeFirstInner u v + a * b := by
  unfold timeFirstInner
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Fin.snoc_castSucc, timeFirstSign, Fin.val_castSucc]
  · simp only [Fin.snoc_last, timeFirstSign, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte, one_mul]

lemma contDiff_covEval {m : ℕ} (l : R m) :
    ContDiff ℝ ∞ (fun X : R m => covEval l X) := by
  unfold covEval
  refine ContDiff.sum fun r _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin m => ℝ) r)

lemma contDiff_nullStep {m : ℕ} (l : R (m + 1)) :
    ContDiff ℝ ∞ (nullStep l) := by
  rw [contDiff_pi]
  intro r
  refine Fin.lastCases ?_ ?_ r
  · simp only [nullStep, Fin.snoc_last]
    exact ((contDiff_covEval l).pow 2).div_const 2
  · intro i
    simp only [nullStep, Fin.snoc_castSucc]
    exact (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) i).sub
      ((((contDiff_covEval l).pow 3).div_const 6).mul contDiff_const)

lemma hasFDerivAt_covEval_comp {n m : ℕ} (l : R m) {X : R n → R m} {x : R n}
    (hX : DifferentiableAt ℝ X x) (v : R n) :
    fderiv ℝ (fun y => covEval l (X y)) x v = covEval l (fderiv ℝ X x v) := by
  have h1 : HasFDerivAt (fun y => ∑ r : Fin m, l r * X y r)
      (∑ r : Fin m, l r • ((ContinuousLinearMap.proj r : R m →L[ℝ] ℝ).comp (fderiv ℝ X x))) x := by
    refine HasFDerivAt.fun_sum fun r _ => ?_
    exact ((ContinuousLinearMap.proj r : R m →L[ℝ] ℝ).hasFDerivAt.comp x hX.hasFDerivAt).const_mul (l r)
  have hf := h1.fderiv
  change fderiv ℝ (fun y => ∑ r : Fin m, l r * X y r) x v = _
  rw [hf]
  simp [covEval]

lemma fderiv_nullStep_comp {n m : ℕ} (l : R (m + 1)) {X : R n → R (m + 1)} {x : R n}
    (hX : DifferentiableAt ℝ X x) (v : R n) :
    fderiv ℝ (fun y => nullStep l (X y)) x v =
      Fin.snoc
        (fun r => fderiv ℝ X x v r -
          (covEval l (X x) ^ 2 / 2) * covEval l (fderiv ℝ X x v) * timeFirstSharp l r)
        (covEval l (X x) * covEval l (fderiv ℝ X x v)) := by
  let z : R n → ℝ := fun y => covEval l (X y)
  have hz_diff : DifferentiableAt ℝ z x :=
    ((contDiff_covEval l).contDiffAt.differentiableAt (by simp)).comp x hX
  have hz_fd : fderiv ℝ z x v = covEval l (fderiv ℝ X x v) :=
    hasFDerivAt_covEval_comp l hX v
  have hY_diff : DifferentiableAt ℝ (fun y => nullStep l (X y)) x :=
    ((contDiff_nullStep l).contDiffAt.differentiableAt (by simp)).comp x hX
  funext r
  have hproj : fderiv ℝ (fun y => nullStep l (X y)) x v r =
      fderiv ℝ (fun y => nullStep l (X y) r) x v := by
    have hcomp := ((ContinuousLinearMap.proj r : R (m + 2) →L[ℝ] ℝ).hasFDerivAt.comp x
      hY_diff.hasFDerivAt).fderiv
    exact congrArg (fun L : R n →L[ℝ] ℝ => L v) hcomp.symm
  rw [hproj]
  refine Fin.lastCases ?_ ?_ r
  · simp only [nullStep, Fin.snoc_last]
    have hpow : HasFDerivAt (fun y => z y ^ 2 / 2) (z x • fderiv ℝ z x) x := by
      have h1 := (hz_diff.hasFDerivAt.pow 2).mul_const (2⁻¹ : ℝ)
      have heq : (fun y => z y ^ 2 / 2) = fun y => z y ^ 2 * 2⁻¹ := by
        funext y; exact div_eq_mul_inv _ _
      rw [heq]
      convert h1 using 1
      ext w
      simp [nsmul_eq_mul]; ring
    rw [hpow.fderiv]
    change z x * fderiv ℝ z x v = _
    rw [hz_fd]
  · intro i
    simp only [nullStep, Fin.snoc_castSucc]
    have hXi : HasFDerivAt (fun y => X y i)
        ((ContinuousLinearMap.proj i : R (m + 1) →L[ℝ] ℝ).comp (fderiv ℝ X x)) x :=
      (ContinuousLinearMap.proj i : R (m + 1) →L[ℝ] ℝ).hasFDerivAt.comp x hX.hasFDerivAt
    have hcube : HasFDerivAt (fun y => z y ^ 3 / 6 * timeFirstSharp l i)
        (((z x ^ 2 / 2) * timeFirstSharp l i) • fderiv ℝ z x) x := by
      have h1 := ((hz_diff.hasFDerivAt.pow 3).mul_const (6⁻¹ : ℝ)).mul_const (timeFirstSharp l i)
      have heq : (fun y => z y ^ 3 / 6 * timeFirstSharp l i) =
          fun y => z y ^ 3 * 6⁻¹ * timeFirstSharp l i := by
        funext y; rw [div_eq_mul_inv]
      rw [heq]
      convert h1 using 1
      ext w
      simp [nsmul_eq_mul]; ring
    have hsub := hXi.fun_sub hcube
    change fderiv ℝ (fun y => X y i - z y ^ 3 / 6 * timeFirstSharp l i) x v = _
    rw [hsub.fderiv]
    change fderiv ℝ X x v i - (z x ^ 2 / 2 * timeFirstSharp l i) * fderiv ℝ z x v = _
    rw [hz_fd]
    ring

theorem nullStep_preserves_timeFirstInner {n m : ℕ} {l : R (m + 1)} (hl : IsTimeFirstNull l)
    {X : R n → R (m + 1)} {x : R n} (hX : DifferentiableAt ℝ X x) (u v : R n) :
    timeFirstInner
      (fderiv ℝ (fun y => nullStep l (X y)) x u)
      (fderiv ℝ (fun y => nullStep l (X y)) x v) =
    timeFirstInner (fderiv ℝ X x u) (fderiv ℝ X x v) := by
  rw [fderiv_nullStep_comp l hX u, fderiv_nullStep_comp l hX v, timeFirstInner_snoc]
  set z := covEval l (X x)
  set du := fderiv ℝ X x u
  set dv := fderiv ℝ X x v
  set dzu := covEval l du
  set dzv := covEval l dv
  have hlin : timeFirstInner
      (fun r => du r - (z ^ 2 / 2) * dzu * timeFirstSharp l r)
      (fun r => dv r - (z ^ 2 / 2) * dzv * timeFirstSharp l r) =
      timeFirstInner du dv -
      (z ^ 2 / 2) * dzv * timeFirstInner du (timeFirstSharp l) -
      (z ^ 2 / 2) * dzu * timeFirstInner (timeFirstSharp l) dv +
      (z ^ 2 / 2) * dzu * ((z ^ 2 / 2) * dzv) *
        timeFirstInner (timeFirstSharp l) (timeFirstSharp l) := by
    unfold timeFirstInner
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hlin, timeFirstInner_sharp_right, timeFirstInner_sharp_left, hl]
  change timeFirstInner du dv - (z ^ 2 / 2) * dzv * dzu - (z ^ 2 / 2) * dzu * dzv +
      (z ^ 2 / 2) * dzu * ((z ^ 2 / 2) * dzv) * 0 + (z * dzu) * (z * dzv) =
    timeFirstInner du dv
  ring

/-! ### 2. Nullity of `cov1`–`cov7`, Smoothness & Flat Isometry of `mapStep7` and `spacetimeMap` -/

lemma cov1_isNull : IsTimeFirstNull cov1 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov1
  simp [Fin.sum_univ_four]

lemma cov2_isNull : IsTimeFirstNull cov2 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov2
  simp [Fin.sum_univ_five]; norm_num

lemma cov3_isNull : IsTimeFirstNull cov3 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov3
  simp [Fin.sum_univ_six]; norm_num

lemma cov4_isNull : IsTimeFirstNull cov4 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov4
  simp [Fin.sum_univ_seven]; norm_num

lemma cov5_isNull : IsTimeFirstNull cov5 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov5
  simp [Fin.sum_univ_eight]; norm_num

lemma cov6_isNull : IsTimeFirstNull cov6 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov6
  simp [Fin.sum_univ_succ]; norm_num

lemma cov7_isNull : IsTimeFirstNull cov7 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov7
  simp [Fin.sum_univ_succ]; norm_num

lemma contDiff_mapStep0 : ContDiff ℝ ∞ mapStep0 := contDiff_id
lemma contDiff_mapStep1 : ContDiff ℝ ∞ mapStep1 := (contDiff_nullStep cov1).comp contDiff_mapStep0
lemma contDiff_mapStep2 : ContDiff ℝ ∞ mapStep2 := (contDiff_nullStep cov2).comp contDiff_mapStep1
lemma contDiff_mapStep3 : ContDiff ℝ ∞ mapStep3 := (contDiff_nullStep cov3).comp contDiff_mapStep2
lemma contDiff_mapStep4 : ContDiff ℝ ∞ mapStep4 := (contDiff_nullStep cov4).comp contDiff_mapStep3
lemma contDiff_mapStep5 : ContDiff ℝ ∞ mapStep5 := (contDiff_nullStep cov5).comp contDiff_mapStep4
lemma contDiff_mapStep6 : ContDiff ℝ ∞ mapStep6 := (contDiff_nullStep cov6).comp contDiff_mapStep5
theorem contDiff_mapStep7 : ContDiff ℝ ∞ mapStep7 := (contDiff_nullStep cov7).comp contDiff_mapStep6

theorem mapStep7_timeFirst_isometry (x u v : R 4) :
    timeFirstInner (fderiv ℝ mapStep7 x u) (fderiv ℝ mapStep7 x v) = timeFirstInner u v := by
  have h6 := contDiff_mapStep6.differentiable (by simp) x
  have h5 := contDiff_mapStep5.differentiable (by simp) x
  have h4 := contDiff_mapStep4.differentiable (by simp) x
  have h3 := contDiff_mapStep3.differentiable (by simp) x
  have h2 := contDiff_mapStep2.differentiable (by simp) x
  have h1 := contDiff_mapStep1.differentiable (by simp) x
  have h0 := contDiff_mapStep0.differentiable (by simp) x
  calc
    timeFirstInner (fderiv ℝ mapStep7 x u) (fderiv ℝ mapStep7 x v)
      = timeFirstInner (fderiv ℝ mapStep6 x u) (fderiv ℝ mapStep6 x v) :=
          nullStep_preserves_timeFirstInner cov7_isNull h6 u v
    _ = timeFirstInner (fderiv ℝ mapStep5 x u) (fderiv ℝ mapStep5 x v) :=
          nullStep_preserves_timeFirstInner cov6_isNull h5 u v
    _ = timeFirstInner (fderiv ℝ mapStep4 x u) (fderiv ℝ mapStep4 x v) :=
          nullStep_preserves_timeFirstInner cov5_isNull h4 u v
    _ = timeFirstInner (fderiv ℝ mapStep3 x u) (fderiv ℝ mapStep3 x v) :=
          nullStep_preserves_timeFirstInner cov4_isNull h3 u v
    _ = timeFirstInner (fderiv ℝ mapStep2 x u) (fderiv ℝ mapStep2 x v) :=
          nullStep_preserves_timeFirstInner cov3_isNull h2 u v
    _ = timeFirstInner (fderiv ℝ mapStep1 x u) (fderiv ℝ mapStep1 x v) :=
          nullStep_preserves_timeFirstInner cov2_isNull h1 u v
    _ = timeFirstInner (fderiv ℝ mapStep0 x u) (fderiv ℝ mapStep0 x v) :=
          nullStep_preserves_timeFirstInner cov1_isNull h0 u v
    _ = timeFirstInner u v := by
          have h0f : fderiv ℝ mapStep0 x = ContinuousLinearMap.id ℝ (R 4) :=
            (hasFDerivAt_id x).fderiv
          rw [h0f]; rfl

/-- Linear equivalence version of `toTimeFirst`. -/
def toTimeFirstCLM (p : ℕ) : R (p + 1) →L[ℝ] R (p + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := toTimeFirst
      map_add' := fun u v => by
        funext r; unfold toTimeFirst; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c u => by
        funext r; unfold toTimeFirst
        simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl }

/-- Linear equivalence version of `toTimeLast`. -/
def toTimeLastCLM (p : ℕ) : R (p + 1) →L[ℝ] R (p + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := toTimeLast
      map_add' := fun u v => by
        funext r; unfold toTimeLast; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c u => by
        funext r; unfold toTimeLast
        simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl }

lemma toTimeLast_toTimeFirst_eq {p : ℕ} (v : R (p + 1)) :
    toTimeLast (toTimeFirst v) = v := by
  funext r
  unfold toTimeLast toTimeFirst
  by_cases hr : r.val < p
  · simp only [hr, ↓reduceDIte]
    have hne : (r.val + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
    simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
  · simp only [hr, ↓reduceDIte, Fin.val_zero]
    congr 1; ext; simp only; omega

lemma timeFirstInner_eq_signature {p : ℕ} (u v : R (p + 1)) :
    timeFirstInner u v =
      ∑ r : Fin (p + 1), signature p 1 r * toTimeLast u r * toTimeLast v r := by
  let e : Fin (p + 1) ≃ Fin (p + 1) :=
    { toFun := fun r => if h : r.val = 0 then ⟨p, Nat.lt_succ_self p⟩ else ⟨r.val - 1, by omega⟩
      invFun := fun r => if h : r.val < p then ⟨r.val + 1, by omega⟩ else 0
      left_inv := fun r => by
        by_cases hr : r.val = 0
        · simp only [hr, ↓reduceDIte, lt_self_iff_false]; ext; exact hr.symm
        · have hlt : r.val - 1 < p := by omega
          simp only [hr, ↓reduceDIte, hlt]; ext; dsimp; omega
      right_inv := fun r => by
        by_cases hr : r.val < p
        · have hne : r.val + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [hr, ↓reduceDIte, hne, Nat.add_sub_cancel]
        · simp only [hr, ↓reduceDIte, Fin.val_zero]; ext; dsimp; omega }
  refine Fintype.sum_equiv e _ _ fun r => ?_
  by_cases hr : r.val = 0
  · have hr0 : r = 0 := Fin.ext hr
    subst hr0
    simp [e, timeFirstSign, signature, toTimeLast]
  · have hlt : r.val - 1 < p := by omega
    have he : e r = ⟨r.val - 1, by omega⟩ := by
      simp [e]; intro h0; exact absurd (congrArg Fin.val h0) hr
    rw [he]
    have hidx : (⟨r.val - 1 + 1, by omega⟩ : Fin (p + 1)) = r := by ext; dsimp; omega
    simp only [timeFirstSign, hr, ↓reduceIte, signature, hlt, toTimeLast, ↓reduceDIte, hidx]

theorem contDiff_spacetimeMap : ContDiff ℝ ∞ spacetimeMap := by
  change ContDiff ℝ ∞ ((toTimeLastCLM 10) ∘ mapStep7 ∘ (toTimeFirstCLM 3))
  exact (toTimeLastCLM 10).contDiff.comp (contDiff_mapStep7.comp (toTimeFirstCLM 3).contDiff)

theorem spacetimeMap_isometry (x : R 4) :
    pseudoPhi 10 1 spacetimeMap x = pseudoFlatMatrix 3 1 := by
  have hfd : fderiv ℝ spacetimeMap x =
      (toTimeLastCLM 10).comp ((fderiv ℝ mapStep7 (toTimeFirst x)).comp (toTimeFirstCLM 3)) := by
    have h1 := (contDiff_mapStep7.differentiable (by simp) (toTimeFirst x)).hasFDerivAt.comp x
      (toTimeFirstCLM 3).hasFDerivAt
    exact ((toTimeLastCLM 10).hasFDerivAt.comp x h1).fderiv
  funext i j
  change ∑ r : Fin 11, signature 10 1 r *
      fderiv ℝ spacetimeMap x (basisVector i) r *
      fderiv ℝ spacetimeMap x (basisVector j) r = pseudoFlatMatrix 3 1 i j
  rw [hfd]
  simp only [ContinuousLinearMap.comp_apply]
  change ∑ r : Fin 11, signature 10 1 r *
      toTimeLast (fderiv ℝ mapStep7 (toTimeFirst x) (toTimeFirst (basisVector i))) r *
      toTimeLast (fderiv ℝ mapStep7 (toTimeFirst x) (toTimeFirst (basisVector j))) r =
    pseudoFlatMatrix 3 1 i j
  rw [← timeFirstInner_eq_signature, mapStep7_timeFirst_isometry,
    timeFirstInner_eq_signature, toTimeLast_toTimeFirst_eq, toTimeLast_toTimeFirst_eq]
  simp only [pseudoFlatMatrix, basisVector, Pi.single_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [hri]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hri : r = i
    · subst hri; simp [hij]
    · simp [hri]

/-! ### 3. Vanishing Christoffel Symbols Along `mapStep7` (Koszul Formula) -/

/-- Directional partial derivative of a scalar function on `ℝ⁴`. -/
def pd4 (i : Fin 4) (f : R 4 → ℝ) (x : R 4) : ℝ :=
  fderiv ℝ f x (basisVector i)

lemma pd4_mapStep7_coord (x : R 4) (i : Fin 4) (r : Fin 11) :
    pd4 i (fun y => mapStep7 y r) x = fderiv ℝ mapStep7 x (basisVector i) r := by
  have hd := contDiff_mapStep7.differentiable (by simp) x
  have hc := ((ContinuousLinearMap.proj r : R 11 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact congrArg (fun L : R 4 →L[ℝ] ℝ => L (basisVector i)) hc

lemma pd4_comm_smooth {f : R 4 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 4) (x : R 4) :
    pd4 i (pd4 j f) x = pd4 j (pd4 i f) x := by
  have h1 (a b : Fin 4) :
      pd4 a (pd4 b f) x = fderiv ℝ (fderiv ℝ f) x (basisVector a) (basisVector b) := by
    have hfd : fderiv ℝ (fun y => fderiv ℝ f y (basisVector b)) x =
        (ContinuousLinearMap.apply ℝ ℝ (basisVector b)).comp (fderiv ℝ (fderiv ℝ f) x) := by
      have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
        ((hf.contDiffAt (x := x)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVector b)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f y (basisVector b)) x (basisVector a) = _
    rw [hfd]
    rfl
  rw [h1 i j, h1 j i]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (basisVector i) (basisVector j)

lemma mapStep7_metric_deriv_zero (x : R 4) (i j k : Fin 4) :
    ∑ r : Fin 11, timeFirstSign 10 r *
      (pd4 i (pd4 j (fun y => mapStep7 y r)) x * pd4 k (fun y => mapStep7 y r) x +
       pd4 j (fun y => mapStep7 y r) x * pd4 i (pd4 k (fun y => mapStep7 y r)) x) = 0 := by
  have hconst : (fun y : R 4 =>
      ∑ r : Fin 11, timeFirstSign 10 r *
        pd4 j (fun w => mapStep7 w r) y * pd4 k (fun w => mapStep7 w r) y) =
      fun _ => timeFirstInner (basisVector j) (basisVector k) := by
    funext y
    have h := mapStep7_timeFirst_isometry y (basisVector j) (basisVector k)
    unfold timeFirstInner at h ⊢
    simp_rw [pd4_mapStep7_coord]
    exact h
  have hzero : fderiv ℝ (fun y : R 4 =>
      ∑ r : Fin 11, timeFirstSign 10 r *
        pd4 j (fun w => mapStep7 w r) y * pd4 k (fun w => mapStep7 w r) y) x (basisVector i) = 0 := by
    rw [hconst, fderiv_const_apply]; rfl
  have hsum : HasFDerivAt (fun y : R 4 =>
      ∑ r : Fin 11, timeFirstSign 10 r *
        pd4 j (fun w => mapStep7 w r) y * pd4 k (fun w => mapStep7 w r) y)
      (∑ r : Fin 11, timeFirstSign 10 r •
        (pd4 k (fun w => mapStep7 w r) x • fderiv ℝ (pd4 j (fun w => mapStep7 w r)) x +
         pd4 j (fun w => mapStep7 w r) x • fderiv ℝ (pd4 k (fun w => mapStep7 w r)) x)) x := by
    refine HasFDerivAt.fun_sum fun r _ => ?_
    have hr : ContDiff ℝ ∞ (fun w => mapStep7 w r) :=
      (contDiff_apply ℝ (fun _ : Fin 11 => ℝ) r).comp contDiff_mapStep7
    have hdj : DifferentiableAt ℝ (pd4 j (fun w => mapStep7 w r)) x := by
      have : ContDiff ℝ ∞ (pd4 j (fun w => mapStep7 w r)) :=
        (ContinuousLinearMap.apply ℝ ℝ (basisVector j)).contDiff.comp (hr.fderiv_right (by simp))
      exact this.differentiable (by simp) x
    have hdk : DifferentiableAt ℝ (pd4 k (fun w => mapStep7 w r)) x := by
      have : ContDiff ℝ ∞ (pd4 k (fun w => mapStep7 w r)) :=
        (ContinuousLinearMap.apply ℝ ℝ (basisVector k)).contDiff.comp (hr.fderiv_right (by simp))
      exact this.differentiable (by simp) x
    have hmul := (hdj.hasFDerivAt.fun_mul hdk.hasFDerivAt).const_mul (timeFirstSign 10 r)
    have heq_f : (fun y => timeFirstSign 10 r * pd4 j (fun w => mapStep7 w r) y *
          pd4 k (fun w => mapStep7 w r) y) =
        fun y => timeFirstSign 10 r *
          ((pd4 j (fun w => mapStep7 w r) y) * (pd4 k (fun w => mapStep7 w r) y)) := by
      funext y; ring
    rw [heq_f]
    convert hmul using 1
    ext w
    change timeFirstSign 10 r *
        (pd4 k (fun w => mapStep7 w r) x * fderiv ℝ (pd4 j (fun w => mapStep7 w r)) x w +
         pd4 j (fun w => mapStep7 w r) x * fderiv ℝ (pd4 k (fun w => mapStep7 w r)) x w) =
      timeFirstSign 10 r *
        (pd4 j (fun w => mapStep7 w r) x * fderiv ℝ (pd4 k (fun w => mapStep7 w r)) x w +
         pd4 k (fun w => mapStep7 w r) x * fderiv ℝ (pd4 j (fun w => mapStep7 w r)) x w)
    ring
  rw [hsum.fderiv] at hzero
  simpa [pd4, mul_comm, mul_left_comm, mul_assoc, mul_add] using hzero

/-- **Vanishing Christoffel inner products along `mapStep7`** (Koszul identity):
every second derivative of `mapStep7` is Minkowski-orthogonal to every first derivative,
identically on all of `ℝ⁴`. -/
theorem mapStep7_christoffel_zero (x : R 4) (i j k : Fin 4) :
    ∑ r : Fin 11, timeFirstSign 10 r *
      pd4 i (pd4 j (fun y => mapStep7 y r)) x * pd4 k (fun y => mapStep7 y r) x = 0 := by
  have h1 := mapStep7_metric_deriv_zero x i j k
  have h2 := mapStep7_metric_deriv_zero x j k i
  have h3 := mapStep7_metric_deriv_zero x k i j
  have hcomm (a b : Fin 4) (r : Fin 11) :
      pd4 a (pd4 b (fun y => mapStep7 y r)) x = pd4 b (pd4 a (fun y => mapStep7 y r)) x :=
    pd4_comm_smooth ((contDiff_apply ℝ (fun _ : Fin 11 => ℝ) r).comp contDiff_mapStep7) a b x
  have hcomb :
      2 * (∑ r : Fin 11, timeFirstSign 10 r *
        pd4 i (pd4 j (fun y => mapStep7 y r)) x * pd4 k (fun y => mapStep7 y r) x) =
      (∑ r : Fin 11, timeFirstSign 10 r *
        (pd4 i (pd4 j (fun y => mapStep7 y r)) x * pd4 k (fun y => mapStep7 y r) x +
         pd4 j (fun y => mapStep7 y r) x * pd4 i (pd4 k (fun y => mapStep7 y r)) x)) +
      (∑ r : Fin 11, timeFirstSign 10 r *
        (pd4 j (pd4 k (fun y => mapStep7 y r)) x * pd4 i (fun y => mapStep7 y r) x +
         pd4 k (fun y => mapStep7 y r) x * pd4 j (pd4 i (fun y => mapStep7 y r)) x)) -
      (∑ r : Fin 11, timeFirstSign 10 r *
        (pd4 k (pd4 i (fun y => mapStep7 y r)) x * pd4 j (fun y => mapStep7 y r) x +
         pd4 i (fun y => mapStep7 y r) x * pd4 k (pd4 j (fun y => mapStep7 y r)) x)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcomm j i r, hcomm k i r, hcomm k j r]
    ring
  rw [h1, h2, h3] at hcomb
  linarith

/-! ### 4. Polymorphic Polynomial Representation `mapStep7Poly` over Any Ring with `2⁻¹, 6⁻¹` -/

section PolyForm

variable {K : Type*} [CommRing K]

/-- Integer time-first Minkowski sign `-1` at `0`, `+1` at `r ≥ 1`. -/
def timeFirstSignInt (m : ℕ) (r : Fin (m + 1)) : ℤ :=
  if r.val = 0 then -1 else 1

/-- Polymorphic single null-cone step on polynomial vectors in `MvPolynomial (Fin 4) K`. -/
def nullStepPoly (inv2 inv6 : K) {m : ℕ} (l : Fin (m + 1) → ℤ)
    (X : Fin (m + 1) → MvPolynomial (Fin 4) K) : Fin (m + 2) → MvPolynomial (Fin 4) K :=
  let z : MvPolynomial (Fin 4) K := ∑ r : Fin (m + 1), MvPolynomial.C (l r : K) * X r
  Fin.snoc
    (fun r => X r - MvPolynomial.C (inv6 * ((timeFirstSignInt m r * l r : ℤ) : K)) * z ^ 3)
    (MvPolynomial.C inv2 * z ^ 2)

/-- Integer covector rows matching `cov1`–`cov7`. -/
def cov1Int : Fin 4 → ℤ := ![1, 1, 0, 0]
def cov2Int : Fin 5 → ℤ := ![2, 1, -1, 1, 1]
def cov3Int : Fin 6 → ℤ := ![2, -1, -1, -1, 0, -1]
def cov4Int : Fin 7 → ℤ := ![2, 1, -1, -1, 0, 0, -1]
def cov5Int : Fin 8 → ℤ := ![2, -1, 1, 0, -1, 1, 0, 0]
def cov6Int : Fin 9 → ℤ := ![2, 0, 1, 1, 0, 0, 0, -1, -1]
def cov7Int : Fin 10 → ℤ := ![2, -1, -1, 0, 0, 0, -1, 0, 0, -1]

def mapStep0Poly (K : Type*) [CommRing K] : Fin 4 → MvPolynomial (Fin 4) K :=
  fun i => MvPolynomial.X i

def mapStep1Poly (inv2 inv6 : K) : Fin 5 → MvPolynomial (Fin 4) K :=
  nullStepPoly inv2 inv6 cov1Int (mapStep0Poly K)
def mapStep2Poly (inv2 inv6 : K) : Fin 6 → MvPolynomial (Fin 4) K :=
  nullStepPoly inv2 inv6 cov2Int (mapStep1Poly inv2 inv6)
def mapStep3Poly (inv2 inv6 : K) : Fin 7 → MvPolynomial (Fin 4) K :=
  nullStepPoly inv2 inv6 cov3Int (mapStep2Poly inv2 inv6)
def mapStep4Poly (inv2 inv6 : K) : Fin 8 → MvPolynomial (Fin 4) K :=
  nullStepPoly inv2 inv6 cov4Int (mapStep3Poly inv2 inv6)
def mapStep5Poly (inv2 inv6 : K) : Fin 9 → MvPolynomial (Fin 4) K :=
  nullStepPoly inv2 inv6 cov5Int (mapStep4Poly inv2 inv6)
def mapStep6Poly (inv2 inv6 : K) : Fin 10 → MvPolynomial (Fin 4) K :=
  nullStepPoly inv2 inv6 cov6Int (mapStep5Poly inv2 inv6)
def mapStep7Poly (inv2 inv6 : K) : Fin 11 → MvPolynomial (Fin 4) K :=
  nullStepPoly inv2 inv6 cov7Int (mapStep6Poly inv2 inv6)

/-- Ring-homomorphism naturality of `nullStepPoly`. -/
lemma map_nullStepPoly {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (inv2 inv6 : K₁) {m : ℕ} (l : Fin (m + 1) → ℤ)
    (X : Fin (m + 1) → MvPolynomial (Fin 4) K₁) (r : Fin (m + 2)) :
    MvPolynomial.map φ (nullStepPoly inv2 inv6 l X r) =
      nullStepPoly (φ inv2) (φ inv6) l (fun i => MvPolynomial.map φ (X i)) r := by
  refine Fin.lastCases ?_ ?_ r
  · simp [nullStepPoly, map_sum, map_mul, map_pow, MvPolynomial.map_C]
  · intro i
    simp [nullStepPoly, map_sub, map_sum, map_mul, map_pow, MvPolynomial.map_C]

theorem map_mapStep7Poly {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (inv2 inv6 : K₁) (r : Fin 11) :
    MvPolynomial.map φ (mapStep7Poly inv2 inv6 r) =
      mapStep7Poly (φ inv2) (φ inv6) r := by
  have h0 (i : Fin 4) : MvPolynomial.map φ (mapStep0Poly K₁ i) = mapStep0Poly K₂ i := by
    simp [mapStep0Poly]
  have h1 (i : Fin 5) : MvPolynomial.map φ (mapStep1Poly inv2 inv6 i) =
      mapStep1Poly (φ inv2) (φ inv6) i := by
    rw [mapStep1Poly, map_nullStepPoly]; simp [mapStep1Poly, h0]
  have h2 (i : Fin 6) : MvPolynomial.map φ (mapStep2Poly inv2 inv6 i) =
      mapStep2Poly (φ inv2) (φ inv6) i := by
    rw [mapStep2Poly, map_nullStepPoly]; simp [mapStep2Poly, h1]
  have h3 (i : Fin 7) : MvPolynomial.map φ (mapStep3Poly inv2 inv6 i) =
      mapStep3Poly (φ inv2) (φ inv6) i := by
    rw [mapStep3Poly, map_nullStepPoly]; simp [mapStep3Poly, h2]
  have h4 (i : Fin 8) : MvPolynomial.map φ (mapStep4Poly inv2 inv6 i) =
      mapStep4Poly (φ inv2) (φ inv6) i := by
    rw [mapStep4Poly, map_nullStepPoly]; simp [mapStep4Poly, h3]
  have h5 (i : Fin 9) : MvPolynomial.map φ (mapStep5Poly inv2 inv6 i) =
      mapStep5Poly (φ inv2) (φ inv6) i := by
    rw [mapStep5Poly, map_nullStepPoly]; simp [mapStep5Poly, h4]
  have h6 (i : Fin 10) : MvPolynomial.map φ (mapStep6Poly inv2 inv6 i) =
      mapStep6Poly (φ inv2) (φ inv6) i := by
    rw [mapStep6Poly, map_nullStepPoly]; simp [mapStep6Poly, h5]
  rw [mapStep7Poly, map_nullStepPoly]; simp [mapStep7Poly, h6]

lemma eval_nullStepPoly {m : ℕ} (l : Fin (m + 1) → ℤ)
    (P : Fin (m + 1) → MvPolynomial (Fin 4) ℝ) (x : R 4) (r : Fin (m + 2)) :
    MvPolynomial.eval x (nullStepPoly (1 / 2 : ℝ) (1 / 6 : ℝ) l P r) =
      nullStep (fun i => (l i : ℝ)) (fun i => MvPolynomial.eval x (P i)) r := by
  refine Fin.lastCases ?_ ?_ r
  · simp only [nullStepPoly, nullStep, Fin.snoc_last, map_mul, map_pow, map_sum,
      MvPolynomial.eval_C, covEval]
    ring
  · intro i
    simp only [nullStepPoly, nullStep, Fin.snoc_castSucc, map_sub, map_mul, map_pow, map_sum,
      MvPolynomial.eval_C, covEval, timeFirstSharp, timeFirstSign, timeFirstSignInt]
    split_ifs <;> push_cast <;> ring

lemma cov1Int_cast : (fun i => (cov1Int i : ℝ)) = cov1 := by
  funext i; fin_cases i <;> simp [cov1Int, cov1]
lemma cov2Int_cast : (fun i => (cov2Int i : ℝ)) = cov2 := by
  funext i; fin_cases i <;> simp [cov2Int, cov2]
lemma cov3Int_cast : (fun i => (cov3Int i : ℝ)) = cov3 := by
  funext i; fin_cases i <;> simp [cov3Int, cov3]
lemma cov4Int_cast : (fun i => (cov4Int i : ℝ)) = cov4 := by
  funext i; fin_cases i <;> simp [cov4Int, cov4]
lemma cov5Int_cast : (fun i => (cov5Int i : ℝ)) = cov5 := by
  funext i; fin_cases i <;> simp [cov5Int, cov5]
lemma cov6Int_cast : (fun i => (cov6Int i : ℝ)) = cov6 := by
  funext i; fin_cases i <;> simp [cov6Int, cov6]
lemma cov7Int_cast : (fun i => (cov7Int i : ℝ)) = cov7 := by
  funext i; fin_cases i <;> simp [cov7Int, cov7]

theorem eval_mapStep7Poly (x : R 4) (r : Fin 11) :
    MvPolynomial.eval x (mapStep7Poly (1 / 2 : ℝ) (1 / 6 : ℝ) r) = mapStep7 x r := by
  have h0 : (fun i : Fin 4 => MvPolynomial.eval x (mapStep0Poly ℝ i)) = mapStep0 x := by
    funext i; simp [mapStep0Poly, mapStep0]
  have h1 : (fun i : Fin 5 => MvPolynomial.eval x (mapStep1Poly (1 / 2 : ℝ) (1 / 6 : ℝ) i)) =
      mapStep1 x := by
    funext i; rw [mapStep1Poly, eval_nullStepPoly, cov1Int_cast, h0]; rfl
  have h2 : (fun i : Fin 6 => MvPolynomial.eval x (mapStep2Poly (1 / 2 : ℝ) (1 / 6 : ℝ) i)) =
      mapStep2 x := by
    funext i; rw [mapStep2Poly, eval_nullStepPoly, cov2Int_cast, h1]; rfl
  have h3 : (fun i : Fin 7 => MvPolynomial.eval x (mapStep3Poly (1 / 2 : ℝ) (1 / 6 : ℝ) i)) =
      mapStep3 x := by
    funext i; rw [mapStep3Poly, eval_nullStepPoly, cov3Int_cast, h2]; rfl
  have h4 : (fun i : Fin 8 => MvPolynomial.eval x (mapStep4Poly (1 / 2 : ℝ) (1 / 6 : ℝ) i)) =
      mapStep4 x := by
    funext i; rw [mapStep4Poly, eval_nullStepPoly, cov4Int_cast, h3]; rfl
  have h5 : (fun i : Fin 9 => MvPolynomial.eval x (mapStep5Poly (1 / 2 : ℝ) (1 / 6 : ℝ) i)) =
      mapStep5 x := by
    funext i; rw [mapStep5Poly, eval_nullStepPoly, cov5Int_cast, h4]; rfl
  have h6 : (fun i : Fin 10 => MvPolynomial.eval x (mapStep6Poly (1 / 2 : ℝ) (1 / 6 : ℝ) i)) =
      mapStep6 x := by
    funext i; rw [mapStep6Poly, eval_nullStepPoly, cov6Int_cast, h5]; rfl
  rw [mapStep7Poly, eval_nullStepPoly, cov7Int_cast, h6]; rfl

end PolyForm

end Gromov.LocalDecomp.SpacetimeGerm
end
