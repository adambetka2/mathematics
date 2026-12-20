module

public import gromov.local_decomp.statement
public import gromov.local_decomp.local_embed
public import gromov.local_decomp.pseudo_embed

@[expose] public section

/-!
Gromov's `T^3 ⊂ ℝ^6 ⊂ ℝ^7` (and `T^n ⊂ ℝ^{2n} ⊂ ℝ^q`) flat torus obstruction
and global smooth non-planar flat approximation (Gromov Item 4, p. 5):
1. `clifford_obstructed`: for ALL `n ≥ 2` and ALL `q ≥ 2 * n`, the standard
   Clifford torus `Tⁿ ⊂ ℝ^{2n} ⊂ ℝ^q` admits a nontrivial smooth `2π`-periodic
   symmetric kernel element of the formal adjoint `L_f*` (in fact an
   `n(n-1)/2`-dimensional space of constant off-diagonal symmetric kernels).
2. `clifford_cylinder_obstructed`: for EVERY cylindrical isometric bending
   `C : CylindricalData 6` of `ℝ⁶ → ℝ⁷`, the resulting flat torus
   `T³ → ℝ⁶ → ℝ⁷` STILL admits a nontrivial smooth `2π`-periodic symmetric
   kernel element of `L_f*`.
3. `clifford_approx_flat_embedding`: for every strong Whitney window `w` on `T³`,
   there exists a global smooth flat isometric embedding `f : Torus 3 → R 7`
   arbitrarily `C^∞`-close to `cliffordPad 3 7` whose image is genuinely
   7-dimensional (lies in no affine hyperplane of `ℝ⁷`), constructed via the
   exact trigonometric unit-speed non-planar closed curve `γ_ε : S¹ → ℝ³`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Metric Set Topology
open Gromov Gromov.Targets Gromov.Nash

namespace Gromov.LocalDecomp.TorusObstruct

-- ============================================================================
-- Part 1: Helpers for Partial Derivatives & Clifford Map in Coordinates
-- ============================================================================

/-- Coordinate formula for `Torus.clifford n (Torus.expMap n x)`. -/
def cliffordCoord (n : ℕ) (x : R n) : R (2 * n) :=
  fun r =>
    let k : Fin n := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    if r.val % 2 = 0 then Real.cos (x k) else Real.sin (x k)

lemma clifford_expMap_eq (n : ℕ) (x : R n) :
    Torus.clifford n (Torus.expMap n x) = cliffordCoord n x := by
  funext r
  simp only [Torus.clifford, Torus.expMap, cliffordCoord, Circle.coe_exp, Complex.exp_mul_I]
  split_ifs <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Coordinate formula for `Torus.cliffordPad n q (Torus.expMap n x)`. -/
def cliffordPadCoord (n q : ℕ) (x : R n) : R q :=
  fun r => if h : r.val < 2 * n then cliffordCoord n x ⟨r.val, h⟩ else 0

lemma cliffordPad_expMap_eq (n q : ℕ) (x : R n) :
    Torus.cliffordPad n q (Torus.expMap n x) = cliffordPadCoord n q x := by
  funext r
  simp only [Torus.cliffordPad, cliffordPadCoord, clifford_expMap_eq]

/-- Helper: `fderiv` of a coordinate-only function `x ↦ g (x k)` along `basisVector j`. -/
lemma fderiv_coord_comp {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k j : Fin n) (x : R n) :
    fderiv ℝ (fun y : R n => g (y k)) x (basisVector j) =
      if j = k then deriv g (x k) else 0 := by
  let p : R n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
  have hfn : (fun y : R n => g (y k)) = g ∘ p := rfl
  rw [hfn]
  have hd := ((hg.differentiable (by simp) (x k)).hasDerivAt.comp_hasFDerivAt x p.hasFDerivAt).fderiv
  rw [hd]
  change deriv g (x k) * basisVector j k = _
  simp only [basisVector, Pi.single_apply]
  by_cases h : k = j
  · subst h; simp
  · have h' : j ≠ k := Ne.symm h
    simp [h, h']

lemma cliffordCoord_smooth (n : ℕ) : ContDiff ℝ ∞ (cliffordCoord n) := by
  refine contDiff_pi.mpr fun r => ?_
  dsimp only [cliffordCoord]
  split_ifs
  · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) _)
  · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) _)

lemma cliffordPadCoord_smooth (n q : ℕ) : ContDiff ℝ ∞ (cliffordPadCoord n q) := by
  refine contDiff_pi.mpr fun r => ?_
  dsimp only [cliffordPadCoord]
  split_ifs with h
  · exact (contDiff_apply ℝ (fun _ : Fin (2 * n) => ℝ) ⟨r.val, h⟩).comp (cliffordCoord_smooth n)
  · exact contDiff_const

lemma cliffordCoord_fderiv {n : ℕ} (x : R n) (j : Fin n) (r : Fin (2 * n)) :
    fderiv ℝ (cliffordCoord n) x (basisVector j) r =
      if j.val = r.val / 2 then
        if r.val % 2 = 0 then -Real.sin (x j) else Real.cos (x j)
      else 0 := by
  have hproj : fderiv ℝ (cliffordCoord n) x (basisVector j) r =
      fderiv ℝ (fun y => cliffordCoord n y r) x (basisVector j) := by
    have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) => ℝ) r).hasFDerivAt.comp
      x ((cliffordCoord_smooth n).differentiable (by simp) x).hasFDerivAt).fderiv
    exact (congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector j)) hd).symm
  rw [hproj]
  let k : Fin n := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  by_cases hpar : r.val % 2 = 0
  · have hfn : (fun y : R n => cliffordCoord n y r) = fun y => Real.cos (y k) := by
      funext y; simp [cliffordCoord, hpar, k]
    rw [hfn, fderiv_coord_comp Real.contDiff_cos k j x, Real.deriv_cos]
    simp only [hpar, ↓reduceIte]
    by_cases hjk : j = k
    · subst hjk; simp [k]
    · have hne : j.val ≠ r.val / 2 := fun he => hjk (Fin.ext he)
      simp [hjk, hne]
  · have hfn : (fun y : R n => cliffordCoord n y r) = fun y => Real.sin (y k) := by
      funext y; simp [cliffordCoord, hpar, k]
    rw [hfn, fderiv_coord_comp Real.contDiff_sin k j x, Real.deriv_sin]
    simp only [hpar, ↓reduceIte]
    by_cases hjk : j = k
    · subst hjk; simp [k]
    · have hne : j.val ≠ r.val / 2 := fun he => hjk (Fin.ext he)
      simp [hjk, hne]

lemma cliffordPadCoord_fderiv {n q : ℕ} (x : R n) (j : Fin n) (r : Fin q) :
    fderiv ℝ (cliffordPadCoord n q) x (basisVector j) r =
      if r.val < 2 * n then
        if j.val = r.val / 2 then
          if r.val % 2 = 0 then -Real.sin (x j) else Real.cos (x j)
        else 0
      else 0 := by
  have hproj : fderiv ℝ (cliffordPadCoord n q) x (basisVector j) r =
      fderiv ℝ (fun y => cliffordPadCoord n q y r) x (basisVector j) := by
    have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).hasFDerivAt.comp
      x ((cliffordPadCoord_smooth n q).differentiable (by simp) x).hasFDerivAt).fderiv
    exact (congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector j)) hd).symm
  rw [hproj]
  by_cases hr : r.val < 2 * n
  · simp only [hr, ↓reduceIte]
    have hfn : (fun y => cliffordPadCoord n q y r) =
        fun y => cliffordCoord n y ⟨r.val, hr⟩ := by
      funext y; simp [cliffordPadCoord, hr]
    rw [hfn]
    have hproj2 : fderiv ℝ (fun y => cliffordCoord n y ⟨r.val, hr⟩) x (basisVector j) =
        fderiv ℝ (cliffordCoord n) x (basisVector j) ⟨r.val, hr⟩ := by
      have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) => ℝ)
        ⟨r.val, hr⟩).hasFDerivAt.comp x
        ((cliffordCoord_smooth n).differentiable (by simp) x).hasFDerivAt).fderiv
      exact congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector j)) hd
    rw [hproj2, cliffordCoord_fderiv]
  · simp only [hr, ↓reduceIte]
    have hfn : (fun y : R n => cliffordPadCoord n q y r) = fun _ => 0 := by
      funext y; simp [cliffordPadCoord, hr]
    rw [hfn, fderiv_const_apply]; rfl

/-- Mixed second partial derivative of `cliffordCoord` vanishes identically for `i ≠ j`. -/
lemma cliffordCoord_mixed_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : R n) (r : Fin (2 * n)) :
    fderiv ℝ (fun y => fderiv ℝ (cliffordCoord n) y (basisVector j) r) x (basisVector i) = 0 := by
  have hfn : (fun y => fderiv ℝ (cliffordCoord n) y (basisVector j) r) =
      fun y => if j.val = r.val / 2 then
        if r.val % 2 = 0 then -Real.sin (y j) else Real.cos (y j) else 0 :=
    funext fun y => cliffordCoord_fderiv y j r
  rw [hfn]
  by_cases hjr : j.val = r.val / 2
  · simp only [hjr, ↓reduceIte]
    by_cases hpar : r.val % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have := fderiv_coord_comp Real.contDiff_sin.neg j i x
      simpa [hij] using this
    · simp only [hpar, ↓reduceIte]
      have := fderiv_coord_comp Real.contDiff_cos j i x
      simpa [hij] using this
  · simp only [hjr, ↓reduceIte, fderiv_const_apply]; rfl

-- ============================================================================
-- Part 2: Exact Adjoint Obstruction for Standard Clifford `Tⁿ ⊂ ℝ^{2n} ⊂ ℝ^q`
-- ============================================================================

/-- Constant off-diagonal symmetric tensor `E_{ab}` (`a ≠ b`). -/
def offDiagConst {n : ℕ} (a b : Fin n) : R n → Mat n :=
  fun _ i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

/-- For every `n ≥ 2` and every `q`, the Clifford immersion `Tⁿ → ℝ^{2n} → ℝ^q`
admits a nontrivial smooth `2π`-periodic symmetric adjoint kernel element. -/
theorem clifford_obstructed {n q : ℕ} (hn : 2 ≤ n) :
    ∃ E : R n → Mat n,
      PeriodicAdjointKernel (fun x => Torus.cliffordPad n q (Torus.expMap n x)) E := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  refine ⟨offDiagConst a b, ⟨contDiff_const, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro x i j
    simp only [offDiagConst]
    congr 1; exact propext (by tauto)
  · refine ⟨0, fun h0 => ?_⟩
    have h1 := congrFun (congrFun h0 a) b
    simp [offDiagConst] at h1
  · intro x r
    have hpad_eq : (fun y => Torus.cliffordPad n q (Torus.expMap n y)) = cliffordPadCoord n q :=
      funext (cliffordPad_expMap_eq n q)
    rw [hpad_eq]
    unfold adjointOp
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have hzero : offDiagConst a b x i i = 0 := by
        unfold offDiagConst
        split_ifs with h
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact (hab (h1.symm.trans h2)).elim;
            exact (hab (h2.symm.trans h1)).elim]
        · rfl
      have hfn : (fun y => offDiagConst a b y i i * fderiv ℝ (cliffordPadCoord n q) y (basisVector i) r) =
          fun _ => 0 := by funext y; change offDiagConst a b x i i * _ = 0; rw [hzero, zero_mul]
      rw [hfn, fderiv_const_apply]; rfl
    · by_cases hr : r.val < 2 * n
      · have hfn : (fun y => offDiagConst a b y i j * fderiv ℝ (cliffordPadCoord n q) y (basisVector j) r) =
            fun y => offDiagConst a b 0 i j * fderiv ℝ (cliffordCoord n) y (basisVector j) ⟨r.val, hr⟩ := by
          funext y
          rw [cliffordPadCoord_fderiv, cliffordCoord_fderiv]
          simp [hr, offDiagConst]
        rw [hfn]
        have hdiff : DifferentiableAt ℝ
            (fun y => fderiv ℝ (cliffordCoord n) y (basisVector j) ⟨r.val, hr⟩) x := by
          have hsm : ContDiff ℝ ∞ (fun y => fderiv ℝ (cliffordCoord n) y (basisVector j) ⟨r.val, hr⟩) :=
            (contDiff_apply ℝ (fun _ : Fin (2 * n) => ℝ) ⟨r.val, hr⟩).comp
              ((ContinuousLinearMap.apply ℝ (R (2 * n)) (basisVector j)).contDiff.comp
                ((cliffordCoord_smooth n).fderiv_right (by simp)))
          exact hsm.differentiable (by simp) x
        rw [(hdiff.hasFDerivAt.const_mul (offDiagConst a b 0 i j)).fderiv]
        change offDiagConst a b 0 i j *
          fderiv ℝ (fun y => fderiv ℝ (cliffordCoord n) y (basisVector j) ⟨r.val, hr⟩) x (basisVector i) = 0
        rw [cliffordCoord_mixed_zero hij, mul_zero]
      · have hfn : (fun y => offDiagConst a b y i j * fderiv ℝ (cliffordPadCoord n q) y (basisVector j) r) =
            fun _ => 0 := by
          funext y; rw [cliffordPadCoord_fderiv]; simp [hr]
        rw [hfn, fderiv_const_apply]; rfl

-- ============================================================================
-- Part 3: Exact Adjoint Obstruction for ALL Cylindrical Bendings `T³ → ℝ⁶ → ℝ⁷`
-- ============================================================================

/-- Slice component `u_k(t) = Q_{0, 2k} cos t + Q_{0, 2k+1} sin t` of the bending
coordinate `(Q *ᵥ clifford 3 x)_0`. -/
def cylSlice (C : CylindricalData 6) (k : Fin 3) (t : ℝ) : ℝ :=
  C.Q 0 ⟨2 * k.val, by omega⟩ * Real.cos t + C.Q 0 ⟨2 * k.val + 1, by omega⟩ * Real.sin t

/-- Derivative `v_k(t) = -Q_{0, 2k} sin t + Q_{0, 2k+1} cos t` of `cylSlice C k`. -/
def cylSliceDeriv (C : CylindricalData 6) (k : Fin 3) (t : ℝ) : ℝ :=
  -C.Q 0 ⟨2 * k.val, by omega⟩ * Real.sin t + C.Q 0 ⟨2 * k.val + 1, by omega⟩ * Real.cos t

lemma cylSlice_smooth (C : CylindricalData 6) (k : Fin 3) : ContDiff ℝ ∞ (cylSlice C k) :=
  (contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin)

lemma cylSliceDeriv_smooth (C : CylindricalData 6) (k : Fin 3) :
    ContDiff ℝ ∞ (cylSliceDeriv C k) :=
  (contDiff_const.mul Real.contDiff_sin).add (contDiff_const.mul Real.contDiff_cos)

lemma cylSliceDeriv_periodic (C : CylindricalData 6) (k : Fin 3) (t : ℝ) :
    cylSliceDeriv C k (t + 2 * Real.pi) = cylSliceDeriv C k t := by
  simp [cylSliceDeriv, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma hasDerivAt_cylSlice (C : CylindricalData 6) (k : Fin 3) (t : ℝ) :
    HasDerivAt (cylSlice C k) (cylSliceDeriv C k t) t := by
  unfold cylSlice cylSliceDeriv
  have h1 := (Real.hasDerivAt_cos t).const_mul (C.Q 0 ⟨2 * k.val, by omega⟩)
  have h2 := (Real.hasDerivAt_sin t).const_mul (C.Q 0 ⟨2 * k.val + 1, by omega⟩)
  exact (h1.fun_add h2).congr_deriv (by ring)

lemma cylBendCoord_eq (C : CylindricalData 6) (x : R 3) :
    (C.Q *ᵥ cliffordCoord 3 x) 0 =
      cylSlice C 0 (x 0) + cylSlice C 1 (x 1) + cylSlice C 2 (x 2) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, cliffordCoord, cylSlice]
  norm_num
  ring

lemma cylMap_smooth (C : CylindricalData 6) :
    ContDiff ℝ ∞ (fun x : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 x)) := by
  let L : R 6 →L[ℝ] R 6 := LinearMap.toContinuousLinearMap C.Q.mulVecLin
  have hU_sm : ContDiff ℝ ∞ (fun x : R 3 => C.Q *ᵥ cliffordCoord 3 x) :=
    L.contDiff.comp (cliffordCoord_smooth 3)
  refine contDiff_pi.mpr fun r => ?_
  dsimp only [cylindricalMap]
  split_ifs with h0 h1
  · exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).comp
      (C.smooth.comp ((contDiff_apply ℝ (fun _ : Fin 6 => ℝ) 0).comp hU_sm))
  · exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).comp
      (C.smooth.comp ((contDiff_apply ℝ (fun _ : Fin 6 => ℝ) 0).comp hU_sm))
  · exact (contDiff_apply ℝ (fun _ : Fin 6 => ℝ) ⟨r.val - 1, by omega⟩).comp hU_sm

lemma cylMap_fderiv_01 (C : CylindricalData 6) (s : Fin 2) (x : R 3) (j : Fin 3) :
    fderiv ℝ (fun y : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 y)) x
        (basisVector j) ⟨s.val, by omega⟩ =
      deriv (fun t => C.γ t s) ((C.Q *ᵥ cliffordCoord 3 x) 0) * cylSliceDeriv C j (x j) := by
  have hproj : fderiv ℝ (fun y : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 y)) x
        (basisVector j) ⟨s.val, by omega⟩ =
      fderiv ℝ (fun y : R 3 => C.γ ((C.Q *ᵥ cliffordCoord 3 y) 0) s) x (basisVector j) := by
    have hsm : ContDiff ℝ ∞ (fun y : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 y)) :=
      cylMap_smooth C
    have hfn : (fun y : R 3 => C.γ ((C.Q *ᵥ cliffordCoord 3 y) 0) s) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) ⟨s.val, by omega⟩) ∘
          (fun y : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 y)) := by
      funext y
      fin_cases s <;> simp [cylindricalMap]
    rw [hfn]
    have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ)
      ⟨s.val, by omega⟩).hasFDerivAt.comp x (hsm.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hd]; rfl
  rw [hproj]
  have hγ_sm : ContDiff ℝ ∞ (fun t => C.γ t s) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) s).comp C.smooth
  have hu_eq : (fun y : R 3 => (C.Q *ᵥ cliffordCoord 3 y) 0) =
      fun y => cylSlice C 0 (y 0) + cylSlice C 1 (y 1) + cylSlice C 2 (y 2) :=
    funext (cylBendCoord_eq C)
  have hu_sm : ContDiff ℝ ∞ (fun y : R 3 => (C.Q *ᵥ cliffordCoord 3 y) 0) := by
    rw [hu_eq]
    exact (((cylSlice_smooth C 0).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).add
      ((cylSlice_smooth C 1).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1))).add
      ((cylSlice_smooth C 2).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2))
  have hdu : fderiv ℝ (fun y : R 3 => (C.Q *ᵥ cliffordCoord 3 y) 0) x (basisVector j) =
      cylSliceDeriv C j (x j) := by
    rw [hu_eq]
    have hd0 : DifferentiableAt ℝ (fun y : R 3 => cylSlice C 0 (y 0)) x :=
      ((cylSlice_smooth C 0).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).differentiable (by simp) x
    have hd1 : DifferentiableAt ℝ (fun y : R 3 => cylSlice C 1 (y 1)) x :=
      ((cylSlice_smooth C 1).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ (fun y : R 3 => cylSlice C 2 (y 2)) x :=
      ((cylSlice_smooth C 2).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)).differentiable (by simp) x
    rw [((hd0.hasFDerivAt.fun_add hd1.hasFDerivAt).fun_add hd2.hasFDerivAt).fderiv]
    change fderiv ℝ (fun y : R 3 => cylSlice C 0 (y 0)) x (basisVector j) +
        fderiv ℝ (fun y : R 3 => cylSlice C 1 (y 1)) x (basisVector j) +
        fderiv ℝ (fun y : R 3 => cylSlice C 2 (y 2)) x (basisVector j) = _
    rw [fderiv_coord_comp (cylSlice_smooth C 0) 0 j x,
      fderiv_coord_comp (cylSlice_smooth C 1) 1 j x,
      fderiv_coord_comp (cylSlice_smooth C 2) 2 j x]
    fin_cases j <;> simp [(hasDerivAt_cylSlice C _ _).deriv]
  have hchain : HasFDerivAt (fun y : R 3 => C.γ ((C.Q *ᵥ cliffordCoord 3 y) 0) s)
      (deriv (fun t => C.γ t s) ((C.Q *ᵥ cliffordCoord 3 x) 0) •
        fderiv ℝ (fun y : R 3 => (C.Q *ᵥ cliffordCoord 3 y) 0) x) x :=
    (hγ_sm.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
      (hu_sm.differentiable (by simp) x).hasFDerivAt
  rw [hchain.fderiv]
  change deriv (fun t => C.γ t s) ((C.Q *ᵥ cliffordCoord 3 x) 0) *
    fderiv ℝ (fun y : R 3 => (C.Q *ᵥ cliffordCoord 3 y) 0) x (basisVector j) = _
  rw [hdu]

/-- Mixed 2nd partial derivative of coordinates `0, 1` of a cylindrical bending of `T³`. -/
lemma cylMap_mixed_01 (C : CylindricalData 6) (s : Fin 2) {i j : Fin 3} (hij : i ≠ j) (x : R 3) :
    fderiv ℝ (fun y => fderiv ℝ (fun z : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 z)) y
        (basisVector j) ⟨s.val, by omega⟩) x (basisVector i) =
      deriv (deriv (fun t => C.γ t s)) ((C.Q *ᵥ cliffordCoord 3 x) 0) *
        cylSliceDeriv C i (x i) * cylSliceDeriv C j (x j) := by
  have hfn : (fun y => fderiv ℝ (fun z : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 z)) y
        (basisVector j) ⟨s.val, by omega⟩) =
      fun y => deriv (fun t => C.γ t s) ((C.Q *ᵥ cliffordCoord 3 y) 0) * cylSliceDeriv C j (y j) :=
    funext fun y => cylMap_fderiv_01 C s y j
  rw [hfn]
  have hγ_sm : ContDiff ℝ ∞ (fun t => C.γ t s) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) s).comp C.smooth
  have hγ'_sm : ContDiff ℝ ∞ (deriv (fun t => C.γ t s)) := (contDiff_infty_iff_deriv.mp hγ_sm).2
  have hu_eq : (fun y : R 3 => (C.Q *ᵥ cliffordCoord 3 y) 0) =
      fun y => cylSlice C 0 (y 0) + cylSlice C 1 (y 1) + cylSlice C 2 (y 2) :=
    funext (cylBendCoord_eq C)
  have hu_sm : ContDiff ℝ ∞ (fun y : R 3 => (C.Q *ᵥ cliffordCoord 3 y) 0) := by
    rw [hu_eq]
    exact (((cylSlice_smooth C 0).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).add
      ((cylSlice_smooth C 1).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1))).add
      ((cylSlice_smooth C 2).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2))
  have hd1 : DifferentiableAt ℝ (fun y : R 3 => deriv (fun t => C.γ t s) ((C.Q *ᵥ cliffordCoord 3 y) 0)) x :=
    (hγ'_sm.comp hu_sm).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (fun y : R 3 => cylSliceDeriv C j (y j)) x :=
    ((cylSliceDeriv_smooth C j).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j)).differentiable (by simp) x
  rw [(hd1.hasFDerivAt.fun_mul hd2.hasFDerivAt).fderiv]
  change deriv (fun t => C.γ t s) ((C.Q *ᵥ cliffordCoord 3 x) 0) *
      fderiv ℝ (fun y : R 3 => cylSliceDeriv C j (y j)) x (basisVector i) +
    cylSliceDeriv C j (x j) *
      fderiv ℝ (fun y : R 3 => deriv (fun t => C.γ t s) ((C.Q *ᵥ cliffordCoord 3 y) 0)) x (basisVector i) = _
  rw [fderiv_coord_comp (cylSliceDeriv_smooth C j) j i x, ite_eq_right hij, mul_zero, zero_add]
  have hchain : HasFDerivAt
      (fun y : R 3 => deriv (fun t => C.γ t s) ((C.Q *ᵥ cliffordCoord 3 y) 0))
      (deriv (deriv (fun t => C.γ t s)) ((C.Q *ᵥ cliffordCoord 3 x) 0) •
        fderiv ℝ (fun y : R 3 => (C.Q *ᵥ cliffordCoord 3 y) 0) x) x :=
    (hγ'_sm.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
      (hu_sm.differentiable (by simp) x).hasFDerivAt
  rw [hchain.fderiv]
  change cylSliceDeriv C j (x j) *
    (deriv (deriv (fun t => C.γ t s)) ((C.Q *ᵥ cliffordCoord 3 x) 0) *
      fderiv ℝ (fun y : R 3 => (C.Q *ᵥ cliffordCoord 3 y) 0) x (basisVector i)) = _
  have hdu : fderiv ℝ (fun y : R 3 => (C.Q *ᵥ cliffordCoord 3 y) 0) x (basisVector i) =
      cylSliceDeriv C i (x i) := by
    rw [hu_eq]
    have h0 : DifferentiableAt ℝ (fun y : R 3 => cylSlice C 0 (y 0)) x :=
      ((cylSlice_smooth C 0).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).differentiable (by simp) x
    have h1 : DifferentiableAt ℝ (fun y : R 3 => cylSlice C 1 (y 1)) x :=
      ((cylSlice_smooth C 1).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y : R 3 => cylSlice C 2 (y 2)) x :=
      ((cylSlice_smooth C 2).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)).differentiable (by simp) x
    rw [((h0.hasFDerivAt.fun_add h1.hasFDerivAt).fun_add h2.hasFDerivAt).fderiv]
    change fderiv ℝ (fun y : R 3 => cylSlice C 0 (y 0)) x (basisVector i) +
        fderiv ℝ (fun y : R 3 => cylSlice C 1 (y 1)) x (basisVector i) +
        fderiv ℝ (fun y : R 3 => cylSlice C 2 (y 2)) x (basisVector i) = _
    rw [fderiv_coord_comp (cylSlice_smooth C 0) 0 i x,
      fderiv_coord_comp (cylSlice_smooth C 1) 1 i x,
      fderiv_coord_comp (cylSlice_smooth C 2) 2 i x]
    fin_cases i <;> simp [(hasDerivAt_cylSlice C _ _).deriv]
  rw [hdu]; ring

/-- Mixed 2nd partial derivative of coordinates `r ≥ 2` of a cylindrical bending of `T³` vanishes. -/
lemma cylMap_mixed_ge2 (C : CylindricalData 6) {i j : Fin 3} (hij : i ≠ j) (x : R 3)
    {r : Fin 7} (hr : 2 ≤ r.val) :
    fderiv ℝ (fun y => fderiv ℝ (fun z : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 z)) y
        (basisVector j) r) x (basisVector i) = 0 := by
  have h1 (y : R 3) : fderiv ℝ (fun z : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 z)) y
        (basisVector j) r =
      ∑ m : Fin 6, C.Q ⟨r.val - 1, by omega⟩ m * fderiv ℝ (cliffordCoord 3) y (basisVector j) m := by
    have hsm : ContDiff ℝ ∞ (fun z : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 z)) :=
      cylMap_smooth C
    have hproj : fderiv ℝ (fun z : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 z)) y
          (basisVector j) r =
        fderiv ℝ (fun z : R 3 => ∑ m : Fin 6, C.Q ⟨r.val - 1, by omega⟩ m * cliffordCoord 3 z m) y
          (basisVector j) := by
      have hfn : (fun z : R 3 => ∑ m : Fin 6, C.Q ⟨r.val - 1, by omega⟩ m * cliffordCoord 3 z m) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) r) ∘
            (fun z : R 3 => cylindricalMap (by norm_num) C (cliffordCoord 3 z)) := by
        funext z
        have h0 : r ≠ 0 := by intro h; subst h; omega
        have h1' : r.val ≠ 1 := by omega
        simp [cylindricalMap, h0, h1', Matrix.mulVec, dotProduct]
      rw [hfn]
      have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) r).hasFDerivAt.comp y
        (hsm.differentiable (by simp) y).hasFDerivAt).fderiv
      rw [hd]; rfl
    rw [hproj]
    have hsum_d : HasFDerivAt
        (fun z : R 3 => ∑ m : Fin 6, C.Q ⟨r.val - 1, by omega⟩ m * cliffordCoord 3 z m)
        (∑ m : Fin 6, C.Q ⟨r.val - 1, by omega⟩ m •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) m).comp
            (fderiv ℝ (cliffordCoord 3) y))) y := by
      refine HasFDerivAt.fun_sum fun m _ => ?_
      have hc := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) m).hasFDerivAt.comp y
        ((cliffordCoord_smooth 3).differentiable (by simp) y).hasFDerivAt)
      exact hc.const_mul (C.Q ⟨r.val - 1, by omega⟩ m)
    rw [hsum_d.fderiv]
    have hsum_app (f : Fin 6 → R 3 →L[ℝ] ℝ) : (∑ m, f m) (basisVector j) = ∑ m, f m (basisVector j) := by
      exact map_sum (ContinuousLinearMap.apply ℝ ℝ (basisVector j)) f Finset.univ
    rw [hsum_app]
    refine Finset.sum_congr rfl fun m _ => rfl
  simp_rw [h1]
  have hsum_d2 : HasFDerivAt
      (fun y : R 3 => ∑ m : Fin 6, C.Q ⟨r.val - 1, by omega⟩ m *
        fderiv ℝ (cliffordCoord 3) y (basisVector j) m)
      (∑ m : Fin 6, C.Q ⟨r.val - 1, by omega⟩ m •
        fderiv ℝ (fun y => fderiv ℝ (cliffordCoord 3) y (basisVector j) m) x) x := by
    refine HasFDerivAt.fun_sum fun m _ => ?_
    have hsm : ContDiff ℝ ∞ (fun y => fderiv ℝ (cliffordCoord 3) y (basisVector j) m) :=
      (contDiff_apply ℝ (fun _ : Fin 6 => ℝ) m).comp
        ((ContinuousLinearMap.apply ℝ (R 6) (basisVector j)).contDiff.comp
          ((cliffordCoord_smooth 3).fderiv_right (by simp)))
    exact (hsm.differentiable (by simp) x).hasFDerivAt.const_mul (C.Q ⟨r.val - 1, by omega⟩ m)
  rw [hsum_d2.fderiv]
  have hsum_app (f : Fin 6 → R 3 →L[ℝ] ℝ) : (∑ m, f m) (basisVector i) = ∑ m, f m (basisVector i) := by
    exact map_sum (ContinuousLinearMap.apply ℝ ℝ (basisVector i)) f Finset.univ
  rw [hsum_app]
  refine Finset.sum_eq_zero fun m _ => ?_
  change C.Q ⟨r.val - 1, by omega⟩ m *
    fderiv ℝ (fun y => fderiv ℝ (cliffordCoord 3) y (basisVector j) m) x (basisVector i) = 0
  rw [cliffordCoord_mixed_zero hij, mul_zero]

/-- For EVERY cylindrical isometric bending `C : CylindricalData 6` of `ℝ⁶ → ℝ⁷`,
the bent flat 3-torus `T³ → ℝ⁶ → ℝ⁷` STILL admits a nontrivial smooth `2π`-periodic
symmetric adjoint kernel element (`PeriodicAdjointKernel`). -/
theorem clifford_cylinder_obstructed (C : CylindricalData 6) :
    ∃ E : R 3 → Mat 3,
      PeriodicAdjointKernel
        (fun x => cylindricalMap (by norm_num) C (Torus.clifford 3 (Torus.expMap 3 x))) E := by
  have hf_eq : (fun x => cylindricalMap (by norm_num) C (Torus.clifford 3 (Torus.expMap 3 x))) =
      fun x => cylindricalMap (by norm_num) C (cliffordCoord 3 x) :=
    funext fun x => congrArg _ (clifford_expMap_eq 3 x)
  rw [hf_eq]
  let f : R 3 → R 7 := fun x => cylindricalMap (by norm_num) C (cliffordCoord 3 x)
  have hf_sm : ContDiff ℝ ∞ f := cylMap_smooth C
  have hpart_sm (j : Fin 3) (r : Fin 7) :
      ContDiff ℝ ∞ (fun y => fderiv ℝ f y (basisVector j) r) :=
    (contDiff_apply ℝ (fun _ : Fin 7 => ℝ) r).comp
      ((ContinuousLinearMap.apply ℝ (R 7) (basisVector j)).contDiff.comp (hf_sm.fderiv_right (by simp)))
  by_cases hv2 : ∀ t : ℝ, cylSliceDeriv C 2 t = 0
  · -- Case 1: `v₂ ≡ 0`, so constant `E₀₂ = E₂₀ = 1` kills `L_f*` identically!
    refine ⟨offDiagConst (0 : Fin 3) (2 : Fin 3), ⟨contDiff_const, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro x i j
      simp only [offDiagConst]
      congr 1; exact propext (by tauto)
    · refine ⟨0, fun h0 => ?_⟩
      have h1 := congrFun (congrFun h0 0) 2
      simp [offDiagConst] at h1
    · intro x r
      unfold adjointOp
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
      · have hconst : (fun y => offDiagConst (0 : Fin 3) (2 : Fin 3) y i j *
            fderiv ℝ f y (basisVector j) r) = fun y => fderiv ℝ f y (basisVector j) r := by
          funext y; simp [offDiagConst, hij]
        rw [hconst]
        have hne : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        by_cases hr2 : 2 ≤ r.val
        · exact cylMap_mixed_ge2 C hne x hr2
        · let s : Fin 2 := ⟨r.val, by omega⟩
          have hrs : r = ⟨s.val, by omega⟩ := Fin.ext rfl
          rw [hrs, cylMap_mixed_01 C s hne x]
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hv2]
      · have hzero : (fun y => offDiagConst (0 : Fin 3) (2 : Fin 3) y i j *
            fderiv ℝ f y (basisVector j) r) = fun _ => 0 := by
          funext y; simp [offDiagConst, hij]
        rw [hzero, fderiv_const_apply]; rfl
  · -- Case 2: `∃ t₂, v₂ t₂ ≠ 0`. Take `E₀₁ = E₁₀ = v₂(x₂)`, `E₀₂ = E₂₀ = -v₁(x₁)`, rest `0`!
    push Not at hv2
    obtain ⟨t₂, ht₂⟩ := hv2
    let E : R 3 → Mat 3 := fun x i j =>
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then cylSliceDeriv C 2 (x 2)
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -cylSliceDeriv C 1 (x 1)
      else 0
    refine ⟨E, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · -- `ContDiff ℝ ∞ E`
      refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
      dsimp only [E]
      split_ifs
      · exact (cylSliceDeriv_smooth C 2).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)
      · exact ((cylSliceDeriv_smooth C 1).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)).neg
      · exact contDiff_const
    · -- Symmetry
      intro x i j
      fin_cases i <;> fin_cases j <;> simp [E]
    · -- Nonzero at `x = (0, 0, t₂)`
      refine ⟨fun k => if k = 2 then t₂ else 0, fun h0 => ?_⟩
      have h1 := congrFun (congrFun h0 0) 1
      simp [E] at h1
      exact ht₂ h1
    · -- `adjointOp f E x r = 0`
      intro x r
      unfold adjointOp
      rw [Fin.sum_univ_three]
      simp_rw [Fin.sum_univ_three]
      -- Simplify the 5 identically zero entries of `E`
      have hz00 : fderiv ℝ (fun y => E y 0 0 * fderiv ℝ f y (basisVector 0) r) x (basisVector 0) = 0 := by
        have hfn : (fun y => E y 0 0 * fderiv ℝ f y (basisVector 0) r) = fun _ => 0 := by
          funext y; simp [E]
        rw [hfn, fderiv_const_apply]; rfl
      have hz11 : fderiv ℝ (fun y => E y 1 1 * fderiv ℝ f y (basisVector 1) r) x (basisVector 1) = 0 := by
        have hfn : (fun y => E y 1 1 * fderiv ℝ f y (basisVector 1) r) = fun _ => 0 := by
          funext y; simp [E]
        rw [hfn, fderiv_const_apply]; rfl
      have hz22 : fderiv ℝ (fun y => E y 2 2 * fderiv ℝ f y (basisVector 2) r) x (basisVector 2) = 0 := by
        have hfn : (fun y => E y 2 2 * fderiv ℝ f y (basisVector 2) r) = fun _ => 0 := by
          funext y; simp [E]
        rw [hfn, fderiv_const_apply]; rfl
      have hz12 : fderiv ℝ (fun y => E y 1 2 * fderiv ℝ f y (basisVector 2) r) x (basisVector 1) = 0 := by
        have hfn : (fun y => E y 1 2 * fderiv ℝ f y (basisVector 2) r) = fun _ => 0 := by
          funext y; simp [E]
        rw [hfn, fderiv_const_apply]; rfl
      have hz21 : fderiv ℝ (fun y => E y 2 1 * fderiv ℝ f y (basisVector 1) r) x (basisVector 2) = 0 := by
        have hfn : (fun y => E y 2 1 * fderiv ℝ f y (basisVector 1) r) = fun _ => 0 := by
          funext y; simp [E]
        rw [hfn, fderiv_const_apply]; rfl
      -- Product rule for the 4 nonzero off-diagonal entries: `∂_i E_{ij} = 0`!
      have hterm {i j k : Fin 3} (hik : i ≠ k) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
          (hEij : ∀ y, E y i j = g (y k)) :
          fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) r) x (basisVector i) =
            g (x k) * fderiv ℝ (fun y => fderiv ℝ f y (basisVector j) r) x (basisVector i) := by
        have hfn : (fun y => E y i j * fderiv ℝ f y (basisVector j) r) =
            fun y => g (y k) * fderiv ℝ f y (basisVector j) r := funext fun y => by rw [hEij y]
        rw [hfn]
        have hd1 : DifferentiableAt ℝ (fun y : R 3 => g (y k)) x :=
          (hg.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k)).differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (basisVector j) r) x :=
          (hpart_sm j r).differentiable (by simp) x
        rw [(hd1.hasFDerivAt.fun_mul hd2.hasFDerivAt).fderiv]
        change g (x k) * fderiv ℝ (fun y => fderiv ℝ f y (basisVector j) r) x (basisVector i) +
          fderiv ℝ f x (basisVector j) r * fderiv ℝ (fun y : R 3 => g (y k)) x (basisVector i) = _
        rw [fderiv_coord_comp hg k i x, ite_eq_right hik, mul_zero, add_zero]
      have h01 := hterm (i := 0) (j := 1) (k := 2) (by decide) (cylSliceDeriv_smooth C 2)
        (fun y => by simp [E])
      have h10 := hterm (i := 1) (j := 0) (k := 2) (by decide) (cylSliceDeriv_smooth C 2)
        (fun y => by simp [E])
      have h02 := hterm (i := 0) (j := 2) (k := 1) (by decide) (cylSliceDeriv_smooth C 1).neg
        (fun y => by simp [E])
      have h20 := hterm (i := 2) (j := 0) (k := 1) (by decide) (cylSliceDeriv_smooth C 1).neg
        (fun y => by simp [E])
      rw [hz00, hz11, hz22, hz12, hz21, h01, h10, h02, h20]
      by_cases hr2 : 2 ≤ r.val
      · rw [cylMap_mixed_ge2 C (by decide) x hr2, cylMap_mixed_ge2 C (by decide) x hr2,
          cylMap_mixed_ge2 C (by decide) x hr2, cylMap_mixed_ge2 C (by decide) x hr2]
        ring
      · let s : Fin 2 := ⟨r.val, by omega⟩
        have hrs : r = ⟨s.val, by omega⟩ := Fin.ext rfl
        rw [hrs, cylMap_mixed_01 C s (by decide) x, cylMap_mixed_01 C s (by decide) x,
          cylMap_mixed_01 C s (by decide) x, cylMap_mixed_01 C s (by decide) x]
        ring
    · -- `2π`-periodicity of `E`
      intro x k
      funext i j
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [E, basisVector, cylSliceDeriv_periodic]

-- ============================================================================
-- Part 4: Non-Planar Global Flat Embedding `T³ → ℝ⁷` Arbitrarily C^∞-Close to Clifford
-- ============================================================================

/-- Exact trigonometric unit-speed non-planar closed curve `γ_ε : ℝ → ℝ³`
with `γ_0(t) = (cos t, sin t, 0)` and `|γ'_ε(t)| = 1` identically. -/
def waveCurve (ε t : ℝ) : R 3 :=
  ![((1 + Real.cos ε) / 2) * Real.cos t + ((1 - Real.cos ε) / 6) * Real.cos (3 * t),
    ((1 + Real.cos ε) / 2) * Real.sin t - ((1 - Real.cos ε) / 6) * Real.sin (3 * t),
    (Real.sin ε / 2) * Real.sin (2 * t)]

lemma waveCurve_smooth (ε : ℝ) : ContDiff ℝ ∞ (waveCurve ε) := by
  refine contDiff_pi.mpr fun r => ?_
  fin_cases r
  · change ContDiff ℝ ∞ (fun t => ((1 + Real.cos ε) / 2) * Real.cos t +
      ((1 - Real.cos ε) / 6) * Real.cos (3 * t))
    exact (contDiff_const.mul Real.contDiff_cos).add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  · change ContDiff ℝ ∞ (fun t => ((1 + Real.cos ε) / 2) * Real.sin t -
      ((1 - Real.cos ε) / 6) * Real.sin (3 * t))
    exact (contDiff_const.mul Real.contDiff_sin).sub
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  · change ContDiff ℝ ∞ (fun t => (Real.sin ε / 2) * Real.sin (2 * t))
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

lemma waveCurve_periodic (ε t : ℝ) : waveCurve ε (t + 2 * Real.pi) = waveCurve ε t := by
  funext r
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  have h3 : 3 * (t + 2 * Real.pi) = 3 * t + ((3 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  fin_cases r
  · change ((1 + Real.cos ε) / 2) * Real.cos (t + 2 * Real.pi) +
      ((1 - Real.cos ε) / 6) * Real.cos (3 * (t + 2 * Real.pi)) =
      ((1 + Real.cos ε) / 2) * Real.cos t + ((1 - Real.cos ε) / 6) * Real.cos (3 * t)
    rw [Real.cos_add_two_pi, h3, Real.cos_add_nat_mul_two_pi]
  · change ((1 + Real.cos ε) / 2) * Real.sin (t + 2 * Real.pi) -
      ((1 - Real.cos ε) / 6) * Real.sin (3 * (t + 2 * Real.pi)) =
      ((1 + Real.cos ε) / 2) * Real.sin t - ((1 - Real.cos ε) / 6) * Real.sin (3 * t)
    rw [Real.sin_add_two_pi, h3, Real.sin_add_nat_mul_two_pi]
  · change (Real.sin ε / 2) * Real.sin (2 * (t + 2 * Real.pi)) =
      (Real.sin ε / 2) * Real.sin (2 * t)
    rw [h2, Real.sin_add_nat_mul_two_pi]

lemma waveCurve_deriv (ε t : ℝ) :
    HasDerivAt (fun s => waveCurve ε s 0)
      (-((1 + Real.cos ε) / 2) * Real.sin t - ((1 - Real.cos ε) / 2) * Real.sin (3 * t)) t ∧
    HasDerivAt (fun s => waveCurve ε s 1)
      (((1 + Real.cos ε) / 2) * Real.cos t - ((1 - Real.cos ε) / 2) * Real.cos (3 * t)) t ∧
    HasDerivAt (fun s => waveCurve ε s 2) (Real.sin ε * Real.cos (2 * t)) t := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (Real.hasDerivAt_cos t).const_mul ((1 + Real.cos ε) / 2)
    have h3 : HasDerivAt (fun s => Real.cos (3 * s)) (-Real.sin (3 * t) * 3) t :=
      (Real.hasDerivAt_cos (3 * t)).comp t ((hasDerivAt_id t).const_mul 3 |>.congr_deriv (mul_one 3))
    exact (h1.fun_add (h3.const_mul ((1 - Real.cos ε) / 6))).congr_deriv (by ring)
  · have h1 := (Real.hasDerivAt_sin t).const_mul ((1 + Real.cos ε) / 2)
    have h3 : HasDerivAt (fun s => Real.sin (3 * s)) (Real.cos (3 * t) * 3) t :=
      (Real.hasDerivAt_sin (3 * t)).comp t ((hasDerivAt_id t).const_mul 3 |>.congr_deriv (mul_one 3))
    exact (h1.fun_sub (h3.const_mul ((1 - Real.cos ε) / 6))).congr_deriv (by ring)
  · have h2 : HasDerivAt (fun s => Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
      (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2 |>.congr_deriv (mul_one 2))
    exact (h2.const_mul (Real.sin ε / 2)).congr_deriv (by ring)

lemma waveCurve_unit_speed (ε t : ℝ) :
    (deriv (fun s => waveCurve ε s 0) t) ^ 2 +
    (deriv (fun s => waveCurve ε s 1) t) ^ 2 +
    (deriv (fun s => waveCurve ε s 2) t) ^ 2 = 1 := by
  obtain ⟨h0, h1, h2⟩ := waveCurve_deriv ε t
  rw [h0.deriv, h1.deriv, h2.deriv]
  have hsin3 : Real.sin (3 * t) = 3 * Real.sin t - 4 * Real.sin t ^ 3 := Real.sin_three_mul t
  have hcos3 : Real.cos (3 * t) = 4 * Real.cos t ^ 3 - 3 * Real.cos t := Real.cos_three_mul t
  have hcos2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
  have hst : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  have hse : Real.sin ε ^ 2 = 1 - Real.cos ε ^ 2 := by linarith [Real.sin_sq_add_cos_sq ε]
  rw [hsin3, hcos3, hcos2]
  have hf1 : (-((1 + Real.cos ε) / 2) * Real.sin t - (1 - Real.cos ε) / 2 *
      (3 * Real.sin t - 4 * Real.sin t ^ 3)) ^ 2 =
      Real.sin t ^ 2 * ((1 + Real.cos ε) / 2 + (1 - Real.cos ε) / 2 * (3 - 4 * Real.sin t ^ 2)) ^ 2 := by ring
  have hf2 : (Real.sin ε * (2 * Real.cos t ^ 2 - 1)) ^ 2 =
      Real.sin ε ^ 2 * (2 * Real.cos t ^ 2 - 1) ^ 2 := by ring
  rw [hf1, hf2, hst, hse]
  ring

/-- `waveCurve ε` descends to `Circle → R 3` via `Complex.arg`. -/
def waveCurveCircle (ε : ℝ) (z : Circle) : R 3 :=
  waveCurve ε (Complex.arg (z : ℂ))

lemma waveCurveCircle_exp (ε t : ℝ) : waveCurveCircle ε (Circle.exp t) = waveCurve ε t := by
  unfold waveCurveCircle
  have hdiff : Circle.exp (Complex.arg (Circle.exp t : ℂ) - t) = 1 := by
    rw [Circle.exp_sub, Torus.circle_exp_arg, div_self']
  have hce : Complex.exp ((Complex.arg (Circle.exp t : ℂ) - t : ℝ) * Complex.I) = 1 := by
    rw [← Circle.coe_exp, hdiff, Circle.coe_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hce
  have harg : Complex.arg (Circle.exp t : ℂ) = t + k * (2 * Real.pi) := by
    have h2 : ((Complex.arg (Circle.exp t : ℂ) - t : ℝ) : ℂ) * Complex.I =
        ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hk
    have h3 : Complex.arg (Circle.exp t : ℂ) - t = k * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
    linarith
  rw [harg]
  funext r
  have h2 : 2 * (t + k * (2 * Real.pi)) = 2 * t + (2 * k : ℤ) * (2 * Real.pi) := by push_cast; ring
  have h3 : 3 * (t + k * (2 * Real.pi)) = 3 * t + (3 * k : ℤ) * (2 * Real.pi) := by push_cast; ring
  fin_cases r
  · change ((1 + Real.cos ε) / 2) * Real.cos (t + k * (2 * Real.pi)) +
      ((1 - Real.cos ε) / 6) * Real.cos (3 * (t + k * (2 * Real.pi))) =
      ((1 + Real.cos ε) / 2) * Real.cos t + ((1 - Real.cos ε) / 6) * Real.cos (3 * t)
    rw [Real.cos_add_int_mul_two_pi, h3, Real.cos_add_int_mul_two_pi]
  · change ((1 + Real.cos ε) / 2) * Real.sin (t + k * (2 * Real.pi)) -
      ((1 - Real.cos ε) / 6) * Real.sin (3 * (t + k * (2 * Real.pi))) =
      ((1 + Real.cos ε) / 2) * Real.sin t - ((1 - Real.cos ε) / 6) * Real.sin (3 * t)
    rw [Real.sin_add_int_mul_two_pi, h3, Real.sin_add_int_mul_two_pi]
  · change (Real.sin ε / 2) * Real.sin (2 * (t + k * (2 * Real.pi))) =
      (Real.sin ε / 2) * Real.sin (2 * t)
    rw [h2, Real.sin_add_int_mul_two_pi]

/-- Global injectivity of `waveCurveCircle ε` on `Circle` for `0 < Real.cos ε`. -/
lemma waveCurveCircle_injective {ε : ℝ} (hc : 0 < Real.cos ε) :
    Function.Injective (waveCurveCircle ε) := by
  intro z₁ z₂ hEq
  set t := Complex.arg (z₁ : ℂ)
  set u := Complex.arg (z₂ : ℂ)
  have h0 : waveCurve ε t 0 = waveCurve ε u 0 := congrFun hEq 0
  have h1 : waveCurve ε t 1 = waveCurve ε u 1 := congrFun hEq 1
  -- Show `(cos t - cos u)^2 + (sin t - sin u)^2 = 0` via the exact chord inequality
  set A := (1 + Real.cos ε) / 2
  set B := (1 - Real.cos ε) / 6
  have hA : 0 < A := by unfold A; linarith
  have hB : 0 ≤ B := by unfold B; linarith [Real.cos_le_one ε]
  have hAx : A * (Real.cos t - Real.cos u) = -B * (Real.cos (3 * t) - Real.cos (3 * u)) := by
    change A * Real.cos t + B * Real.cos (3 * t) = A * Real.cos u + B * Real.cos (3 * u) at h0
    linarith
  have hAy : A * (Real.sin t - Real.sin u) = B * (Real.sin (3 * t) - Real.sin (3 * u)) := by
    change A * Real.sin t - B * Real.sin (3 * t) = A * Real.sin u - B * Real.sin (3 * u) at h1
    linarith
  have hsq : A ^ 2 * ((Real.cos t - Real.cos u) ^ 2 + (Real.sin t - Real.sin u) ^ 2) =
      B ^ 2 * ((Real.cos (3 * t) - Real.cos (3 * u)) ^ 2 + (Real.sin (3 * t) - Real.sin (3 * u)) ^ 2) := by
    have hx2 : A ^ 2 * (Real.cos t - Real.cos u) ^ 2 = B ^ 2 * (Real.cos (3 * t) - Real.cos (3 * u)) ^ 2 := by
      have := congrArg (fun z => z ^ 2) hAx; linarith
    have hy2 : A ^ 2 * (Real.sin t - Real.sin u) ^ 2 = B ^ 2 * (Real.sin (3 * t) - Real.sin (3 * u)) ^ 2 := by
      have := congrArg (fun z => z ^ 2) hAy; linarith
    linarith
  -- Use `|(cos 3t - cos 3u, sin 3t - sin 3u)|² = 4 sin²(3(t-u)/2) ≤ 9 * 4 sin²((t-u)/2)`!
  have hchord (α β : ℝ) : (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
      2 * (1 - Real.cos (α - β)) := by
    rw [Real.cos_sub]
    have hα := Real.sin_sq_add_cos_sq α
    have hβ := Real.sin_sq_add_cos_sq β
    nlinarith
  rw [hchord t u, hchord (3 * t) (3 * u)] at hsq
  have h3sub : 3 * t - 3 * u = 3 * (t - u) := by ring
  rw [h3sub] at hsq
  -- Elementary identity: `1 - cos(3θ) = (1 - cos θ) * (1 + 2 cos θ)² ≤ 9 (1 - cos θ)`!
  have h1c : 1 - Real.cos (3 * (t - u)) =
      (1 - Real.cos (t - u)) * (1 + 2 * Real.cos (t - u)) ^ 2 := by
    rw [Real.cos_three_mul]; ring
  have hle9 : 1 - Real.cos (3 * (t - u)) ≤ 9 * (1 - Real.cos (t - u)) := by
    rw [h1c]
    have hc_bd : (1 + 2 * Real.cos (t - u)) ^ 2 ≤ 9 := by
      have hlo := Real.neg_one_le_cos (t - u)
      have hhi := Real.cos_le_one (t - u)
      nlinarith
    have hnn : 0 ≤ 1 - Real.cos (t - u) := by linarith [Real.cos_le_one (t - u)]
    nlinarith
  have hAB : 9 * B ^ 2 < A ^ 2 := by
    unfold A B
    nlinarith [Real.cos_le_one ε]
  have hcos_eq : Real.cos (t - u) = 1 := by
    have hnn : 0 ≤ 1 - Real.cos (t - u) := by linarith [Real.cos_le_one (t - u)]
    have h1' : A ^ 2 * (1 - Real.cos (t - u)) ≤ 9 * B ^ 2 * (1 - Real.cos (t - u)) := by
      nlinarith
    nlinarith
  have hsin_eq : Real.sin (t - u) = 0 := by
    have := Real.sin_sq_add_cos_sq (t - u)
    rw [hcos_eq] at this
    nlinarith [sq_nonneg (Real.sin (t - u))]
  have hexp_eq : Circle.exp t = Circle.exp u := by
    have hsub1 : Circle.exp (t - u) = 1 := by
      apply Subtype.ext
      rw [Circle.coe_exp, Complex.exp_mul_I, Circle.coe_one,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_eq, hsin_eq]
      simp
    rw [Circle.exp_sub] at hsub1
    exact div_eq_one.mp hsub1
  rw [← Torus.circle_exp_arg z₁, ← Torus.circle_exp_arg z₂]
  exact hexp_eq

/-- Global smooth flat embedding `waveTorus ε : Torus 3 → R 7` obtained by bending
the 3rd circle of `Torus.cliffordPad 3 7` into `waveCurveCircle ε`. -/
def waveTorus (ε : ℝ) (p : Torus 3) : R 7 :=
  ![(p.coord 0 : ℂ).re, (p.coord 0 : ℂ).im,
    (p.coord 1 : ℂ).re, (p.coord 1 : ℂ).im,
    waveCurveCircle ε (p.coord 2) 0,
    waveCurveCircle ε (p.coord 2) 1,
    waveCurveCircle ε (p.coord 2) 2]

lemma waveTorus_local (ε : ℝ) (c : Chart 3 (Torus 3)) :
    localMap (waveTorus ε) c = fun x : R 3 =>
      ![Real.cos (x 0), Real.sin (x 0), Real.cos (x 1), Real.sin (x 1),
        waveCurve ε (x 2) 0, waveCurve ε (x 2) 1, waveCurve ε (x 2) 2] := by
  obtain ⟨a, ha⟩ := c.property
  funext x r
  have hsymm : c.val.symm x = Torus.expMap 3 x := by rw [← ha]; rfl
  simp only [localMap, Function.comp_apply, hsymm, waveTorus, Torus.expMap,
    waveCurveCircle_exp, Circle.coe_exp, Complex.exp_mul_I]
  fin_cases r <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- For every `ε`, `waveTorus ε` is a smooth flat isometric immersion `T³ → ℝ⁷`. -/
lemma waveTorus_flat_immersion (ε : ℝ) :
    Immersion 3 (waveTorus ε) ∧ same (metric (waveTorus ε)) (Torus.flatTorusMetric 3) := by
  have hsm_local (c : Chart 3 (Torus 3)) : ContDiff ℝ ∞ (localMap (waveTorus ε) c) := by
    rw [waveTorus_local]
    refine contDiff_pi.mpr fun r => ?_
    fin_cases r
    · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
    · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
    · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
    · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
    · exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).comp (waveCurve_smooth ε)).comp
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)
    · exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).comp (waveCurve_smooth ε)).comp
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)
    · exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).comp (waveCurve_smooth ε)).comp
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)
  have hpart (c : Chart 3 (Torus 3)) (x : R 3) (i : Fin 3) (r : Fin 7) :
      partialMap (waveTorus ε) c x i r =
        match r.val with
        | 0 => if i = 0 then -Real.sin (x 0) else 0
        | 1 => if i = 0 then Real.cos (x 0) else 0
        | 2 => if i = 1 then -Real.sin (x 1) else 0
        | 3 => if i = 1 then Real.cos (x 1) else 0
        | 4 => if i = 2 then deriv (fun s => waveCurve ε s 0) (x 2) else 0
        | 5 => if i = 2 then deriv (fun s => waveCurve ε s 1) (x 2) else 0
        | _ => if i = 2 then deriv (fun s => waveCurve ε s 2) (x 2) else 0 := by
    have hproj : partialMap (waveTorus ε) c x i r =
        fderiv ℝ (fun y => localMap (waveTorus ε) c y r) x (basisVector i) := by
      have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) r).hasFDerivAt.comp x
        ((hsm_local c).differentiable (by simp) x).hasFDerivAt).fderiv
      exact (congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector i)) hd).symm
    rw [hproj, waveTorus_local]
    fin_cases r
    · simpa [Real.deriv_cos] using fderiv_coord_comp Real.contDiff_cos 0 i x
    · simpa [Real.deriv_sin] using fderiv_coord_comp Real.contDiff_sin 0 i x
    · simpa [Real.deriv_cos] using fderiv_coord_comp Real.contDiff_cos 1 i x
    · simpa [Real.deriv_sin] using fderiv_coord_comp Real.contDiff_sin 1 i x
    · exact fderiv_coord_comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).comp (waveCurve_smooth ε)) 2 i x
    · exact fderiv_coord_comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).comp (waveCurve_smooth ε)) 2 i x
    · exact fderiv_coord_comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).comp (waveCurve_smooth ε)) 2 i x
  have hmet_eq (c : Chart 3 (Torus 3)) (x : R 3) :
      metric (waveTorus ε) c x = Torus.flatMetric 3 := by
    funext i j
    change ∑ r : Fin 7, partialMap (waveTorus ε) c x i r * partialMap (waveTorus ε) c x j r =
      Torus.flatMetric 3 i j
    rw [Fin.sum_univ_seven]
    simp_rw [hpart]
    fin_cases i <;> fin_cases j <;> simp [Torus.flatMetric]
    · have := Real.sin_sq_add_cos_sq (x 0); nlinarith
    · have := Real.sin_sq_add_cos_sq (x 1); nlinarith
    · have := waveCurve_unit_speed ε (x 2); nlinarith
  have hcliff_eq (c : Chart 3 (Torus 3)) (x : R 3) :
      Torus.flatTorusMetric 3 c x = Torus.flatMetric 3 := by
    obtain ⟨a, ha⟩ := c.property
    have hloc : localMap (Torus.clifford 3) c = cliffordCoord 3 := by
      funext y; simp only [localMap, Function.comp_apply]
      have hsymm : c.val.symm y = Torus.expMap 3 y := by rw [← ha]; rfl
      rw [hsymm, clifford_expMap_eq]
    funext i j
    change ∑ r : Fin 6, partialMap (Torus.clifford 3) c x i r *
      partialMap (Torus.clifford 3) c x j r = Torus.flatMetric 3 i j
    simp only [partialMap, hloc]
    rw [Fin.sum_univ_six]
    simp_rw [cliffordCoord_fderiv]
    fin_cases i <;> fin_cases j <;> simp [Torus.flatMetric]
    · have := Real.sin_sq_add_cos_sq (x 0); nlinarith
    · have := Real.sin_sq_add_cos_sq (x 1); nlinarith
    · have := Real.sin_sq_add_cos_sq (x 2); nlinarith
  refine ⟨⟨fun c => (hsm_local c).contDiffOn, fun c x _ => ?_⟩, fun c x _ => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3, v i * v j * metric (waveTorus ε) c x i j =
        ∑ r : Fin 7, (fderiv ℝ (localMap (waveTorus ε) c) x v r) ^ 2 := by
      trans ∑ r : Fin 7, (∑ i : Fin 3, v i * partialMap (waveTorus ε) c x i r) *
          (∑ j : Fin 3, v j * partialMap (waveTorus ε) c x j r)
      · trans ∑ i, ∑ j, ∑ r,
            (v i * partialMap (waveTorus ε) c x i r) * (v j * partialMap (waveTorus ε) c x j r)
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          change v i * v j * (∑ r : Fin 7, partialMap (waveTorus ε) c x i r *
            partialMap (waveTorus ε) c x j r) = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
        · trans ∑ r, ∑ i, ∑ j,
              (v i * partialMap (waveTorus ε) c x i r) * (v j * partialMap (waveTorus ε) c x j r)
          · calc
              ∑ i, ∑ j, ∑ r, (v i * partialMap (waveTorus ε) c x i r) *
                  (v j * partialMap (waveTorus ε) c x j r)
                = ∑ i, ∑ r, ∑ j, (v i * partialMap (waveTorus ε) c x i r) *
                    (v j * partialMap (waveTorus ε) c x j r) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ r, ∑ i, ∑ j, (v i * partialMap (waveTorus ε) c x i r) *
                    (v j * partialMap (waveTorus ε) c x j r) := Finset.sum_comm
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [LocalEmbed.clm_apply_coord_sum (fderiv ℝ (localMap (waveTorus ε) c) x) v r, sq]
        rfl
    rw [hv, hmet_eq] at hsum
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hsum
    rw [Fin.sum_univ_three] at hsum
    simp_rw [Fin.sum_univ_three] at hsum
    simp only [Torus.flatMetric, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hsum
    funext k
    fin_cases k
    · change v 0 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    · change v 1 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    · change v 2 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · rw [hmet_eq, hcliff_eq]

/-- For `0 < ε < π/2`, `waveTorus ε : Torus 3 → R 7` is globally injective and
genuinely 7-dimensional (not contained in any affine hyperplane of `ℝ⁷`). -/
lemma waveTorus_injective_nonplanar {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 2) :
    Function.Injective (waveTorus ε) ∧
    ¬∃ (a : R 7) (b : ℝ), a ≠ 0 ∧ ∀ p : Torus 3, ∑ r : Fin 7, a r * waveTorus ε p r = b := by
  have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  refine ⟨?_, ?_⟩
  · intro p₁ p₂ hEq
    apply Torus.ext
    funext k
    fin_cases k
    · apply Subtype.ext
      apply Complex.ext
      · exact congrFun hEq 0
      · exact congrFun hEq 1
    · apply Subtype.ext
      apply Complex.ext
      · exact congrFun hEq 2
      · exact congrFun hEq 3
    · apply waveCurveCircle_injective hc
      funext r
      fin_cases r
      · exact congrFun hEq 4
      · exact congrFun hEq 5
      · exact congrFun hEq 6
  · rintro ⟨a, b, ha, hplane⟩
    let pt (t0 t1 t2 : ℝ) : Torus 3 := Torus.expMap 3 ![t0, t1, t2]
    have hval (t0 t1 t2 : ℝ) :
        a 0 * Real.cos t0 + a 1 * Real.sin t0 + a 2 * Real.cos t1 + a 3 * Real.sin t1 +
        a 4 * waveCurve ε t2 0 + a 5 * waveCurve ε t2 1 + a 6 * waveCurve ε t2 2 = b := by
      have h := hplane (pt t0 t1 t2)
      rw [Fin.sum_univ_seven] at h
      simpa [pt, waveTorus, Torus.expMap, waveCurveCircle_exp, Circle.coe_exp,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_assoc] using h
    have hcm : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    have hsm : Real.sin (-Real.pi / 2) = -1 := by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    have ha0 : a 0 = 0 := by
      have h1 := hval 0 0 0; have h2 := hval Real.pi 0 0
      simp [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at h1 h2; linarith
    have ha1 : a 1 = 0 := by
      have h1 := hval (Real.pi / 2) 0 0; have h2 := hval (-Real.pi / 2) 0 0
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two, hcm, hsm] at h1 h2; linarith
    have ha2 : a 2 = 0 := by
      have h1 := hval 0 0 0; have h2 := hval 0 Real.pi 0
      simp [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at h1 h2; linarith
    have ha3 : a 3 = 0 := by
      have h1 := hval 0 (Real.pi / 2) 0; have h2 := hval 0 (-Real.pi / 2) 0
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two, hcm, hsm] at h1 h2; linarith
    have ha4 : a 4 = 0 := by
      have h1 := hval 0 0 0; have h2 := hval 0 0 Real.pi
      simp only [ha0, ha1, ha2, ha3, zero_mul, zero_add, add_zero, waveCurve,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      have h3pi : 3 * Real.pi = Real.pi + 2 * Real.pi := by ring
      have hc3 : Real.cos (3 * Real.pi) = -1 := by rw [h3pi, Real.cos_add_two_pi, Real.cos_pi]
      have hs3 : Real.sin (3 * Real.pi) = 0 := by rw [h3pi, Real.sin_add_two_pi, Real.sin_pi]
      have hs2 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
      simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, mul_zero, hc3, hs3, hs2,
        mul_one, mul_neg, sub_zero, add_zero] at h1 h2
      nlinarith
    have ha5 : a 5 = 0 := by
      have h1 := hval 0 0 (Real.pi / 2); have h2 := hval 0 0 (-Real.pi / 2)
      simp only [ha0, ha1, ha2, ha3, ha4, zero_mul, zero_add, add_zero, waveCurve,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      have h3p : 3 * (Real.pi / 2) = -Real.pi / 2 + 2 * Real.pi := by ring
      have h3m : 3 * (-Real.pi / 2) = Real.pi / 2 - 2 * Real.pi := by ring
      have hs3p : Real.sin (3 * (Real.pi / 2)) = -1 := by
        rw [h3p, Real.sin_add_two_pi, hsm]
      have hs3m : Real.sin (3 * (-Real.pi / 2)) = 1 := by
        rw [h3m, Real.sin_sub_two_pi, Real.sin_pi_div_two]
      have hs2p : Real.sin (2 * (Real.pi / 2)) = 0 := by
        rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
      have hs2m : Real.sin (2 * (-Real.pi / 2)) = 0 := by
        rw [show 2 * (-Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
      simp only [Real.sin_pi_div_two, hsm, hs3p, hs3m, hs2p, hs2m,
        mul_zero, mul_one, mul_neg, add_zero] at h1 h2
      nlinarith
    have ha6 : a 6 = 0 := by
      have h1 := hval 0 0 0; have h2 := hval 0 0 (Real.pi / 4)
      simp only [ha0, ha1, ha2, ha3, ha4, ha5, zero_mul, zero_add, add_zero, waveCurve,
        Matrix.cons_val] at h1 h2
      have h2p : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
      simp only [mul_zero, Real.sin_zero, h2p, Real.sin_pi_div_two, mul_one] at h1 h2
      nlinarith
    apply ha
    funext r
    fin_cases r <;> assumption

/-- For EVERY strong Whitney window `w` on `T³`, there exists a global smooth flat
isometric embedding `f : Torus 3 → R 7` arbitrarily `C^∞`-close to `cliffordPad 3 7`
whose image lies in no affine hyperplane of `ℝ⁷`. -/
theorem clifford_approx_flat_embedding (w : Window 3 (Torus 3)) :
    ∃ f : Torus 3 → R 7,
      Function.Injective f ∧ Immersion 3 f ∧
      same (metric f) (Torus.flatTorusMetric 3) ∧
      Close w (localMap (Torus.cliffordPad 3 7)) (localMap f) ∧
      ¬∃ (a : R 7) (b : ℝ), a ≠ 0 ∧ ∀ p : Torus 3, ∑ r : Fin 7, a r * f p r = b := by
  -- Decompose `localMap (cliffordPad 3 7) c - localMap (waveTorus ε) c` linearly in `(1 - cos ε)` and `sin ε`!
  let F₁ : R 3 → R 7 := fun x =>
    ![0, 0, 0, 0, (1 / 2 : ℝ) * Real.cos (x 2) - (1 / 6 : ℝ) * Real.cos (3 * x 2),
      (1 / 2 : ℝ) * Real.sin (x 2) + (1 / 6 : ℝ) * Real.sin (3 * x 2), 0]
  let F₂ : R 3 → R 7 := fun x => ![0, 0, 0, 0, 0, 0, -(1 / 2 : ℝ) * Real.sin (2 * x 2)]
  have hF₁_sm : ContDiff ℝ ∞ F₁ := by
    refine contDiff_pi.mpr fun r => ?_
    fin_cases r <;> try exact contDiff_const
    · exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2))).sub
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2))))
    · exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2))).add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2))))
  have hF₂_sm : ContDiff ℝ ∞ F₂ := by
    refine contDiff_pi.mpr fun r => ?_
    fin_cases r <;> try exact contDiff_const
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)))
  have hdiff_eq (ε : ℝ) (c : Chart 3 (Torus 3)) :
      localMap (Torus.cliffordPad 3 7) c - localMap (waveTorus ε) c =
        (1 - Real.cos ε) • F₁ + (Real.sin ε) • F₂ := by
    obtain ⟨a, ha⟩ := c.property
    funext x r
    have hsymm : c.val.symm x = Torus.expMap 3 x := by rw [← ha]; rfl
    have hcl : localMap (Torus.cliffordPad 3 7) c x = cliffordPadCoord 3 7 x := by
      simp only [localMap, Function.comp_apply, hsymm, cliffordPad_expMap_eq]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcl, waveTorus_local]
    fin_cases r <;> simp [cliffordPadCoord, cliffordCoord, waveCurve, F₁, F₂] <;> ring
  -- Only finitely many `w.K i` are nonempty since `Torus 3` is compact.
  have hfin : {i : ℕ | (w.K i ∩ (Set.univ : Set (Torus 3))).Nonempty}.Finite :=
    w.localFinite.finite_nonempty_inter_compact isCompact_univ
  let S : Finset ℕ := hfin.toFinset
  have hbound_i (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ w.K i,
      ‖jet w.order F₁ ((w.chart i).val p)‖ ≤ B ∧ ‖jet w.order F₂ ((w.chart i).val p)‖ ≤ B := by
    have hcomp : IsCompact ((w.chart i).val '' w.K i) :=
      (w.compact i).image_of_continuousOn ((w.chart i).val.continuousOn.mono (w.inside i))
    obtain ⟨B₁, hB₁, h1⟩ := compact_control hcomp (fun _ _ => hF₁_sm.contDiffAt) w.order
    obtain ⟨B₂, hB₂, h2⟩ := compact_control hcomp (fun _ _ => hF₂_sm.contDiffAt) w.order
    refine ⟨max B₁ B₂, by linarith [le_max_left B₁ B₂], fun p hp =>
      ⟨(control_iff.mp (h1 _ ⟨p, hp, rfl⟩)).trans (le_max_left _ _),
       (control_iff.mp (h2 _ ⟨p, hp, rfl⟩)).trans (le_max_right _ _)⟩⟩
  choose Bi hBi_nn hBi using hbound_i
  -- Pick `ε ∈ (0, π/2)` so `(2 * ε) * Bi i < w.eps i` for all `i ∈ S`.
  let δs : Finset ℝ := S.image (fun i => w.eps i / (2 * Bi i + 1))
  let m : ℝ := min (Real.pi / 4) (if hne : δs.Nonempty then δs.min' hne / 2 else 1)
  have hm_pos : 0 < m := by
    unfold m
    refine lt_min (by positivity) ?_
    split_ifs with hne
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem δs hne)
      rw [← hi]; exact div_pos (div_pos (w.pos i) (by linarith [hBi_nn i])) two_pos
    · exact zero_lt_one
  have hm_lt_pi2 : m < Real.pi / 2 := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  obtain ⟨himm, hflat⟩ := waveTorus_flat_immersion m
  obtain ⟨hinj, hnonp⟩ := waveTorus_injective_nonplanar hm_pos hm_lt_pi2
  refine ⟨waveTorus m, hinj, himm, hflat, ?_, hnonp⟩
  intro i p hp
  have hiS : i ∈ S := hfin.mem_toFinset.mpr ⟨p, hp, trivial⟩
  have hne : δs.Nonempty := ⟨w.eps i / (2 * Bi i + 1), Finset.mem_image_of_mem _ hiS⟩
  have hm_le : m ≤ w.eps i / (2 * Bi i + 1) / 2 := by
    have h1 : m ≤ (if hne : δs.Nonempty then δs.min' hne / 2 else 1) := min_le_right _ _
    simp only [hne, ↓reduceDIte] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (Finset.min'_le δs _ (Finset.mem_image_of_mem _ hiS)) (by norm_num))
  have hcl_sm : ContDiff ℝ ∞ (localMap (Torus.cliffordPad 3 7) (w.chart i)) := by
    obtain ⟨a, ha⟩ := (w.chart i).property
    have heq : localMap (Torus.cliffordPad 3 7) (w.chart i) = cliffordPadCoord 3 7 := by
      funext y; simp only [localMap, Function.comp_apply]
      have hsymm : (w.chart i).val.symm y = Torus.expMap 3 y := by rw [← ha]; rfl
      rw [hsymm, cliffordPad_expMap_eq]
    rw [heq]; exact cliffordPadCoord_smooth 3 7
  have hw_sm : ContDiff ℝ ∞ (localMap (waveTorus m) (w.chart i)) := by
    rw [waveTorus_local]
    refine contDiff_pi.mpr fun r => ?_
    fin_cases r
    · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
    · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
    · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
    · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
    · exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).comp (waveCurve_smooth m)).comp
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)
    · exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).comp (waveCurve_smooth m)).comp
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)
    · exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).comp (waveCurve_smooth m)).comp
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)
  have h1s : ContDiffAt ℝ ∞ ((1 - Real.cos m) • F₁) ((w.chart i).val p) :=
    hF₁_sm.contDiffAt.const_smul (1 - Real.cos m)
  have h2s : ContDiffAt ℝ ∞ (Real.sin m • F₂) ((w.chart i).val p) :=
    hF₂_sm.contDiffAt.const_smul (Real.sin m)
  rw [← jet_sub hcl_sm.contDiffAt hw_sm.contDiffAt, hdiff_eq m (w.chart i), jet_add h1s h2s]
  have hsmul1 : jet w.order ((1 - Real.cos m) • F₁) ((w.chart i).val p) =
      (1 - Real.cos m) • jet w.order F₁ ((w.chart i).val p) := by
    funext j; exact iteratedFDeriv_const_smul_apply (hF₁_sm.contDiffAt.of_le (by simp))
  have hsmul2 : jet w.order (Real.sin m • F₂) ((w.chart i).val p) =
      Real.sin m • jet w.order F₂ ((w.chart i).val p) := by
    funext j; exact iteratedFDeriv_const_smul_apply (hF₂_sm.contDiffAt.of_le (by simp))
  rw [hsmul1, hsmul2]
  have h1c : |1 - Real.cos m| ≤ m := by
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.cos) (s := Set.univ)
      (fun t _ => Real.differentiableAt_cos)
      (fun t _ => by rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one t)
      convex_univ (Set.mem_univ 0) (Set.mem_univ m)
    rw [Real.cos_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, one_mul,
      abs_of_pos hm_pos, abs_sub_comm] at hlip
    exact hlip
  have hsin : |Real.sin m| ≤ m := by
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.sin) (s := Set.univ)
      (fun t _ => Real.differentiableAt_sin)
      (fun t _ => by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one t)
      convex_univ (Set.mem_univ 0) (Set.mem_univ m)
    rw [Real.sin_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_pos hm_pos] at hlip
    exact hlip
  have htri : ‖(1 - Real.cos m) • jet w.order F₁ ((w.chart i).val p) +
      Real.sin m • jet w.order F₂ ((w.chart i).val p)‖ ≤ (2 * m) * Bi i := by
    calc
      ‖(1 - Real.cos m) • jet w.order F₁ ((w.chart i).val p) +
          Real.sin m • jet w.order F₂ ((w.chart i).val p)‖
        ≤ ‖(1 - Real.cos m) • jet w.order F₁ ((w.chart i).val p)‖ +
          ‖Real.sin m • jet w.order F₂ ((w.chart i).val p)‖ := norm_add_le _ _
      _ = |1 - Real.cos m| * ‖jet w.order F₁ ((w.chart i).val p)‖ +
          |Real.sin m| * ‖jet w.order F₂ ((w.chart i).val p)‖ := by
            simp [norm_smul, Real.norm_eq_abs]
      _ ≤ m * Bi i + m * Bi i :=
            add_le_add (mul_le_mul h1c (hBi i p hp).1 (norm_nonneg _) (le_of_lt hm_pos))
              (mul_le_mul hsin (hBi i p hp).2 (norm_nonneg _) (le_of_lt hm_pos))
      _ = (2 * m) * Bi i := by ring
  have h2m_lt : (2 * m) * Bi i < w.eps i := by
    have hpos_d : 0 < 2 * Bi i + 1 := by linarith [hBi_nn i]
    have h2m_le : 2 * m ≤ w.eps i / (2 * Bi i + 1) := by linarith
    calc
      (2 * m) * Bi i ≤ (w.eps i / (2 * Bi i + 1)) * Bi i :=
        mul_le_mul_of_nonneg_right h2m_le (hBi_nn i)
      _ < (w.eps i / (2 * Bi i + 1)) * (2 * Bi i + 1) :=
        mul_lt_mul_of_pos_left (by linarith [hBi_nn i]) (div_pos (w.pos i) hpos_d)
      _ = w.eps i := div_mul_cancel₀ _ (ne_of_gt hpos_d)
  exact lt_of_le_of_lt htri h2m_lt

end Gromov.LocalDecomp.TorusObstruct
end
