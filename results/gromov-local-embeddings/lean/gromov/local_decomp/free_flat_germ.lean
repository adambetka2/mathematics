module

public import gromov.local_decomp.flat_germ_one
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
Unconditional global smooth flat FREE germs `f₀ : ℝⁿ → ℝ^{s_n + n}` for ALL `n ≥ 1`,
together with the general order-2 algebraic right-inverse `freeMachine n q : Machine n q 2`
for any free immersion `ℝⁿ → ℝ^q` (also reused for global flat tori `Tⁿ → ℝ^{2n²}`
in `torus_perturb.lean`).

Construction (`bend` trick): for any unit vector `u ∈ ℝ^m`,
  `bend u y = (y + (sin(u·y) - u·y) u, 1 - cos(u·y)) : ℝ^m → ℝ^{m+1}`
is a global smooth exact isometry with `bend u 0 = 0`, `D(bend u)_0(v) = (v, 0)`,
and `D²(bend u)_0(v, w) = (0, ⟨u, v⟩ ⟨u, w⟩)`. Iterating over the `s_n` canonical unit
directions `{e_i} ∪ {(e_i + e_j)/√2 : i < j}` yields a global smooth flat map
`freeFlatMap n : ℝⁿ → ℝ^{s_n + n}` whose first and second derivatives at `0` span `ℝ^{s_n + n}`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Matrix
open Filter Metric Set Topology
open Gromov Gromov.Jets Gromov.Targets Gromov.Nash

namespace Gromov.LocalDecomp.FreeFlatGerm

-- ============================================================================
-- Part 1: General order-2 `freeMachine n q : Machine n q 2` for free maps
-- ============================================================================

/-- Row index type for the combined 1st+2nd derivative matrix `[∂_i X; ∂_i ∂_j X]`. -/
abbrev FreeIdx (n : ℕ) := Fin n ⊕ SymSlot n

/-- Symmetrized 2nd-order jet evaluation on `SymSlot n`, well-defined for arbitrary
bilinear maps `M : Layer n (R q) 2`. -/
def symEval2 {n q : ℕ} (M : Layer n (R q) 2) (p : SymSlot n) (r : Fin q) : ℝ :=
  Sym2.lift ⟨fun i j =>
    (1 / 2 : ℝ) * (M ![basisVector i, basisVector j] r + M ![basisVector j, basisVector i] r),
    fun i j => by ring⟩ p

/-- The `(n + s_n) × q` matrix of 1st and symmetrized 2nd derivatives extracted from a 2-jet. -/
def freeMat {n q : ℕ} (z : Tower n 2 (R q)) : Matrix (FreeIdx n) (Fin q) ℝ :=
  Matrix.of fun idx r =>
    match idx with
    | Sum.inl i => (z ⟨1, by decide⟩) ![basisVector i] r
    | Sum.inr p => symEval2 (z ⟨2, by decide⟩) p r

/-- The `(n + s_n) × (n + s_n)` Gram matrix `A * Aᵀ` of the 1st+2nd derivative rows. -/
def freeGram {n q : ℕ} (z : Tower n 2 (R q)) : Matrix (FreeIdx n) (FreeIdx n) ℝ :=
  freeMat z * (freeMat z)ᵀ

/-- Open domain of free 2-jets where `det(A * Aᵀ) ≠ 0`. -/
def freeDomain (n q : ℕ) : Set (Tower n 2 (R q)) :=
  { z | (freeGram z).det ≠ 0 }

/-- Linear RHS vector `(0, -½ sym(h₀))` extracted from the 0-th jet of a 2-tensor tower. -/
def freeRhs {n : ℕ} (H : Tower n 2 (Mat n)) : FreeIdx n → ℝ :=
  fun idx =>
    match idx with
    | Sum.inl _ => 0
    | Sum.inr p =>
      Sym2.lift ⟨fun i j => -(1 / 4 : ℝ) * (H ⟨0, by decide⟩ ![] i j + H ⟨0, by decide⟩ ![] j i),
        fun i j => by ring⟩ p

lemma freeRhs_add {n : ℕ} (H₁ H₂ : Tower n 2 (Mat n)) :
    freeRhs (H₁ + H₂) = freeRhs H₁ + freeRhs H₂ := by
  funext idx
  cases idx with
  | inl i => simp [freeRhs]
  | inr p =>
    rcases p with ⟨i, j⟩
    change -(1 / 4 : ℝ) * ((H₁ ⟨0, by decide⟩ ![] i j + H₂ ⟨0, by decide⟩ ![] i j) +
      (H₁ ⟨0, by decide⟩ ![] j i + H₂ ⟨0, by decide⟩ ![] j i)) = _
    simp [freeRhs]; ring

lemma freeRhs_smul {n : ℕ} (c : ℝ) (H : Tower n 2 (Mat n)) :
    freeRhs (c • H) = c • freeRhs H := by
  funext idx
  cases idx with
  | inl i => simp [freeRhs]
  | inr p =>
    rcases p with ⟨i, j⟩
    change -(1 / 4 : ℝ) * (c * H ⟨0, by decide⟩ ![] i j + c * H ⟨0, by decide⟩ ![] j i) = _
    simp [freeRhs]; ring

/-- Basis continuous linear map `Tower n 2 (Mat n) →L[ℝ] R q` placing `(freeRhs H) idx`
into target coordinate `r`. -/
def freeBasisCLM (n q : ℕ) (r : Fin q) (idx : FreeIdx n) : Coef n q 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => fun s => if s = r then freeRhs H idx else 0
      map_add' := fun H₁ H₂ => by
        funext s; simp only [Pi.add_apply, freeRhs_add]; split_ifs <;> simp
      map_smul' := fun c H => by
        funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, freeRhs_smul]
        split_ifs <;> simp }

/-- The `(q × FreeIdx n)` Moore-Penrose right-inverse matrix `Aᵀ * (A * Aᵀ)⁻¹`. -/
def freeRightInv {n q : ℕ} (z : Tower n 2 (R q)) : Matrix (Fin q) (FreeIdx n) ℝ :=
  (freeMat z)ᵀ * (freeGram z)⁻¹

/-- Order-0 algebraic linear solver `H ↦ Aᵀ (A Aᵀ)⁻¹ (0, -½ h₀)` on `Tower n 2 (Mat n)`. -/
def freeCoeff (n q : ℕ) (z : Tower n 2 (R q)) : Coef n q 2 :=
  ∑ r : Fin q, ∑ idx : FreeIdx n, freeRightInv z r idx • freeBasisCLM n q r idx

lemma freeCoeff_apply (n q : ℕ) (z : Tower n 2 (R q)) (H : Tower n 2 (Mat n)) (r : Fin q) :
    freeCoeff n q z H r = ∑ idx : FreeIdx n, freeRightInv z r idx * freeRhs H idx := by
  have heval : freeCoeff n q z H =
      ∑ s : Fin q, ∑ idx : FreeIdx n, freeRightInv z s idx • freeBasisCLM n q s idx H := by
    unfold freeCoeff
    change (ContinuousLinearMap.apply ℝ (R q) H)
      (∑ s : Fin q, ∑ idx : FreeIdx n, freeRightInv z s idx • freeBasisCLM n q s idx) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    exact map_smul (ContinuousLinearMap.apply ℝ (R q) H) (freeRightInv z s idx) _
  rw [heval]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun idx _ => ?_
    simp [freeBasisCLM]
  · intro s _ hsr
    refine Finset.sum_eq_zero fun idx _ => ?_
    simp [freeBasisCLM, Ne.symm hsr]
  · intro hr; exact (hr (Finset.mem_univ _)).elim

lemma contDiff_freeMat_entry {n q : ℕ} (idx : FreeIdx n) (r : Fin q) :
    ContDiff ℝ ∞ (fun z : Tower n 2 (R q) => freeMat z idx r) := by
  let L : Tower n 2 (R q) →ₗ[ℝ] ℝ :=
    { toFun := fun z => freeMat z idx r
      map_add' := fun z₁ z₂ => by
        cases idx with
        | inl i => simp [freeMat]
        | inr p =>
          rcases p with ⟨i, j⟩
          change (1 / 2 : ℝ) * ((z₁ ⟨2, _⟩ ![basisVector i, basisVector j] r +
              z₂ ⟨2, _⟩ ![basisVector i, basisVector j] r) +
            (z₁ ⟨2, _⟩ ![basisVector j, basisVector i] r +
              z₂ ⟨2, _⟩ ![basisVector j, basisVector i] r)) = _
          simp [freeMat, symEval2]; ring
      map_smul' := fun c z => by
        cases idx with
        | inl i => simp [freeMat]
        | inr p =>
          rcases p with ⟨i, j⟩
          change (1 / 2 : ℝ) * (c * z ⟨2, _⟩ ![basisVector i, basisVector j] r +
            c * z ⟨2, _⟩ ![basisVector j, basisVector i] r) = _
          simp [freeMat, symEval2]; ring }
  exact (LinearMap.toContinuousLinearMap L).contDiff

lemma contDiff_freeGram_entry {n q : ℕ} (a b : FreeIdx n) :
    ContDiff ℝ ∞ (fun z : Tower n 2 (R q) => freeGram z a b) := by
  change ContDiff ℝ ∞ (fun z => ∑ r : Fin q, freeMat z a r * freeMat z b r)
  exact ContDiff.sum fun r _ => (contDiff_freeMat_entry a r).mul (contDiff_freeMat_entry b r)

lemma contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) :
    ContDiff ℝ ∞ (fun x => (A x).det) := by
  have heq : (fun x => (A x).det) = fun x =>
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  have hprod : ∀ s : Finset ι, ContDiff ℝ ∞ (fun x => ∏ i ∈ s, A x (σ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contDiff_const
    | insert a s ha ih =>
      have hfn : (fun x => ∏ i ∈ insert a s, A x (σ i) i) =
          fun x => A x (σ a) a * ∏ i ∈ s, A x (σ i) i := by
        funext x; exact Finset.prod_insert ha
      rw [hfn]
      exact (hA (σ a) a).mul ih
  exact hprod Finset.univ

lemma contDiff_freeGram_det {n q : ℕ} :
    ContDiff ℝ ∞ (fun z : Tower n 2 (R q) => (freeGram z).det) :=
  contDiff_matrix_det fun a b => contDiff_freeGram_entry a b

lemma freeDomain_isOpen (n q : ℕ) : IsOpen (freeDomain n q) :=
  isOpen_ne_fun contDiff_freeGram_det.continuous continuous_const

lemma contDiff_freeGram_adjugate_entry {n q : ℕ} (a b : FreeIdx n) :
    ContDiff ℝ ∞ (fun z : Tower n 2 (R q) => (freeGram z).adjugate a b) := by
  have heq : (fun z : Tower n 2 (R q) => (freeGram z).adjugate a b) =
      fun z => ((freeGram z).updateRow b (Pi.single a (1 : ℝ))).det := by
    funext z; exact Matrix.adjugate_apply (freeGram z) a b
  rw [heq]
  refine contDiff_matrix_det fun i j => ?_
  by_cases hi : i = b
  · subst hi
    have hconst : (fun z : Tower n 2 (R q) => (freeGram z).updateRow i (Pi.single a (1 : ℝ)) i j) =
        fun _ : Tower n 2 (R q) => (Pi.single a (1 : ℝ) : FreeIdx n → ℝ) j := by
      funext z; simp [Matrix.updateRow_self]
    rw [hconst]; exact contDiff_const
  · have hsame : (fun z : Tower n 2 (R q) => (freeGram z).updateRow b (Pi.single a (1 : ℝ)) i j) =
        fun z => freeGram z i j := by
      funext z; simp [Matrix.updateRow_ne hi]
    rw [hsame]; exact contDiff_freeGram_entry i j

lemma freeCoeff_smooth (n q : ℕ) :
    ContDiffOn ℝ ∞ (freeCoeff n q) (freeDomain n q) := by
  unfold freeCoeff
  refine ContDiffOn.sum fun r _ => ContDiffOn.sum fun idx _ => ?_
  refine ContDiffOn.smul (f := fun z : Tower n 2 (R q) => freeRightInv z r idx)
    (g := fun _ : Tower n 2 (R q) => freeBasisCLM n q r idx) ?_ contDiffOn_const
  have heq : EqOn (fun z : Tower n 2 (R q) => freeRightInv z r idx)
      (fun z => (freeGram z).det⁻¹ * ∑ a : FreeIdx n, freeMat z a r * (freeGram z).adjugate a idx)
      (freeDomain n q) := by
    intro z hz
    unfold freeRightInv
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Matrix.inv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Ring.inverse_eq_inv']
    ring
  refine ContDiffOn.congr ?_ heq
  refine (contDiff_freeGram_det.contDiffOn.inv fun z hz => hz).mul ?_
  exact (ContDiff.sum fun a _ =>
    (contDiff_freeMat_entry a r).mul (contDiff_freeGram_adjugate_entry a idx)).contDiffOn

-- Connection between `freeMat (jet 2 X x)` and 1st/2nd partial derivatives of `X`
lemma jet2_entry1 {n q : ℕ} {X : R n → R q} {x : R n} (_hX : Reg X x) (i : Fin n) (r : Fin q) :
    freeMat (jet 2 X x) (Sum.inl i) r = fderiv ℝ X x (basisVector i) r := by
  change (iteratedFDeriv ℝ 1 X x) ![basisVector i] r = _
  rw [iteratedFDeriv_one_apply]
  rfl

lemma jet2_entry2 {n q : ℕ} {X : R n → R q} {x : R n} (hX : Reg X x) (i j : Fin n) (r : Fin q) :
    freeMat (jet 2 X x) (Sum.inr (Sym2.mk i j)) r =
      fderiv ℝ (fun y => fderiv ℝ X y (basisVector j) r) x (basisVector i) := by
  have h2 (a b : Fin n) :
      iteratedFDeriv ℝ 2 X x ![basisVector a, basisVector b] r =
        fderiv ℝ (fun y => fderiv ℝ X y (basisVector b) r) x (basisVector a) := by
    have hiter : iteratedFDeriv ℝ 2 X x ![basisVector a, basisVector b] =
        fderiv ℝ (fderiv ℝ X) x (basisVector a) (basisVector b) := by
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [hiter]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ X) x :=
      (hX.atPt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hclm1 : HasFDerivAt (fun y => fderiv ℝ X y (basisVector b))
        ((ContinuousLinearMap.apply ℝ (R q) (basisVector b)).comp (fderiv ℝ (fderiv ℝ X) x)) x :=
      (ContinuousLinearMap.apply ℝ (R q) (basisVector b)).hasFDerivAt.comp x hdiff.hasFDerivAt
    have hclm2 : HasFDerivAt (fun y => fderiv ℝ X y (basisVector b) r)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).comp
          ((ContinuousLinearMap.apply ℝ (R q) (basisVector b)).comp (fderiv ℝ (fderiv ℝ X) x))) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).hasFDerivAt.comp x hclm1
    exact (congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector a)) hclm2.fderiv).symm
  have hsymm : iteratedFDeriv ℝ 2 X x ![basisVector j, basisVector i] =
      iteratedFDeriv ℝ 2 X x ![basisVector i, basisVector j] := by
    have hs := hX.atPt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; simp)
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact hs.eq (basisVector j) (basisVector i)
  change (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 X x ![basisVector i, basisVector j] r +
    iteratedFDeriv ℝ 2 X x ![basisVector j, basisVector i] r) = _
  rw [hsymm, h2 i j]
  ring

/-- Helper: differentiating `∑ r, ∂_i X_r(y) * V_r(y) = 0` along `basisVector j` at `x`. -/
private lemma deriv_orth_sum {n q : ℕ} {X V : R n → R q} {x : R n}
    (hX : Reg X x) (hV : Reg V x) (i j : Fin n)
    (horth : ∀ᶠ y in 𝓝 x, ∑ r : Fin q, fderiv ℝ X y (basisVector i) r * V y r = 0) :
    (∑ r : Fin q, fderiv ℝ (fun y => fderiv ℝ X y (basisVector i) r) x (basisVector j) * V x r) +
      (∑ r : Fin q, fderiv ℝ X x (basisVector i) r * fderiv ℝ V x (basisVector j) r) = 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • basisVector j) (basisVector j) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (basisVector j)).const_add x).congr_deriv (one_smul ℝ _)
  have h0 : x + (0 : ℝ) • basisVector j = x := by simp
  have hdX (r : Fin q) : DifferentiableAt ℝ (fun y => fderiv ℝ X y (basisVector i) r) x := by
    have h1 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ X y (basisVector i) r) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).contDiff.contDiffAt.comp x
        ((ContinuousLinearMap.apply ℝ (R q) (basisVector i)).contDiff.contDiffAt.comp x
          (hX.atPt.fderiv_right (m := ∞) (by simp))))
    exact h1.differentiableAt (by simp)
  have hdV (r : Fin q) : DifferentiableAt ℝ (fun y => V y r) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).contDiff.contDiffAt.comp x
      hV.atPt).differentiableAt (by simp)
  have hVproj (r : Fin q) :
      fderiv ℝ (fun y => V y r) x (basisVector j) = fderiv ℝ V x (basisVector j) r := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).hasFDerivAt.comp
      x (hV.atPt.differentiableAt (by simp)).hasFDerivAt).fderiv
    exact congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector j)) h1
  have hterm (r : Fin q) :
      HasDerivAt (fun t : ℝ => fderiv ℝ X (x + t • basisVector j) (basisVector i) r *
          V (x + t • basisVector j) r)
        (fderiv ℝ (fun y => fderiv ℝ X y (basisVector i) r) x (basisVector j) * V x r +
          fderiv ℝ X x (basisVector i) r * fderiv ℝ V x (basisVector j) r) 0 := by
    have hfX : HasFDerivAt (fun y => fderiv ℝ X y (basisVector i) r)
        (fderiv ℝ (fun y => fderiv ℝ X y (basisVector i) r) x) (x + (0 : ℝ) • basisVector j) := by
      rw [h0]; exact (hdX r).hasFDerivAt
    have hfV : HasFDerivAt (fun y => V y r)
        (fderiv ℝ (fun y => V y r) x) (x + (0 : ℝ) • basisVector j) := by
      rw [h0]; exact (hdV r).hasFDerivAt
    have ha := hfX.comp_hasDerivAt 0 hline
    have hb := hfV.comp_hasDerivAt 0 hline
    rw [hVproj r] at hb
    exact (ha.fun_mul hb).congr_deriv (by simp)
  have hsum := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) => hterm r
  have hzero : HasDerivAt
      (fun t : ℝ => ∑ r : Fin q, fderiv ℝ X (x + t • basisVector j) (basisVector i) r *
        V (x + t • basisVector j) r) 0 0 := by
    have hev : (fun t : ℝ => ∑ r : Fin q, fderiv ℝ X (x + t • basisVector j) (basisVector i) r *
        V (x + t • basisVector j) r) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hcont : ContinuousAt (fun t : ℝ => x + t • basisVector j) 0 := hline.continuousAt
      have hmem : (fun t : ℝ => x + t • basisVector j) ⁻¹'
          {y | ∑ r : Fin q, fderiv ℝ X y (basisVector i) r * V y r = 0} ∈ 𝓝 0 := by
        apply hcont.preimage_mem_nhds
        rw [h0]
        exact horth
      exact hmem
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have heq := hsum.unique hzero
  rw [Finset.sum_add_distrib] at heq
  exact heq

/-- The general order-2 algebraic right inverse `Machine n q 2` for free immersions `ℝⁿ → ℝ^q`. -/
def freeMachine (n q : ℕ) : Machine n q 2 where
  domain := freeDomain n q
  coeff := freeCoeff n q
  isOpen := freeDomain_isOpen n q
  regular := freeCoeff_smooth n q
  solves := by
    intro X h x hX hd hh hs
    let V : R n → R q := fun y => freeCoeff n q (jet 2 X y) (jet 2 h y)
    have hV : Reg V x := by
      have hreg_c : Reg (freeCoeff n q) (jet 2 X x) := by
        filter_upwards [(freeDomain_isOpen n q).eventually_mem hd] with z hz
        exact (freeCoeff_smooth n q).contDiffAt ((freeDomain_isOpen n q).mem_nhds hz)
      exact (hreg_c.comp (hX.jet_reg 2)).bilin (hh.jet_reg 2) (ContinuousLinearMap.id ℝ _)
    have hev_dom : ∀ᶠ y in 𝓝 x, jet 2 X y ∈ freeDomain n q :=
      (jet_smooth hX.atPt 2).continuousAt ((freeDomain_isOpen n q).mem_nhds hd)
    have hmat_V : ∀ᶠ y in 𝓝 x, ∀ idx : FreeIdx n,
        ∑ r : Fin q, freeMat (jet 2 X y) idx r * V y r = freeRhs (jet 2 h y) idx := by
      filter_upwards [hev_dom] with y hy idx
      have hunit : IsUnit (freeGram (jet 2 X y)).det := isUnit_iff_ne_zero.mpr hy
      have hmul_inv : freeGram (jet 2 X y) * (freeGram (jet 2 X y))⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ hunit
      calc
        ∑ r : Fin q, freeMat (jet 2 X y) idx r * V y r
          = ∑ r : Fin q, freeMat (jet 2 X y) idx r *
              ∑ b : FreeIdx n, freeRightInv (jet 2 X y) r b * freeRhs (jet 2 h y) b := by
            refine Finset.sum_congr rfl fun r _ => ?_
            exact congrArg (freeMat (jet 2 X y) idx r * ·) (freeCoeff_apply n q (jet 2 X y) (jet 2 h y) r)
        _ = ∑ b : FreeIdx n,
              (∑ r : Fin q, freeMat (jet 2 X y) idx r * freeRightInv (jet 2 X y) r b) *
                freeRhs (jet 2 h y) b := by
            simp_rw [Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ b : FreeIdx n, (1 : Matrix (FreeIdx n) (FreeIdx n) ℝ) idx b *
              freeRhs (jet 2 h y) b := by
            refine Finset.sum_congr rfl fun b _ => ?_
            congr 1
            have hentry := congrFun (congrFun hmul_inv idx) b
            have hassoc : freeMat (jet 2 X y) * freeRightInv (jet 2 X y) =
                freeGram (jet 2 X y) * (freeGram (jet 2 X y))⁻¹ := by
              unfold freeRightInv freeGram; exact (Matrix.mul_assoc _ _ _).symm
            rw [← hassoc] at hentry
            exact hentry
        _ = freeRhs (jet 2 h y) idx := by
            simp [Matrix.one_apply]
    have horth (i : Fin n) :
        ∀ᶠ y in 𝓝 x, ∑ r : Fin q, fderiv ℝ X y (basisVector i) r * V y r = 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hX, hmat_V] with y hyX hyV
      have h1 := hyV (Sum.inl i)
      simp only [freeRhs] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [jet2_entry1 hyX i r]
    have h2nd (i j : Fin n) :
        ∑ r : Fin q, fderiv ℝ (fun y => fderiv ℝ X y (basisVector i) r) x (basisVector j) * V x r =
          -(1 / 2 : ℝ) * h x i j := by
      have h1 := hmat_V.self_of_nhds (Sum.inr (Sym2.mk j i))
      have hsym := hs.self_of_nhds j i
      have h0 : jet 2 h x ⟨0, by decide⟩ ![] = h x := by
        change iteratedFDeriv ℝ 0 h x ![] = h x; simp
      have hmul : ∑ r : Fin q, freeMat (jet 2 X x) (Sum.inr (Sym2.mk j i)) r * V x r =
          ∑ r : Fin q, fderiv ℝ (fun y => fderiv ℝ X y (basisVector i) r) x (basisVector j) * V x r :=
        Finset.sum_congr rfl fun r _ => by rw [jet2_entry2 hX j i r]
      rw [← hmul, h1]
      change -(1 / 4 : ℝ) * (jet 2 h x ⟨0, by decide⟩ ![] j i +
        jet 2 h x ⟨0, by decide⟩ ![] i j) = _
      rw [h0, hsym]; ring
    funext i j
    rw [Nash.variation_eq]
    change (∑ r : Fin q, fderiv ℝ X x (basisVector i) r * fderiv ℝ V x (basisVector j) r) +
      (∑ r : Fin q, fderiv ℝ V x (basisVector i) r * fderiv ℝ X x (basisVector j) r) = h x i j
    have hA := deriv_orth_sum hX hV i j (horth i)
    have hB := deriv_orth_sum hX hV j i (horth j)
    rw [h2nd i j] at hA
    rw [h2nd j i] at hB
    have hsym := hs.self_of_nhds i j
    have hcomm : (∑ r : Fin q, fderiv ℝ V x (basisVector i) r * fderiv ℝ X x (basisVector j) r) =
        ∑ r : Fin q, fderiv ℝ X x (basisVector j) r * fderiv ℝ V x (basisVector i) r :=
      Finset.sum_congr rfl fun r _ => mul_comm _ _
    linarith

/-- Linear-independence criterion for membership in `freeDomain n q`:
`det(A * Aᵀ) ≠ 0` iff the rows of `A` are linearly independent (`Aᵀ *ᵥ v = 0 → v = 0`). -/
lemma mem_freeDomain_of_rows_indep {n q : ℕ} {z : Tower n 2 (R q)}
    (hind : ∀ v : FreeIdx n → ℝ, (∀ r : Fin q, ∑ idx : FreeIdx n, v idx * freeMat z idx r = 0) →
      v = 0) :
    z ∈ freeDomain n q := by
  change (freeGram z).det ≠ 0
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hEq
  have hzero : (freeGram z) *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hEq, sub_self]
  set v := v₁ - v₂
  have hdot : ∑ r : Fin q, (∑ idx : FreeIdx n, v idx * freeMat z idx r) ^ 2 = 0 := by
    have h0 : v ⬝ᵥ ((freeGram z) *ᵥ v) = 0 := by rw [hzero, dotProduct_zero]
    have hre : v ⬝ᵥ ((freeGram z) *ᵥ v) =
        ∑ r : Fin q, (∑ idx : FreeIdx n, v idx * freeMat z idx r) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, freeGram, Matrix.mul_apply, Matrix.transpose_apply]
      trans ∑ r : Fin q, (∑ a : FreeIdx n, v a * freeMat z a r) *
          (∑ b : FreeIdx n, v b * freeMat z b r)
      · calc
          ∑ a : FreeIdx n, v a * ∑ b : FreeIdx n, (∑ r : Fin q, freeMat z a r * freeMat z b r) * v b
            = ∑ a : FreeIdx n, ∑ b : FreeIdx n, ∑ r : Fin q, (v a * freeMat z a r) * (v b * freeMat z b r) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ a : FreeIdx n, ∑ r : Fin q, ∑ b : FreeIdx n, (v a * freeMat z a r) * (v b * freeMat z b r) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ r : Fin q, ∑ a : FreeIdx n, ∑ b : FreeIdx n, (v a * freeMat z a r) * (v b * freeMat z b r) :=
                Finset.sum_comm
          _ = ∑ r : Fin q, (∑ a : FreeIdx n, v a * freeMat z a r) *
                (∑ b : FreeIdx n, v b * freeMat z b r) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← Finset.mul_sum]
      · exact Finset.sum_congr rfl fun r _ => (sq _).symm
    linarith
  have hv_all : ∀ r : Fin q, ∑ idx : FreeIdx n, v idx * freeMat z idx r = 0 := by
    intro r
    have hle := Finset.single_le_sum (f := fun s : Fin q => (∑ idx : FreeIdx n, v idx * freeMat z idx s) ^ 2)
      (fun s _ => sq_nonneg _) (Finset.mem_univ r)
    have hsq0 : (∑ idx : FreeIdx n, v idx * freeMat z idx r) ^ 2 = 0 :=
      le_antisymm (hle.trans (le_of_eq hdot)) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp (hind v hv_all)

-- ============================================================================
-- Part 2: Elementary Isometric Bending `bend u : ℝ^m → ℝ^{m+1}`
-- ============================================================================

/-- Elementary isometric bending of `ℝ^m` into `ℝ^{m+1}` along a unit vector `u ∈ ℝ^m`:
`bend u y = (y + (sin(u·y) - u·y) u, 1 - cos(u·y))`. -/
def bend {m : ℕ} (u : R m) (y : R m) : R (m + 1) :=
  let s := ∑ k : Fin m, u k * y k
  Fin.snoc (fun k => y k + (Real.sin s - s) * u k) (1 - Real.cos s)

/-- Explicit Fréchet derivative of `bend u` at `y` applied to `v`. -/
def bendDeriv {m : ℕ} (u y v : R m) : R (m + 1) :=
  let s := ∑ k : Fin m, u k * y k
  let ds := ∑ k : Fin m, u k * v k
  Fin.snoc (fun k => v k + (Real.cos s - 1) * ds * u k) (Real.sin s * ds)

lemma bend_zero {m : ℕ} (u : R m) : bend u 0 = 0 := by
  funext r
  refine Fin.lastCases ?_ (fun k => ?_) r
  · simp [bend]
  · simp [bend]

lemma bend_smooth {m : ℕ} (u : R m) : ContDiff ℝ ∞ (bend u) := by
  have hs : ContDiff ℝ ∞ (fun y : R m => ∑ k : Fin m, u k * y k) :=
    ContDiff.sum fun k _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin m => ℝ) k)
  refine contDiff_pi.mpr fun r => ?_
  refine Fin.lastCases ?_ (fun k => ?_) r
  · have heq : (fun y : R m => bend u y (Fin.last m)) = fun y => 1 - Real.cos (∑ k, u k * y k) := by
      funext y; simp [bend]
    rw [heq]; exact contDiff_const.sub (Real.contDiff_cos.comp hs)
  · have heq : (fun y : R m => bend u y k.castSucc) =
        fun y => y k + (Real.sin (∑ j, u j * y j) - ∑ j, u j * y j) * u k := by
      funext y; simp [bend]
    rw [heq]
    exact (contDiff_apply ℝ (fun _ : Fin m => ℝ) k).add
      (((Real.contDiff_sin.comp hs).sub hs).mul contDiff_const)

lemma bend_fderiv {m : ℕ} (u y v : R m) :
    fderiv ℝ (bend u) y v = bendDeriv u y v := by
  let L : R m →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w => ∑ k : Fin m, u k * w k
        map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c w => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  have hL (w : R m) : L w = ∑ k : Fin m, u k * w k := rfl
  funext r
  have hproj : fderiv ℝ (bend u) y v r = fderiv ℝ (fun z => bend u z r) y v := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) r).hasFDerivAt.comp
      y ((bend_smooth u).differentiable (by simp) y).hasFDerivAt).fderiv
    exact (congrArg (fun T : R m →L[ℝ] ℝ => T v) h1).symm
  rw [hproj]
  refine Fin.lastCases ?_ (fun k => ?_) r
  · have hfn : (fun z : R m => bend u z (Fin.last m)) = fun z => 1 - Real.cos (L z) := by
      funext z; simp [bend, hL]
    rw [hfn]
    have hd : HasFDerivAt (fun z => 1 - Real.cos (L z)) (Real.sin (L y) • L) y := by
      have h1 : HasDerivAt (fun t => 1 - Real.cos t) (Real.sin (L y)) (L y) := by
        have := (hasDerivAt_const (L y) (1 : ℝ)).sub (Real.hasDerivAt_cos (L y))
        exact this.congr_deriv (by ring)
      exact h1.comp_hasFDerivAt y L.hasFDerivAt
    rw [hd.fderiv]
    simp [bendDeriv, hL]
  · have hfn : (fun z : R m => bend u z k.castSucc) =
        fun z => z k + (Real.sin (L z) - L z) * u k := by
      funext z; simp [bend, hL]
    rw [hfn]
    have hp : HasFDerivAt (fun z : R m => z k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).hasFDerivAt
    have hsin : HasDerivAt (fun t => (Real.sin t - t) * u k) ((Real.cos (L y) - 1) * u k) (L y) :=
      (((Real.hasDerivAt_sin (L y)).sub (hasDerivAt_id (L y))).mul_const (u k))
    have hd := (hp.fun_add (hsin.comp_hasFDerivAt y L.hasFDerivAt)).fderiv
    change fderiv ℝ (fun z => z k + (Real.sin (L z) - L z) * u k) y = _ at hd
    rw [hd]
    change v k + ((Real.cos (L y) - 1) * u k) * L v = _
    simp only [bendDeriv, Fin.snoc_castSucc, hL]; ring

lemma bend_isometry {m : ℕ} {u : R m} (hu : ∑ k : Fin m, u k * u k = 1) (y v w : R m) :
    ∑ r : Fin (m + 1), fderiv ℝ (bend u) y v r * fderiv ℝ (bend u) y w r =
      ∑ k : Fin m, v k * w k := by
  simp_rw [bend_fderiv, bendDeriv]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  set s := ∑ k : Fin m, u k * y k
  set a := ∑ k : Fin m, u k * v k
  set b := ∑ k : Fin m, u k * w k
  have h1 : (∑ k : Fin m, (v k + (Real.cos s - 1) * a * u k) * (w k + (Real.cos s - 1) * b * u k)) =
      (∑ k : Fin m, v k * w k) +
      ((Real.cos s - 1) * b) * (∑ k : Fin m, u k * v k) +
      ((Real.cos s - 1) * a) * (∑ k : Fin m, u k * w k) +
      ((Real.cos s - 1) ^ 2 * a * b) * (∑ k : Fin m, u k * u k) := by
    have hexp (k : Fin m) :
        (v k + (Real.cos s - 1) * a * u k) * (w k + (Real.cos s - 1) * b * u k) =
          v k * w k + ((Real.cos s - 1) * b) * (u k * v k) +
          ((Real.cos s - 1) * a) * (u k * w k) + ((Real.cos s - 1) ^ 2 * a * b) * (u k * u k) := by
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, hu, mul_one]
  change (∑ k : Fin m, v k * w k) + (Real.cos s - 1) * b * a + (Real.cos s - 1) * a * b +
    (Real.cos s - 1) ^ 2 * a * b + (Real.sin s * a) * (Real.sin s * b) = ∑ k : Fin m, v k * w k
  have htrig := Real.sin_sq_add_cos_sq s
  calc
    (∑ k : Fin m, v k * w k) + (Real.cos s - 1) * b * a + (Real.cos s - 1) * a * b +
        (Real.cos s - 1) ^ 2 * a * b + Real.sin s * a * (Real.sin s * b)
      = (∑ k : Fin m, v k * w k) + a * b * ((Real.sin s ^ 2 + Real.cos s ^ 2) - 1) := by ring
    _ = ∑ k : Fin m, v k * w k := by rw [htrig]; ring

lemma bend_fderiv_zero {m : ℕ} (u v : R m) :
    fderiv ℝ (bend u) 0 v = Fin.snoc v 0 := by
  rw [bend_fderiv]
  funext r
  refine Fin.lastCases ?_ (fun k => ?_) r <;> simp [bendDeriv]

lemma bend_snd_fderiv_zero {m : ℕ} (u v w : R m) (r : Fin (m + 1)) :
    fderiv ℝ (fun y => fderiv ℝ (bend u) y v r) 0 w =
      Fin.lastCases ((∑ k : Fin m, u k * v k) * (∑ k : Fin m, u k * w k)) (fun _ => 0) r := by
  let L : R m →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => ∑ k : Fin m, u k * z k
        map_add' := fun z₁ z₂ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c z => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  have hL (z : R m) : L z = ∑ k : Fin m, u k * z k := rfl
  have hL0 : L 0 = 0 := map_zero L
  simp_rw [bend_fderiv]
  refine Fin.lastCases ?_ (fun k => ?_) r
  · have hfn : (fun y : R m => bendDeriv u y v (Fin.last m)) = fun y => Real.sin (L y) * L v := by
      funext y; simp [bendDeriv, hL]
    rw [hfn]
    have h1 : HasDerivAt (fun t => Real.sin t * L v) (Real.cos (L 0) * L v) (L 0) :=
      (Real.hasDerivAt_sin (L 0)).mul_const (L v)
    have hd := (h1.comp_hasFDerivAt 0 L.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => Real.sin (L y) * L v) 0 = _ at hd
    rw [hd]
    change (Real.cos (L 0) * L v) * L w = _
    rw [hL0, Real.cos_zero, one_mul]
    simp [hL]
  · have hfn : (fun y : R m => bendDeriv u y v k.castSucc) =
        fun y => v k + (Real.cos (L y) - 1) * (L v * u k) := by
      funext y; simp only [bendDeriv, Fin.snoc_castSucc, hL]; ring
    rw [hfn]
    have h1 : HasDerivAt (fun t => v k + (Real.cos t - 1) * (L v * u k))
        ((-Real.sin (L 0)) * (L v * u k)) (L 0) := by
      have ha := ((Real.hasDerivAt_cos (L 0)).sub_const 1).mul_const (L v * u k)
      exact ((hasDerivAt_const (L 0) (v k)).add ha).congr_deriv (by ring)
    have hd := (h1.comp_hasFDerivAt 0 L.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => v k + (Real.cos (L y) - 1) * (L v * u k)) 0 = _ at hd
    rw [hd]
    change ((-Real.sin (L 0)) * (L v * u k)) * L w = _
    rw [hL0, Real.sin_zero]; simp

-- ============================================================================
-- Part 3: Iterated Isometric Bending `iterBend n k us : ℝⁿ → ℝ^{n + k}`
-- ============================================================================

/-- Zero-pad `u : R n` into `R (n + k)` by placing `u` in the first `n` coordinates. -/
def padZero {n : ℕ} (k : ℕ) (u : R n) : R (n + k) :=
  fun r => if h : r.val < n then u ⟨r.val, h⟩ else 0

lemma padZero_norm_sq {n k : ℕ} {u : R n} (hu : ∑ i : Fin n, u i * u i = 1) :
    ∑ r : Fin (n + k), padZero k u r * padZero k u r = 1 := by
  induction k with
  | zero =>
    convert hu using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [padZero]
  | succ k ih =>
    change ∑ r : Fin ((n + k) + 1), padZero (k + 1) u r * padZero (k + 1) u r = 1
    rw [Fin.sum_univ_castSucc]
    have hlast : padZero (k + 1) u (Fin.last (n + k)) = 0 := by
      unfold padZero; simp
    rw [hlast, mul_zero, add_zero]
    convert ih using 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [padZero]

/-- Iterated isometric bending along `k` unit directions `us : Fin k → R n`. -/
def iterBend (n : ℕ) : (k : ℕ) → (Fin k → R n) → (R n → R (n + k))
  | 0, _ => id
  | k + 1, us => bend (padZero k (us (Fin.last k))) ∘ iterBend n k (fun a => us a.castSucc)

lemma iterBend_smooth (n k : ℕ) (us : Fin k → R n) :
    ContDiff ℝ ∞ (iterBend n k us) := by
  induction k with
  | zero => exact contDiff_id
  | succ k ih =>
    exact (bend_smooth _).comp (ih (fun a => us a.castSucc))

lemma iterBend_zero (n k : ℕ) (us : Fin k → R n) :
    iterBend n k us 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change bend _ (iterBend n k (fun a => us a.castSucc) 0) = 0
    rw [ih, bend_zero]

lemma iterBend_flat (n k : ℕ) (us : Fin k → R n)
    (hu : ∀ a : Fin k, ∑ i : Fin n, us a i * us a i = 1) (x : R n) :
    phi (iterBend n k us) x = Torus.flatMetric n := by
  induction k with
  | zero =>
    funext i j
    change (∑ r : Fin n, fderiv ℝ id x (basisVector i) r * fderiv ℝ id x (basisVector j) r) =
      if i = j then 1 else 0
    rw [fderiv_id]
    simp only [ContinuousLinearMap.id_apply, basisVector]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [Ne.symm hri]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : r = i
      · subst h1; simp [Ne.symm h]
      · simp [h1]
  | succ k ih =>
    let F := iterBend n k (fun a => us a.castSucc)
    let u := padZero k (us (Fin.last k))
    have hF_sm := iterBend_smooth n k (fun a => us a.castSucc)
    have hB_sm := bend_smooth u
    have hcomp (i : Fin n) :
        fderiv ℝ (bend u ∘ F) x (basisVector i) =
          fderiv ℝ (bend u) (F x) (fderiv ℝ F x (basisVector i)) := by
      have h := ((hB_sm.differentiable (by simp) (F x)).hasFDerivAt.comp x
        (hF_sm.differentiable (by simp) x).hasFDerivAt).fderiv
      exact congrArg (fun L : R n →L[ℝ] R (n + k + 1) => L (basisVector i)) h
    funext i j
    change ∑ r : Fin (n + k + 1), fderiv ℝ (bend u ∘ F) x (basisVector i) r *
      fderiv ℝ (bend u ∘ F) x (basisVector j) r = Torus.flatMetric n i j
    simp_rw [hcomp]
    rw [bend_isometry (padZero_norm_sq (hu (Fin.last k)))]
    exact congrFun (congrFun (ih (fun a => us a.castSucc) (fun a => hu a.castSucc)) i) j

lemma iterBend_fderiv_zero (n k : ℕ) (us : Fin k → R n) (i : Fin n) (r : Fin (n + k)) :
    fderiv ℝ (iterBend n k us) 0 (basisVector i) r = if r.val = i.val then 1 else 0 := by
  induction k with
  | zero =>
    change fderiv ℝ id 0 (basisVector i) r = _
    rw [fderiv_id]
    simp only [ContinuousLinearMap.id_apply, basisVector, Pi.single_apply, Fin.ext_iff]
  | succ k ih =>
    let F := iterBend n k (fun a => us a.castSucc)
    let u := padZero k (us (Fin.last k))
    have hF_sm := iterBend_smooth n k (fun a => us a.castSucc)
    have hB_sm := bend_smooth u
    have hcomp : fderiv ℝ (bend u ∘ F) 0 (basisVector i) =
        fderiv ℝ (bend u) (F 0) (fderiv ℝ F 0 (basisVector i)) := by
      have h := ((hB_sm.differentiable (by simp) (F 0)).hasFDerivAt.comp 0
        (hF_sm.differentiable (by simp) 0).hasFDerivAt).fderiv
      exact congrArg (fun L : R n →L[ℝ] R (n + k + 1) => L (basisVector i)) h
    change fderiv ℝ (bend u ∘ F) 0 (basisVector i) r = _
    rw [hcomp]
    have hF0 : F 0 = 0 := iterBend_zero n k (fun a => us a.castSucc)
    rw [hF0, bend_fderiv_zero]
    refine Fin.lastCases ?_ (fun s => ?_) r
    · simp only [Fin.val_last]
      have hne : n + k ≠ i.val := by omega
      simp [hne]
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      exact ih (fun a => us a.castSucc) s

/-- Second partial derivative of `iterBend` at `0`: vanishes on the first `n` coordinates and
equals `us a i * us a j` on coordinate `n + a`. -/
lemma iterBend_snd_fderiv_zero (n k : ℕ) (us : Fin k → R n) (i j : Fin n) (r : Fin (n + k)) :
    fderiv ℝ (fun y => fderiv ℝ (iterBend n k us) y (basisVector j) r) 0 (basisVector i) =
      if h : r.val < n then 0 else us ⟨r.val - n, by omega⟩ i * us ⟨r.val - n, by omega⟩ j := by
  induction k with
  | zero =>
    have hconst : (fun y : R n => fderiv ℝ (iterBend n 0 us) y (basisVector j) r) =
        fun _ => basisVector j r := by
      funext y; change fderiv ℝ id y (basisVector j) r = _; rw [fderiv_id]; rfl
    rw [hconst, fderiv_const_apply]
    simp
  | succ k ih =>
    let F := iterBend n k (fun a => us a.castSucc)
    let u := padZero k (us (Fin.last k))
    have hF_sm := iterBend_smooth n k (fun a => us a.castSucc)
    have hB_sm := bend_smooth u
    have hgoal (r' : Fin ((n + k) + 1)) :
        fderiv ℝ (fun y => fderiv ℝ (bend u ∘ F) y (basisVector j) r') 0 (basisVector i) =
          if h : r'.val < n then 0 else us ⟨r'.val - n, by omega⟩ i * us ⟨r'.val - n, by omega⟩ j := by
      have hfn : (fun y => fderiv ℝ (bend u ∘ F) y (basisVector j) r') =
          fun y => fderiv ℝ (bend u) (F y) (fderiv ℝ F y (basisVector j)) r' := by
        funext y
        have h := ((hB_sm.differentiable (by simp) (F y)).hasFDerivAt.comp y
          (hF_sm.differentiable (by simp) y).hasFDerivAt).fderiv
        exact congrArg (fun L : R n →L[ℝ] R ((n + k) + 1) => L (basisVector j) r') h
      rw [hfn]
      have hslice_eq :
          fderiv ℝ (fun y => fderiv ℝ (bend u) (F y) (fderiv ℝ F y (basisVector j)) r') 0 (basisVector i) =
            fderiv ℝ (fun y => fderiv ℝ (bend u) y (fderiv ℝ F 0 (basisVector j)) r') 0
              (fderiv ℝ F 0 (basisVector i)) +
            fderiv ℝ (bend u) 0
              (fun s => fderiv ℝ (fun y => fderiv ℝ F y (basisVector j) s) 0 (basisVector i)) r' := by
        have hline : HasDerivAt (fun t : ℝ => t • basisVector i) (basisVector i) 0 :=
          ((hasDerivAt_id (0 : ℝ)).smul_const (basisVector i)).congr_deriv (one_smul ℝ _)
        have h0 : (0 : ℝ) • basisVector i = 0 := zero_smul ℝ _
        have hdiff_lhs : DifferentiableAt ℝ
            (fun y => fderiv ℝ (bend u) (F y) (fderiv ℝ F y (basisVector j)) r') 0 := by
          have hcomp_sm : ContDiff ℝ ∞ (fun y => fderiv ℝ (bend u ∘ F) y (basisVector j) r') :=
            ((contDiff_apply ℝ (fun _ : Fin ((n + k) + 1) => ℝ) r').comp
              ((ContinuousLinearMap.apply ℝ (R ((n + k) + 1)) (basisVector j)).contDiff.comp
                ((hB_sm.comp hF_sm).fderiv_right (by simp))))
          rw [hfn] at hcomp_sm
          exact hcomp_sm.differentiable (by simp) 0
        have hlhs_d : HasDerivAt
            (fun t : ℝ => fderiv ℝ (bend u) (F (t • basisVector i))
              (fderiv ℝ F (t • basisVector i) (basisVector j)) r')
            (fderiv ℝ (fun y => fderiv ℝ (bend u) (F y) (fderiv ℝ F y (basisVector j)) r') 0 (basisVector i)) 0 := by
          have hf : HasFDerivAt (fun y => fderiv ℝ (bend u) (F y) (fderiv ℝ F y (basisVector j)) r')
              (fderiv ℝ (fun y => fderiv ℝ (bend u) (F y) (fderiv ℝ F y (basisVector j)) r') 0)
              ((0 : ℝ) • basisVector i) := by
            rw [h0]; exact hdiff_lhs.hasFDerivAt
          exact hf.comp_hasDerivAt 0 hline
        have hF_d : HasDerivAt (fun t : ℝ => F (t • basisVector i)) (fderiv ℝ F 0 (basisVector i)) 0 := by
          have hf : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • basisVector i) := by
            rw [h0]; exact (hF_sm.differentiable (by simp) 0).hasFDerivAt
          exact hf.comp_hasDerivAt 0 hline
        have hF0 : F 0 = 0 := iterBend_zero n k _
        have hdF_coord (s : Fin (n + k)) :
            HasDerivAt (fun t : ℝ => fderiv ℝ F (t • basisVector i) (basisVector j) s)
              (fderiv ℝ (fun y => fderiv ℝ F y (basisVector j) s) 0 (basisVector i)) 0 := by
          have hsm : ContDiff ℝ ∞ (fun y => fderiv ℝ F y (basisVector j) s) :=
            ((contDiff_apply ℝ (fun _ : Fin (n + k) => ℝ) s).comp
              ((ContinuousLinearMap.apply ℝ (R (n + k)) (basisVector j)).contDiff.comp
                (hF_sm.fderiv_right (by simp))))
          have hf : HasFDerivAt (fun y => fderiv ℝ F y (basisVector j) s)
              (fderiv ℝ (fun y => fderiv ℝ F y (basisVector j) s) 0) ((0 : ℝ) • basisVector i) := by
            rw [h0]; exact (hsm.differentiable (by simp) 0).hasFDerivAt
          exact hf.comp_hasDerivAt 0 hline
        have hS : HasDerivAt (fun t : ℝ => ∑ s : Fin (n + k), u s * F (t • basisVector i) s)
            (∑ s : Fin (n + k), u s * fderiv ℝ F 0 (basisVector i) s) 0 := by
          refine HasDerivAt.fun_sum fun s _ => ?_
          have hcs : HasDerivAt (fun t : ℝ => F (t • basisVector i) s)
              (fderiv ℝ F 0 (basisVector i) s) 0 :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + k) => ℝ) s).hasFDerivAt.comp_hasDerivAt
              0 hF_d)
          exact hcs.const_mul (u s)
        have hS0 : (∑ s : Fin (n + k), u s * F ((0 : ℝ) • basisVector i) s) = 0 := by
          rw [h0, hF0]; simp
        have hdS : HasDerivAt (fun t : ℝ => ∑ s : Fin (n + k), u s * fderiv ℝ F (t • basisVector i) (basisVector j) s)
            (∑ s : Fin (n + k), u s * fderiv ℝ (fun y => fderiv ℝ F y (basisVector j) s) 0 (basisVector i)) 0 :=
          HasDerivAt.fun_sum fun s _ => (hdF_coord s).const_mul (u s)
        have h_rhs : HasDerivAt
            (fun t : ℝ => fderiv ℝ (bend u) (F (t • basisVector i))
              (fderiv ℝ F (t • basisVector i) (basisVector j)) r')
            (fderiv ℝ (fun y => fderiv ℝ (bend u) y (fderiv ℝ F 0 (basisVector j)) r') 0
                (fderiv ℝ F 0 (basisVector i)) +
              fderiv ℝ (bend u) 0
                (fun s => fderiv ℝ (fun y => fderiv ℝ F y (basisVector j) s) 0 (basisVector i)) r') 0 := by
          rw [bend_snd_fderiv_zero, bend_fderiv_zero]
          simp_rw [bend_fderiv]
          refine Fin.lastCases ?_ (fun s => ?_) r'
          · have hfun : (fun t : ℝ => bendDeriv u (F (t • basisVector i))
                (fderiv ℝ F (t • basisVector i) (basisVector j)) (Fin.last (n + k))) =
                fun t => Real.sin (∑ l : Fin (n + k), u l * F (t • basisVector i) l) *
                  (∑ l : Fin (n + k), u l * fderiv ℝ F (t • basisVector i) (basisVector j) l) := by
              funext t; simp [bendDeriv]
            rw [hfun]
            have hsin : HasDerivAt (fun t : ℝ => Real.sin (∑ l : Fin (n + k), u l * F (t • basisVector i) l))
                (Real.cos 0 * (∑ l : Fin (n + k), u l * fderiv ℝ F 0 (basisVector i) l)) 0 := by
              have hs1 : HasDerivAt Real.sin (Real.cos 0) (∑ l : Fin (n + k), u l * F ((0 : ℝ) • basisVector i) l) := by
                rw [hS0]; exact Real.hasDerivAt_sin 0
              exact hs1.comp 0 hS
            refine (hsin.fun_mul hdS).congr_deriv ?_
            simp [h0, hF0]
            ring
          · have hfun : (fun t : ℝ => bendDeriv u (F (t • basisVector i))
                (fderiv ℝ F (t • basisVector i) (basisVector j)) s.castSucc) =
                fun t => fderiv ℝ F (t • basisVector i) (basisVector j) s +
                  ((Real.cos (∑ l : Fin (n + k), u l * F (t • basisVector i) l) - 1) *
                    (∑ l : Fin (n + k), u l * fderiv ℝ F (t • basisVector i) (basisVector j) l)) * u s := by
              funext t; simp [bendDeriv]
            rw [hfun]
            have hcos : HasDerivAt (fun t : ℝ => Real.cos (∑ l : Fin (n + k), u l * F (t • basisVector i) l) - 1)
                ((-Real.sin 0) * (∑ l : Fin (n + k), u l * fderiv ℝ F 0 (basisVector i) l)) 0 := by
              have hc1 : HasDerivAt Real.cos (-Real.sin 0) (∑ l : Fin (n + k), u l * F ((0 : ℝ) • basisVector i) l) := by
                rw [hS0]; exact Real.hasDerivAt_cos 0
              exact (hc1.comp 0 hS).sub_const 1
            refine ((hdF_coord s).fun_add ((hcos.fun_mul hdS).mul_const (u s))).congr_deriv ?_
            simp [h0, hF0]
        exact hlhs_d.unique h_rhs
      rw [hslice_eq, bend_snd_fderiv_zero, bend_fderiv_zero]
      by_cases hlast : r' = Fin.last (n + k)
      · subst hlast
        rw [Fin.lastCases_last, Fin.snoc_last, add_zero]
        simp only [Fin.val_last]
        have hnotlt : ¬(n + k < n) := by omega
        simp only [hnotlt, ↓reduceDIte]
        have hdot (m : Fin n) :
            ∑ l : Fin (n + k), u l * fderiv ℝ F 0 (basisVector m) l = us (Fin.last k) m := by
          have hF_v (l : Fin (n + k)) :
              fderiv ℝ F 0 (basisVector m) l = if l.val = m.val then 1 else 0 :=
            iterBend_fderiv_zero n k (fun a => us a.castSucc) m l
          simp_rw [hF_v]
          rw [Finset.sum_eq_single ⟨m.val, by omega⟩]
          · simp [u, padZero, m.isLt]
          · intro l _ hlm
            have hne : l.val ≠ m.val := fun he => hlm (Fin.ext he)
            simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hdot j, hdot i]
        have hidx : (⟨n + k - n, by omega⟩ : Fin (k + 1)) = Fin.last k := by
          ext; simp
        rw [hidx]; ring
      · have hlt : r'.val < n + k := by
          have := r'.isLt
          have hne : r'.val ≠ n + k := fun he => hlast (Fin.ext he)
          omega
        let s : Fin (n + k) := ⟨r'.val, hlt⟩
        have hrs : r' = s.castSucc := Fin.ext rfl
        rw [hrs]
        simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc, zero_add, Fin.val_castSucc]
        rw [ih (fun a => us a.castSucc) s]
        by_cases hs : s.val < n
        · simp only [hs, ↓reduceDIte]
        · simp only [hs, ↓reduceDIte]; rfl
    exact hgoal r

-- ============================================================================
-- Part 4: Canonical Basis of `s_n` Unit Vectors and `freeFlatMap n`
-- ============================================================================

/-- Canonical unit direction `w_p ∈ ℝⁿ` for each `p ∈ SymSlot n`:
`e_i` for `p = s(i, i)`, and `(e_i + e_j)/√2` for `p = s(i, j)` (`i ≠ j`). -/
def unitDir {n : ℕ} (p : SymSlot n) : R n :=
  Sym2.lift ⟨fun i j =>
    if i = j then basisVector i
    else (1 / Real.sqrt 2) • (basisVector i + basisVector j),
    fun i j => by
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp [h, h', add_comm]⟩ p

lemma unitDir_diag {n : ℕ} (i : Fin n) : unitDir (Sym2.mk i i) = basisVector i := by
  simp [unitDir]

lemma unitDir_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    unitDir (Sym2.mk i j) = (1 / Real.sqrt 2) • (basisVector i + basisVector j) := by
  simp [unitDir, hij]

lemma unitDir_norm_sq {n : ℕ} (p : SymSlot n) :
    ∑ k : Fin n, unitDir p k * unitDir p k = 1 := by
  rcases p with ⟨i, j⟩
  by_cases h : i = j
  · subst h
    simp only [unitDir_diag]
    rw [Finset.sum_eq_single i]
    · simp [basisVector]
    · intro k _ hki; simp [basisVector, Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · simp only [unitDir_ne h, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hsplit : ∑ k : Fin n,
        (1 / Real.sqrt 2 * (basisVector i k + basisVector j k)) *
        (1 / Real.sqrt 2 * (basisVector i k + basisVector j k)) =
        (1 / 2 : ℝ) * ∑ k : Fin n, (basisVector i k + basisVector j k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; rw [hsq]; ring
    rw [hsplit]
    have hsum : ∑ k : Fin n, (basisVector i k + basisVector j k) ^ 2 = 2 := by
      have hsupp : ∑ k : Fin n, (basisVector i k + basisVector j k) ^ 2 =
          ∑ k ∈ ({i, j} : Finset (Fin n)), (basisVector i k + basisVector j k) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [basisVector, Ne.symm hk.1, Ne.symm hk.2]
      rw [hsupp, Finset.sum_pair h]
      simp [basisVector, h, Ne.symm h]
      norm_num
    rw [hsum]; norm_num

/-- Linear independence of the columns (equivalently rows) of the outer-square matrix
`(q, p) ↦ (unitDir q)_i (unitDir q)_j` for `p = s(i, j)`. -/
lemma unitDir_outer_transpose_indep {n : ℕ} (c : SymSlot n → ℝ)
    (hc : ∀ q : SymSlot n, ∑ p : SymSlot n, c p *
      (Sym2.lift ⟨fun i j => unitDir q i * unitDir q j, fun _ _ => mul_comm _ _⟩ p) = 0) :
    c = 0 := by
  have hval (q : SymSlot n) (i j : Fin n) :
      Sym2.lift ⟨fun x y => unitDir q x * unitDir q y, fun x y => mul_comm _ _⟩ (Sym2.mk i j) =
        unitDir q i * unitDir q j := rfl
  have hdiag (i : Fin n) : c (Sym2.mk i i) = 0 := by
    have h := hc (Sym2.mk i i)
    rw [Finset.sum_eq_single (Sym2.mk i i)] at h
    · rw [hval, unitDir_diag] at h
      have hprod : basisVector i i * basisVector i i = 1 := by simp [basisVector]
      rw [hprod, mul_one] at h; exact h
    · intro p _ hpne
      rcases p with ⟨x, y⟩
      rw [hval, unitDir_diag]
      have hzero : basisVector i x * basisVector i y = 0 := by
        by_cases hx : x = i
        · subst hx
          have hy : y ≠ x := fun he => hpne (by subst he; rfl)
          simp [basisVector, hy]
        · simp [basisVector, hx]
      rw [hzero, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  funext p
  rcases p with ⟨i, j⟩
  change c (Sym2.mk i j) = 0
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · have h := hc (Sym2.mk i j)
    rw [Finset.sum_eq_single (Sym2.mk i j)] at h
    · rw [hval, unitDir_ne hij] at h
      have hprod : ((1 / Real.sqrt 2) • (basisVector i + basisVector j)) i *
          ((1 / Real.sqrt 2) • (basisVector i + basisVector j)) j = 1 / 2 := by
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, basisVector, Pi.single_apply,
          hij, Ne.symm hij, ↓reduceIte, add_zero, zero_add, mul_one]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := by positivity
        field_simp; rw [hsq]
      rw [hprod] at h; linarith
    · intro a _ hane
      rcases a with ⟨x, y⟩
      by_cases hxy : x = y
      · subst hxy; rw [hdiag x, zero_mul]
      · rw [hval, unitDir_ne hij]
        have hzero : ((1 / Real.sqrt 2) • (basisVector i + basisVector j)) x *
            ((1 / Real.sqrt 2) • (basisVector i + basisVector j)) y = 0 := by
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          by_cases hx : x = i ∨ x = j
          · by_cases hy : y = i ∨ y = j
            · exfalso
              apply hane
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (hxy rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hxy rfl).elim
            · push Not at hy
              simp [basisVector, hy.1, hy.2]
          · push Not at hx
            simp [basisVector, hx.1, hx.2]
        rw [hzero, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Equivalence `Fin (slots n) ≃ SymSlot n`. -/
def slotEquiv (n : ℕ) : Fin (slots n) ≃ SymSlot n :=
  (Fintype.equivFinOfCardEq (symSlot_card n)).symm

/-- Global smooth flat FREE map `freeFlatMap n : ℝⁿ → ℝ^{s_n + n}`. -/
def freeFlatMap (n : ℕ) (x : R n) : R (slots n + n) :=
  fun r => iterBend n (slots n) (fun a => unitDir (slotEquiv n a)) x
    (r.cast (Nat.add_comm (slots n) n))

lemma freeFlatMap_smooth (n : ℕ) : ContDiff ℝ ∞ (freeFlatMap n) := by
  refine contDiff_pi.mpr fun r => ?_
  exact (contDiff_apply ℝ (fun _ : Fin (n + slots n) => ℝ) _).comp
    (iterBend_smooth n (slots n) _)

lemma freeFlatMap_flat (n : ℕ) (x : R n) :
    phi (freeFlatMap n) x = Torus.flatMetric n := by
  let F := iterBend n (slots n) (fun a => unitDir (slotEquiv n a))
  have hF_sm := iterBend_smooth n (slots n) (fun a => unitDir (slotEquiv n a))
  have hderiv (i : Fin n) (r : Fin (slots n + n)) :
      fderiv ℝ (freeFlatMap n) x (basisVector i) r =
        fderiv ℝ F x (basisVector i) (r.cast (Nat.add_comm (slots n) n)) := by
    let e : R (n + slots n) →L[ℝ] R (slots n + n) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v r => v (r.cast (Nat.add_comm (slots n) n))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hcomp : freeFlatMap n = e ∘ F := rfl
    rw [hcomp, (e.hasFDerivAt.comp x (hF_sm.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  funext i j
  change ∑ r : Fin (slots n + n), fderiv ℝ (freeFlatMap n) x (basisVector i) r *
    fderiv ℝ (freeFlatMap n) x (basisVector j) r = Torus.flatMetric n i j
  simp_rw [hderiv]
  have hsum : (∑ r : Fin (slots n + n),
      fderiv ℝ F x (basisVector i) (r.cast (Nat.add_comm (slots n) n)) *
      fderiv ℝ F x (basisVector j) (r.cast (Nat.add_comm (slots n) n))) =
      ∑ r : Fin (n + slots n), fderiv ℝ F x (basisVector i) r * fderiv ℝ F x (basisVector j) r :=
    Equiv.sum_comp (finCongr (Nat.add_comm (slots n) n))
      (fun r => fderiv ℝ F x (basisVector i) r * fderiv ℝ F x (basisVector j) r)
  rw [hsum]
  exact congrFun (congrFun (iterBend_flat n (slots n) _ (fun a => unitDir_norm_sq _) x) i) j

/-- At `x = 0`, `freeFlatMap n` lies in the open domain of `freeMachine n (slots n + n)`. -/
lemma freeFlatMap_mem_freeDomain_zero (n : ℕ) :
    jet 2 (freeFlatMap n) 0 ∈ (freeMachine n (slots n + n)).domain := by
  let F := iterBend n (slots n) (fun a => unitDir (slotEquiv n a))
  have hF_sm := iterBend_smooth n (slots n) (fun a => unitDir (slotEquiv n a))
  have hsm := freeFlatMap_smooth n
  have hreg : Reg (freeFlatMap n) 0 := Reg.of_global hsm
  have hreidx : ∀ (i : Fin n) (r : Fin (slots n + n)),
      fderiv ℝ (freeFlatMap n) 0 (basisVector i) r =
        fderiv ℝ F 0 (basisVector i) (r.cast (Nat.add_comm (slots n) n)) := by
    intro i r
    let e : R (n + slots n) →L[ℝ] R (slots n + n) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v r => v (r.cast (Nat.add_comm (slots n) n))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hcomp : freeFlatMap n = e ∘ F := rfl
    rw [hcomp, (e.hasFDerivAt.comp 0 (hF_sm.differentiable (by simp) 0).hasFDerivAt).fderiv]
    rfl
  have hreidx2 : ∀ (i j : Fin n) (r : Fin (slots n + n)),
      fderiv ℝ (fun y => fderiv ℝ (freeFlatMap n) y (basisVector j) r) 0 (basisVector i) =
        fderiv ℝ (fun y => fderiv ℝ F y (basisVector j) (r.cast (Nat.add_comm (slots n) n))) 0 (basisVector i) := by
    intro i j r
    have hfun : (fun y => fderiv ℝ (freeFlatMap n) y (basisVector j) r) =
        fun y => fderiv ℝ F y (basisVector j) (r.cast (Nat.add_comm (slots n) n)) := by
      funext y
      let e : R (n + slots n) →L[ℝ] R (slots n + n) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v r => v (r.cast (Nat.add_comm (slots n) n))
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      have hcomp : freeFlatMap n = e ∘ F := rfl
      rw [hcomp, (e.hasFDerivAt.comp y (hF_sm.differentiable (by simp) y).hasFDerivAt).fderiv]
      rfl
    rw [hfun]
  apply mem_freeDomain_of_rows_indep
  intro v hv
  have hlin_zero (i : Fin n) : v (Sum.inl i) = 0 := by
    have h := hv ⟨i.val, by omega⟩
    rw [Fintype.sum_sum_type] at h
    have h1 : (∑ k : Fin n, v (Sum.inl k) * freeMat (jet 2 (freeFlatMap n) 0) (Sum.inl k) ⟨i.val, by omega⟩) =
        v (Sum.inl i) := by
      rw [Finset.sum_eq_single i]
      · rw [jet2_entry1 hreg i, hreidx, iterBend_fderiv_zero]
        simp
      · intro k _ hki
        rw [jet2_entry1 hreg k, hreidx, iterBend_fderiv_zero]
        have hne : i.val ≠ k.val := fun he => hki (Fin.ext he.symm)
        simp [hne]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have h2 : (∑ p : SymSlot n, v (Sum.inr p) * freeMat (jet 2 (freeFlatMap n) 0) (Sum.inr p) ⟨i.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases p with ⟨a, b⟩
      rw [jet2_entry2 hreg a b, hreidx2, iterBend_snd_fderiv_zero]
      simp [i.isLt]
    linarith
  have hquad_zero : (fun p : SymSlot n => v (Sum.inr p)) = 0 := by
    apply unitDir_outer_transpose_indep
    intro q
    let a : Fin (slots n) := (slotEquiv n).symm q
    have haq : slotEquiv n a = q := (slotEquiv n).apply_symm_apply q
    have h := hv ⟨n + a.val, by omega⟩
    rw [Fintype.sum_sum_type] at h
    have h1 : (∑ k : Fin n, v (Sum.inl k) *
        freeMat (jet 2 (freeFlatMap n) 0) (Sum.inl k) ⟨n + a.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun k _ => by rw [hlin_zero k, zero_mul]
    rw [h1, zero_add] at h
    convert h using 1
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rcases p with ⟨x, y⟩
    rw [jet2_entry2 hreg x y, hreidx2, iterBend_snd_fderiv_zero]
    have hnotlt : ¬(n + a.val < n) := by omega
    simp only [Fin.val_cast, hnotlt, ↓reduceDIte]
    have hidx : (⟨n + a.val - n, by omega⟩ : Fin (slots n)) = a := by ext; simp
    rw [hidx, haq]
    rfl
  funext idx
  cases idx with
  | inl i => exact hlin_zero i
  | inr p => exact congrFun hquad_zero p

/-- Unconditional smooth flat FREE germ `f₀ : (Bⁿ, δ) → ℝ^{s_n + n}` for ALL `n`. -/
theorem regularFlatGerm_free (n : ℕ) : RegularFlatGerm n (slots n + n) := by
  have hsm := freeFlatMap_smooth n
  have hcont : ContinuousAt (jet 2 (freeFlatMap n)) 0 :=
    (jet_smooth hsm.contDiffAt 2).continuousAt
  have hnhds : {x : R n | jet 2 (freeFlatMap n) x ∈ (freeMachine n (slots n + n)).domain} ∈ 𝓝 (0 : R n) :=
    hcont ((freeMachine n (slots n + n)).isOpen.mem_nhds (freeFlatMap_mem_freeDomain_zero n))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨freeFlatMap n, r / 2, by linarith, hsm, fun x _ => freeFlatMap_flat n x,
    2, freeMachine n (slots n + n), fun x hx => hball (Metric.closedBall_subset_ball (by linarith) hx)⟩

end Gromov.LocalDecomp.FreeFlatGerm
end
