module

public import Gromov.Physics.Einstein.FlatCorrection.Spaces

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.ScalarCurvature Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.FlatCorrection

lemma invMetric_flat (x : Vec 3) : invMetric flatMetric x = matOne 3 := by
  ext i j
  change ((toMat (matOne 3))⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) i j = matOne 3 i j
  simp [toMat_matOne, matOne]

lemma volDensity_flat (x : Vec 3) : volDensity flatMetric x = 1 := by
  unfold volDensity matDet
  simp [flatMetric, toMat_matOne]

lemma christoffel_flat (x : Vec 3) (l i j : Fin 3) : christoffel flatMetric x l i j = 0 := by
  unfold christoffel flatMetric
  simp [pderiv_const]

lemma riemann_flat (x : Vec 3) (l j k i : Fin 3) : riemann flatMetric x l j k i = 0 := by
  unfold riemann
  have hc : (fun y => christoffel flatMetric y l i j) = fun _ => 0 := funext fun y => christoffel_flat y l i j
  have hc' : (fun y => christoffel flatMetric y l k j) = fun _ => 0 := funext fun y => christoffel_flat y l k j
  rw [hc, hc']
  simp [pderiv_const, christoffel_flat]

lemma ricci_flat (x : Vec 3) (j i : Fin 3) : ricci flatMetric x j i = 0 := by
  unfold ricci
  simp [riemann_flat]

lemma covDerivVec_flat (Y : Vec 3 → Vec 3) (x : Vec 3) (i j : Fin 3) :
    covDerivVec flatMetric Y x i j = pderiv i (fun y => Y y j) x := by
  unfold covDerivVec
  simp [christoffel_flat]

lemma covDerivMat_flat (T : Vec 3 → SMat 3) (x : Vec 3) (k i j : Fin 3) :
    covDerivMat flatMetric T x k i j = pderiv k (fun y => T y i j) x := by
  unfold covDerivMat
  simp [christoffel_flat]

lemma covDeriv3_flat (S : Vec 3 → Fin 3 → SMat 3) (x : Vec 3) (a b i j : Fin 3) :
    covDeriv3 flatMetric S x a b i j = pderiv a (fun y => S y b i j) x := by
  unfold covDeriv3
  simp [christoffel_flat]

lemma hessian_flat (N : Vec 3 → ℝ) (x : Vec 3) (i j : Fin 3) :
    hessian flatMetric N x i j = pderiv i (pderiv j N) x := by
  unfold hessian
  exact covDerivVec_flat (fun y k => pderiv k N y) x i j

lemma laplacian_flat (N : Vec 3 → ℝ) (x : Vec 3) :
    laplacian flatMetric N x = ∑ i : Fin 3, pderiv i (pderiv i N) x := by
  unfold laplacian
  simp [invMetric_flat, hessian_flat, matOne, Matrix.one_apply]

lemma divCovec_flat (Y : Vec 3 → Vec 3) (x : Vec 3) :
    divCovec flatMetric Y x = ∑ i : Fin 3, pderiv i (fun y => Y y i) x := by
  unfold divCovec
  simp [invMetric_flat, covDerivVec_flat, matOne, Matrix.one_apply]

lemma innerVec_flat (u v : Vec 3) (x : Vec 3) :
    innerVec flatMetric u v x = euclInner u v := by
  unfold innerVec euclInner
  simp [invMetric_flat, matOne, Matrix.one_apply]

lemma innerMat_flat (A B : SMat 3) (x : Vec 3) :
    innerMat flatMetric A B x = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := by
  unfold innerMat
  simp [invMetric_flat, matOne, Matrix.one_apply]

def flatLinH (h : Vec 3 → SMat 3) (x : Vec 3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, pderiv i (fun y => pderiv j (fun z => h z i j) y) x) -
    ∑ a : Fin 3, pderiv a (fun y => pderiv a (fun z => ∑ i : Fin 3, h z i i) y) x

def flatLinM (k : Vec 3 → SMat 3) (x : Vec 3) (j : Fin 3) : ℝ :=
  2 * ((∑ i : Fin 3, pderiv i (fun y => k y j i) x) -
    pderiv j (fun y => ∑ a : Fin 3, k y a a) x)

def flatLin0 (h k : Vec 3 → SMat 3) (x : Vec 3) : ℝ × Vec 3 :=
  (flatLinH h x, flatLinM k x)

def flatAdjH (N : Vec 3 → ℝ) (x : Vec 3) (i j : Fin 3) : ℝ :=
  pderiv i (pderiv j N) x - (∑ a : Fin 3, pderiv a (pderiv a N) x) * matOne 3 i j

def flatAdjK (Y : Vec 3 → Vec 3) (x : Vec 3) (i j : Fin 3) : ℝ :=
  2 * (∑ a : Fin 3, pderiv a (fun y => Y y a) x) * matOne 3 i j -
    (pderiv i (fun y => Y y j) x + pderiv j (fun y => Y y i) x)

lemma linHamiltonian_flat_entrywise (h k : Vec 3 → SMat 3) (x : Vec 3) :
    linHamiltonian flatMetric zeroExtrinsic h k x =
      (∑ i : Fin 3, ∑ j : Fin 3, pderiv i (fun y => pderiv j (fun z => h z i j) y) x) -
        ∑ a : Fin 3, ∑ i : Fin 3, pderiv a (fun y => pderiv a (fun z => h z i i) y) x := by
  unfold linHamiltonian linScalar matSquare traceMat innerMat zeroExtrinsic
  simp only [invMetric_flat, ricci_flat, covDeriv3_flat, covDerivMat_flat, matOne, Matrix.one_apply,
    zero_mul, mul_zero, sub_zero, add_zero, Finset.sum_const_zero]
  have h1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      (if a = b then (1 : ℝ) else 0) * (if i = j then (1 : ℝ) else 0) *
        pderiv a (fun y => pderiv b (fun z => h z i j) y) x) =
      ∑ a : Fin 3, ∑ i : Fin 3, pderiv a (fun y => pderiv a (fun z => h z i i) y) x := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      (if a = i then (1 : ℝ) else 0) * (if b = j then (1 : ℝ) else 0) *
        pderiv a (fun y => pderiv b (fun z => h z i j) y) x) =
      ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (fun y => pderiv j (fun z => h z i j) y) x := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp
  rw [h1, h2]
  ring

theorem linHamiltonian_flat_eq {h k : Vec 3 → SMat 3} (hh : ContDiff ℝ ∞ h) (x : Vec 3) :
    linHamiltonian flatMetric zeroExtrinsic h k x = flatLinH h x := by
  rw [linHamiltonian_flat_entrywise]
  unfold flatLinH
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have htr : (fun y => pderiv a (fun z => ∑ i : Fin 3, h z i i) y) =
      fun y => ∑ i : Fin 3, pderiv a (fun z => h z i i) y := by
    funext y
    exact pderiv_sum Finset.univ a fun i _ =>
      (contDiff_pi.mp (contDiff_pi.mp hh i) i).differentiable (by simp) y
  rw [htr]
  symm
  exact pderiv_sum Finset.univ a fun i _ =>
    (pderiv_contDiff a (contDiff_pi.mp (contDiff_pi.mp hh i) i)).differentiable (by simp) x

theorem linMomentum_flat_eq {h k : Vec 3 → SMat 3}
    (hk : ContDiff ℝ ∞ k) (hks : ∀ x, IsSymm (k x)) (x : Vec 3) :
    linMomentum flatMetric zeroExtrinsic h k x = flatLinM k x := by
  funext j
  unfold linMomentum flatLinM zeroExtrinsic
  simp only [invMetric_flat, covDerivMat_flat, matOne, Matrix.one_apply,
    pderiv_const, mul_zero, zero_mul, sub_zero, add_zero, Finset.sum_const_zero, neg_zero]
  have h1 : (∑ i : Fin 3, ∑ a : Fin 3, (if i = a then (1 : ℝ) else 0) *
      pderiv a (fun y => k y i j) x) = ∑ i : Fin 3, pderiv i (fun y => k y j i) x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsym : (fun y => k y i j) = fun y => k y j i := funext fun y => hks y i j
    rw [hsym]
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (1 : ℝ) else 0) *
      pderiv j (fun y => k y a b) x) = pderiv j (fun y => ∑ a : Fin 3, k y a a) x := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    symm
    exact pderiv_sum Finset.univ j fun a _ =>
      (contDiff_pi.mp (contDiff_pi.mp hk a) a).differentiable (by simp) x
  rw [h1, h2]

theorem linEinstein_flat_eq {h k : Vec 3 → SMat 3}
    (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) (hks : ∀ x, IsSymm (k x)) (x : Vec 3) :
    linEinstein flatMetric zeroExtrinsic h k x = flatLin0 h k x :=
  Prod.ext (linHamiltonian_flat_eq hh x) (linMomentum_flat_eq hk hks x)

theorem adjEinsteinH_flat_eq (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3) (x : Vec 3) :
    adjEinsteinH flatMetric zeroExtrinsic N Y x = flatAdjH N x := by
  funext i j
  unfold adjEinsteinH adjScalar matSquare traceMat lieDerivMat divYK zeroExtrinsic flatAdjH
  simp [invMetric_flat, hessian_flat, laplacian_flat, ricci_flat, covDerivMat_flat, pderiv_const,
    flatMetric]

theorem adjEinsteinK_flat_eq (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3) (x : Vec 3) :
    adjEinsteinK flatMetric zeroExtrinsic N Y x = flatAdjK Y x := by
  funext i j
  unfold adjEinsteinK traceMat lieDerivMetric zeroExtrinsic flatAdjK
  simp [divCovec_flat, covDerivVec_flat, flatMetric]

theorem adjEinstein_flat_eq (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3) (x : Vec 3) :
    adjEinstein flatMetric zeroExtrinsic N Y x = (flatAdjH N x, flatAdjK Y x) :=
  Prod.ext (adjEinsteinH_flat_eq N Y x) (adjEinsteinK_flat_eq N Y x)

lemma flatAdjH_symm {N : Vec 3 → ℝ} (hN : ContDiff ℝ ∞ N) (x : Vec 3) :
    IsSymm (flatAdjH N x) := fun i j => by
  unfold flatAdjH matOne
  rw [pderiv_comm i j hN.contDiffAt]
  simp only [Matrix.one_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

lemma flatAdjK_symm (Y : Vec 3 → Vec 3) (x : Vec 3) :
    IsSymm (flatAdjK Y x) := fun i j => by
  unfold flatAdjK matOne
  simp only [Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', add_comm]

def traceRevFwd : Sym2Tensor →L[ℝ] Sym2Tensor :=
  ContinuousLinearMap.id ℝ Sym2Tensor - Sym2Tensor.trCLM.smulRight Sym2Tensor.idTensor

def traceRevInv : Sym2Tensor →L[ℝ] Sym2Tensor :=
  ContinuousLinearMap.id ℝ Sym2Tensor - ((1 / 2 : ℝ) • Sym2Tensor.trCLM).smulRight Sym2Tensor.idTensor

@[simp] lemma traceRevFwd_val (h : Sym2Tensor) (i j : Fin 3) :
    (traceRevFwd h).val i j = h.val i j - (∑ a : Fin 3, h.val a a) * (if i = j then 1 else 0) := by
  simp [traceRevFwd]

@[simp] lemma traceRevInv_val (u : Sym2Tensor) (i j : Fin 3) :
    (traceRevInv u).val i j = u.val i j - ((1 / 2 : ℝ) * ∑ a : Fin 3, u.val a a) * (if i = j then 1 else 0) := by
  simp [traceRevInv]

lemma tr_traceRevFwd (h : Sym2Tensor) :
    Sym2Tensor.trCLM (traceRevFwd h) = -2 * Sym2Tensor.trCLM h := by
  simp only [Sym2Tensor.trCLM_apply, traceRevFwd_val, ↓reduceIte, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

lemma tr_traceRevInv (u : Sym2Tensor) :
    Sym2Tensor.trCLM (traceRevInv u) = -(1 / 2 : ℝ) * Sym2Tensor.trCLM u := by
  simp only [Sym2Tensor.trCLM_apply, traceRevInv_val, ↓reduceIte, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

def traceRev : Sym2Tensor ≃L[ℝ] Sym2Tensor :=
  { toLinearEquiv := LinearEquiv.ofLinearMap traceRevFwd.toLinearMap traceRevInv.toLinearMap
      (by
        ext u i j
        have htr := tr_traceRevInv u
        simp only [Sym2Tensor.trCLM_apply] at htr
        simp only [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
          traceRevFwd_val]
        rw [htr, traceRevInv_val]
        ring)
      (by
        ext h i j
        have htr := tr_traceRevFwd h
        simp only [Sym2Tensor.trCLM_apply] at htr
        simp only [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
          traceRevInv_val]
        rw [htr, traceRevFwd_val]
        ring)
    continuous_toFun := traceRevFwd.continuous
    continuous_invFun := traceRevInv.continuous }

@[simp] lemma traceRev_apply (h : Sym2Tensor) : traceRev h = traceRevFwd h := rfl

@[simp] lemma traceRev_symm_apply (u : Sym2Tensor) : traceRev.symm u = traceRevInv u := rfl

def doubleDiv (u : Vec 3 → Sym2Tensor) (x : Vec 3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (fun y => pderiv j (fun z => (u z).val i j) y) x

def symDiv (v : Vec 3 → Sym2Tensor) (x : Vec 3) (j : Fin 3) : ℝ :=
  ∑ i : Fin 3, pderiv i (fun y => (v y).val j i) x

theorem flatLinH_traceRev_symm {u : Vec 3 → Sym2Tensor} (hu : ContDiff ℝ ∞ u) (x : Vec 3) :
    flatLinH (fun y => (traceRev.symm (u y)).val) x = doubleDiv u x := by
  have hu_ij : ∀ i j, ContDiff ℝ ∞ (fun y => (u y).val i j) := fun i j =>
    (Sym2Tensor.entryCLM i j).contDiff.comp hu
  have htr_cd : ContDiff ℝ ∞ (fun y => ∑ a : Fin 3, (u y).val a a) :=
    ContDiff.sum fun a _ => hu_ij a a
  have htr_eq : (fun z => ∑ i : Fin 3, (traceRev.symm (u z)).val i i) =
      fun z => -(1 / 2 : ℝ) * ∑ a : Fin 3, (u z).val a a := by
    funext z
    simpa [traceRev_symm_apply, Sym2Tensor.trCLM_apply] using tr_traceRevInv (u z)
  have h1 : ∀ i j : Fin 3,
      pderiv i (fun y => pderiv j (fun z => (traceRev.symm (u z)).val i j) y) x =
        pderiv i (fun y => pderiv j (fun z => (u z).val i j) y) x -
          (if i = j then (1 / 2 : ℝ) * pderiv i (fun y => pderiv j (fun z => ∑ a : Fin 3, (u z).val a a) y) x else 0) := by
    intro i j
    have hent : (fun z => (traceRev.symm (u z)).val i j) =
        fun z => (u z).val i j - (if i = j then (1 / 2 : ℝ) * ∑ a : Fin 3, (u z).val a a else 0) := by
      funext z; simp only [traceRev_symm_apply, traceRevInv_val]
      split_ifs <;> ring
    rw [hent]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hinner : (fun y => pderiv i (fun z => (u z).val i i - (1 / 2 : ℝ) * ∑ a : Fin 3, (u z).val a a) y) =
          fun y => pderiv i (fun z => (u z).val i i) y - (1 / 2 : ℝ) * pderiv i (fun z => ∑ a : Fin 3, (u z).val a a) y := by
        funext y
        rw [pderiv_sub i ((hu_ij i i).differentiable (by simp) y)
            ((contDiff_const.mul htr_cd).differentiable (by simp) y),
          pderiv_const_mul i (1 / 2 : ℝ) (htr_cd.differentiable (by simp) y)]
      rw [hinner, pderiv_sub i ((pderiv_contDiff i (hu_ij i i)).differentiable (by simp) x)
          ((contDiff_const.mul (pderiv_contDiff i htr_cd)).differentiable (by simp) x),
        pderiv_const_mul i (1 / 2 : ℝ) ((pderiv_contDiff i htr_cd).differentiable (by simp) x)]
    · simp [hij]
  unfold flatLinH doubleDiv
  simp_rw [h1, Finset.sum_sub_distrib]
  rw [htr_eq]
  have h2 : ∀ a : Fin 3,
      pderiv a (fun y => pderiv a (fun z => -(1 / 2 : ℝ) * ∑ i : Fin 3, (u z).val i i) y) x =
        -(1 / 2 : ℝ) * pderiv a (fun y => pderiv a (fun z => ∑ i : Fin 3, (u z).val i i) y) x := by
    intro a
    have hinner : (fun y => pderiv a (fun z => -(1 / 2 : ℝ) * ∑ i : Fin 3, (u z).val i i) y) =
        fun y => -(1 / 2 : ℝ) * pderiv a (fun z => ∑ i : Fin 3, (u z).val i i) y := by
      funext y
      exact pderiv_const_mul a (-(1 / 2 : ℝ)) (htr_cd.differentiable (by simp) y)
    rw [hinner]
    exact pderiv_const_mul a (-(1 / 2 : ℝ)) ((pderiv_contDiff a htr_cd).differentiable (by simp) x)
  simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  ring

theorem flatLinM_traceRev_symm {v : Vec 3 → Sym2Tensor} (hv : ContDiff ℝ ∞ v) (x : Vec 3) (j : Fin 3) :
    flatLinM (fun y => (traceRev.symm (v y)).val) x j = 2 * symDiv v x j := by
  have hv_ij : ∀ i k, ContDiff ℝ ∞ (fun y => (v y).val i k) := fun i k =>
    (Sym2Tensor.entryCLM i k).contDiff.comp hv
  have htr_cd : ContDiff ℝ ∞ (fun y => ∑ a : Fin 3, (v y).val a a) :=
    ContDiff.sum fun a _ => hv_ij a a
  have htr_eq : (fun y => ∑ a : Fin 3, (traceRev.symm (v y)).val a a) =
      fun y => -(1 / 2 : ℝ) * ∑ a : Fin 3, (v y).val a a := by
    funext y
    simpa [traceRev_symm_apply, Sym2Tensor.trCLM_apply] using tr_traceRevInv (v y)
  have h1 : ∀ i : Fin 3,
      pderiv i (fun y => (traceRev.symm (v y)).val j i) x =
        pderiv i (fun y => (v y).val j i) x -
          (if j = i then (1 / 2 : ℝ) * pderiv i (fun y => ∑ a : Fin 3, (v y).val a a) x else 0) := by
    intro i
    have hent : (fun y => (traceRev.symm (v y)).val j i) =
        fun y => (v y).val j i - (if j = i then (1 / 2 : ℝ) * ∑ a : Fin 3, (v y).val a a else 0) := by
      funext y; simp only [traceRev_symm_apply, traceRevInv_val]
      split_ifs <;> ring
    rw [hent]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      rw [pderiv_sub j ((hv_ij j j).differentiable (by simp) x)
          ((contDiff_const.mul htr_cd).differentiable (by simp) x),
        pderiv_const_mul j (1 / 2 : ℝ) (htr_cd.differentiable (by simp) x)]
    · simp [hji]
  unfold flatLinM symDiv
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [htr_eq, pderiv_const_mul j (-(1 / 2 : ℝ)) (htr_cd.differentiable (by simp) x)]
  ring

def euclBasisCLM (j : Fin 3) : ℝ →L[ℝ] EuclVec :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (toE3 (eVec j))

@[simp] lemma euclBasisCLM_apply (j : Fin 3) (c : ℝ) :
    euclBasisCLM j c = c • toE3 (eVec j) := rfl

def weakLinH : H02 Sym2Tensor →L[ℝ] L2R3 ℝ :=
  let inc : H02 Sym2Tensor →L[ℝ] H2Space Sym2Tensor := (H02Submodule Sym2Tensor).subtypeL
  (∑ i : Fin 3, ∑ j : Fin 3,
      (compL2R3 (Sym2Tensor.entryCLM i j)).comp ((H2Space.d2CLM i j).comp inc)) -
  (∑ a : Fin 3, ∑ i : Fin 3,
      (compL2R3 (Sym2Tensor.entryCLM i i)).comp ((H2Space.d2CLM a a).comp inc))

def weakLinM : H01 Sym2Tensor →L[ℝ] L2R3 EuclVec :=
  let inc : H01 Sym2Tensor →L[ℝ] H1Space Sym2Tensor := (H01Submodule Sym2Tensor).subtypeL
  ∑ j : Fin 3, (compL2R3 (euclBasisCLM j)).comp
    ((2 : ℝ) • ((∑ i : Fin 3,
        (compL2R3 (Sym2Tensor.entryCLM j i)).comp ((H1Space.d1CLM i).comp inc)) -
      (∑ a : Fin 3,
        (compL2R3 (Sym2Tensor.entryCLM a a)).comp ((H1Space.d1CLM j).comp inc))))

lemma weakLinH_apply (h : H02 Sym2Tensor) :
    weakLinH h =
      (∑ i : Fin 3, ∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) (h.1.d2 i j)) -
      (∑ a : Fin 3, ∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM i i) (h.1.d2 a a)) := by
  simp [weakLinH]; rfl

lemma weakLinM_apply (k : H01 Sym2Tensor) :
    weakLinM k =
      ∑ j : Fin 3, compL2R3 (euclBasisCLM j)
        ((2 : ℝ) • ((∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM j i) (k.1.d1 i)) -
          (∑ a : Fin 3, compL2R3 (Sym2Tensor.entryCLM a a) (k.1.d1 j)))) := by
  simp [weakLinM, -ContinuousLinearMap.comp_smul, -ContinuousLinearMap.comp_sub,
    -map_smul, -map_sub]
  rfl

def weakLin0 : H02 Sym2Tensor × H01 Sym2Tensor →L[ℝ] L2R3 ℝ × L2R3 EuclVec :=
  weakLinH.prodMap weakLinM

lemma weakLinH_supportedInB (h : H02 Sym2Tensor) : SupportedInB (weakLinH h) := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → L2R3 ℝ),
      (∀ a ∈ s, SupportedInB (f a)) → SupportedInB (∑ a ∈ s, f a) := by
    intro ι s f hf
    induction s using Finset.cons_induction with
    | empty => simpa using supportedInB_zero
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))
  rw [weakLinH_apply]
  exact (hsum _ _ fun i _ => hsum _ _ fun j _ =>
      compL2R3_supportedInB _ (H02.supportedInB_d2 h i j)).sub
    (hsum _ _ fun a _ => hsum _ _ fun i _ =>
      compL2R3_supportedInB _ (H02.supportedInB_d2 h a a))

lemma weakLinM_supportedInB (k : H01 Sym2Tensor) : SupportedInB (weakLinM k) := by
  have hsum : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {ι : Type} (s : Finset ι) (f : ι → L2R3 W),
      (∀ a ∈ s, SupportedInB (f a)) → SupportedInB (∑ a ∈ s, f a) := by
    intro W _ _ _ ι s f hf
    induction s using Finset.cons_induction with
    | empty => simpa using supportedInB_zero
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))
  rw [weakLinM_apply]
  refine hsum _ _ fun j _ => compL2R3_supportedInB _ ?_
  exact ((hsum _ _ fun i _ => compL2R3_supportedInB _ (H01.supportedInB_d1 k i)).sub
    (hsum _ _ fun a _ => compL2R3_supportedInB _ (H01.supportedInB_d1 k j))).smul 2

theorem weakLinH_embedH02 (h : CcInfB Sym2Tensor) :
    (weakLinH (embedH02 h) : Vec 3 → ℝ) =ᵐ[volume]
      fun x => linHamiltonian flatMetric zeroExtrinsic (fun y => (h.1 y).val) 0 x := by
  have hsum_ae : ∀ {ι : Type} (s : Finset ι) (f : ι → L2R3 ℝ) (g : ι → Vec 3 → ℝ),
      (∀ a ∈ s, (f a : Vec 3 → ℝ) =ᵐ[volume] g a) →
      ((∑ a ∈ s, f a : L2R3 ℝ) : Vec 3 → ℝ) =ᵐ[volume] fun x => ∑ a ∈ s, g a x := by
    intro ι s f g hfg
    induction s using Finset.cons_induction with
    | empty =>
      exact (Lp.coeFn_zero ℝ 2 (volume : Measure (Vec 3))).mono fun x hx => by
        dsimp only; rw [Finset.sum_empty, Finset.sum_empty]; exact hx
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), hfg a (Finset.mem_cons_self a s),
        ih fun b hb => hfg b (Finset.mem_cons_of_mem hb)] with x hadd ha' hs'
      rw [hadd, Pi.add_apply, ha', hs', Finset.sum_cons]
  have hd2_ae : ∀ a b i j : Fin 3,
      (compL2R3 (Sym2Tensor.entryCLM i j) ((embedH02 h).1.d2 a b) : Vec 3 → ℝ) =ᵐ[volume]
        fun x => pderiv b (fun y => pderiv a (fun z => (h.1 z).val i j) y) x := fun a b i j => by
    filter_upwards [compL2R3_coeFn (Sym2Tensor.entryCLM i j) ((embedH02 h).1.d2 a b),
      embedL2R3_coeFn (pderivCcInfB b (pderivCcInfB a h))] with x h1 h2
    rw [h1]
    change (Sym2Tensor.entryCLM i j) ((embedL2R3 (pderivCcInfB b (pderivCcInfB a h)) : Vec 3 → Sym2Tensor) x) = _
    rw [h2]
    change (Sym2Tensor.entryCLM i j) (pderiv b (pderiv a h.1) x) = _
    have hcomp1 : ∀ y, (Sym2Tensor.entryCLM i j) (pderiv a h.1 y) = pderiv a (fun z => (h.1 z).val i j) y :=
      fun y => by
        have hd := ((Sym2Tensor.entryCLM i j).hasFDerivAt.comp y (h.2.1.differentiable (by simp) y).hasFDerivAt).fderiv
        change (Sym2Tensor.entryCLM i j) (fderiv ℝ h.1 y (eVec a)) = fderiv ℝ (Sym2Tensor.entryCLM i j ∘ h.1) y (eVec a)
        rw [hd]; rfl
    have hd2 := ((Sym2Tensor.entryCLM i j).hasFDerivAt.comp x
      ((pderiv_contDiff a h.2.1).differentiable (by simp) x).hasFDerivAt).fderiv
    change (Sym2Tensor.entryCLM i j) (fderiv ℝ (pderiv a h.1) x (eVec b)) = _
    rw [show (Sym2Tensor.entryCLM i j) (fderiv ℝ (pderiv a h.1) x (eVec b)) =
        fderiv ℝ (Sym2Tensor.entryCLM i j ∘ pderiv a h.1) x (eVec b) by rw [hd2]; rfl]
    change pderiv b (fun y => (Sym2Tensor.entryCLM i j) (pderiv a h.1 y)) x = _
    simp_rw [hcomp1]
  rw [weakLinH_apply]
  have hterm1 : ((∑ i : Fin 3, ∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) ((embedH02 h).1.d2 i j) : L2R3 ℝ) : Vec 3 → ℝ)
      =ᵐ[volume] fun x => ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (fun y => pderiv j (fun z => (h.1 z).val i j) y) x := by
    refine (hsum_ae Finset.univ _ _ fun i _ => hsum_ae Finset.univ _ _ fun j _ => hd2_ae i j i j).trans ?_
    filter_upwards with x
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact pderiv_comm j i ((Sym2Tensor.entryCLM i j).contDiff.comp h.2.1).contDiffAt
  have hterm2 : ((∑ a : Fin 3, ∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM i i) ((embedH02 h).1.d2 a a) : L2R3 ℝ) : Vec 3 → ℝ)
      =ᵐ[volume] fun x => ∑ a : Fin 3, ∑ i : Fin 3, pderiv a (fun y => pderiv a (fun z => (h.1 z).val i i) y) x :=
    hsum_ae Finset.univ _ _ fun a _ => hsum_ae Finset.univ _ _ fun i _ => hd2_ae a a i i
  filter_upwards [Lp.coeFn_sub
      (∑ i : Fin 3, ∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) ((embedH02 h).1.d2 i j))
      (∑ a : Fin 3, ∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM i i) ((embedH02 h).1.d2 a a)),
    hterm1, hterm2] with x hsub ht1 ht2
  rw [hsub, Pi.sub_apply, ht1, ht2, linHamiltonian_flat_entrywise]

theorem weakLinM_embedH01 (k : CcInfB Sym2Tensor) :
    (weakLinM (embedH01 k) : Vec 3 → EuclVec) =ᵐ[volume]
      fun x => toE3 (linMomentum flatMetric zeroExtrinsic 0 (fun y => (k.1 y).val) x) := by
  have hsum_ae : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {ι : Type} (s : Finset ι) (f : ι → L2R3 W) (g : ι → Vec 3 → W),
      (∀ a ∈ s, (f a : Vec 3 → W) =ᵐ[volume] g a) →
      ((∑ a ∈ s, f a : L2R3 W) : Vec 3 → W) =ᵐ[volume] fun x => ∑ a ∈ s, g a x := by
    intro W _ _ _ ι s f g hfg
    induction s using Finset.cons_induction with
    | empty =>
      exact (Lp.coeFn_zero W 2 (volume : Measure (Vec 3))).mono fun x hx => by
        dsimp only; rw [Finset.sum_empty, Finset.sum_empty]; exact hx
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), hfg a (Finset.mem_cons_self a s),
        ih fun b hb => hfg b (Finset.mem_cons_of_mem hb)] with x hadd ha' hs'
      rw [hadd, Pi.add_apply, ha', hs', Finset.sum_cons]
  have hd1_ae : ∀ a i j : Fin 3,
      (compL2R3 (Sym2Tensor.entryCLM i j) ((embedH01 k).1.d1 a) : Vec 3 → ℝ) =ᵐ[volume]
        fun x => pderiv a (fun y => (k.1 y).val i j) x := fun a i j => by
    filter_upwards [compL2R3_coeFn (Sym2Tensor.entryCLM i j) ((embedH01 k).1.d1 a),
      embedL2R3_coeFn (pderivCcInfB a k)] with x h1 h2
    rw [h1]
    change (Sym2Tensor.entryCLM i j) ((embedL2R3 (pderivCcInfB a k) : Vec 3 → Sym2Tensor) x) = _
    rw [h2]
    have hd := ((Sym2Tensor.entryCLM i j).hasFDerivAt.comp x (k.2.1.differentiable (by simp) x).hasFDerivAt).fderiv
    change (Sym2Tensor.entryCLM i j) (fderiv ℝ k.1 x (eVec a)) = fderiv ℝ (Sym2Tensor.entryCLM i j ∘ k.1) x (eVec a)
    rw [hd]; rfl
  have hk_cd : ContDiff ℝ ∞ (fun y => (k.1 y).val) := Sym2Tensor.toSMatCLM.contDiff.comp k.2.1
  have hk_sym : ∀ y, IsSymm (k.1 y).val := fun y => (k.1 y).symm
  rw [weakLinM_apply]
  have hcomp_j : ∀ j : Fin 3,
      (compL2R3 (euclBasisCLM j) ((2 : ℝ) •
        ((∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM j i) ((embedH01 k).1.d1 i)) -
         (∑ a : Fin 3, compL2R3 (Sym2Tensor.entryCLM a a) ((embedH01 k).1.d1 j)))) : Vec 3 → EuclVec) =ᵐ[volume]
      fun x => (linMomentum flatMetric zeroExtrinsic 0 (fun y => (k.1 y).val) x j) • toE3 (eVec j) := fun j => by
    have ht1 := hsum_ae Finset.univ _ _ fun i _ => hd1_ae i j i
    have ht2 := hsum_ae Finset.univ _ _ fun a _ => hd1_ae j a a
    let diffJ : L2R3 ℝ :=
      (∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM j i) ((embedH01 k).1.d1 i)) -
      (∑ a : Fin 3, compL2R3 (Sym2Tensor.entryCLM a a) ((embedH01 k).1.d1 j))
    filter_upwards [compL2R3_coeFn (euclBasisCLM j) ((2 : ℝ) • diffJ), Lp.coeFn_smul (2 : ℝ) diffJ,
      Lp.coeFn_sub
        (∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM j i) ((embedH01 k).1.d1 i))
        (∑ a : Fin 3, compL2R3 (Sym2Tensor.entryCLM a a) ((embedH01 k).1.d1 j)),
      ht1, ht2] with x hc hs hsub h1 h2
    rw [hc, hs, Pi.smul_apply, hsub, Pi.sub_apply, h1, h2, euclBasisCLM_apply]
    congr 1
    rw [linMomentum_flat_eq hk_cd hk_sym x]
    unfold flatLinM
    have htr : pderiv j (fun y => ∑ a : Fin 3, (k.1 y).val a a) x =
        ∑ a : Fin 3, pderiv j (fun y => (k.1 y).val a a) x :=
      pderiv_sum Finset.univ j fun a _ =>
        ((Sym2Tensor.entryCLM a a).contDiff.comp k.2.1).differentiable (by simp) x
    rw [htr]; rfl
  refine (hsum_ae Finset.univ _ _ fun j _ => hcomp_j j).trans ?_
  filter_upwards with x
  ext l
  simp [toE3_apply, eVec, Pi.single_apply]

def unitBallCutoff : Vec 3 → ℝ :=
  fun x => (⟨1, 2, one_pos, by norm_num⟩ : ContDiffBump (0 : EuclVec)) (toE3 x)

lemma unitBallCutoff_contDiff : ContDiff ℝ ∞ unitBallCutoff :=
  (ContDiffBump.contDiff _).comp toE3.contDiff

lemma unitBallCutoff_hasCompactSupport : HasCompactSupport unitBallCutoff := by
  let b : ContDiffBump (0 : EuclVec) := ⟨1, 2, one_pos, by norm_num⟩
  refine HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact 2) fun x hx => ?_
  have h1 : toE3 x ∈ tsupport b := subset_closure hx
  rw [b.tsupport_eq] at h1
  rwa [closedBallE_eq_preimage]

lemma unitBallCutoff_eq_one_of_mem {x : Vec 3} (hx : x ∈ unitBall) : unitBallCutoff x = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_toE3]
  exact le_of_lt ((mem_unitBall_iff_euclNorm x).mp hx)

lemma unitBallCutoff_eq_one_eventually {x : Vec 3} (hx : x ∈ unitBall) :
    unitBallCutoff =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy
  exact unitBallCutoff_eq_one_of_mem hy

theorem weakLinH_distributional (h : H02 Sym2Tensor) {N : Vec 3 → ℝ} (hN : ContDiff ℝ ∞ N) :
    ∫ x : Vec 3, (weakLinH h : Vec 3 → ℝ) x * N x =
      ∫ x : Vec 3, ∑ i : Fin 3, ∑ j : Fin 3, ((h.1.val : Vec 3 → Sym2Tensor) x).val i j *
        flatAdjH N x i j := by
  let χ := unitBallCutoff
  let Nχ : Vec 3 → ℝ := fun x => χ x * N x
  have hNχ_cd : ContDiff ℝ ∞ Nχ := unitBallCutoff_contDiff.mul hN
  have hNχ_cs : HasCompactSupport Nχ := unitBallCutoff_hasCompactSupport.mul_right
  have hN_eq : ∀ x ∈ unitBall, Nχ x = N x := fun x hx => by
    simp [Nχ, χ, unitBallCutoff_eq_one_of_mem hx]
  have hN_d2_eq : ∀ a b : Fin 3, ∀ x ∈ unitBall,
      pderiv a (pderiv b Nχ) x = pderiv a (pderiv b N) x := fun a b x hx => by
    have hev : Nχ =ᶠ[𝓝 x] N := by
      filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy
      exact hN_eq y hy
    have hev1 : pderiv b Nχ =ᶠ[𝓝 x] pderiv b N := by
      filter_upwards [eventually_eventually_nhds.mpr hev] with y hy
      exact pderiv_congr b hy
    exact pderiv_congr a hev1

  have hlhs : ∫ x : Vec 3, (weakLinH h : Vec 3 → ℝ) x * N x =
      ∫ x : Vec 3, Nχ x * (weakLinH h : Vec 3 → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [weakLinH_supportedInB h] with x hx
    by_cases hm : x ∈ unitBall
    · rw [hN_eq x hm, mul_comm]
    · simp [hx hm]
  have hrhs : ∫ x : Vec 3, (∑ i : Fin 3, ∑ j : Fin 3, ((h.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjH N x i j) =
      ∫ x : Vec 3, ∑ i : Fin 3, ∑ j : Fin 3, ((h.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjH Nχ x i j := by
    refine integral_congr_ae ?_
    filter_upwards [H02.supportedInB_val h] with x hx
    by_cases hm : x ∈ unitBall
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      unfold flatAdjH
      rw [hN_d2_eq i j x hm]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun a _ => (hN_d2_eq a a x hm).symm
    · simp [hx hm]
  rw [hlhs, hrhs]

  have hwd2_ent : ∀ a b i j : Fin 3,
      ∫ x : Vec 3, Nχ x * (compL2R3 (Sym2Tensor.entryCLM i j) (h.1.d2 a b) : Vec 3 → ℝ) x =
        ∫ x : Vec 3, pderiv a (pderiv b Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i j := fun a b i j => by
    have hwd1 := (h.1.hasWeakDeriv1 a).comp_clm (Sym2Tensor.entryCLM i j)
    have hwd2 := (h.1.hasWeakDeriv2 a b).comp_clm (Sym2Tensor.entryCLM i j)
    have h2 := (hwd1.hasWeakDeriv2 hwd2) Nχ hNχ_cd hNχ_cs
    symm
    calc
      ∫ x : Vec 3, pderiv a (pderiv b Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i j
          = ∫ x : Vec 3, pderiv a (pderiv b Nχ) x • (compL2R3 (Sym2Tensor.entryCLM i j) h.1.val : Vec 3 → ℝ) x := by
            refine integral_congr_ae ?_
            filter_upwards [compL2R3_coeFn (Sym2Tensor.entryCLM i j) h.1.val] with x hx
            rw [hx]; rfl
      _ = ∫ x : Vec 3, Nχ x • (compL2R3 (Sym2Tensor.entryCLM i j) (h.1.d2 a b) : Vec 3 → ℝ) x := h2
      _ = _ := rfl
  have hint_prod : ∀ u : L2R3 ℝ, Integrable (fun x => Nχ x * (u : Vec 3 → ℝ) x) volume := fun u =>
    integrable_smul_L2R3 hNχ_cd hNχ_cs u
  have hsum_int : ∀ {ι : Type} (s : Finset ι) (f : ι → L2R3 ℝ),
      ∫ x : Vec 3, Nχ x * ((∑ a ∈ s, f a : L2R3 ℝ) : Vec 3 → ℝ) x =
        ∑ a ∈ s, ∫ x : Vec 3, Nχ x * (f a : Vec 3 → ℝ) x := by
    intro ι s f
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 : (fun x : Vec 3 => Nχ x * ((0 : L2R3 ℝ) : Vec 3 → ℝ) x) =ᵐ[volume] fun _ => (0 : ℝ) :=
        (Lp.coeFn_zero ℝ 2 volume).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae h0, integral_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have hadd : (fun x : Vec 3 => Nχ x * ((f a + ∑ b ∈ s, f b : L2R3 ℝ) : Vec 3 → ℝ) x) =ᵐ[volume]
          fun x => Nχ x * (f a : Vec 3 → ℝ) x + Nχ x * ((∑ b ∈ s, f b : L2R3 ℝ) : Vec 3 → ℝ) x :=
        (Lp.coeFn_add (f a) (∑ b ∈ s, f b)).mono fun x hx => by
          dsimp only; rw [hx, Pi.add_apply, mul_add]
      rw [integral_congr_ae hadd, integral_add (hint_prod (f a)) (hint_prod (∑ b ∈ s, f b)), ih]
  have hlhs_exp : ∫ x : Vec 3, Nχ x * (weakLinH h : Vec 3 → ℝ) x =
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Vec 3, pderiv i (pderiv j Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i j) -
      (∑ a : Fin 3, ∑ i : Fin 3, ∫ x : Vec 3, pderiv a (pderiv a Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i i) := by
    rw [weakLinH_apply]
    have hsub : (fun x : Vec 3 => Nχ x *
          (((∑ i : Fin 3, ∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) (h.1.d2 i j)) -
            (∑ a : Fin 3, ∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM i i) (h.1.d2 a a)) : L2R3 ℝ) : Vec 3 → ℝ) x) =ᵐ[volume]
        fun x => Nχ x * ((∑ i : Fin 3, ∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) (h.1.d2 i j) : L2R3 ℝ) : Vec 3 → ℝ) x -
          Nχ x * ((∑ a : Fin 3, ∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM i i) (h.1.d2 a a) : L2R3 ℝ) : Vec 3 → ℝ) x :=
      (Lp.coeFn_sub _ _).mono fun x hx => by dsimp only; rw [hx, Pi.sub_apply, mul_sub]
    rw [integral_congr_ae hsub, integral_sub (hint_prod _) (hint_prod _),
        hsum_int (Finset.univ : Finset (Fin 3)) _, hsum_int (Finset.univ : Finset (Fin 3)) _]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsum_int (Finset.univ : Finset (Fin 3)) _]
      exact Finset.sum_congr rfl fun j _ => hwd2_ent i j i j
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsum_int (Finset.univ : Finset (Fin 3)) _]
      exact Finset.sum_congr rfl fun i _ => hwd2_ent a a i i
  rw [hlhs_exp]

  have hint_ent : ∀ a b i j : Fin 3,
      Integrable (fun x : Vec 3 => pderiv a (pderiv b Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i j) volume :=
    fun a b i j => by
      have hcd := pderiv_contDiff a (pderiv_contDiff b hNχ_cd)
      have hcs := hasCompactSupport_pderiv a (hasCompactSupport_pderiv b hNχ_cs)
      exact (integrable_smul_L2R3 hcd hcs (compL2R3 (Sym2Tensor.entryCLM i j) h.1.val)).congr
        ((compL2R3_coeFn (Sym2Tensor.entryCLM i j) h.1.val).mono fun x hx => by dsimp only; rw [hx]; rfl)
  have hint_rhs_ij : ∀ i j : Fin 3,
      Integrable (fun x : Vec 3 => ((h.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjH Nχ x i j) volume := fun i j => by
    unfold flatAdjH
    have heq : (fun x : Vec 3 => ((h.1.val : Vec 3 → Sym2Tensor) x).val i j *
        (pderiv i (pderiv j Nχ) x - (∑ a : Fin 3, pderiv a (pderiv a Nχ) x) * matOne 3 i j)) =
      fun x => pderiv i (pderiv j Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i j -
        ∑ a : Fin 3, matOne 3 i j * (pderiv a (pderiv a Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i j) := by
      funext x
      rw [Finset.sum_mul, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    rw [heq]
    exact (hint_ent i j i j).sub (integrable_finsetSum Finset.univ fun a _ => (hint_ent a a i j).const_mul _)
  rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_rhs_ij i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ => hint_rhs_ij _ j]
  have hterm : ∀ i j : Fin 3,
      ∫ x : Vec 3, ((h.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjH Nχ x i j =
        (∫ x : Vec 3, pderiv i (pderiv j Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i j) -
        (if i = j then ∑ a : Fin 3, ∫ x : Vec 3, pderiv a (pderiv a Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i i else 0) := by
    intro i j
    unfold flatAdjH
    by_cases hij : i = j
    · subst hij
      have h1 : matOne 3 i i = 1 := by simp [matOne]
      simp only [h1, mul_one, ↓reduceIte]
      have heq : (fun x : Vec 3 => ((h.1.val : Vec 3 → Sym2Tensor) x).val i i *
          (pderiv i (pderiv i Nχ) x - ∑ a : Fin 3, pderiv a (pderiv a Nχ) x)) =
        fun x => pderiv i (pderiv i Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i i -
          ∑ a : Fin 3, pderiv a (pderiv a Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i i := by
        funext x; rw [mul_sub, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun a _ => by ring
      rw [heq, integral_sub (hint_ent i i i i) (integrable_finsetSum Finset.univ fun a _ => hint_ent a a i i),
          integral_finsetSum Finset.univ fun a _ => hint_ent a a i i]
    · have h0 : matOne 3 i j = 0 := by simp [matOne, hij]
      simp only [h0, mul_zero, sub_zero, hij, ↓reduceIte]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i a =>
    ∫ x : Vec 3, pderiv a (pderiv a Nχ) x * ((h.1.val : Vec 3 → Sym2Tensor) x).val i i)]

theorem weakLinM_distributional (k : H01 Sym2Tensor) {Y : Vec 3 → Vec 3} (hY : ContDiff ℝ ∞ Y) :
    ∫ x : Vec 3, ⟪(weakLinM k : Vec 3 → EuclVec) x, toE3 (Y x)⟫ =
      ∫ x : Vec 3, ∑ i : Fin 3, ∑ j : Fin 3, ((k.1.val : Vec 3 → Sym2Tensor) x).val i j *
        flatAdjK Y x i j := by
  let χ := unitBallCutoff
  let Yχ : Vec 3 → Vec 3 := fun x j => χ x * Y x j
  have hYχ_j : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x => Yχ x j) := fun j =>
    unitBallCutoff_contDiff.mul (contDiff_pi.mp hY j)
  have hYχ_cs : ∀ j : Fin 3, HasCompactSupport (fun x => Yχ x j) := fun j =>
    unitBallCutoff_hasCompactSupport.mul_right
  have hY_eq : ∀ x ∈ unitBall, Yχ x = Y x := fun x hx => by
    funext j; simp [Yχ, χ, unitBallCutoff_eq_one_of_mem hx]
  have hY_d1_eq : ∀ a j : Fin 3, ∀ x ∈ unitBall,
      pderiv a (fun y => Yχ y j) x = pderiv a (fun y => Y y j) x := fun a j x hx => by
    have hev : (fun y => Yχ y j) =ᶠ[𝓝 x] (fun y => Y y j) := by
      filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy
      exact congrFun (hY_eq y hy) j
    exact pderiv_congr a hev

  have hlhs : ∫ x : Vec 3, ⟪(weakLinM k : Vec 3 → EuclVec) x, toE3 (Y x)⟫ =
      ∫ x : Vec 3, ⟪(weakLinM k : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [weakLinM_supportedInB k] with x hx
    by_cases hm : x ∈ unitBall
    · rw [hY_eq x hm]
    · simp [hx hm]
  have hrhs : ∫ x : Vec 3, (∑ i : Fin 3, ∑ j : Fin 3, ((k.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjK Y x i j) =
      ∫ x : Vec 3, ∑ i : Fin 3, ∑ j : Fin 3, ((k.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjK Yχ x i j := by
    refine integral_congr_ae ?_
    filter_upwards [H01.supportedInB_val k] with x hx
    by_cases hm : x ∈ unitBall
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      unfold flatAdjK
      rw [hY_d1_eq i j x hm, hY_d1_eq j i x hm]
      congr 1; congr 1; congr 1
      exact Finset.sum_congr rfl fun a _ => (hY_d1_eq a a x hm).symm
    · simp [hx hm]
  rw [hlhs, hrhs]

  have hwd1_ent : ∀ a i j b : Fin 3,
      ∫ x : Vec 3, Yχ x b * (compL2R3 (Sym2Tensor.entryCLM i j) (k.1.d1 a) : Vec 3 → ℝ) x =
        - ∫ x : Vec 3, pderiv a (fun y => Yχ y b) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j := fun a i j b => by
    have hwd := (k.1.hasWeakDeriv a).comp_clm (Sym2Tensor.entryCLM i j)
    have h1 := hwd (fun y => Yχ y b) (hYχ_j b) (hYχ_cs b)
    have h1' : ∫ x : Vec 3, pderiv a (fun y => Yχ y b) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j =
        - ∫ x : Vec 3, Yχ x b * (compL2R3 (Sym2Tensor.entryCLM i j) (k.1.d1 a) : Vec 3 → ℝ) x := by
      calc
        _ = ∫ x : Vec 3, pderiv a (fun y => Yχ y b) x • (compL2R3 (Sym2Tensor.entryCLM i j) k.1.val : Vec 3 → ℝ) x := by
              refine integral_congr_ae ?_
              filter_upwards [compL2R3_coeFn (Sym2Tensor.entryCLM i j) k.1.val] with x hx
              rw [hx]; rfl
        _ = - ∫ x : Vec 3, Yχ x b • (compL2R3 (Sym2Tensor.entryCLM i j) (k.1.d1 a) : Vec 3 → ℝ) x := h1
        _ = _ := rfl
    linarith
  have hint_prod : ∀ (b : Fin 3) (u : L2R3 ℝ), Integrable (fun x => Yχ x b * (u : Vec 3 → ℝ) x) volume :=
    fun b u => integrable_smul_L2R3 (hYχ_j b) (hYχ_cs b) u
  have hsum_int : ∀ (b : Fin 3) {ι : Type} (s : Finset ι) (f : ι → L2R3 ℝ),
      ∫ x : Vec 3, Yχ x b * ((∑ a ∈ s, f a : L2R3 ℝ) : Vec 3 → ℝ) x =
        ∑ a ∈ s, ∫ x : Vec 3, Yχ x b * (f a : Vec 3 → ℝ) x := by
    intro b ι s f
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 : (fun x : Vec 3 => Yχ x b * ((0 : L2R3 ℝ) : Vec 3 → ℝ) x) =ᵐ[volume] fun _ => (0 : ℝ) :=
        (Lp.coeFn_zero ℝ 2 volume).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae h0, integral_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have hadd : (fun x : Vec 3 => Yχ x b * ((f a + ∑ c ∈ s, f c : L2R3 ℝ) : Vec 3 → ℝ) x) =ᵐ[volume]
          fun x => Yχ x b * (f a : Vec 3 → ℝ) x + Yχ x b * ((∑ c ∈ s, f c : L2R3 ℝ) : Vec 3 → ℝ) x :=
        (Lp.coeFn_add (f a) (∑ c ∈ s, f c)).mono fun x hx => by
          dsimp only; rw [hx, Pi.add_apply, mul_add]
      rw [integral_congr_ae hadd, integral_add (hint_prod b (f a)) (hint_prod b (∑ c ∈ s, f c)), ih]

  have hinner_basis : ∀ (j : Fin 3) (u : L2R3 ℝ),
      (fun x => ⟪(compL2R3 (euclBasisCLM j) u : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫) =ᵐ[volume]
        fun x => Yχ x j * (u : Vec 3 → ℝ) x := fun j u => by
    filter_upwards [compL2R3_coeFn (euclBasisCLM j) u] with x hx
    rw [hx, euclBasisCLM_apply, inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, toE3_apply, eVec, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conj_trivial]
    ring
  have hint_inner_j : ∀ j : Fin 3,
      Integrable (fun x => ⟪(compL2R3 (euclBasisCLM j) ((2 : ℝ) •
        ((∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM j i) (k.1.d1 i)) -
         (∑ a : Fin 3, compL2R3 (Sym2Tensor.entryCLM a a) (k.1.d1 j)))) : Vec 3 → EuclVec) x,
        toE3 (Yχ x)⟫) volume := fun j =>
    (hint_prod j _).congr (hinner_basis j _).symm
  have hsum_inner : ∀ {ι : Type} (s : Finset ι) (f : ι → L2R3 EuclVec),
      (∀ a ∈ s, Integrable (fun x => ⟪(f a : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫) volume) →
      ∫ x : Vec 3, ⟪((∑ a ∈ s, f a : L2R3 EuclVec) : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫ =
        ∑ a ∈ s, ∫ x : Vec 3, ⟪(f a : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫ := by
    intro ι s f hf
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 : (fun x : Vec 3 => ⟪((0 : L2R3 EuclVec) : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫) =ᵐ[volume]
          fun _ => (0 : ℝ) :=
        (Lp.coeFn_zero EuclVec 2 volume).mono fun x hx => by
          dsimp only; rw [hx, Pi.zero_apply, inner_zero_left]
      rw [integral_congr_ae h0, integral_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have hs_int : Integrable (fun x => ⟪((∑ b ∈ s, f b : L2R3 EuclVec) : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫) volume := by
        have hY_cd : ContDiff ℝ ∞ (fun x => toE3 (Yχ x)) :=
          toE3.contDiff.comp (contDiff_pi.mpr hYχ_j)
        have hY_cs : HasCompactSupport (fun x => toE3 (Yχ x)) := by
          refine HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact 2) fun x hx => ?_
          by_contra hnot
          have hz : unitBallCutoff x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
            hnot (by
              have hsub : tsupport unitBallCutoff ⊆ closedBallE 2 := by
                let b : ContDiffBump (0 : EuclVec) := ⟨1, 2, one_pos, by norm_num⟩
                refine closure_minimal (fun y hy => ?_) (closedBallE_isCompact 2).isClosed
                have h1 : toE3 y ∈ tsupport b := subset_closure hy
                rw [b.tsupport_eq] at h1; rwa [closedBallE_eq_preimage]
              exact hsub hm)
          exact hx (by ext j; simp [Yχ, χ, hz])
        have hY_Lp : MemLp (fun x => toE3 (Yχ x)) 2 volume :=
          hY_cd.continuous.memLp_of_hasCompactSupport hY_cs
        exact (L2.integrable_inner (∑ b ∈ s, f b) (hY_Lp.toLp _)).congr
          ((MemLp.coeFn_toLp hY_Lp).mono fun x hx => by dsimp only; rw [hx])
      have hadd : (fun x : Vec 3 => ⟪((f a + ∑ b ∈ s, f b : L2R3 EuclVec) : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫) =ᵐ[volume]
          fun x => ⟪(f a : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫ +
            ⟪((∑ b ∈ s, f b : L2R3 EuclVec) : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫ :=
        (Lp.coeFn_add (f a) (∑ b ∈ s, f b)).mono fun x hx => by
          dsimp only; rw [hx, Pi.add_apply, inner_add_left]
      rw [integral_congr_ae hadd,
          integral_add (hf a (Finset.mem_cons_self a s)) hs_int,
          ih fun b hb => hf b (Finset.mem_cons_of_mem hb)]
  have hlhs_exp : ∫ x : Vec 3, ⟪(weakLinM k : Vec 3 → EuclVec) x, toE3 (Yχ x)⟫ =
      ∑ j : Fin 3, 2 * (
        -(∑ i : Fin 3, ∫ x : Vec 3, pderiv i (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val j i) +
         (∑ a : Fin 3, ∫ x : Vec 3, pderiv j (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val a a)) := by
    rw [weakLinM_apply]
    rw [hsum_inner (Finset.univ : Finset (Fin 3)) _ fun j _ => hint_inner_j j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_congr_ae (hinner_basis j _)]
    have hsm : (fun x : Vec 3 => Yχ x j * (((2 : ℝ) •
          ((∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM j i) (k.1.d1 i)) -
           (∑ a : Fin 3, compL2R3 (Sym2Tensor.entryCLM a a) (k.1.d1 j))) : L2R3 ℝ) : Vec 3 → ℝ) x) =ᵐ[volume]
        fun x => (2 : ℝ) * (Yχ x j *
          (((∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM j i) (k.1.d1 i)) -
            (∑ a : Fin 3, compL2R3 (Sym2Tensor.entryCLM a a) (k.1.d1 j)) : L2R3 ℝ) : Vec 3 → ℝ) x) :=
      (Lp.coeFn_smul (2 : ℝ) _).mono fun x hx => by
        dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]; ring
    rw [integral_congr_ae hsm, integral_const_mul]
    congr 1
    have hsub : (fun x : Vec 3 => Yχ x j *
          (((∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM j i) (k.1.d1 i)) -
            (∑ a : Fin 3, compL2R3 (Sym2Tensor.entryCLM a a) (k.1.d1 j)) : L2R3 ℝ) : Vec 3 → ℝ) x) =ᵐ[volume]
        fun x => Yχ x j * ((∑ i : Fin 3, compL2R3 (Sym2Tensor.entryCLM j i) (k.1.d1 i) : L2R3 ℝ) : Vec 3 → ℝ) x -
          Yχ x j * ((∑ a : Fin 3, compL2R3 (Sym2Tensor.entryCLM a a) (k.1.d1 j) : L2R3 ℝ) : Vec 3 → ℝ) x :=
      (Lp.coeFn_sub _ _).mono fun x hx => by dsimp only; rw [hx, Pi.sub_apply, mul_sub]
    rw [integral_congr_ae hsub, integral_sub (hint_prod j _) (hint_prod j _),
        hsum_int j (Finset.univ : Finset (Fin 3)) _, hsum_int j (Finset.univ : Finset (Fin 3)) _]
    simp_rw [hwd1_ent, Finset.sum_neg_distrib]
    ring
  rw [hlhs_exp]

  have hint_ent : ∀ a b i j : Fin 3,
      Integrable (fun x : Vec 3 => pderiv a (fun y => Yχ y b) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j) volume :=
    fun a b i j =>
      (integrable_smul_L2R3 (pderiv_contDiff a (hYχ_j b)) (hasCompactSupport_pderiv a (hYχ_cs b))
        (compL2R3 (Sym2Tensor.entryCLM i j) k.1.val)).congr
        ((compL2R3_coeFn (Sym2Tensor.entryCLM i j) k.1.val).mono fun x hx => by dsimp only; rw [hx]; rfl)
  have hint_rhs_ij : ∀ i j : Fin 3,
      Integrable (fun x : Vec 3 => ((k.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjK Yχ x i j) volume := fun i j => by
    unfold flatAdjK
    have heq : (fun x : Vec 3 => ((k.1.val : Vec 3 → Sym2Tensor) x).val i j *
        (2 * (∑ a : Fin 3, pderiv a (fun y => Yχ y a) x) * matOne 3 i j -
          (pderiv i (fun y => Yχ y j) x + pderiv j (fun y => Yχ y i) x))) =
      fun x => (∑ a : Fin 3, (2 * matOne 3 i j) * (pderiv a (fun y => Yχ y a) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j)) -
        (pderiv i (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j +
         pderiv j (fun y => Yχ y i) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j) := by
      funext x; rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => by ring
      · ring
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun a _ => (hint_ent a a i j).const_mul _).sub
      ((hint_ent i j i j).add (hint_ent j i i j))
  rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_rhs_ij i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ => hint_rhs_ij _ j]
  have hterm : ∀ i j : Fin 3,
      ∫ x : Vec 3, ((k.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjK Yχ x i j =
        (if i = j then 2 * ∑ a : Fin 3, ∫ x : Vec 3, pderiv a (fun y => Yχ y a) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i i else 0) -
        ((∫ x : Vec 3, pderiv i (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j) +
         (∫ x : Vec 3, pderiv j (fun y => Yχ y i) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j)) := by
    intro i j
    unfold flatAdjK
    by_cases hij : i = j
    · subst hij
      have h1 : matOne 3 i i = 1 := by simp [matOne]
      simp only [h1, mul_one, ↓reduceIte]
      have heq : (fun x : Vec 3 => ((k.1.val : Vec 3 → Sym2Tensor) x).val i i *
          (2 * (∑ a : Fin 3, pderiv a (fun y => Yχ y a) x) -
            (pderiv i (fun y => Yχ y i) x + pderiv i (fun y => Yχ y i) x))) =
        fun x => 2 * (∑ a : Fin 3, pderiv a (fun y => Yχ y a) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i i) -
          (pderiv i (fun y => Yχ y i) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i i +
           pderiv i (fun y => Yχ y i) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i i) := by
        funext x; rw [mul_sub]
        congr 1
        · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        · ring
      have hint_two : Integrable (fun x : Vec 3 =>
          pderiv i (fun y => Yχ y i) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i i +
          pderiv i (fun y => Yχ y i) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i i) volume :=
        (hint_ent i i i i).add (hint_ent i i i i)
      rw [heq, integral_sub ((integrable_finsetSum Finset.univ fun a _ => hint_ent a a i i).const_mul 2) hint_two,
          integral_const_mul, integral_finsetSum Finset.univ fun a _ => hint_ent a a i i,
          integral_add (hint_ent i i i i) (hint_ent i i i i)]
    · have h0 : matOne 3 i j = 0 := by simp [matOne, hij]
      simp only [h0, mul_zero, zero_sub, hij, ↓reduceIte]
      have heq : (fun x : Vec 3 => ((k.1.val : Vec 3 → Sym2Tensor) x).val i j *
          -(pderiv i (fun y => Yχ y j) x + pderiv j (fun y => Yχ y i) x)) =
        fun x => -(pderiv i (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j +
          pderiv j (fun y => Yχ y i) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j) := by
        funext x; ring
      rw [heq, integral_neg, integral_add (hint_ent i j i j) (hint_ent j i i j)]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.sum_add_distrib]

  have hsym_int : ∀ i j : Fin 3,
      ∫ x : Vec 3, pderiv i (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j =
        ∫ x : Vec 3, pderiv i (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val j i :=
    fun i j => integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only; rw [((k.1.val : Vec 3 → Sym2Tensor) x).symm i j])
  have hswap1 :
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Vec 3, pderiv j (fun y => Yχ y i) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j) =
      ∑ j : Fin 3, ∑ i : Fin 3, ∫ x : Vec 3, pderiv i (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val j i :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => rfl
  have hswap2 :
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Vec 3, pderiv i (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i j) =
      ∑ j : Fin 3, ∑ i : Fin 3, ∫ x : Vec 3, pderiv i (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hsym_int i j
  have hswap3 :
      (∑ i : Fin 3, 2 * ∑ a : Fin 3, ∫ x : Vec 3, pderiv a (fun y => Yχ y a) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val i i) =
      ∑ j : Fin 3, 2 * ∑ a : Fin 3, ∫ x : Vec 3, pderiv j (fun y => Yχ y j) x * ((k.1.val : Vec 3 → Sym2Tensor) x).val a a := by
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  rw [hswap1, hswap2, hswap3]
  simp_rw [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem weakLin0_distributional (hk : H02 Sym2Tensor × H01 Sym2Tensor)
    {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3} (hN : ContDiff ℝ ∞ N) (hY : ContDiff ℝ ∞ Y) :
    ∫ x : Vec 3, ((weakLin0 hk).1 : Vec 3 → ℝ) x * N x +
        ⟪((weakLin0 hk).2 : Vec 3 → EuclVec) x, toE3 (Y x)⟫ =
      ∫ x : Vec 3, (innerMat flatMetric ((hk.1.1.val : Vec 3 → Sym2Tensor) x).val
          (adjEinsteinH flatMetric zeroExtrinsic N Y x) x +
        innerMat flatMetric ((hk.2.1.val : Vec 3 → Sym2Tensor) x).val
          (adjEinsteinK flatMetric zeroExtrinsic N Y x) x) * volDensity flatMetric x := by
  have hint1 : Integrable (fun x : Vec 3 => ((weakLin0 hk).1 : Vec 3 → ℝ) x * N x) volume := by
    let Nχ : Vec 3 → ℝ := fun x => unitBallCutoff x * N x
    have hcd : ContDiff ℝ ∞ Nχ := unitBallCutoff_contDiff.mul hN
    have hcs : HasCompactSupport Nχ := unitBallCutoff_hasCompactSupport.mul_right
    exact (integrable_smul_L2R3 hcd hcs (weakLinH hk.1)).congr (by
      filter_upwards [weakLinH_supportedInB hk.1] with x hx
      by_cases hm : x ∈ unitBall
      · simp [Nχ, unitBallCutoff_eq_one_of_mem hm, mul_comm, weakLin0]
      · simp [hx hm, weakLin0])
  have hint2 : Integrable (fun x : Vec 3 => ⟪((weakLin0 hk).2 : Vec 3 → EuclVec) x, toE3 (Y x)⟫) volume := by
    let Yχ : Vec 3 → EuclVec := fun x => toE3 (fun j => unitBallCutoff x * Y x j)
    have hcd : ContDiff ℝ ∞ Yχ := toE3.contDiff.comp (contDiff_pi.mpr fun j =>
      unitBallCutoff_contDiff.mul (contDiff_pi.mp hY j))
    have hcs : HasCompactSupport Yχ := by
      refine HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact 2) fun x hx => ?_
      by_contra hnot
      have hz : unitBallCutoff x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hnot (by
          let b : ContDiffBump (0 : EuclVec) := ⟨1, 2, one_pos, by norm_num⟩
          have hsub : tsupport unitBallCutoff ⊆ closedBallE 2 :=
            closure_minimal (fun y hy => by
              have h1 : toE3 y ∈ tsupport b := subset_closure hy
              rw [b.tsupport_eq] at h1; rwa [closedBallE_eq_preimage]) (closedBallE_isCompact 2).isClosed
          exact hsub hm)
      exact hx (by ext j; simp [Yχ, hz])
    have hY_Lp : MemLp Yχ 2 volume := hcd.continuous.memLp_of_hasCompactSupport hcs
    exact (L2.integrable_inner (weakLinM hk.2) (hY_Lp.toLp Yχ)).congr (by
      filter_upwards [weakLinM_supportedInB hk.2, MemLp.coeFn_toLp hY_Lp] with x hx hY'
      rw [hY']
      by_cases hm : x ∈ unitBall
      · have heq : Yχ x = toE3 (Y x) := by ext j; simp [Yχ, unitBallCutoff_eq_one_of_mem hm]
        rw [heq]; rfl
      · simp [hx hm, weakLin0])
  have hint3 : Integrable (fun x : Vec 3 => ∑ i : Fin 3, ∑ j : Fin 3,
      ((hk.1.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjH N x i j) volume := by
    refine integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => ?_
    let fχ : Vec 3 → ℝ := fun x => unitBallCutoff x * flatAdjH N x i j
    have hcd : ContDiff ℝ ∞ fχ := by
      refine unitBallCutoff_contDiff.mul ?_
      unfold flatAdjH
      exact (pderiv_contDiff i (pderiv_contDiff j hN)).sub
        ((ContDiff.sum fun a _ => pderiv_contDiff a (pderiv_contDiff a hN)).mul contDiff_const)
    have hcs : HasCompactSupport fχ := unitBallCutoff_hasCompactSupport.mul_right
    exact (integrable_smul_L2R3 hcd hcs (compL2R3 (Sym2Tensor.entryCLM i j) hk.1.1.val)).congr (by
      filter_upwards [compL2R3_coeFn (Sym2Tensor.entryCLM i j) hk.1.1.val, H02.supportedInB_val hk.1] with x hc hs
      rw [hc]
      by_cases hm : x ∈ unitBall
      · simp [fχ, unitBallCutoff_eq_one_of_mem hm, mul_comm]
      · simp [hs hm])
  have hint4 : Integrable (fun x : Vec 3 => ∑ i : Fin 3, ∑ j : Fin 3,
      ((hk.2.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjK Y x i j) volume := by
    refine integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => ?_
    let fχ : Vec 3 → ℝ := fun x => unitBallCutoff x * flatAdjK Y x i j
    have hcd : ContDiff ℝ ∞ fχ := by
      refine unitBallCutoff_contDiff.mul ?_
      unfold flatAdjK
      exact ((contDiff_const.mul (ContDiff.sum fun a _ =>
        pderiv_contDiff a (contDiff_pi.mp hY a))).mul contDiff_const).sub
        ((pderiv_contDiff i (contDiff_pi.mp hY j)).add (pderiv_contDiff j (contDiff_pi.mp hY i)))
    have hcs : HasCompactSupport fχ := unitBallCutoff_hasCompactSupport.mul_right
    exact (integrable_smul_L2R3 hcd hcs (compL2R3 (Sym2Tensor.entryCLM i j) hk.2.1.val)).congr (by
      filter_upwards [compL2R3_coeFn (Sym2Tensor.entryCLM i j) hk.2.1.val, H01.supportedInB_val hk.2] with x hc hs
      rw [hc]
      by_cases hm : x ∈ unitBall
      · simp [fχ, unitBallCutoff_eq_one_of_mem hm, mul_comm]
      · simp [hs hm])
  rw [integral_add hint1 hint2]
  have hrhs_eq : (fun x : Vec 3 => (innerMat flatMetric ((hk.1.1.val : Vec 3 → Sym2Tensor) x).val
        (adjEinsteinH flatMetric zeroExtrinsic N Y x) x +
      innerMat flatMetric ((hk.2.1.val : Vec 3 → Sym2Tensor) x).val
        (adjEinsteinK flatMetric zeroExtrinsic N Y x) x) * volDensity flatMetric x) =
    fun x => (∑ i : Fin 3, ∑ j : Fin 3, ((hk.1.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjH N x i j) +
      (∑ i : Fin 3, ∑ j : Fin 3, ((hk.2.1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjK Y x i j) := by
    funext x
    rw [volDensity_flat, mul_one, innerMat_flat, innerMat_flat, adjEinsteinH_flat_eq, adjEinsteinK_flat_eq]
  rw [hrhs_eq, integral_add hint3 hint4]
  exact congrArg₂ (· + ·) (weakLinH_distributional hk.1 hN) (weakLinM_distributional hk.2 hY)

def affineLapse : Fin 4 → Vec 3 → ℝ
  | 0 => fun _ => 1
  | 1 => fun x => x 0
  | 2 => fun x => x 1
  | 3 => fun x => x 2

def killingShift : Fin 6 → Vec 3 → Vec 3
  | 0 => fun _ => eVec 0
  | 1 => fun _ => eVec 1
  | 2 => fun _ => eVec 2
  | 3 => fun x => ![-x 1, x 0, 0]
  | 4 => fun x => ![-x 2, 0, x 0]
  | 5 => fun x => ![0, -x 2, x 1]

def flatKIDBasis : Fin 10 → (Vec 3 → ℝ) × (Vec 3 → Vec 3) :=
  fun γ =>
    if h : γ.val < 4 then (affineLapse ⟨γ.val, h⟩, 0)
    else (0, killingShift ⟨γ.val - 4, by omega⟩)

lemma affineLapse_contDiff (α : Fin 4) : ContDiff ℝ ∞ (affineLapse α) := by
  fin_cases α
  · exact contDiff_const
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2

lemma killingShift_contDiff (β : Fin 6) : ContDiff ℝ ∞ (killingShift β) := by
  fin_cases β
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_pi.mpr fun j => by
      fin_cases j
      · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).neg
      · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
      · exact contDiff_const
  · exact contDiff_pi.mpr fun j => by
      fin_cases j
      · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).neg
      · exact contDiff_const
      · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  · exact contDiff_pi.mpr fun j => by
      fin_cases j
      · exact contDiff_const
      · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).neg
      · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1

lemma flatAdjH_affineLapse (α : Fin 4) (x : Vec 3) : flatAdjH (affineLapse α) x = 0 := by
  have hp2 : ∀ a b : Fin 3, pderiv a (pderiv b (affineLapse α)) x = 0 := fun a b => by
    fin_cases α
    · have h1 : pderiv b (fun _ : Vec 3 => (1 : ℝ)) = fun _ => 0 := funext fun y => pderiv_const b 1 y
      change pderiv a (pderiv b (fun _ : Vec 3 => (1 : ℝ))) x = 0
      rw [h1]; exact pderiv_const a 0 x
    · have h1 : pderiv b (fun y : Vec 3 => y 0) = fun _ => if b = 0 then 1 else 0 :=
        funext fun y => pderiv_coord b 0 y
      change pderiv a (pderiv b (fun y : Vec 3 => y 0)) x = 0
      rw [h1]; exact pderiv_const a _ x
    · have h1 : pderiv b (fun y : Vec 3 => y 1) = fun _ => if b = 1 then 1 else 0 :=
        funext fun y => pderiv_coord b 1 y
      change pderiv a (pderiv b (fun y : Vec 3 => y 1)) x = 0
      rw [h1]; exact pderiv_const a _ x
    · have h1 : pderiv b (fun y : Vec 3 => y 2) = fun _ => if b = 2 then 1 else 0 :=
        funext fun y => pderiv_coord b 2 y
      change pderiv a (pderiv b (fun y : Vec 3 => y 2)) x = 0
      rw [h1]; exact pderiv_const a _ x
  funext i j
  unfold flatAdjH
  simp [hp2]

lemma flatAdjK_killingShift (β : Fin 6) (x : Vec 3) : flatAdjK (killingShift β) x = 0 := by
  have hkill : ∀ i j : Fin 3,
      pderiv i (fun y => killingShift β y j) x + pderiv j (fun y => killingShift β y i) x = 0 := by
    intro i j
    fin_cases β
    · simp [killingShift, pderiv_const]
    · simp [killingShift, pderiv_const]
    · simp [killingShift, pderiv_const]
    · fin_cases i <;> fin_cases j <;>
        simp [killingShift, pderiv_const, pderiv_neg, pderiv_coord]
    · fin_cases i <;> fin_cases j <;>
        simp [killingShift, pderiv_const, pderiv_neg, pderiv_coord]
    · fin_cases i <;> fin_cases j <;>
        simp [killingShift, pderiv_const, pderiv_neg, pderiv_coord]
  have hdiv : ∑ a : Fin 3, pderiv a (fun y => killingShift β y a) x = 0 :=
    Finset.sum_eq_zero fun a _ => by linarith [hkill a a]
  funext i j
  unfold flatAdjK
  rw [hdiv, hkill i j]
  simp

theorem affine_killing_isKID (a : Fin 4 → ℝ) (b : Fin 6 → ℝ) :
    IsKID flatMetric zeroExtrinsic unitBall
      (fun x => ∑ α : Fin 4, a α * affineLapse α x)
      (fun x => ∑ β : Fin 6, b β • killingShift β x) := by
  have hN : ContDiff ℝ ∞ (fun x => ∑ α : Fin 4, a α * affineLapse α x) :=
    ContDiff.sum fun α _ => contDiff_const.mul (affineLapse_contDiff α)
  have hY : ContDiff ℝ ∞ (fun x => ∑ β : Fin 6, b β • killingShift β x) :=
    ContDiff.sum fun β _ => (killingShift_contDiff β).const_smul (b β)
  refine ⟨hN, hY, fun x _ => ?_⟩
  rw [adjEinstein_flat_eq]
  refine Prod.ext ?_ ?_
  · funext i j
    have hp2 : ∀ p q : Fin 3, pderiv p (pderiv q (fun y => ∑ α : Fin 4, a α * affineLapse α y)) x = 0 := fun p q => by
      have h1 : pderiv q (fun y => ∑ α : Fin 4, a α * affineLapse α y) =
          fun y => ∑ α : Fin 4, a α * pderiv q (affineLapse α) y := by
        funext y
        rw [pderiv_sum Finset.univ q fun α _ =>
          (affineLapse_contDiff α).differentiable (by simp) y |>.const_mul (a α)]
        exact Finset.sum_congr rfl fun α _ =>
          pderiv_const_mul q (a α) ((affineLapse_contDiff α).differentiable (by simp) y)
      rw [h1, pderiv_sum Finset.univ p fun α _ =>
        ((pderiv_contDiff q (affineLapse_contDiff α)).differentiable (by simp) x).const_mul (a α)]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [pderiv_const_mul p (a α) ((pderiv_contDiff q (affineLapse_contDiff α)).differentiable (by simp) x)]
      have h0 : pderiv p (pderiv q (affineLapse α)) x = 0 := by
        have hA := flatAdjH_affineLapse α x
        have htr : ∑ c : Fin 3, flatAdjH (affineLapse α) x c c = 0 := by simp [hA]
        have hlap : ∑ c : Fin 3, pderiv c (pderiv c (affineLapse α)) x = 0 := by
          unfold flatAdjH at htr
          simp only [matOne, Matrix.one_apply, ↓reduceIte, mul_one, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
          norm_num at htr; linarith
        have hij := congrFun (congrFun hA p) q
        unfold flatAdjH at hij
        simp only [hlap, zero_mul, sub_zero, Pi.zero_apply] at hij
        exact hij
      rw [h0, mul_zero]
    unfold flatAdjH
    simp [hp2]
  · funext i j
    have hpd : ∀ p q : Fin 3, pderiv p (fun y => (∑ β : Fin 6, b β • killingShift β y) q) x =
        ∑ β : Fin 6, b β * pderiv p (fun y => killingShift β y q) x := fun p q => by
      have heq : (fun y => (∑ β : Fin 6, b β • killingShift β y) q) =
          fun y => ∑ β : Fin 6, b β * killingShift β y q := by
        funext y; simp [Finset.sum_apply]
      rw [heq, pderiv_sum Finset.univ p fun β _ =>
        ((contDiff_pi.mp (killingShift_contDiff β) q).differentiable (by simp) x).const_mul (b β)]
      exact Finset.sum_congr rfl fun β _ =>
        pderiv_const_mul p (b β) ((contDiff_pi.mp (killingShift_contDiff β) q).differentiable (by simp) x)
    have hkill : ∀ p q : Fin 3,
        pderiv p (fun y => (∑ β : Fin 6, b β • killingShift β y) q) x +
        pderiv q (fun y => (∑ β : Fin 6, b β • killingShift β y) p) x = 0 := fun p q => by
      rw [hpd p q, hpd q p, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun β _ => ?_
      have hA := flatAdjK_killingShift β x
      have htr : ∑ c : Fin 3, flatAdjK (killingShift β) x c c = 0 := by simp [hA]
      have hdiv : ∑ c : Fin 3, pderiv c (fun y => killingShift β y c) x = 0 := by
        unfold flatAdjK at htr
        simp only [matOne, Matrix.one_apply, ↓reduceIte, mul_one, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at htr
        norm_num at htr; linarith
      have hpq := congrFun (congrFun hA p) q
      unfold flatAdjK at hpq
      simp only [hdiv, mul_zero, zero_mul, zero_sub, neg_eq_zero, Pi.zero_apply] at hpq
      calc
        b β * pderiv p (fun y => killingShift β y q) x + b β * pderiv q (fun y => killingShift β y p) x
            = b β * (pderiv p (fun y => killingShift β y q) x + pderiv q (fun y => killingShift β y p) x) := by ring
        _ = 0 := by rw [hpq, mul_zero]
    have hdiv : ∑ a : Fin 3, pderiv a (fun y => (∑ β : Fin 6, b β • killingShift β y) a) x = 0 :=
      Finset.sum_eq_zero fun a _ => by linarith [hkill a a]
    unfold flatAdjK
    dsimp only
    rw [hdiv, hkill i j]
    simp

lemma eq_const_on_unitBall_of_pderiv_eq_zero {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ i : Fin 3, ∀ x ∈ unitBall, pderiv i f x = 0) {x : Vec 3} (hx : x ∈ unitBall) :
    f x = f 0 := by
  have hzero_fd : ∀ y ∈ unitBall, fderivWithin ℝ f unitBall y = 0 := fun y hy => by
    rw [fderivWithin_of_isOpen unitBall_isOpen hy]
    ext v
    have hv : v = ∑ i : Fin 3, v i • eVec i := by
      ext j; simp [Finset.sum_apply, eVec, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul]
    change ∑ i : Fin 3, v i * pderiv i f y = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h0 i y hy, mul_zero]
  have h0_mem : (0 : Vec 3) ∈ unitBall := by simp [unitBall, euclNormSq]
  exact unitBall_convex.is_const_of_fderivWithin_eq_zero
    (fun y _ => (hf.differentiable (by simp) y).differentiableWithinAt)
    hzero_fd hx h0_mem

theorem flatAdjH_eq_zero_iff_affine {N : Vec 3 → ℝ} (hN : ContDiff ℝ ∞ N) :
    (∀ x ∈ unitBall, flatAdjH N x = 0) ↔
      ∃! a : Fin 4 → ℝ, ∀ x ∈ unitBall, N x = ∑ α : Fin 4, a α * affineLapse α x := by
  constructor
  · intro hzero

    have hd2_zero : ∀ i j : Fin 3, ∀ x ∈ unitBall, pderiv i (pderiv j N) x = 0 := by
      intro i j x hx
      have hA := hzero x hx
      have htr : ∑ c : Fin 3, flatAdjH N x c c = 0 := by simp [hA]
      have hlap : ∑ c : Fin 3, pderiv c (pderiv c N) x = 0 := by
        unfold flatAdjH at htr
        simp only [matOne, Matrix.one_apply, ↓reduceIte, mul_one, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
        norm_num at htr; linarith
      have hij := congrFun (congrFun hA i) j
      unfold flatAdjH at hij
      simpa [hlap] using hij

    have hd1_const : ∀ j : Fin 3, ∀ x ∈ unitBall, pderiv j N x = pderiv j N 0 := fun j x hx =>
      eq_const_on_unitBall_of_pderiv_eq_zero (pderiv_contDiff j hN) (fun i y hy => hd2_zero i j y hy) hx

    let a : Fin 4 → ℝ := ![N 0, pderiv 0 N 0, pderiv 1 N 0, pderiv 2 N 0]
    let diff : Vec 3 → ℝ := fun x => N x - ∑ α : Fin 4, a α * affineLapse α x
    have hdiff_cd : ContDiff ℝ ∞ diff :=
      hN.sub (ContDiff.sum fun α _ => contDiff_const.mul (affineLapse_contDiff α))
    have hdiff_pd : ∀ i : Fin 3, ∀ x ∈ unitBall, pderiv i diff x = 0 := fun i x hx => by
      have hsum_pd : pderiv i (fun y => ∑ α : Fin 4, a α * affineLapse α y) x = pderiv i N 0 := by
        rw [pderiv_sum Finset.univ i fun α _ =>
          ((affineLapse_contDiff α).differentiable (by simp) x).const_mul (a α)]
        simp_rw [fun α => pderiv_const_mul i (a α) ((affineLapse_contDiff α).differentiable (by simp) x)]
        rw [Fin.sum_univ_four]
        fin_cases i <;> simp [a, affineLapse, pderiv_const, pderiv_coord]
      rw [pderiv_sub i (hN.differentiable (by simp) x)
          ((ContDiff.sum fun α _ => contDiff_const.mul (affineLapse_contDiff α)).differentiable (by simp) x),
        hd1_const i x hx, hsum_pd, sub_self]
    refine ⟨a, fun x hx => ?_, fun a' ha' => ?_⟩
    · have h0 := eq_const_on_unitBall_of_pderiv_eq_zero hdiff_cd hdiff_pd hx
      have hd0 : diff 0 = 0 := by
        simp [diff, Fin.sum_univ_four, a, affineLapse]
      rw [hd0] at h0
      exact sub_eq_zero.mp h0
    ·
      have h0_mem : (0 : Vec 3) ∈ unitBall := by simp [unitBall, euclNormSq]
      have he_mem : ∀ k : Fin 3, ((1 / 2 : ℝ) • eVec k) ∈ unitBall := fun k => by
        simp only [mem_unitBall_iff, euclNormSq, Pi.smul_apply, smul_eq_mul, eVec, Pi.single_apply]
        fin_cases k <;> norm_num [Fin.sum_univ_three]
      have h0_eq : N 0 = a' 0 := by
        have := ha' 0 h0_mem
        simpa [Fin.sum_univ_four, affineLapse] using this
      have he_eq : ∀ k : Fin 3, N ((1 / 2 : ℝ) • eVec k) = a' 0 + a' k.succ * (1 / 2 : ℝ) := fun k => by
        have := ha' ((1 / 2 : ℝ) • eVec k) (he_mem k)
        rw [Fin.sum_univ_four] at this
        fin_cases k <;> simpa [affineLapse, eVec, Pi.single_apply] using this
      have hN_orig : ∀ x ∈ unitBall, N x = ∑ α : Fin 4, a α * affineLapse α x := fun x hx => by
        have h0 := eq_const_on_unitBall_of_pderiv_eq_zero hdiff_cd hdiff_pd hx
        have hd0 : diff 0 = 0 := by simp [diff, Fin.sum_univ_four, a, affineLapse]
        rw [hd0] at h0; exact sub_eq_zero.mp h0
      have he_eq_a : ∀ k : Fin 3, N ((1 / 2 : ℝ) • eVec k) = a 0 + a k.succ * (1 / 2 : ℝ) := fun k => by
        have := hN_orig ((1 / 2 : ℝ) • eVec k) (he_mem k)
        rw [Fin.sum_univ_four] at this
        fin_cases k <;> simpa [affineLapse, eVec, Pi.single_apply] using this
      have ha0 : a 0 = N 0 := rfl
      ext α
      fin_cases α
      · change a' 0 = a 0; linarith
      · have h1 : N ((1 / 2 : ℝ) • eVec 0) = a' 0 + a' 1 * (1 / 2 : ℝ) := he_eq 0
        have h2 : N ((1 / 2 : ℝ) • eVec 0) = a 0 + a 1 * (1 / 2 : ℝ) := he_eq_a 0
        change a' 1 = a 1; linarith
      · have h1 : N ((1 / 2 : ℝ) • eVec 1) = a' 0 + a' 2 * (1 / 2 : ℝ) := he_eq 1
        have h2 : N ((1 / 2 : ℝ) • eVec 1) = a 0 + a 2 * (1 / 2 : ℝ) := he_eq_a 1
        change a' 2 = a 2; linarith
      · have h1 : N ((1 / 2 : ℝ) • eVec 2) = a' 0 + a' 3 * (1 / 2 : ℝ) := he_eq 2
        have h2 : N ((1 / 2 : ℝ) • eVec 2) = a 0 + a 3 * (1 / 2 : ℝ) := he_eq_a 2
        change a' 3 = a 3; linarith
  · rintro ⟨a, ha, -⟩ x hx
    have hev : N =ᶠ[𝓝 x] (fun y => ∑ α : Fin 4, a α * affineLapse α y) := by
      filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy using ha y hy
    have hk := (affine_killing_isKID a 0).2.2 x hx
    rw [adjEinstein_flat_eq] at hk
    have hA : flatAdjH (fun y => ∑ α : Fin 4, a α * affineLapse α y) x = 0 := congrArg Prod.fst hk
    have hpd2 : ∀ p q : Fin 3, pderiv p (pderiv q N) x =
        pderiv p (pderiv q (fun y => ∑ α : Fin 4, a α * affineLapse α y)) x := fun p q => by
      have hev1 : pderiv q N =ᶠ[𝓝 x] pderiv q (fun y => ∑ α : Fin 4, a α * affineLapse α y) := by
        filter_upwards [eventually_eventually_nhds.mpr hev] with y hy using pderiv_congr q hy
      exact pderiv_congr p hev1
    funext i j
    have hij := congrFun (congrFun hA i) j
    unfold flatAdjH at hij ⊢
    simp_rw [hpd2]
    exact hij

theorem flatAdjK_eq_zero_iff_killing {Y : Vec 3 → Vec 3} (hY : ContDiff ℝ ∞ Y) :
    (∀ x ∈ unitBall, flatAdjK Y x = 0) ↔
      ∃! b : Fin 6 → ℝ, ∀ x ∈ unitBall, Y x = ∑ β : Fin 6, b β • killingShift β x := by
  constructor
  · intro hzero

    have hkill : ∀ i j : Fin 3, ∀ x ∈ unitBall,
        pderiv i (fun y => Y y j) x + pderiv j (fun y => Y y i) x = 0 := by
      intro i j x hx
      have hA := hzero x hx
      have htr : ∑ c : Fin 3, flatAdjK Y x c c = 0 := by simp [hA]
      have hdiv : ∑ c : Fin 3, pderiv c (fun y => Y y c) x = 0 := by
        unfold flatAdjK at htr
        simp only [matOne, Matrix.one_apply, ↓reduceIte, mul_one, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at htr
        norm_num at htr; linarith
      have hij := congrFun (congrFun hA i) j
      unfold flatAdjK at hij
      simp only [hdiv, mul_zero, zero_mul, zero_sub, neg_eq_zero, Pi.zero_apply] at hij
      exact hij

    have hkill_d : ∀ k i j : Fin 3, ∀ x ∈ unitBall,
        pderiv k (fun y => pderiv i (fun z => Y z j) y) x +
        pderiv k (fun y => pderiv j (fun z => Y z i) y) x = 0 := by
      intro k i j x hx
      have hev : (fun y => pderiv i (fun z => Y z j) y + pderiv j (fun z => Y z i) y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy using hkill i j y hy
      have h0 : pderiv k (fun y => pderiv i (fun z => Y z j) y + pderiv j (fun z => Y z i) y) x = 0 := by
        rw [pderiv_congr k hev]; exact pderiv_const k 0 x
      rw [pderiv_add k ((pderiv_contDiff i (contDiff_pi.mp hY j)).differentiable (by simp) x)
        ((pderiv_contDiff j (contDiff_pi.mp hY i)).differentiable (by simp) x)] at h0
      exact h0
    have hd2_zero : ∀ k i j : Fin 3, ∀ x ∈ unitBall,
        pderiv k (fun y => pderiv i (fun z => Y z j) y) x = 0 := by
      intro k i j x hx
      have e1 := hkill_d k i j x hx
      have e2 := hkill_d i j k x hx
      have e3 := hkill_d j k i x hx
      have c1 : pderiv k (fun y => pderiv j (fun z => Y z i) y) x =
          pderiv j (fun y => pderiv k (fun z => Y z i) y) x :=
        pderiv_comm k j (contDiff_pi.mp hY i).contDiffAt
      have c2 : pderiv i (fun y => pderiv k (fun z => Y z j) y) x =
          pderiv k (fun y => pderiv i (fun z => Y z j) y) x :=
        pderiv_comm i k (contDiff_pi.mp hY j).contDiffAt
      have c3 : pderiv j (fun y => pderiv i (fun z => Y z k) y) x =
          pderiv i (fun y => pderiv j (fun z => Y z k) y) x :=
        pderiv_comm j i (contDiff_pi.mp hY k).contDiffAt
      linarith

    have hd1_const : ∀ i j : Fin 3, ∀ x ∈ unitBall,
        pderiv i (fun y => Y y j) x = pderiv i (fun y => Y y j) 0 := fun i j x hx =>
      eq_const_on_unitBall_of_pderiv_eq_zero (pderiv_contDiff i (contDiff_pi.mp hY j))
        (fun k y hy => hd2_zero k i j y hy) hx
    have h0_mem : (0 : Vec 3) ∈ unitBall := by simp [unitBall, euclNormSq]
    have hΩ_anti : ∀ i j : Fin 3, pderiv i (fun y => Y y j) 0 + pderiv j (fun y => Y y i) 0 = 0 :=
      fun i j => hkill i j 0 h0_mem
    have hΩ_diag : ∀ i : Fin 3, pderiv i (fun y => Y y i) 0 = 0 := fun i => by linarith [hΩ_anti i i]

    let b : Fin 6 → ℝ :=
      ![Y 0 0, Y 0 1, Y 0 2,
        pderiv 0 (fun y => Y y 1) 0,
        pderiv 0 (fun y => Y y 2) 0,
        pderiv 1 (fun y => Y y 2) 0]
    let Yb : Vec 3 → Vec 3 := fun x => ∑ β : Fin 6, b β • killingShift β x
    have hYb_cd : ContDiff ℝ ∞ Yb := ContDiff.sum fun β _ => (killingShift_contDiff β).const_smul (b β)
    have hdiff_eq : ∀ j : Fin 3, ∀ x ∈ unitBall, Y x j = Yb x j := by
      intro j x hx
      let diff : Vec 3 → ℝ := fun y => Y y j - Yb y j
      have hdiff_cd : ContDiff ℝ ∞ diff := (contDiff_pi.mp hY j).sub (contDiff_pi.mp hYb_cd j)
      have hdiff_pd : ∀ i : Fin 3, ∀ y ∈ unitBall, pderiv i diff y = 0 := fun i y hy => by
        rw [pderiv_sub i ((contDiff_pi.mp hY j).differentiable (by simp) y)
          ((contDiff_pi.mp hYb_cd j).differentiable (by simp) y), hd1_const i j y hy]
        have hYb_pd : pderiv i (fun z => Yb z j) y = pderiv i (fun z => Y z j) 0 := by
          have heq : (fun z => Yb z j) = fun z => ∑ β : Fin 6, b β * killingShift β z j := by
            funext z; simp [Yb, Finset.sum_apply]
          rw [heq, pderiv_sum Finset.univ i fun β _ =>
            ((contDiff_pi.mp (killingShift_contDiff β) j).differentiable (by simp) y).const_mul (b β)]
          simp_rw [fun β => pderiv_const_mul i (b β)
            ((contDiff_pi.mp (killingShift_contDiff β) j).differentiable (by simp) y)]
          rw [Fin.sum_univ_six]
          have a01 := hΩ_anti 0 1
          have a02 := hΩ_anti 0 2
          have a12 := hΩ_anti 1 2
          have d0 := hΩ_diag 0
          have d1 := hΩ_diag 1
          have d2 := hΩ_diag 2
          fin_cases i <;> fin_cases j <;>
            simp [b, killingShift, eVec, pderiv_const, pderiv_neg, pderiv_coord] <;>
            linarith
        rw [hYb_pd, sub_self]
      have h0 := eq_const_on_unitBall_of_pderiv_eq_zero hdiff_cd hdiff_pd hx
      have hd0 : diff 0 = 0 := by
        dsimp only [diff, Yb]
        rw [Finset.sum_apply, Fin.sum_univ_six]
        fin_cases j <;> simp [b, killingShift, eVec]
      rw [hd0] at h0
      exact sub_eq_zero.mp h0
    refine ⟨b, fun x hx => funext fun j => hdiff_eq j x hx, fun b' hb' => ?_⟩

    have he_mem : ∀ k : Fin 3, ((1 / 2 : ℝ) • eVec k) ∈ unitBall := fun k => by
      simp only [mem_unitBall_iff, euclNormSq, Pi.smul_apply, smul_eq_mul, eVec, Pi.single_apply]
      fin_cases k <;> norm_num [Fin.sum_univ_three]
    have h0_eq : ∀ j : Fin 3, Y 0 j = b' ⟨j.val, by omega⟩ := fun j => by
      have h := congrFun (hb' 0 h0_mem) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six] at h
      fin_cases j <;> simpa [killingShift, eVec, Pi.single_apply] using h
    have h0_b : ∀ j : Fin 3, Y 0 j = b ⟨j.val, by omega⟩ := fun j => by
      fin_cases j <;> rfl
    have he_b' : ∀ k j : Fin 3, Y ((1 / 2 : ℝ) • eVec k) j =
        (∑ β : Fin 6, b' β • killingShift β ((1 / 2 : ℝ) • eVec k)) j := fun k j =>
      congrFun (hb' _ (he_mem k)) j
    have he_b : ∀ k j : Fin 3, Y ((1 / 2 : ℝ) • eVec k) j =
        (∑ β : Fin 6, b β • killingShift β ((1 / 2 : ℝ) • eVec k)) j := fun k j =>
      hdiff_eq j _ (he_mem k)
    have h00 : b' 0 = b 0 := (h0_eq 0).symm.trans (h0_b 0)
    have h01 : b' 1 = b 1 := (h0_eq 1).symm.trans (h0_b 1)
    have h02 : b' 2 = b 2 := (h0_eq 2).symm.trans (h0_b 2)
    ext β
    fin_cases β
    · exact h00
    · exact h01
    · exact h02
    · have h1 := he_b' 0 1; have h2 := he_b 0 1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six,
        killingShift, eVec, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      change b' 3 = b 3; norm_num at h1 h2; linarith
    · have h1 := he_b' 0 2; have h2 := he_b 0 2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six,
        killingShift, eVec, Pi.single_apply, Matrix.cons_val_two] at h1 h2
      change b' 4 = b 4; norm_num at h1 h2; linarith
    · have h1 := he_b' 1 2; have h2 := he_b 1 2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six,
        killingShift, eVec, Pi.single_apply, Matrix.cons_val_two] at h1 h2
      change b' 5 = b 5; norm_num at h1 h2; linarith
  · rintro ⟨b, hb, -⟩ x hx
    have hev : Y =ᶠ[𝓝 x] (fun y => ∑ β : Fin 6, b β • killingShift β y) := by
      filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy using hb y hy
    have hk := (affine_killing_isKID 0 b).2.2 x hx
    rw [adjEinstein_flat_eq] at hk
    have hA : flatAdjK (fun y => ∑ β : Fin 6, b β • killingShift β y) x = 0 := congrArg Prod.snd hk
    have hpd1 : ∀ p q : Fin 3, pderiv p (fun y => Y y q) x =
        pderiv p (fun y => (∑ β : Fin 6, b β • killingShift β y) q) x := fun p q =>
      pderiv_congr p (hev.mono fun y hy => congrFun hy q)
    funext i j
    have hij := congrFun (congrFun hA i) j
    unfold flatAdjK at hij ⊢
    simp_rw [hpd1]
    exact hij

theorem isKID_flat_unitBall_iff {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3} :
    IsKID flatMetric zeroExtrinsic unitBall N Y ↔
      ContDiff ℝ ∞ N ∧ ContDiff ℝ ∞ Y ∧
        (∃! a : Fin 4 → ℝ, ∀ x ∈ unitBall, N x = ∑ α : Fin 4, a α * affineLapse α x) ∧
        (∃! b : Fin 6 → ℝ, ∀ x ∈ unitBall, Y x = ∑ β : Fin 6, b β • killingShift β x) := by
  unfold IsKID
  constructor
  · rintro ⟨hN, hY, hker⟩
    refine ⟨hN, hY, ?_, ?_⟩
    · exact (flatAdjH_eq_zero_iff_affine hN).mp fun x hx => by
        have h := hker x hx; rw [adjEinstein_flat_eq] at h; exact congrArg Prod.fst h
    · exact (flatAdjK_eq_zero_iff_killing hY).mp fun x hx => by
        have h := hker x hx; rw [adjEinstein_flat_eq] at h; exact congrArg Prod.snd h
  · rintro ⟨hN, hY, ha, hb⟩
    refine ⟨hN, hY, fun x hx => ?_⟩
    rw [adjEinstein_flat_eq]
    exact Prod.ext ((flatAdjH_eq_zero_iff_affine hN).mpr ha x hx)
      ((flatAdjK_eq_zero_iff_killing hY).mpr hb x hx)

lemma affineLapse_memLp (α : Fin 4) : MemLp (affineLapse α) 2 (volume.restrict unitBall) := by
  refine MemLp.of_bound (affineLapse_contDiff α).continuous.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
  have hlt : euclNorm x < 1 := (mem_unitBall_iff_euclNorm x).mp hx
  fin_cases α
  · simp [affineLapse]
  · simpa [affineLapse, Real.norm_eq_abs] using (coord_abs_le_euclNorm x 0).trans hlt.le
  · simpa [affineLapse, Real.norm_eq_abs] using (coord_abs_le_euclNorm x 1).trans hlt.le
  · simpa [affineLapse, Real.norm_eq_abs] using (coord_abs_le_euclNorm x 2).trans hlt.le

lemma killingShift_memLp (β : Fin 6) :
    MemLp (fun x => toE3 (killingShift β x)) 2 (volume.restrict unitBall) := by
  refine MemLp.of_bound (toE3.continuous.comp (killingShift_contDiff β).continuous).aestronglyMeasurable 2 ?_
  filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
  have hlt : euclNormSq x < 1 := hx
  rw [norm_toE3, euclNorm]
  have hsq : euclNormSq (killingShift β x) ≤ 4 := by
    unfold euclNormSq at hlt ⊢
    rw [Fin.sum_univ_three] at hlt ⊢
    fin_cases β <;> simp [killingShift, eVec] <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  calc
    Real.sqrt (euclNormSq (killingShift β x)) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := Real.sqrt_sq (by norm_num)

def affineLapseL2 (α : Fin 4) : L2B ℝ := (affineLapse_memLp α).toLp (affineLapse α)

lemma affineLapseL2_coeFn (α : Fin 4) :
    (affineLapseL2 α : Vec 3 → ℝ) =ᵐ[volume.restrict unitBall] affineLapse α :=
  MemLp.coeFn_toLp (affineLapse_memLp α)

def killingShiftL2 (β : Fin 6) : L2B EuclVec :=
  (killingShift_memLp β).toLp (fun x => toE3 (killingShift β x))

lemma killingShiftL2_coeFn (β : Fin 6) :
    (killingShiftL2 β : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall] fun x => toE3 (killingShift β x) :=
  MemLp.coeFn_toLp (killingShift_memLp β)

def FlatLapseKernelL2 : Submodule ℝ (L2B ℝ) :=
  Submodule.span ℝ (Set.range affineLapseL2)

def FlatShiftKernelL2 : Submodule ℝ (L2B EuclVec) :=
  Submodule.span ℝ (Set.range killingShiftL2)

def FlatKIDKernelL2 : Submodule ℝ (L2B ℝ × L2B EuclVec) :=
  FlatLapseKernelL2.prod FlatShiftKernelL2

lemma affineLapseL2_linearIndependent : LinearIndependent ℝ affineLapseL2 := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hae : (fun x : Vec 3 => ∑ α : Fin 4, a α * affineLapse α x) =ᵐ[volume.restrict unitBall] 0 := by
    have hsum : (∑ α : Fin 4, a α • affineLapseL2 α : L2B ℝ) =ᵐ[volume.restrict unitBall]
        fun x => ∑ α : Fin 4, a α * affineLapse α x := by
      have hgen : ∀ (s : Finset (Fin 4)),
          ((∑ α ∈ s, a α • affineLapseL2 α : L2B ℝ) : Vec 3 → ℝ) =ᵐ[volume.restrict unitBall]
            fun x => ∑ α ∈ s, a α * affineLapse α x := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          rw [Finset.sum_empty]
          exact (Lp.coeFn_zero ℝ 2 (volume.restrict unitBall)).mono fun x hx => by
            simpa [Finset.sum_empty] using hx
        | cons α s hα ih =>
          rw [Finset.sum_cons]
          filter_upwards [Lp.coeFn_add (a α • affineLapseL2 α) (∑ β ∈ s, a β • affineLapseL2 β),
            Lp.coeFn_smul (a α) (affineLapseL2 α), affineLapseL2_coeFn α, ih]
            with x h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_cons]
      exact hgen Finset.univ
    have h0 := Lp.coeFn_zero ℝ 2 (volume.restrict unitBall)
    rw [ha] at hsum
    exact hsum.symm.trans h0
  have hcont : Continuous (fun x : Vec 3 => ∑ α : Fin 4, a α * affineLapse α x) :=
    (ContDiff.sum fun α _ => contDiff_const.mul (affineLapse_contDiff α)).continuous
  have hpt : ∀ x ∈ unitBall, ∑ α : Fin 4, a α * affineLapse α x = 0 := by
    intro x hx
    exact Measure.eqOn_open_of_ae_eq hae unitBall_isOpen hcont.continuousOn continuousOn_const hx
  have huniq := (flatAdjH_eq_zero_iff_affine (N := fun _ => (0 : ℝ)) contDiff_const).mp
    (fun _ _ => by
      have h0 : ∀ a : Fin 3, pderiv a (fun _ : Vec 3 => (0 : ℝ)) = fun _ => 0 := fun a =>
        funext fun y => pderiv_const a 0 y
      funext i j; simp [flatAdjH, h0, pderiv_const])
  have h1 : a = 0 := by
    have ha' : ∀ x ∈ unitBall, (0 : ℝ) = ∑ α : Fin 4, a α * affineLapse α x := fun x hx => (hpt x hx).symm
    have h0' : ∀ x ∈ unitBall, (0 : ℝ) = ∑ α : Fin 4, (0 : Fin 4 → ℝ) α * affineLapse α x := by simp
    exact huniq.unique ha' h0'
  exact fun α => congrFun h1 α

lemma killingShiftL2_linearIndependent : LinearIndependent ℝ killingShiftL2 := by
  rw [Fintype.linearIndependent_iff]
  intro b hb
  have hae : (fun x : Vec 3 => toE3 (∑ β : Fin 6, b β • killingShift β x)) =ᵐ[volume.restrict unitBall] 0 := by
    have hgen : ∀ (s : Finset (Fin 6)),
        ((∑ β ∈ s, b β • killingShiftL2 β : L2B EuclVec) : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
          fun x => ∑ β ∈ s, b β • toE3 (killingShift β x) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty]
        exact (Lp.coeFn_zero EuclVec 2 (volume.restrict unitBall)).mono fun x hx => by
          simpa [Finset.sum_empty] using hx
      | cons β s hβ ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (b β • killingShiftL2 β) (∑ γ ∈ s, b γ • killingShiftL2 γ),
          Lp.coeFn_smul (b β) (killingShiftL2 β), killingShiftL2_coeFn β, ih]
          with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_cons]
    have hsum := hgen Finset.univ
    rw [hb] at hsum
    have h0 := Lp.coeFn_zero EuclVec 2 (volume.restrict unitBall)
    filter_upwards [hsum, h0] with x hx1 hx0
    rw [map_sum]
    simp_rw [map_smul]
    exact hx1.symm.trans hx0
  have hcont : Continuous (fun x : Vec 3 => toE3 (∑ β : Fin 6, b β • killingShift β x)) :=
    toE3.continuous.comp (ContDiff.sum fun β _ => (killingShift_contDiff β).const_smul (b β)).continuous
  have hpt : ∀ x ∈ unitBall, ∑ β : Fin 6, b β • killingShift β x = 0 := fun x hx => by
    have h := Measure.eqOn_open_of_ae_eq hae unitBall_isOpen hcont.continuousOn continuousOn_const hx
    exact toE3.injective (by simpa using h)
  have huniq := (flatAdjK_eq_zero_iff_killing (Y := 0) contDiff_const).mp
    (fun _ _ => by funext i j; simp [flatAdjK, pderiv_const])
  have h1 : b = 0 := huniq.unique (fun x hx => (hpt x hx).symm) (by simp)
  exact fun β => congrFun h1 β

theorem finrank_flatLapseKernelL2 : Module.finrank ℝ FlatLapseKernelL2 = 4 := by
  rw [FlatLapseKernelL2, finrank_span_eq_card affineLapseL2_linearIndependent, Fintype.card_fin]

theorem finrank_flatShiftKernelL2 : Module.finrank ℝ FlatShiftKernelL2 = 6 := by
  rw [FlatShiftKernelL2, finrank_span_eq_card killingShiftL2_linearIndependent, Fintype.card_fin]

theorem finrank_flatKIDKernelL2 : Module.finrank ℝ FlatKIDKernelL2 = 10 := by
  let e : (FlatLapseKernelL2 × FlatShiftKernelL2) ≃ₗ[ℝ] FlatKIDKernelL2 :=
    { toFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      invFun := fun q => (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℝ FlatLapseKernelL2 :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range affineLapseL2)
  have : FiniteDimensional ℝ FlatShiftKernelL2 :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range killingShiftL2)
  rw [← e.finrank_eq, Module.finrank_prod, finrank_flatLapseKernelL2, finrank_flatShiftKernelL2]

def momentH (α : Fin 4) : L2B ℝ →L[ℝ] ℝ :=
  innerSL ℝ (affineLapseL2 α)

def momentM (β : Fin 6) : L2B EuclVec →L[ℝ] ℝ :=
  innerSL ℝ (killingShiftL2 β)

def moment0 (γ : Fin 10) : L2B ℝ × L2B EuclVec →L[ℝ] ℝ :=
  if h : γ.val < 4 then (momentH ⟨γ.val, h⟩).comp (ContinuousLinearMap.fst ℝ (L2B ℝ) (L2B EuclVec))
  else (momentM ⟨γ.val - 4, by omega⟩).comp (ContinuousLinearMap.snd ℝ (L2B ℝ) (L2B EuclVec))

lemma momentH_eq_integral (α : Fin 4) (ρ : L2B ℝ) :
    momentH α ρ = ∫ x in unitBall, (ρ : Vec 3 → ℝ) x * affineLapse α x := by
  unfold momentH
  rw [innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [affineLapseL2_coeFn α] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial]

lemma momentM_eq_integral (β : Fin 6) (J : L2B EuclVec) :
    momentM β J = ∫ x in unitBall, ⟪(J : Vec 3 → EuclVec) x, toE3 (killingShift β x)⟫ := by
  unfold momentM
  rw [innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [killingShiftL2_coeFn β] with x hx
  rw [hx, real_inner_comm]

theorem weakLinH_moment_eq_zero (h : H02 Sym2Tensor) (α : Fin 4) :
    momentH α (restrictB (weakLinH h)) = 0 := by
  rw [momentH_eq_integral]
  have heq : ∫ x in unitBall, (restrictB (weakLinH h) : Vec 3 → ℝ) x * affineLapse α x =
      ∫ x : Vec 3, (weakLinH h : Vec 3 → ℝ) x * affineLapse α x := by
    rw [← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae ?_
    have hres := (ae_restrict_iff' unitBall_measurableSet).mp (restrictB_coeFn (weakLinH h))
    filter_upwards [hres, weakLinH_supportedInB h] with x hr hs
    by_cases hm : x ∈ unitBall
    · rw [Set.indicator_of_mem hm, hr hm]
    · rw [Set.indicator_of_notMem hm, hs hm, zero_mul]
  rw [heq, weakLinH_distributional h (affineLapse_contDiff α)]
  simp [flatAdjH_affineLapse]

theorem weakLinM_moment_eq_zero (k : H01 Sym2Tensor) (β : Fin 6) :
    momentM β (restrictB (weakLinM k)) = 0 := by
  rw [momentM_eq_integral]
  have heq : ∫ x in unitBall, ⟪(restrictB (weakLinM k) : Vec 3 → EuclVec) x, toE3 (killingShift β x)⟫ =
      ∫ x : Vec 3, ⟪(weakLinM k : Vec 3 → EuclVec) x, toE3 (killingShift β x)⟫ := by
    rw [← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae ?_
    have hres := (ae_restrict_iff' unitBall_measurableSet).mp (restrictB_coeFn (weakLinM k))
    filter_upwards [hres, weakLinM_supportedInB k] with x hr hs
    by_cases hm : x ∈ unitBall
    · rw [Set.indicator_of_mem hm, hr hm]
    · rw [Set.indicator_of_notMem hm, hs hm, inner_zero_left]
  rw [heq, weakLinM_distributional k (killingShift_contDiff β)]
  simp [flatAdjK_killingShift]

theorem weakLin0_moment_eq_zero (hk : H02 Sym2Tensor × H01 Sym2Tensor) (γ : Fin 10) :
    moment0 γ (restrictB (weakLin0 hk).1, restrictB (weakLin0 hk).2) = 0 := by
  unfold moment0
  split_ifs with h
  · exact weakLinH_moment_eq_zero hk.1 ⟨γ.val, h⟩
  · exact weakLinM_moment_eq_zero hk.2 ⟨γ.val - 4, by omega⟩

end Gromov.Physics.Einstein.FlatCorrection
end
