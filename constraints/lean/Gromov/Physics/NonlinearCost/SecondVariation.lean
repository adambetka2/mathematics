module

public import Gromov.Physics.NonlinearCost.Leading
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.NonlinearCost

open Finset MeasureTheory Set Filter
open Gromov.Physics Einstein Einstein.FlatCorrection ScalarCurvature
open scoped ContDiff RealInnerProductSpace Topology Matrix
open Shrinking WeakConstraint Obstruction Sensors Gromov.Physics.Dilation Sobolev

def baseFlat : Data 3 := Dilation.base 0 0 0

lemma base_zero_eq_baseFlat (t : ℝ) (x : Vec 3) : Dilation.base t 0 x = baseFlat := by
  have hfn (s : ℝ) : (fun y : Vec 3 => (flatMetric y, second s 0 y)) =
      fun _ : Vec 3 => (matOne 3, (0 : SMat 3)) := by
    funext y; simp [flatMetric, second]
  change Gromov.Targets.jet 2 (fun y => (flatMetric y, second t 0 y)) x =
    Gromov.Targets.jet 2 (fun y => (flatMetric y, second 0 0 y)) 0
  rw [hfn t, hfn 0]
  funext i
  fin_cases i <;> apply ContinuousMultilinearMap.ext <;> intro v <;>
    simp [Gromov.Targets.jet, iteratedFDeriv_zero_apply, iteratedFDeriv_const_of_ne]

lemma baseFlat_mem_dom : baseFlat ∈ (einsteinOp 3).dom :=
  base_zero_eq_baseFlat 0 0 ▸ base_dom 0 (by norm_num) (by simp [ball, closedBallE, euclNorm, euclNormSq])

def d2p (i j : Fin 3) (ψ : Vec 3 → ℝ) (x : Vec 3) : ℝ :=
  pderiv i (pderiv j ψ) x

lemma d2p_contDiff {ψ : Vec 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i j : Fin 3) :
    ContDiff ℝ ∞ (d2p i j ψ) :=
  pderiv_contDiff i (pderiv_contDiff j hψ)

lemma d2p_comm {ψ : Vec 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i j : Fin 3) (x : Vec 3) :
    d2p i j ψ x = d2p j i ψ x :=
  pderiv_comm i j hψ.contDiffAt

lemma d2p_tsupport_subset (i j : Fin 3) (ψ : Vec 3 → ℝ) :
    tsupport (d2p i j ψ) ⊆ tsupport ψ := by
  have h1 : tsupport (pderiv j ψ) ⊆ tsupport ψ := by
    refine closure_minimal ?_ (isClosed_tsupport ψ)
    intro x hx
    have hne : fderiv ℝ ψ x ≠ 0 := by
      intro h0; exact hx (by simp [pderiv, h0])
    exact tsupport_fderiv_subset ℝ (subset_closure hne)
  have h2 : tsupport (d2p i j ψ) ⊆ tsupport (pderiv j ψ) := by
    refine closure_minimal ?_ (isClosed_tsupport (pderiv j ψ))
    intro x hx
    have hne : fderiv ℝ (pderiv j ψ) x ≠ 0 := by
      intro h0; exact hx (by simp [d2p, pderiv, h0])
    exact tsupport_fderiv_subset ℝ (subset_closure hne)
  exact h2.trans h1

def airyMatZ (ψ : Vec 3 → ℝ) (x : Vec 3) : SMat 3 :=
  ![![(1 / 2 : ℝ) * (d2p 1 1 ψ x - d2p 0 0 ψ x), -d2p 0 1 ψ x, 0],
    ![-d2p 0 1 ψ x, (1 / 2 : ℝ) * (d2p 0 0 ψ x - d2p 1 1 ψ x), 0],
    ![0, 0, (-1 / 2 : ℝ) * (d2p 0 0 ψ x + d2p 1 1 ψ x)]]

def airyMatY (ψ : Vec 3 → ℝ) (x : Vec 3) : SMat 3 :=
  ![![(1 / 2 : ℝ) * (d2p 2 2 ψ x - d2p 0 0 ψ x), 0, -d2p 0 2 ψ x],
    ![0, (-1 / 2 : ℝ) * (d2p 0 0 ψ x + d2p 2 2 ψ x), 0],
    ![-d2p 0 2 ψ x, 0, (1 / 2 : ℝ) * (d2p 0 0 ψ x - d2p 2 2 ψ x)]]

lemma airyMatZ_symm (ψ : Vec 3 → ℝ) (x : Vec 3) : IsSymm (airyMatZ ψ x) := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma airyMatY_symm (ψ : Vec 3 → ℝ) (x : Vec 3) : IsSymm (airyMatY ψ x) := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma airyMatZ_contDiff {ψ : Vec 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (airyMatZ ψ) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have h00 := d2p_contDiff hψ 0 0
  have h01 := d2p_contDiff hψ 0 1
  have h11 := d2p_contDiff hψ 1 1
  fin_cases i <;> fin_cases j <;> simp [airyMatZ] <;> fun_prop

lemma airyMatY_contDiff {ψ : Vec 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (airyMatY ψ) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have h00 := d2p_contDiff hψ 0 0
  have h02 := d2p_contDiff hψ 0 2
  have h22 := d2p_contDiff hψ 2 2
  fin_cases i <;> fin_cases j <;> simp [airyMatY] <;> fun_prop

lemma airyMatZ_tsupport_subset (ψ : Vec 3 → ℝ) :
    tsupport (airyMatZ ψ) ⊆ tsupport ψ := by
  refine closure_minimal ?_ (isClosed_tsupport ψ)
  intro x hx
  by_contra hnot
  apply hx
  have h00 : d2p 0 0 ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hnot (d2p_tsupport_subset 0 0 ψ h)
  have h01 : d2p 0 1 ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hnot (d2p_tsupport_subset 0 1 ψ h)
  have h11 : d2p 1 1 ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hnot (d2p_tsupport_subset 1 1 ψ h)
  funext i j; fin_cases i <;> fin_cases j <;> simp [airyMatZ, h00, h01, h11]

lemma airyMatY_tsupport_subset (ψ : Vec 3 → ℝ) :
    tsupport (airyMatY ψ) ⊆ tsupport ψ := by
  refine closure_minimal ?_ (isClosed_tsupport ψ)
  intro x hx
  by_contra hnot
  apply hx
  have h00 : d2p 0 0 ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hnot (d2p_tsupport_subset 0 0 ψ h)
  have h02 : d2p 0 2 ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hnot (d2p_tsupport_subset 0 2 ψ h)
  have h22 : d2p 2 2 ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hnot (d2p_tsupport_subset 2 2 ψ h)
  funext i j; fin_cases i <;> fin_cases j <;> simp [airyMatY, h00, h02, h22]

private lemma symPartCLM_val_of_symm {A : SMat 3} (hA : IsSymm A) :
    (Sym2Tensor.symPartCLM A).val = A := by
  funext i j
  change (1 / 2 : ℝ) * (A i j + A j i) = A i j
  rw [hA j i]; ring

lemma hcs_of_subset {E F : Type*} [Zero E] [Zero F] {f : Vec 3 → E} {g : Vec 3 → F}
    (hf : HasCompactSupport f) (hsub : tsupport g ⊆ tsupport f) : HasCompactSupport g :=
  hf.of_isClosed_subset (isClosed_tsupport g) hsub

private lemma hcs_sq {f : Vec 3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => (f x) ^ 2) :=
  hf.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)

def airyZ (ψ : Bump) : Test :=
  ⟨fun x => Sym2Tensor.symPartCLM (airyMatZ ψ.1 x),
   Sym2Tensor.symPartCLM.contDiff.comp (airyMatZ_contDiff (CcInfB.contDiff ψ)),
   (hcs_of_subset (CcInfB.hasCompactSupport ψ) (airyMatZ_tsupport_subset ψ.1)).comp_left
     (g := Sym2Tensor.symPartCLM) (map_zero _),
   (tsupport_comp_subset (map_zero _) (airyMatZ ψ.1)).trans
     ((airyMatZ_tsupport_subset ψ.1).trans (CcInfB.tsupport_subset ψ))⟩

def momZ (ψ : Bump) : Test := pderivCcInfB 2 (airyZ ψ)

def airyY (ψ : Bump) : Test :=
  ⟨fun x => Sym2Tensor.symPartCLM (airyMatY ψ.1 x),
   Sym2Tensor.symPartCLM.contDiff.comp (airyMatY_contDiff (CcInfB.contDiff ψ)),
   (hcs_of_subset (CcInfB.hasCompactSupport ψ) (airyMatY_tsupport_subset ψ.1)).comp_left
     (g := Sym2Tensor.symPartCLM) (map_zero _),
   (tsupport_comp_subset (map_zero _) (airyMatY ψ.1)).trans
     ((airyMatY_tsupport_subset ψ.1).trans (CcInfB.tsupport_subset ψ))⟩

def momY (ψ : Bump) : Test := pderivCcInfB 1 (airyY ψ)

lemma field_airyZ (ψ : Bump) : field (airyZ ψ) = airyMatZ ψ.1 := by
  funext x; exact symPartCLM_val_of_symm (airyMatZ_symm ψ.1 x)

lemma field_airyY (ψ : Bump) : field (airyY ψ) = airyMatY ψ.1 := by
  funext x; exact symPartCLM_val_of_symm (airyMatY_symm ψ.1 x)

lemma field_pderivCcInfB (i : Fin 3) (h : Test) (x : Vec 3) (a b : Fin 3) :
    field (pderivCcInfB i h) x a b = pderiv i (fun y => field h y a b) x := by
  have h1 : field (pderivCcInfB i h) x = pderiv i (field h) x := by
    have hm := Sobolev.mat_part h i
    exact congrArg (fun f : CcInfB (SMat 3) => f.1 x) hm.symm
  rw [h1]
  exact pderiv_smat_apply i a b ((smooth_field h).differentiable (by simp) x)

lemma field_momZ (ψ : Bump) (x : Vec 3) (a b : Fin 3) :
    field (momZ ψ) x a b = pderiv 2 (fun y => airyMatZ ψ.1 y a b) x := by
  rw [momZ, field_pderivCcInfB, field_airyZ]

lemma field_momY (ψ : Bump) (x : Vec 3) (a b : Fin 3) :
    field (momY ψ) x a b = pderiv 1 (fun y => airyMatY ψ.1 y a b) x := by
  rw [momY, field_pderivCcInfB, field_airyY]

lemma airyZ_tsupport (ψ : Bump) : tsupport (airyZ ψ).1 ⊆ tsupport ψ.1 :=
  (tsupport_comp_subset (map_zero _) (airyMatZ ψ.1)).trans (airyMatZ_tsupport_subset ψ.1)

private lemma tsupport_pderivCcInfB_subset (i : Fin 3) (h : Test) :
    tsupport (pderivCcInfB i h).1 ⊆ tsupport h.1 := by
  refine closure_minimal ?_ (isClosed_tsupport h.1)
  intro x hx
  have hne : fderiv ℝ h.1 x ≠ 0 := fun h0 => hx (by
    change fderiv ℝ h.1 x (eVec i) = 0; simp [h0])
  exact tsupport_fderiv_subset ℝ (subset_closure hne)

lemma momZ_tsupport (ψ : Bump) : tsupport (momZ ψ).1 ⊆ tsupport ψ.1 :=
  (tsupport_pderivCcInfB_subset 2 (airyZ ψ)).trans (airyZ_tsupport ψ)

lemma airyY_tsupport (ψ : Bump) : tsupport (airyY ψ).1 ⊆ tsupport ψ.1 :=
  (tsupport_comp_subset (map_zero _) (airyMatY ψ.1)).trans (airyMatY_tsupport_subset ψ.1)

lemma momY_tsupport (ψ : Bump) : tsupport (momY ψ).1 ⊆ tsupport ψ.1 :=
  (tsupport_pderivCcInfB_subset 1 (airyY ψ)).trans (airyY_tsupport ψ)

lemma flatLinM_airyMatZ {ψ : Vec 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : Vec 3) :
    flatLinM (airyMatZ ψ) x = 0 := by
  have h00 := (d2p_contDiff hψ 0 0).differentiable (by simp) x
  have h01 := (d2p_contDiff hψ 0 1).differentiable (by simp) x
  have h11 := (d2p_contDiff hψ 1 1).differentiable (by simp) x
  have htr : (fun y => ∑ a : Fin 3, airyMatZ ψ y a a) =
      fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ y + d2p 1 1 ψ y) := by
    funext y; simp [Fin.sum_univ_three, airyMatZ]; ring
  funext j
  unfold flatLinM
  rw [htr]
  have hcomm0 : pderiv 0 (d2p 1 1 ψ) x = pderiv 1 (d2p 0 1 ψ) x :=
    pderiv_comm 0 1 (pderiv_contDiff 1 hψ).contDiffAt
  have hcomm1 : pderiv 1 (d2p 0 0 ψ) x = pderiv 0 (d2p 0 1 ψ) x := by
    change pderiv 1 (pderiv 0 (pderiv 0 ψ)) x = pderiv 0 (pderiv 0 (pderiv 1 ψ)) x
    rw [pderiv_comm 1 0 (pderiv_contDiff 0 hψ).contDiffAt]
    congr 1; funext y; exact pderiv_comm 1 0 hψ.contDiffAt
  rw [Fin.sum_univ_three]
  fin_cases j
  · change 2 * ((pderiv 0 (fun y => (1 / 2 : ℝ) * (d2p 1 1 ψ y - d2p 0 0 ψ y)) x +
        pderiv 1 (fun y => -d2p 0 1 ψ y) x + pderiv 2 (fun _ => (0 : ℝ)) x) -
      pderiv 0 (fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ y + d2p 1 1 ψ y)) x) = 0
    rw [pderiv_const_mul 0 (1 / 2 : ℝ) (h11.fun_sub h00), pderiv_sub 0 h11 h00,
        pderiv_neg 1, pderiv_const,
        pderiv_const_mul 0 (-1 / 2 : ℝ) (h00.fun_add h11), pderiv_add 0 h00 h11]
    linarith [hcomm0]
  · change 2 * ((pderiv 0 (fun y => -d2p 0 1 ψ y) x +
        pderiv 1 (fun y => (1 / 2 : ℝ) * (d2p 0 0 ψ y - d2p 1 1 ψ y)) x +
        pderiv 2 (fun _ => (0 : ℝ)) x) -
      pderiv 1 (fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ y + d2p 1 1 ψ y)) x) = 0
    rw [pderiv_neg 0, pderiv_const,
        pderiv_const_mul 1 (1 / 2 : ℝ) (h00.fun_sub h11), pderiv_sub 1 h00 h11,
        pderiv_const_mul 1 (-1 / 2 : ℝ) (h00.fun_add h11), pderiv_add 1 h00 h11]
    linarith [hcomm1]
  · change 2 * ((pderiv 0 (fun _ => (0 : ℝ)) x + pderiv 1 (fun _ => (0 : ℝ)) x +
        pderiv 2 (fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ y + d2p 1 1 ψ y)) x) -
      pderiv 2 (fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ y + d2p 1 1 ψ y)) x) = 0
    rw [pderiv_const, pderiv_const]; ring

lemma flatLinM_airyMatY {ψ : Vec 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : Vec 3) :
    flatLinM (airyMatY ψ) x = 0 := by
  have h00 := (d2p_contDiff hψ 0 0).differentiable (by simp) x
  have h02 := (d2p_contDiff hψ 0 2).differentiable (by simp) x
  have h22 := (d2p_contDiff hψ 2 2).differentiable (by simp) x
  have htr : (fun y => ∑ a : Fin 3, airyMatY ψ y a a) =
      fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ y + d2p 2 2 ψ y) := by
    funext y; simp [Fin.sum_univ_three, airyMatY]; ring
  funext j
  unfold flatLinM
  rw [htr]
  have hcomm0 : pderiv 0 (d2p 2 2 ψ) x = pderiv 2 (d2p 0 2 ψ) x :=
    pderiv_comm 0 2 (pderiv_contDiff 2 hψ).contDiffAt
  have hcomm2 : pderiv 2 (d2p 0 0 ψ) x = pderiv 0 (d2p 0 2 ψ) x := by
    change pderiv 2 (pderiv 0 (pderiv 0 ψ)) x = pderiv 0 (pderiv 0 (pderiv 2 ψ)) x
    rw [pderiv_comm 2 0 (pderiv_contDiff 0 hψ).contDiffAt]
    congr 1; funext y; exact pderiv_comm 2 0 hψ.contDiffAt
  rw [Fin.sum_univ_three]
  fin_cases j
  · change 2 * ((pderiv 0 (fun y => (1 / 2 : ℝ) * (d2p 2 2 ψ y - d2p 0 0 ψ y)) x +
        pderiv 1 (fun _ => (0 : ℝ)) x + pderiv 2 (fun y => -d2p 0 2 ψ y) x) -
      pderiv 0 (fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ y + d2p 2 2 ψ y)) x) = 0
    rw [pderiv_const_mul 0 (1 / 2 : ℝ) (h22.fun_sub h00), pderiv_sub 0 h22 h00,
        pderiv_const, pderiv_neg 2,
        pderiv_const_mul 0 (-1 / 2 : ℝ) (h00.fun_add h22), pderiv_add 0 h00 h22]
    linarith [hcomm0]
  · change 2 * ((pderiv 0 (fun _ => (0 : ℝ)) x +
        pderiv 1 (fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ y + d2p 2 2 ψ y)) x +
        pderiv 2 (fun _ => (0 : ℝ)) x) -
      pderiv 1 (fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ y + d2p 2 2 ψ y)) x) = 0
    rw [pderiv_const, pderiv_const]; ring
  · change 2 * ((pderiv 0 (fun y => -d2p 0 2 ψ y) x + pderiv 1 (fun _ => (0 : ℝ)) x +
        pderiv 2 (fun y => (1 / 2 : ℝ) * (d2p 0 0 ψ y - d2p 2 2 ψ y)) x) -
      pderiv 2 (fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ y + d2p 2 2 ψ y)) x) = 0
    rw [pderiv_neg 0, pderiv_const,
        pderiv_const_mul 2 (1 / 2 : ℝ) (h00.fun_sub h22), pderiv_sub 2 h00 h22,
        pderiv_const_mul 2 (-1 / 2 : ℝ) (h00.fun_add h22), pderiv_add 2 h00 h22]
    linarith [hcomm2]

lemma flatLinH_eq_zero_of_flatLinM {H : Vec 3 → SMat 3} (hH : ContDiff ℝ ∞ H)
    (hM : ∀ x, flatLinM H x = 0) (x : Vec 3) :
    flatLinH H x = 0 := by
  have htr_cd : ContDiff ℝ ∞ (fun y => ∑ a : Fin 3, H y a a) :=
    ContDiff.sum fun a _ => contDiff_pi.mp (contDiff_pi.mp hH a) a
  have hdiv : ∑ j : Fin 3, pderiv j (fun y => flatLinM H y j) x = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : (fun y => flatLinM H y j) = fun _ => (0 : ℝ) := funext fun y => congrFun (hM y) j
    rw [hz, pderiv_const]
  have hexp : ∑ j : Fin 3, pderiv j (fun y => flatLinM H y j) x = 2 * flatLinH H x := by
    unfold flatLinM flatLinH
    have hj (j : Fin 3) :
        pderiv j (fun y => 2 * ((∑ i : Fin 3, pderiv i (fun z => H z j i) y) -
          pderiv j (fun z => ∑ a : Fin 3, H z a a) y)) x =
        2 * ((∑ i : Fin 3, pderiv j (fun y => pderiv i (fun z => H z j i) y) x) -
          pderiv j (fun y => pderiv j (fun z => ∑ a : Fin 3, H z a a) y) x) := by
      have hd1 : DifferentiableAt ℝ (fun y => ∑ i : Fin 3, pderiv i (fun z => H z j i) y) x :=
        DifferentiableAt.fun_sum fun i _ =>
          (pderiv_contDiff i (contDiff_pi.mp (contDiff_pi.mp hH j) i)).differentiable (by simp) x
      have hd2 : DifferentiableAt ℝ (fun y => pderiv j (fun z => ∑ a : Fin 3, H z a a) y) x :=
        (pderiv_contDiff j htr_cd).differentiable (by simp) x
      rw [pderiv_const_mul j 2 (hd1.fun_sub hd2), pderiv_sub j hd1 hd2,
        pderiv_sum Finset.univ j fun i _ =>
          (pderiv_contDiff i (contDiff_pi.mp (contDiff_pi.mp hH j) i)).differentiable (by simp) x]
    simp_rw [hj, ← Finset.mul_sum, Finset.sum_sub_distrib]
  linarith

lemma flatLinM_pderiv_eq_zero {H : Vec 3 → SMat 3} (hH : ContDiff ℝ ∞ H)
    (hM : ∀ x, flatLinM H x = 0) (k : Fin 3) (x : Vec 3) :
    flatLinM (fun y a b => pderiv k (fun z => H z a b) y) x = 0 := by
  funext j
  have h0 : pderiv k (fun y => flatLinM H y j) x = 0 := by
    have hz : (fun y => flatLinM H y j) = fun _ => (0 : ℝ) := funext fun y => congrFun (hM y) j
    rw [hz, pderiv_const]
  have htr_cd : ContDiff ℝ ∞ (fun y => ∑ a : Fin 3, H y a a) :=
    ContDiff.sum fun a _ => contDiff_pi.mp (contDiff_pi.mp hH a) a
  have htr_eq : (fun y => ∑ a : Fin 3, pderiv k (fun z => H z a a) y) =
      pderiv k (fun z => ∑ a : Fin 3, H z a a) := funext fun y =>
    (pderiv_sum Finset.univ k fun a _ =>
      (contDiff_pi.mp (contDiff_pi.mp hH a) a).differentiable (by simp) y).symm
  have hd1 : DifferentiableAt ℝ (fun y => ∑ i : Fin 3, pderiv i (fun z => H z j i) y) x :=
    DifferentiableAt.fun_sum fun i _ =>
      (pderiv_contDiff i (contDiff_pi.mp (contDiff_pi.mp hH j) i)).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (fun y => pderiv j (fun z => ∑ a : Fin 3, H z a a) y) x :=
    (pderiv_contDiff j htr_cd).differentiable (by simp) x
  have hexp : pderiv k (fun y => flatLinM H y j) x =
      flatLinM (fun y a b => pderiv k (fun z => H z a b) y) x j := by
    unfold flatLinM
    rw [pderiv_const_mul k 2 (hd1.fun_sub hd2), pderiv_sub k hd1 hd2,
      pderiv_sum Finset.univ k fun i _ =>
        (pderiv_contDiff i (contDiff_pi.mp (contDiff_pi.mp hH j) i)).differentiable (by simp) x]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact pderiv_comm k i (contDiff_pi.mp (contDiff_pi.mp hH j) i).contDiffAt
    · rw [htr_eq]
      exact pderiv_comm k j htr_cd.contDiffAt
  rw [← hexp]; exact h0

private lemma flat_eq_zero_of_classical {h k : Test}
    (hH : ∀ x, flatLinH (field h) x = 0) (hM : ∀ x, flatLinM (field k) x = 0) :
    Shrinking.flat (Dilation.insert (h, k)) = 0 := by
  have hag := Shrinking.vacuum_agrees (r := 0) 0 (by norm_num) h k
  rw [Shrinking.zero_radius] at hag
  have hs : second 0 0 = zeroExtrinsic := by funext y i j; simp [second, zeroExtrinsic]
  have h1 : ((Shrinking.flat (Dilation.insert (h, k))).1 : Vec 3 → ℝ) =ᵐ[μB] (0 : L2B ℝ) := by
    refine hag.1.trans ?_
    have hz : (fun x => linHamiltonian flatMetric (second 0 0) (field h) (field k) x) =ᵐ[μB]
        fun _ => (0 : ℝ) := Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [hs, linHamiltonian_flat_eq (smooth_field h) x, hH x]
    exact hz.trans (Lp.coeFn_zero ℝ 2 μB).symm
  have h2 : ((Shrinking.flat (Dilation.insert (h, k))).2 : Vec 3 → EuclVec) =ᵐ[μB] (0 : L2B EuclVec) := by
    refine hag.2.trans ?_
    have hz : (fun x => toE3 (linMomentum flatMetric (second 0 0) (field h) (field k) x)) =ᵐ[μB]
        fun _ => (0 : EuclVec) := Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [hs, linMomentum_flat_eq (smooth_field k) (Sobolev.symmetric k) x, hM x, map_zero]
    exact hz.trans (Lp.coeFn_zero EuclVec 2 μB).symm
  exact Prod.ext (Lp.ext h1) (Lp.ext h2)

theorem flat_airyZ_zero (ψ : Bump) : Shrinking.flat (Dilation.insert (airyZ ψ, 0)) = 0 := by
  refine flat_eq_zero_of_classical (fun x => ?_) (fun x => ?_)
  · rw [field_airyZ]
    exact flatLinH_eq_zero_of_flatLinM (airyMatZ_contDiff (CcInfB.contDiff ψ))
      (flatLinM_airyMatZ (CcInfB.contDiff ψ)) x
  · funext j; simp [flatLinM, field, pderiv_const]

theorem flat_momZ_zero (ψ : Bump) : Shrinking.flat (Dilation.insert (0, momZ ψ)) = 0 := by
  refine flat_eq_zero_of_classical (fun x => ?_) (fun x => ?_)
  · simp [flatLinH, field, pderiv_const]
  · have hfm : field (momZ ψ) = fun y a b => pderiv 2 (fun z => airyMatZ ψ.1 z a b) y := by
      funext y a b; exact field_momZ ψ y a b
    rw [hfm]
    exact flatLinM_pderiv_eq_zero (airyMatZ_contDiff (CcInfB.contDiff ψ))
      (flatLinM_airyMatZ (CcInfB.contDiff ψ)) 2 x

theorem flat_airyY_zero (ψ : Bump) : Shrinking.flat (Dilation.insert (airyY ψ, 0)) = 0 := by
  refine flat_eq_zero_of_classical (fun x => ?_) (fun x => ?_)
  · rw [field_airyY]
    exact flatLinH_eq_zero_of_flatLinM (airyMatY_contDiff (CcInfB.contDiff ψ))
      (flatLinM_airyMatY (CcInfB.contDiff ψ)) x
  · funext j; simp [flatLinM, field, pderiv_const]

theorem flat_momY_zero (ψ : Bump) : Shrinking.flat (Dilation.insert (0, momY ψ)) = 0 := by
  refine flat_eq_zero_of_classical (fun x => ?_) (fun x => ?_)
  · simp [flatLinH, field, pderiv_const]
  · have hfm : field (momY ψ) = fun y a b => pderiv 1 (fun z => airyMatY ψ.1 z a b) y := by
      funext y a b; exact field_momY ψ y a b
    rw [hfm]
    exact flatLinM_pderiv_eq_zero (airyMatY_contDiff (CcInfB.contDiff ψ))
      (flatLinM_airyMatY (CcInfB.contDiff ψ)) 1 x

def linChristoffel (H : Vec 3 → SMat 3) (x : Vec 3) (m i k : Fin 3) : ℝ :=
  (1 / 2 : ℝ) *
    (pderiv i (fun y => H y k m) x + pderiv k (fun y => H y i m) x - pderiv m (fun y => H y i k) x)

def secondVarMom (H P : Vec 3 → SMat 3) (x : Vec 3) (j : Fin 3) : ℝ :=
  2 * ((∑ i : Fin 3, ∑ k : Fin 3, (-H x i k) * pderiv k (fun y => P y i j) x) -
       (∑ i : Fin 3, ∑ m : Fin 3,
         (linChristoffel H x m i i * P x m j + linChristoffel H x m i j * P x i m)) -
       ((∑ a : Fin 3, ∑ b : Fin 3, (-H x a b) * pderiv j (fun y => P y a b) x) -
        (∑ a : Fin 3, ∑ m : Fin 3,
          (linChristoffel H x m j a * P x m a + linChristoffel H x m j a * P x a m))))

private lemma hasDerivAt_matInv_flat (H : SMat 3) (i j : Fin 3) :
    HasDerivAt (fun ε : ℝ => matInv (matOne 3 + ε • H) i j) (-H i j) 0 := by
  let M : ℝ → SMat 3 := fun ε => matOne 3 + ε • H
  have hM0 : M 0 = matOne 3 := by simp [M]
  have hdet0 : matDet (M 0) ≠ 0 := by
    rw [hM0]; change (1 : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0; simp
  have hcdM : ContDiff ℝ ∞ M := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hcdN : ContDiffAt ℝ ∞ (fun ε => matInv (M ε)) 0 :=
    (contDiffAt_matrix_inv hdet0).comp 0 hcdM.contDiffAt
  have hdN (a b : Fin 3) : DifferentiableAt ℝ (fun ε => matInv (M ε) a b) 0 :=
    (contDiffAt_pi.mp (contDiffAt_pi.mp hcdN a) b).differentiableAt (by simp)
  have hdet_cont : Continuous (fun ε => matDet (M ε)) :=
    (contDiff_matrix_det.comp hcdM).continuous
  have hne : ∀ᶠ ε in 𝓝 (0 : ℝ), matDet (M ε) ≠ 0 :=
    hdet_cont.continuousAt.eventually_ne hdet0
  have hprod : (fun ε => ∑ k : Fin 3, matInv (M ε) i k * M ε k j) =ᶠ[𝓝 0]
      fun _ => if i = j then (1 : ℝ) else 0 := by
    filter_upwards [hne] with ε hε
    exact inv_mul_sum hε i j
  have hM_deriv (k : Fin 3) : HasDerivAt (fun ε => M ε k j) (H k j) 0 := by
    change HasDerivAt (fun ε => matOne 3 k j + ε * H k j) (H k j) 0
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H k j)).const_add (matOne 3 k j)
  have hsum_deriv : HasDerivAt (fun ε => ∑ k : Fin 3, matInv (M ε) i k * M ε k j)
      (∑ k : Fin 3, (deriv (fun ε => matInv (M ε) i k) 0 * M 0 k j +
        matInv (M 0) i k * H k j)) 0 :=
    HasDerivAt.fun_sum fun k _ => (hdN i k).hasDerivAt.mul (hM_deriv k)
  have hzero : HasDerivAt (fun ε => ∑ k : Fin 3, matInv (M ε) i k * M ε k j) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (if i = j then (1 : ℝ) else 0)).congr_of_eventuallyEq hprod
  have heq := hsum_deriv.unique hzero
  have hN0 : matInv (matOne 3) = matOne 3 := invMetric_flat 0
  rw [hM0, hN0] at heq
  simp only [matOne, Matrix.one_apply, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at heq
  have hval : deriv (fun ε => matInv (M ε) i j) 0 = -H i j := by linarith
  rw [← hval]
  exact (hdN i j).hasDerivAt

private lemma hasDerivAt_christoffel_flat {H : Vec 3 → SMat 3} (hH : ContDiff ℝ ∞ H)
    (x : Vec 3) (m i k : Fin 3) :
    HasDerivAt (fun ε : ℝ => christoffel (flatMetric + ε • H) x m i k)
      (linChristoffel H x m i k) 0 := by
  have hpd (a b c : Fin 3) (ε : ℝ) :
      pderiv a (fun y => (flatMetric + ε • H) y b c) x = ε * pderiv a (fun y => H y b c) x := by
    have heq : (fun y => (flatMetric + ε • H) y b c) =
        fun y => matOne 3 b c + ε * H y b c := by funext y; rfl
    rw [heq]
    have hd : DifferentiableAt ℝ (fun y => H y b c) x :=
      (contDiff_pi.mp (contDiff_pi.mp hH b) c).differentiable (by simp) x
    rw [pderiv_add a (differentiableAt_const _) (hd.const_mul ε), pderiv_const, zero_add,
      pderiv_const_mul a ε hd]
  have hchr (ε : ℝ) : christoffel (flatMetric + ε • H) x m i k =
      (1 / 2 : ℝ) * ∑ l : Fin 3, matInv (matOne 3 + ε • H x) m l *
        (ε * (pderiv i (fun y => H y k l) x + pderiv k (fun y => H y i l) x -
          pderiv l (fun y => H y i k) x)) := by
    unfold christoffel invMetric
    congr 1; refine Finset.sum_congr rfl fun l _ => ?_
    change matInv (matOne 3 + ε • H x) m l * _ = _
    rw [hpd i k l ε, hpd k i l ε, hpd l i k ε]; ring
  simp_rw [hchr]
  let c (l : Fin 3) : ℝ :=
    pderiv i (fun y => H y k l) x + pderiv k (fun y => H y i l) x - pderiv l (fun y => H y i k) x
  have hd_term (l : Fin 3) :
      HasDerivAt (fun ε : ℝ => matInv (matOne 3 + ε • H x) m l * (ε * c l))
        ((-H x m l) * ((0 : ℝ) * c l) + matInv (matOne 3 + (0 : ℝ) • H x) m l * (1 * c l)) 0 :=
    (hasDerivAt_matInv_flat (H x) m l).mul ((hasDerivAt_id (0 : ℝ)).mul_const (c l))
  have hsum : HasDerivAt
      (fun ε : ℝ => (1 / 2 : ℝ) * ∑ l : Fin 3, matInv (matOne 3 + ε • H x) m l * (ε * c l))
      ((1 / 2 : ℝ) * ∑ l : Fin 3,
        ((-H x m l) * ((0 : ℝ) * c l) + matInv (matOne 3 + (0 : ℝ) • H x) m l * (1 * c l))) 0 :=
    (HasDerivAt.fun_sum fun l _ => hd_term l).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * ∑ l : Fin 3,
        ((-H x m l) * ((0 : ℝ) * c l) + matInv (matOne 3 + (0 : ℝ) • H x) m l * (1 * c l)) =
      linChristoffel H x m i k := by
    have hinv0 : matInv (matOne 3 + (0 : ℝ) • H x) = matOne 3 := by
      rw [zero_smul, add_zero]; exact invMetric_flat 0
    simp only [zero_mul, mul_zero, zero_add, one_mul, hinv0, matOne, Matrix.one_apply,
      ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, linChristoffel, c]
  rwa [hval] at hsum

private lemma deriv_deriv_mul_self {ψ : ℝ → ℝ} {ψ' : ℝ}
    (hψ : ContDiffAt ℝ ∞ ψ 0) (hd : HasDerivAt ψ ψ' 0) :
    deriv (deriv (fun ε : ℝ => ε * ψ ε)) 0 = 2 * ψ' := by
  have hev : deriv (fun ε : ℝ => ε * ψ ε) =ᶠ[𝓝 0] fun ε => ψ ε + ε * deriv ψ ε := by
    filter_upwards [(hψ.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with ε hε
    have hd1 : HasDerivAt (fun t => t * ψ t) (1 * ψ ε + ε * deriv ψ ε) ε :=
      (hasDerivAt_id ε).mul (hε.differentiableAt (by simp)).hasDerivAt
    simpa [one_mul] using hd1.deriv
  rw [hev.deriv_eq]
  have hd_dψ : DifferentiableAt ℝ (deriv ψ) 0 := by
    have heq : deriv ψ = fun ε => fderiv ℝ ψ ε 1 := funext fun ε => by
      have h := (fderiv_eq_smul_deriv (𝕜 := ℝ) (f := ψ) (x := ε) (1 : ℝ)).symm
      simp only [one_smul] at h; exact h
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hψ.fderiv_right (m := ∞) (by simp))).differentiableAt (by simp)
  have hd2 : HasDerivAt (fun ε => ψ ε + ε * deriv ψ ε)
      (ψ' + (1 * deriv ψ 0 + 0 * deriv (deriv ψ) 0)) 0 :=
    hd.add ((hasDerivAt_id (0 : ℝ)).mul hd_dψ.hasDerivAt)
  rw [hd2.deriv, hd.deriv]
  ring

private lemma deriv_deriv_comp_line {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : V → W} {a u : V} (hF : ContDiffAt ℝ ∞ F a) :
    deriv (deriv (fun ε : ℝ => F (a + ε • u))) 0 = fderiv ℝ (fderiv ℝ F) a u u := by
  have hline : ContDiff ℝ ∞ (fun ε : ℝ => a + ε • u) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_deriv (ε : ℝ) : HasDerivAt (fun t : ℝ => a + t • u) u ε := by
    simpa using ((hasDerivAt_id ε).smul_const u).const_add a
  have ht0 : Tendsto (fun ε : ℝ => a + ε • u) (𝓝 0) (𝓝 a) := by
    simpa using hline.continuous.tendsto 0
  have hev : deriv (fun ε : ℝ => F (a + ε • u)) =ᶠ[𝓝 0]
      fun ε => fderiv ℝ F (a + ε • u) u := by
    have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 F (a + ε • u) :=
      ht0.eventually ((hF.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))
    filter_upwards [hmem] with ε hε
    exact ((hε.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt ε (hline_deriv ε)).deriv
  rw [hev.deriv_eq]
  have hd_eval : HasFDerivAt (fun x => fderiv ℝ F x u)
      ((ContinuousLinearMap.apply ℝ W u).comp (fderiv ℝ (fderiv ℝ F) a)) a :=
    (ContinuousLinearMap.apply ℝ W u).hasFDerivAt.comp a
      ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h0 : HasDerivAt (fun t : ℝ => a + t • u) u 0 := hline_deriv 0
  have hd_eval' : HasFDerivAt (fun x => fderiv ℝ F x u)
      ((ContinuousLinearMap.apply ℝ W u).comp (fderiv ℝ (fderiv ℝ F) a)) (a + (0 : ℝ) • u) := by
    simpa using hd_eval
  have hd2 := hd_eval'.comp_hasDerivAt 0 h0
  simpa [Function.comp_def] using hd2.deriv

theorem sndFDeriv_einsteinOp_mom (h p : Test) (x : Vec 3) (j : Fin 3) :
    (1 / 2 : ℝ) *
      (fderiv ℝ (fderiv ℝ (einsteinOp 3).F) baseFlat (perturb (h, p) x) (perturb (h, p) x)).2 j =
    secondVarMom (field h) (field p) x j := by
  let L : ℝ × Vec 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℝ (Vec 3))
  let Φj : Data 3 → ℝ := fun z => L ((einsteinOp 3).F z)
  have hΦ : ContDiffAt ℝ ∞ (einsteinOp 3).F baseFlat :=
    (einsteinOp 3).smooth.contDiffAt ((einsteinOp 3).isOpen.mem_nhds baseFlat_mem_dom)

  have hLHS : L (fderiv ℝ (fderiv ℝ (einsteinOp 3).F) baseFlat (perturb (h, p) x) (perturb (h, p) x)) =
      deriv (deriv (fun ε : ℝ => Φj (baseFlat + ε • perturb (h, p) x))) 0 := by
    rw [← deriv_deriv_comp_line hΦ]
    let g : ℝ → ℝ × Vec 3 := fun ε => (einsteinOp 3).F (baseFlat + ε • perturb (h, p) x)
    have hline_cd : ContDiffAt ℝ ∞ (fun ε : ℝ => baseFlat + ε • perturb (h, p) x) 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    have hΦ0 : ContDiffAt ℝ ∞ (einsteinOp 3).F (baseFlat + (0 : ℝ) • perturb (h, p) x) := by
      simpa using hΦ
    have hg : ContDiffAt ℝ ∞ g 0 := hΦ0.comp (0 : ℝ) hline_cd
    have h1 : deriv (fun ε => L (g ε)) =ᶠ[𝓝 0] fun ε => L (deriv g ε) := by
      filter_upwards [(hg.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with ε hε
      exact (L.hasFDerivAt.comp_hasDerivAt ε (hε.differentiableAt (by simp)).hasDerivAt).deriv
    have hdg : DifferentiableAt ℝ (deriv g) 0 := by
      have heq : deriv g = fun ε => fderiv ℝ g ε 1 := funext fun ε => by
        have h := (fderiv_eq_smul_deriv (𝕜 := ℝ) (f := g) (x := ε) (1 : ℝ)).symm
        simp only [one_smul] at h; exact h
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ (ℝ × Vec 3) (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hg.fderiv_right (m := ∞) (by simp))).differentiableAt (by simp)
    change L (deriv (deriv g) 0) = deriv (deriv (fun ε => L (g ε))) 0
    rw [h1.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt 0 hdg.hasDerivAt).deriv.symm

  let ψ : ℝ → ℝ := fun ε =>
    2 * ((∑ i : Fin 3, ∑ k : Fin 3,
            invMetric (flatMetric + ε • field h) x i k *
              covDerivMat (flatMetric + ε • field h) (field p) x k i j) -
         (∑ a : Fin 3, ∑ b : Fin 3,
            invMetric (flatMetric + ε • field h) x a b *
              covDerivMat (flatMetric + ε • field h) (field p) x j a b))
  have hjet (ε : ℝ) :
      Gromov.Targets.jet 2 (fun y => ((flatMetric + ε • field h) y, (ε • field p) y)) x =
        baseFlat + ε • perturb (h, p) x := by
    rw [← base_zero_eq_baseFlat 0 x]
    have hsplit : (fun y => ((flatMetric + ε • field h) y, (ε • field p) y)) =
        (fun y => (flatMetric y, second 0 0 y)) + fun y => ε • pair (h, p) y := by
      funext y; simp [second, pair]
    rw [hsplit]
    have hcd1 : ContDiffAt ℝ ∞ (fun y => (flatMetric y, second 0 0 y)) x :=
      (flatMetric_isMetric.atPt x).contDiffAt.prodMk (by
        have : second 0 0 = 0 := by funext y i j; simp [second]
        rw [this]; exact contDiffAt_const)
    have hcd2 : ContDiffAt ℝ ∞ (pair (h, p)) x := (smooth_pair (h, p)).contDiffAt
    rw [Gromov.Nash.jet_add hcd1 (hcd2.const_smul ε) 2]
    congr 1
    funext k; apply ContinuousMultilinearMap.ext; intro v
    change iteratedFDeriv ℝ k.val (ε • pair (h, p)) x v =
      ε • iteratedFDeriv ℝ k.val (pair (h, p)) x v
    rw [iteratedFDeriv_const_smul_apply (hcd2.of_le (by simp))]; rfl
  have hopen_dom : ∀ᶠ ε in 𝓝 (0 : ℝ), baseFlat + ε • perturb (h, p) x ∈ (einsteinOp 3).dom := by
    have hc : Continuous (fun ε : ℝ => baseFlat + ε • perturb (h, p) x) := by fun_prop
    have ht0 : Tendsto (fun ε : ℝ => baseFlat + ε • perturb (h, p) x) (𝓝 0) (𝓝 baseFlat) := by
      simpa using hc.tendsto 0
    exact ht0.eventually ((einsteinOp 3).isOpen.mem_nhds baseFlat_mem_dom)
  have hev_eq : (fun ε : ℝ => Φj (baseFlat + ε • perturb (h, p) x)) =ᶠ[𝓝 0] fun ε => ε * ψ ε := by
    filter_upwards [hopen_dom] with ε hε
    have hg_cd : ContDiff ℝ ∞ (flatMetric + ε • field h) :=
      flatMetric_isMetric.1.add ((smooth_field h).const_smul ε)
    have hk_cd : ContDiff ℝ ∞ (ε • field p) := (smooth_field p).const_smul ε
    have hmet : IsMetricAt (flatMetric + ε • field h) x := by
      refine isMetricAt_of_jet_mem (r := 2) (Gromov.Nash.Reg.of_global hg_cd) ?_ ?_
      · rw [← fstJet_jet 2 hg_cd.contDiffAt hk_cd.contDiffAt, hjet ε]; exact hε
      · refine Filter.Eventually.of_forall fun y => (symmDefectCLM_eq_zero_iff _).mpr fun a b => ?_
        change flatMetric y a b + ε * field h y a b = flatMetric y b a + ε * field h y b a
        rw [(flatMetric_isMetric.atPt y).symm a b, Sobolev.symmetric h y a b]
    change ((einsteinOp 3).F (baseFlat + ε • perturb (h, p) x)).2 j = ε * ψ ε
    rw [← hjet ε]
    change ((einsteinOp 3).eval (fun y => ((flatMetric + ε • field h) y, (ε • field p) y)) x).2 j = ε * ψ ε
    rw [einsteinOp_eval hmet hk_cd.contDiffAt]
    change momentum (flatMetric + ε • field h) (ε • field p) x j = ε * ψ ε
    have hcov (k a b : Fin 3) :
        covDerivMat (flatMetric + ε • field h) (ε • field p) x k a b =
          ε * covDerivMat (flatMetric + ε • field h) (field p) x k a b := by
      unfold covDerivMat
      have hd : DifferentiableAt ℝ (fun y => field p y a b) x :=
        (contDiff_pi.mp (contDiff_pi.mp (smooth_field p) a) b).differentiable (by simp) x
      change pderiv k (fun y => ε * field p y a b) x -
          ∑ m, (christoffel (flatMetric + ε • field h) x m k a * (ε * field p x m b) +
            christoffel (flatMetric + ε • field h) x m k b * (ε * field p x a m)) = _
      rw [pderiv_const_mul k ε hd, mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun m _ => by ring
    unfold Einstein.momentum ψ
    simp_rw [hcov]
    have hpull (g : Fin 3 → Fin 3 → ℝ) :
        (∑ i : Fin 3, ∑ k : Fin 3, ε * g i k) = ε * ∑ i : Fin 3, ∑ k : Fin 3, g i k := by
      simp only [← Finset.mul_sum]
    have hs1 : ∑ i : Fin 3, ∑ k : Fin 3,
        invMetric (flatMetric + ε • field h) x i k *
          (ε * covDerivMat (flatMetric + ε • field h) (field p) x k i j) =
        ε * ∑ i : Fin 3, ∑ k : Fin 3,
        invMetric (flatMetric + ε • field h) x i k *
          covDerivMat (flatMetric + ε • field h) (field p) x k i j := by
      rw [← hpull]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have hs2 : ∑ a : Fin 3, ∑ b : Fin 3,
        invMetric (flatMetric + ε • field h) x a b *
          (ε * covDerivMat (flatMetric + ε • field h) (field p) x j a b) =
        ε * ∑ a : Fin 3, ∑ b : Fin 3,
        invMetric (flatMetric + ε • field h) x a b *
          covDerivMat (flatMetric + ε • field h) (field p) x j a b := by
      rw [← hpull]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hs1, hs2]; ring

  have hdet0 : matDet (matOne 3 + (0 : ℝ) • field h x) ≠ 0 := by
    simp; change (1 : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0; simp
  have hM_cd : ContDiff ℝ ∞ (fun ε : ℝ => matOne 3 + ε • field h x) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hinv_cd : ContDiffAt ℝ ∞ (fun ε : ℝ => matInv (matOne 3 + ε • field h x)) 0 := by
    have hcomp : (fun ε : ℝ => matInv (matOne 3 + ε • field h x)) =
        matInv ∘ (fun ε : ℝ => matOne 3 + ε • field h x) := rfl
    rw [hcomp]
    exact (contDiffAt_matrix_inv hdet0).comp 0 hM_cd.contDiffAt
  have hchr_cd (m a b : Fin 3) :
      ContDiffAt ℝ ∞ (fun ε : ℝ => christoffel (flatMetric + ε • field h) x m a b) 0 := by
    have hpd (c d e : Fin 3) (ε : ℝ) :
        pderiv c (fun y => (flatMetric + ε • field h) y d e) x =
          ε * pderiv c (fun y => field h y d e) x := by
      have heq : (fun y => (flatMetric + ε • field h) y d e) =
          fun y => matOne 3 d e + ε * field h y d e := by funext y; rfl
      rw [heq]
      have hd : DifferentiableAt ℝ (fun y => field h y d e) x :=
        (contDiff_pi.mp (contDiff_pi.mp (smooth_field h) d) e).differentiable (by simp) x
      rw [pderiv_add c (differentiableAt_const _) (hd.const_mul ε), pderiv_const, zero_add,
        pderiv_const_mul c ε hd]
    have hchr (ε : ℝ) : christoffel (flatMetric + ε • field h) x m a b =
        (1 / 2 : ℝ) * ∑ l : Fin 3, matInv (matOne 3 + ε • field h x) m l *
          (ε * (pderiv a (fun y => field h y b l) x + pderiv b (fun y => field h y a l) x -
            pderiv l (fun y => field h y a b) x)) := by
      unfold christoffel invMetric
      congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      change matInv (matOne 3 + ε • field h x) m l * _ = _
      rw [hpd a b l ε, hpd b a l ε, hpd l a b ε]; ring
    simp_rw [hchr]
    exact contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
      ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv_cd m) l)).mul
        (contDiffAt_id.mul contDiffAt_const))
  have hψ_cd : ContDiffAt ℝ ∞ ψ 0 := by
    unfold ψ invMetric covDerivMat
    refine contDiffAt_const.mul ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => ?_).sub
      (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_))
    · exact (contDiffAt_pi.mp (contDiffAt_pi.mp hinv_cd i) k).mul
        (contDiffAt_const.sub (ContDiffAt.sum fun m _ =>
          ((hchr_cd m k i).mul contDiffAt_const).add ((hchr_cd m k j).mul contDiffAt_const)))
    · exact (contDiffAt_pi.mp (contDiffAt_pi.mp hinv_cd a) b).mul
        (contDiffAt_const.sub (ContDiffAt.sum fun m _ =>
          ((hchr_cd m j a).mul contDiffAt_const).add ((hchr_cd m j b).mul contDiffAt_const)))
  have hcov_deriv (k a b : Fin 3) :
      HasDerivAt (fun ε : ℝ => covDerivMat (flatMetric + ε • field h) (field p) x k a b)
        (-(∑ m : Fin 3, (linChristoffel (field h) x m k a * field p x m b +
          linChristoffel (field h) x m k b * field p x a m))) 0 := by
    unfold covDerivMat
    have hsum := HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) =>
      ((hasDerivAt_christoffel_flat (smooth_field h) x m k a).mul_const (field p x m b)).fun_add
        ((hasDerivAt_christoffel_flat (smooth_field h) x m k b).mul_const (field p x a m))
    simpa [zero_sub] using (hasDerivAt_const (0 : ℝ) (pderiv k (fun y => field p y a b) x)).fun_sub hsum
  have hchr0 (m a b : Fin 3) : christoffel (flatMetric + (0 : ℝ) • field h) x m a b = 0 := by
    have h0 : flatMetric + (0 : ℝ) • field h = flatMetric := by simp
    rw [h0]; simp [christoffel, flatMetric, pderiv_const]
  have hcov0 (k a b : Fin 3) :
      covDerivMat (flatMetric + (0 : ℝ) • field h) (field p) x k a b =
        pderiv k (fun y => field p y a b) x := by
    unfold covDerivMat
    simp only [hchr0, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
  have hinv0 (a b : Fin 3) : invMetric (flatMetric + (0 : ℝ) • field h) x a b = matOne 3 a b := by
    have h0 : flatMetric + (0 : ℝ) • field h = flatMetric := by simp
    rw [h0, invMetric_flat]
  have hψ_deriv : HasDerivAt ψ (secondVarMom (field h) (field p) x j) 0 := by
    unfold ψ
    have hd1 : HasDerivAt
        (fun ε : ℝ => ∑ i : Fin 3, ∑ k : Fin 3,
          invMetric (flatMetric + ε • field h) x i k *
            covDerivMat (flatMetric + ε • field h) (field p) x k i j)
        (∑ i : Fin 3, ∑ k : Fin 3,
          ((-field h x i k) * covDerivMat (flatMetric + (0 : ℝ) • field h) (field p) x k i j +
            invMetric (flatMetric + (0 : ℝ) • field h) x i k *
              (-(∑ m : Fin 3, (linChristoffel (field h) x m k i * field p x m j +
                linChristoffel (field h) x m k j * field p x i m))))) 0 :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k _ =>
        (hasDerivAt_matInv_flat (field h x) i k).fun_mul (hcov_deriv k i j)
    have hd2 : HasDerivAt
        (fun ε : ℝ => ∑ a : Fin 3, ∑ b : Fin 3,
          invMetric (flatMetric + ε • field h) x a b *
            covDerivMat (flatMetric + ε • field h) (field p) x j a b)
        (∑ a : Fin 3, ∑ b : Fin 3,
          ((-field h x a b) * covDerivMat (flatMetric + (0 : ℝ) • field h) (field p) x j a b +
            invMetric (flatMetric + (0 : ℝ) • field h) x a b *
              (-(∑ m : Fin 3, (linChristoffel (field h) x m j a * field p x m b +
                linChristoffel (field h) x m j b * field p x a m))))) 0 :=
      HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
        (hasDerivAt_matInv_flat (field h x) a b).fun_mul (hcov_deriv j a b)
    have htot := (hd1.fun_sub hd2).const_mul 2
    convert htot using 1
    simp only [hcov0, hinv0, matOne, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, secondVarMom]
    ring
  change (1 / 2 : ℝ) * L (fderiv ℝ (fderiv ℝ (einsteinOp 3).F) baseFlat (perturb (h, p) x) (perturb (h, p) x)) = _
  rw [hLHS, hev_eq.deriv.deriv_eq, deriv_deriv_mul_self hψ_cd hψ_deriv]
  ring

private lemma ibp_mul (i : Fin 3) {f g : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcf : HasCompactSupport f) :
    ∫ x : Vec 3, pderiv i f x * g x = -∫ x : Vec 3, f x * pderiv i g x := by
  have hz := integral_pderiv_eq_zero i (hf.mul hg) hcf.mul_right
  have heq : pderiv i (fun x => f x * g x) = fun x => pderiv i f x * g x + f x * pderiv i g x :=
    funext fun x => pderiv_mul i (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  have hi1 : Integrable (fun x => pderiv i f x * g x) volume :=
    ((pderiv_contDiff i hf).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv i hcf).mul_right
  have hi2 : Integrable (fun x => f x * pderiv i g x) volume :=
    (hf.continuous.mul (pderiv_contDiff i hg).continuous).integrable_of_hasCompactSupport
      hcf.mul_right
  rw [heq, integral_add hi1 hi2] at hz
  linarith

theorem integral_secondVarMom_eq {H P : Vec 3 → SMat 3}
    (hH : ContDiff ℝ ∞ H) (hP : ContDiff ℝ ∞ P)
    (hHs : ∀ x, IsSymm (H x)) (hPs : ∀ x, IsSymm (P x))
    (hcH : HasCompactSupport H) (hcP : HasCompactSupport P) (j : Fin 3) :
    ∫ x : Vec 3, secondVarMom H P x j =
      ∫ x : Vec 3, ((∑ m : Fin 3, pderiv m (fun y => ∑ a : Fin 3, H y a a) x * P x m j) -
        ∑ a : Fin 3, ∑ b : Fin 3, pderiv j (fun y => H y a b) x * P x a b) := by
  have hHc (a b : Fin 3) : ContDiff ℝ ∞ (fun y => H y a b) :=
    contDiff_pi.mp (contDiff_pi.mp hH a) b
  have hPc (a b : Fin 3) : ContDiff ℝ ∞ (fun y => P y a b) :=
    contDiff_pi.mp (contDiff_pi.mp hP a) b
  have hHcs (a b : Fin 3) : HasCompactSupport (fun y => H y a b) :=
    hcH.comp_left (g := fun M : SMat 3 => M a b) rfl
  have hPcs (a b : Fin 3) : HasCompactSupport (fun y => P y a b) :=
    hcP.comp_left (g := fun M : SMat 3 => M a b) rfl

  have hpt (x : Vec 3) :
      secondVarMom H P x j =
        (∑ i : Fin 3, ∑ k : Fin 3, (-2) * (H x i k * pderiv k (fun y => P y i j) x)) +
        (∑ a : Fin 3, ∑ b : Fin 3, 2 * (H x a b * pderiv j (fun y => P y a b) x)) +
        (∑ i : Fin 3, ∑ m : Fin 3,
          (-2 * pderiv i (fun y => H y i m) x + pderiv m (fun y => H y i i) x) * P x m j) +
        (∑ i : Fin 3, ∑ m : Fin 3, pderiv j (fun y => H y i m) x * P x i m) := by
    have hsym1 : ∑ i : Fin 3, ∑ m : Fin 3, linChristoffel H x m i j * P x i m =
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ m : Fin 3, pderiv j (fun y => H y i m) x * P x i m := by
      have hswap : ∑ i : Fin 3, ∑ m : Fin 3, pderiv i (fun y => H y j m) x * P x i m =
          ∑ i : Fin 3, ∑ m : Fin 3, pderiv m (fun y => H y i j) x * P x i m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
        have h1 : (fun y => H y j i) = fun y => H y i j := funext fun y => hHs y j i
        rw [h1, hPs x m i]
      unfold linChristoffel
      simp only [mul_assoc, ← Finset.mul_sum, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      congr 1; linarith
    have hsym2 : ∑ a : Fin 3, ∑ m : Fin 3,
        (linChristoffel H x m j a * P x m a + linChristoffel H x m j a * P x a m) =
        ∑ a : Fin 3, ∑ m : Fin 3, pderiv j (fun y => H y a m) x * P x a m := by
      have hswap : ∑ a : Fin 3, ∑ m : Fin 3, pderiv a (fun y => H y j m) x * P x a m =
          ∑ a : Fin 3, ∑ m : Fin 3, pderiv m (fun y => H y j a) x * P x a m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
        rw [hPs x m a]
      have h1 : ∀ a m, linChristoffel H x m j a * P x m a + linChristoffel H x m j a * P x a m =
          2 * linChristoffel H x m j a * P x a m := fun a m => by rw [hPs x m a]; ring
      simp_rw [h1, linChristoffel]
      simp only [show ∀ u v : ℝ, 2 * ((1 / 2 : ℝ) * u) * v = u * v from fun u v => by ring,
        add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have heq : ∑ a : Fin 3, ∑ m : Fin 3, pderiv j (fun y => H y a m) x * P x a m =
          ∑ a : Fin 3, ∑ m : Fin 3, pderiv j (fun y => H y a m) x * P x a m := rfl
      linarith
    have hsym3 : ∑ i : Fin 3, ∑ m : Fin 3, linChristoffel H x m i i * P x m j =
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ m : Fin 3,
          (2 * pderiv i (fun y => H y i m) x - pderiv m (fun y => H y i i) x) * P x m j := by
      unfold linChristoffel
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    unfold secondVarMom
    have hsplit_inner : ∑ i : Fin 3, ∑ m : Fin 3,
          (linChristoffel H x m i i * P x m j + linChristoffel H x m i j * P x i m) =
        (∑ i : Fin 3, ∑ m : Fin 3, linChristoffel H x m i i * P x m j) +
        (∑ i : Fin 3, ∑ m : Fin 3, linChristoffel H x m i j * P x i m) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit_inner, hsym1, hsym2, hsym3]
    have hneg1 : ∑ i : Fin 3, ∑ k : Fin 3, (-H x i k) * pderiv k (fun y => P y i j) x =
        -(∑ i : Fin 3, ∑ k : Fin 3, H x i k * pderiv k (fun y => P y i j) x) := by
      simp [Finset.sum_neg_distrib]
    have hneg2 : ∑ a : Fin 3, ∑ b : Fin 3, (-H x a b) * pderiv j (fun y => P y a b) x =
        -(∑ a : Fin 3, ∑ b : Fin 3, H x a b * pderiv j (fun y => P y a b) x) := by
      simp [Finset.sum_neg_distrib]
    have hmul1 : ∑ i : Fin 3, ∑ k : Fin 3, (-2) * (H x i k * pderiv k (fun y => P y i j) x) =
        (-2) * ∑ i : Fin 3, ∑ k : Fin 3, H x i k * pderiv k (fun y => P y i j) x := by
      simp [Finset.mul_sum]
    have hmul2 : ∑ a : Fin 3, ∑ b : Fin 3, 2 * (H x a b * pderiv j (fun y => P y a b) x) =
        2 * ∑ a : Fin 3, ∑ b : Fin 3, H x a b * pderiv j (fun y => P y a b) x := by
      simp [Finset.mul_sum]
    have hmul3 : ∑ i : Fin 3, ∑ m : Fin 3,
          (-2 * pderiv i (fun y => H y i m) x + pderiv m (fun y => H y i i) x) * P x m j =
        -(∑ i : Fin 3, ∑ m : Fin 3,
          (2 * pderiv i (fun y => H y i m) x - pderiv m (fun y => H y i i) x) * P x m j) := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
    rw [hneg1, hneg2, hmul1, hmul2, hmul3]
    ring

  have hi_H_dP (a b c d e : Fin 3) :
      Integrable (fun x => H x a b * pderiv c (fun y => P y d e) x) volume :=
    ((hHc a b).continuous.mul (pderiv_contDiff c (hPc d e)).continuous).integrable_of_hasCompactSupport
      (hHcs a b).mul_right
  have hi_dH_P (c a b d e : Fin 3) :
      Integrable (fun x => pderiv c (fun y => H y a b) x * P x d e) volume :=
    ((pderiv_contDiff c (hHc a b)).continuous.mul (hPc d e).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv c (hHcs a b)).mul_right
  have hI1 : ∫ x : Vec 3, ∑ i : Fin 3, ∑ k : Fin 3, (-2) * (H x i k * pderiv k (fun y => P y i j) x) =
      ∑ i : Fin 3, ∑ k : Fin 3, 2 * ∫ x : Vec 3, pderiv k (fun y => H y i k) x * P x i j := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hi_H_dP i k k i j).const_mul (-2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => (hi_H_dP i k k i j).const_mul (-2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, show ∫ x, H x i k * pderiv k (fun y => P y i j) x =
        -(∫ x, pderiv k (fun y => H y i k) x * P x i j) by
      linarith [ibp_mul k (hHc i k) (hPc i j) (hHcs i k)]]
    ring
  have hI2 : ∫ x : Vec 3, ∑ a : Fin 3, ∑ b : Fin 3, 2 * (H x a b * pderiv j (fun y => P y a b) x) =
      ∑ a : Fin 3, ∑ b : Fin 3, (-2) * ∫ x : Vec 3, pderiv j (fun y => H y a b) x * P x a b := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi_H_dP a b j a b).const_mul 2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hi_H_dP a b j a b).const_mul 2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, show ∫ x, H x a b * pderiv j (fun y => P y a b) x =
        -(∫ x, pderiv j (fun y => H y a b) x * P x a b) by
      linarith [ibp_mul j (hHc a b) (hPc a b) (hHcs a b)]]
    ring
  have hiS1 : Integrable (fun x => ∑ i : Fin 3, ∑ k : Fin 3, (-2) * (H x i k * pderiv k (fun y => P y i j) x)) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hi_H_dP i k k i j).const_mul (-2)
  have hiS2 : Integrable (fun x => ∑ a : Fin 3, ∑ b : Fin 3, 2 * (H x a b * pderiv j (fun y => P y a b) x)) volume :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi_H_dP a b j a b).const_mul 2
  have hiS3 : Integrable (fun x => ∑ i : Fin 3, ∑ m : Fin 3,
      (-2 * pderiv i (fun y => H y i m) x + pderiv m (fun y => H y i i) x) * P x m j) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => by
      have heq : (fun x => (-2 * pderiv i (fun y => H y i m) x + pderiv m (fun y => H y i i) x) * P x m j) =
          fun x => (-2) * (pderiv i (fun y => H y i m) x * P x m j) +
            pderiv m (fun y => H y i i) x * P x m j := funext fun x => by ring
      rw [heq]; exact ((hi_dH_P i i m m j).const_mul (-2)).add (hi_dH_P m i i m j)
  have hiS4 : Integrable (fun x => ∑ i : Fin 3, ∑ m : Fin 3, pderiv j (fun y => H y i m) x * P x i m) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => hi_dH_P j i m i m
  have hI1_swap : ∑ i : Fin 3, ∑ k : Fin 3, 2 * ∫ x : Vec 3, pderiv k (fun y => H y i k) x * P x i j =
      ∑ i : Fin 3, ∑ m : Fin 3, 2 * ∫ x : Vec 3, pderiv i (fun y => H y i m) x * P x m j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    have h1 : (fun y => H y m i) = fun y => H y i m := funext fun y => hHs y m i
    rw [h1]
  have hI3 : ∫ x : Vec 3, ∑ i : Fin 3, ∑ m : Fin 3,
        (-2 * pderiv i (fun y => H y i m) x + pderiv m (fun y => H y i i) x) * P x m j =
      (∑ i : Fin 3, ∑ m : Fin 3, (-2) * ∫ x : Vec 3, pderiv i (fun y => H y i m) x * P x m j) +
      (∑ i : Fin 3, ∑ m : Fin 3, ∫ x : Vec 3, pderiv m (fun y => H y i i) x * P x m j) := by
    have heq : ∀ x, ∑ i : Fin 3, ∑ m : Fin 3,
          (-2 * pderiv i (fun y => H y i m) x + pderiv m (fun y => H y i i) x) * P x m j =
        (∑ i : Fin 3, ∑ m : Fin 3, (-2) * (pderiv i (fun y => H y i m) x * P x m j)) +
        (∑ i : Fin 3, ∑ m : Fin 3, pderiv m (fun y => H y i i) x * P x m j) := fun x => by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc]
    simp_rw [heq]
    rw [integral_add
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => (hi_dH_P i i m m j).const_mul (-2))
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => hi_dH_P m i i m j)]
    congr 1
    · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => (hi_dH_P i i m m j).const_mul (-2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun m _ => (hi_dH_P i i m m j).const_mul (-2)]
      exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => hi_dH_P m i i m j]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_finsetSum _ fun m _ => hi_dH_P m i i m j
  have hI4 : ∫ x : Vec 3, ∑ i : Fin 3, ∑ m : Fin 3, pderiv j (fun y => H y i m) x * P x i m =
      ∑ a : Fin 3, ∑ b : Fin 3, ∫ x : Vec 3, pderiv j (fun y => H y a b) x * P x a b := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi_dH_P j a b a b]
    exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hi_dH_P j a b a b
  have hRHS : ∫ x : Vec 3, ((∑ m : Fin 3, pderiv m (fun y => ∑ a : Fin 3, H y a a) x * P x m j) -
        ∑ a : Fin 3, ∑ b : Fin 3, pderiv j (fun y => H y a b) x * P x a b) =
      (∑ i : Fin 3, ∑ m : Fin 3, ∫ x : Vec 3, pderiv m (fun y => H y i i) x * P x m j) -
      (∑ a : Fin 3, ∑ b : Fin 3, ∫ x : Vec 3, pderiv j (fun y => H y a b) x * P x a b) := by
    have htr : ∀ x m, pderiv m (fun y => ∑ a : Fin 3, H y a a) x =
        ∑ a : Fin 3, pderiv m (fun y => H y a a) x := fun x m =>
      pderiv_sum Finset.univ m fun a _ => (hHc a a).differentiable (by simp) x
    simp_rw [htr, Finset.sum_mul]
    rw [integral_sub
      (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun a _ => hi_dH_P m a a m j)
      (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi_dH_P j a b a b), hI4]
    congr 1
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun a _ => hi_dH_P m a a m j]
    have hinner : ∑ m : Fin 3, ∫ x, ∑ a : Fin 3, pderiv m (fun y => H y a a) x * P x m j =
        ∑ m : Fin 3, ∑ a : Fin 3, ∫ x, pderiv m (fun y => H y a a) x * P x m j :=
      Finset.sum_congr rfl fun m _ => integral_finsetSum _ fun a _ => hi_dH_P m a a m j
    rw [hinner, Finset.sum_comm]
  have hiS12 : Integrable (fun x =>
      (∑ i : Fin 3, ∑ k : Fin 3, (-2) * (H x i k * pderiv k (fun y => P y i j) x)) +
      (∑ a : Fin 3, ∑ b : Fin 3, 2 * (H x a b * pderiv j (fun y => P y a b) x))) volume :=
    hiS1.add hiS2
  have hiS123 : Integrable (fun x =>
      ((∑ i : Fin 3, ∑ k : Fin 3, (-2) * (H x i k * pderiv k (fun y => P y i j) x)) +
      (∑ a : Fin 3, ∑ b : Fin 3, 2 * (H x a b * pderiv j (fun y => P y a b) x))) +
      (∑ i : Fin 3, ∑ m : Fin 3,
        (-2 * pderiv i (fun y => H y i m) x + pderiv m (fun y => H y i i) x) * P x m j)) volume :=
    hiS12.add hiS3
  simp_rw [hpt]
  rw [integral_add hiS123 hiS4, integral_add hiS12 hiS3,
    integral_add hiS1 hiS2, hI1, hI1_swap, hI2, hI3, hI4, hRHS]
  have hcancel1 :
      (∑ i : Fin 3, ∑ m : Fin 3, 2 * ∫ x, pderiv i (fun y => H y i m) x * P x m j) +
      (∑ i : Fin 3, ∑ m : Fin 3, (-2) * ∫ x, pderiv i (fun y => H y i m) x * P x m j) = 0 := by
    simp only [← Finset.mul_sum]; ring
  have hcancel2 :
      (∑ a : Fin 3, ∑ b : Fin 3, (-2) * ∫ x, pderiv j (fun y => H y a b) x * P x a b) +
      (∑ a : Fin 3, ∑ b : Fin 3, ∫ x, pderiv j (fun y => H y a b) x * P x a b) =
      -(∑ a : Fin 3, ∑ b : Fin 3, ∫ x, pderiv j (fun y => H y a b) x * P x a b) := by
    simp only [← Finset.mul_sum]; ring
  linarith

private lemma integral_mixed_sq_eq (i j : Fin 3) {g : Vec 3 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) :
    ∫ x : Vec 3, (d2p i j g x) ^ 2 = ∫ x : Vec 3, d2p i i g x * d2p j j g x := by
  have h1 := ibp_mul i (pderiv_contDiff j hg) (d2p_contDiff hg i j) (hasCompactSupport_pderiv j hcg)
  have h2 := ibp_mul j (pderiv_contDiff i (pderiv_contDiff i hg)) (pderiv_contDiff j hg)
    (hasCompactSupport_pderiv i (hasCompactSupport_pderiv i hcg))
  have hsq : (fun x => (d2p i j g x) ^ 2) = fun x => pderiv i (pderiv j g) x * d2p i j g x :=
    funext fun x => sq (d2p i j g x)
  have hcomm : (fun x => pderiv j g x * pderiv i (d2p i j g) x) =
      fun x => pderiv j (pderiv i (pderiv i g)) x * pderiv j g x := by
    funext x
    rw [mul_comm]
    congr 1
    change pderiv i (pderiv i (pderiv j g)) x = pderiv j (pderiv i (pderiv i g)) x
    have hstep1 : pderiv i (pderiv j g) = pderiv j (pderiv i g) :=
      funext fun y => pderiv_comm i j hg.contDiffAt
    rw [hstep1]
    exact pderiv_comm i j (pderiv_contDiff i hg).contDiffAt
  rw [hsq, h1, hcomm, h2]
  have hflip : (fun x => pderiv i (pderiv i g) x * pderiv j (pderiv j g) x) =
      fun x => d2p i i g x * d2p j j g x := rfl
  rw [hflip, neg_neg]

theorem integral_secondVarMom_airyZ_two (ψ : Bump) :
    ∫ x : Vec 3, secondVarMom (field (airyZ ψ)) (field (momZ ψ)) x 2 =
      -(1 / 2 : ℝ) *
        ∫ x : Vec 3, (d2p 0 0 (pderiv 2 ψ.1) x + d2p 1 1 (pderiv 2 ψ.1) x) ^ 2 := by
  have hψ := CcInfB.contDiff ψ
  have hcψ := CcInfB.hasCompactSupport ψ
  have hg_cd : ContDiff ℝ ∞ (pderiv 2 ψ.1) := pderiv_contDiff 2 hψ
  have hcg : HasCompactSupport (pderiv 2 ψ.1) := hasCompactSupport_pderiv 2 hcψ
  have hH_eq : field (airyZ ψ) = airyMatZ ψ.1 := field_airyZ ψ
  have hP_eq : field (momZ ψ) = airyMatZ (pderiv 2 ψ.1) := by
    funext x a b
    rw [field_momZ ψ x a b]
    have hcomm (i j : Fin 3) : pderiv 2 (d2p i j ψ.1) x = d2p i j (pderiv 2 ψ.1) x := by
      change pderiv 2 (pderiv i (pderiv j ψ.1)) x = pderiv i (pderiv j (pderiv 2 ψ.1)) x
      rw [pderiv_comm 2 i (pderiv_contDiff j hψ).contDiffAt]
      congr 1; funext y; exact pderiv_comm 2 j hψ.contDiffAt
    have h00 := (d2p_contDiff hψ 0 0).differentiable (by simp) x
    have h01 := (d2p_contDiff hψ 0 1).differentiable (by simp) x
    have h11 := (d2p_contDiff hψ 1 1).differentiable (by simp) x
    fin_cases a <;> fin_cases b
    · change pderiv 2 (fun y => (1 / 2 : ℝ) * (d2p 1 1 ψ.1 y - d2p 0 0 ψ.1 y)) x = _
      rw [pderiv_const_mul 2 (1 / 2 : ℝ) (h11.fun_sub h00), pderiv_sub 2 h11 h00, hcomm 1 1, hcomm 0 0]; rfl
    · change pderiv 2 (fun y => -d2p 0 1 ψ.1 y) x = _
      rw [pderiv_neg 2, hcomm 0 1]; rfl
    · change pderiv 2 (fun _ => (0 : ℝ)) x = 0; exact pderiv_const 2 0 x
    · change pderiv 2 (fun y => -d2p 0 1 ψ.1 y) x = _
      rw [pderiv_neg 2, hcomm 0 1]; rfl
    · change pderiv 2 (fun y => (1 / 2 : ℝ) * (d2p 0 0 ψ.1 y - d2p 1 1 ψ.1 y)) x = _
      rw [pderiv_const_mul 2 (1 / 2 : ℝ) (h00.fun_sub h11), pderiv_sub 2 h00 h11, hcomm 0 0, hcomm 1 1]; rfl
    · change pderiv 2 (fun _ => (0 : ℝ)) x = 0; exact pderiv_const 2 0 x
    · change pderiv 2 (fun _ => (0 : ℝ)) x = 0; exact pderiv_const 2 0 x
    · change pderiv 2 (fun _ => (0 : ℝ)) x = 0; exact pderiv_const 2 0 x
    · change pderiv 2 (fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ.1 y + d2p 1 1 ψ.1 y)) x = _
      rw [pderiv_const_mul 2 (-1 / 2 : ℝ) (h00.fun_add h11), pderiv_add 2 h00 h11, hcomm 0 0, hcomm 1 1]; rfl
  rw [integral_secondVarMom_eq (smooth_field _) (smooth_field _) (Sobolev.symmetric _)
    (Sobolev.symmetric _) ((CcInfB.hasCompactSupport _).comp_left (g := Sym2Tensor.toSMatCLM) (map_zero _))
    ((CcInfB.hasCompactSupport _).comp_left (g := Sym2Tensor.toSMatCLM) (map_zero _)) 2]

  have hpt (x : Vec 3) :
      ((∑ m : Fin 3, pderiv m (fun y => ∑ a : Fin 3, field (airyZ ψ) y a a) x * field (momZ ψ) x m 2) -
        ∑ a : Fin 3, ∑ b : Fin 3, pderiv 2 (fun y => field (airyZ ψ) y a b) x * field (momZ ψ) x a b) =
      -((d2p 0 0 (pderiv 2 ψ.1) x) ^ 2 + (d2p 1 1 (pderiv 2 ψ.1) x) ^ 2) / 2 -
        (2 * (d2p 0 1 (pderiv 2 ψ.1) x) ^ 2 - d2p 0 0 (pderiv 2 ψ.1) x * d2p 1 1 (pderiv 2 ψ.1) x) := by
    have htr : (fun y => ∑ a : Fin 3, field (airyZ ψ) y a a) = fun y => field (airyZ ψ) y 2 2 := by
      funext y; rw [hH_eq]; simp [Fin.sum_univ_three, airyMatZ]; ring
    have hdH (a b : Fin 3) : pderiv 2 (fun y => field (airyZ ψ) y a b) x = field (momZ ψ) x a b := by
      rw [field_momZ, hH_eq]
    rw [htr, Fin.sum_univ_three]
    simp_rw [hdH, hP_eq]
    simp [Fin.sum_univ_three, airyMatZ]
    ring
  simp_rw [hpt]
  have hi00 : Integrable (fun x => (d2p 0 0 (pderiv 2 ψ.1) x) ^ 2) volume :=
    ((d2p_contDiff hg_cd 0 0).continuous.pow 2).integrable_of_hasCompactSupport
      (hcs_sq (hcs_of_subset hcg (d2p_tsupport_subset 0 0 _)))
  have hi11 : Integrable (fun x => (d2p 1 1 (pderiv 2 ψ.1) x) ^ 2) volume :=
    ((d2p_contDiff hg_cd 1 1).continuous.pow 2).integrable_of_hasCompactSupport
      (hcs_sq (hcs_of_subset hcg (d2p_tsupport_subset 1 1 _)))
  have hi01 : Integrable (fun x => (d2p 0 1 (pderiv 2 ψ.1) x) ^ 2) volume :=
    ((d2p_contDiff hg_cd 0 1).continuous.pow 2).integrable_of_hasCompactSupport
      (hcs_sq (hcs_of_subset hcg (d2p_tsupport_subset 0 1 _)))
  have hiM : Integrable (fun x => d2p 0 0 (pderiv 2 ψ.1) x * d2p 1 1 (pderiv 2 ψ.1) x) volume :=
    ((d2p_contDiff hg_cd 0 0).continuous.mul (d2p_contDiff hg_cd 1 1).continuous).integrable_of_hasCompactSupport
      (hcs_of_subset hcg (d2p_tsupport_subset 0 0 _)).mul_right
  have hmix := integral_mixed_sq_eq 0 1 hg_cd hcg
  have hi_l1 : Integrable (fun x => -((d2p 0 0 (pderiv 2 ψ.1) x) ^ 2 + (d2p 1 1 (pderiv 2 ψ.1) x) ^ 2) / 2) volume :=
    (hi00.add hi11).neg.div_const 2
  have hi_l2 : Integrable (fun x => 2 * (d2p 0 1 (pderiv 2 ψ.1) x) ^ 2 -
      d2p 0 0 (pderiv 2 ψ.1) x * d2p 1 1 (pderiv 2 ψ.1) x) volume :=
    (hi01.const_mul 2).sub hiM
  have hI_lhs :
      ∫ x : Vec 3, (-((d2p 0 0 (pderiv 2 ψ.1) x) ^ 2 + (d2p 1 1 (pderiv 2 ψ.1) x) ^ 2) / 2 -
        (2 * (d2p 0 1 (pderiv 2 ψ.1) x) ^ 2 - d2p 0 0 (pderiv 2 ψ.1) x * d2p 1 1 (pderiv 2 ψ.1) x)) =
      -((∫ x, (d2p 0 0 (pderiv 2 ψ.1) x) ^ 2) + (∫ x, (d2p 1 1 (pderiv 2 ψ.1) x) ^ 2)) / 2 -
        (2 * (∫ x, (d2p 0 1 (pderiv 2 ψ.1) x) ^ 2) -
          ∫ x, d2p 0 0 (pderiv 2 ψ.1) x * d2p 1 1 (pderiv 2 ψ.1) x) := by
    rw [integral_sub hi_l1 hi_l2, integral_div, integral_neg, integral_add hi00 hi11,
      integral_sub (hi01.const_mul 2) hiM, integral_const_mul]
  have hi_r1 : Integrable (fun x => (d2p 0 0 (pderiv 2 ψ.1) x) ^ 2 +
      2 * (d2p 0 0 (pderiv 2 ψ.1) x * d2p 1 1 (pderiv 2 ψ.1) x)) volume :=
    hi00.add (hiM.const_mul 2)
  have hI_rhs :
      ∫ x : Vec 3, (d2p 0 0 (pderiv 2 ψ.1) x + d2p 1 1 (pderiv 2 ψ.1) x) ^ 2 =
      (∫ x, (d2p 0 0 (pderiv 2 ψ.1) x) ^ 2) + 2 * (∫ x, d2p 0 0 (pderiv 2 ψ.1) x * d2p 1 1 (pderiv 2 ψ.1) x) +
        (∫ x, (d2p 1 1 (pderiv 2 ψ.1) x) ^ 2) := by
    have hexp : ∀ x, (d2p 0 0 (pderiv 2 ψ.1) x + d2p 1 1 (pderiv 2 ψ.1) x) ^ 2 =
        (d2p 0 0 (pderiv 2 ψ.1) x) ^ 2 + 2 * (d2p 0 0 (pderiv 2 ψ.1) x * d2p 1 1 (pderiv 2 ψ.1) x) +
          (d2p 1 1 (pderiv 2 ψ.1) x) ^ 2 := fun x => by ring
    simp_rw [hexp]
    rw [integral_add hi_r1 hi11, integral_add hi00 (hiM.const_mul 2), integral_const_mul]
  rw [hI_lhs, hI_rhs, hmix]
  ring

theorem integral_secondVarMom_airyY_one (ψ : Bump) :
    ∫ x : Vec 3, secondVarMom (field (airyY ψ)) (field (momY ψ)) x 1 =
      -(1 / 2 : ℝ) *
        ∫ x : Vec 3, (d2p 0 0 (pderiv 1 ψ.1) x + d2p 2 2 (pderiv 1 ψ.1) x) ^ 2 := by
  have hψ := CcInfB.contDiff ψ
  have hcψ := CcInfB.hasCompactSupport ψ
  have hg_cd : ContDiff ℝ ∞ (pderiv 1 ψ.1) := pderiv_contDiff 1 hψ
  have hcg : HasCompactSupport (pderiv 1 ψ.1) := hasCompactSupport_pderiv 1 hcψ
  have hH_eq : field (airyY ψ) = airyMatY ψ.1 := field_airyY ψ
  have hP_eq : field (momY ψ) = airyMatY (pderiv 1 ψ.1) := by
    funext x a b
    rw [field_momY ψ x a b]
    have hcomm (i j : Fin 3) : pderiv 1 (d2p i j ψ.1) x = d2p i j (pderiv 1 ψ.1) x := by
      change pderiv 1 (pderiv i (pderiv j ψ.1)) x = pderiv i (pderiv j (pderiv 1 ψ.1)) x
      rw [pderiv_comm 1 i (pderiv_contDiff j hψ).contDiffAt]
      congr 1; funext y; exact pderiv_comm 1 j hψ.contDiffAt
    have h00 := (d2p_contDiff hψ 0 0).differentiable (by simp) x
    have h02 := (d2p_contDiff hψ 0 2).differentiable (by simp) x
    have h22 := (d2p_contDiff hψ 2 2).differentiable (by simp) x
    fin_cases a <;> fin_cases b
    · change pderiv 1 (fun y => (1 / 2 : ℝ) * (d2p 2 2 ψ.1 y - d2p 0 0 ψ.1 y)) x = _
      rw [pderiv_const_mul 1 (1 / 2 : ℝ) (h22.fun_sub h00), pderiv_sub 1 h22 h00, hcomm 2 2, hcomm 0 0]; rfl
    · change pderiv 1 (fun _ => (0 : ℝ)) x = 0; exact pderiv_const 1 0 x
    · change pderiv 1 (fun y => -d2p 0 2 ψ.1 y) x = _
      rw [pderiv_neg 1, hcomm 0 2]; rfl
    · change pderiv 1 (fun _ => (0 : ℝ)) x = 0; exact pderiv_const 1 0 x
    · change pderiv 1 (fun y => (-1 / 2 : ℝ) * (d2p 0 0 ψ.1 y + d2p 2 2 ψ.1 y)) x = _
      rw [pderiv_const_mul 1 (-1 / 2 : ℝ) (h00.fun_add h22), pderiv_add 1 h00 h22, hcomm 0 0, hcomm 2 2]; rfl
    · change pderiv 1 (fun _ => (0 : ℝ)) x = 0; exact pderiv_const 1 0 x
    · change pderiv 1 (fun y => -d2p 0 2 ψ.1 y) x = _
      rw [pderiv_neg 1, hcomm 0 2]; rfl
    · change pderiv 1 (fun _ => (0 : ℝ)) x = 0; exact pderiv_const 1 0 x
    · change pderiv 1 (fun y => (1 / 2 : ℝ) * (d2p 0 0 ψ.1 y - d2p 2 2 ψ.1 y)) x = _
      rw [pderiv_const_mul 1 (1 / 2 : ℝ) (h00.fun_sub h22), pderiv_sub 1 h00 h22, hcomm 0 0, hcomm 2 2]; rfl
  rw [integral_secondVarMom_eq (smooth_field _) (smooth_field _) (Sobolev.symmetric _)
    (Sobolev.symmetric _) ((CcInfB.hasCompactSupport _).comp_left (g := Sym2Tensor.toSMatCLM) (map_zero _))
    ((CcInfB.hasCompactSupport _).comp_left (g := Sym2Tensor.toSMatCLM) (map_zero _)) 1]
  have hpt (x : Vec 3) :
      ((∑ m : Fin 3, pderiv m (fun y => ∑ a : Fin 3, field (airyY ψ) y a a) x * field (momY ψ) x m 1) -
        ∑ a : Fin 3, ∑ b : Fin 3, pderiv 1 (fun y => field (airyY ψ) y a b) x * field (momY ψ) x a b) =
      -((d2p 0 0 (pderiv 1 ψ.1) x) ^ 2 + (d2p 2 2 (pderiv 1 ψ.1) x) ^ 2) / 2 -
        (2 * (d2p 0 2 (pderiv 1 ψ.1) x) ^ 2 - d2p 0 0 (pderiv 1 ψ.1) x * d2p 2 2 (pderiv 1 ψ.1) x) := by
    have htr : (fun y => ∑ a : Fin 3, field (airyY ψ) y a a) = fun y => field (airyY ψ) y 1 1 := by
      funext y; rw [hH_eq]; simp [Fin.sum_univ_three, airyMatY]; ring
    have hdH (a b : Fin 3) : pderiv 1 (fun y => field (airyY ψ) y a b) x = field (momY ψ) x a b := by
      rw [field_momY, hH_eq]
    rw [htr, Fin.sum_univ_three]
    simp_rw [hdH, hP_eq]
    simp [Fin.sum_univ_three, airyMatY]
    ring
  simp_rw [hpt]
  have hi00 : Integrable (fun x => (d2p 0 0 (pderiv 1 ψ.1) x) ^ 2) volume :=
    ((d2p_contDiff hg_cd 0 0).continuous.pow 2).integrable_of_hasCompactSupport
      (hcs_sq (hcs_of_subset hcg (d2p_tsupport_subset 0 0 _)))
  have hi22 : Integrable (fun x => (d2p 2 2 (pderiv 1 ψ.1) x) ^ 2) volume :=
    ((d2p_contDiff hg_cd 2 2).continuous.pow 2).integrable_of_hasCompactSupport
      (hcs_sq (hcs_of_subset hcg (d2p_tsupport_subset 2 2 _)))
  have hi02 : Integrable (fun x => (d2p 0 2 (pderiv 1 ψ.1) x) ^ 2) volume :=
    ((d2p_contDiff hg_cd 0 2).continuous.pow 2).integrable_of_hasCompactSupport
      (hcs_sq (hcs_of_subset hcg (d2p_tsupport_subset 0 2 _)))
  have hiM : Integrable (fun x => d2p 0 0 (pderiv 1 ψ.1) x * d2p 2 2 (pderiv 1 ψ.1) x) volume :=
    ((d2p_contDiff hg_cd 0 0).continuous.mul (d2p_contDiff hg_cd 2 2).continuous).integrable_of_hasCompactSupport
      (hcs_of_subset hcg (d2p_tsupport_subset 0 0 _)).mul_right
  have hmix := integral_mixed_sq_eq 0 2 hg_cd hcg
  have hi_l1 : Integrable (fun x => -((d2p 0 0 (pderiv 1 ψ.1) x) ^ 2 + (d2p 2 2 (pderiv 1 ψ.1) x) ^ 2) / 2) volume :=
    (hi00.add hi22).neg.div_const 2
  have hi_l2 : Integrable (fun x => 2 * (d2p 0 2 (pderiv 1 ψ.1) x) ^ 2 -
      d2p 0 0 (pderiv 1 ψ.1) x * d2p 2 2 (pderiv 1 ψ.1) x) volume :=
    (hi02.const_mul 2).sub hiM
  have hI_lhs :
      ∫ x : Vec 3, (-((d2p 0 0 (pderiv 1 ψ.1) x) ^ 2 + (d2p 2 2 (pderiv 1 ψ.1) x) ^ 2) / 2 -
        (2 * (d2p 0 2 (pderiv 1 ψ.1) x) ^ 2 - d2p 0 0 (pderiv 1 ψ.1) x * d2p 2 2 (pderiv 1 ψ.1) x)) =
      -((∫ x, (d2p 0 0 (pderiv 1 ψ.1) x) ^ 2) + (∫ x, (d2p 2 2 (pderiv 1 ψ.1) x) ^ 2)) / 2 -
        (2 * (∫ x, (d2p 0 2 (pderiv 1 ψ.1) x) ^ 2) -
          ∫ x, d2p 0 0 (pderiv 1 ψ.1) x * d2p 2 2 (pderiv 1 ψ.1) x) := by
    rw [integral_sub hi_l1 hi_l2, integral_div, integral_neg, integral_add hi00 hi22,
      integral_sub (hi02.const_mul 2) hiM, integral_const_mul]
  have hi_r1 : Integrable (fun x => (d2p 0 0 (pderiv 1 ψ.1) x) ^ 2 +
      2 * (d2p 0 0 (pderiv 1 ψ.1) x * d2p 2 2 (pderiv 1 ψ.1) x)) volume :=
    hi00.add (hiM.const_mul 2)
  have hI_rhs :
      ∫ x : Vec 3, (d2p 0 0 (pderiv 1 ψ.1) x + d2p 2 2 (pderiv 1 ψ.1) x) ^ 2 =
      (∫ x, (d2p 0 0 (pderiv 1 ψ.1) x) ^ 2) + 2 * (∫ x, d2p 0 0 (pderiv 1 ψ.1) x * d2p 2 2 (pderiv 1 ψ.1) x) +
        (∫ x, (d2p 2 2 (pderiv 1 ψ.1) x) ^ 2) := by
    have hexp : ∀ x, (d2p 0 0 (pderiv 1 ψ.1) x + d2p 2 2 (pderiv 1 ψ.1) x) ^ 2 =
        (d2p 0 0 (pderiv 1 ψ.1) x) ^ 2 + 2 * (d2p 0 0 (pderiv 1 ψ.1) x * d2p 2 2 (pderiv 1 ψ.1) x) +
          (d2p 2 2 (pderiv 1 ψ.1) x) ^ 2 := fun x => by ring
    simp_rw [hexp]
    rw [integral_add hi_r1 hi22, integral_add hi00 (hiM.const_mul 2), integral_const_mul]
  rw [hI_lhs, hI_rhs, hmix]
  ring

def flipCoord (k : Fin 3) (x : Vec 3) : Vec 3 := fun i => if i = k then -x i else x i

lemma flipCoord_invol (k : Fin 3) (x : Vec 3) : flipCoord k (flipCoord k x) = x := by
  funext i; unfold flipCoord; split_ifs <;> simp

lemma pderiv_comp_flipCoord (i k : Fin 3) {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : Vec 3) :
    pderiv i (fun y => f (flipCoord k y)) x =
      (if i = k then -1 else 1) * pderiv i f (flipCoord k x) := by
  let L : Vec 3 →L[ℝ] Vec 3 :=
    ContinuousLinearMap.pi fun j =>
      if j = k then -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
      else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
  have hL : ∀ y, L y = flipCoord k y := fun y => by
    funext j; simp only [L, ContinuousLinearMap.pi_apply]
    split_ifs <;> simp [flipCoord, *]
  have heq : (fun y => f (flipCoord k y)) = f ∘ L := funext fun y => by rw [← hL]; rfl
  rw [heq, pderiv, ((hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  change fderiv ℝ f (L x) (L (eVec i)) = _
  have hLe : L (eVec i) = (if i = k then (-1 : ℝ) else 1) • eVec i := by
    funext j; rw [hL]; unfold flipCoord eVec
    by_cases hjk : j = k
    · subst hjk; by_cases hij : i = j <;> simp [hij]
    · by_cases hij : i = j
      · subst hij; simp [hjk]
      · simp [hjk, hij, eq_comm]
  rw [hLe, map_smul, smul_eq_mul, hL]; rfl

lemma integral_odd_flipCoord (k : Fin 3) {f : Vec 3 → ℝ}
    (hodd : ∀ x, f (flipCoord k x) = -f x) : ∫ x : Vec 3, f x = 0 := by
  let e : Vec 3 ≃ᵐ ℝ × Vec 2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k
  let neg1 : ℝ × Vec 2 ≃ᵐ ℝ × Vec 2 :=
    (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl (Vec 2))
  let φ : Vec 3 ≃ᵐ Vec 3 := (e.trans neg1).trans e.symm
  have hmp_e : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k
  have hmp_neg1 : MeasurePreserving neg1 volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hmp : MeasurePreserving φ volume volume :=
    (hmp_e.symm.comp hmp_neg1).comp hmp_e
  have hφ_apply : ∀ x : Vec 3, φ x = flipCoord k x := fun x => by
    funext i
    change e.symm (-(x k), fun j => x (k.succAbove j)) i = flipCoord k x i
    by_cases hik : i = k
    · subst hik
      simp [e, flipCoord]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      simp [e, flipCoord, Fin.succAbove_ne]
  have h1 : ∫ x : Vec 3, f (φ x) = ∫ x : Vec 3, f x := hmp.integral_comp' f
  have h2 : (fun x => f (φ x)) = fun x => -f x := funext fun x => by rw [hφ_apply, hodd]
  rw [h2, integral_neg] at h1
  linarith

theorem integral_secondVarMom_airyZ_one_of_even (ψ : Bump)
    (heven : ∀ x, ψ.1 (flipCoord 2 x) = ψ.1 x) :
    ∫ x : Vec 3, secondVarMom (field (airyZ ψ)) (field (momZ ψ)) x 1 = 0 := by
  have hψ := CcInfB.contDiff ψ
  rw [integral_secondVarMom_eq (smooth_field _) (smooth_field _) (Sobolev.symmetric _)
    (Sobolev.symmetric _) ((CcInfB.hasCompactSupport _).comp_left (g := Sym2Tensor.toSMatCLM) (map_zero _))
    ((CcInfB.hasCompactSupport _).comp_left (g := Sym2Tensor.toSMatCLM) (map_zero _)) 1]
  have hd2_even (i j : Fin 3) (hi : i ≠ 2) (hj : j ≠ 2) (x : Vec 3) :
      d2p i j ψ.1 (flipCoord 2 x) = d2p i j ψ.1 x := by
    have h1 : ∀ y, pderiv j ψ.1 (flipCoord 2 y) = pderiv j ψ.1 y := fun y => by
      have h := pderiv_comp_flipCoord j 2 hψ y
      simp only [hj, ↓reduceIte, one_mul] at h
      rw [← h]; congr 1; funext z; exact heven z
    have h := pderiv_comp_flipCoord i 2 (pderiv_contDiff j hψ) x
    simp only [hi, ↓reduceIte, one_mul] at h
    change pderiv i (pderiv j ψ.1) (flipCoord 2 x) = pderiv i (pderiv j ψ.1) x
    rw [← h]; congr 1; funext z; exact h1 z
  have hH_even (a b : Fin 3) (x : Vec 3) :
      field (airyZ ψ) (flipCoord 2 x) a b = field (airyZ ψ) x a b := by
    rw [field_airyZ]
    fin_cases a <;> fin_cases b <;>
      simp [airyMatZ, hd2_even 0 0 (by decide) (by decide),
        hd2_even 0 1 (by decide) (by decide), hd2_even 1 1 (by decide) (by decide)]
  have hP_odd (a b : Fin 3) (x : Vec 3) :
      field (momZ ψ) (flipCoord 2 x) a b = -field (momZ ψ) x a b := by
    rw [field_momZ, field_momZ]
    have h := pderiv_comp_flipCoord 2 2
      (contDiff_pi.mp (contDiff_pi.mp (airyMatZ_contDiff hψ) a) b) x
    simp only [↓reduceIte, neg_one_mul] at h
    have heq : (fun y => airyMatZ ψ.1 (flipCoord 2 y) a b) = fun y => airyMatZ ψ.1 y a b :=
      funext fun y => by simpa [field_airyZ] using hH_even a b y
    rw [heq] at h; linarith
  have hH_d_even (k a b : Fin 3) (hk : k ≠ 2) (x : Vec 3) :
      pderiv k (fun y => field (airyZ ψ) y a b) (flipCoord 2 x) =
        pderiv k (fun y => field (airyZ ψ) y a b) x := by
    have h := pderiv_comp_flipCoord k 2
      (contDiff_pi.mp (contDiff_pi.mp (smooth_field (airyZ ψ)) a) b) x
    simp only [hk, ↓reduceIte, one_mul] at h
    rw [← h]; congr 1; funext z; exact hH_even a b z
  have htr_even (x : Vec 3) :
      (∑ a : Fin 3, field (airyZ ψ) (flipCoord 2 x) a a) =
        ∑ a : Fin 3, field (airyZ ψ) x a a :=
    Finset.sum_congr rfl fun a _ => hH_even a a x
  have htr_cd : ContDiff ℝ ∞ (fun y => ∑ a : Fin 3, field (airyZ ψ) y a a) :=
    ContDiff.sum fun a _ => contDiff_pi.mp (contDiff_pi.mp (smooth_field (airyZ ψ)) a) a
  have htr_d_even (m : Fin 3) (hm : m ≠ 2) (x : Vec 3) :
      pderiv m (fun y => ∑ a : Fin 3, field (airyZ ψ) y a a) (flipCoord 2 x) =
        pderiv m (fun y => ∑ a : Fin 3, field (airyZ ψ) y a a) x := by
    have h := pderiv_comp_flipCoord m 2 htr_cd x
    simp only [hm, ↓reduceIte, one_mul] at h
    rw [← h]; congr 1; funext z; exact htr_even z
  have hP21 : ∀ x, field (momZ ψ) x 2 1 = 0 := fun x => by
    rw [field_momZ]; simp [airyMatZ, pderiv_const]
  refine integral_odd_flipCoord 2 fun x => ?_
  have h1 : (∑ m : Fin 3, pderiv m (fun y => ∑ a : Fin 3, field (airyZ ψ) y a a) (flipCoord 2 x) *
      field (momZ ψ) (flipCoord 2 x) m 1) =
    -(∑ m : Fin 3, pderiv m (fun y => ∑ a : Fin 3, field (airyZ ψ) y a a) x * field (momZ ψ) x m 1) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hP21, mul_zero, add_zero,
      htr_d_even 0 (by decide), htr_d_even 1 (by decide), hP_odd]
    ring
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3,
      pderiv 1 (fun y => field (airyZ ψ) y a b) (flipCoord 2 x) * field (momZ ψ) (flipCoord 2 x) a b) =
    -(∑ a : Fin 3, ∑ b : Fin 3,
      pderiv 1 (fun y => field (airyZ ψ) y a b) x * field (momZ ψ) x a b) := by
    simp_rw [hH_d_even 1 _ _ (by decide), hP_odd, mul_neg, Finset.sum_neg_distrib]
  rw [h1, h2]; ring

theorem integral_secondVarMom_airyY_two_of_even (ψ : Bump)
    (heven : ∀ x, ψ.1 (flipCoord 1 x) = ψ.1 x) :
    ∫ x : Vec 3, secondVarMom (field (airyY ψ)) (field (momY ψ)) x 2 = 0 := by
  have hψ := CcInfB.contDiff ψ
  rw [integral_secondVarMom_eq (smooth_field _) (smooth_field _) (Sobolev.symmetric _)
    (Sobolev.symmetric _) ((CcInfB.hasCompactSupport _).comp_left (g := Sym2Tensor.toSMatCLM) (map_zero _))
    ((CcInfB.hasCompactSupport _).comp_left (g := Sym2Tensor.toSMatCLM) (map_zero _)) 2]
  have hd2_even (i j : Fin 3) (hi : i ≠ 1) (hj : j ≠ 1) (x : Vec 3) :
      d2p i j ψ.1 (flipCoord 1 x) = d2p i j ψ.1 x := by
    have h1 : ∀ y, pderiv j ψ.1 (flipCoord 1 y) = pderiv j ψ.1 y := fun y => by
      have h := pderiv_comp_flipCoord j 1 hψ y
      simp only [hj, ↓reduceIte, one_mul] at h
      rw [← h]; congr 1; funext z; exact heven z
    have h := pderiv_comp_flipCoord i 1 (pderiv_contDiff j hψ) x
    simp only [hi, ↓reduceIte, one_mul] at h
    change pderiv i (pderiv j ψ.1) (flipCoord 1 x) = pderiv i (pderiv j ψ.1) x
    rw [← h]; congr 1; funext z; exact h1 z
  have hH_even (a b : Fin 3) (x : Vec 3) :
      field (airyY ψ) (flipCoord 1 x) a b = field (airyY ψ) x a b := by
    rw [field_airyY]
    fin_cases a <;> fin_cases b <;>
      simp [airyMatY, hd2_even 0 0 (by decide) (by decide),
        hd2_even 0 2 (by decide) (by decide), hd2_even 2 2 (by decide) (by decide)]
  have hP_odd (a b : Fin 3) (x : Vec 3) :
      field (momY ψ) (flipCoord 1 x) a b = -field (momY ψ) x a b := by
    rw [field_momY, field_momY]
    have h := pderiv_comp_flipCoord 1 1
      (contDiff_pi.mp (contDiff_pi.mp (airyMatY_contDiff hψ) a) b) x
    simp only [↓reduceIte, neg_one_mul] at h
    have heq : (fun y => airyMatY ψ.1 (flipCoord 1 y) a b) = fun y => airyMatY ψ.1 y a b :=
      funext fun y => by simpa [field_airyY] using hH_even a b y
    rw [heq] at h; linarith
  have hH_d_even (k a b : Fin 3) (hk : k ≠ 1) (x : Vec 3) :
      pderiv k (fun y => field (airyY ψ) y a b) (flipCoord 1 x) =
        pderiv k (fun y => field (airyY ψ) y a b) x := by
    have h := pderiv_comp_flipCoord k 1
      (contDiff_pi.mp (contDiff_pi.mp (smooth_field (airyY ψ)) a) b) x
    simp only [hk, ↓reduceIte, one_mul] at h
    rw [← h]; congr 1; funext z; exact hH_even a b z
  have htr_even (x : Vec 3) :
      (∑ a : Fin 3, field (airyY ψ) (flipCoord 1 x) a a) =
        ∑ a : Fin 3, field (airyY ψ) x a a :=
    Finset.sum_congr rfl fun a _ => hH_even a a x
  have htr_cd : ContDiff ℝ ∞ (fun y => ∑ a : Fin 3, field (airyY ψ) y a a) :=
    ContDiff.sum fun a _ => contDiff_pi.mp (contDiff_pi.mp (smooth_field (airyY ψ)) a) a
  have htr_d_even (m : Fin 3) (hm : m ≠ 1) (x : Vec 3) :
      pderiv m (fun y => ∑ a : Fin 3, field (airyY ψ) y a a) (flipCoord 1 x) =
        pderiv m (fun y => ∑ a : Fin 3, field (airyY ψ) y a a) x := by
    have h := pderiv_comp_flipCoord m 1 htr_cd x
    simp only [hm, ↓reduceIte, one_mul] at h
    rw [← h]; congr 1; funext z; exact htr_even z
  have hP12 : ∀ x, field (momY ψ) x 1 2 = 0 := fun x => by
    rw [field_momY]; simp [airyMatY, pderiv_const]
  refine integral_odd_flipCoord 1 fun x => ?_
  have h1 : (∑ m : Fin 3, pderiv m (fun y => ∑ a : Fin 3, field (airyY ψ) y a a) (flipCoord 1 x) *
      field (momY ψ) (flipCoord 1 x) m 2) =
    -(∑ m : Fin 3, pderiv m (fun y => ∑ a : Fin 3, field (airyY ψ) y a a) x * field (momY ψ) x m 2) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hP12, mul_zero, add_zero,
      htr_d_even 0 (by decide), htr_d_even 2 (by decide), hP_odd]
    ring
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3,
      pderiv 2 (fun y => field (airyY ψ) y a b) (flipCoord 1 x) * field (momY ψ) (flipCoord 1 x) a b) =
    -(∑ a : Fin 3, ∑ b : Fin 3,
      pderiv 2 (fun y => field (airyY ψ) y a b) x * field (momY ψ) x a b) := by
    simp_rw [hH_d_even 2 _ _ (by decide), hP_odd, mul_neg, Finset.sum_neg_distrib]
  rw [h1, h2]; ring

def bump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 400
  rOut := 1 / 200
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def sym1D (t : ℝ) : ℝ := bump1D t + bump1D (-t)

lemma sym1D_contDiff : ContDiff ℝ ∞ sym1D :=
  bump1D.contDiff.add (bump1D.contDiff.comp contDiff_neg)

lemma sym1D_even (t : ℝ) : sym1D (-t) = sym1D t := by
  unfold sym1D; rw [neg_neg, add_comm]

lemma sym1D_zero : sym1D 0 = 2 := by
  have h1 : bump1D 0 = 1 := bump1D.one_of_mem_closedBall (by simp [bump1D])
  simp [sym1D, h1]; norm_num

lemma sym1D_eq_zero_of_gt {t : ℝ} (ht : 1 / 200 < |t|) : sym1D t = 0 := by
  have h1 : bump1D t = 0 := bump1D.zero_of_le_dist (by
    change (1 / 200 : ℝ) ≤ dist t 0; rw [Real.dist_eq, sub_zero]; linarith)
  have h2 : bump1D (-t) = 0 := bump1D.zero_of_le_dist (by
    change (1 / 200 : ℝ) ≤ dist (-t) 0; rw [Real.dist_eq, sub_zero, abs_neg]; linarith)
  simp [sym1D, h1, h2]

def stdBumpFun (c x : Vec 3) : ℝ :=
  sym1D (x 0 - c 0) * sym1D (x 1 - c 1) * sym1D (x 2 - c 2)

lemma stdBumpFun_contDiff (c : Vec 3) : ContDiff ℝ ∞ (stdBumpFun c) :=
  ((sym1D_contDiff.comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).sub contDiff_const)).mul
    (sym1D_contDiff.comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).sub contDiff_const))).mul
    (sym1D_contDiff.comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).sub contDiff_const))

private lemma euclNorm_continuous : Continuous euclNorm := by
  have h : euclNorm = fun x => ‖toE3 x‖ := funext fun x => (norm_toE3 x).symm
  rw [h]; exact continuous_norm.comp toE3.continuous

private lemma euclNorm_triangle (x y : Vec 3) : euclNorm (x + y) ≤ euclNorm x + euclNorm y := by
  rw [← norm_toE3, ← norm_toE3, ← norm_toE3, map_add]; exact norm_add_le _ _

lemma stdBumpFun_support_subset (c : Vec 3) :
    tsupport (stdBumpFun c) ⊆ { x : Vec 3 | euclNorm (x - c) ≤ 1 / 100 } := by
  have hclosed : IsClosed { x : Vec 3 | euclNorm (x - c) ≤ 1 / 100 } :=
    isClosed_le (euclNorm_continuous.comp (continuous_id.sub continuous_const)) continuous_const
  refine closure_minimal ?_ hclosed
  intro x hx
  have hcoord (i : Fin 3) : |x i - c i| ≤ 1 / 200 := by
    by_contra hgt
    push Not at hgt
    apply hx
    have hz : sym1D (x i - c i) = 0 := sym1D_eq_zero_of_gt hgt
    fin_cases i <;> dsimp at hz <;> simp [stdBumpFun, hz]
  have hsq : ∑ i : Fin 3, (x i - c i) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
    have hle (i : Fin 3) : (x i - c i) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x i - c i), hcoord i]) (hcoord i)
    simp only [Fin.sum_univ_three]
    linarith [hle 0, hle 1, hle 2]
  change Real.sqrt (∑ i : Fin 3, (x i - c i) ^ 2) ≤ 1 / 100
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩

def stdBump (c : Vec 3) (hc : euclNorm c ≤ 9 / 10) : Bump :=
  ⟨stdBumpFun c,
   stdBumpFun_contDiff c,
   HasCompactSupport.of_support_subset_isCompact
     (by
       have hsub : { x : Vec 3 | euclNorm (x - c) ≤ 1 / 100 } ⊆ closedBallE 1 := fun x hx => by
         have htri : euclNorm x ≤ euclNorm (x - c) + euclNorm c := by
           have : x = (x - c) + c := by abel
           conv_lhs => rw [this]
           exact euclNorm_triangle (x - c) c
         change euclNorm x ≤ 1; linarith [show euclNorm (x - c) ≤ 1 / 100 from hx]
       exact (closedBallE_isCompact 1).of_isClosed_subset
         (isClosed_le (euclNorm_continuous.comp (continuous_id.sub continuous_const)) continuous_const)
         hsub)
     ((subset_tsupport _).trans (stdBumpFun_support_subset c)),
   (stdBumpFun_support_subset c).trans fun x hx => by
     rw [mem_unitBall_iff_euclNorm]
     have htri : euclNorm x ≤ euclNorm (x - c) + euclNorm c := by
       have : x = (x - c) + c := by abel
       conv_lhs => rw [this]
       exact euclNorm_triangle (x - c) c
     linarith [show euclNorm (x - c) ≤ 1 / 100 from hx]⟩

lemma stdBump_even_two {c : Vec 3} (hc : euclNorm c ≤ 9 / 10) (hc2 : c 2 = 0) (x : Vec 3) :
    (stdBump c hc).1 (flipCoord 2 x) = (stdBump c hc).1 x := by
  change stdBumpFun c (flipCoord 2 x) = stdBumpFun c x
  unfold stdBumpFun flipCoord
  simp [hc2, sym1D_even]

lemma stdBump_even_one {c : Vec 3} (hc : euclNorm c ≤ 9 / 10) (hc1 : c 1 = 0) (x : Vec 3) :
    (stdBump c hc).1 (flipCoord 1 x) = (stdBump c hc).1 x := by
  change stdBumpFun c (flipCoord 1 x) = stdBumpFun c x
  unfold stdBumpFun flipCoord
  simp [hc1, sym1D_even]

private lemma eq_zero_of_pderiv_eq_zero (k : Fin 3) {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) (hz : ∀ x, pderiv k f x = 0) :
    ∀ x, f x = 0 := by
  intro x
  obtain ⟨R, hR⟩ := hcf.isBounded.subset_closedBall (0 : Vec 3)
  let t1 : ℝ := max (|R| + 1) (|x k| + 1) + 1
  let γ : ℝ → Vec 3 := fun t => Function.update x k t
  have hγ_deriv (t : ℝ) : HasDerivAt γ (eVec k) t := by
    have hlin : γ = fun t => Function.update x k 0 + t • eVec k := by
      funext t j; unfold γ eVec
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    rw [hlin]
    simpa using ((hasDerivAt_id t).smul_const (eVec k)).const_add (Function.update x k 0)
  have hfd (t : ℝ) : HasDerivAt (f ∘ γ) 0 t := by
    have hd := (hf.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h0 : fderiv ℝ f (γ t) (eVec k) = 0 := hz (γ t)
    rwa [h0] at hd
  have hconst : f (γ (x k)) = f (γ t1) := by
    have h1 := is_const_of_deriv_eq_zero
      (fun t => (hfd t).differentiableAt) (fun t => (hfd t).deriv) (x k) t1
    exact h1
  have hx_eq : γ (x k) = x := Function.update_eq_self k x
  have hout : γ t1 ∉ tsupport f := fun hm => by
    have hb := hR hm
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have hk : |γ t1 k| ≤ R := (norm_le_pi_norm (γ t1) k).trans hb
    simp only [γ, Function.update_self] at hk
    have ht1_pos : 0 < t1 := by positivity
    rw [abs_of_pos ht1_pos] at hk
    have hle : |R| + 1 ≤ max (|R| + 1) (|x k| + 1) := le_max_left _ _
    linarith [le_abs_self R]
  rw [← hx_eq, hconst]
  exact image_eq_zero_of_notMem_tsupport hout

theorem airyZ_energy_pos {ψ : Bump} {c : Vec 3} (hne : ψ.1 c ≠ 0) :
    0 < ∫ x : Vec 3, (d2p 0 0 (pderiv 2 ψ.1) x + d2p 1 1 (pderiv 2 ψ.1) x) ^ 2 := by
  have hψ := CcInfB.contDiff ψ
  have hcψ := CcInfB.hasCompactSupport ψ
  let G : Vec 3 → ℝ := fun x => d2p 0 0 (pderiv 2 ψ.1) x + d2p 1 1 (pderiv 2 ψ.1) x
  have hG_cd : ContDiff ℝ ∞ G :=
    (d2p_contDiff (pderiv_contDiff 2 hψ) 0 0).add (d2p_contDiff (pderiv_contDiff 2 hψ) 1 1)
  have hG_cs : HasCompactSupport G :=
    (hcs_of_subset (hasCompactSupport_pderiv 2 hcψ) (d2p_tsupport_subset 0 0 _)).add
      (hcs_of_subset (hasCompactSupport_pderiv 2 hcψ) (d2p_tsupport_subset 1 1 _))
  have hint : Integrable (fun x => (G x) ^ 2) volume :=
    (hG_cd.continuous.pow 2).integrable_of_hasCompactSupport (hcs_sq hG_cs)
  have hnn : 0 ≤ ∫ x : Vec 3, (G x) ^ 2 := integral_nonneg fun x => sq_nonneg (G x)
  rcases hnn.lt_or_eq with hpos | hz
  · exact hpos
  · exfalso
    have hae : (fun x => (G x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (G x)) hint).mp hz.symm
    have hG0 : ∀ x, G x = 0 := fun x => by
      have hsq : (G x) ^ 2 = 0 :=
        congrFun (Measure.eq_of_ae_eq hae (hG_cd.continuous.pow 2) continuous_const) x
      exact sq_eq_zero_iff.mp hsq

    let lap : Vec 3 → ℝ := fun x => d2p 0 0 ψ.1 x + d2p 1 1 ψ.1 x
    have hlap_cd : ContDiff ℝ ∞ lap := (d2p_contDiff hψ 0 0).add (d2p_contDiff hψ 1 1)
    have hlap_cs : HasCompactSupport lap :=
      (hcs_of_subset hcψ (d2p_tsupport_subset 0 0 _)).add
        (hcs_of_subset hcψ (d2p_tsupport_subset 1 1 _))
    have hlap_d2 : ∀ x, pderiv 2 lap x = 0 := fun x => by
      have hcomm (i : Fin 3) : pderiv 2 (d2p i i ψ.1) x = d2p i i (pderiv 2 ψ.1) x := by
        change pderiv 2 (pderiv i (pderiv i ψ.1)) x = pderiv i (pderiv i (pderiv 2 ψ.1)) x
        rw [pderiv_comm 2 i (pderiv_contDiff i hψ).contDiffAt]
        congr 1; funext y; exact pderiv_comm 2 i hψ.contDiffAt
      rw [pderiv_add 2 ((d2p_contDiff hψ 0 0).differentiable (by simp) x)
        ((d2p_contDiff hψ 1 1).differentiable (by simp) x), hcomm 0, hcomm 1]
      exact hG0 x
    have hlap0 : ∀ x, lap x = 0 := eq_zero_of_pderiv_eq_zero 2 hlap_cd hlap_cs hlap_d2

    have hi0 : Integrable (fun x => (pderiv 0 ψ.1 x) ^ 2) volume :=
      ((pderiv_contDiff 0 hψ).continuous.pow 2).integrable_of_hasCompactSupport
        (hcs_sq (hasCompactSupport_pderiv 0 hcψ))
    have hi1 : Integrable (fun x => (pderiv 1 ψ.1 x) ^ 2) volume :=
      ((pderiv_contDiff 1 hψ).continuous.pow 2).integrable_of_hasCompactSupport
        (hcs_sq (hasCompactSupport_pderiv 1 hcψ))
    have h0_eq : ∫ x, (pderiv 0 ψ.1 x) ^ 2 = -∫ x, ψ.1 x * d2p 0 0 ψ.1 x := by
      have h := ibp_mul 0 hψ (pderiv_contDiff 0 hψ) hcψ
      simpa [sq, d2p] using h
    have h1_eq : ∫ x, (pderiv 1 ψ.1 x) ^ 2 = -∫ x, ψ.1 x * d2p 1 1 ψ.1 x := by
      have h := ibp_mul 1 hψ (pderiv_contDiff 1 hψ) hcψ
      simpa [sq, d2p] using h
    have hsum0 : ∫ x, ((pderiv 0 ψ.1 x) ^ 2 + (pderiv 1 ψ.1 x) ^ 2) = 0 := by
      rw [integral_add hi0 hi1, h0_eq, h1_eq]
      have hii0 : Integrable (fun x => ψ.1 x * d2p 0 0 ψ.1 x) volume :=
        (hψ.continuous.mul (d2p_contDiff hψ 0 0).continuous).integrable_of_hasCompactSupport hcψ.mul_right
      have hii1 : Integrable (fun x => ψ.1 x * d2p 1 1 ψ.1 x) volume :=
        (hψ.continuous.mul (d2p_contDiff hψ 1 1).continuous).integrable_of_hasCompactSupport hcψ.mul_right
      have hcomb : (∫ x, ψ.1 x * d2p 0 0 ψ.1 x) + (∫ x, ψ.1 x * d2p 1 1 ψ.1 x) = 0 := by
        rw [← integral_add hii0 hii1]
        have hz_fn : (fun x => ψ.1 x * d2p 0 0 ψ.1 x + ψ.1 x * d2p 1 1 ψ.1 x) = fun _ => 0 :=
          funext fun x => by
            calc ψ.1 x * d2p 0 0 ψ.1 x + ψ.1 x * d2p 1 1 ψ.1 x = ψ.1 x * lap x := by ring
              _ = 0 := by rw [hlap0 x, mul_zero]
        rw [hz_fn, integral_zero]
      linarith
    have h0_nn : 0 ≤ ∫ x, (pderiv 0 ψ.1 x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h1_nn : 0 ≤ ∫ x, (pderiv 1 ψ.1 x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h0_z : ∫ x, (pderiv 0 ψ.1 x) ^ 2 = 0 := by rw [integral_add hi0 hi1] at hsum0; linarith
    have hae0 : (fun x => (pderiv 0 ψ.1 x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi0).mp h0_z
    have hd0 : ∀ x, pderiv 0 ψ.1 x = 0 := fun x =>
      sq_eq_zero_iff.mp (congrFun (Measure.eq_of_ae_eq hae0 ((pderiv_contDiff 0 hψ).continuous.pow 2)
        continuous_const) x)
    exact hne (eq_zero_of_pderiv_eq_zero 0 hψ hcψ hd0 c)

lemma euclNorm_zero_le : euclNorm (0 : Vec 3) ≤ 9 / 10 := by
  simp [euclNorm, euclNormSq]; norm_num

theorem airyY_energy_eq_airyZ_stdBump (c : Vec 3) (hc : euclNorm c ≤ 9 / 10) :
    ∫ x : Vec 3, (d2p 0 0 (pderiv 1 (stdBump c hc).1) x + d2p 2 2 (pderiv 1 (stdBump c hc).1) x) ^ 2 =
      ∫ x : Vec 3, (d2p 0 0 (pderiv 2 (stdBump 0 euclNorm_zero_le).1) x +
        d2p 1 1 (pderiv 2 (stdBump 0 euclNorm_zero_le).1) x) ^ 2 := by

  let φ0 := stdBump 0 euclNorm_zero_le
  have htr : ∀ x, (stdBump c hc).1 (x + c) = φ0.1 x := fun x => by
    change stdBumpFun c (x + c) = stdBumpFun 0 x
    simp [stdBumpFun]
  have hpd_tr (k : Fin 3) {f g : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f)
      (hfg : ∀ x, f (x + c) = g x) (x : Vec 3) : pderiv k f (x + c) = pderiv k g x := by
    have heq : (fun y => f (y + c)) = g := funext hfg
    have hcomp : (fun y => f (y + c)) = f ∘ (fun y => id y + c) := rfl
    have hd := (hf.differentiable (by simp) (x + c)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const c)
    rw [← heq, hcomp, pderiv, pderiv, hd.fderiv]; rfl
  have hstep1 :
      ∫ x : Vec 3, (d2p 0 0 (pderiv 1 (stdBump c hc).1) x + d2p 2 2 (pderiv 1 (stdBump c hc).1) x) ^ 2 =
      ∫ x : Vec 3, (d2p 0 0 (pderiv 1 φ0.1) x + d2p 2 2 (pderiv 1 φ0.1) x) ^ 2 := by
    rw [← integral_add_right_eq_self _ c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h1 := hpd_tr 1 (CcInfB.contDiff (stdBump c hc)) htr
    have h00 := hpd_tr 0 (pderiv_contDiff 0 (pderiv_contDiff 1 (CcInfB.contDiff (stdBump c hc))))
      (hpd_tr 0 (pderiv_contDiff 1 (CcInfB.contDiff (stdBump c hc))) h1) x
    have h22 := hpd_tr 2 (pderiv_contDiff 2 (pderiv_contDiff 1 (CcInfB.contDiff (stdBump c hc))))
      (hpd_tr 2 (pderiv_contDiff 1 (CcInfB.contDiff (stdBump c hc))) h1) x
    change (d2p 0 0 (pderiv 1 (stdBump c hc).1) (x + c) + d2p 2 2 (pderiv 1 (stdBump c hc).1) (x + c)) ^ 2 = _
    rw [d2p, d2p, h00, h22]; rfl
  rw [hstep1]

  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let e : Vec 3 ≃ᵐ Vec 3 := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ
  have he_app (x : Vec 3) (i : Fin 3) : e x i = x (σ.symm i) := by
    change Equiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ x i = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp
  have hσ0 : σ.symm 0 = 0 := by decide
  have hσ1 : σ.symm 1 = 2 := by decide
  have hσ2 : σ.symm 2 = 1 := by decide
  have hφ0_swap (x : Vec 3) : φ0.1 (e x) = φ0.1 x := by
    change stdBumpFun 0 (e x) = stdBumpFun 0 x
    have h0 : e x 0 = x 0 := by rw [he_app, hσ0]
    have h1 : e x 1 = x 2 := by rw [he_app, hσ1]
    have h2 : e x 2 = x 1 := by rw [he_app, hσ2]
    simp only [stdBumpFun, h0, h1, h2, Pi.zero_apply, sub_zero]; ring
  have hpd_swap (k : Fin 3) {f g : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f)
      (hfg : ∀ x, f (e x) = g x) (x : Vec 3) : pderiv k f (e x) = pderiv (σ.symm k) g x := by
    let L : Vec 3 →L[ℝ] Vec 3 :=
      ContinuousLinearMap.pi fun j =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (σ.symm j)
    have hL : ∀ y, L y = e y := fun y => funext fun j => (he_app y j).symm
    have heq : f ∘ L = g := funext fun y => by simp [hL, hfg]
    rw [← heq, pderiv, pderiv,
      ((hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
    have hLe : L (eVec (σ.symm k)) = eVec k := by
      funext j; rw [hL, he_app]; unfold eVec
      simp [Pi.single_apply, σ.symm.injective.eq_iff]
    change fderiv ℝ f (e x) (eVec k) = fderiv ℝ f (L x) (L (eVec (σ.symm k)))
    rw [hL, hLe]
  rw [← hmp.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hcd := CcInfB.contDiff φ0
  have h1 := hpd_swap 1 hcd hφ0_swap
  rw [hσ1] at h1
  have h00 := hpd_swap 0 (pderiv_contDiff 0 (pderiv_contDiff 1 hcd))
    (fun y => by rw [hpd_swap 0 (pderiv_contDiff 1 hcd) h1 y, hσ0]) x
  have h22 := hpd_swap 2 (pderiv_contDiff 2 (pderiv_contDiff 1 hcd))
    (fun y => by rw [hpd_swap 2 (pderiv_contDiff 1 hcd) h1 y, hσ2]) x
  rw [hσ0] at h00; rw [hσ2] at h22
  change (d2p 0 0 (pderiv 1 φ0.1) (e x) + d2p 2 2 (pderiv 1 φ0.1) (e x)) ^ 2 = _
  rw [d2p, d2p, h00, h22]; rfl

theorem airyZ_energy_eq_stdBump (c : Vec 3) (hc : euclNorm c ≤ 9 / 10) :
    ∫ x : Vec 3, (d2p 0 0 (pderiv 2 (stdBump c hc).1) x + d2p 1 1 (pderiv 2 (stdBump c hc).1) x) ^ 2 =
      ∫ x : Vec 3, (d2p 0 0 (pderiv 2 (stdBump 0 euclNorm_zero_le).1) x +
        d2p 1 1 (pderiv 2 (stdBump 0 euclNorm_zero_le).1) x) ^ 2 := by
  let φ0 := stdBump 0 euclNorm_zero_le
  have htr : ∀ x, (stdBump c hc).1 (x + c) = φ0.1 x := fun x => by
    change stdBumpFun c (x + c) = stdBumpFun 0 x
    simp [stdBumpFun]
  have hpd_tr (k : Fin 3) {f g : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f)
      (hfg : ∀ x, f (x + c) = g x) (x : Vec 3) : pderiv k f (x + c) = pderiv k g x := by
    have heq : (fun y => f (y + c)) = g := funext hfg
    have hcomp : (fun y => f (y + c)) = f ∘ (fun y => id y + c) := rfl
    have hd := (hf.differentiable (by simp) (x + c)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const c)
    rw [← heq, hcomp, pderiv, pderiv, hd.fderiv]; rfl
  rw [← integral_add_right_eq_self _ c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h1 := hpd_tr 2 (CcInfB.contDiff (stdBump c hc)) htr
  have h00 := hpd_tr 0 (pderiv_contDiff 0 (pderiv_contDiff 2 (CcInfB.contDiff (stdBump c hc))))
    (hpd_tr 0 (pderiv_contDiff 2 (CcInfB.contDiff (stdBump c hc))) h1) x
  have h11 := hpd_tr 1 (pderiv_contDiff 1 (pderiv_contDiff 2 (CcInfB.contDiff (stdBump c hc))))
    (hpd_tr 1 (pderiv_contDiff 2 (CcInfB.contDiff (stdBump c hc))) h1) x
  change (d2p 0 0 (pderiv 2 (stdBump c hc).1) (x + c) + d2p 1 1 (pderiv 2 (stdBump c hc).1) (x + c)) ^ 2 = _
  rw [d2p, d2p, h00, h11]; rfl

def gammaZero : ℝ :=
  (1 / 2 : ℝ) *
    ∫ x : Vec 3, (d2p 0 0 (pderiv 2 (stdBump 0 euclNorm_zero_le).1) x +
      d2p 1 1 (pderiv 2 (stdBump 0 euclNorm_zero_le).1) x) ^ 2

theorem gammaZero_pos : 0 < gammaZero := by
  unfold gammaZero
  have hne : (stdBump 0 euclNorm_zero_le).1 0 ≠ 0 := by
    change stdBumpFun 0 0 ≠ 0
    simp [stdBumpFun, sym1D_zero]
  exact mul_pos (by norm_num) (airyZ_energy_pos hne)

lemma secondVarMom_zero_of_notMem {H P : Test} {x : Vec 3} {j : Fin 3} (hx : x ∉ tsupport H.1) :
    secondVarMom (field H) (field P) x j = 0 := by
  have hHev : field H =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport H.1).isOpen_compl.mem_nhds hx] with y hy
    have h0 : H.1 y = 0 := image_eq_zero_of_notMem_tsupport hy
    change (H.1 y).val = 0; rw [h0]; rfl
  have hlc (m a b : Fin 3) : linChristoffel (field H) x m a b = 0 := by
    have hdHx (k c d : Fin 3) : pderiv k (fun y => field H y c d) x = 0 := by
      have hev : (fun y => field H y c d) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        hHev.mono fun y hy => by simp [hy]
      rw [pderiv_congr k hev, pderiv_const]
    simp [linChristoffel, hdHx]
  simp [secondVarMom, hHev.self_of_nhds, hlc]

theorem einstein_second_variation_indefinite (v : Fin 2 → ℝ) :
    ∃ h p : Test,
      Shrinking.flat (Dilation.insert (h, 0)) = 0 ∧
      Shrinking.flat (Dilation.insert (0, p)) = 0 ∧
      (∫ x in unitBall,
        (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ (einsteinOp 3).F) baseFlat
          (perturb (h, p) x) (perturb (h, p) x)).2 1) = v 0 ∧
      (∫ x in unitBall,
        (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ (einsteinOp 3).F) baseFlat
          (perturb (h, p) x) (perturb (h, p) x)).2 2) = v 1 := by
  let c1 : Vec 3 := ![1 / 4, 0, 0]
  let c2 : Vec 3 := ![-1 / 4, 0, 0]
  have hc1 : euclNorm c1 ≤ 9 / 10 := by
    unfold euclNorm euclNormSq c1
    rw [Real.sqrt_le_iff]; constructor <;> [norm_num; (simp [Fin.sum_univ_three]; norm_num)]
  have hc2 : euclNorm c2 ≤ 9 / 10 := by
    unfold euclNorm euclNormSq c2
    rw [Real.sqrt_le_iff]; constructor <;> [norm_num; (simp [Fin.sum_univ_three]; norm_num)]
  let ψ1 := stdBump c1 hc1
  let ψ2 := stdBump c2 hc2
  have hdisj : Disjoint (tsupport ψ1.1) (tsupport ψ2.1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 := stdBumpFun_support_subset c1 hx1
    have h2 := stdBumpFun_support_subset c2 hx2
    have hd1 : |x 0 - 1 / 4| ≤ 1 / 100 := (coord_abs_le_euclNorm (x - c1) 0).trans h1
    have hd2 : |x 0 - (-1 / 4)| ≤ 1 / 100 := (coord_abs_le_euclNorm (x - c2) 0).trans h2
    rw [abs_le] at hd1 hd2
    linarith
  let α0 : ℝ := -v 0 / gammaZero
  let α1 : ℝ := -v 1 / gammaZero
  let h : Test := airyY ψ1 + airyZ ψ2
  let p : Test := α0 • momY ψ1 + α1 • momZ ψ2
  have hflat_h : Shrinking.flat (Dilation.insert (h, 0)) = 0 := by
    have hs : Dilation.insert (h, 0) = Dilation.insert (airyY ψ1, 0) + Dilation.insert (airyZ ψ2, 0) := by
      simp [Dilation.insert, Shrinking.test, h]
    rw [hs, map_add, flat_airyY_zero, flat_airyZ_zero, add_zero]
  have hflat_p : Shrinking.flat (Dilation.insert (0, p)) = 0 := by
    have hs : Dilation.insert (0, p) =
        α0 • Dilation.insert (0, momY ψ1) + α1 • Dilation.insert (0, momZ ψ2) := by
      simp [Dilation.insert, Shrinking.test, p]
    rw [hs, map_add, map_smul, map_smul, flat_momY_zero, flat_momZ_zero, smul_zero, smul_zero, add_zero]

  have hsplit (j : Fin 3) (x : Vec 3) :
      secondVarMom (field h) (field p) x j =
        α0 * secondVarMom (field (airyY ψ1)) (field (momY ψ1)) x j +
        α1 * secondVarMom (field (airyZ ψ2)) (field (momZ ψ2)) x j := by
    by_cases hx1 : x ∈ tsupport ψ1.1
    · have hx2 : x ∉ tsupport ψ2.1 := Set.disjoint_left.mp hdisj hx1
      have hHev : field h =ᶠ[𝓝 x] field (airyY ψ1) := by
        filter_upwards [(isClosed_tsupport ψ2.1).isOpen_compl.mem_nhds hx2] with y hy
        have h2 : (airyZ ψ2).1 y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hy (airyZ_tsupport ψ2 hm)
        change ((airyY ψ1).1 y + (airyZ ψ2).1 y).val = ((airyY ψ1).1 y).val
        rw [h2, add_zero]
      have hPev : field p =ᶠ[𝓝 x] α0 • field (momY ψ1) := by
        filter_upwards [(isClosed_tsupport ψ2.1).isOpen_compl.mem_nhds hx2] with y hy
        have h2 : (momZ ψ2).1 y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hy (momZ_tsupport ψ2 hm)
        change (α0 • (momY ψ1).1 y + α1 • (momZ ψ2).1 y).val = α0 • ((momY ψ1).1 y).val
        rw [h2, smul_zero, add_zero]; rfl
      have h2z : secondVarMom (field (airyZ ψ2)) (field (momZ ψ2)) x j = 0 :=
        secondVarMom_zero_of_notMem fun hm => hx2 (airyZ_tsupport ψ2 hm)
      have hH_pd (k a b : Fin 3) : pderiv k (fun y => field h y a b) x =
          pderiv k (fun y => field (airyY ψ1) y a b) x :=
        pderiv_congr k (hHev.mono fun y hy => by simp [hy])
      have hP_pd (k a b : Fin 3) : pderiv k (fun y => field p y a b) x =
          α0 * pderiv k (fun y => field (momY ψ1) y a b) x := by
        have hev : (fun y => field p y a b) =ᶠ[𝓝 x] fun y => α0 * field (momY ψ1) y a b :=
          hPev.mono fun y hy => by dsimp only; rw [hy]; rfl
        rw [pderiv_congr k hev]
        exact pderiv_const_mul k α0
          ((contDiff_pi.mp (contDiff_pi.mp (smooth_field (momY ψ1)) a) b).differentiable (by simp) x)
      rw [h2z, mul_zero, add_zero]
      have hPx (a b : Fin 3) : field p x a b = α0 * field (momY ψ1) x a b := by
        rw [hPev.self_of_nhds]; rfl
      have hlc_eq (m a b : Fin 3) : linChristoffel (field h) x m a b =
          linChristoffel (field (airyY ψ1)) x m a b := by
        unfold linChristoffel; simp only [hH_pd]
      unfold secondVarMom
      simp only [hHev.self_of_nhds, hPx, hP_pd, hlc_eq]
      have hfactor : ∀ (f : Fin 3 → Fin 3 → ℝ),
          (∑ i : Fin 3, ∑ k : Fin 3, α0 * f i k) = α0 * ∑ i : Fin 3, ∑ k : Fin 3, f i k :=
        fun f => by simp only [← Finset.mul_sum]
      have hs1 : ∑ i : Fin 3, ∑ k : Fin 3,
          -field (airyY ψ1) x i k * (α0 * pderiv k (fun y => field (momY ψ1) y i j) x) =
          α0 * ∑ i : Fin 3, ∑ k : Fin 3,
          -field (airyY ψ1) x i k * pderiv k (fun y => field (momY ψ1) y i j) x := by
        rw [← hfactor]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      have hs2 : ∑ i : Fin 3, ∑ m : Fin 3,
          (linChristoffel (field (airyY ψ1)) x m i i * (α0 * field (momY ψ1) x m j) +
           linChristoffel (field (airyY ψ1)) x m i j * (α0 * field (momY ψ1) x i m)) =
          α0 * ∑ i : Fin 3, ∑ m : Fin 3,
          (linChristoffel (field (airyY ψ1)) x m i i * field (momY ψ1) x m j +
           linChristoffel (field (airyY ψ1)) x m i j * field (momY ψ1) x i m) := by
        rw [← hfactor]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
      have hs3 : ∑ a : Fin 3, ∑ b : Fin 3,
          -field (airyY ψ1) x a b * (α0 * pderiv j (fun y => field (momY ψ1) y a b) x) =
          α0 * ∑ a : Fin 3, ∑ b : Fin 3,
          -field (airyY ψ1) x a b * pderiv j (fun y => field (momY ψ1) y a b) x := by
        rw [← hfactor]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hs4 : ∑ a : Fin 3, ∑ m : Fin 3,
          (linChristoffel (field (airyY ψ1)) x m j a * (α0 * field (momY ψ1) x m a) +
           linChristoffel (field (airyY ψ1)) x m j a * (α0 * field (momY ψ1) x a m)) =
          α0 * ∑ a : Fin 3, ∑ m : Fin 3,
          (linChristoffel (field (airyY ψ1)) x m j a * field (momY ψ1) x m a +
           linChristoffel (field (airyY ψ1)) x m j a * field (momY ψ1) x a m) := by
        rw [← hfactor]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
      rw [hs1, hs2, hs3, hs4]; ring
    · have hHev : field h =ᶠ[𝓝 x] field (airyZ ψ2) := by
        filter_upwards [(isClosed_tsupport ψ1.1).isOpen_compl.mem_nhds hx1] with y hy
        have h1 : (airyY ψ1).1 y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hy (airyY_tsupport ψ1 hm)
        change ((airyY ψ1).1 y + (airyZ ψ2).1 y).val = ((airyZ ψ2).1 y).val
        rw [h1, zero_add]
      have hPev : field p =ᶠ[𝓝 x] α1 • field (momZ ψ2) := by
        filter_upwards [(isClosed_tsupport ψ1.1).isOpen_compl.mem_nhds hx1] with y hy
        have h1 : (momY ψ1).1 y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hy (momY_tsupport ψ1 hm)
        change (α0 • (momY ψ1).1 y + α1 • (momZ ψ2).1 y).val = α1 • ((momZ ψ2).1 y).val
        rw [h1, smul_zero, zero_add]; rfl
      have h1z : secondVarMom (field (airyY ψ1)) (field (momY ψ1)) x j = 0 :=
        secondVarMom_zero_of_notMem fun hm => hx1 (airyY_tsupport ψ1 hm)
      have hH_pd (k a b : Fin 3) : pderiv k (fun y => field h y a b) x =
          pderiv k (fun y => field (airyZ ψ2) y a b) x :=
        pderiv_congr k (hHev.mono fun y hy => by simp [hy])
      have hP_pd (k a b : Fin 3) : pderiv k (fun y => field p y a b) x =
          α1 * pderiv k (fun y => field (momZ ψ2) y a b) x := by
        have hev : (fun y => field p y a b) =ᶠ[𝓝 x] fun y => α1 * field (momZ ψ2) y a b :=
          hPev.mono fun y hy => by dsimp only; rw [hy]; rfl
        rw [pderiv_congr k hev]
        exact pderiv_const_mul k α1
          ((contDiff_pi.mp (contDiff_pi.mp (smooth_field (momZ ψ2)) a) b).differentiable (by simp) x)
      rw [h1z, mul_zero, zero_add]
      have hPx (a b : Fin 3) : field p x a b = α1 * field (momZ ψ2) x a b := by
        rw [hPev.self_of_nhds]; rfl
      have hlc_eq (m a b : Fin 3) : linChristoffel (field h) x m a b =
          linChristoffel (field (airyZ ψ2)) x m a b := by
        unfold linChristoffel; simp only [hH_pd]
      unfold secondVarMom
      simp only [hHev.self_of_nhds, hPx, hP_pd, hlc_eq]
      have hfactor : ∀ (f : Fin 3 → Fin 3 → ℝ),
          (∑ i : Fin 3, ∑ k : Fin 3, α1 * f i k) = α1 * ∑ i : Fin 3, ∑ k : Fin 3, f i k :=
        fun f => by simp only [← Finset.mul_sum]
      have hs1 : ∑ i : Fin 3, ∑ k : Fin 3,
          -field (airyZ ψ2) x i k * (α1 * pderiv k (fun y => field (momZ ψ2) y i j) x) =
          α1 * ∑ i : Fin 3, ∑ k : Fin 3,
          -field (airyZ ψ2) x i k * pderiv k (fun y => field (momZ ψ2) y i j) x := by
        rw [← hfactor]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      have hs2 : ∑ i : Fin 3, ∑ m : Fin 3,
          (linChristoffel (field (airyZ ψ2)) x m i i * (α1 * field (momZ ψ2) x m j) +
           linChristoffel (field (airyZ ψ2)) x m i j * (α1 * field (momZ ψ2) x i m)) =
          α1 * ∑ i : Fin 3, ∑ m : Fin 3,
          (linChristoffel (field (airyZ ψ2)) x m i i * field (momZ ψ2) x m j +
           linChristoffel (field (airyZ ψ2)) x m i j * field (momZ ψ2) x i m) := by
        rw [← hfactor]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
      have hs3 : ∑ a : Fin 3, ∑ b : Fin 3,
          -field (airyZ ψ2) x a b * (α1 * pderiv j (fun y => field (momZ ψ2) y a b) x) =
          α1 * ∑ a : Fin 3, ∑ b : Fin 3,
          -field (airyZ ψ2) x a b * pderiv j (fun y => field (momZ ψ2) y a b) x := by
        rw [← hfactor]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hs4 : ∑ a : Fin 3, ∑ m : Fin 3,
          (linChristoffel (field (airyZ ψ2)) x m j a * (α1 * field (momZ ψ2) x m a) +
           linChristoffel (field (airyZ ψ2)) x m j a * (α1 * field (momZ ψ2) x a m)) =
          α1 * ∑ a : Fin 3, ∑ m : Fin 3,
          (linChristoffel (field (airyZ ψ2)) x m j a * field (momZ ψ2) x m a +
           linChristoffel (field (airyZ ψ2)) x m j a * field (momZ ψ2) x a m) := by
        rw [← hfactor]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
      rw [hs1, hs2, hs3, hs4]; ring

  have hsvm_cont (H₁ P₁ : Test) (j : Fin 3) :
      Integrable (fun x => secondVarMom (field H₁) (field P₁) x j) volume := by
    have hH := smooth_field H₁; have hP := smooth_field P₁
    have hcd : ContDiff ℝ ∞ (fun x => secondVarMom (field H₁) (field P₁) x j) := by
      unfold secondVarMom linChristoffel
      have hHc (a b : Fin 3) := contDiff_pi.mp (contDiff_pi.mp hH a) b
      have hPc (a b : Fin 3) := contDiff_pi.mp (contDiff_pi.mp hP a) b
      have hdH (k a b : Fin 3) := pderiv_contDiff k (hHc a b)
      have hdP (k a b : Fin 3) := pderiv_contDiff k (hPc a b)
      fun_prop
    have hcs : HasCompactSupport (fun x => secondVarMom (field H₁) (field P₁) x j) := by
      refine hcs_of_subset (CcInfB.hasCompactSupport H₁) ?_
      refine closure_minimal ?_ (isClosed_tsupport H₁.1)
      intro x hx; by_contra hnot; apply hx
      exact secondVarMom_zero_of_notMem hnot
    exact hcd.continuous.integrable_of_hasCompactSupport hcs
  have hball_eq (j : Fin 3) :
      ∫ x in unitBall, (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ (einsteinOp 3).F) baseFlat
          (perturb (h, p) x) (perturb (h, p) x)).2 j =
      (α0 * ∫ x, secondVarMom (field (airyY ψ1)) (field (momY ψ1)) x j) +
      (α1 * ∫ x, secondVarMom (field (airyZ ψ2)) (field (momZ ψ2)) x j) := by
    simp_rw [sndFDeriv_einsteinOp_mom h p _ j, hsplit j]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [integral_add ((hsvm_cont _ _ j).const_mul α0) ((hsvm_cont _ _ j).const_mul α1),
        integral_const_mul, integral_const_mul]
    · intro x hx
      have h1 : x ∉ tsupport ψ1.1 := fun hm => hx (CcInfB.tsupport_subset ψ1 hm)
      have h2 : x ∉ tsupport ψ2.1 := fun hm => hx (CcInfB.tsupport_subset ψ2 hm)
      have hz1 : secondVarMom (field (airyY ψ1)) (field (momY ψ1)) x j = 0 :=
        secondVarMom_zero_of_notMem fun hm => h1 (airyY_tsupport ψ1 hm)
      have hz2 : secondVarMom (field (airyZ ψ2)) (field (momZ ψ2)) x j = 0 :=
        secondVarMom_zero_of_notMem fun hm => h2 (airyZ_tsupport ψ2 hm)
      simp [hz1, hz2]
  have hγ_ne : gammaZero ≠ 0 := gammaZero_pos.ne'
  refine ⟨h, p, hflat_h, hflat_p, ?_, ?_⟩
  · rw [hball_eq 1, integral_secondVarMom_airyY_one ψ1, airyY_energy_eq_airyZ_stdBump c1 hc1,
      integral_secondVarMom_airyZ_one_of_even ψ2 (stdBump_even_two hc2 rfl), neg_mul]
    change α0 * (-gammaZero) + α1 * 0 = v 0
    unfold α0; field_simp; ring
  · rw [hball_eq 2, integral_secondVarMom_airyY_two_of_even ψ1 (stdBump_even_one hc1 rfl),
      integral_secondVarMom_airyZ_two ψ2, airyZ_energy_eq_stdBump c2 hc2, neg_mul]
    change α0 * 0 + α1 * (-gammaZero) = v 1
    unfold α1; field_simp; ring

end Gromov.Physics.NonlinearCost
