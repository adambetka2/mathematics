module

public import Gromov.EqualMetrics.BallImage
public import Gromov.EqualMetrics.Hprinciple

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Set Metric Gromov.Targets
open scoped Matrix Manifold ContDiff

lemma common_kernel {u v : R n → R q} (h : EqualMetric (n := n) u v)
    (x : R n) {w : R n} (hu : fderiv ℝ u x w = 0) : fderiv ℝ v x w = 0 := by
  have he (i j : Fin n) : fderiv ℝ u x (basisVector i) ⬝ᵥ fderiv ℝ u x (basisVector j) =
      fderiv ℝ v x (basisVector i) ⬝ᵥ fderiv ℝ v x (basisVector j) :=
    congrFun (congrFun (h (reflChart n) (show x ∈ (reflChart n).val.target from mem_univ x)) i) j
  have hw : fderiv ℝ u x w ⬝ᵥ fderiv ℝ u x w = fderiv ℝ v x w ⬝ᵥ fderiv ℝ v x w := by
    rw [← basis_sum w]
    simp only [map_sum,map_smul,sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,he]
  exact dotProduct_self_eq_zero.mp (hw.symm.trans (dotProduct_self_eq_zero.mpr hu))

lemma merge_singular {u v : R n → R q} (h : EqualMetric (n := n) u v)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (L : R (q+1) →L[ℝ] R n) (P : R q × R q →L[ℝ] R (q+1))
    (x : R (q+1)) :
    ¬Function.Injective (fderiv ℝ (fun x => P (u (L x),v (L x))) x) := by
  intro hi
  let U := (fderiv ℝ u (L x)).comp L
  let V := (fderiv ℝ v (L x)).comp L
  have hd : HasFDerivAt (fun z => P (u (L z), v (L z))) (P.comp (U.prod V)) x :=
    P.hasFDerivAt.comp x (((hu (L x)).hasFDerivAt.comp x L.hasFDerivAt).prodMk
      ((hv (L x)).hasFDerivAt.comp x L.hasFDerivAt))
  rw [hd.fderiv] at hi
  have hh : LinearMap.ker U.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have hw' : V w = 0 := common_kernel h (L x) (w := L w) hw
    apply hi
    rw [map_zero]
    change P (U w,V w) = 0
    rw [show U w = 0 from hw,hw']
    exact map_zero P
  exact LinearMap.ker_ne_bot_of_finrank_lt
    (by rw [Module.finrank_fin_fun,Module.finrank_fin_fun]; omega) hh

def merge (hq : 0 < q) : R q × R q →L[ℝ] R (q+1) :=
  ContinuousLinearMap.pi fun i => Fin.cases
    ((coordProj ⟨0,hq⟩).comp (ContinuousLinearMap.snd ℝ (R q) (R q)))
    (fun j => (coordProj j).comp (ContinuousLinearMap.fst ℝ (R q) (R q))) i

lemma merge_error (hq : 0 < q) {u v : R q} {x : R (q+1)}
    (hu : ‖u - (fun i : Fin q => x i.succ)‖ < 1/4) (hv : ‖v - (fun _ => x 0)‖ < 1/4) :
    ‖merge hq (u,v) - x‖ < 1/4 := by
  apply (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/4)).mpr
  intro i
  cases i using Fin.cases with
  | zero => exact (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/4)).mp hv ⟨0,hq⟩
  | succ i => exact (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/4)).mp hu i

lemma obstruction (hn : q < n) (hq : 0 < q) :
    ∃ (f g : R n → R q) (K : Set (R n)), Continuous f ∧ Continuous g ∧ IsCompact K ∧
      ∀ u v : R n → R q, Differentiable ℝ u → Differentiable ℝ v →
      EqualMetric (n := n) u v →
      ¬ (∀ x ∈ K, ‖u x - f x‖ < 1/4 ∧ ‖v x - g x‖ < 1/4) := by
  let p : R n →L[ℝ] R (q+1) := ContinuousLinearMap.pi fun i => coordProj (Fin.castLE hn i)
  have hs : Function.Surjective p := (Fin.castLE_injective hn).surjective_comp_right
  obtain ⟨L,hL⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let f (z : R n) (i : Fin q) := p z i.succ
  let g (z : R n) (_ : Fin q) := p z 0
  refine ⟨f,g,L '' closedBall 0 1,continuous_pi fun i => (continuous_apply i.succ).comp p.continuous,
    continuous_pi fun _ => (continuous_apply 0).comp p.continuous,
    (isCompact_closedBall _ _).image L.continuous,?_⟩
  intro u v hu hv h hbad
  let H (x : R (q+1)) := merge hq (u (L x),v (L x))
  have hd : Differentiable ℝ H :=
    (merge hq).differentiable.comp ((hu.comp L.differentiable).prodMk (hv.comp L.differentiable))
  have he : ∀ x, ‖x‖ ≤ 1 → ‖H x - x‖ < 1/4 := by
    intro x hx
    have hi : p (L x) = x := DFunLike.congr_fun hL x
    obtain ⟨ha,hb⟩ := hbad _ (mem_image_of_mem L (show x ∈ closedBall 0 1 by simpa using hx))
    unfold f at ha
    unfold g at hb
    rw [hi] at ha hb
    exact merge_error hq ha hb
  obtain ⟨x,hx⟩ := derivative_detects hd he
  exact merge_singular h hu hv L (merge hq) x hx

end Gromov.EqualMetrics.Folding
end
