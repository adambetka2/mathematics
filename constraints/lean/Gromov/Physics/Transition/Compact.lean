module

public import Gromov.Physics.Transition.Output

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Scaling Shrinking Filter

def V (v : CcInfB EuclVec) (x : Vec 3) := ofE3 (v.1 x)

theorem V_smooth (v : CcInfB EuclVec) : ContDiff ℝ ∞ (V v) :=
  ofE3.contDiff.comp (CcInfB.contDiff v)

lemma adj_off (K : Tensor) (n : CcInfB ℝ) (v : CcInfB EuclVec) {x : Vec 3}
    (hx : x ∉ Shrinking.support n v) : adjField K n.1 (V v) x = 0 := by
  have he : input n v =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem ((support_compact n v).isClosed.isOpen_compl.mem_nhds hx) (input_off n v)
  have hn : n.1 =ᶠ[𝓝 x] 0 := he.mono fun _ hy => congrFun hy (Sum.inl ())
  have hv : V v =ᶠ[𝓝 x] 0 := he.mono fun _ hy => funext fun i => congrFun hy (Sum.inr i)
  have hd (b : Fin 3) : pderiv b n.1 =ᶠ[𝓝 x] 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hn] with y hy
    exact (pderiv_congr b hy).trans (pderiv_const b 0 y)
  have hh (a b : Fin 3) : pderiv a (pderiv b n.1) x = 0 :=
    (pderiv_congr a (hd b)).trans (pderiv_const a 0 x)
  have hy (a b : Fin 3) : pderiv a (fun y => V v y b) x = 0 :=
    (pderiv_congr a (hv.mono fun _ h => congrFun h b)).trans (pderiv_const a 0 x)
  funext e
  rcases e with p|p <;>
    simp [adjField,einsteinFlat,adjEinsteinH,adjEinsteinK,ScalarCurvature.adjScalar,
      laplacian,hessian,lieDerivMat,divCovec,divYK,lieDerivMetric,covDerivVec,hy,
      hh,fun b => (hd b).self_of_nhds,hn.self_of_nhds,hv.self_of_nhds]

theorem adj_compact (K : Tensor) (n : CcInfB ℝ) (v : CcInfB EuclVec) :
    HasCompactSupport (adjField K n.1 (V v)) ∧ tsupport (adjField K n.1 (V v)) ⊆ unitBall := by
  have he : tsupport (adjField K n.1 (V v)) ⊆ Shrinking.support n v := by
    refine closure_minimal (fun x hx => ?_) (support_compact n v).isClosed
    by_contra hn
    exact hx (adj_off K n v hn)
  exact ⟨(support_compact n v).of_isClosed_subset (isClosed_tsupport _) he,
    he.trans (support_subset n v)⟩

lemma swap_symm (A B : SMat 3) (ha : IsSymm A) :
    ∑ i, ∑ j, A i j * B i j =
      ∑ i, ∑ j, (Sym2Tensor.symPartCLM B).val i j * A i j := by
  rw [← Obstruction.sym_pair (⟨A,ha⟩ : Sym2Tensor) B,real_inner_comm,Sym2Tensor.inner_def]

theorem dot_adj {K : Tensor} (hs : ∀ x, IsSymm (K x)) (n : CcInfB ℝ) (v : CcInfB EuclVec)
    (ρ : CcInfB ℝ) (j : CcInfB EuclVec) (p : P) (x : Vec 3) :
    (∑ e, adjField K n.1 (V v) x e * out ρ j (p,x) e) =
      (∑ i, ∑ b, (result .inl ρ j (p,x)).val i b * adjEinsteinH flatMetric K n.1 (V v) x i b)
      + (∑ i, ∑ b, (result .inr ρ j (p,x)).val i b * adjEinsteinK flatMetric K n.1 (V v) x i b) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact congrArg₂ (· + ·)
    (swap_symm _ _ (adjEinsteinH_symm (flatMetric_isMetric.atPt x)
      (Eventually.of_forall hs) (CcInfB.contDiff n).contDiffAt))
    (swap_symm _ _ (adjEinsteinK_symm (flatMetric_isMetric.atPt x) (hs x)))

end Gromov.Physics.Transition
