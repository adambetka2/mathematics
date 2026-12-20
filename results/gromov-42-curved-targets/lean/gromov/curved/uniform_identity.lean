module

public import gromov.curved.uniform_formula

@[expose] public section

/-! Identify the transposed operator with the metric variation, using the tangent moments and covariant Hessian. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

open Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {O : Set (R n)} {F W : R n → R q} {m : R q → Mat q} {g : R n → Mat n} {o : O}


variable (hm : Metric m) (hO : IsOpen O) (hf : OnPatch O F)
    {V : Fields o q} (hv : ∀ x : O, ∀ r, W x.val r = (V r).val x)

include hv in
lemma moment_eq (x : O) (i : Fin n) :
    (∑ r, (instanceModel hm hO o hf).read (U r i) * V r : Fn o).val x =
      Minor.moment F W i x.val := by
  change (smoothRing o).val _ x = _
  rw [map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg₂ (· * ·) (reads_U hm hO o hf i r x) (hv x r).symm

include hv in
lemma rate_eq (x : O) (i j : Fin n) :
    ((instanceModel hm hO o hf).base.D i
      (∑ r, (instanceModel hm hO o hf).read (U r j) * V r)).val x =
      fderiv ℝ (Minor.moment F W j) x.val (basisVector i) := by
  let v : Fn o := ∑ r, (instanceModel hm hO o hf).read (U r j) * V r
  have he : v.val = fun y : O => Minor.moment F W j y.val := funext fun y =>
    moment_eq hm hO hf hv y j
  change partialD o i v.val x = _
  rw [he,partialD,(restrict_germ hO o x (Minor.moment F W j)).fderiv_eq]
  rfl

include hv in
lemma hessian_eq (x : O) (i j : Fin n) :
    (∑ r, (instanceModel hm hO o hf).read (H r i j) * V r : Fn o).val x =
      dot (Minor.along (kappa m) F x.val (.inr (Sym2.mk i j))) (W x.val) := by
  change (smoothRing o).val _ x = _
  rw [map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg₂ (· * ·) (reads_H hm hO o hf i j r x) (hv x r).symm

include hv in
lemma op_eq (hw : OnPatch O W) (x : O) (i j : Fin n) :
    ((instanceModel hm hO o hf).op i j V).val x =
      change m F (raised m F W) x.val i j := by
  let P := instanceModel hm hO o hf
  let a := fun i j => P.base.D i (∑ r, P.read (U r j) * V r)
  let b := fun i j => ∑ r, P.read (H r i j) * V r
  have he : P.op i j V = (a i j + a j i) - (b i j + b j i) := by
    simp only [Model.op,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.sum_sub_distrib,
      add_mul,Finset.sum_add_distrib,a,b,map_sum]
  rw [Minor.via_moments hm hO hf hw,he]
  change ((a i j).val x + (a j i).val x) - ((b i j).val x + (b j i).val x) = _
  unfold a b P
  rw [rate_eq hm hO hf hv,rate_eq hm hO hf hv,hessian_eq hm hO hf hv,hessian_eq hm hO hf hv,
    Sym2.eq_swap]
  ring

lemma correct_output (x : O) (hg : OnPatch O g) (hs : SymmetricOn O g) (i j : Fin n) :
    (inputs hO o hg (Sym2.mk i j)).val x = g x.val i j := by
  let s := Sym2.mk i j
  change g x.val s.out.1 s.out.2 = _
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s) with ⟨e,d⟩ | ⟨e,d⟩
  · rw [e,d]
  · rw [e,d,hs _ x.property j i]

end Gromov.Curved.Conormal.Ambient
end
