module

public import gromov.curved.uniform_geometry

@[expose] public section

/-! The differential polynomial realization on a smooth map in a chart. Target letters follow the full chain rule. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

open Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {O : Set (R n)} {F W : R n → R q} {m : R q → Mat q} {g : R n → Mat n} {o : O}


variable (hm : Metric m) (hO : IsOpen O) (o : O) (hf : OnPatch O F)
open MvPolynomial

def symbolAt (hm : Metric m) (hO : IsOpen O) (o : O) (hf : OnPatch O F) :
    Address n q → Fn o
  | .inl t => functions hO o (underlying (fields hO o hf)) (fun r => (fields hO o hf r).property) t
  | .inr (g,a) => ⟨fun x => atTarget m g a (F x.val),restrict_smooth hO o
      (f := atTarget m g a ∘ F) fun x => (target_smooth hm g a).contDiffAt.comp _ (hf x)⟩

lemma symbol_u (r : Fin q) (i : Fin n) (x : O) :
    (symbolAt hm hO o hf (.inl (r,unitMI i))).val x = D i F x.val r :=
  (lift_first hO (fields hO o hf r).property i x).trans (partial_eq hO o x hf i r)

lemma deriv_letter (i : Fin n) (t : Address n q) :
    RealChart.differentiate hO o i (symbolAt hm hO o hf t) = aeval (symbolAt hm hO o hf) (rise q i t) := by
  apply Subtype.ext
  funext x
  rcases t with ⟨r,a⟩|⟨g,a⟩
  · rw [rise,coord,aeval_X]
    exact (lift_regular (fields hO o hf r).property hO).deriv i a x
  rw [rise,map_sum]
  change partialD o i (fun y => (atTarget m g a ∘ F) y.val) x = (smoothRing o).val _ x
  rw [map_sum,Finset.sum_apply,partialD,(restrict_germ hO o x (atTarget m g a ∘ F)).fderiv_eq,
    fderiv_comp _ ((target_smooth hm g a).differentiable (by simp) _)
      ((hf x).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,target_deriv hm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul,gamma,U,coord,aeval_X,aeval_X]
  exact congrArg (atTarget m g (a + unitMI r) (F x.val) * ·) (symbol_u hm hO o hf r i x).symm

def instanceModel (hm : Metric m) (hO : IsOpen O) (o : O) (hf : OnPatch O F) :
    Model n q (Fn o) where
  base := Universal.Expr.fieldModel hO (fields hO o hf)
  read := aeval (symbolAt hm hO o hf)
  rule := by
    intro i f
    change RealChart.differentiate hO o i _ = _
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f t ih =>
      have he : total q i (X t) = rise q i t := mkDerivation_X _ _ _
      simp only [map_mul,Derivation.leibniz,smul_eq_mul,ih,aeval_X,map_add,he,
        deriv_letter hm hO o hf]

lemma reads_U (i : Fin n) (r : Fin q) (x : O) :
    ((instanceModel hm hO o hf).read (U r i)).val x = D i F x.val r := by
  simp only [instanceModel,U,coord,aeval_X,symbol_u]

lemma reads_H (i j : Fin n) (r : Fin q) (x : O) :
    ((instanceModel hm hO o hf).read (H r i j)).val x =
      Minor.along (kappa m) F x.val (.inr (Sym2.mk i j)) r := by
  have he : Minor.along (kappa m) F x.val (.inr (Sym2.mk i j)) = _ := second_row hm hO hf x i j
  rw [he,Pi.add_apply,H,map_add]
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · simp only [instanceModel,coord,aeval_X,add_comm (unitMI i)]
    let z := fields hO o hf r
    have hz : (fun y : O => lift o z.val y (unitMI j)) = fun y : O => D j F y.val r :=
      funext fun y => symbol_u hm hO o hf r j y
    refine Eq.trans ((lift_regular z.property hO).deriv i (unitMI j) x).symm ?_
    change partialD o i (fun y : O => lift o z.val y (unitMI j)) x = _
    rw [hz]
    exact partial_eq hO o x (D_smooth hf j) i r
  · rw [Γ,map_sum,← expanded]
    change (smoothRing o).val _ x = _
    rw [map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum,map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul]
    refine congrArg₂ (fun x y : ℝ => x * y) (congrArg₂ (fun x y : ℝ => x * y) ?_ (reads_U hm hO o hf i a x))
      (reads_U hm hO o hf j b x)
    simp only [instanceModel,gamma,aeval_X,symbolAt,target_zero hm]
    rfl

end Gromov.Curved.Conormal.Ambient
end
