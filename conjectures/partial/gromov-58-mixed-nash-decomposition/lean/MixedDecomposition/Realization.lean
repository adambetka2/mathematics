module

public import MixedDecomposition.Transpose
public import MixedDecomposition.Sufficiency

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Gromov.Universal MvPolynomial
variable {O : Set (Space n)} {p : O} (hO : IsOpen O)
    (X : Fin (a+b) → O → ℝ) (hX : ∀ i, Smooth p (X i)) (U : Fin a → Direction n)

def plane (hO : IsOpen O) (p : O) (u : Direction n) : Fn p :=
  ∑ i, u i • (⟨fun x : O => x.val i,smooth_coord hO p i⟩ : Fn p)

lemma plane_diff (p : O) (u : Direction n) (i : Fin n) (x : O) :
    partialD p i (plane hO p u).val x = u i := by
  change (smoothRing p).val (differentiate hO p i (plane hO p u)) x = _
  rw [plane,map_sum,map_sum,Finset.sum_apply]
  have he (j : Fin n) :
      (smoothRing p).val (differentiate hO p i
        (u j • (⟨fun x : O => x.val j,smooth_coord hO p j⟩ : Fn p))) x =
          u j * (if i = j then 1 else 0) := by
    rw [← partialD_coord hO p j i x]
    exact partialD_const_mul hO p i (u j) (smooth_coord hO p j) x
  simp only [he]
  simp

def weights (a b : ℕ) (X : Fin (a+b) → O → ℝ) (i : Fin a) := X (Fin.castAdd b i)

def potentials (hO : IsOpen O) (p : O) (U : Fin a → Direction n)
    (X : Fin (a+b) → O → ℝ) : Fin (a+b) → O → ℝ :=
  Fin.addCases (fun i => (plane hO p (U i)).val) (fun j => X (Fin.natAdd a j))

include hX in
lemma regular (r : Fin (a+b)) : Smooth p (potentials hO p U X r) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) r
  · rw [potentials,Fin.addCases_left]
    exact (plane hO p (U i)).property
  · rw [potentials,Fin.addCases_right]
    exact hX _

lemma model_const (r : ℝ) (x : O) : ((model hO X hX).ev (C r)).val x = r := by
  rw [model_eval,evaluate,aeval_C]
  rfl

lemma model_value (r : Fin (a+b)) (x : O) : ((model hO X hX).ev (MvPolynomial.X (r,0))).val x =
    X r x := by
  rw [model_eval,evaluate,aeval_X]
  exact lift_zero (hX r) hO x

lemma read_partial (i : Fin n) (y : Fn p) (x : O) :
    ((model hO X hX).D i y).val x = partialD p i y.val x := rfl

lemma read_metric (s : SymSlot n) (x : O) (Y : Vars a (a+b) → Fn p) :
    (response (model hO X hX) (equation U b) s Y).val x =
    linear p (assign a b) (weights a b X) (potentials hO p U X)
      (fun r => (rescale (model hO X hX) Y r).val) x s.out.1 s.out.2 := by
  let P := model hO X hX
  change (smoothRing p).val (∑ r, P.adj s (Y r) (equation U b r)) x = _
  rw [map_sum,Finset.sum_apply,Fintype.sum_sum_type,Fin.sum_univ_add,
    linear,Fin.sum_univ_add,← add_assoc,← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [equation,Sum.elim_inl,Sum.elim_inr,Fin.addCases_left,adj_square,adj_flow,
      weights,potentials,assign,weight,change,rescale,plane_diff]
    simp only [P,show ∀ f : Fn p, (smoothRing p).val f = f.val from fun _ => rfl,
      Subalgebra.coe_mul,Subalgebra.coe_add,Pi.mul_apply,Pi.add_apply,model_const,
      model_value,read_partial,quad]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    simp only [equation,Sum.elim_inr,Fin.addCases_right,adj_bare,
      potentials,assign,weight,change,rescale]
    simp only [P,show ∀ f : Fn p, (smoothRing p).val f = f.val from fun _ => rfl,
      Subalgebra.coe_mul,Subalgebra.coe_add,Pi.mul_apply,Pi.add_apply,model_U,read_partial]
    ring

end Wave3.Mixed.Adjoint
end
