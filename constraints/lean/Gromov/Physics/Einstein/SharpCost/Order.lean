module

public import Gromov.Physics.Einstein.Inverse

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Gromov.Physics.Einstein.SharpCost
open Gromov.Physics

variable {n : ℕ} {ι κ : Type*}

def FirstOnMetric (P : DiffOp2 n (EAdjIdx n) ι) : Prop :=
  ∀ i j x u p, P.c2 i j x u (.inl p) = 0

theorem source_metric_c1 (g K : Vec n → SMat n) (k i : Fin n) (x : Vec n)
    (u : KIDIdx n) (p : Fin n × Fin n) :
    (kidSourceOp g K k).c1 i x u (.inl p) = 0 := by
  rcases u with _ | _ | _ | u <;> rfl

theorem curvature_order (g K : Vec n → SMat n) (m k : Fin n) :
    FirstOnMetric (kidCurvOp g K m k) := by
  intro i j x u p
  simp [kidCurvOp, DiffOp2.add, DiffOp2.sub, DiffOp2.neg, DiffOp2.pderivLeft,
    DiffOp2.leftMul, kidSourceOp_c2_zero]
  change (if i = m then (kidSourceOp g K k).c1 j x u (.inl p) else 0) +
    -(if i = k then (kidSourceOp g K m).c1 j x u (.inl p) else 0) = 0
  simp [source_metric_c1]

theorem FirstOnMetric.weight [Fintype ι] {P : DiffOp2 n (EAdjIdx n) ι}
    (h : FirstOnMetric P) (A : Vec n → Matrix κ ι ℝ) :
    FirstOnMetric (DiffOp2.leftMul A P) := by
  intro i j x u p
  simp [DiffOp2.leftMul, Matrix.mul_apply, h i j x]

theorem FirstOnMetric.sum {σ : Type*} (s : Finset σ) {P : σ → DiffOp2 n (EAdjIdx n) ι}
    (h : ∀ a, FirstOnMetric (P a)) : FirstOnMetric (DiffOp2.sumFinset s P) := by
  intro i j x u p
  exact Finset.sum_eq_zero fun a _ => h a i j x u p

theorem gram_order (g K : Vec n → SMat n) : FirstOnMetric (kidGramOp g K) :=
  FirstOnMetric.sum _ fun m => FirstOnMetric.sum _ fun k => (curvature_order g K m k).weight _

theorem inverse_order (g K : Vec n → SMat n) : FirstOnMetric (einsteinLeftInv g K) :=
  (gram_order g K).weight _

theorem FirstOnMetric.transpose [Fintype ι] {P : DiffOp2 n (EAdjIdx n) ι}
    (h : FirstOnMetric P) (u : Vec n → ι → ℝ) (x : Vec n) (p : Fin n × Fin n) :
    P.adj.apply u x (.inl p) =
      ∑ a, (P.adj.c0 x (.inl p) a * u x a +
        ∑ i, P.adj.c1 i x (.inl p) a * pderiv i (fun y => u y a) x) := by
  unfold DiffOp2.apply
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz (i j : Fin n) : P.adj.c2 i j x (.inl p) a = 0 := h j i x a p
  simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]

theorem inverse_transpose_metric (g K : Vec n → SMat n)
    (u : Vec n → ENYIdx n → ℝ) (x : Vec n) (p : Fin n × Fin n) :
    let P := (einsteinLeftInv g K).adj
    P.apply u x (.inl p) =
      ∑ a, (P.c0 x (.inl p) a * u x a +
        ∑ i, P.c1 i x (.inl p) a * pderiv i (fun y => u y a) x) :=
  (inverse_order g K).transpose u x p

end Gromov.Physics.Einstein.SharpCost
