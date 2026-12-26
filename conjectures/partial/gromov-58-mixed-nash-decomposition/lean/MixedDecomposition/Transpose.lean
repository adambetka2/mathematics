module

public import MixedDecomposition.Response

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Gromov.Universal MvPolynomial

variable {S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n d S)

lemma adj_square (s : SymSlot n) (y : S) (u : Direction n) :
    P.adj s y (squareRow d u) = P.ev (C (quad u s)) * y := by
  simp [squareRow,Realization.adj_value]

lemma adj_flow (s : SymSlot n) (y : S) (r : Fin d) (u : Direction n) :
    P.adj s y (flowRow r u) =
      P.ev (X (r,0)) * (P.ev (C (u s.out.2)) * P.D s.out.1 (-y) +
        P.ev (C (u s.out.1)) * P.D s.out.2 (-y)) := by
  have hc (i : Fin n) (x : ℝ) : P.D i (P.ev (C x) * y) = P.ev (C x) * P.D i y := by
    rw [Derivation.leibniz,P.chain]
    simp
  have ht (i : Fin n) :
      P.adj s y (∑ t : SymSlot n, (C (link i u t) : RingX n d) •
        Universal.next d i (Finsupp.single (t,0) (X (r,0)))) =
        P.ev (X (r,0)) * (P.ev (C (link i u s)) * P.D i (-y)) := by
    rw [map_sum,Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · rw [Realization.adj_scale,Realization.adj_next,Realization.adj_single]
      simp only [↓reduceIte,Realization.signed_zero,hc,map_neg,mul_neg]
    · intro t _ hne
      simp [Realization.adj_scale,Realization.adj_next,Realization.adj_single,hne]
  rw [flowRow,map_sum]
  simp only [ht,← Finset.mul_sum]
  congr 1
  simp [link,apply_ite C,apply_ite P.ev,add_mul,Finset.sum_add_distrib,ite_mul]
  exact add_comm _ _

lemma adj_bare (s : SymSlot n) (y : S) (r : Fin d) :
    P.adj s y (bareRow n r) =
      P.ev (Universal.U r s.out.1) * P.D s.out.2 (-(P.ev (C (1/2 : ℝ)) * y)) +
      P.ev (Universal.U r s.out.2) * P.D s.out.1 (-(P.ev (C (1/2 : ℝ)) * y)) := by
  rw [bareRow,Realization.adj_scale,Realization.adj_F,Realization.metric_single]

def rescale (P : Realization n (a+b) S) (Y : Vars a (a+b) → S) : Vars a (a+b) → S :=
  Sum.elim (fun i => Y (.inl i))
    (Fin.addCases (fun i => -Y (.inr (Fin.castAdd b i)))
      (fun j => -(P.ev (C (1/2 : ℝ)) * Y (.inr (Fin.natAdd a j)))))

variable {O : Set (Space n)} {p : O} (hO : IsOpen O)
    (X : Fin (a+b) → O → ℝ) (hX : ∀ i, Smooth p (X i))

lemma rescale_ordinary {Y : Input p → Vars a (a+b) → Fn p}
    (hY : ∀ r, Ordinary hO (fun g => Y g r)) (r : Vars a (a+b)) :
    Ordinary hO (fun g => rescale (model hO X hX) (Y g) r) := by
  rcases r with i|r
  · exact hY (.inl i)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [rescale,Sum.elim_inr,Fin.addCases_left]
      simpa only [Ordinary.negmul] using (hY (.inr (Fin.castAdd b i))).multiply (-1)
    · simp only [rescale,Sum.elim_inr,Fin.addCases_right]
      simpa only [Ordinary.negmul] using
        ((hY (.inr (Fin.natAdd a j))).multiply
          ((model hO X hX).ev (C (1/2 : ℝ)))).multiply (-1)

end Wave3.Mixed.Adjoint
end
