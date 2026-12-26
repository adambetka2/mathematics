import JetDimension.QuotientThreshold

open Gromov.Jets.RealChart Wave3.JetDimension.Graded
open scoped ContDiff

example (n m q k : ℕ) (hn : 0 < n) (hm : 0 < m) (hk : (q+1)*n*m < k)
    (O : Set (Space n)) (hO : IsOpen O) (p x : O) :
    (interior {y | ∃ f : Fin q → O → ℝ, (∀ r, Smooth p (f r)) ∧
      (∀ t : Labels n m, ContDiffAt ℝ ∞
        (fun u => normal (liftAll p f (retract p u)) t) x.val) ∧
      quotientOutput m k p x f = y}).Nonempty ↔
      ∑ j : Fin m, (n+2*(j.val+1)-1).choose (2*(j.val+1)) ≤ q := by
  have he : quotientImage m q k 0 p x = {y | ∃ f : Fin q → O → ℝ,
      (∀ r, Smooth p (f r)) ∧
      (∀ t : Labels n m, ContDiffAt ℝ ∞
        (fun u => normal (liftAll p f (retract p u)) t) x.val) ∧
      quotientOutput m k p x f = y} := by
    simp [quotientImage,independent_zero]
  rw [← he]
  exact ((quotient_threshold n m q hn hm O hO p x k).2 hk).1

example (n m k : ℕ) (hn : 0 < n) (hm : 0 < m) (O : Set (Space n))
    (hO : IsOpen O) (p x : O) :
    (interior (quotientImage m (count n m) k m p x)).Nonempty :=
  ((quotient_threshold n m _ hn hm O hO p x k).1 le_rfl).2

#print axioms Wave3.JetDimension.Graded.quotient_threshold
#print axioms Wave3.JetDimension.Graded.forced_rank
#print axioms Wave3.JetDimension.Graded.normal_interior
#print axioms Wave3.JetDimension.Graded.normal_lower
#print axioms Wave3.JetDimension.Graded.RawSame.recover
#print axioms Wave3.JetDimension.Graded.quotient_eq
