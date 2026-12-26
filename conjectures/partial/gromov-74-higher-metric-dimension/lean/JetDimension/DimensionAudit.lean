import JetDimension.SecondOrder

open Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.HigherIsometric
open Wave3.JetDimension Wave3.JetDimension.Graded

example (n m q k : ℕ) (hn : 0 < n) (hm : 0 < m) (hk : (q+1)*n*m < k)
    (O : Set (Space n)) (hO : IsOpen O) (p x : O) :
    (interior (Set.range (fun f : {f : Fin q → O → ℝ // ∀ r, Smooth p (f r)} =>
      fromMap (components (m := m)) p x k f.val))).Nonempty ↔
      ∑ j : Fin m, (n+2*(j.val+1)-1).choose (2*(j.val+1)) ≤ q :=
  ((higher_threshold n m q hn hm O hO p x k).2 hk).1

example (n q k : ℕ) (hn : 0 < n) (hk : (q+1)*n*2 < k)
    (O : Set (Space n)) (hO : IsOpen O) (p x : O) :
    (interior (Set.range (fun f : {f : Fin q → O → ℝ // ∀ r, Smooth p (f r)} =>
      actual p x k f.val))).Nonempty ↔ (n+2-1).choose 2 + (n+4-1).choose 4 ≤ q :=
  ((second_threshold n q hn O hO p x k).2 hk).1

example (n k : ℕ) (hn : 0 < n) (O : Set (Space n)) (hO : IsOpen O) (p x : O) :
    (interior (Set.range (fun f : SmoothInput p (qThreshold n) => actual p x k f.val))).Nonempty :=
  ((second_threshold n (qThreshold n) hn O hO p x k).1 le_rfl).1

#print axioms Wave3.JetDimension.Graded.second_threshold
#print axioms Wave3.JetDimension.Graded.higher_threshold
#print axioms Wave3.JetDimension.Graded.onto
#print axioms Wave3.JetDimension.Graded.formal_smooth
#print axioms Wave3.JetDimension.Graded.lower
