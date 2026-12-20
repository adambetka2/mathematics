import wave3.jet_dimension.smooth
open Wave3.JetDimension Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.HigherIsometric
example (n q k : ℕ) (O : Set (Space n)) (hO : IsOpen O) (p x : O)
    (hk : (q+1)*n*2 < k)
    (hi : (interior (Set.range (fun X : {X : Fin q → O → ℝ // ∀ r, Smooth p (X r)} =>
      actual p x k X.val))).Nonempty) :
    (n+2-1).choose 2 + (n+4-1).choose 4 ≤ q := smooth_bound hO p x hk hi

example : Dense (Set.range (observe (n := 2) (q := 7) 33))ᶜ :=
  dense_missing (by decide) (by decide)
#print axioms Wave3.JetDimension.gromov74
#print axioms Wave3.JetDimension.smooth_bound
