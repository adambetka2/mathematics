import MixedDecomposition.Classification

open Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring
open Wave3.Mixed Wave3.Mixed.Adjoint

example (n a b : ℕ) (hn : 0 < n) :
    (∃ (O : Set (Space n)) (_ : IsOpen O) (p : O)
      (w : Fin a → O → ℝ) (z : Fin (a+b) → O → ℝ),
      (∀ i, Smooth p (w i)) ∧ (∀ r, Smooth p (z r)) ∧
      (∀ i x, 0 < w i x) ∧
      ∃ R : Vars a (a+b) → List (ChartTerm p (SymSlotP n 2)),
        ∀ h : SymSlotP n 2 → O → ℝ, (∀ t, Smooth p (h t)) → ∀ x t,
          linear p (assign a b) w z (fun s => evalRow p (R s) h) x (repT t 0) (repT t 1) = h t x)
    ↔ n * (n+1) / 2 < 2*a+b := by
  simpa only [Admits,Inverse,true_implies,slots_eq,Gromov.slots] using
    differential_threshold n a b hn True

example (n a b : ℕ) (hn : 0 < n) :
    (∃ (O : Set (Space n)) (_ : IsOpen O) (p : O)
      (w : Fin a → O → ℝ) (z : Fin (a+b) → O → ℝ),
      (∀ i, Smooth p (w i)) ∧ (∀ r, Smooth p (z r)) ∧ Inverse p (assign a b) w z)
    ↔ n * (n+1) / 2 < 2*a+b := by
  simpa only [Admits,false_implies,true_and,slots_eq,Gromov.slots] using
    differential_threshold n a b hn False

#print axioms Wave3.Mixed.Adjoint.differential_threshold
#print axioms Wave3.Mixed.Adjoint.sufficient
#print axioms Wave3.Mixed.Adjoint.eliminate
#print axioms Wave3.Mixed.Adjoint.kernel_at_rank
#print axioms Wave3.Mixed.Adjoint.formal_metrics
#print axioms Wave3.Mixed.Adjoint.mixed_interior
