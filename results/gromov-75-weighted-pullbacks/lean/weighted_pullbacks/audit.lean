import weighted_pullbacks.smooth
import weighted_pullbacks.sufficiency
open Wave3.Pullbacks Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE

theorem grouped {n a k : ℕ} (q : Fin a → ℕ)
    (group : Fin (∑ i, q i) → Fin a)
    {O : Set (Space n)} (hO : IsOpen O) (p x : O)
    (hk : (a+(∑ i, q i)+1)*n*2 < k)
    (hi : (interior (Set.range (fun u : Wave3.Pullbacks.Fields p a × Wave3.Pullbacks.Fields p (∑ i, q i) =>
      actual (fun r => some (group r)) p x k (fun i y => u.1.val i y ^ 2) u.2.val))).Nonempty) :
    symDim n 2 ≤ ∑ i, (q i + 1) := by
  simpa [Finset.sum_add_distrib,add_comm] using
    square_bound (fun r => some (group r)) hO p x hk hi

#check @Wave3.Pullbacks.gromov75_observe_surjective
#check @Wave3.Pullbacks.gromov75_smooth_actual_surjective
#check @Wave3.Pullbacks.gromov75_squared_jet_nonempty_interior
#check @Wave3.Pullbacks.gromov75_positive_cone_squared_weights
#check @Wave3.Pullbacks.gromov75_conformally_flat_realization

#print axioms grouped
#print axioms Wave3.Pullbacks.gromov75
#print axioms Wave3.Pullbacks.gromov75_observe_surjective
#print axioms Wave3.Pullbacks.gromov75_smooth_actual_surjective
#print axioms Wave3.Pullbacks.gromov75_squared_jet_nonempty_interior
#print axioms Wave3.Pullbacks.gromov75_positive_cone_squared_weights
#print axioms Wave3.Pullbacks.gromov75_conformally_flat_realization
