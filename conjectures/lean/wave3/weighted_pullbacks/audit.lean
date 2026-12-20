import wave3.weighted_pullbacks.smooth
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
#print axioms grouped
#print axioms Wave3.Pullbacks.gromov75
