import mixed_decomposition.proof
import mixed_decomposition.sufficiency
open Wave3.Mixed Wave3.Pullbacks Gromov.Jets.RealChart HigherOrderPDE

example (a b : ℕ) (i : Fin a) : assign a b (Fin.castAdd b i) = some i := by
  simp [assign]
example (a b : ℕ) (j : Fin b) : assign a b (Fin.natAdd a j) = none := by
  simp [assign]
example (n a b : ℕ) (hn : 0 < n) (he : 2*a+b = (n+2-1).choose 2)
    (O : Set (Space n)) (ho : IsOpen O) (p : O)
    (w : Fin a → O → ℝ) (z : Fin (a+b) → O → ℝ)
    (hw : ∀ i, Smooth p (w i)) (hz : ∀ r, Smooth p (z r)) :
    ¬ Inverse p (assign a b) w z := by
  intro hi
  exact (gromov58 n a b hn O ho p w z hw hz hi).ne he.symm

#check @Wave3.Mixed.gromov58_inverse_dim2_a2_b0
#check @Wave3.Mixed.gromov58_inverse_dim2_a1_b2
#check @Wave3.Mixed.gromov58_inverse_dim2_a0_b4
#check @Wave3.Mixed.gromov58_iff_dim2
#check @Wave3.Mixed.gromov58_exact_nonlinear_a_ge_s
#check @Wave3.Mixed.gromov58_zero_order_a_ge_s
#check @Wave3.Mixed.gromov58_inverse_s_minus_one
#check @Wave3.Mixed.gromov58_nonlinear_equality_dim2_warped

#print axioms Wave3.Mixed.count
#print axioms Wave3.Mixed.smooth_count
#print axioms Wave3.Mixed.first_variation
#print axioms Wave3.Mixed.gromov58
#print axioms Wave3.Mixed.gromov58_inverse_dim2_a2_b0
#print axioms Wave3.Mixed.gromov58_inverse_dim2_a1_b2
#print axioms Wave3.Mixed.gromov58_inverse_dim2_a0_b4
#print axioms Wave3.Mixed.gromov58_iff_dim2
#print axioms Wave3.Mixed.gromov58_exact_nonlinear_a_ge_s
#print axioms Wave3.Mixed.gromov58_zero_order_a_ge_s
#print axioms Wave3.Mixed.gromov58_inverse_s_minus_one
#print axioms Wave3.Mixed.gromov58_nonlinear_equality_dim2_warped
