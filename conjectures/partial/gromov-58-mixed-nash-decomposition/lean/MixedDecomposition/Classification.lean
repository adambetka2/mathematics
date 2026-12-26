module

public import MixedDecomposition.DifferentialInverse
public import MixedDecomposition.LocalData

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

lemma slots_eq (n : ℕ) : symDim n 2 = slots n := by
  rw [symDim,Nat.choose_two_right,slots,show n+2-1=n+1 by omega,Nat.add_sub_cancel,mul_comm]

theorem sufficient (hn : 0 < n) (hd : symDim n 2 < 2*a+b) (positive : Prop) :
    Admits n a b positive := by
  by_cases ha : symDim n 2 ≤ a
  · obtain ⟨w,z,hw,hs,hz,hi⟩ := gromov58_zero_order_a_ge_s (b := b) ha isOpen_univ
      (basePoint n)
    exact ⟨Whole n,isOpen_univ,basePoint n,w,z,hs,hz,fun _ => hw,hi⟩
  rw [slots_eq] at hd ha
  obtain ⟨U,hU⟩ := general_position ⟨0,hn⟩ a
  obtain ⟨D,Z,hZ,hD,he⟩ := eliminate hU (by omega) hd
  obtain ⟨O,hO,p,X,hX,hp,hx⟩ := local_data D hZ hD
  exact ⟨O,hO,p,weights a b X,potentials hO p U X,fun i => hX (Fin.castAdd b i),
    regular hO X hX U,fun _ => hp,inverse_of_relations hO X hX U he hx⟩

theorem differential_threshold : DifferentialThreshold := by
  intro n a b hn positive
  constructor
  · rintro ⟨O,hO,p,w,z,hw,hz,_,hi⟩
    exact gromov58 n a b hn O hO p w z hw hz hi
  · exact fun hd => sufficient hn hd positive

end Wave3.Mixed.Adjoint
end
