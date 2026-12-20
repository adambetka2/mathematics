module

public import gromov.curved.symbol_pair.action
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Twelve explicit linear combinations suffice over every characteristic-zero field. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Quadratic
variable {K : Type} [Field K] [CharZero K] {z : Value K}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sparse_test (h : unseen (sparse K) z) : z = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  have h0 := h₀ 0
  have h1 := h₀ 1
  have h2 := h₀ 2
  have h3 := h₁ 0 2
  have h4 := h₂ 0 1 2
  have h5 := h₂ 0 0 2
  have h6 := h₂ 0 2 2
  have h7 := h₃ 0 0 1 2
  have h8 := h₃ 0 1 1 2
  have h9 := h₃ 0 1 2 2
  have h10 := h₃ 0 0 0 2
  have h11 := h₃ 0 2 2 2
  simp [observe,action,term,twist,fstCol,sndCol,left,right,sparse] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have c00 : z (0,false) = 0 := by
    linear_combination h7
  have c01 : z (0,true) = 0 := by
    linear_combination h8
  have c10 : z (1,false) = 0 := by
    linear_combination -(1/3) * h10
  have c11 : z (1,true) = 0 := by
    linear_combination h0 - h7
  have c20 : z (2,false) = 0 := by
    linear_combination -h3 + h4 + (2) * h8
  have c21 : z (2,true) = 0 := by
    linear_combination -(2) * h2 - h6 + (3) * h9
  have c30 : z (3,false) = 0 := by
    linear_combination h0 - h5 - (3) * h7
  have c31 : z (3,true) = 0 := by
    linear_combination h1 + h3 - h4 - (2) * h8
  have c40 : z (4,false) = 0 := by
    linear_combination h9
  have c41 : z (4,true) = 0 := by
    linear_combination (1/3) * h11
  have c50 : z (5,false) = 0 := by
    linear_combination -h4 - h8
  have c51 : z (5,true) = 0 := by
    linear_combination h2 - h9
  funext u
  rcases u with ⟨i,j⟩
  fin_cases i <;> cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    c00,c01,c10,c11,c20,c21,c30,c31,c40,c41,c50,c51]

end Gromov.Curved.Conormal.SymbolPair
end
