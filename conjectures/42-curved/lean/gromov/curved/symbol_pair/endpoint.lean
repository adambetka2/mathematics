module

public import gromov.curved.symbol_pair.words

@[expose] public section

/-! Exact elimination for twelve coordinates in the two-generator calculation, at infinity. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Quadratic
open Gromov.Curved.Conormal.Pencil (plane)
variable {K : Type} [Field K] [CharZero K] {z : Value K}

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem endpoint (h : Hidden (plane 0 1) z) : z = 0 := by
  have e0 := h [] 0
  have e1 := h [] 1
  have e2 := h [] 2
  have e3 := h [0] 2
  have e4 := h [0,0] 2
  have e5 := h [0,1] 2
  have e6 := h [0,2] 2
  have e7 := h [0,2,2] 2
  have e8 := h [0,2,2,0] 2
  have e9 := h [0,2,2,1] 2
  have e10 := h [0,2,2,2] 2
  have e11 := h [0,2,2,2,1] 2
  simp [observe,fstCol,sndCol] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  simp [strip,action,term,twist,left,right,plane] at e3 e4 e5 e6 e7 e8 e9 e10 e11
  simp only [tailValue] at e3 e4 e5 e6 e7 e8 e9 e10 e11
  simp [strip,action,term,twist,left,right,plane] at e4 e5 e6 e7 e8 e9 e10 e11
  simp only [tailValue] at e4 e5 e6 e7 e8 e9 e10 e11
  simp [strip,action,term,twist,left,right,plane] at e7 e8 e9 e10 e11
  simp only [tailValue] at e7 e8 e9 e10 e11
  simp [strip,action,term,twist,left,right,plane] at e8 e9 e10 e11
  simp only [tailValue] at e8 e9 e10 e11
  simp [strip,action,term,twist,left,right,plane] at e11
  simp only [tailValue] at e11
  simp only [iter] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have c01 : z (0,true) = 0 := by
    linear_combination e4
  have c00 : z (0,false) = 0 := by
    linear_combination (2/3) * e0 + (1/3) * e5
  have c11 : z (1,true) = 0 := by
    simp only [c00] at e0
    linear_combination e0
  have c50 : z (5,false) = 0 := by
    linear_combination (1/8) * e10
  have c21 : z (2,true) = 0 := by
    linear_combination -(3/4) * e3 + (1/8) * e8
  have c10 : z (1,false) = 0 := by
    simp only [c21] at e3
    linear_combination -e3
  have c41 : z (4,true) = 0 := by
    linear_combination -(1/2) * e1 + (1/4) * e6 + (1/4) * e9
  have c20 : z (2,false) = 0 := by
    simp only [c41] at e1 e6
    linear_combination (1/3) * e1 + (1/3) * e6
  have c31 : z (3,true) = 0 := by
    simp only [c20] at e1
    linear_combination e1
  have c40 : z (4,false) = 0 := by
    linear_combination (1/2) * e2 - (1/16) * e11
  have c51 : z (5,true) = 0 := by
    simp only [c40] at e2
    linear_combination e2
  have c30 : z (3,false) = 0 := by
    simp only [c40,c51] at e7
    linear_combination (1/3) * e7
  funext u
  rcases u with ⟨i,j⟩
  fin_cases i <;> cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    c01,c00,c11,c50,c21,c10,c41,c20,c31,c40,c51,c30]

end Gromov.Curved.Conormal.SymbolPair
end
