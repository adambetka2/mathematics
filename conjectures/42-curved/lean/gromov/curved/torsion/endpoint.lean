module

public import gromov.curved.torsion.net

@[expose] public section

/-! Exact elimination on the singular part of the three-parameter test. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Quadratic
open SymbolPair
variable {K : Type} [Field K] [CharZero K] {z : Value K}

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem endpoint (h : Hidden (net 0 1 0) z) : z = 0 := by
  have e0 := h [] 0
  have e1 := h [] 1
  have e2 := h [] 2
  have e3 := h [0] 2
  have e4 := h [0,0] 2
  have e5 := h [1,2] 1
  have e6 := h [2,1] 0
  have e7 := h [2,2] 0
  have e8 := h [0,1,1] 2
  have e9 := h [0,2,2] 2
  have e10 := h [1,0,2] 1
  have e11 := h [1,2,0] 1
  have e12 := h [1,2,1] 1
  have e13 := h [1,0,2,2] 1
  simp [observe,fstCol,sndCol] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  simp [strip,action,term,twist,left,right,net] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  simp only [tailValue] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  simp [strip,action,term,twist,left,right,net] at e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  simp only [tailValue] at e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  simp [strip,action,term,twist,left,right,net] at e8 e9 e10 e11 e12 e13
  simp only [tailValue] at e8 e9 e10 e11 e12 e13
  simp [strip,action,term,twist,left,right,net] at e13
  simp only [tailValue] at e13
  simp only [iter] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  have c11 : z (1,true) = 0 := by
    linear_combination e7 - (2) * e9
  have c00 : z (0,false) = 0 := by
    simp only [c11] at e0
    linear_combination e0
  have c01 : z (0,true) = 0 := by
    simp only [c11,c00] at e2 e3 e8
    linear_combination (1/4) * e2 - (1/4) * e3 + (1/4) * e8
  have c51 : z (5,true) = 0 := by
    simp only [c11,c00] at e1 e3 e7 e10 e13
    linear_combination (1/2) * e1 + (1/2) * e3 + (1/4) * e7 + (1/4) * e10 + (1/4) * e13
  have c40 : z (4,false) = 0 := by
    simp only [c51] at e2
    linear_combination e2
  have c21 : z (2,true) = 0 := by
    simp only [c11,c51,c40] at e5
    linear_combination -(1/2) * e5
  have c41 : z (4,true) = 0 := by
    simp only [c11,c01,c51,c21] at e12
    linear_combination -(1/4) * e12
  have c50 : z (5,false) = 0 := by
    simp only [c11,c01,c51,c40,c21,c41] at e6
    linear_combination -(1/2) * e6
  have c20 : z (2,false) = 0 := by
    simp only [c00,c51,c21,c50] at e1 e3
    linear_combination e1 + e3
  have c31 : z (3,true) = 0 := by
    simp only [c20] at e1
    linear_combination e1
  have c10 : z (1,false) = 0 := by
    simp only [c00,c51,c21,c50,c20,c31] at e11
    linear_combination -e11
  have c30 : z (3,false) = 0 := by
    simp only [c51,c21,c50,c20,c31,c10] at e4
    linear_combination -(1/2) * e4
  funext u
  rcases u with ⟨i,j⟩
  fin_cases i <;> cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    c11,c00,c01,c51,c40,c21,c41,c50,c20,c31,c10,c30]

end Gromov.Curved.Conormal.Torsion
end
