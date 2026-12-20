module

public import gromov.curved.symbol_pair.words

@[expose] public section

/-! Exact elimination for twelve coordinates in the two-generator calculation, at every finite parameter. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Quadratic
open Gromov.Curved.Conormal.Pencil (plane)
variable {K : Type} [Field K] [CharZero K] {z : Value K}

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem affine (r : K) (h : Hidden (plane 1 r) z) : z = 0 := by
  have e0 := h [] 0
  have e1 := h [] 1
  have e2 := h [] 2
  have e3 := h [0] 2
  have e4 := h [0,1] 2
  have e5 := h [0,2] 2
  have e6 := h [1,0] 1
  have e7 := h [0,1,0] 2
  have e8 := h [0,1,1] 2
  have e9 := h [0,2,1] 2
  have e10 := h [0,2,2] 2
  have e11 := h [1,0,0] 1
  have e12 := h [1,0,1] 1
  have e13 := h [1,0,2] 1
  have e14 := h [0,1,0,0] 2
  have e15 := h [0,1,0,1] 2
  have e16 := h [0,1,1,0] 2
  have e17 := h [0,1,1,1] 2
  have e18 := h [1,0,0,0] 1
  have e19 := h [1,0,0,1] 1
  have e20 := h [1,0,0,2] 1
  have e21 := h [1,0,2,0] 1
  simp [observe,fstCol,sndCol] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  simp [strip,action,term,twist,left,right,plane] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  simp only [tailValue] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  simp [strip,action,term,twist,left,right,plane] at e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  simp only [tailValue] at e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  simp [strip,action,term,twist,left,right,plane] at e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  simp only [tailValue] at e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  simp [strip,action,term,twist,left,right,plane] at e14 e15 e16 e17 e18 e19 e20 e21
  simp only [tailValue] at e14 e15 e16 e17 e18 e19 e20 e21
  simp only [iter] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  have c10 : z (1,false) = 0 := by
    linear_combination -(83/240) * r * e2 - (17/240) * r * e3 + (919/960) * r * e6 - (149/960) * e8 - (9/640) * r * e11 - (11/160) * e15 - (193/960) * e16 - (73/640) * r * e18
  have c30 : z (3,false) = 0 := by
    simp only [c10] at e6 e11 e18
    linear_combination -e6 - (3/2) * e11 - (1/2) * e18
  have c51 : z (5,true) = 0 := by
    simp only [c10,c30] at e3 e6 e11
    linear_combination -e3 + (3/2) * e6 + (1/2) * e11
  have c40 : z (4,false) = 0 := by
    simp only [c51] at e2
    linear_combination e2
  have c01 : z (0,true) = 0 := by
    simp only [c10,c30,c51,c40] at e3 e6 e9
    linear_combination (7/6) * e3 - (1/2) * e6 - (1/3) * r^2 * e3 - (1/6) * e9
  have c21 : z (2,true) = 0 := by
    simp only [c10,c30,c51,c40,c01] at e3 e10
    linear_combination -(4/3) * r * e3 - (1/3) * e10
  have c20 : z (2,false) = 0 := by
    linear_combination (49/376) * e1 - (789/188) * r * e0 + (1765/376) * r^2 * e1 + (315/188) * r^3 * e0 - (2075/564) * r * e4 + (101/376) * e13 + (479/376) * r * e12 - (113/188) * e21 + (49/376) * e20 - (425/564) * e17
  have c31 : z (3,true) = 0 := by
    simp only [c20] at e1
    linear_combination e1
  have c00 : z (0,false) = 0 := by
    simp only [c20,c31] at e0 e12 e14 e19
    linear_combination (19/22) * e0 - (5/2) * r^2 * e0 - (8/11) * e12 + e14 + (3/22) * e19
  have c11 : z (1,true) = 0 := by
    simp only [c00] at e0
    linear_combination e0
  have c50 : z (5,false) = 0 := by
    simp only [c20,c31,c00,c11] at e4 e7
    linear_combination e4 + e7
  have c41 : z (4,true) = 0 := by
    simp only [c20,c31,c00,c11,c50] at e4 e5
    linear_combination e5 + (1/2) * r * e4
  funext u
  rcases u with ⟨i,j⟩
  fin_cases i <;> cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    c10,c30,c51,c40,c01,c21,c20,c31,c00,c11,c50,c41]

end Gromov.Curved.Conormal.SymbolPair
end
