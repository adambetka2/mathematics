module

public import gromov.curved.pencil.words

@[expose] public section

/-! Exact separation for the remaining projective point. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic
variable {K : Type} [Field K] [CharZero K] {z : State K}

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem endpoint (h : Silent (plane 0 1) z) : z = 0 := by
  have s10 := h.1 1 0
  have s20 := h.1 2 0
  have s30 := h.1 3 0
  have s40 := h.1 4 0
  have s50 := h.1 5 0
  have s21 := h.1 2 1
  have s31 := h.1 3 1
  have s41 := h.1 4 1
  have s51 := h.1 5 1
  have s32 := h.1 3 2
  have s42 := h.1 4 2
  have s52 := h.1 5 2
  have s43 := h.1 4 3
  have s53 := h.1 5 3
  have s54 := h.1 5 4
  have e0 := h.2 [] 0
  have e1 := h.2 [] 1
  have e2 := h.2 [] 2
  have e3 := h.2 [0] 1
  have e4 := h.2 [0] 2
  have e5 := h.2 [1] 2
  have e6 := h.2 [0,0] 1
  have e7 := h.2 [0,0] 2
  have e8 := h.2 [0,1] 1
  have e9 := h.2 [0,1] 2
  have e10 := h.2 [0,2] 2
  have e11 := h.2 [1,0] 2
  have e12 := h.2 [1,1] 2
  have e13 := h.2 [1,2] 2
  have e14 := h.2 [0,2,1] 2
  have e15 := h.2 [0,2,2] 2
  have e16 := h.2 [1,2,2] 2
  have e17 := h.2 [0,2,2,2] 2
  have e18 := h.2 [1,2,0,2] 2
  have e19 := h.2 [1,2,2,1] 2
  have e20 := h.2 [1,2,2,2] 2
  simp [Quadratic.eval,left,right] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
  simp [strip,step,part,left,right,plane] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
  simp only [tailState] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
  simp [strip,step,part,left,right,plane] at e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
  simp only [tailState] at e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
  simp [strip,step,part,left,right,plane] at e14 e15 e16 e17 e18 e19 e20
  simp only [tailState] at e14 e15 e16 e17 e18 e19 e20
  simp [strip,step,part,left,right,plane] at e17 e18 e19 e20
  simp only [tailState] at e17 e18 e19 e20
  simp only [run,s10,s20,s30,s50,s21,s31,s41,s51,s32,s42,s52,s43,s53,s54] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
  have c00 : z (0,0) = 0 := by
    linear_combination e6
  have c01 : z (0,1) = 0 := by
    linear_combination -(1/3) * e8
  have c02 : z (0,2) = 0 := by
    linear_combination (2) * e3 + e7
  have c03 : z (0,3) = 0 := by
    linear_combination (2/3) * e0 - (1/3) * e9
  have c04 : z (0,4) = 0 := by
    linear_combination e11
  have c05 : z (0,5) = 0 := by
    linear_combination (2/3) * e1 - (1/3) * e12
  have c11 : z (1,1) = 0 := by
    linear_combination (3) * e3 + e7
  have c12 : z (1,2) = 0 := by
    linear_combination -(1/3) * e0 - (1/3) * e9
  have c13 : z (1,3) = 0 := by
    linear_combination (1/9) * e1 + (7/9) * e12 - (1/3) * e14
  have c14 : z (1,4) = 0 := by
    linear_combination -(1/3) * e1 - (1/3) * e12
  have c15 : z (1,5) = 0 := by
    linear_combination -(1/2) * e5 + (1/4) * e10 + (1/4) * e18
  have c22 : z (2,2) = 0 := by
    linear_combination -(8/9) * e1 - e4 + (7/9) * e12 - (1/3) * e14
  have c23 : z (2,3) = 0 := by
    linear_combination (7/6) * e5 - (5/12) * e10 - (1/12) * e18
  have c24 : z (2,4) = 0 := by
    linear_combination -(3/2) * e5 + (1/4) * e10 + (1/4) * e18
  have c25 : z (2,5) = 0 := by
    linear_combination (1/6) * e2 - (5/12) * e13 - (1/12) * e19
  have c33 : z (3,3) = 0 := by
    linear_combination (13/18) * e2 + (61/36) * e13 - (1/3) * e15 + (5/36) * e19
  have c34 : z (3,4) = 0 := by
    linear_combination -(5/6) * e2 - (5/12) * e13 - (1/12) * e19
  have c35 : z (3,5) = 0 := by
    linear_combination (1/2) * e16 - (1/8) * e17
  have c44 : z (4,4) = 0 := by
    linear_combination (1/2) * e2 + (1/4) * e13 + (1/4) * e19
  have c45 : z (4,5) = 0 := by
    linear_combination -(1/2) * e16 + (3/40) * e17
  have c55 : z (5,5) = 0 := by
    linear_combination -(1/8) * e20
  funext u
  rcases u with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    s10,s20,s30,s40,s50,s21,s31,s41,s51,s32,s42,s52,s43,s53,s54,
    c00,c01,c02,c03,c04,c05,c11,c12,c13,c14,c15,c22,c23,c24,c25,c33,c34,c35,c44,c45,c55]

end Gromov.Curved.Conormal.Pencil
end
