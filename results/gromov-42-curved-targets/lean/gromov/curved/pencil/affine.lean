module

public import gromov.curved.pencil.words

@[expose] public section

/-! Exact separation for the affine chart of the pencil, uniformly in the parameter. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic
variable {K : Type} [Field K] [CharZero K] {z : State K}

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem affine (r : K) (h : Silent (plane 1 r) z) : z = 0 := by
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
  have e14 := h.2 [0,0,0] 1
  have e15 := h.2 [0,0,0] 2
  have e16 := h.2 [0,0,1] 2
  have e17 := h.2 [0,0,2] 1
  have e18 := h.2 [0,1,0] 1
  have e19 := h.2 [0,1,0] 2
  have e20 := h.2 [0,1,1] 1
  have e21 := h.2 [0,1,1] 2
  have e22 := h.2 [0,1,2] 1
  have e23 := h.2 [0,1,2] 2
  have e24 := h.2 [0,2,0] 1
  have e25 := h.2 [0,2,0] 2
  have e26 := h.2 [0,2,2] 2
  have e27 := h.2 [1,0,0] 2
  have e28 := h.2 [1,0,1] 2
  have e29 := h.2 [1,0,2] 2
  have e30 := h.2 [1,1,1] 2
  have e31 := h.2 [1,2,1] 2
  have e32 := h.2 [1,2,2] 2
  have e33 := h.2 [0,0,0,0] 1
  have e34 := h.2 [0,1,0,0] 1
  have e35 := h.2 [0,1,0,2] 1
  have e36 := h.2 [0,1,1,1] 1
  have e37 := h.2 [1,0,1,0] 2
  have e38 := h.2 [1,0,1,1] 2
  have e39 := h.2 [1,0,1,2] 2
  have e40 := h.2 [1,0,2,1] 2
  have e41 := h.2 [1,1,1,1] 2
  simp [Quadratic.eval,left,right] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41
  simp [strip,step,part,left,right,plane] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41
  simp only [tailState] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41
  simp [strip,step,part,left,right,plane] at e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41
  simp only [tailState] at e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41
  simp [strip,step,part,left,right,plane] at e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41
  simp only [tailState] at e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41
  simp [strip,step,part,left,right,plane] at e33 e34 e35 e36 e37 e38 e39 e40 e41
  simp only [tailState] at e33 e34 e35 e36 e37 e38 e39 e40 e41
  simp only [run,s10,s20,s30,s40,s50,s21,s31,s41,s51,s32,s42,s52,s43,s53,s54] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41
  have c45 : z (4,5) = 0 := by
    linear_combination (7/2) * e0 + (97/28) * e5 - (21/2) * r^2 * e0 - (7/4) * e11 - (7/4) * e9 + (23/14) * r^2 * e5 - (49/8) * r * e8 + (21/8) * e27 + (21/8) * e17 + (6/7) * e31 - (21/4) * e19 + (21/8) * r * e18 + (75/28) * e39 + (7/8) * e36 - (1/56) * r * e30 - (3/56) * e40
  have c35 : z (3,5) = 0 := by
    simp only [c45] at e0 e5 e8 e9 e11 e16 e17 e18 e27 e31 e39
    linear_combination -(31/10) * e0 - (223/60) * e5 + (63/10) * r^2 * e0 + (19/20) * e11 + (8/5) * e9 - (5/3) * r^2 * e5 + (91/10) * r * e8 - (5/6) * e31 - (1/20) * e17 + (1/20) * e27 + (23/10) * e16 - (5/2) * e39 - (9/4) * r * e18
  have c15 : z (1,5) = 0 := by
    simp only [c45,c35] at e5 e30 e38
    linear_combination (8/9) * r * e5 + (2/9) * e30 - (1/3) * e38
  have c04 : z (0,4) = 0 := by
    simp only [c45,c35,c15] at e5 e11 e31
    linear_combination (7/6) * e5 + (1/2) * e11 - (1/3) * r^2 * e5 - (1/6) * e31
  have c24 : z (2,4) = 0 := by
    simp only [c45,c35,c15,c04] at e5 e32
    linear_combination -(4/3) * r * e5 - (1/3) * e32
  have c01 : z (0,1) = 0 := by
    simp only [c15,c04] at e0 e8 e18 e34
    linear_combination -(25/54) * r * e0 + (19/54) * e8 + (1/18) * e18 - (1/6) * e34
  have c03 : z (0,3) = 0 := by
    simp only [c45,c35,c15,c04,c24,c01] at e0 e9 e24
    linear_combination (2/9) * e0 + (5/9) * r^2 * e0 + (2/9) * e9 + (1/3) * e24
  have c12 : z (1,2) = 0 := by
    simp only [c03] at e0
    linear_combination -e0
  have c23 : z (2,3) = 0 := by
    simp only [c45,c35,c15,c04,c24,c01,c03,c12] at e10 e25
    linear_combination (5/9) * e10 + (1/3) * e25
  have c05 : z (0,5) = 0 := by
    linear_combination (9997/13062) * e1 + (2360/6531) * r * e2 - (723/2177) * e3 - (4829/13062) * r^2 * e1 - (327/1244) * e6 - (184/6531) * r * e4 - (413/1866) * e12 - (828/2177) * r^2 * e3 + (1447/13062) * e28 + (165/4354) * e14 - (690/2177) * r * e7 - (2617/6531) * e22 - (723/4354) * e21 - (2043/4354) * r^2 * e6 + (477/8708) * e33 + (39/4354) * r * e20 - (321/2177) * r * e15 + (752/2177) * e35 - (99/311) * e37
  have c14 : z (1,4) = 0 := by
    simp only [c05] at e1
    linear_combination -e1
  have c13 : z (1,3) = 0 := by
    simp only [c14] at e6 e14 e33
    linear_combination -(37/80) * e6 - (11/40) * e14 + (3/16) * e33
  have c25 : z (2,5) = 0 := by
    simp only [c05,c14,c13] at e2 e12 e28 e29 e41
    linear_combination (3) * r^2 * e2 + (13/9) * r * e12 + e29 - (2/3) * r * e28 + (7/9) * e41
  have c34 : z (3,4) = 0 := by
    simp only [c25] at e2
    linear_combination -e2
  have c55 : z (5,5) = 0 := by
    simp only [c05,c14,c13,c25,c34] at e12 e28
    linear_combination -e12 - e28
  have c44 : z (4,4) = 0 := by
    simp only [c05,c14,c25,c34,c55] at e12 e13
    linear_combination e13 + (1/2) * r * e12
  have c33 : z (3,3) = 0 := by
    simp only [c05,c14,c13,c25] at e3 e4 e6 e7 e15
    linear_combination -e4 - r * e3 - (4/5) * e7 - (3/5) * r * e6 - (1/5) * e15
  have c02 : z (0,2) = 0 := by
    simp only [c05,c14,c13,c25,c34,c55,c44,c33] at e3 e4 e7 e23
    linear_combination (5/3) * e4 + r * e3 + (1/2) * e7 - (1/3) * r^2 * e4 - (1/6) * e23
  have c22 : z (2,2) = 0 := by
    simp only [c05,c14,c13,c25,c34,c55,c44,c33,c02] at e4 e26
    linear_combination -(4/3) * r * e4 - (1/3) * e26
  have c00 : z (0,0) = 0 := by
    simp only [c14,c13,c02] at e3 e6 e14
    linear_combination e3 - (1/15) * e6 - (1/15) * e14
  have c11 : z (1,1) = 0 := by
    simp only [c05,c14,c13,c02,c00] at e3 e20
    linear_combination (4/3) * r * e3 + (1/3) * e20
  funext u
  rcases u with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    s10,s20,s30,s40,s50,s21,s31,s41,s51,s32,s42,s52,s43,s53,s54,
    c45,c35,c15,c04,c24,c01,c03,c12,c23,c05,c14,c13,c25,c34,c55,c44,c33,c02,c22,c00,c11]

end Gromov.Curved.Conormal.Pencil
end
