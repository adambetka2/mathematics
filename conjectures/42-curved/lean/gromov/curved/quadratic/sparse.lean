module

public import gromov.curved.quadratic.action
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! An explicit rational certificate. For the indicated skew form the first four levels distinguish all symmetric states. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic

variable {K : Type} [Field K] [CharZero K] {z : State K}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sparse_test (h : invisible (sparse K) z) : z = 0 := by
  obtain ⟨hs,h₀,h₁,h₂,h₃⟩ := h
  have s10 := hs 1 0
  have s20 := hs 2 0
  have s30 := hs 3 0
  have s40 := hs 4 0
  have s50 := hs 5 0
  have s21 := hs 2 1
  have s31 := hs 3 1
  have s41 := hs 4 1
  have s51 := hs 5 1
  have s32 := hs 3 2
  have s42 := hs 4 2
  have s52 := hs 5 2
  have s43 := hs 4 3
  have s53 := hs 5 3
  have s54 := hs 5 4
  have h0 := h₀ 0
  have h1 := h₀ 1
  have h2 := h₀ 2
  have h3 := h₁ 0 1
  have h4 := h₁ 0 2
  have h5 := h₁ 1 2
  have h6 := h₂ 0 1 2
  have h7 := h₂ 0 1 1
  have h8 := h₂ 1 1 2
  have h9 := h₂ 0 0 1
  have h10 := h₂ 0 0 2
  have h11 := h₂ 0 2 2
  have h12 := h₂ 1 2 2
  have h13 := h₂ 0 2 1
  have h14 := h₃ 0 1 0 2
  have h15 := h₃ 0 1 2 2
  have h16 := h₃ 0 1 1 2
  have h17 := h₃ 0 0 0 1
  have h18 := h₃ 0 0 0 2
  have h19 := h₃ 0 2 2 2
  have h20 := h₃ 1 2 2 2
  simp [eval,step,part,left,right,sparse,s10,s20,s30,s40,s50,s21,s31,s41,s51,s32,s42,s52,s43,s53,s54] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have c00 : z (0,0) = 0 := by
    linear_combination h3 - (1/2) * h7 + (1/2) * (-h14)
  have c01 : z (0,1) = 0 := by
    linear_combination (1/3) * h9 - (1/9) * h18
  have c02 : z (0,2) = 0 := by
    linear_combination h1 + h4 - h13 + (3/2) * (-2 * h16)
  have c03 : z (0,3) = 0 := by
    linear_combination h0 - (-h14)
  have c04 : z (0,4) = 0 := by
    linear_combination -(1/2) * h8 + (1/2) * h15
  have c05 : z (0,5) = 0 := by
    linear_combination -(1/2) * (-2 * h16)
  have c11 : z (1,1) = 0 := by
    linear_combination (1/3) * h17
  have c12 : z (1,2) = 0 := by
    linear_combination -(-h14)
  have c13 : z (1,3) = 0 := by
    linear_combination (1/3) * h18
  have c14 : z (1,4) = 0 := by
    linear_combination -h1 - (1/2) * (-2 * h16)
  have c15 : z (1,5) = 0 := by
    linear_combination (1/2) * h7 + (1/2) * (-h14)
  have c22 : z (2,2) = 0 := by
    linear_combination -(2) * h2 - h11 + (3) * h15
  have c23 : z (2,3) = 0 := by
    linear_combination -(2) * h1 - h4 - h6 + (2) * h13 - (3) * (-2 * h16)
  have c24 : z (2,4) = 0 := by
    linear_combination (1/3) * h19
  have c25 : z (2,5) = 0 := by
    linear_combination h2 - h15
  have c33 : z (3,3) = 0 := by
    linear_combination -(2) * h0 + h10 + (3) * (-h14)
  have c34 : z (3,4) = 0 := by
    linear_combination -h15
  have c35 : z (3,5) = 0 := by
    linear_combination h1 + h4 + h6 - h13 + (3/2) * (-2 * h16)
  have c44 : z (4,4) = 0 := by
    linear_combination (1/3) * h20
  have c45 : z (4,5) = 0 := by
    linear_combination -(1/3) * h12 - (1/9) * h19
  have c55 : z (5,5) = 0 := by
    linear_combination h5 + (1/2) * h8 + (1/2) * h15
  funext u
  rcases u with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    s10,s20,s30,s40,s50,s21,s31,s41,s51,s32,s42,s52,s43,s53,s54,
    c00,c01,c02,c03,c04,c05,c11,c12,c13,c14,c15,c22,c23,c24,c25,c33,c34,c35,c44,c45,c55]

end Gromov.Curved.Conormal.Quadratic
end
