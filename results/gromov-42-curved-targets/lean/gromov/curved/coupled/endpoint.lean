module

public import gromov.curved.coupled.line

@[expose] public section

/-! Rational elimination identities for the endpoint chart of the coupled family. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {v : State K}

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
theorem endpoint (h : Hidden (first 0 1) (second 0 1) v) : v = 0 := by
  obtain ⟨hs,h₀,h₁,h₂,h₃⟩ := h
  have s10 := hs 1 0
  have s20 := hs 2 0
  have s21 := hs 2 1
  have e0 := h₀
  have e1 := h₁ 0
  have e2 := h₁ 1
  have e3 := h₁ 2
  have e4 := h₂ 0 0
  have e5 := h₂ 2 0
  have e6 := h₂ 0 1
  have e7 := h₂ 1 1
  have e8 := h₂ 1 2
  have e9 := h₂ 2 2
  have e10 := h₃ 0 0 0
  have e11 := h₃ 1 0 0
  have e12 := h₃ 2 0 0
  have e13 := h₃ 1 1 0
  have e14 := h₃ 2 0 2
  simp [see,step,transport,Mixed.change,axial,nxt,prv,first,second,s10,s20,s21] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have c3 : v (false,1,0) = 0 := by
    exact e7
  have c4 : v (false,1,1) = 0 := by
    simp only [c3] at e0 e9
    linear_combination e0 - e9
  have c9 : v (true,0,0) = 0 := by
    exact e8
  have c8 : v (false,2,2) = 0 := by
    simp only [c3,c4] at e3 e6
    linear_combination e3 + (1/2) * e6
  have c0 : v (false,0,0) = 0 := by
    simp only [c4,c8] at e0
    linear_combination e0
  have c11 : v (true,0,2) = 0 := by
    simp only [c3,c8,c0] at e3
    linear_combination -e3
  have c1 : v (false,0,1) = 0 := by
    simp only [c4,c8,c11] at e12
    linear_combination -e12
  have c13 : v (true,1,2) = 0 := by
    simp only [c4,c8,c1] at e4
    linear_combination -(1/3) * e4
  have c5 : v (false,1,2) = 0 := by
    exact e13
  have c6 : v (false,2,0) = 0 := by
    simp only [c5] at e2
    linear_combination e2
  have c7 : v (false,2,1) = 0 := by
    simp only [c9,c6] at e14
    linear_combination -e14
  have c10 : v (true,0,1) = 0 := by
    simp only [c5,c7] at e5
    linear_combination e5
  have c14 : v (true,2,2) = 0 := by
    simp only [c5,c7,c10] at e1 e11
    linear_combination -e1 + e11
  have c2 : v (false,0,2) = 0 := by
    simp only [c5,c7,c14] at e1
    linear_combination (1/2) * e1
  have c12 : v (true,1,1) = 0 := by
    simp only [c5,c7,c14,c2] at e10
    linear_combination (1/3) * e10
  funext u
  rcases u with ⟨a,i,j⟩
  cases a <;> fin_cases i <;> fin_cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    s10,s20,s21,c3,c4,c9,c8,c0,c11,c1,c13,c5,c6,c7,c10,c14,c2,c12]

end Gromov.Curved.Conormal.Coupled
end
