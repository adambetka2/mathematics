module

public import gromov.curved.coupled.line

@[expose] public section

/-! Rational elimination identities for the affine chart of the coupled family. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {v : State K}

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
theorem affine (r : K) (h : Hidden (first 1 r) (second 1 r) v) : v = 0 := by
  obtain ⟨hs,h₀,h₁,h₂,h₃⟩ := h
  have s10 := hs 1 0
  have s20 := hs 2 0
  have s21 := hs 2 1
  have e0 := h₀
  have e1 := h₁ 0
  have e2 := h₁ 1
  have e3 := h₁ 2
  have e4 := h₂ 0 0
  have e5 := h₂ 1 0
  have e6 := h₂ 2 0
  have e7 := h₂ 0 1
  have e8 := h₂ 1 1
  have e9 := h₂ 1 2
  have e10 := h₂ 2 2
  have e11 := h₃ 0 0 0
  have e12 := h₃ 1 0 0
  have e13 := h₃ 0 1 0
  have e14 := h₃ 1 1 0
  have e15 := h₃ 0 2 0
  have e16 := h₃ 1 2 0
  have e17 := h₃ 2 2 0
  have e18 := h₃ 0 0 1
  have e19 := h₃ 1 0 1
  have e20 := h₃ 2 0 1
  have e21 := h₃ 1 1 1
  have e22 := h₃ 1 2 1
  have e23 := h₃ 2 2 1
  have e24 := h₃ 0 0 2
  have e25 := h₃ 1 0 2
  have e26 := h₃ 2 0 2
  have e27 := h₃ 1 1 2
  have e28 := h₃ 2 1 2
  have e29 := h₃ 2 2 2
  simp [see,step,transport,Mixed.change,axial,nxt,prv,first,second,s10,s20,s21] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29
  have c3 : v (false,1,0) = 0 := by
    linear_combination (1517/13042) * e0 + (112665/26084) * r * e0 - (81561/13042) * e2 + (4499/13042) * e1 + (13050/6521) * e3 + (4479/13042) * r^2 * e0 + (39119/13042) * r * e2 - (34800/6521) * e8 + (41325/13042) * e5 + (2177/13042) * e9 - (168345/26084) * r * e1 - (52189/26084) * r * e3 + (15660/6521) * e6 - (1847/6521) * e4 - (3243/13042) * r^3 * e0 - (356477/26084) * r^2 * e2 + (1273/6521) * r * e8 + (12574/6521) * e21 + (24531/13042) * r * e5 - (767775/26084) * r * e9 - (53797/26084) * r^2 * e1 - (4097/6521) * r^2 * e3 + (56985/13042) * e19 - (43503/26084) * e22 + (34800/6521) * e14 - (1/2) * e27 + (165300/6521) * r * e4 + (2443/13042) * r * e10 - (39147/26084) * e13 + (206625/26084) * e18 - (5220/6521) * e23 - (3773/13042) * e16 + (399/6521) * e25 + (330/6521) * e20 + (15660/6521) * e15 + (41325/13042) * e17 - (13050/6521) * e24 - (363/6521) * e11 - (91785/26084) * r^4 * e0 - (183029/26084) * r^3 * e2 - (89339/26084) * r^2 * e8 + (33442/6521) * r * e21 + (677295/26084) * r^2 * e5 - (20802/6521) * r^2 * e9 + (979/13042) * r^3 * e1 - (81345/26084) * r^3 * e3 - (35193/26084) * r * e19 - (22999/13042) * r * e22 - (2029/6521) * r^2 * e6 - (2071/6521) * r * e14 + (12574/6521) * r * e27 - (167040/6521) * r^2 * e10 - (901/13042) * r * e13 - (43503/26084) * r * e28 - (376/6521) * r * e18 + (206625/26084) * r * e23 + (535485/26084) * r * e16 + (250125/26084) * r * e25 - (264915/13042) * r * e20 + (1128/6521) * r * e26 - (39/6521) * r * e17 + (41325/13042) * r * e24 - (870/6521) * r * e29 + (901/13042) * r^4 * e2 - (5581/26084) * r^2 * e21 - (901/13042) * r^3 * e9 - (901/13042) * r^2 * e19 + (119625/13042) * r^2 * e22
  have c5 : v (false,1,2) = 0 := by
    simp only [c3] at e0 e1 e2 e8 e14 e21
    linear_combination (1/3) * r * e0 + (1/12) * r * e2 + (1/3) * e8 + (1/6) * r * e1 + (1/6) * r^2 * e2 + (1/12) * e21 + (1/6) * e14 + (1/6) * r * e21
  have c14 : v (true,2,2) = 0 := by
    simp only [c3,c5] at e1 e2 e3 e5 e6 e8 e9 e13 e18 e19 e22 e23 e28
    linear_combination (3/4) * e2 + (5/8) * r * e3 - (3/4) * e5 - (1/8) * r^2 * e2 - (1/2) * r * e8 - (3/8) * r^2 * e1 - (5/8) * e22 - (1/8) * e18 - (1/2) * r * e6 + (3/8) * e13 - (3/4) * r^3 * e2 - (1/4) * r^2 * e9 + (3/8) * r * e19 + (3/8) * r * e23 - (5/8) * r * e28
  have c4 : v (false,1,1) = 0 := by
    simp only [c3,c5,c14] at e0 e1 e2 e3 e4 e5 e8 e9 e10 e16 e20 e22 e25
    linear_combination (2/5) * e0 - (3/5) * e1 - (4/5) * r * e2 - e9 + (3/5) * e4 - (1/5) * r^3 * e0 + (3/5) * r * e5 - (1/5) * r^2 * e3 - (2/5) * e20 - (3/5) * r * e10 + (3/5) * e16 + (1/5) * e25 - (1/5) * r^2 * e8 + (2/5) * r * e22
  have c11 : v (true,0,2) = 0 := by
    simp only [c3,c5,c14,c4] at e0 e1 e2 e4 e5 e7 e9 e10 e16 e20 e25
    linear_combination (3/4) * e0 - e1 + (5/4) * r^2 * e0 - (1/2) * r * e2 - (3) * e9 + (9/4) * e4 - (5/4) * r^3 * e0 + (2) * r * e5 + (3/2) * r * e7 - (2) * e20 - (9/4) * r * e10 + e16 + (3/2) * e25
  have c7 : v (false,2,1) = 0 := by
    simp only [c3,c5,c14,c4,c11] at e0 e1 e2 e5 e6 e7 e9 e13 e15 e18 e19 e22 e26
    linear_combination (4) * e2 - r^2 * e0 + (3) * e5 + (1/2) * r * e1 - e7 - (3/2) * r^2 * e2 + (2) * e19 - (6) * e22 - r^2 * e1 + (1/2) * r * e9 + e18 + (2) * e13 + r * e6 + e26 - (1/2) * r^2 * e7 + r * e15 - r^5 * e0 + r^3 * e5
  have c2 : v (false,0,2) = 0 := by
    simp only [c3,c5,c14,c4,c11,c7] at e0 e1 e2 e4 e5 e6 e7 e9 e18 e20 e22
    linear_combination -(5/4) * e0 - (1/2) * r^2 * e0 + (3/2) * e9 + (1/2) * e7 - (1/4) * e4 + (3/4) * r^3 * e0 + (1/4) * r^2 * e1 - (3/2) * r * e5 - (1/2) * e22 - (1/4) * e20 - (1/4) * r^3 * e2 - (1/4) * r * e18 - (3/4) * r^2 * e6
  have c8 : v (false,2,2) = 0 := by
    simp only [c5,c14,c4,c11,c7,c2] at e0 e1
    linear_combination (1/2) * e0 + (1/2) * e1
  have c0 : v (false,0,0) = 0 := by
    simp only [c4,c8] at e0
    linear_combination e0
  have c10 : v (true,0,1) = 0 := by
    simp only [c3,c5,c14,c4,c11,c7,c2,c8,c0] at e2 e5 e6 e7 e10 e12
    linear_combination -(2) * e2 - (1/2) * e5 + (2) * e7 - (1/3) * e10 - (1/12) * r * e6 - (1/12) * e12
  have c13 : v (true,1,2) = 0 := by
    simp only [c3,c5,c14,c4,c11,c2,c8,c10] at e2 e23
    linear_combination -(1/3) * r^2 * e2 + (1/3) * e23
  have c1 : v (false,0,1) = 0 := by
    simp only [c5,c14,c11,c7,c2,c8,c0,c10,c13] at e6
    linear_combination -e6
  have c9 : v (true,0,0) = 0 := by
    simp only [c3,c4,c11,c7,c8,c0,c10,c13,c1] at e3 e9 e28
    linear_combination e3 - r * e9 - e28
  have c6 : v (false,2,0) = 0 := by
    simp only [c3,c11,c8,c0,c1,c9] at e3
    linear_combination -(1/2) * e3
  have c12 : v (true,1,1) = 0 := by
    simp only [c3,c4,c11,c7,c8,c0,c10,c13,c1,c9,c6] at e29
    linear_combination -(1/3) * e29
  funext u
  rcases u with ⟨a,i,j⟩
  cases a <;> fin_cases i <;> fin_cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    s10,s20,s21,c3,c5,c14,c4,c11,c7,c2,c8,c0,c10,c13,c1,c9,c6,c12]

end Gromov.Curved.Conormal.Coupled
end
