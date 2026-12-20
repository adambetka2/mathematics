module

public import gromov.curved.mixed.action

@[expose] public section

/-! A nonsymmetric mixed bracket and one fourth-order direction suffice for separation at the model pair. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

variable {K : Type} [Field K] [CharZero K] {v : State K}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sparse (h : Hidden (sampleB K) (sampleT K) v) : v = 0 := by
  obtain ⟨hs,h₀,h₁,h₂,h₃⟩ := h
  have s10 := hs 1 0
  have s20 := hs 2 0
  have s21 := hs 2 1
  have h0 := h₀
  have h1 := h₁ 1
  have h2 := h₁ 0
  have h3 := h₁ 2
  have h4 := h₂ 1 0
  have h5 := h₂ 0 0
  have h6 := h₂ 0 2
  have h7 := h₂ 1 1
  have h8 := h₂ 1 2
  have h9 := h₂ 2 2
  have h10 := h₃ 0 2 0
  have h11 := h₃ 0 2 2
  have h12 := h₃ 1 1 2
  have h13 := h₃ 2 2 2
  have h14 := h₃ 1 2 2
  simp [see,step,transport,change,axial,nxt,prv,sampleB,sampleT,s10,s20,s21] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have c0 : v (false,0,0) = 0 := by
    linear_combination (1/2) * h0 - (1/2) * h2 - (1/2) * h5 + (1/2) * h8
  have c1 : v (false,0,1) = 0 := by
    linear_combination h10
  have c2 : v (false,0,2) = 0 := by
    linear_combination -h1 - h12
  have c3 : v (false,1,0) = 0 := by
    exact h12
  have c4 : v (false,1,1) = 0 := by
    linear_combination h0 - h5
  have c5 : v (false,1,2) = 0 := by
    exact h7
  have c6 : v (false,2,0) = 0 := by
    linear_combination -h3 - (1/2) * h6 + (1/2) * h14
  have c7 : v (false,2,1) = 0 := by
    linear_combination h11
  have c8 : v (false,2,2) = 0 := by
    linear_combination -(1/2) * h0 + (1/2) * h2 + (3/2) * h5 - (1/2) * h8
  have c9 : v (true,0,0) = 0 := by
    linear_combination h3 + h6 + h10 - h14
  have c10 : v (true,0,1) = 0 := by
    linear_combination -(1/3) * h9 - h11
  have c11 : v (true,0,2) = 0 := by
    linear_combination h0 - (2) * h5 + h8
  have c12 : v (true,1,1) = 0 := by
    linear_combination -(1/3) * h13
  have c13 : v (true,1,2) = 0 := by
    linear_combination h6 + h10
  have c14 : v (true,2,2) = 0 := by
    exact h4
  funext u
  rcases u with ⟨a,i,j⟩
  cases a <;> fin_cases i <;> fin_cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    s10,s20,s21,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14]

end Gromov.Curved.Conormal.Mixed
end
