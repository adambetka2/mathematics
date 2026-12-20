module

public import gromov.curved.layer.signal

@[expose] public section

/-! A rational left inverse for eighteen observations of length at most three. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial pairing transport change)
variable {K : Type} [Field K]

def sampleC (K : Type) [Field K] : H → K := ![0,1,0]

set_option maxHeartbeats 8500000 in
theorem sample [CharZero K] {v : Signal K}
    (h : Blind (Mixed.sampleB K) (sampleC K) (Mixed.sampleT K) v) : v = 0 := by
  have h10 : v (.inl (true,1,0)) = v (.inl (true,0,1)) := h.1 1 0
  have h20 : v (.inl (true,2,0)) = v (.inl (true,0,2)) := h.1 2 0
  have h21 : v (.inl (true,2,1)) = v (.inl (true,1,2)) := h.1 2 1
  have e0 := h.2 [0, 2, 0]
  have e1 := h.2 [0, 2, 2]
  have e2 := h.2 [1, 0, 1]
  have e3 := h.2 [2, 1, 1]
  have e4 := h.2 [2, 2, 1]
  have e5 := h.2 [2, 2, 2]
  have e6 := h.2 [1, 0]
  have e7 := h.2 [2, 2]
  have e8 := h.2 [1, 1]
  have e9 := h.2 [0, 2, 1]
  have e10 := h.2 [1, 0, 2]
  have e11 := h.2 [1, 1, 2]
  have e12 := h.2 [2, 1, 0]
  have e13 := h.2 []
  have e14 := h.2 [2]
  have e15 := h.2 [1]
  have e16 := h.2 [0, 0]
  have e17 := h.2 [2, 1, 2]
  simp [watch,run,mix,quad,last,step,axial,nxt,prv,Mixed.transport,Mixed.change,Mixed.sampleB,Mixed.sampleT,pin,pairing,sampleC,h10,h20,h21,-mul_eq_zero,-neg_eq_zero] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  have c0 : v (.inl (false,0,0)) = 0 := by linear_combination -e9 + e10/2 - e12/2 + e13
  have c1 : v (.inl (false,0,1)) = 0 := by linear_combination e0
  have c2 : v (.inl (false,0,2)) = 0 := by linear_combination e3/2 - e6 + e11 - e15
  have c3 : v (.inl (false,1,0)) = 0 := by linear_combination e3/4 - e6/2 - e11
  have c4 : v (.inl (false,1,1)) = 0 := by linear_combination 7*e9/6 - e13/6 + e16/6
  have c5 : v (.inl (false,1,2)) = 0 := by linear_combination 5*e2/4 + e8/2
  have c6 : v (.inl (false,2,0)) = 0 := by linear_combination e0 - e4/3 - e14 + e17/2
  have c7 : v (.inl (false,2,1)) = 0 := by linear_combination e1
  have c8 : v (.inl (false,2,2)) = 0 := by linear_combination -e9/6 - e10/2 + e12/2 + e13/6 - e16/6
  have c9 : v (.inr 0) = 0 := by linear_combination e3/4 - e6/2
  have c10 : v (.inr 1) = 0 := by linear_combination e9/6 - e13/6 + e16/6
  have c11 : v (.inr 2) = 0 := by linear_combination e2/2
  have c12 : v (.inl (true,0,0)) = 0 := by linear_combination -e0 + 2*e4/3 + e14 - e17
  have c13 : v (.inl (true,0,1)) = 0 := by linear_combination -e1 - e7/3
  have c14 : v (.inl (true,0,2)) = 0 := by linear_combination e9/6 + e10/2 - e13/6 + e16/6
  have c15 : v (.inl (true,1,1)) = 0 := by linear_combination -e5/3
  have c16 : v (.inl (true,1,2)) = 0 := by linear_combination e4/3
  have c17 : v (.inl (true,2,2)) = 0 := by linear_combination -e3/2

  funext e
  rcases e with ⟨_|_,i,j⟩|j
  · fin_cases i <;> fin_cases j <;> assumption
  · have c10' := h10.trans c13
    have c20' := h20.trans c14
    have c21' := h21.trans c16
    fin_cases i <;> fin_cases j <;> assumption
  fin_cases j <;> assumption

end Gromov.Curved.Conormal.Layer
end
