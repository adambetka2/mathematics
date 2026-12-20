module

public import gromov.curved.orbit.normal

@[expose] public section

/-! An exact calculation at the residual form. Twelve observations through three applications suffice after aligning the center. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

open Quadratic SymbolPair
open Mixed (H Data Block nxt prv axial quadLine skewOf pairing)
variable {K : Type} [Field K] {Ω : Form K} {v : Value K} {U : Data K}

def special (K : Type) [Field K] : Data K :=
  (0,![![1,0,0],![0,0,1],![0,0,0]],![0,1,0])

set_option maxHeartbeats 6500000 in
theorem sample [CharZero K] {w : State K} (h : Cycle (special K) 0 w) : w = 0 := by
  obtain ⟨P,hp,ho,hx,hs⟩ := h
  have hh (j) : w (.inl 0,j) = 0 := by simpa [special,X] using hx _ hp j
  have e0 := ho _ (hs _ (hs _ hp 2) 0)
  have e1 := ho _ (hs _ (hs _ hp 0) 1)
  have e2 := ho _ (hs _ (hs _ hp 2) 2)
  have e3 := ho _ (hs _ (hs _ (hs _ hp 1) 2) 0)
  have e4 := ho _ (hs _ (hs _ (hs _ hp 1) 0) 1)
  have e5 := ho _ (hs _ (hs _ (hs _ hp 2) 0) 1)
  have e6 := ho _ (hs _ (hs _ (hs _ hp 2) 1) 1)
  have e7 := ho _ (hs _ (hs _ (hs _ hp 0) 1) 2)
  have e8 := ho _ (hs _ (hs _ (hs _ hp 2) 1) 2)
  have e9 := ho _ (hs _ (hs _ hp 1) 1)
  have e10 := ho _ (hs _ hp 1)
  have e11 := ho _ (hs _ hp 0)
  simp [balance,X,Y,Z,special,pairing,axial,nxt,prv,advance,flowU,Mixed.transport,diag,hh] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have c0 : w (.inl 1,0) = 0 := by linear_combination e6
  have c1 : w (.inl 1,1) = 0 := by linear_combination e3
  have c2 : w (.inl 1,2) = 0 := by linear_combination 3*e4/2+e9/2
  have c3 : w (.inl 2,0) = 0 := by linear_combination e8
  have c4 : w (.inl 2,1) = 0 := by linear_combination -e2/3
  have c5 : w (.inl 2,2) = 0 := by linear_combination e7
  have c6 : w (.inr false,0) = 0 := by linear_combination -3*e5/2 - e7 + e11
  have c7 : w (.inr false,1) = 0 := by linear_combination e0
  have c8 : w (.inr false,2) = 0 := by linear_combination 2*e1+e6+e10
  have c9 : w (.inr true,0) = 0 := by linear_combination -e1
  have c10 : w (.inr true,1) = 0 := by linear_combination -e5/2
  have c11 : w (.inr true,2) = 0 := by linear_combination e4
  funext k
  rcases k with ⟨i|(_|_),j⟩
  · fin_cases i <;> fin_cases j <;> first | exact hh _ | assumption
  · fin_cases j <;> assumption
  fin_cases j <;> assumption

end Gromov.Curved.Conormal.Orbit
end
