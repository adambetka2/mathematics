module

public import gromov.curved.symbol_pair.line

@[expose] public section

/-! A three-parameter matrix family separating the first layer on its singular locus. A shear of the basis makes its last parameter the anti-diagonal. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Quadratic SymbolPair
variable {K : Type} [Field K] [CharZero K] {Ω : Form K}

def net (x y z : K) (i j : I) :=
  if (i,j) = (4,0) ∨ (i,j) = (3,2) ∨ (i,j) = (3,5) then x
  else if (j,i) = (4,0) ∨ (j,i) = (3,2) ∨ (j,i) = (3,5) then -x
  else if (i,j) = (2,0) ∨ (i,j) = (5,0) ∨ (i,j) = (2,1) ∨ (i,j) = (5,1) ∨ (i,j) = (4,3) then y
  else if (j,i) = (2,0) ∨ (j,i) = (5,0) ∨ (j,i) = (2,1) ∨ (j,i) = (5,1) ∨ (j,i) = (4,3) then -y
  else if (i,j) = (2,5) ∨ (i,j) = (4,1) ∨ (i,j) = (0,3) then z
  else if (j,i) = (2,5) ∨ (j,i) = (4,1) ∨ (j,i) = (0,3) then -z else 0

def Degenerate (Ω : Form K) :=
  ∃ v : I → K, v ≠ 0 ∧ ∀ i, ∑ j, Ω i j * v j = 0

omit [CharZero K] in
lemma nonsingular {x y z : K} (h : Degenerate (net x y z)) : z = 0 := by
  obtain ⟨v,hv,he⟩ := h
  by_contra hz
  have ha := he 0
  have hb := he 1
  have hc := he 2
  have hd := he 3
  have hf := he 4
  have hg := he 5
  simp [net,Fin.sum_univ_succ] at ha hb hc hd hf hg
  have h₂ : v 2 + v 5 = 0 := by
    apply mul_left_cancel₀ hz
    linear_combination hc - hg
  have h₄ : v 4 = 0 := by
    apply mul_left_cancel₀ hz
    linear_combination -hb - y * h₂
  have h₀ : v 0 = 0 := by
    apply mul_left_cancel₀ hz
    linear_combination -hd + x * h₂ - y * h₄
  have h₃ : v 3 = 0 := by
    apply mul_left_cancel₀ hz
    linear_combination ha + y * h₂ + x * h₄
  have h₁ : v 1 = 0 := by
    apply mul_left_cancel₀ hz
    linear_combination hf - x * h₀ - y * h₃
  have h₅ : v 5 = 0 := by
    apply mul_left_cancel₀ hz
    linear_combination hc - y * h₀ - y * h₁ + x * h₃
  apply hv
  have hh : v 2 = 0 := by simpa [h₅] using h₂
  funext i
  fin_cases i <;> simp [h₀,h₁,hh,h₃,h₄,h₅]

omit [CharZero K] in
lemma scale_net (s x y z : K) : s • net x y z = net (s*x) (s*y) (s*z) := by
  funext i j
  simp only [net,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp

omit [CharZero K] in
lemma net_skew (x y z : K) : skew (net x y z) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [net]

end Gromov.Curved.Conormal.Torsion
end
