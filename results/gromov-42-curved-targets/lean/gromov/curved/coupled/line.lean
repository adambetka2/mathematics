module

public import gromov.curved.mixed.action

@[expose] public section

/-! Vary both coefficient matrices along one line. Each nested observation is homogeneous in the two parameters. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {v : State K}

def first (x y : K) (i j : H) :=
  if (i,j) = (0,0) ∨ (i,j) = (1,2) then x
  else if (i,j) = (1,0) ∨ (i,j) = (1,1) ∨ (i,j) = (2,2) then y else 0

def second (x y : K) (i j : H) :=
  if (i,j) = (0,1) then x else if (i,j) = (2,1) then y else 0

omit [CharZero K] in
lemma scales (x y c : K) :
    c • first x y = first (c*x) (c*y) ∧ c • second x y = second (c*x) (c*y) := by
  constructor <;> funext i j <;> simp only [first,second,Pi.smul_apply,smul_eq_mul] <;> split_ifs <;> simp

end Gromov.Curved.Conormal.Coupled
end
