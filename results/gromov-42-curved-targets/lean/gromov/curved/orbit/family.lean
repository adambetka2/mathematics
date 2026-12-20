module

public import gromov.curved.orbit.separate

@[expose] public section

/-! The three proposed skew forms and the nine coordinates left after eliminating the three row relations. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

open Quadratic SymbolPair
variable {K : Type} [Field K] {Ω : Form K} {v : Value K} {x y z : K}

def family (x y z : K) : Form K := ![
  ![0,z,x,0,0,x+y], ![-z,0,-y,x,-x,-z],
  ![-x,y,0,0,-y,z], ![0,-x,0,0,x,-y],
  ![0,x,y,-x,0,0], ![-(x+y),z,-z,y,0,0]]

lemma skew_family (x y z : K) : skew (family x y z) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [family]

lemma scale_family (s x y z : K) :
    s • family x y z = family (s*x) (s*y) (s*z) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [family,mul_add]

lemma add_family (x y z : K) :
    x • family 1 0 0 + y • family 0 1 0 + z • family 0 0 1 = family x y z := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [family]; ring

def project (v : Value K) : Nine K
  | .k0 => v (1,false) | .k1 => v (3,false) | .k2 => v (5,false)
  | .k3 => v (0,false) | .k4 => v (2,false) | .k5 => v (4,false)
  | .k6 => -v (0,true) | .k7 => -v (2,true) | .k8 => -v (4,true)

lemma push (h : Hidden Ω v) (i : Cut) : Hidden Ω (action Ω i v) := by
  intro w j
  have he : iter Ω (action Ω i v) w = iter Ω v (w ++ [i]) := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [List.cons_append,iter,iter,ih]
  rw [he]
  exact h _ _

lemma rows (h : Hidden Ω v) (i : Cut) :
    v (sndCol i,true) = -v (fstCol i,false) :=
  eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h [] i)

lemma trim (h : Hidden Ω v) :
    v (1,true) = -v (0,false) ∧ v (3,true) = -v (2,false) ∧
    v (5,true) = -v (4,false) := ⟨rows h 0,rows h 1,rows h 2⟩

lemma trace (h : Hidden (family x y z) v) : see x y z (project v) = 0 := by
  obtain ⟨ha,hb,hc⟩ := trim h
  have hh := h [2] 0
  simp [iter,observe,fstCol,sndCol,action,SymbolPair.term,left,right,twist,family,ha,hb,hc] at hh
  simp only [see,project]
  linear_combination -hh

lemma project_zero (h : Hidden Ω v) (hv : project v = 0) : v = 0 := by
  have he (i) := congrFun hv i
  have hh := trim h
  have hz := And.intro (he .k0) (And.intro (he .k1) (And.intro (he .k2) (And.intro (he .k3) (And.intro (he .k4) (And.intro (he .k5) (And.intro (he .k6) (And.intro (he .k7) (he .k8))))))))
  simp [project] at hz
  funext u
  rcases u with ⟨i,j⟩
  fin_cases i <;> cases j <;> simp [hh,hz]

end Gromov.Curved.Conormal.Orbit
end
