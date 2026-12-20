module

public import gromov.curved.conormal_trace
public import gromov.chain

@[expose] public section

/-! The three minors of a three by two matrix act on the 36 ordered products by the Hamiltonian product rule. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


abbrev I := Fin 6
abbrev Pair := I × I
abbrev Cut := Fin 3
abbrev State (K : Type) := Pair → K
abbrev Form (K : Type) := I → I → K

def left : Cut → Pair := ![(0,3),(0,5),(2,5)]
def right : Cut → Pair := ![(1,2),(1,4),(3,4)]

variable {K : Type} [Field K]

def eval (z : State K) (j : Cut) := z (left j) - z (right j)

def part (Ω : Form K) (j : Pair) (z : State K) (u : Pair) :=
  Ω j.1 u.1 * z (j.2,u.2) + Ω j.2 u.1 * z (j.1,u.2) +
  Ω j.1 u.2 * z (u.1,j.2) + Ω j.2 u.2 * z (u.1,j.1)

def step (Ω : Form K) (j : Cut) (z : State K) : State K :=
  fun i => part Ω (left j) z i - part Ω (right j) z i

def symm (z : State K) : Prop := ∀ i j, z (i,j) = z (j,i)

def invisible (Ω : Form K) (z : State K) : Prop :=
  symm z ∧ (∀ i, eval z i = 0) ∧ (∀ a i, eval (step Ω a z) i = 0) ∧
  (∀ a b i, eval (step Ω a (step Ω b z)) i = 0) ∧
  (∀ a b c i, eval (step Ω a (step Ω b (step Ω c z))) i = 0)

def sparse (K : Type) [Field K] (i j : I) : K :=
  if (i,j) = (1,4) ∨ (i,j) = (3,5) ∨ (i,j) = (0,2) then 1
  else if (j,i) = (1,4) ∨ (j,i) = (3,5) ∨ (j,i) = (0,2) then -1 else 0

def skew (Ω : Form K) := ∀ i j, Ω i j = -Ω j i

lemma sparse_skew : skew (sparse K) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [sparse]

def product {R : Type} [CommRing R] (f : I → R) : Pair → R := fun i => f i.1 * f i.2
def minor {R : Type} [CommRing R] (f : I → R) (i : Cut) :=
  product f (left i) - product f (right i)

variable {R : Type} [CommRing R] {p : R →+* K} {J : Ideal R} {f : I → R} {z : State K}

lemma rep_sub {x y : R} {a b : K} (h : Rep p (product f) z x a)
    (k : Rep p (product f) z y b) : Rep p (product f) z (x-y) (a-b) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

lemma symmetric (h : Witness p J (product f) z) : symm z := by
  intro i j
  apply (Rep.base (i,j)).eq _ h
  have he : product f (i,j) = product f (j,i) := mul_comm _ _
  rw [he]
  exact Rep.base _

lemma detected (hm : ∀ i, minor f i ∈ J) (h : Witness p J (product f) z) (i : Cut) :
    eval z i = 0 :=
  (rep_sub (Rep.base (left i)) (Rep.base (right i))).zero h (hm i)

end Gromov.Curved.Conormal.Quadratic
end
