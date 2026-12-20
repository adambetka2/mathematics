module

public import gromov.rigidity.field
public import gromov.theory_result.clear_result

@[expose] public section

/-! The differential ideal of two maps inducing the same metric. No genericity assumption enters this definition. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open MvPolynomial Gromov.Theory Gromov.Curved.Conormal
namespace Paired
variable {n q : ℕ}

abbrev Addr (n q : ℕ) := Bool × Universal.Index n q
abbrev Pol (n q : ℕ) := MvPolynomial (Addr n q) ℝ

def side (j : Bool) : Universal.RingX n q →ₐ[ℝ] Pol n q :=
  rename (fun t => (j,t))
def stream (j : Bool) (r : Fin q) (a : MI n) : Pol n q := X (j,r,a)
def rise (q : ℕ) (i : Fin n) : Derivation ℝ (Pol n q) (Pol n q) :=
  mkDerivation ℝ (fun t => stream t.1 t.2.1 (t.2.2+unitMI i))
def D (q : ℕ) (i : Fin n) : Derivation ℚ (Pol n q) (Pol n q) := (rise q i).restrictScalars ℚ

lemma shift (i : Fin n) (j : Bool) (r : Fin q) (a : MI n) :
    rise q i (stream j r a) = stream j r (a+unitMI i) :=
  mkDerivation_X _ _ _

lemma shift_side (i : Fin n) (j : Bool) (f : Universal.RingX n q) :
    D q i (side j f) = side j (Universal.total q i f) := by
  change rise q i (side j f) = _
  induction f using MvPolynomial.induction_on with
  | C a => simp [side]
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul_X f t hf =>
    rcases t with ⟨r,a⟩
    have hu : rise q i (side j (X (r,a))) = side j (Universal.total q i (X (r,a))) := by
      rw [side,rename_X,Universal.total_X,rename_X]; exact shift _ _ _ _
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,hf,hu,map_add]

theorem commute : Commutes (D (n := n) q) := by
  intro i j f
  change rise q i (rise q j f) = rise q j (rise q i f)
  induction f using MvPolynomial.induction_on with
  | C a => simp [rise]
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul_X f t hf =>
    rcases t with ⟨b,r,a⟩
    have he : rise q i (rise q j (X (b,r,a))) = rise q j (rise q i (X (b,r,a))) := by
      change rise q i (rise q j (stream b r a)) = rise q j (rise q i (stream b r a))
      rw [shift,shift,shift,shift,add_right_comm a]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,hf,he]
    ring

def change (q : ℕ) (a b : MI n) : Pol n q := gram (stream true) a b - gram (stream false) a b

inductive Consequence : Pol n q → Prop where
  | metric (i j : Fin n) : Consequence (change q (unitMI i) (unitMI j))
  | add {f g} : Consequence f → Consequence g → Consequence (f+g)
  | zero : Consequence 0
  | mul (f) {g} : Consequence g → Consequence (f*g)
  | deriv (i) {f} : Consequence f → Consequence (D q i f)

def relations (n q : ℕ) : Ideal (Pol n q) where
  carrier := {f | Consequence f}
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' := fun f _ h => .mul f h

lemma stable : Stable (D (n := n) q) (relations n q) :=
  fun i _ h => Consequence.deriv i h

variable {K : Type} [Field K] [CharZero K] [Algebra ℝ K]
    (p : Pol n q →ₐ[ℝ] K) {F : Frame n K}

def read (j : Bool) : Theory.Stream n q K := fun r a => p (stream j r a)

lemma chain (h : ∀ i r, F.D i (p r) = p (D q i r)) (j : Bool) :
    Theory.Chain F (read p j) := by
  intro i r a
  rw [read,h,D,Derivation.restrictScalars_apply,shift]
  rfl

omit [CharZero K] in
lemma eval_change (a b : MI n) :
    p (change q a b) = gram (read p true) a b - gram (read p false) a b := by
  simp only [change,gram,read,map_sub,map_sum,map_mul]

theorem formal (hn : 2 ≤ n) (hq : q < slots n)
    {a b : MI n} (ha : a ≠ 0) (hb : b ≠ 0) :
    GenericZero (D q) (relations n q) (side false) (change q a b) := by
  intro L hL hz hA p F hI hF hm
  have he : Equal (read p false) (read p true) := by
    intro i j
    have hh : p (change q (unitMI i) (unitMI j)) = 0 := hI (Consequence.metric i j)
    rw [eval_change] at hh
    exact (sub_eq_zero.mp hh).symm
  have hx : Mobile (read p false) := by
    simp only [side,rename_X] at hm
    exact hm
  rw [eval_change]
  exact sub_eq_zero.mpr (same_gram hn hq (chain p hF _) (chain p hF _) hx he ha hb)

end Paired

end Gromov.Rigidity
end
