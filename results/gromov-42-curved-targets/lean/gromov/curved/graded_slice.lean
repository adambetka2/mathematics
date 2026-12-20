module

public import gromov.curved.graded_free

@[expose] public section

/-! Keep two consecutive orders of a differential consequence. The first is a polynomial in a cotangent variable and the second records differentiation of its coefficients. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded

abbrev Symb (n q : ℕ) := MvPolynomial (Fin n) (Pol n q)
abbrev Vec (n q : ℕ) := SymSlot n → Symb n q
abbrev Pow (n : ℕ) := Fin n →₀ ℕ
def idx (a : MI n) : Pow n := Finsupp.equivFunOnFinite.symm a

@[simp] lemma idx_val (a : MI n) (i : Fin n) : idx a i = a i := by simp [idx]
@[simp] lemma idx_zero : idx (0 : MI n) = 0 := by ext; simp
@[simp] lemma idx_add (a b : MI n) : idx (a+b) = idx a + idx b := by ext; simp
@[simp] lemma idx_unit (i : Fin n) : idx (unitMI i) = Finsupp.single i 1 := by
  ext j
  simp [unitMI,Finsupp.single_apply,eq_comm]

lemma idx_inj : Function.Injective (idx (n := n)) := Finsupp.equivFunOnFinite.symm.injective

def Layer (w : Row n q) (u v : Vec n q) (d : ℕ) :=
  ∀ (s : SymSlot n) (a : MI n), d ≤ deg a + 1 → w (s,a) =
    if deg a = d then (u s).coeff (idx a)
    else if deg a + 1 = d then (v s).coeff (idx a) else 0

def Pair (u v : Vec n q) := ∀ d : ℕ, ∃ w ∈ equations row, Layer w u v d
def Lead (u : Vec n q) := ∃ v, Pair u v

variable {u v u' v' : Vec n q}

lemma Pair.zero : Pair (0 : Vec n q) 0 :=
  fun _ => ⟨0,Submodule.zero_mem _,fun s a _ => by simp⟩

lemma Pair.add (h : Pair u v) (g : Pair u' v') : Pair (u+u') (v+v') := by
  intro d
  obtain ⟨x,hx,he⟩ := h d
  obtain ⟨y,hy,hf⟩ := g d
  refine ⟨x+y,Submodule.add_mem _ hx hy,fun s a ha => ?_⟩
  rw [add_apply,he _ _ ha,hf _ _ ha]
  split_ifs <;> simp

lemma Pair.const (h : Pair u v) (r : Pol n q) : Pair ((C r : Symb n q) • u) ((C r : Symb n q) • v) := by
  intro d
  obtain ⟨x,hx,he⟩ := h d
  refine ⟨r • x,Submodule.smul_mem _ r hx,fun s a ha => ?_⟩
  rw [smul_apply,he _ _ ha]
  split_ifs <;> simp [smul_eq_mul]

lemma Pair.sub (h : Pair u v) (g : Pair u' v') : Pair (u-u') (v-v') := by
  intro d
  obtain ⟨x,hx,he⟩ := h d
  obtain ⟨y,hy,hf⟩ := g d
  refine ⟨x-y,Submodule.sub_mem _ hx hy,fun s a ha => ?_⟩
  rw [sub_apply,he _ _ ha,hf _ _ ha]
  split_ifs <;> simp

lemma inc_inj (i : Fin n) : Function.Injective (Universal.inc i) := by
  rintro ⟨s,a⟩ ⟨t,b⟩
  simp [Universal.inc]

lemma next_step (i : Fin n) (w : Row n q) (s : SymSlot n) (a : MI n) :
    next q i w (s,a+unitMI i) = horizontal q i (w (s,a+unitMI i)) + w (s,a) := by
  rw [next_apply,add_apply,Finsupp.mapRange_apply]
  exact congrArg (_ + ·) (Finsupp.mapDomain_apply_of_injective (inc_inj i) w (s,a))

lemma next_fixed (i : Fin n) (w : Row n q) (s : SymSlot n) (a : MI n) (ha : a i = 0) :
    next q i w (s,a) = horizontal q i (w (s,a)) := by
  have hn : (s,a) ∉ Set.range (Universal.inc i) := by
    rintro ⟨⟨t,b⟩,hh⟩
    have := congrFun (congrArg Prod.snd hh) i
    simp [Universal.inc,unitMI,ha] at this
  rw [next_apply,add_apply,Finsupp.mapRange_apply,
    Finsupp.mapDomain_of_notMem_range _ _ hn,add_zero]
  rfl

end Graded

end Ambient

end Gromov.Curved.Conormal
end
