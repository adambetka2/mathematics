module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

abbrev Bit := ZMod 2
abbrev Form (X : Type) := List X → Bit
variable {X Y : Type}

@[simp] theorem twice (a : Bit) : a+a = 0 := by
  rw [← two_mul,show (2 : Bit) = 0 by decide,zero_mul]

def front (x : X) (c : Form X) : Form X := fun l => c (x::l)
def pull (f : X → Y) (c : Form Y) : Form X := fun l => c (l.map f)

def d : Form X → Form X
  | _, [] => 0
  | c, x::l => c l + d (front x c) l

theorem front_d (x : X) (c : Form X) : front x (d c) = c + d (front x c) := by
  funext l; rw [front,d,Pi.add_apply]

theorem d_add (c b : Form X) : d (c+b) = d c + d b := by
  funext l
  induction l generalizing c b with
  | nil => simp [d]
  | cons x l ih =>
    have he : front x (c+b) = front x c + front x b := rfl
    simp only [d,Pi.add_apply,he,ih]
    abel

theorem d_zero : d (0 : Form X) = 0 := by
  funext l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [d,show front x (0:Form X) = 0 from rfl,ih]
    simp

theorem dd (c : Form X) : d (d c) = 0 := by
  funext l
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    rw [d,front_d,d_add,Pi.add_apply,ih]
    simp

theorem d_pull (f : X → Y) (c : Form Y) : d (pull f c) = pull f (d c) := by
  funext l
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    rw [d,show front x (pull f c) = pull f (front (f x) c) from rfl,ih]
    rfl

theorem d_agree {c b : Form X} {l : List X} (h : ∀ k ⊆ l, c k = b k) : d c l = d b l := by
  induction l generalizing c b with
  | nil => rfl
  | cons x l ih =>
    rw [d,d,h l (List.subset_cons_of_subset _ (List.Subset.refl _))]
    exact congrArg (_ + ·) (ih (c := front x c) (b := front x b)
      fun k hk => h _ (List.cons_subset_cons _ hk))

end Gromov.Physics.Antipodal
