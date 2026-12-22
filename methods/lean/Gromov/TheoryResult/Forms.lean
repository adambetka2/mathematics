module

public import Gromov.TheoryResult.Comparison
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

variable {n q : ℕ} {S K : Type} [Field K] [CharZero K]

abbrev Diff (K : Type) [Field K] [CharZero K] := Derivation ℚ K K
abbrev Form (K : Type) [Field K] [CharZero K] := Diff K →+ K

def d : K →+ Form K where
  toFun x := {
    toFun := fun δ => δ x
    map_zero' := by simp
    map_add' := by intros; simp }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

@[simp] lemma d_apply (x : K) (δ : Diff K) : d x δ = δ x := rfl
lemma d_mul (x y : K) : d (x*y) = x • d y + y • d x := by
  ext δ
  simp [Derivation.leibniz]

def act (D : Diff K) : Form K →+ Form K where
  toFun v := {
    toFun := fun δ => D (v δ) - v ⁅D,δ⁆
    map_zero' := by simp
    map_add' := by intros; simp [lie_add]; abel }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; abel

lemma act_smul (D : Diff K) (a : K) (v : Form K) :
    act D (a • v) = D a • v + a • act D v := by
  ext δ
  simp [act,Derivation.leibniz]
  ring

@[simp] lemma act_d (D : Diff K) (x : K) : act D (d x) = d (D x) := by
  ext δ
  simp [act,Derivation.commutator_apply]

lemma act_comm (D E : Diff K) (h : ∀ x, D (E x) = E (D x)) (v : Form K) :
    act D (act E v) = act E (act D v) := by
  have he : ⁅D,E⁆ = 0 := by ext x; simp [Derivation.commutator_apply,h]
  ext δ
  have hh : ⁅D,⁅E,δ⁆⁆ = ⁅E,⁅D,δ⁆⁆ := by rw [leibniz_lie,he,zero_lie,zero_add]
  simp only [act,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sub,h,hh]
  abel

structure Frame (n : ℕ) (K : Type) [Field K] [CharZero K] where
  D : Fin n → Diff K
  commute : ∀ i j x, D i (D j x) = D j (D i x)

namespace Frame
variable (F : Frame n K)

def word : List (Fin n) → Form K → Form K
  | [], v => v
  | i::l, v => act (F.D i) (word l v)

lemma perm {l m : List (Fin n)} (hp : l.Perm m) (v : Form K) : F.word l v = F.word m v := by
  induction hp with
  | nil => rfl
  | cons i _ ih => rw [word,word,ih]
  | swap i j l => simp only [word]; exact act_comm _ _ (F.commute j i) _
  | trans _ _ ih ih' => exact ih.trans ih'

def jet (v : Form K) (a : MI n) := F.word (word_exists a).choose v

@[simp] lemma jet_zero (v : Form K) : F.jet v 0 = v := by
  apply F.perm (m := [])
  exact List.perm_iff_count.mpr fun i => by simp [(word_exists (0 : MI n)).choose_spec]

lemma jet_step (v : Form K) (a : MI n) (i : Fin n) :
    F.jet v (a+unitMI i) = act (F.D i) (F.jet v a) := by
  have hp : (word_exists (a+unitMI i)).choose.Perm (i::(word_exists a).choose) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [(word_exists _).choose_spec]
    by_cases e : j = i
    · subst j; simp [unitMI,(word_exists a).choose_spec]
    · simp [unitMI,(word_exists a).choose_spec,e,Ne.symm e]
  rw [jet,F.perm hp,word]
  rfl

@[simp] lemma jet_unit (v : Form K) (i : Fin n) :
    F.jet v (unitMI i) = act (F.D i) v := by simpa using F.jet_step v 0 i

def system (u : S → Form K) (w : S → ℕ) : System n S K (Form K) where
  D := F.D
  T i := act (F.D i)
  rule i := act_smul (F.D i)
  u s := F.jet (u s)
  shift i s a := (F.jet_step (u s) a i).symm
  weight := w

end Frame

end Gromov.Theory
end
