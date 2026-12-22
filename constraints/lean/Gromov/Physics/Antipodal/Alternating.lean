module

public import Gromov.Physics.Antipodal.Faces

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

variable {X : Type}

structure Alt (c : Form X) : Prop where
  perm : ∀ {l k}, List.Perm l k → c l = c k
  repeat_zero : ∀ l, ¬ l.Nodup → c l = 0

variable {c : Form X}

theorem Alt.front (h : Alt c) (x : X) : Alt (Antipodal.front x c) :=
  ⟨fun hp => h.perm (hp.cons x),fun _ hl =>
    h.repeat_zero _ fun hh => hl (List.nodup_cons.mp hh).2⟩

theorem Alt.d_perm (h : Alt c) {l k} (hp : List.Perm l k) : d c l = d c k := by
  induction hp generalizing c with
  | nil => rfl
  | cons x hp ih => rw [d,d,h.perm hp,ih (h.front x)]
  | swap x y l =>
    have he : Antipodal.front x (Antipodal.front y c) =
        Antipodal.front y (Antipodal.front x c) :=
      funext fun _ => h.perm (List.Perm.swap _ _ _)
    simp only [d,he]
    change c (x::l) + (c (y::l) + _) = c (y::l) + (c (x::l) + _)
    abel
  | trans _ _ ih ih' => exact (ih h).trans (ih' h)

theorem Alt.d_zero (h : Alt c) (l : List X) (hl : ¬ l.Nodup) : d c l = 0 := by
  classical
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    by_cases hm : x ∈ l
    · have he : Antipodal.front x (Antipodal.front x c) = 0 := by
        funext k
        exact h.repeat_zero (x::x::k) (by simp)
      rw [h.d_perm ((List.perm_cons_erase hm).cons x),d,d,he,Antipodal.d_zero,Pi.zero_apply,
        add_zero]
      exact twice _
    · have hn : ¬ l.Nodup := fun h' => hl (List.nodup_cons.mpr ⟨hm,h'⟩)
      rw [d,h.repeat_zero _ hn,ih (h.front x) hn,add_zero]

theorem Alt.derivative (h : Alt c) : Alt (d c) := ⟨fun hp => h.d_perm hp,h.d_zero⟩

def Degree (n : ℕ) (c : Form X) : Prop := ∀ l, l.length ≠ n → c l = 0

theorem Degree.derivative {n : ℕ} (h : Degree n c) : Degree (n+1) (d c) := by
  intro l
  induction l generalizing n c with
  | nil => intro; rfl
  | cons x l ih =>
    intro hn
    rw [d,h l (by simpa using hn),zero_add]
    cases n with
    | zero =>
      have he : front x c = 0 := funext fun k => h (x::k) (by simp)
      rw [he,d_zero,Pi.zero_apply]
    | succ n =>
      exact ih (n := n) (fun k hk => h (x::k) (by simpa using hk)) (by simpa using hn)

end Gromov.Physics.Antipodal
