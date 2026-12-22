module

public import Gromov.Physics.Antipodal.Faces

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

variable {X Y : Type}

def prism (g h : X → Y) : Form Y → Form X
  | _, [] => 0
  | c, x::l => c (g x :: h x :: l.map h) + prism g h (front (g x) c) l

theorem prism_add (g h : X → Y) (c b : Form Y) :
    prism g h (c+b) = prism g h c + prism g h b := by
  funext l
  induction l generalizing c b with
  | nil => simp [prism]
  | cons x l ih =>
    have he : front (g x) (c+b) = front (g x) c + front (g x) b := rfl
    simp only [prism,Pi.add_apply,he,ih]
    abel

theorem front_prism (g h : X → Y) (c : Form Y) (x : X) :
    front x (prism g h c) =
      pull h (front (h x) (front (g x) c)) + prism g h (front (g x) c) := by
  funext l
  rfl

theorem prism_law (g h : X → Y) (c : Form Y) :
    prism g h (d c) + d (prism g h c) = pull g c + pull h c := by
  funext l
  induction l generalizing c with
  | nil => exact (zero_add (0:Bit)).trans (twice (c [])).symm
  | cons x l ih =>
    have hu := ih (front (g x) c)
    simp only [Pi.add_apply] at hu ⊢
    conv_lhs =>
      rhs
      rw [d,front_prism,d_add,d_pull,Pi.add_apply]
    rw [prism,front_d,prism_add,Pi.add_apply,d,d]
    change c (h x::l.map h) + (front (g x) c (l.map h) + d _ (l.map h)) +
      (prism g h c l + prism g h (d (front (g x) c)) l) +
      (prism g h c l + (d _ (l.map h) + d (prism g h (front (g x) c)) l)) =
      front (g x) c (l.map g) + c (h x::l.map h)
    let e := d (front (h x) (front (g x) c)) (l.map h)
    calc
      _ = (prism g h (d (front (g x) c)) l + d (prism g h (front (g x) c)) l) +
          c (h x::l.map h) + front (g x) c (l.map h) +
          (prism g h c l + prism g h c l) + (e+e) := by unfold e; abel
      _ = _ := by
        rw [hu,twice,twice,add_zero,add_zero]
        change front (g x) c (l.map g) + front (g x) c (l.map h) + _ + _ = _
        rw [add_right_comm _ (c (h x::l.map h)),add_assoc _ (front (g x) c (l.map h)) (front (g x) c (l.map h)),twice,add_zero]

theorem prism_agree (g h : X → Y) {c b : Form Y} {l : List X}
    (he : ∀ k, (∀ y ∈ k, ∃ x ∈ l, y = g x ∨ y = h x) → c k = b k) :
    prism g h c l = prism g h b l := by
  induction l generalizing c b with
  | nil => rfl
  | cons x l ih =>
    rw [prism,prism]
    congr 1
    · apply he
      simp only [List.mem_cons,List.mem_map]
      rintro y (rfl|rfl|⟨z,hz,rfl⟩)
      · exact ⟨x,Or.inl rfl,Or.inl rfl⟩
      · exact ⟨x,Or.inl rfl,Or.inr rfl⟩
      · exact ⟨z,Or.inr hz,Or.inr rfl⟩
    · apply ih
      intro k hk
      apply he
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨x,by simp,Or.inl rfl⟩
      obtain ⟨z,hz,hzy⟩ := hk y hy
      exact ⟨z,List.mem_cons_of_mem _ hz,hzy⟩

end Gromov.Physics.Antipodal
