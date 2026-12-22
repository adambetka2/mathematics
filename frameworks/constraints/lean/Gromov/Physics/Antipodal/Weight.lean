module

public import Gromov.Physics.Antipodal.Color

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

open Classical
variable {m : ℕ}

def weight (m : ℕ) : ℕ → Form (Color m)
  | 0 => fun l => if l = [] then 1 else 0
  | k+1 => fun l => if plus l then d (weight m k) l else 0

theorem alt (m k : ℕ) : Alt (weight m k) := by
  induction k with
  | zero =>
    constructor
    · intro l t h
      have he : l = [] ↔ t = [] := by simpa using
        (show l.length = 0 ↔ t.length = 0 by rw [h.length_eq])
      simp only [weight,he]
    · intro l hl
      have hn : l ≠ [] := by rintro rfl; simp at hl
      simp [weight,hn]
  | succ k ih =>
    constructor
    · intro l t h
      simp only [weight,plus_perm h,ih.d_perm h]
    · intro l hl
      simp [weight,ih.d_zero _ hl]

theorem degree (m k : ℕ) : Degree k (weight m k) := by
  induction k with
  | zero =>
    intro l hl
    have hn : l ≠ [] := by rintro rfl; simp at hl
    simp [weight,hn]
  | succ k ih =>
    intro l hl
    simp [weight,ih.derivative l hl]

theorem split_step {l : List (Color m)} (hl : legal l) (k : ℕ)
    (he : d (weight m k) l = d (weight m k) (l.map turn)) :
    weight m (k+1) l + weight m (k+1) (l.map turn) = d (weight m k) l := by
  by_cases hn : l = []
  · subst l; simp [weight,d]
  by_cases hp : plus l
  · simp [weight,hp,plus_turn hn hl]
  · simp [weight,hp,plus_turn hn hl,he]

theorem split_weight {l : List (Color m)} (hl : legal l) (k : ℕ) :
    weight m (k+1) l + weight m (k+1) (l.map turn) = d (weight m k) l := by
  induction k generalizing l with
  | zero =>
    apply split_step hl
    have he : pull turn (weight m 0) = weight m 0 := by
      funext a
      simp [pull,weight]
    change _ = pull turn (d (weight m 0)) l
    rw [← d_pull,he]
  | succ k ih =>
    apply split_step hl
    have he := d_agree (l := l)
      (c := weight m (k+1) + pull turn (weight m (k+1))) (b := d (weight m k))
      (fun a ha => ih (legal_sub hl ha))
    rw [d_add,d_pull,Pi.add_apply,dd,Pi.zero_apply] at he
    change _ + d (weight m (k+1)) (l.map turn) = 0 at he
    exact add_right_cancel (he.trans (twice _).symm)

theorem top_zero {l : List (Color m)} (hl : legal l) : d (weight m m) l = 0 := by
  by_cases hn : l.Nodup
  · have hb := (hn.map_on (f := Prod.fst) hl).length_le_card
    simp only [List.length_map,Fintype.card_fin] at hb
    exact (degree m m).derivative l (by omega)
  exact (alt m m).d_zero l hn

end Gromov.Physics.Antipodal
