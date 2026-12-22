module

public import Gromov.Physics.Antipodal.Alternating

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

abbrev Color (m : ℕ) := Fin m × Bool
variable {m : ℕ}

def turn (a : Color m) : Color m := (a.1,!a.2)
def legal (l : List (Color m)) := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b

theorem legal_sub {l k : List (Color m)} (h : legal l) (hk : k ⊆ l) : legal k :=
  fun a ha b hb => h a (hk ha) b (hk hb)

def indices (l : List (Color m)) : Set (Fin m) := {i | ∃ b, (i,b) ∈ l}
def plus (l : List (Color m)) := ∃ h : (indices l).Nonempty, (Classical.choose h,true) ∈ l

theorem plus_perm {l k : List (Color m)} (h : l.Perm k) : plus l ↔ plus k := by
  have he : indices l = indices k := Set.ext fun i => exists_congr fun _ => h.mem_iff
  unfold plus
  rw [he]
  exact exists_congr fun _ => h.mem_iff

theorem turned_mem {l : List (Color m)} {i : Fin m} {b : Bool} :
    (i,b) ∈ l.map turn ↔ (i,!b) ∈ l := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨j,c⟩,hj,he⟩
    change (j,!c) = (i,b) at he
    cases he
    simpa
  · exact fun h => ⟨(i,!b),h,by simp [turn]⟩

theorem plus_turn {l : List (Color m)} (hl : l ≠ []) (hs : legal l) :
    plus (l.map turn) ↔ ¬ plus l := by
  have he : indices (l.map turn) = indices l := by
    ext i
    change (∃ b, (i,b) ∈ l.map turn) ↔ _
    exact ⟨fun ⟨b,hb⟩ => ⟨!b,turned_mem.mp hb⟩,fun ⟨b,hb⟩ =>
      ⟨!b,turned_mem.mpr (by simpa using hb)⟩⟩
  have hn : (indices l).Nonempty := by
    obtain ⟨⟨i,b⟩,k,rfl⟩ := List.exists_cons_of_ne_nil hl
    exact ⟨i,b,by simp⟩
  unfold plus
  rw [he]
  constructor
  · rintro ⟨h,hh⟩ ⟨g,hg⟩
    have hu := hs _ (turned_mem.mp hh) _ hg rfl
    simp at hu
  · intro h
    obtain ⟨b,hb⟩ := Classical.choose_spec hn
    cases b
    · exact ⟨hn,turned_mem.mpr hb⟩
    · exact (h ⟨hn,hb⟩).elim

end Gromov.Physics.Antipodal
