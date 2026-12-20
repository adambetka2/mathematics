module

public import higher_order_pde.higher_isometric.axis.rank

@[expose] public section

/-! The entries of the four blocks of map jets are distinct variables.
At each coordinate covector we discard exactly s₁ + s₃ columns. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d : ℕ} {L : Type} [Field L] [Algebra ℝ L] [CharZero L]

abbrev Col (n : ℕ) := (SymSlotP n 1 ⊕ SymSlotP n 2) ⊕ (SymSlotP n 3 ⊕ SymSlotP n 4)
abbrev Eqn (n : ℕ) := SymSlotP n 1 ⊕ SymSlotP n 3

def removeAt (i : Fin n) : Eqn n → Col n
  | .inl a => .inr (.inl (i ::ₛ i ::ₛ a))
  | .inr a => .inr (.inr (i ::ₛ a))

lemma remove_inj (i : Fin n) : Function.Injective (removeAt i) := by
  rintro (a|a) (b|b) h <;> simp [removeAt,Sym.cons_inj_right] at * <;> assumption

def keep (i : Fin n) : Finset (Col n) :=
  Finset.univ \ Finset.univ.image (removeAt i)

theorem keep_card (i : Fin n) : (keep i).card = qThreshold n := by
  rw [keep,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ (remove_inj i)]
  simp only [Finset.card_univ,Col,Eqn,Fintype.card_sum,symSlotP_card,qThreshold]
  omega

lemma lost_iff (i : Fin n) (a : Col n) : a ∉ keep i ↔ ∃ z, removeAt i z = a := by
  simp only [keep,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not,Finset.mem_image]

/-- For distinct i and j, the jjj cubic and the jjjk quartics with k ≠ i
survive i and are discarded at j. This works even for n = 2. -/
def witness (i j k : Fin n) : Col n :=
  if k = i then .inr (.inl (j ::ₛ j ::ₛ j ::ₛ Sym.nil))
  else .inr (.inr (j ::ₛ j ::ₛ j ::ₛ k ::ₛ Sym.nil))

lemma witness_inj (i j : Fin n) : Function.Injective (witness i j) := by
  intro k l h
  unfold witness at h
  split at h <;> split at h <;> simp [Sym.cons_inj_right,Sym.cons_inj_left] at * <;> grind

lemma witness_in {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    witness i j k ∈ keep i \ keep j := by
  refine Finset.mem_sdiff.mpr ⟨?_,(lost_iff _ _).mpr ?_⟩
  · by_contra hn
    obtain ⟨(a|a),ha⟩ := (lost_iff _ _).mp hn
    · unfold witness at ha
      split at ha
      · simp only [removeAt,Sum.inr.injEq,Sum.inl.injEq] at ha
        have hi := Sym.mem_cons_self i (i ::ₛ a)
        rw [ha] at hi
        simp [Sym.mem_cons,h] at hi
      · simp [removeAt] at ha
    · unfold witness at ha
      split at ha
      · simp [removeAt] at ha
      · rename_i hki
        simp only [removeAt,Sum.inr.injEq] at ha
        have hi := Sym.mem_cons_self i a
        rw [ha] at hi
        simp [Sym.mem_cons,h,Ne.symm hki] at hi
  · unfold witness
    split
    · exact ⟨.inl (j ::ₛ Sym.nil),rfl⟩
    · exact ⟨.inr (j ::ₛ j ::ₛ k ::ₛ Sym.nil),rfl⟩

theorem separation {i j : Fin n} (h : i ≠ j) : n ≤ (keep i \ keep j).card := by
  have hh : Finset.univ.image (witness i j) ⊆ keep i \ keep j := by
    intro w hw
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hw
    exact witness_in h k
  simpa only [Finset.card_image_of_injective _ (witness_inj i j),Finset.card_univ,
    Fintype.card_fin] using Finset.card_le_card hh

def letter : Col n → MI n
  | .inl (.inl t) => miOfSlot t
  | .inl (.inr t) => miOfSlot t
  | .inr (.inl t) => miOfSlot t
  | .inr (.inr t) => miOfSlot t

theorem letter_deg (j : Col n) : deg (letter j) ≤ 4 := by
  rcases j with ((a|a)|(a|a)) <;> rw [letter,deg_miOfSlot] <;> decide

theorem letter_inj : Function.Injective (letter (n := n)) := by
  rintro ((a|a)|(a|a)) ((b|b)|(b|b)) h
  all_goals
    have d := congrArg deg h
    simp only [letter,deg_miOfSlot] at d
    first | exact (by have := miOfSlot_injective h; subst b; rfl) | omega

lemma cons_mi (i : Fin n) (t : SymSlotP n d) :
    miOfSlot (i ::ₛ t) = miOfSlot t + unitMI i := by
  ext j
  simp [miOfSlot,Sym.cons,Multiset.count_cons,unitMI,eq_comm]

end HigherOrderPDE.HigherIsometric.Axis
