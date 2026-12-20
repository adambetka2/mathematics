import dpcoloring.sheets

namespace DP
open Finset
open scoped Classical
noncomputable section

variable {q : ℕ}

-- Loop words in the oriented non-tree edges. The tree symbol 64 is permitted.
inductive Word
  | one
  | edge (i : Fin 65) (hi : i ∈ active)
  | rev (w : Word)
  | mul (u v : Word)

def Word.bit : Word → Bool
  | .one => false
  | .edge i _ => decide (i ∈ twisted)
  | .rev w => w.bit
  | .mul u v => xor u.bit v.bit

def Word.run (p : Cover q) : Word → Equiv.Perm (Lab q)
  | .one => 1
  | .edge i _ => p i
  | .rev w => (w.run p).symm
  | .mul u v => (u.run p) * (v.run p)

theorem word_action (p : Cover q) (ht : p 64 = 1) {x : Lab q} (hx : Clean p x)
    (w : Word) :
    w.run p x = (if w.bit then p 3 x else x) ∧
    w.run p (p 3 x) = (if w.bit then x else p 3 x) := by
  induction w with
  | one => exact ⟨rfl,rfl⟩
  | edge i hi => simpa only [Word.run,Word.bit,decide_eq_true_eq] using clean_transport p ht hx i hi
  | rev w ih =>
    cases hb : w.bit <;> simp only [Word.bit, Word.run, hb, Bool.false_eq_true, ↓reduceIte,
      Equiv.symm_apply_eq] at ih ⊢
    · exact ⟨ih.1.symm, ih.2.symm⟩
    · exact ⟨ih.2.symm, ih.1.symm⟩
  | mul u v hu hv =>
    cases h₁ : u.bit <;> cases h₂ : v.bit <;>
      simp only [Word.bit, Word.run, h₁,h₂,Bool.false_eq_true,↓reduceIte,
        Equiv.Perm.mul_apply] at hu hv ⊢ <;>
      simp [hu.1,hu.2,hv.1,hv.2]

abbrev Block := List Word

def passes (p : Cover q) (b : Block) (x : Lab q) := ∀ w ∈ b, w.run p x = x
def balanced (b : Block) := ∀ w ∈ b, w.bit = false
def weight (p : Cover q) (b : Block) : ℝ := ((univ.filter (passes p b)).card : ℝ)
def base (q : ℕ) (b : Block) : ℝ := if balanced b then q else 0
def D (p : Cover q) : ℝ := defect p
def F (p : Cover q) : ℝ := (fixed p).card

theorem D0 (p : Cover q) : 0 ≤ D p := Nat.cast_nonneg _
theorem F0 (p : Cover q) : 0 ≤ F p := Nat.cast_nonneg _

theorem passes_iff (p : Cover q) (ht : p 64 = 1) {x : Lab q} (hx : Clean p x)
    (b : Block) : passes p b x ↔ balanced b ∨ p 3 x = x := by
  constructor
  · intro h
    by_cases h' : balanced b
    · exact Or.inl h'
    unfold balanced at h'
    push Not at h'
    obtain ⟨w,hw,hb⟩ := h'
    have hh := h w hw
    rw [(word_action p ht hx w).1, ite_eq_left (by simpa using hb : w.bit = true)] at hh
    exact Or.inr hh
  · intro h w hw
    rw [(word_action p ht hx w).1]
    rcases h with h|h
    · simp [h w hw]
    · simp [h]

theorem weight_bound (p : Cover q) (b : Block) : 0 ≤ weight p b ∧ weight p b ≤ q := by
  unfold weight
  exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ((card_le_univ _).trans (by simp [Lab]))⟩

theorem even_error (p : Cover q) (ht : p 64 = 1) (b : Block) (hb : balanced b) :
    |weight p b - base q b| ≤ 2*D p := by
  have sub : (univ : Finset (Lab q)) ⊆ (univ.filter (passes p b)) ∪ dirt p := by
    intro x _
    by_cases h : Clean p x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(passes_iff p ht h b).mpr (.inl hb)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ, show Fintype.card (Lab q) = q by simp [Lab]] at hc
  have hh : (q : ℝ) ≤ weight p b + 2 * D p := by
    unfold weight D
    exact_mod_cast hc.trans (Nat.add_le_add_left (dirty_bound p) _)
  rw [base, ite_eq_left hb, abs_of_nonpos (sub_nonpos.mpr (weight_bound p b).2)]
  linarith

theorem odd_error (p : Cover q) (ht : p 64 = 1) (b : Block) (hb : ¬balanced b) :
    |weight p b - F p| ≤ 2*D p := by
  have h₁ : univ.filter (passes p b) ⊆ fixed p ∪ dirt p := by
    intro x hx
    by_cases h : Clean p x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
        ((passes_iff p ht h b).mp (mem_filter.mp hx).2).resolve_left hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h₂ : fixed p ⊆ univ.filter (passes p b) ∪ dirt p := by
    intro x hx
    by_cases h : Clean p x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
        (passes_iff p ht h b).mpr (.inr (mem_filter.mp hx).2)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have aux {a b : Finset (Lab q)} (h : a ⊆ b ∪ dirt p) :
      (a.card : ℝ) ≤ b.card + 2 * D p := by
    unfold D
    exact_mod_cast ((card_le_card h).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left (dirty_bound p) _)
  unfold weight F
  exact abs_le.mpr ⟨by linarith [aux h₂],by linarith [aux h₁]⟩

end
end DP
