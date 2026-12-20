module
public import wave3.homotopy_classes.reindex
public import wave3.homotopy_classes.realize
public import Mathlib.Data.Sym.Card
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori
open scoped ContDiff
variable {I J K : Type} {ρ : J → Slot I} {σ : K → Slot I}

/-- Forget only the order of the two derivative indices. -/
def unorderedSlot : Slot I → I ⊕ Sym2 I
  | .inl i => .inl i
  | .inr (i,j) => .inr s(i,j)

lemma slot_surjective : Function.Surjective (unorderedSlot (I := I)) := by
  rintro (i|u)
  · exact ⟨.inl i,rfl⟩
  exact Sym2.inductionOn u fun i j => ⟨.inr (i,j),rfl⟩

lemma covers_iff : Covers σ ↔ Function.Surjective (unorderedSlot ∘ σ) := by
  constructor
  · intro h
    rintro (i|u)
    · obtain ⟨k,hk⟩ := h.1 i
      exact ⟨k,by rw [Function.comp_apply,hk]; rfl⟩
    refine Sym2.inductionOn u fun i j => ?_
    obtain ⟨k,hk|hk⟩ := h.2 i j
    · exact ⟨k,by rw [Function.comp_apply,hk]; rfl⟩
    exact ⟨k,by rw [Function.comp_apply,hk,unorderedSlot,Sym2.eq_swap]⟩
  · intro h
    constructor
    · intro i
      obtain ⟨k,hk⟩ := h (.inl i)
      refine ⟨k,?_⟩
      cases he : σ k <;> simp [he,unorderedSlot] at hk ⊢
      exact hk
    · intro i j
      obtain ⟨k,hk⟩ := h (.inr s(i,j))
      refine ⟨k,?_⟩
      rcases he : σ k with u|⟨a,b⟩ <;> simp [he,unorderedSlot] at hk ⊢
      exact hk

lemma slot_card (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (I ⊕ Sym2 I) = Fintype.card I * (Fintype.card I + 3) / 2 := by
  rw [Fintype.card_sum,Sym2.card,Nat.choose_two_right,Nat.add_sub_cancel]
  generalize Fintype.card I = n
  rw [show n*(n+3) = (n+1)*n + 2*n by ring]
  omega

theorem exists_order (I K : Type) [Fintype I] [Fintype K]
    (hK : Fintype.card K = Fintype.card I * (Fintype.card I + 3) / 2) :
    ∃ σ : K → Slot I, Covers σ := by
  classical
  let e : K ≃ I ⊕ Sym2 I := Fintype.equivOfCardEq (hK.trans (slot_card I).symm)
  choose σ hσ using fun k => slot_surjective (e k)
  exact ⟨σ,covers_iff.mpr (by rw [show unorderedSlot ∘ σ = e from funext hσ]; exact e.surjective)⟩

variable [Fintype I] [DecidableEq I]

lemma same_entry {a b : Slot I} (h : unorderedSlot a = unorderedSlot b)
    {f : Space I → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space I) : entry f x a = entry f x b := by
  rcases a with i|⟨i,j⟩ <;> rcases b with u|⟨u,v⟩ <;>
    simp [unorderedSlot] at h
  · rw [h]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact H_sym hf i j x

variable [Fintype J] [Fintype K]

theorem orders (hρ : Covers ρ) (hσ : Covers σ)
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 3) / 2)
    (hK : Fintype.card K = Fintype.card I * (Fintype.card I + 3) / 2) :
    ∃ e : K ≃ J, ∀ k (f : Space I → ℝ), ContDiff ℝ ∞ f →
      ∀ x, entry f x (σ k) = entry f x (ρ (e k)) := by
  let r := Equiv.ofBijective (unorderedSlot ∘ ρ) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨covers_iff.mp hρ,hJ.trans (slot_card I).symm⟩)
  let t := Equiv.ofBijective (unorderedSlot ∘ σ) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨covers_iff.mp hσ,hK.trans (slot_card I).symm⟩)
  refine ⟨t.trans r.symm,fun k f hf x => same_entry ?_ hf x⟩
  exact (r.apply_symm_apply (t k)).symm

theorem null_order [DecidableEq J] [DecidableEq K] {F : J → Space I → ℝ}
    (hρ : Covers ρ) (hσ : Covers σ)
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 3) / 2)
    (hK : Fintype.card K = Fintype.card I * (Fintype.card I + 3) / 2)
    (hf : ∀ i, Periodic (F i)) (hn : Null (frame ρ F)) :
    ∃ G : K → Space I → ℝ, (∀ i, Periodic (G i)) ∧ Null (frame σ G) := by
  obtain ⟨e,he⟩ := orders hρ hσ hJ hK
  refine ⟨F ∘ e,fun i => hf (e i),?_⟩
  convert hn.reindex e e using 1
  funext x
  ext i j
  exact he j _ (hf (e i)).smooth x
end Wave3.Classes
