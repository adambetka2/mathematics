module
public import wave3.jet_dimension.statement

@[expose] public section
noncomputable section
namespace Wave3.JetDimension
open Gromov Gromov.Jets HigherOrderPDE HigherOrderPDE.HigherIsometric HigherOrderPDE.Waring
variable {n q k : ℕ}

abbrev Input (n q k : ℕ) := (Fin q × Box n (k+2)) → ℝ

def pad (u : Input n q k) : Jet n (Fin q) ℝ := fun r a =>
  if h : ∀ i, a i < k+2 then u (r, fun i => ⟨a i,h i⟩) else 0

def cutJet (k : ℕ) (z : Jet n (Fin q) ℝ) : Input n q k :=
  fun p => z p.1 (coord p.2)

lemma agrees (z : Jet n (Fin q) ℝ) (r : Fin q) (a : Box n k) (b : MI n)
    (hb : ∀ i, b i ≤ coord a i + 2) : pad (cutJet k z) r b = z r b := by
  have h (i : Fin n) : b i < k+2 := lt_of_le_of_lt (hb i) (Nat.add_lt_add_right (a i).isLt _)
  simp only [pad, dite_eq_left h]
  rfl

lemma product_agrees (f g f' g' : Scalar n ℝ) (a : MI n)
    (hf : ∀ b, b ≤ a → f b = f' b) (hg : ∀ b, b ≤ a → g b = g' b) :
    times f g a = times f' g' a := by
  rw [times_agree f g g' a hg,times_symm,times_agree g' f f' a hf,times_symm]

lemma gram_cut (z : Jet n (Fin q) ℝ) (a : Box n k) (I : Fin 4 → Fin n) :
    gram (pad (cutJet k z)) I (coord a) = gram z I (coord a) := by
  apply Finset.sum_congr rfl
  intro r _
  apply product_agrees <;> intro b hb <;> apply agrees z r a <;> intro i <;>
    have hbi : b i ≤ coord a i := hb i <;> simp only [Pi.add_apply,unitMI] <;> split_ifs <;> omega

theorem factor (z : Jet n (Fin q) ℝ) (k : ℕ) :
    observe k (pad (cutJet k z)) = observe k z := by
  funext ⟨t,a⟩
  cases t with
  | inl t =>
    simp only [observe,rows]
    apply Finset.sum_congr rfl
    intro r _
    apply product_agrees <;> intro b hb <;> apply agrees z r a <;> intro i <;>
      have hbi : b i ≤ coord a i := hb i <;> simp only [Pi.add_apply,unitMI] <;> split_ifs <;> omega
  | inr t => simp only [observe,rows,gram_cut]

lemma diff_times {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → Scalar n ℝ) (a : MI n)
    (hf : ∀ b, Differentiable ℝ fun u => f u b)
    (hg : ∀ b, Differentiable ℝ fun u => g u b) :
    Differentiable ℝ fun u => times (f u) (g u) a := by
  induction a using mi_induction generalizing f g with
  | base => simp only [times_zero]; exact (hf 0).mul (hg 0)
  | step a i ih =>
    simp only [times_next]
    exact (ih (fun u => delta i (f u)) g (fun b => hf _) hg).add
      (ih f (fun u => delta i (g u)) hf (fun b => hg _))

lemma diff_pad (r : Fin q) (a : MI n) :
    Differentiable ℝ fun u : Input n q k => pad u r a := by
  unfold pad
  by_cases h : ∀ i, a i < k+2
  · simp only [dite_eq_left h]; exact differentiable_apply _
  · simp only [dite_eq_right h]; exact differentiable_const _

lemma diff_gram (I : Fin 4 → Fin n) (a : MI n) :
    Differentiable ℝ fun u : Input n q k => gram (pad u) I a := by
  unfold gram
  apply Differentiable.fun_sum
  intro r _
  apply diff_times <;> intro b <;> apply diff_pad

theorem diff_observe : Differentiable ℝ fun u : Input n q k => observe k (pad u) := by
  apply differentiable_pi.mpr
  rintro ⟨t,a⟩
  cases t with
  | inl t =>
    simp only [observe,rows]
    apply Differentiable.fun_sum
    intro r _
    apply diff_times <;> intro b <;> apply diff_pad
  | inr t =>
    simp only [observe,rows]
    exact (differentiable_const _).mul (((diff_gram _ _).add (diff_gram _ _)).add (diff_gram _ _))

theorem dense_missing (hq : q < qThreshold n) (hk : (q+1)*n*2 < k) :
    Dense (Set.range (observe (n := n) (q := q) k))ᶜ := by
  have hd : Module.finrank ℝ (Input n q k) < Module.finrank ℝ (Data n k) := by
    have hc : Fintype.card (Rows n) = qThreshold n := by
      simp only [Rows,Fintype.card_sum,SymSlotP,Sym.card_sym_eq_multichoose,
        Fintype.card_fin,Nat.multichoose_eq,qThreshold,symDim]
    simp only [Input,Data,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,hc,Box,
      Fintype.card_fun,Fintype.card_fin]
    exact (box_gap q 2 n k hk).trans_le (Nat.mul_le_mul_right _ hq)
  apply (diff_observe.dense_compl_range_of_finrank_lt_finrank hd).mono
  exact Set.compl_subset_compl.mpr (by rintro _ ⟨z,rfl⟩; exact ⟨cutJet k z,factor z k⟩)

theorem gromov74 : Bound := by
  intro n q k hk h
  by_contra! hq
  obtain ⟨_,ha,hb⟩ := (dense_missing hq hk).inter_open_nonempty _ isOpen_interior h
  exact hb (interior_subset ha)
end Wave3.JetDimension
