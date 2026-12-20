module
public import wave3.weighted_pullbacks.statement
@[expose] public section
noncomputable section
namespace Wave3.Pullbacks
open Gromov Gromov.Jets HigherOrderPDE HigherOrderPDE.Waring
open Wave3.JetDimension (Input pad cutJet agrees product_agrees diff_times diff_pad)
variable {a d n k : ℕ} (c : Assignment a d)

def finiteMap (n k : ℕ) (u : Input n a k × Input n d k) :=
  observe c n k (pad u.1,pad u.2)

lemma factor (w : Jet n (Fin a) ℝ) (z : Jet n (Fin d) ℝ) (k : ℕ) :
    finiteMap c n k (cutJet k w,cutJet k z) = observe c n k (w,z) := by
  funext ⟨t,b⟩
  simp only [finiteMap,observe,rows]
  apply Finset.sum_congr rfl
  intro r _
  have gram (m : MI n) (hm : m ≤ coord b) :
      times (delta (repT t 0) (pad (cutJet k z) r))
        (delta (repT t 1) (pad (cutJet k z) r)) m =
      times (delta (repT t 0) (z r)) (delta (repT t 1) (z r)) m := by
    apply product_agrees <;> intro l hl <;> apply agrees z r b <;> intro i <;>
      have hli : l i ≤ coord b i := (hl.trans hm) i <;>
      simp only [Pi.add_apply,unitMI] <;> split_ifs <;> omega
  cases h : c r with
  | none => exact gram _ le_rfl
  | some i =>
    apply product_agrees _ _ _ _ _ _ gram
    intro m hm
    exact agrees w i b _ (fun j => (hm j).trans (Nat.le_add_right _ _))

lemma diff_finite : Differentiable ℝ (finiteMap c n k) := by
  apply differentiable_pi.mpr
  rintro ⟨t,b⟩
  simp only [finiteMap,observe,rows]
  apply Differentiable.fun_sum
  intro r _
  have gram (m : MI n) : Differentiable ℝ fun u : Input n a k × Input n d k =>
      times (delta (repT t 0) (pad u.2 r)) (delta (repT t 1) (pad u.2 r)) m := by
    apply diff_times <;> intro l <;> exact (diff_pad r _).comp differentiable_snd
  cases h : c r with
  | none => exact gram _
  | some i =>
    simp only [term]
    apply diff_times _ _ _ _ gram
    intro l
    exact (diff_pad i l).comp differentiable_fst

theorem dense_missing (hd : a+d < symDim n 2) (hk : (a+d+1)*n*2 < k) :
    Dense (Set.range (observe c n k))ᶜ := by
  have hdim : Module.finrank ℝ (Input n a k × Input n d k) < Module.finrank ℝ (Data n k) := by
    have hc : Fintype.card (SymSlotP n 2) = symDim n 2 := by
      simp only [SymSlotP,Sym.card_sym_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq,symDim]
    simp only [Module.finrank_prod,Input,Data,Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod,hc,Box,Fintype.card_fun,Fintype.card_fin,← Nat.add_mul]
    exact (box_gap (a+d) 2 n k hk).trans_le (Nat.mul_le_mul_right _ hd)
  apply ((diff_finite c).dense_compl_range_of_finrank_lt_finrank hdim).mono
  apply Set.compl_subset_compl.mpr
  rintro _ ⟨⟨w,z⟩,rfl⟩
  exact ⟨_,factor c w z k⟩

theorem gromov75 : Bound := by
  intro a d n k c hk h
  by_contra! hd
  obtain ⟨_,ha,hb⟩ := (dense_missing c hd hk).inter_open_nonempty _ isOpen_interior h
  exact hb (interior_subset ha)
end Wave3.Pullbacks
