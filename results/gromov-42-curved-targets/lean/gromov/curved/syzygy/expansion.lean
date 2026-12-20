module

public import gromov.curved.background.metric

@[expose] public section

/-! One scalar differential relation on the adjoint rows. Differentiating the map variables reads off its principal part. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Syzygy

open Gromov.Jets Ambient Ambient.Graded Adjoint Descent MvPolynomial
open Gromov.Jets.RealChart
variable {n q : ℕ} {P : Ideal (Pol n q)}
    {t : Universal.Index n q} {a : MI n} {v : Row n q}

def jetRow (t : Universal.Index n q) : Row n q :=
  word (next q) (word_exists t.2).choose (row t.1)

lemma in_module (t : Universal.Index n q) : jetRow t ∈ equations row := by
  unfold jetRow
  induction (word_exists t.2).choose with
  | nil => exact word_mem row t.1 []
  | cons i l ih => exact equations_closed _ i _ ih

lemma constant (r : Fin q) : ∃ v, low (n := n) (q := q) v ∧
    row r = principal coord (units q) r 0 + v := by
  choose v hv he using fun s : SymSlot n => low_second (n := n) r s
  refine ⟨_,Low.add (Low.sum Finset.univ hv) (Low.sum Finset.univ (low_first r)),?_⟩
  rw [← packed,Fintype.sum_sum_type]
  simp only [he,Finset.sum_add_distrib,principal,zero_add]
  abel

lemma expand_word (r : Fin q) (l : List (Fin n)) :
    ∃ v, Low (layer n q) (units q) (order l) v ∧
      word (next q) l (row r) = principal coord (units q) r (order l) + v := by
  induction l with
  | nil => rw [show order ([] : List (Fin n)) = 0 by ext; simp [order]]; exact constant r
  | cons i l ih =>
    obtain ⟨v,hv,he⟩ := ih
    let a := order l
    let g := fun s => coord r (a + pairIndex s) • units q s (0 + unitMI i)
    have hg : Low (layer n q) (units q) (a + unitMI i) (∑ s, g s) := by
      refine Low.sum _ fun s => .term _ _ _ ?_ ?_
      · rw [deg_step]
        exact (data n q).coeff _ _ _
      · intro j
        simp only [Pi.add_apply,Pi.zero_apply]
        omega
    rw [order_cons]
    refine ⟨_,hg.add (advance (data n q) hv i),?_⟩
    have hh : next q i (principal coord (units q) r a) =
        principal coord (units q) r (a + unitMI i) + ∑ s, g s := by
      simp only [principal,map_sum,next_product,(data n q).shiftX,Graded.shift,g,Finset.sum_add_distrib]
      simp_rw [add_right_comm a (unitMI i)]
    rw [word,he,map_add,hh,add_assoc]

lemma expansion (t : Universal.Index n q) :
    ∃ v, Low (layer n q) (units q) t.2 v ∧
      jetRow t = principal coord (units q) t.1 t.2 + v := by
  have h := expand_word t.1 (word_exists t.2).choose
  rwa [show order (word_exists t.2).choose = t.2 from funext (word_exists t.2).choose_spec] at h

def probe (t : Universal.Index n q) : Row n q →+ Row n q :=
  Finsupp.mapRange.addMonoidHom (pderiv (R := ℝ) (Sum.inl t : Address n q)).toLinearMap.toAddMonoidHom

lemma product (t : Universal.Index n q) (f : Pol n q) (w : Row n q) :
    probe t (f • w) = Ambient.diff t f • w + f • probe t w := by
  apply Finsupp.ext
  intro j
  change (pderiv (.inl t)) (f * w j) =
    (pderiv (.inl t)) f * w j + f * (pderiv (.inl t)) (w j)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

lemma fixed (t : Universal.Index n q) (s : SymSlot n) (b : MI n) :
    probe t (units q s b) = 0 := by
  have h : probe t (cell q s b) = 0 := by
    simp [probe,cell,Finsupp.mapRange_single]
  unfold units
  split <;> simp [h]

lemma below {f : Pol n q} {d : ℕ} (ht : d < deg t.2) (hf : f ∈ layer n q d) :
    Ambient.diff t f = 0 := by
  change f ∈ Algebra.adjoin ℝ (generators n q d) at hf
  unfold Ambient.diff
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨b,hb,rfl⟩ := hz
    have hh : b ≠ .inl t := by intro h; subst b; exact (Nat.not_lt_of_ge hb) ht
    simp [pderiv_X,hh]
  | algebraMap a => simp
  | add z w _ _ hz hw => rw [map_add,hz,hw,add_zero]
  | mul z w _ _ hz hw => simp [Derivation.leibniz,hz,hw]

lemma lower (h : Low (layer n q) (units q) a v) (ht : deg a+1 < deg t.2) :
    probe t v = 0 := by
  induction h with
  | zero => rw [map_zero]
  | add _ _ h₁ h₂ => rw [map_add,h₁,h₂,add_zero]
  | term s b c hc _ => rw [product,below ht hc,fixed,smul_zero,zero_smul,add_zero]

def pos (j : Universal.Index n q) (s : SymSlot n) : Universal.Index n q :=
  (j.1,j.2 + pairIndex s)

lemma formula (j : Universal.Index n q) (ht : deg j.2 + 1 < deg t.2) :
    probe t (jetRow j) = ∑ s, (if pos j s = t then (1 : Pol n q) else 0) • units q s 0 := by
  obtain ⟨v,hv,h⟩ := expansion j
  rw [h,map_add,lower hv ht,add_zero,principal,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [product,fixed,smul_zero,add_zero]
  simp [Ambient.diff,Ambient.coord,pos,pderiv_X,Pi.single_apply,eq_comm]

end Gromov.Curved.Conormal.Syzygy
end
