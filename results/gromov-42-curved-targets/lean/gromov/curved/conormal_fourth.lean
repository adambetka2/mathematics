module

public import gromov.curved.conormal_realize

@[expose] public section

/-! A change of the pure fourth derivative leaves the first three orders fixed, even with arbitrary target derivatives in the connection. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

variable {K : Type} [Field K] (p : Pol n q →+* K)
    (v : Input n q K) (a b : Fin n)

def impulse : Input n q K := fun r t =>
  v r t + if t a = 4 then setJet p v (Z r (pair a b)) else 0

def after : Pol n q →+* K := setJet p (impulse p v a b)

lemma before (r : Fin q) (t : MI n) (ht : t a < 4) :
    after p v a b (coord r t) = setJet p v (coord r t) := by
  by_cases h : t = 0
  · simp [after,setJet,freeze,letters,coord,h]
  rw [after,at_coord p _ r h,at_coord p _ r h,impulse,ite_eq_right (ne_of_lt ht),add_zero]

lemma same1 (r : Fin q) (i : Fin n) :
    after p v a b (U r i) = setJet p v (U r i) :=
  before p v a b r _ (by simp [unitMI]; split <;> decide)

lemma same2 (r : Fin q) (i j : Fin n) :
    after p v a b (coord r (unitMI i + unitMI j)) = setJet p v (coord r (unitMI i + unitMI j)) :=
  before p v a b r _ (by simp [unitMI]; split_ifs <;> decide)

lemma same3 (r : Fin q) (i j k : Fin n) :
    after p v a b (coord r (unitMI i + unitMI j + unitMI k)) =
      setJet p v (coord r (unitMI i + unitMI j + unitMI k)) :=
  before p v a b r _ (by simp [unitMI]; split_ifs <;> decide)

lemma same_gamma (g : Component q) (t : MI q) :
    after p v a b (gamma n g t) = setJet p v (gamma n g t) := by simp [after]

lemma same0H (r : Fin q) (i j : Fin n) :
    after p v a b (H r i j) = setJet p v (H r i j) := by
  simp only [H,Γ,map_add,map_sum,map_mul,same_gamma,same1,same2]

lemma same1H (r : Fin q) (i j k : Fin n) :
    after p v a b (total q k (H r i j)) = setJet p v (total q k (H r i j)) := by
  simp only [H,Γ,map_coord,map_U,map_gamma,Derivation.leibniz,smul_eq_mul,map_add,map_sum,map_mul,
    same_gamma,same1,same2,same3]

lemma same2Γ (r : Fin q) (i j k l : Fin n) :
    after p v a b (total q l (total q k (Γ r i j))) =
      setJet p v (total q l (total q k (Γ r i j))) := by
  simp only [Γ,map_coord,map_U,map_gamma,Derivation.leibniz,smul_eq_mul,map_add,map_sum,map_mul,
    same_gamma,same1,same2,same3]

lemma fourth (r : Fin q) (i j k l : Fin n) :
    after p v a b (total q l (total q k (H r i j))) =
      setJet p v (total q l (total q k (H r i j))) +
        if i = a ∧ j = a ∧ l = a ∧ k = a then setJet p v (Z r (pair a b)) else 0 := by
  have hh : (unitMI i + unitMI j + unitMI k + unitMI l) a = 4 ↔
      i = a ∧ j = a ∧ l = a ∧ k = a := by
    simp only [unitMI,Pi.add_apply]
    split_ifs <;> grind
  simp only [H,map_add,map_coord,same2Γ]
  rw [after,at_coord _ _ _ (inc_ne _ _),at_coord _ v _ (inc_ne _ _),impulse,add_right_comm]
  simp only [hh]

lemma frame0 (r : Fin q) (t : Tag n) : after p v a b (Z r t) = setJet p v (Z r t) := by
  rcases t with j|s
  · rw [Z_left,same1]
  rw [Z_right]
  split <;> simp only [map_add,map_zero,same0H]

lemma frame1 (r : Fin q) (i : Fin n) (t : Tag n) :
    after p v a b (Z1 r i t) = setJet p v (Z1 r i t) := by
  unfold Z1 horizontal
  rw [Derivation.restrictScalars_apply]
  rcases t with j|s
  · rw [Z_left,map_U,same2]
  rw [Z_right]
  split <;> simp only [map_add,map_zero,same1H]

lemma diag_eq (s : SymSlot n) :
    ((.inr s : Tag n) = pair a a) ↔ s.out.1 = a ∧ s.out.2 = a := by
  simp only [pair,Sum.inr.injEq]
  conv_lhs => lhs; rw [← Sym2.mk_fst_out_snd_out s]
  simp only [Sym2.eq_iff, or_self]

lemma frame2 (r : Fin q) (i j : Fin n) (t : Tag n) :
    after p v a b (Z2 r i j t) = setJet p v (Z2 r i j t) +
      (if t = pair a a then (if i = a ∧ j = a then setJet p v (Z r (pair a b)) else 0) else 0) := by
  simp only [Z2,Z1,horizontal,Derivation.restrictScalars_apply]
  rcases t with k|s
  · rw [Z_left,map_U,map_coord,same3,ite_eq_right (by simp [pair]),add_zero]
  rw [Z_right]
  by_cases hh : s.out.1 = s.out.2
  · rw [ite_eq_left hh,add_zero,fourth]
    simp only [diag_eq,hh,and_self]
    split_ifs <;> grind
  have hn : (Sum.inr s : Tag n) ≠ pair a a :=
    fun he => hh (((diag_eq a s).mp he).1.trans ((diag_eq a s).mp he).2.symm)
  simp only [ite_eq_right hh,map_add,fourth,ite_eq_right hn,add_zero]
  split_ifs <;> grind

theorem twist (hr : Ray (setJet p v)) : Twist (setJet p v) (after p v a b) a b := by
  refine ⟨hr,fun r z => ?_,fun r i z => ?_,fun r i j => ?_⟩
  · simp only [read,frame0]
  · simp only [read,frame1]
  simp only [read,frame2,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,eye_pair,mul_one]
  by_cases h : i = a ∧ j = a
  · simp only [jump,ite_eq_left h]
    exact congrArg (_ + ·) (read_single (β := setJet p v) r (pair a b)).symm
  simp only [jump,ite_eq_right h,Pi.zero_apply,mul_zero,Finset.sum_const_zero]

end Ambient

end Gromov.Curved.Conormal
end
