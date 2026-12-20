module

public import gromov.curved.graded_slice

@[expose] public section

/-! Composition to subprincipal order by the polynomial product rule. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded

variable {u v u' v' : Vec n q} {f g : Symb n q}


def rate (i : Fin n) (u : Vec n q) : Vec n q := fun s => dx (horizontal q i) (u s)

lemma pred_idx (a : MI n) (i : Fin n) (ha : a i ≠ 0) : ∃ b, a = b + unitMI i := by
  have hle : unitMI i ≤ a := by
    intro j
    by_cases hj : j = i
    · subst j; simp [unitMI]; omega
    simp [unitMI,hj]
  exact ⟨a - unitMI i,funext fun j => (Nat.sub_add_cancel (hle j)).symm⟩

lemma Pair.axis (h : Pair u v) (i : Fin n) :
    Pair ((X i : Symb n q) • u) ((X i : Symb n q) • v + rate i u) := by
  rintro (_|d)
  · refine ⟨0,Submodule.zero_mem _,fun s a ha => ?_⟩
    by_cases he : deg a = 0
    · have h0 : a i = 0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans he.le)
      simp [he,smul_eq_mul,coeff_X_mul',h0]
    simp [he]
  obtain ⟨w,hw,hl⟩ := h d
  refine ⟨next q i w,equations_closed _ _ _ hw,fun s a ha => ?_⟩
  have he : d ≤ deg a := by omega
  by_cases hz : a i = 0
  · rw [next_fixed i _ s a hz,hl s _ (by omega)]
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,coeff_X_mul',Finsupp.mem_support_iff,
      idx_val,hz,ne_eq,not_true_eq_false,ite_false,AddMonoidAlgebra.coeff_add,add_apply,zero_add,rate,dx_coeff]
    split_ifs <;> first | omega | simp
  obtain ⟨b,rfl⟩ := pred_idx a i hz
  rw [deg_step] at he
  rw [next_step,hl s _ (by rw [deg_step]; omega),hl s _ (by omega)]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,idx_add,idx_unit,AddMonoidAlgebra.coeff_add,add_apply,rate,dx_coeff,
    mul_comm (X i : Symb n q),coeff_mul_X,deg_step]
  split_ifs <;> first | omega | simp [add_comm]

def cross (f : Symb n q) (u : Vec n q) : Vec n q := ∑ i, pderiv i f • rate i u

lemma cross_axis (i : Fin n) (f : Symb n q) (u : Vec n q) :
    cross (f*X i) u = cross f ((X i : Symb n q) • u) + f • rate i u := by
  funext s
  simp only [cross,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,rate,
    dx_mul,dx_X,zero_mul,zero_add,pderiv_mul,pderiv_X,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,ite_mul,mul_ite,mul_assoc,mul_left_comm,mul_comm]

lemma Pair.apply (h : Pair u v) (f : Symb n q) :
    Pair (f • u) (f • v + cross f u) := by
  induction f using MvPolynomial.induction_on generalizing u v with
  | C a => simpa [cross] using h.const a
  | add f g hf hg =>
    have hh : cross (f+g) u = cross f u + cross g u := by
      simp only [cross,map_add,add_smul,Finset.sum_add_distrib]
    rw [add_smul,add_smul,hh,add_add_add_comm]
    exact (hf h).add (hg h)
  | mul_X f i hf =>
    rw [mul_smul,mul_smul,cross_axis,add_comm (cross _ _),← add_assoc,← smul_add]
    exact hf (h.axis i)

end Graded

end Ambient

end Gromov.Curved.Conormal
end
