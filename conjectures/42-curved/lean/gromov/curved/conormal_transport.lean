module

public import gromov.curved.conormal_reduction
public import gromov.curved.surface_difference

@[expose] public section

/-! Commuting vertical variations through a horizontal derivative. Moving the map value also differentiates the ambient coefficient at that value. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

def partialRate (l : Fin q) (a : MI n) : Address n q → Pol n q
  | .inl t => if t = (l,a) then 1 else 0
  | .inr (g,b) => if a = 0 then gamma n g (b + unitMI l) else 0

def side (l : Fin q) (a : MI n) : Derivation ℝ (Pol n q) (Pol n q) :=
  mkDerivation ℝ (partialRate l a)

def hit (l : Fin q) (a : MI n) := (side l a).restrictScalars ℚ

lemma side_coord (l r : Fin q) (a b : MI n) :
    side l a (coord r b) = if (r,b) = (l,a) then 1 else 0 := mkDerivation_X _ _ _

lemma side_gamma (l : Fin q) (a : MI n) (g : Component q) (b : MI q) :
    side l a (gamma n g b) = if a = 0 then gamma n g (b + unitMI l) else 0 := mkDerivation_X _ _ _

lemma side_pos (l : Fin q) {a : MI n} (ha : a ≠ 0) :
    side l a = pderiv (.inl (l,a)) := by
  apply derivation_ext
  rintro (t|⟨g,b⟩) <;> simp [side,mkDerivation_X,partialRate,pderiv_X,Pi.single_apply,ha]

lemma inc_ne (a : MI n) (i : Fin n) : a + unitMI i ≠ 0 := by
  intro h
  have he := deg_step a i
  rw [h,show deg (0 : MI n) = 0 by simp [deg]] at he
  omega

lemma coeff_shift (i : Fin n) (a : MI n) (l : Fin q) (g : Component q) (b : MI q) :
    side l (a + unitMI i) (total q i (gamma n g b)) = side l a (gamma n g b) := by
  rw [map_gamma,map_sum,side_gamma]
  simp only [Derivation.leibniz,side_gamma,inc_ne,ite_false,smul_eq_mul,mul_zero,
    add_zero,U,side_coord,Prod.mk.injEq]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · have hh : unitMI i = a + unitMI i ↔ a = 0 := by
      exact ⟨fun h => add_right_cancel (h.symm.trans (zero_add _).symm),fun he => by simp [he]⟩
    simp [hh,mul_ite]
  · intro j _ hj
    simp [hj]

lemma shift (i : Fin n) (l : Fin q) (a : MI n) (f : Pol n q) :
    hit l (a + unitMI i) (horizontal q i f) =
      horizontal q i (hit l (a + unitMI i) f) + hit l a f := by
  change side l (a + unitMI i) (total q i f) =
    total q i (side l (a + unitMI i) f) + side l a f
  have hh (t) : side l (a + unitMI i) (total q i (X t)) =
      total q i (side l (a + unitMI i) (X t)) + side l a (X t) := by
    rcases t with ⟨r,b⟩|⟨g,b⟩
    · change side _ _ (total _ _ (coord r b)) = total _ _ (side _ _ (coord r b)) + side _ _ (coord r b)
      rw [map_coord,side_coord,side_coord,side_coord]
      simp only [Prod.mk.injEq,add_left_inj]
      by_cases h : r = l ∧ b = a + unitMI i <;> simp [h]
    · change side _ _ (total _ _ (gamma n g b)) = total _ _ (side _ _ (gamma n g b)) + side _ _ (gamma n g b)
      rw [coeff_shift,side_gamma l (a + unitMI i),ite_eq_right (inc_ne a i),map_zero,zero_add]
  induction f using MvPolynomial.induction_on with
  | C a => simp [side,total]
  | add a b ha hb => simp only [map_add,ha,hb]; ring
  | mul_X a t ha => simp only [Derivation.leibniz,smul_eq_mul,map_add,ha,hh]; ring

lemma commute_low (i : Fin n) (l : Fin q) (a : MI n) (ha : a i = 0) (f : Pol n q) :
    hit l a (horizontal q i f) = horizontal q i (hit l a f) := by
  change side l a (total q i f) = total q i (side l a f)
  have hn (b : MI n) : b + unitMI i ≠ a := by
    intro he
    have := congrFun he i
    simp [unitMI,ha] at this
  have hn' : unitMI i ≠ a := by simpa using hn 0
  have hh (t) : side l a (total q i (X t)) = total q i (side l a (X t)) := by
    rcases t with ⟨r,b⟩|⟨g,b⟩
    · change side _ _ (total _ _ (coord r b)) = total _ _ (side _ _ (coord r b))
      rw [map_coord,side_coord,side_coord]
      simp only [Prod.mk.injEq,hn,and_false,ite_false]
      split <;> simp
    · change side _ _ (total _ _ (gamma n g b)) = total _ _ (side _ _ (gamma n g b))
      rw [map_gamma,side_gamma]
      by_cases he : a = 0
      · simp only [map_sum,Derivation.leibniz,side_gamma,he,ite_true,smul_eq_mul,U,side_coord,
          Prod.mk.injEq,show unitMI i ≠ 0 from he ▸ hn',and_false,ite_false,zero_mul,
          add_zero,map_gamma,add_right_comm b,mul_comm]
      simp [Derivation.leibniz,side_gamma,U,side_coord,he,hn']
  induction f using MvPolynomial.induction_on with
  | C a => simp [side,total]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a t ha => simp only [Derivation.leibniz,smul_eq_mul,map_add,ha,hh]; ring

end Ambient

end Gromov.Curved.Conormal
end
