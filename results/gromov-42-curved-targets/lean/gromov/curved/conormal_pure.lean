module

public import gromov.curved.conormal_system

@[expose] public section

/-! Pure symmetric vertical derivatives of the map jets. The ambient correction may have completely arbitrary target derivatives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

def power (u : Fin n → Pol n q) (a : MI n) := ∏ j, u j ^ a j

def direction (l : Fin q) (u : Fin n → Pol n q) (m : ℕ) : Address n q → Pol n q
  | .inl (r,a) => if r = l ∧ deg a = m + 2 then power u a else 0
  | .inr _ => 0

def motion (l : Fin q) (u : Fin n → Pol n q) (m : ℕ) :=
  mkDerivation ℝ (direction l u m)

def vertical (l : Fin q) (u : Fin n → Pol n q) (m : ℕ) :=
  (motion l u m).restrictScalars ℚ

variable {l : Fin q} {u : Fin n → Pol n q}

lemma power_succ (u : Fin n → Pol n q) (a : MI n) (i : Fin n) :
    power u (a + unitMI i) = u i * power u a := by
  simp only [power,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  have h : ∏ j, u j ^ unitMI i j = u i := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [unitMI]
    intro j _ hj
    simp [unitMI,hj]
  rw [h,mul_comm]

lemma constant (hu : Integral u) (a : MI n) (i : Fin n) : total q i (power u a) = 0 := by
  suffices ∀ s : Finset (Fin n), total q i (∏ j ∈ s, u j ^ a j) = 0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨z,hz⟩ := hu j
    rw [Finset.prod_insert hj,Derivation.leibniz,ih,hz,← Int.cast_pow]
    simp

lemma move_coord (l : Fin q) (u : Fin n → Pol n q) (m : ℕ) (r : Fin q) (a : MI n) :
    motion l u m (coord r a) = if r = l ∧ deg a = m+2 then power u a else 0 :=
  mkDerivation_X _ _ _

lemma move_gamma (l : Fin q) (u : Fin n → Pol n q) (m : ℕ) (g : Component q) (a : MI q) :
    motion l u m (gamma n g a) = 0 := mkDerivation_X _ _ _

lemma move_U (l : Fin q) (u : Fin n → Pol n q) (m : ℕ) (r : Fin q) (i : Fin n) :
    motion l u m (U r i) = 0 := by
  rw [U,move_coord,show deg (unitMI i) = 1 by simp [deg,unitMI],ite_eq_right (by omega)]

lemma move_correction (l : Fin q) (u : Fin n → Pol n q) (m : ℕ) (r : Fin q) (i j : Fin n) :
    motion l u m (Γ r i j) = 0 := by
  simp [Γ,Derivation.leibniz,move_U,move_gamma]

lemma move_H (l : Fin q) (u : Fin n → Pol n q) (m : ℕ) (r : Fin q) (i j : Fin n) :
    motion l u m (H r i j) = if m = 0 ∧ r = l then u i * u j else 0 := by
  rw [H,map_add,move_correction,add_zero,move_coord,deg_step,show deg (unitMI i) = 1 by simp [deg,unitMI],power_succ]
  have he : power u (unitMI i) = u i := by
    simpa [show power u 0 = 1 by simp [power]] using power_succ u 0 i
  rw [he,mul_comm]
  simp only [show (r = l ∧ 1 + 1 = m+2) = (m = 0 ∧ r = l) by apply propext; omega]

lemma move_shift (l : Fin q) (hu : Integral u) (m : ℕ) (i : Fin n) (t : Address n q) :
    motion l u (m+1) (total q i (X t)) =
      total q i (motion l u (m+1) (X t)) + u i * motion l u m (X t) := by
  rcases t with ⟨r,a⟩|⟨g,b⟩
  · change motion l u (m+1) (total q i (coord r a)) =
      total q i (motion l u (m+1) (coord r a)) + u i * motion l u m (coord r a)
    rw [map_coord,move_coord,move_coord,move_coord,deg_step,power_succ]
    have he : total q i (if r = l ∧ deg a = m+1+2 then power u a else 0) = 0 := by
      split <;> simp [constant hu]
    rw [he,zero_add,mul_ite,mul_zero]
    simp only [show (deg a + 1 = m+1+2) = (deg a = m+2) by apply propext; omega]
  · change motion l u (m+1) (total q i (gamma n g b)) =
      total q i (motion l u (m+1) (gamma n g b)) + u i * motion l u m (gamma n g b)
    simp [map_gamma,move_gamma,Derivation.leibniz,move_U]

theorem shifts (l : Fin q) (hu : Integral u) : Shift (horizontal q) (vertical l u) u := by
  intro m i f
  change motion l u (m+1) (total q i f) =
    total q i (motion l u (m+1) f) + u i * motion l u m f
  induction f using MvPolynomial.induction_on with
  | C a => simp [total,motion]
  | add a b ha hb => simp only [map_add,ha,hb]; ring
  | mul_X a t ha =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,ha,move_shift l hu]
    ring

end Ambient

end Gromov.Curved.Conormal
end
