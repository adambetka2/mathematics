module

public import gromov.curved.degeneration.joint

@[expose] public section

/-! Dilate the map about an arbitrary origin and give the target connection the opposite weight. This commutes with the total derivatives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Dilation

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P : Ideal (Pol n q)}
    {c : ℝ} (z : Fin q → ℝ)

def rate (c : ℝ) : Address n q → Pol n q
  | .inl (l,a) => C c⁻¹ * Ambient.coord l a + if a = 0 then C (z l) else 0
  | .inr (g,b) => C (c^(deg b+1)) * Ambient.gamma n g b

def act (c : ℝ) : Pol n q →+* Pol n q := eval₂Hom C (rate z c)

lemma on_coord (l : Fin q) (a : MI n) :
    act z c (Ambient.coord l a) =
      C c⁻¹ * Ambient.coord l a + if a = 0 then C (z l) else 0 := eval₂Hom_X' _ _ _

lemma on_gamma (g : Component q) (b : MI q) :
    act z c (Ambient.gamma n g b) =
      C (c^(deg b+1)) * Ambient.gamma n g b := eval₂Hom_X' _ _ _

lemma on_U (l : Fin q) (i : Fin n) : act z c (U l i) = C c⁻¹ * U l i := by
  have hn : unitMI i ≠ 0 := by simpa using inc_ne (0 : MI n) i
  rw [U,on_coord,ite_eq_right hn,add_zero]

lemma on_H (hc : c ≠ 0) (l : Fin q) (i j : Fin n) :
    act z c (H l i j) = C c⁻¹ * H l i j := by
  have he : C c * C c⁻¹ = (1 : Pol n q) := by rw [← map_mul,mul_inv_cancel₀ hc,map_one]
  rw [H,map_add,on_coord,ite_eq_right (inc_ne _ _),add_zero,mul_add]
  congr 1
  simp only [Γ,map_sum,on_gamma,map_mul,on_U,Finset.mul_sum,
    show deg (0 : MI q) = 0 by simp [deg],zero_add,pow_one]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [← one_mul (C c⁻¹ : Pol n q),← he]
  ring

lemma chain (hc : c ≠ 0) (i : Fin n) (f : Pol n q) :
    total q i (act z c f) = act z c (total q i f) := by
  have ht (a : Address n q) : total q i (act z c (X a)) = act z c (total q i (X a)) := by
    rcases a with ⟨l,a⟩|⟨g,b⟩
    · change total q i (act z c (Ambient.coord l a)) = act z c (total q i (Ambient.coord l a))
      rw [on_coord,map_add,Derivation.leibniz,map_coord,on_coord,ite_eq_right (inc_ne _ _)]
      split <;> simp [total]
    change total q i (act z c (Ambient.gamma n g b)) = act z c (total q i (Ambient.gamma n g b))
    rw [on_gamma,Derivation.leibniz,map_gamma,show total q i (C (c^(deg b+1))) = 0 by simp [total],
      smul_zero,add_zero,smul_eq_mul,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have he : C (c^(deg b+1+1)) * C c⁻¹ = (C (c^(deg b+1)) : Pol n q) := by
      rw [← map_mul,pow_succ _ (deg b+1),mul_assoc,mul_inv_cancel₀ hc,mul_one]
    rw [map_mul,on_gamma,on_U,deg_step]
    conv_lhs => rw [← he]
    ring
  induction f using MvPolynomial.induction_on with
  | C a => simp [act,total]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha => simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,ha,ht]

end Gromov.Curved.Conormal.Dilation
end
