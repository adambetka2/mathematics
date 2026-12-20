module

public import gromov.curved.extension.height
public import gromov.curved.extension.tail

@[expose] public section

/-! Coefficient extension for the adjoint. The new ring has freely variable
map jets, while the connection derivatives belong to a differential
algebra of functions in the target variables. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

abbrev Maps (n q : ℕ) (S : Type) [CommRing S] := MvPolynomial (Universal.Index n q) S

section Coefficients

variable {ι : Type} [Algebra ℝ S]

theorem coeff_exists (d : Derivation ℝ S S) (f : MvPolynomial ι S) :
    ∃ g : MvPolynomial ι S, ∀ m, g.coeff m = d (f.coeff m) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m a => exact ⟨monomial m (d a),fun t => by
      rw [coeff_monomial,coeff_monomial]; split <;> simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,fun m => by simp [ha,hb]⟩

def coeffLinear (d : Derivation ℝ S S) :
    MvPolynomial ι S →ₗ[ℝ] MvPolynomial ι S where
  toFun f := (coeff_exists d f).choose
  map_add' f g := by
    ext m
    rw [(coeff_exists d (f+g)).choose_spec]
    simp [(coeff_exists d f).choose_spec,(coeff_exists d g).choose_spec]
  map_smul' t f := by
    ext m
    rw [(coeff_exists d (t • f)).choose_spec]
    simp [(coeff_exists d f).choose_spec]

theorem coeffLinear_apply (d : Derivation ℝ S S) (f : MvPolynomial ι S) (m) :
    (coeffLinear d f).coeff m = d (f.coeff m) := (coeff_exists d f).choose_spec m

def coeffD (d : Derivation ℝ S S) :
    Derivation ℝ (MvPolynomial ι S) (MvPolynomial ι S) :=
  Derivation.mk' (coeffLinear d) (by
    classical
    intro f g
    rw [smul_eq_mul,smul_eq_mul,mul_comm g]
    ext m
    rw [coeffLinear_apply,AddMonoidAlgebra.coeff_add,add_apply,coeff_mul,coeff_mul,coeff_mul]
    simp only [coeffLinear_apply,map_sum,Derivation.leibniz,smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring)

theorem coeffD_C (d : Derivation ℝ S S) (s : S) :
    coeffD d (C s : MvPolynomial ι S) = C (d s) := by
  classical
  change coeffLinear d _ = _
  ext m
  rw [coeffLinear_apply,coeff_C,coeff_C]
  split <;> simp

theorem coeffD_X (d : Derivation ℝ S S) (i : ι) :
    coeffD d (X i : MvPolynomial ι S) = 0 := by
  classical
  change coeffLinear d _ = _
  ext m
  rw [coeffLinear_apply,coeff_X]
  split <;> simp

end Coefficients

variable [Algebra ℝ S]

/-- Every derivative of the connection is represented in `S`. -/
structure Coefficients (q : ℕ) (S : Type) [CommRing S] [Algebra ℝ S] where
  D : Fin q → Derivation ℝ S S
  Γ : Component q → MI q → S
  step : ∀ i g b, D i (Γ g b) = Γ g (b + unitMI i)

variable (G : Coefficients q S)

def read (n : ℕ) : Pol n q →+* Maps n q S :=
  eval₂Hom (C.comp (algebraMap ℝ S))
    (Sum.elim X (fun j => C (G.Γ j.1 j.2)))

theorem read_coord (n : ℕ) (r : Fin q) (a : MI n) :
    read G n (Ambient.coord r a) = X (r,a) := by simp [read,Ambient.coord]

theorem read_gamma (n : ℕ) (g : Component q) (b : MI q) :
    read G n (Ambient.gamma n g b) = C (G.Γ g b) := by simp [read,Ambient.gamma]

theorem read_diff (t : Universal.Index n q) (f : Pol n q) :
    pderiv t (read G n f) = read G n (Ambient.diff t f) := by
  classical
  unfold Ambient.diff
  induction f using MvPolynomial.induction_on with
  | C a => simp [read]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,pderiv_mul,pderiv_mul,ha,map_add,map_mul,map_mul]
    suffices hh : pderiv t (read G n (X i)) = read G n (pderiv (.inl t) (X i)) by rw [hh]
    rcases i with t'|j
    · by_cases h : t' = t <;> simp [read,pderiv_X,h]
    simp [read,pderiv_X]

theorem vertical [Algebra ℚ S] (n : ℕ) : Vertical (read G n) :=
  fun t _ => ⟨(pderiv t).restrictScalars ℚ,read_diff G t⟩

end Gromov.Curved.Conormal.Extension
