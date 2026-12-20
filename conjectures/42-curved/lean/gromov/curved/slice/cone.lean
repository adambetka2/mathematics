module

public import gromov.curved.slice.control
public import gromov.curved.conormal_coeffs
public import gromov.curved.graded_recovery

@[expose] public section

/-! The prime ideal of all horizontal conormals and a commuting family on the covector line. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice

open MvPolynomial
variable {ι R : Type} [CommRing R] [Algebra ℚ R] {Q : Ideal R} {D : ι → Derivation ℚ R R}

def cone (D : ι → Derivation ℚ R R) (Q : Ideal R) : Ideal (MvPolynomial ι R) where
  carrier := {F | Vanishes D Q F}
  zero_mem' := fun _ _ => by rw [map_zero]; exact Q.zero_mem
  add_mem' := fun {F G} h k f hf => by rw [map_add]; exact Q.add_mem (h f hf) (k f hf)
  smul_mem' := fun a _ h f hf => by rw [smul_eq_mul,map_mul]; exact Q.mul_mem_left _ (h f hf)

theorem prime (D : ι → Derivation ℚ R R) (hq : Q.IsPrime) : (cone D Q).IsPrime := by
  let _ := hq
  refine ⟨fun he => ?_,fun {F G} h => ?_⟩
  · have hh : Vanishes D Q 1 := show 1 ∈ cone D Q from by rw [he]; trivial
    have := hh 0 Q.zero_mem
    rw [map_one] at this
    exact hq.ne_top (Q.eq_top_iff_one.mpr this)
  by_cases hv : Vanishes D Q F
  · exact Or.inl hv
  unfold Vanishes at hv
  push Not at hv
  obtain ⟨f,hf,hn⟩ := hv
  right
  intro g hg
  have ht := vanish_line hq (show Vanishes D Q (F*G) from h) hf (Q.sub_mem hg hf)
  rw [map_mul,Polynomial.map_mul] at ht
  rcases mul_eq_zero.mp ht with h₁|h₂
  · have hh := congrArg (Polynomial.eval (0 : R ⧸ Q)) h₁
    rw [← map_zero (Ideal.Quotient.mk Q),Polynomial.eval_map_apply,line_value,
      Polynomial.eval_zero,Ideal.Quotient.eq_zero_iff_mem] at hh
    exact (hn (by simpa using hh)).elim
  · have hh := congrArg (Polynomial.eval (1 : R ⧸ Q)) h₂
    rw [← map_one (Ideal.Quotient.mk Q),Polynomial.eval_map_apply,line_value,
      Polynomial.eval_zero,Ideal.Quotient.eq_zero_iff_mem] at hh
    change eval (fun i => D i g) G ∈ Q
    simpa [grad] using hh

variable [Fintype ι]

def lift (d : Derivation ℚ R R) : Derivation ℚ (MvPolynomial ι R) (MvPolynomial ι R) where
  toFun := dx d
  map_add' := dx_add d
  map_smul' := by
    intro a F
    ext m
    simp [dx_coeff]
  map_one_eq_zero' := by change dx d (1 : MvPolynomial ι R) = 0; rw [← C_1,dx_C,Derivation.map_one_eq_zero,map_zero]
  leibniz' := by
    intro x y
    change dx d (x*y) = x • dx d y + y • dx d x
    rw [dx_mul,smul_eq_mul,smul_eq_mul,mul_comm (dx _ _),add_comm]

def lineD (D : ι → Derivation ℚ R R) (η : ι → ℚ) :
    Option ι → Derivation ℚ (MvPolynomial ι R) (MvPolynomial ι R)
  | some i => lift (D i)
  | none => ∑ i, algebraMap ℚ (MvPolynomial ι R) (η i) • (pderiv i).restrictScalars ℚ

lemma along_line (η : ι → ℚ) (F : MvPolynomial ι R) :
    lineD D η none F = ∑ i, algebraMap ℚ (MvPolynomial ι R) (η i) * pderiv i F := by
  let L : Derivation ℚ (MvPolynomial ι R) (MvPolynomial ι R) →ₗ[MvPolynomial ι R] MvPolynomial ι R :=
    { toFun := fun d => d F, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  exact map_sum L (fun i => algebraMap ℚ (MvPolynomial ι R) (η i) • (pderiv i).restrictScalars ℚ) _

lemma commutes (h : Commutes D) (η : ι → ℚ) : Commutes (lineD D η) := by
  have he (i : ι) (F : MvPolynomial ι R) : lineD D η (some i) (lineD D η none F) =
      lineD D η none (lineD D η (some i) F) := by
    rw [along_line,along_line,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero,smul_eq_mul]
    exact congrArg (_ * ·) (dx_pderiv (D i) j F)
  intro i j F
  cases i <;> cases j
  · rfl
  · exact (he _ _).symm
  · exact he _ _
  · rename_i i j
    change dx (D i) (dx (D j) F) = dx (D j) (dx (D i) F)
    ext m
    simp only [dx_coeff,h i j]

end Gromov.Curved.Conormal.Slice
end
