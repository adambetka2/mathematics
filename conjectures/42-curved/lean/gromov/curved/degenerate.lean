module

public import gromov.curved.fiber
public import gromov.curved.transpose

@[expose] public section

/-! Specializing the finite matrix need not specialize the differential inverse. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

def identityModel (n q : ℕ) : Realization n q (RingX n q) where
  ev := AlgHom.id ℝ _
  D := total q
  chain := fun _ _ => rfl
  commute := by
    intro i j f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f t hf =>
      obtain ⟨r,a⟩ := t
      simp only [Derivation.leibniz,smul_eq_mul,total_X,map_add,hf,add_right_comm a (unitMI j)]
      ring

/-- Every true multiplier vanishes at a zero first derivative if the
zeroth order correction does. All orders above one are left as variables. -/
theorem degeneracy (hn : 0 < n) (z : Index n q → ℝ)
    (hz : ∀ r i, z (r,unitMI i) = 0)
    {J : Perturbation n q} (hJ : ∀ r i j, freeze z (J r i j) = 0)
    {b : RingX n q} (hb : b ∈ I J) : freeze z b = 0 := by
  let i : Fin n := ⟨0,hn⟩
  let s := Sym2.mk i i
  obtain ⟨v,hv⟩ := witness (identityModel n q) hb s
  have ht (r : Fin q) (j : Fin n) : freeze z (U r j) = 0 := by
    unfold U freeze
    rw [aeval_X,ite_eq_left (show deg (unitMI j) ≤ 1 by simp [deg,unitMI]),hz,map_zero]
  change (∑ r, (U r s.out.1 * total q s.out.2 (v r) +
    U r s.out.2 * total q s.out.1 (v r))) - (∑ r, sym J r s * v r) = b at hv
  rw [← hv]
  simp [map_sum,ht,sym,hJ]

end Gromov.Curved.Poly
end
