module

public import gromov.curved.mixed.dynamics

@[expose] public section

/-! The three minors define derivations of the generic field because the prime is closed under the Poisson bracket. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open MvPolynomial
variable {ι R K L : Type} [Fintype ι] [CommRing R] [Algebra ℚ R] [Field K] [Field L]
    {d : ι → Derivation ℚ R R} {p : MvPolynomial ι R →+* K} {φ : MvPolynomial ι R →+* L}
    {f g : H → MvPolynomial ι R} {u : L} {t : K}

def hamiltonian (d : ι → Derivation ℚ R R) (F : MvPolynomial ι R) :
    Derivation ℚ (MvPolynomial ι R) (MvPolynomial ι R) :=
  ∑ i, pderiv i F • Slice.lift (d i) - ∑ i, dx (d i) F • (pderiv i).restrictScalars ℚ

lemma hamiltonian_apply (F G : MvPolynomial ι R) :
    hamiltonian d F G = poisson d F G := by
  let L : Derivation ℚ (MvPolynomial ι R) (MvPolynomial ι R) →ₗ[MvPolynomial ι R] MvPolynomial ι R :=
    { toFun := fun D => D G, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change L (hamiltonian d F) = _
  rw [hamiltonian,map_sub,map_sum,map_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (_ - ·) (mul_comm (dx (d i) F) (pderiv i G))

lemma anti (F G : MvPolynomial ι R) : poisson d F G = -poisson d G F := by
  simp only [poisson,←Finset.sum_neg_distrib,neg_sub]

theorem hamilton [CharZero L] (hd : Direction p φ f g u t)
    (hj : Quadratic.Closed d (RingHom.ker φ))
    (hf : ∀ i, p (f i) = 0) (hg : ∀ i, p (g i) = 0) :
    ∃ D, Evolution (poisson d) p φ f g u D := by
  let M := fun h => f (nxt h) * g (prv h) - f (prv h) * g (nxt h)
  have he (h) : M h ∈ RingHom.ker φ := by
    simp only [M,RingHom.mem_ker,map_sub,map_mul,hd.proportional]
    ring
  have hh (h) : ∃ δ : Derivation ℚ L L, ∀ x, δ (φ x) = φ (poisson d (M h) x) := by
    simp_rw [← hamiltonian_apply]
    apply extend
    intro x hx
    rw [hamiltonian_apply]
    exact hj _ (he h) _ hx
  choose D hD using hh
  refine ⟨D,evolve hd anti ?_ ?_⟩
  · intro h x
    refine ⟨_,hD h x,?_⟩
    simp only [M,Quadratic.p_sub,Quadratic.p_left,map_sub,map_add,map_mul,hf,hg,
      mul_zero,add_zero,sub_zero]
  intro h x
  simp only [hD,M,Quadratic.p_sub,Quadratic.p_left,map_sub,map_add,map_mul,
    hd.proportional,pulse,send_C,send_X]
  ring

end Gromov.Curved.Conormal.Mixed
end
