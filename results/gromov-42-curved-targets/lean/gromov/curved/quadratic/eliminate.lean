module

public import gromov.curved.quadratic.tree
public import gromov.curved.quadratic.bracket

@[expose] public section

/-! Six functions vanishing on a common 3 by 2 rank drop cannot move their Poisson form toward the explicit separating form. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


variable {K : Type} [Field K]

variable [CharZero K] {Ω : Form K}

def velocity (δ : Derivation ℚ K K) (x : Tree K) : Tree K := fun i j => δ (x i j)

lemma derivative (δ : Derivation ℚ K K) (h : ∀ i j, δ (Ω i j) = sparse K i j - Ω i j)
    (x : Tree K) :
    δ ∘ (pencil Ω x) = pencil Ω (velocity δ x) + (pencil (sparse K) x - pencil Ω x) := by
  funext k
  rcases k with ⟨i,j⟩|⟨v,j⟩|⟨i,p,u⟩ <;>
    simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,pencil,LinearMap.coe_mk,
      AddHom.coe_mk,lhs,eval,step,part,velocity,map_sub,map_add,Derivation.leibniz,
      smul_eq_mul,h] <;> ring

lemma sparse_constant (δ : Derivation ℚ K K) (i j : I) :
    δ (sparse K i j) = sparse K i j - sparse K i j := by
  rw [sub_self]
  unfold sparse
  split_ifs <;> simp

theorem separate (δ : Derivation ℚ K K) (h : ∀ i j, δ (Ω i j) = sparse K i j - Ω i j)
    {z : State K} (hz : invisible Ω z) : z = 0 := by
  have he (k : ℕ) (g : Key → K) :
      δ ∘ (-((k:K)+1) • g) = -((k:K)+1) • (δ ∘ g) := by
    funext j
    simp [Derivation.leibniz]
  have hm (x : Tree K) : δ ∘ (pencil (sparse K) x) = pencil (sparse K) (velocity δ x) := by
    rw [derivative δ (sparse_constant δ),sub_self,add_zero]
  have hh := shift (pencil Ω) (pencil (sparse K)) (velocity δ) (fun u => δ ∘ u)
    (by ext; simp) he (derivative δ h) hm example_injective _ (lift_tree hz)
  exact congrFun hh root

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
    {D : ι → Derivation ℚ R R} {p : MvPolynomial ι R →+* K}
    {J : Ideal (MvPolynomial ι R)} {f : I → MvPolynomial ι R}

theorem eliminate (hp : J.IsPrime) (hl : J ≤ RingHom.ker p)
    (hJ : Closed D J) (hm : ∀ i, minor f i ∈ J) (hf : ∀ i, p (f i) = 0)
    (δ : Derivation ℚ K K) (h : ∀ i j, δ (form D p f i j) = sparse K i j - form D p f i j) :
    False := by
  have hn : ∃ i j, form D p f i j ≠ 0 := by
    by_contra! hh
    have := h 0 2
    rw [hh,map_zero,sub_zero] at this
    norm_num [sparse] at this
  obtain ⟨z,hz,hv⟩ := obstruction hp hl hJ hm hf hn
  exact hz (separate δ h hv)

end Gromov.Curved.Conormal.Quadratic
end
