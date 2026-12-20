module

public import gromov.curved.mixed.projection
public import gromov.curved.mixed.cross

@[expose] public section

/-! Every projective member of the joint kernel still has a nonzero pivot. Its three gradients provide independent coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

def member := B.vec k - r • B.vec (!k)

lemma pivot : member B k r (B.tag k) ≠ 0 := by
  cases k <;> simp [member,B.tags] <;> exact B.determinant

theorem member_gap (h : Gap A.mat ξ b c t) :
    Gap A.mat ξ (member B k r) (B.vec (!k)) (B.tag k) := by
  have hc : B.vec (!k) (B.tag k) = 0 := by cases k <;> simp [B.tags]
  have hl : B.vec (!k) ≠ 0 := by
    intro he
    have hu := B.tags (!k) (!k)
    rw [he,Pi.zero_apply,ite_eq_left rfl] at hu
    exact B.determinant hu.symm
  exact ⟨⟨by simp [member,mulVec_sub,mulVec_smul,B.normal],B.normal _,
    by simp [member,B.kills],pivot B k r,hc,hl,.inl (B.kills _)⟩,
    B.kills _,h.ne,h.sizes,h.fixed⟩

lemma read_projection (w : Vec n K) (j : H) :
    projection B.F (member B k r) w j =
      w ⬝ᵥ B.v (index k j) - r * (w ⬝ᵥ B.v (index (!k) j)) := by
  have he (l) : B.v (index l j) = Adapter.contract (B.F.u j) (B.vec l) := by
    cases l <;> simp [Board.v,index,Frame.gradients] <;> rfl
  change Adapter.contract (B.F.u j) (member B k r) ⬝ᵥ w = _
  rw [member,map_sub,map_smul,sub_dotProduct,smul_dotProduct,he,he,dotProduct_comm w,
    dotProduct_comm w,smul_eq_mul]

lemma quad_member (w : Vec n K) :
    quad (member B k r) w = quad (B.vec k) w - r * quad (B.vec (!k)) w := by
  change w ⬝ᵥ Adapter.contract w (member B k r) = _
  rw [member,map_sub,map_smul,dotProduct_sub,dotProduct_smul]
  rfl

end Gromov.Curved.Conormal.Mixed
end
