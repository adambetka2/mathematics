module

public import gromov.curved.mixed.response

@[expose] public section

/-! Remove the nonzero quadratic factor as a polynomial before evaluating at the desired projected vector. No division at that vector is used. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

abbrev Poly (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin n) K

def normPoly (b : Sym n K) : Poly n K :=
  ∑ j, X j * ∑ i, X i * C (b (Sym2.mk i j))

def projPoly (F : Frame M ξ) (b : Sym n K) (j : H) : Poly n K :=
  ∑ i, C (Adapter.vary b (F.u j) i) * X i

def dualPoly (F : Frame M ξ) (b : Sym n K) (L : Dual K (Block K)) : Poly n K :=
  ∑ i : H, ∑ j : H, C (L (Pi.single i (unit j))) *
    (projPoly F b j * (projPoly F b (nxt i) * C (unit 2 (prv i)) -
      projPoly F b (prv i) * C (unit 2 (nxt i))))

omit [CharZero K] in
lemma eval_norm (b : Sym n K) (w : Vec n K) : eval w (normPoly b) = quad b w := by
  simp only [normPoly,map_sum,map_mul,eval_X,eval_C,quad,dotProduct,
    Adapter.vary,Adapter.contract,LinearMap.coe_mk,AddHom.coe_mk]

lemma eval_proj (F : Frame M ξ) (b : Sym n K) (w : Vec n K) (j : H) :
    eval w (projPoly F b j) = projection F b w j := by
  simp only [projPoly,map_sum,map_mul,eval_X,eval_C]
  rfl

lemma eval_dual (F : Frame M ξ) (b : Sym n K) (L : Dual K (Block K)) (w : Vec n K) :
    eval w (dualPoly F b L) = L (elementary (projection F b w)) := by
  have he (V : Block K) : V = ∑ i, ∑ j, V i j • Pi.single i (unit j : H → K) := by
    funext a b
    simp [Finset.sum_apply,Pi.single_apply,ite_apply,unit,mul_ite]
  conv_rhs => rw [he (elementary (projection F b w)),map_sum]
  simp only [dualPoly,map_sum,map_mul,map_sub,map_smul,eval_C,eval_proj,elementary,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma cancel_quad (F : Frame M ξ) (hξ : ξ ≠ 0) (hb : b ≠ 0)
    (S : Submodule K (Block K))
    (h : ∀ w, Integral w → quad b w • elementary (projection F b w) ∈ S)
    (w : Vec n K) : elementary (projection F b w) ∈ S := by
  by_contra ht
  obtain ⟨L,hL,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  have he : normPoly b * dualPoly F b L = 0 := by
    apply funext_set (fun _ => Set.range (fun z : ℤ => (z:K)))
      (fun _ => Set.infinite_range_of_injective (Int.cast_injective (α := K)))
    intro u hu
    have hh : Integral u := by
      intro i
      obtain ⟨z,hz'⟩ := hu i (Set.mem_univ _)
      exact ⟨z,hz'.symm⟩
    have hx : L (quad b u • elementary (projection F b u)) ∈ S.map L := ⟨_,h u hh,rfl⟩
    rw [hz,Submodule.mem_bot,map_smul,smul_eq_mul] at hx
    rw [map_mul,eval_norm,eval_dual,hx,map_zero]
  have hn : normPoly b ≠ 0 := by
    intro he
    apply hb
    apply detect hξ
    intro u
    rw [← eval_norm,he,map_zero,zero_mul]
  exact hL (by rw [← eval_dual,(mul_eq_zero.mp he).resolve_left hn,map_zero])

end Gromov.Curved.Conormal.Mixed
end
