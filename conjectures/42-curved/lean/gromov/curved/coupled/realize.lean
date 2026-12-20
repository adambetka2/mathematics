module

public import gromov.curved.coupled.dyad
public import gromov.curved.coupled.project

@[expose] public section

/-! Realize the quadratic family of fourth-order changes by polynomial interpolation. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room)
open Mixed
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

variable (m : H)

def pairPoly (F : Frame M ξ) (b : Sym n K) (L : Dual K (Block K)) : Poly n K :=
  ∑ i : H, ∑ j : H, C (L (Pi.single i (Mixed.unit j))) *
    (projPoly F b j * (projPoly F b (nxt i) * C (Mixed.unit m (prv i)) -
      projPoly F b (prv i) * C (Mixed.unit m (nxt i))))

lemma eval_pair (F : Frame M ξ) (b : Sym n K) (L : Dual K (Block K)) (w : Vec n K) :
    eval w (pairPoly m F b L) = L (dyad m (projection F b w)) := by
  have he (V : Block K) : V = ∑ i, ∑ j, V i j • Pi.single i (Mixed.unit j : H → K) := by
    funext a b
    simp [Finset.sum_apply,Pi.single_apply,ite_apply,Mixed.unit,mul_ite]
  conv_rhs => rw [he (dyad m (projection F b w)),map_sum]
  simp only [pairPoly,map_sum,map_mul,map_sub,map_smul,eval_C,eval_proj,dyad,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma remove_quad (F : Frame M ξ) (hξ : ξ ≠ 0) (hb : b ≠ 0)
    (S : Submodule K (Block K))
    (h : ∀ w, Integral w → quad b w • dyad m (projection F b w) ∈ S)
    (w : Vec n K) : dyad m (projection F b w) ∈ S := by
  by_contra ht
  obtain ⟨L,hL,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  have he : normPoly b * pairPoly m F b L = 0 := by
    apply funext_set (fun _ => Set.range (fun z : ℤ => (z:K)))
      (fun _ => Set.infinite_range_of_injective (Int.cast_injective (α := K)))
    intro u hu
    have hh : Integral u := by
      intro i
      obtain ⟨z,hz'⟩ := hu i (Set.mem_univ _)
      exact ⟨z,hz'.symm⟩
    have hx : L (quad b u • dyad m (projection F b u)) ∈ S.map L := ⟨_,h u hh,rfl⟩
    rw [hz,Submodule.mem_bot,map_smul,smul_eq_mul] at hx
    rw [map_mul,eval_norm,eval_pair,hx,map_zero]
  have hn : normPoly b ≠ 0 := by
    intro he
    apply hb
    apply detect hξ
    intro u
    rw [← eval_norm,he,map_zero,zero_mul]
  exact hL (by rw [← eval_pair,(mul_eq_zero.mp he).resolve_left hn,map_zero])


theorem have_dyad (h : Room A.mat ξ b c t 3) (hn : 9 ≤ n) (v : H → K) :
    dyad m v ∈ attainable B k r := by
  obtain ⟨w,rfl⟩ := project B.F (member_room B k r h) hn v
  have hb : member B k r ≠ 0 := fun he => pivot B k r (congrFun he _)
  exact remove_quad m B.F h.ne hb _ (from_integral B k r m hn) w

end Gromov.Curved.Conormal.Coupled
end
