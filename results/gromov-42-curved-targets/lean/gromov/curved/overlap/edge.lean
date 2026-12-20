module

public import gromov.curved.overlap.four
public import gromov.curved.many.plane

@[expose] public section

/-! The first member of the pencil uses only three cross terms. Since either incident coordinate can produce each term, at least one pair of images overlaps whenever this member cannot lift. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Overlap

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Gromov.Curved.Conormal.Pencil (reads raw plane linear_plane CanMove brackets samples atSymbol_field)
open Gromov.Curved.Conormal.Many (localRow acts atom_mem split_plane produce reselect room Room)

section Abstract
variable {E W V : Type} [AddCommGroup E] [AddCommGroup W] [AddCommGroup V]
    [Module K E] [Module K W] [Module K V]

omit [CharZero K] in
lemma shared (O : E →ₗ[K] W) (R : E →ₗ[K] V) {U T : Submodule K E}
    {x : V} (hu : x ∈ U.map R) (ht : x ∈ T.map R)
    (h : ¬ Shared ((LinearMap.ker R).map O) (U.map O) (T.map O)) :
    x ∈ (LinearMap.ker O).map R := by
  obtain ⟨u,hu,rfl⟩ := hu
  obtain ⟨v,hv,he⟩ := ht
  have hh : O u ∈ (LinearMap.ker R).map O := by
    by_contra hn
    apply h
    refine ⟨O u,Submodule.mem_sup_right ⟨u,hu,rfl⟩,?_,hn⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨u-v,by change R (u-v) = 0; rw [map_sub,he,sub_self],rfl⟩,
      _,⟨v,hv,rfl⟩,by rw [map_sub,sub_add_cancel]⟩
  obtain ⟨v,hv,he⟩ := hh
  exact ⟨u-v,by change O (u-v) = 0; rw [map_sub,he,sub_self],by rw [map_sub,show R v = 0 from hv,sub_zero]⟩

end Abstract

def layer (i : Cut) := localRow A ξ B.P.row (B.P.axis i)

lemma edge (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (i j : Cut) (u v : Quadratic.I) (hi : u = fstCol i ∨ u = sndCol i)
    (hj : v = fstCol j ∨ v = sndCol j) :
    atom K u v ∈ (layer B i).map (acts B) ∧ atom K u v ∈ (layer B j).map (acts B) := by
  have he (k : Cut) (x y : Quadratic.I) (hk : x = fstCol k ∨ x = sndCol k) :
      atom K x y ∈ (layer B k).map (acts B) := by
    obtain ⟨w,hw,he⟩ := atom_mem B h hn k x y hk
    exact ⟨⟨w,hw.1⟩,hw,he⟩
  refine ⟨he i u v hi,?_⟩
  rw [show atom K u v = -atom K v u by simp [atom]]
  exact Submodule.neg_mem _ (he j v u hj)

variable {W : Type} [AddCommGroup W] [Module K W] (O : ↥(raw A) →ₗ[K] W)

def overlap (i j : Cut) :=
  Shared ((LinearMap.ker (acts B)).map O) ((layer B i).map O) ((layer B j).map O)

theorem one_edge (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (hp : plane 1 0 ∉ (LinearMap.ker O).map (acts B)) :
    overlap B O 0 1 ∨ overlap B O 0 2 ∨ overlap B O 1 2 := by
  by_contra! hh
  obtain ⟨ha,hb,hc⟩ := hh
  have x := edge B h hn 0 1 1 2 (by decide) (by decide)
  have y := edge B h hn 0 2 0 4 (by decide) (by decide)
  have z := edge B h hn 1 2 3 5 (by decide) (by decide)
  let T := (LinearMap.ker O).map (acts B)
  apply hp
  rw [split_plane,one_smul,zero_smul,add_zero,show atom K 4 0 = -atom K 0 4 by simp [atom],
      show atom K 2 1 = -atom K 1 2 by simp [atom],sub_neg_eq_add,sub_neg_eq_add]
  exact T.add_mem (T.add_mem (shared O _ z.1 z.2 hc) (shared O _ y.1 y.2 hb))
    (shared O _ x.1 x.2 ha)

end Gromov.Curved.Conormal.Overlap
end
