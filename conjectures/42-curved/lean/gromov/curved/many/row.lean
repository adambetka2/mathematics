module

public import gromov.curved.many.cross
public import gromov.curved.many.rank

@[expose] public section

/-! A cubic change at a single coordinate gives any elementary alternating change touching that row. It is invisible to every triple missing the coordinate. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Gromov.Curved.Conormal.Pencil (reads raw raw_vertical act)

def quiet (A : Adapter p ν) (ξ : Vec n K) (r : Fin d → ν) (l : ν) :
    Submodule K (Pol n q → K) where
  carrier := {u | u ∈ raw A ∧ ∀ C : Board A ξ d, r = C.P.row →
    (∀ j, l ≠ C.P.axis j) → reads C u = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun C _ _ => map_zero _⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨Submodule.add_mem _ hu hv,fun C hr ha => by rw [map_add,hu' C hr ha,hv' C hr ha,add_zero]⟩
  smul_mem' := by
    rintro x u ⟨hu,hu'⟩
    exact ⟨Submodule.smul_mem _ x hu,fun C hr ha => by rw [map_smul,hu' C hr ha,smul_zero]⟩

def rowSpace (i : Cut) := (quiet A ξ B.P.row (B.P.axis i)).map (reads B)

lemma target_mem (hn : 7 ≤ n) (i : Cut) (w : Dir n K) :
    B.target i w.val ∈ rowSpace B i := by
  choose z hz using w.property
  let u := fun j => (z j : Pol n q)
  have he : p ∘ u = w.val := by ext j; simp [u,hz]
  have hi : Integral u := fun j => ⟨z j,rfl⟩
  have hh : p A.scale • B.target i (p ∘ u) ∈ rowSpace B i :=
    ⟨_,⟨raw_vertical _ u hn,fun C hr ha => silent B C i u hr ha hi⟩,act B i u hi⟩
  rw [he] at hh
  have ht := (rowSpace B i).smul_mem (p A.scale)⁻¹ hh
  rwa [inv_smul_smul₀ A.unit] at ht

theorem atom_mem (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (i : Cut) (a j : Quadratic.I) (ha : a = fstCol i ∨ a = sndCol i) :
    atom K a j ∈ rowSpace B i := by
  by_contra ht
  obtain ⟨L,hL,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  let w (a : Quadratic.I) : Vec n K := ∑ j, weights L a j • B.v j
  have hh : w (fstCol i) = 0 ∧ w (sndCol i) = 0 := by
    apply (change_basis B h).no_relation (by omega) (by omega)
    intro u
    have hu : L (B.target i u.val) ∈ (rowSpace B i).map L := ⟨_,target_mem B (by omega) i u,rfl⟩
    rw [hz,Submodule.mem_bot,Board.target,map_add,map_smul,map_smul,read_pulse,read_pulse] at hu
    exact hu
  have he : w a = 0 := ha.elim (fun h => h.symm ▸ hh.1) (fun h => h.symm ▸ hh.2)
  have hm : weights L a = 0 := by
    apply independent_six B.F (change_basis B h) hn
    rw [map_zero,Fintype.linearCombination_apply]
    exact he
  exact hL (congrFun hm j)

end Gromov.Curved.Conormal.Many
end
