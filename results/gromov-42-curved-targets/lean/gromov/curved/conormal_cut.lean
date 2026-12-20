module

public import gromov.curved.conormal_cubic
public import gromov.curved.conormal_along

@[expose] public section

/-! Select a square minor. The omitted normal coordinate leaves it fixed, while a unique selected row can move it. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

open Matrix
variable {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} (A : Adapter p ν) {ξ : Fin n → K}
namespace Adapter

abbrev CutIndex (n : ℕ) (ν : Type) := SymSlot n → Fin n ⊕ ν
variable {s : CutIndex n ν} {k : SymSlot n} {l : ν} {u : Fin n → Pol n q}

def cut (s : CutIndex n ν) := A.bundle.submatrix s id

lemma test_cut (s : CutIndex n ν) :
    Test (horizontal q) U H Sym2.mk (A.cut s).det := by
  rw [cut,A.sub]
  exact .start _ _ (A.normal_c s)

lemma fixed_cut (s : CutIndex n ν) (l : ν) (u : Fin n → Pol n q) :
    dx (vertical (A.index l) u 1) (A.cut s).det = 0 := by
  rw [cut,A.sub]
  apply fixed_det
  apply symbol_fixed (A.fc s) (A.fd s) (move_U _ _ _)
  intro r i j
  change Ambient.motion _ _ 1 (H r i j) = 0
  simp [move_H]

lemma move_cut (s : CutIndex n ν) (l : ν) (u : Fin n → Pol n q) (i j : SymSlot n) :
    dx (vertical (A.index l) u 0) (A.cut s i j) =
      C (A.c (s i) (A.index l)) * Conormal.square Sym2.mk u j := by
  rw [cut,A.sub]
  apply symbol_shift (A.fc s) (A.fd s) (move_U _ _ _)
  intro r i j
  change Ambient.motion _ _ 0 (H r i j) = _
  simp [move_H]

lemma still (hl : ∀ i, s i ≠ .inr l) (u : Fin n → Pol n q) :
    dx (vertical (A.index l) u 0) (A.cut s).det = 0 := by
  apply fixed_det
  intro i j
  rw [move_cut,A.miss _ _ (hl i),map_zero,zero_mul]

lemma active (hk : s k = .inr l) (hr : ∀ i, i ≠ k → s i ≠ .inr l)
    (hu : eval₂Hom p ξ (displacement (A.cut s) k Sym2.mk u) ≠ 0) :
    eval₂Hom p ξ (dx (vertical (A.index l) u 0) (A.cut s).det) ≠ 0 := by
  have hn (i) (hi : i ≠ k) (j) : dx (vertical (A.index l) u 0) (A.cut s i j) = 0 := by
    rw [move_cut,A.miss _ _ (hr i hi),map_zero,zero_mul]
  have he (j) : dx (vertical (A.index l) u 0) (A.cut s k j) =
      C A.scale * Conormal.square Sym2.mk u j := by
    rw [move_cut,hk,c,A.pivot,ite_eq_left rfl]
  rw [moving_det _ k hn,show (fun j => dx (vertical (A.index l) u 0) (A.cut s k j)) =
      _ from funext he]
  change eval₂Hom p ξ ((A.cut s).updateRow k ((C A.scale :
    MvPolynomial (Fin n) (Pol n q)) • Conormal.square Sym2.mk u)).det ≠ 0
  rw [det_updateRow_smul,map_mul,eval₂Hom_C]
  exact mul_ne_zero A.unit hu

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
